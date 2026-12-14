module

public import Nanuq.Algorithm.Counts
public import Nanuq.Algorithm.Theorem36Full
public import Nanuq.External.BryantMoulton2004.Time
public import Nanuq.External.DressHuson2004.Time

/-!
# NANUQ: the running time, with Steps 4 and 5 counted

The source (lines 1712-1718): "The NeighborNet algorithm in Step 4 takes time `O(n³)` [Bryant2004]. Since NeighborNet
can produce positive weights for all `O(n²)` splits consistent with some circular ordering of the taxa, results from
[Dress2004] show that the time for the Circular Network Algorithm in Step 5 is `O(n⁴)`. Thus the total time for NANUQ is
`O(n⁴ m)`."

Step 4 returns weighted splits: the ordering of Neighbor-Net and split weights fitted to it by non-negative least
squares. [Bryant2004] (Bryant, Moulton 2004) states `O(n³)` for "the basic algorithm", which it sets apart from the
weighting: "The major computational difficulty comes with edge weighting, which uses a least squares estimation under a
non-negativity constraint". It gives no bound for the fit, and NANUQ's `O(n³)` for Step 4 rests on its bound for the
basic algorithm, read here as the ordering. The ordering of Step 4 and Step 5 are programs in CSLib's time monad
`TimeM ℕ`, counted in a unit-cost model (an arithmetic operation on reals, a comparison, a read or a write of a table
entry, one step each): the ordering (`External.BryantMoulton2004.findOrderingM`, at most `236 n³` steps, the
formalization's count), and Step 5 (`step5M`, the Circular Network Algorithm of [Dress2004], Dress, Huson 2004, which
computes the map whose drawings are outputs of Step 5, at most `160 n⁴` steps by its Lemma 2). The time `ls` of the
least squares fit is a parameter, and the source's `O(n⁴ m)` holds when it is `O(n⁴ m)`, in particular when it is
`O(n³)`.

* `orderingEquiv`: the ordering of the taxa that a list of them gives.
* `mem_step4_of_findOrderingM`: the ordering that the program computes, with split weights fitted to it, gives an
  output of Step 4.
* `intervalSplit`, `step5Splits`, `step5M`: Step 5, counted, on the ordering and the weights of Step 4: the splits of
  the ordering found by a scan of its intervals.
* `step5M_ret`, `isStep5Output_of_isDrawing`: the program computes the map of a run of Step 5, whose drawings are
  outputs of Step 5.
* `step5M_time_le`: **"the time for the Circular Network Algorithm in Step 5 is `O(n⁴)`"**.
* `nanuqOperations_counted_le`: Steps 1 to 5 take at most `409 n⁴ m + ls` steps.
* `runningTime`: **"Thus the total time for NANUQ is `O(n⁴ m)`"**, when the least squares fit takes `O(n⁴ m)` steps.
-/

@[expose] public noncomputable section

open Finset Cslib.Algorithms.Lean
open External.BryantMoulton2004 (ReductionCoeffs IsOrdering IsCompatibleSplit IsLeastSquaresFit findOrderingM
  singletons)
open External.DressHuson2004 (IsTrivialSplit IsCircularFor IsProcessingOrder IsDrawing run)
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The ordering of the taxa that the list `Θ` gives, `σ i = Θ[i]`, when `Θ` lists each taxon once; a fixed ordering
otherwise. -/
def orderingEquiv (Θ : List X) : Fin (Fintype.card X) ≃ X :=
  if h : Θ.Nodup ∧ ∀ x, x ∈ Θ then
    (finCongr (by
      rw [← Fintype.card_fin Θ.length]
      exact (Fintype.card_congr (h.1.getEquivOfForallMemList Θ h.2)).symm)).trans
      (h.1.getEquivOfForallMemList Θ h.2)
  else (Fintype.equivFin X).symm

/-- **The program's ordering gives an output of Step 4**: the ordering that FINDORDERING computes from the singletons
(`External.BryantMoulton2004.findOrderingM`), with split weights fitted to it by least squares, gives an output of
Step 4 (`step4`). -/
theorem mem_step4_of_findOrderingM (c : ReductionCoeffs) (W : (X → X → ℝ) → X → X → ℝ) (d : X → X → ℝ)
    {w : Split X → ℝ}
    (hw : IsLeastSquaresFit (W d) d (findOrderingM c (2 * Fintype.card X) singletons d).ret (w ∘ splitToSource.symm)) :
    w ∈ step4 c W d := by
  simp only [step4, Set.mem_ofPred_eq]
  exact ⟨_, External.BryantMoulton2004.findOrdering_findOrderingM_singletons c d, hw⟩

/-- The split of the list `Θ` whose side avoiding `Θ[0]` is `{Θ[p], …, Θ[q]}`, when both sides are nonempty. -/
def intervalSplit (Θ : List X) (p q : ℕ) : Option (Split X) :=
  let A : Finset X := ((List.range' p (q + 1 - p)).filterMap fun i => Θ[i]?).toFinset
  if h : A.Nonempty ∧ Aᶜ.Nonempty then some ⟨{A, Aᶜ}, A, h.1, h.2, rfl⟩ else none

/-- The splits that Step 5 adds to the star, found by a scan of the intervals of `Θ`: for each interval
`{Θ[p], …, Θ[q]}`, `1 ≤ p ≤ q < n`, the split of which it is a side, kept when its weight in `w` is nonzero and both of
its sides have two taxa or more; as splits of Huson, Rupp and Scornavacca. -/
def step5Splits (Θ : List X) (w : Split X → ℝ) : List (External.HusonRuppScornavacca2010.Split X) :=
  (((List.range (Fintype.card X)).flatMap fun q => (List.range' 1 q).filterMap fun p => intervalSplit Θ p q).filter
    fun s => w s ≠ 0 ∧ ¬ IsTrivialSplit (splitToHRS s)).map splitToHRS

/-- **Step 5** (`item:CNA`), counted, on the ordering `Θ` of Step 4 and its split weights `w`: the positions of the
taxa in `Θ` (a read and a write for each), `2n` steps; the scan of the at most `n²` intervals of `Θ` (`step5Splits`),
each written out (a read and a write for each of its taxa), its weight read and tested, the sizes of its two sides
tested, and the split appended when kept, at most `2n + 5` steps each; and the Circular Network Algorithm on the splits
kept (`External.DressHuson2004.runM`). -/
def step5M (Θ : List X) (w : Split X → ℝ) : TimeM ℕ (External.DressHuson2004.State X) := do
  TimeM.tick (2 * Fintype.card X)
  TimeM.tick (Fintype.card X ^ 2 * (2 * Fintype.card X + 5))
  External.DressHuson2004.runM (orderingEquiv Θ) (step5Splits Θ w)

/-! ### The splits of an ordering -/

/-- An ordering of the taxa lists each taxon once. -/
private theorem RT.length_eq {Θ : List X} (hΘ : IsOrdering univ Θ) : Θ.length = Fintype.card X := by
  rw [← Fintype.card_fin Θ.length]
  exact Fintype.card_congr (hΘ.1.getEquivOfForallMemList Θ fun x => (hΘ.2 x).2 (mem_univ x))

/-- For an ordering `Θ` of the taxa, `orderingEquiv Θ i = Θ[i]`. -/
private theorem RT.orderingEquiv_apply {Θ : List X} (hΘ : IsOrdering univ Θ) (i : Fin (Fintype.card X)) :
    orderingEquiv Θ i = Θ[(i : ℕ)]'((RT.length_eq hΘ).symm ▸ i.isLt) := by
  have h : Θ.Nodup ∧ ∀ x, x ∈ Θ := ⟨hΘ.1, fun x => (hΘ.2 x).2 (mem_univ x)⟩
  rw [orderingEquiv, dite_eq_left h]
  rfl

/-- The entry of an ordering `Θ` of the taxa at the position of a taxon `x` in `orderingEquiv Θ` is `x`. -/
private theorem RT.getElem_symm {Θ : List X} (hΘ : IsOrdering univ Θ) (x : X) :
    ∃ h, Θ[((orderingEquiv Θ).symm x : ℕ)]'h = x := by
  refine ⟨(RT.length_eq hΘ).symm ▸ ((orderingEquiv Θ).symm x).isLt, ?_⟩
  have h := RT.orderingEquiv_apply hΘ ((orderingEquiv Θ).symm x)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The position of `Θ[i]` in `orderingEquiv Θ` is `i`. -/
private theorem RT.symm_getElem {Θ : List X} (hΘ : IsOrdering univ Θ) {i : ℕ} (h : i < Θ.length) :
    ((orderingEquiv Θ).symm Θ[i] : ℕ) = i := by
  rw [← RT.orderingEquiv_apply hΘ ⟨i, RT.length_eq hΘ ▸ h⟩, Equiv.symm_apply_apply]

/-- A run `l` of an ordering `Θ = a ++ l ++ b` of the taxa holds the taxa at the positions of the run. -/
private theorem RT.mem_block_iff {Θ a l b : List X} (hΘ : IsOrdering univ Θ) (hab : a ++ l ++ b = Θ) (x : X) :
    x ∈ l ↔ a.length ≤ ((orderingEquiv Θ).symm x : ℕ) ∧ ((orderingEquiv Θ).symm x : ℕ) < a.length + l.length := by
  obtain ⟨h, hx⟩ := RT.getElem_symm hΘ x
  conv_lhs => rw [← hx]
  exact List.getElem_mem_iff_of_nodup_append hab.symm hΘ.1 h

/-- The entries `Θ[p], …, Θ[q]` of an ordering `Θ` of the taxa are the taxa at the positions `p` to `q`. -/
private theorem RT.toFinset_eq {Θ : List X} (hΘ : IsOrdering univ Θ) (p q : ℕ) :
    ((List.range' p (q + 1 - p)).filterMap fun i => Θ[i]?).toFinset = orderInterval (orderingEquiv Θ) p q := by
  ext x
  obtain ⟨h, hx⟩ := RT.getElem_symm hΘ x
  simp only [List.mem_toFinset, List.mem_filterMap, List.mem_range'_1, orderInterval, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ⟨i, hi, hix⟩
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hix
    rw [RT.symm_getElem hΘ hi']
    omega
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, ⟨h₁, by omega⟩, by rw [List.getElem?_eq_getElem h, hx]⟩

/-- The sides of a split are nonempty. -/
private theorem RT.nonempty_of_mem {t : Split X} {A : Finset X} (hA : A ∈ t.val) : A.Nonempty := by
  obtain ⟨B, hB, hBc, hs⟩ := t.property
  rw [hs, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl
  exacts [hB, hBc]

/-- A split is the pair of a side and its complement. -/
private theorem RT.val_eq {t : Split X} {A : Finset X} (hA : A ∈ t.val) : t.val = {A, Aᶜ} := by
  obtain ⟨B, -, -, hs⟩ := t.property
  rw [hs] at hA ⊢
  rcases mem_insert.1 hA with rfl | h
  · rfl
  · rw [mem_singleton.1 h, compl_compl, pair_comm]

/-- A split compatible with an ordering `Θ` of the taxa (one of its sides is a run of `Θ`) has a side
`{Θ[p], …, Θ[q]}` avoiding `Θ[0]`, `1 ≤ p ≤ q < n`: the run itself when it does not start at `Θ[0]`, and otherwise its
complement, the run after it. -/
private theorem RT.exists_interval {Θ : List X} (hΘ : IsOrdering univ Θ) {t : Split X}
    (ht : IsCompatibleSplit Θ (splitToSource t)) :
    ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧ q < Fintype.card X ∧ orderInterval (orderingEquiv Θ) p q ∈ t.val := by
  obtain ⟨l, ⟨a, b, hab⟩, hl, hlt⟩ := ht
  have hlt' : l.toFinset ∈ t.val := hlt
  have hlen : a.length + l.length + b.length = Fintype.card X := by
    rw [← RT.length_eq hΘ, ← hab, List.length_append, List.length_append]
  have hl₁ : 1 ≤ l.length := List.length_pos_iff.2 hl
  have hblock := RT.mem_block_iff hΘ hab
  have hlt_pos : ∀ x, ((orderingEquiv Θ).symm x : ℕ) < Fintype.card X := fun x => ((orderingEquiv Θ).symm x).isLt
  by_cases ha : 1 ≤ a.length
  · refine ⟨a.length, a.length + l.length - 1, ha, by omega, by omega, ?_⟩
    convert hlt' using 1
    ext x
    simp only [orderInterval, mem_filter, mem_univ, true_and, List.mem_toFinset, hblock x]
    omega
  · have hb : 1 ≤ b.length := by
      by_contra hb
      obtain ⟨y, hy⟩ := RT.nonempty_of_mem (Split.compl_mem hlt')
      refine mem_compl.1 hy (List.mem_toFinset.2 ((hblock y).2 ?_))
      have := hlt_pos y
      omega
    refine ⟨l.length, Fintype.card X - 1, hl₁, by omega, by omega, ?_⟩
    convert Split.compl_mem hlt' using 1
    ext x
    have := hlt_pos x
    simp only [orderInterval, mem_filter, mem_univ, true_and, mem_compl, List.mem_toFinset, hblock x]
    omega

/-- The split with the side `{Θ[p], …, Θ[q]}` is the split that `intervalSplit` gives. -/
private theorem RT.intervalSplit_eq_some {Θ : List X} (hΘ : IsOrdering univ Θ) {p q : ℕ} {t : Split X}
    (ht : orderInterval (orderingEquiv Θ) p q ∈ t.val) : intervalSplit Θ p q = some t := by
  dsimp only [intervalSplit]
  split_ifs with h
  · refine congrArg some (Subtype.ext ?_)
    change {_, _ᶜ} = t.val
    rw [RT.toFinset_eq hΘ]
    exact (RT.val_eq ht).symm
  · rw [RT.toFinset_eq hΘ] at h
    exact absurd ⟨RT.nonempty_of_mem ht, RT.nonempty_of_mem (Split.compl_mem ht)⟩ h

/-- The split that `intervalSplit` gives has the side `{Θ[p], …, Θ[q]}`. -/
private theorem RT.mem_of_intervalSplit {Θ : List X} (hΘ : IsOrdering univ Θ) {p q : ℕ} {t : Split X}
    (h : intervalSplit Θ p q = some t) : orderInterval (orderingEquiv Θ) p q ∈ t.val := by
  dsimp only [intervalSplit] at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  rw [← RT.toFinset_eq hΘ]
  exact mem_insert_self _ _

/-- Distinct intervals `1 ≤ p ≤ q < n` of an ordering of the taxa give distinct splits: their sides avoiding `Θ[0]`
differ. -/
private theorem RT.eq_of_intervalSplit {Θ : List X} (hΘ : IsOrdering univ Θ) {p q p' q' : ℕ} {t : Split X}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q < Fintype.card X) (hp' : 1 ≤ p') (hpq' : p' ≤ q')
    (hq' : q' < Fintype.card X) (h : intervalSplit Θ p q = some t) (h' : intervalSplit Θ p' q' = some t) :
    p = p' ∧ q = q' := by
  have hA := RT.mem_of_intervalSplit hΘ h
  have hA' := RT.mem_of_intervalSplit hΘ h'
  rw [RT.val_eq hA, mem_insert, mem_singleton] at hA'
  have hmem : ∀ (i : Fin (Fintype.card X)) (r s : ℕ),
      orderingEquiv Θ i ∈ orderInterval (orderingEquiv Θ) r s ↔ r ≤ i ∧ (i : ℕ) ≤ s := fun i r s => by
    simp only [orderInterval, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
  have heq : orderInterval (orderingEquiv Θ) p' q' = orderInterval (orderingEquiv Θ) p q := by
    rcases hA' with hc | hc
    · exact hc
    · -- `Θ[0]` lies in the complement of the first side, and not in the second
      have h0 := hmem ⟨0, by omega⟩ p' q'
      rw [hc, mem_compl, hmem] at h0
      simp only at h0
      omega
  have key : ∀ i : Fin (Fintype.card X), (p' ≤ i ∧ (i : ℕ) ≤ q') ↔ (p ≤ i ∧ (i : ℕ) ≤ q) := fun i => by
    rw [← hmem, ← hmem, heq]
  have k₁ := (key ⟨p, by omega⟩).2 ⟨le_rfl, hpq⟩
  have k₂ := (key ⟨q, hq⟩).2 ⟨hpq, le_rfl⟩
  have k₃ := (key ⟨p', by omega⟩).1 ⟨le_rfl, hpq'⟩
  have k₄ := (key ⟨q', hq'⟩).1 ⟨hpq', le_rfl⟩
  simp only at k₁ k₂ k₃ k₄
  omega

/-- The scan of the intervals of an ordering of the taxa lists each split once. -/
private theorem RT.nodup_scan {Θ : List X} (hΘ : IsOrdering univ Θ) :
    ((List.range (Fintype.card X)).flatMap fun q =>
      (List.range' 1 q).filterMap fun p => intervalSplit Θ p q).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun q hq => ?_, ?_⟩
  · have hq' := List.mem_range.1 hq
    refine List.pairwise_filterMap.2 ((List.nodup_range' (s := 1) (n := q)).imp_of_mem
      fun {p p'} hp hp' hne t ht t' ht' htt => hne ?_)
    subst htt
    rw [List.mem_range'_1] at hp hp'
    exact (RT.eq_of_intervalSplit hΘ (by omega) (by omega) hq' (by omega) (by omega) hq' ht ht').1
  · refine List.nodup_range.imp_of_mem fun {q q'} hq hq' hne => ?_
    intro t ht ht'
    rw [List.mem_filterMap] at ht ht'
    obtain ⟨p, hp, hpt⟩ := ht
    obtain ⟨p', hp', hpt'⟩ := ht'
    rw [List.mem_range'_1] at hp hp'
    rw [List.mem_range] at hq hq'
    exact hne (RT.eq_of_intervalSplit hΘ (by omega) (by omega) hq (by omega) (by omega) hq' hpt hpt').2

/-- The scan of the intervals of an ordering of the taxa finds every split compatible with it. -/
private theorem RT.mem_scan {Θ : List X} (hΘ : IsOrdering univ Θ) {t : Split X}
    (ht : IsCompatibleSplit Θ (splitToSource t)) :
    t ∈ (List.range (Fintype.card X)).flatMap fun q =>
      (List.range' 1 q).filterMap fun p => intervalSplit Θ p q := by
  obtain ⟨p, q, hp, hpq, hq, hmem⟩ := RT.exists_interval hΘ ht
  exact List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, List.mem_filterMap.2
    ⟨p, List.mem_range'_1.2 ⟨hp, by omega⟩, RT.intervalSplit_eq_some hΘ hmem⟩⟩

/-- The splits that Step 5 adds to the star are the nontrivial splits of the support of `w`, each listed once, when
`w` vanishes off the splits of an ordering `Θ` of the taxa. -/
private theorem RT.step5Splits_spec {Θ : List X} (hΘ : IsOrdering univ Θ) {w : Split X → ℝ}
    (hw : ∀ s, w s ≠ 0 → IsCompatibleSplit Θ (splitToSource s)) :
    (step5Splits Θ w).Nodup ∧ ∀ s, s ∈ step5Splits Θ w ↔
      s ∈ splitToHRS '' (splitSupport w : Set (Split X)) ∧ ¬ IsTrivialSplit s := by
  refine ⟨((RT.nodup_scan hΘ).filter _).map splitToHRS.injective, fun s => ?_⟩
  simp only [step5Splits, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨-, hwt, htriv⟩, rfl⟩
    exact ⟨⟨t, mem_coe.2 (mem_filter.2 ⟨mem_univ _, hwt⟩), rfl⟩, htriv⟩
  · rintro ⟨⟨t, ht, rfl⟩, htriv⟩
    have hwt : w t ≠ 0 := (mem_filter.1 (mem_coe.1 ht)).2
    exact ⟨t, ⟨RT.mem_scan hΘ (hw t hwt), hwt, htriv⟩, rfl⟩

/-- The scan has at most `n²` intervals: at most `q < n` for each `q < n`. -/
private theorem RT.length_step5Splits_le (Θ : List X) (w : Split X → ℝ) :
    (step5Splits Θ w).length ≤ Fintype.card X ^ 2 := by
  unfold step5Splits
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (Fintype.card X) ?_).trans ?_
  · intro k hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hk
    refine (List.length_filterMap_le _ _).trans ?_
    rw [List.length_range']
    exact (List.mem_range.1 hq).le
  · simp [sq]

/-! ### Step 5 and the total time -/

/-- **The program computes a run of Step 5**: for split weights vanishing off the splits of an ordering `Θ` of the
taxa, as least squares weights fitted to `Θ` do, the ordering `Θ` is circular for their support, and the program
computes the Circular Network Algorithm on that support for an order of processing. -/
theorem step5M_ret {Θ : List X} (hΘ : IsOrdering univ Θ) {w : Split X → ℝ}
    (hw : ∀ s, w s ≠ 0 → IsCompatibleSplit Θ (splitToSource s)) :
    IsCircularFor (orderingEquiv Θ) (splitToHRS '' (splitSupport w : Set (Split X))) ∧
      ∃ L : List (Split X),
        IsProcessingOrder (orderingEquiv Θ) (splitToHRS '' (splitSupport w : Set (Split X))) (L.map splitToHRS) ∧
        (step5M Θ w).ret = run (orderingEquiv Θ) (L.map splitToHRS) := by
  obtain ⟨hnd, hmem⟩ := RT.step5Splits_spec hΘ hw
  refine ⟨fun s hs => ?_, (External.DressHuson2004.sortBySize (orderingEquiv Θ) (step5Splits Θ w)).map
    splitToHRS.symm, ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hs
    exact RT.exists_interval hΘ (hw t (mem_filter.1 (mem_coe.1 ht)).2)
  · rw [List.map_map, Equiv.self_comp_symm, List.map_id]
    exact External.DressHuson2004.isProcessingOrder_sortBySize _ hnd hmem
  · rw [List.map_map, Equiv.self_comp_symm, List.map_id]
    exact External.DressHuson2004.runM_ret _ _

/-- The drawings of the map that the program computes are outputs of Step 5 (`IsStep5Output`). -/
theorem isStep5Output_of_isDrawing {Θ : List X} (hΘ : IsOrdering univ Θ) {w : Split X → ℝ}
    (hw : ∀ s, w s ≠ 0 → IsCompatibleSplit Θ (splitToSource s)) {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing}
    (hD : IsDrawing (step5M Θ w).ret G (splitToHRS ∘ col) lab D) : IsStep5Output w G col lab D := by
  obtain ⟨hσ, L, hL, hret⟩ := step5M_ret hΘ hw
  exact ⟨orderingEquiv Θ, L, hσ, hL, hret ▸ hD⟩

/-- **"Since NeighborNet can produce positive weights for all `O(n²)` splits consistent with some circular ordering of
the taxa, results from [Dress2004] show that the time for the Circular Network Algorithm in Step 5 is `O(n⁴)`"**: on
`n ≥ 3` taxa, for split weights vanishing off the splits of an ordering `Θ`, at most `n²` splits are kept, and Lemma 2
of Dress, Huson 2004 (`External.DressHuson2004.lemma2`) bounds the Circular Network Algorithm on them. -/
theorem step5M_time_le (hX : 3 ≤ Fintype.card X) {Θ : List X} (hΘ : IsOrdering univ Θ) {w : Split X → ℝ}
    (hw : ∀ s, w s ≠ 0 → IsCompatibleSplit Θ (splitToSource s)) :
    (step5M Θ w).time ≤ 160 * Fintype.card X ^ 4 := by
  obtain ⟨hnd, hmem⟩ := RT.step5Splits_spec hΘ hw
  have hrun := External.DressHuson2004.lemma2 hX (step5M_ret hΘ hw).1 hnd hmem
  have hk := RT.length_step5Splits_le Θ w
  have htime : (step5M Θ w).time = 2 * Fintype.card X + (Fintype.card X ^ 2 * (2 * Fintype.card X + 5) +
      (External.DressHuson2004.runM (orderingEquiv Θ) (step5Splits Θ w)).time) := rfl
  rw [htime]
  set n := Fintype.card X
  set k := (step5Splits Θ w).length
  have hk₂ : k ^ 2 ≤ n ^ 4 := by
    calc k ^ 2 ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left hk 2
      _ = n ^ 4 := by ring
  have hnk : n * k ≤ n ^ 3 := by
    calc n * k ≤ n * n ^ 2 := Nat.mul_le_mul_left n hk
      _ = n ^ 3 := by ring
  have h₃ := Nat.mul_le_mul_right (n ^ 3) hX
  have h₂ := Nat.mul_le_mul_right (n ^ 2) hX
  have h₁ := Nat.mul_le_mul_right n hX
  nlinarith

/-- **The time of NANUQ, with Steps 4 and 5 counted**: on `n ≥ 3` taxa and `m ≥ 1` gene trees, Steps 1 to 3 as counted
in TINNiK (`nanuqOperations`), FINDORDERING from the singletons on a distance `d`, a least squares fit `w` to the
ordering it computes with the weights `W d`, taking `ls` steps, and Step 5 on that ordering and `w`, take at most
`409 n⁴ m + ls` steps. -/
theorem nanuqOperations_counted_le {m : ℕ} (hm : 1 ≤ m) (hX : 3 ≤ Fintype.card X) (c : ReductionCoeffs)
    (W : (X → X → ℝ) → X → X → ℝ) (d : X → X → ℝ) {w : Split X → ℝ}
    (hw : IsLeastSquaresFit (W d) d (findOrderingM c (2 * Fintype.card X) singletons d).ret
      (w ∘ splitToSource.symm))
    (ls : ℕ) :
    nanuqOperations (Fintype.card X) m ((findOrderingM c (2 * Fintype.card X) singletons d).time + ls)
        (step5M (findOrderingM c (2 * Fintype.card X) singletons d).ret w).time ≤
      409 * (Fintype.card X ^ 4 * m) + ls := by
  set Θ := (findOrderingM c (2 * Fintype.card X) singletons d).ret
  have hF := External.BryantMoulton2004.findOrdering_findOrderingM_singletons c d
  have hΘ : IsOrdering univ Θ := External.BryantMoulton2004.clusterSet_singletons (X := X) ▸
    (hF.isOrdering External.BryantMoulton2004.isClusterSet_singletons).1
  have hw' : ∀ s, w s ≠ 0 → IsCompatibleSplit Θ (splitToSource s) := fun s hs =>
    hw.2.1 (splitToSource s) (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hs)
  have h5 := step5M_time_le hX hΘ hw'
  have h4 := External.BryantMoulton2004.findOrderingM_time_le c d
  set n := Fintype.card X
  have hn : 1 ≤ n := by omega
  have hC : n.choose 4 ≤ n ^ 4 := Nat.choose_le_pow n 4
  have h₁ : n ^ 4 ≤ n ^ 4 * m := Nat.le_mul_of_pos_right _ hm
  have h₂ : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h₃ : n.choose 4 * m ≤ n ^ 4 * m := Nat.mul_le_mul_right _ hC
  simp only [nanuqOperations]
  have e : 3 * n.choose 4 * m = 3 * (n.choose 4 * m) := by ring
  rw [e]
  omega

/-- **"Thus the total time for NANUQ is `O(n⁴ m)`"** (`cl:runtime`), when the least squares fit of Step 4 takes
`O(n⁴ m)` steps, in particular when it takes `O(n³)`. NANUQ's `O(n³)` for Step 4 rests on the bound of [Bryant2004]
for the ordering; [Bryant2004] gives no bound for the fit. -/
theorem runningTime {m : ℕ} (hm : 1 ≤ m) (hX : 3 ≤ Fintype.card X) (c : ReductionCoeffs)
    (W : (X → X → ℝ) → X → X → ℝ) (d : X → X → ℝ) {w : Split X → ℝ}
    (hw : IsLeastSquaresFit (W d) d (findOrderingM c (2 * Fintype.card X) singletons d).ret
      (w ∘ splitToSource.symm))
    {ls c₁ : ℕ} (hls : ls ≤ c₁ * (Fintype.card X ^ 4 * m)) :
    nanuqOperations (Fintype.card X) m ((findOrderingM c (2 * Fintype.card X) singletons d).time + ls)
        (step5M (findOrderingM c (2 * Fintype.card X) singletons d).ret w).time ≤
      (409 + c₁) * (Fintype.card X ^ 4 * m) := by
  have h := nanuqOperations_counted_le hm hX c W d hw ls
  rw [add_mul]
  omega

end Nanuq
