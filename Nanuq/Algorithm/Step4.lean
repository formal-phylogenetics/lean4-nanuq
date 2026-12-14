module

public import Nanuq.Algorithm.Theorem36
public import Nanuq.QuartetDistance.Corollary24
public import Nanuq.External.BryantMoultonSpillner2007.Consistency

/-!
# Step 4 of NANUQ: Neighbor-Net on the quartet distance

"4. Use the NeighborNet Algorithm [Bryant2004] to determine a weighted circular split system approximating the quartet
distance" (lines 1696-1698). On the theoretical distance `d_{Q,N⁻}` the approximation is exact: `d_{Q,N⁻}` is circular,
the distance of `2^{-k} ω_{N⁻}` (Theorem 23, Corollary 24), Neighbor-Net returns the weighted split system of a circular
distance (Bryant, Moulton, Spillner 2007, Theorem 4.1), and a circular distance determines its weighted split system
("As pointed out in [Bryant2007], it follows from [Dress1992] that a circular distance function `d` uniquely determines
the weighted split system `ω` such that `d = d_ω`", lines 939-940). The uniqueness holds among the circular weighted
split systems, as Bryant, Moulton, Spillner 2007 state it ("if `d = d_{ω₁}` and `d = d_{ω₂}` for circular split weight
functions `ω₁` and `ω₂` then `ω₁ = ω₂`"); among all weighted split systems it fails: on four taxa, the weight `1` on
each of the three splits with two taxa on each side and the weight `1` on each of the four splits of a single taxon give
the same distance, `2` between any two taxa. The proof of Theorem 36 stops at the distance ("It
is enough to show that the `α_m` can be chosen so that with probability approaching 1 the quartet distance computed in
the NANUQ algorithm exactly agrees with the theoretical quartet distance", lines 1967-1970); these are the steps it
leaves out for Step 4.

* `splitToSource`, `splitDist_comp_splitToSource`, `isCircularWeighted_comp_splitToSource_iff`: the splits, distances
  and circular weighted split systems of the paper (Definitions 11, 12) are those of the sources.
* `step4`: **Step 4**, the weighted split systems that Neighbor-Net can return on a distance, for the reduction
  coefficients and the least squares weights of the method.
* `step4_networkDistance`, `step4_output`: on the theoretical distance, Step 4 returns `2^{-k} ω_{N⁻}`, and only it:
  a weighted circular split system for `N⁻` (Definition 14) with distance `d_{Q,N⁻}`, on any number of taxa but two.
* `theorem36_step4`: **Theorem 36 through Step 4**: with probability tending to one, Step 4 on the data returns
  `2^{-k} ω_{N⁻}`, and only it.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC Finset Filter Topology
open PhyloNetwork PhyloNetwork.Level1
open External.BryantMoulton2004 (ReductionCoeffs IsNeighborNetOutput)
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

/-! ### The paper's splits are those of the sources -/

/-- The splits of the paper, `Split`, are those of Bandelt, Dress 1992 and Bryant, Moulton, Spillner 2007: the same
unordered pairs `{A, Aᶜ}` of nonempty complementary sets. -/
def splitToSource : Split X ≃ External.BandeltDress1992.Split X where
  toFun s := ⟨s.val, s.property⟩
  invFun s := ⟨s.val, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The distance `d_ω` of the paper is that of the sources: a split separates `x` and `y` exactly when its split metric
`δ_S(x, y)` is `1`. -/
theorem splitDist_comp_splitToSource (ω : External.BandeltDress1992.Split X → ℝ) :
    splitDist (ω ∘ splitToSource) = External.BandeltDress1992.splitDist ω := by
  funext x y
  unfold splitDist External.BandeltDress1992.splitDist External.BandeltDress1992.splitMetric
  rw [sum_filter]
  exact Fintype.sum_equiv splitToSource _ _ fun s => by
    simp only [Function.comp_apply, mul_ite, mul_one, mul_zero]
    exact if_congr Iff.rfl rfl rfl

/-- The complement of a side of a split is a side of it. -/
private theorem S4.compl_mem_val {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val := by
  obtain ⟨B, -, -, hs⟩ := s.property
  rw [hs] at hA ⊢
  rcases mem_insert.1 hA with rfl | h
  · simp
  · rw [mem_singleton.1 h, compl_compl]
    simp

/-- No side of a split is the whole set of taxa. -/
private theorem S4.univ_not_mem_val (s : Split X) : (univ : Finset X) ∉ s.val := by
  obtain ⟨B, hB, hBc, hs⟩ := s.property
  rw [hs]
  intro h
  rcases mem_insert.1 h with h | h
  · rw [← h, compl_univ] at hBc
    exact not_nonempty_empty hBc
  · rw [mem_singleton] at h
    rw [← compl_compl B, ← h, compl_univ] at hB
    exact not_nonempty_empty hB

omit [Fintype X] [DecidableEq X] in
/-- In a list without repetition written `l₁ ++ l₂ ++ l₃`, the entry at position `i` is in `l₂` exactly when `i` is a
position of the block `l₂`. -/
private theorem S4.getElem_mem_iff {L l₁ l₂ l₃ : List X} (hL : L = l₁ ++ l₂ ++ l₃) (hnd : L.Nodup) {i : ℕ}
    (hi : i < L.length) : L[i] ∈ l₂ ↔ l₁.length ≤ i ∧ i < l₁.length + l₂.length := by
  subst hL
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨-, -, h₁₂⟩, -, h₁₂₃⟩ := hnd
  by_cases h₁ : i < l₁.length
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h₁]
    refine iff_of_false (fun h => h₁₂ _ (List.getElem_mem h₁) _ h rfl) (by omega)
  · by_cases h₂ : i < l₁.length + l₂.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      exact iff_of_true (List.getElem_mem _) ⟨by omega, h₂⟩
    · rw [List.getElem_append_right (by simp; omega)]
      refine iff_of_false (fun h => h₁₂₃ _ (List.mem_append_right _ h) _ (List.getElem_mem _) rfl) (by omega)

omit [DecidableEq X] in
/-- A block `l₂` of a listing `L = l₁ ++ l₂ ++ l₃` of the taxa without repetition, whose entries are those of the
ordering `σ` (`L[i] = σ i`), is an interval of `σ`: the set of the taxa at the positions of the block. -/
private theorem S4.mem_block_iff {σ : Fin (Fintype.card X) ≃ X} {L l₁ l₂ l₃ : List X} (hL : L = l₁ ++ l₂ ++ l₃)
    (hnd : L.Nodup) (hσ : ∀ x, ∃ h, L[((σ.symm x : Fin _) : ℕ)]'h = x) (x : X) :
    x ∈ l₂ ↔ l₁.length ≤ ((σ.symm x : Fin _) : ℕ) ∧ ((σ.symm x : Fin _) : ℕ) < l₁.length + l₂.length := by
  obtain ⟨h, hx⟩ := hσ x
  conv_lhs => rw [← hx]
  exact S4.getElem_mem_iff hL hnd h

/-- **A weighted split system is circular in the paper's sense (Definition 12) exactly when it is in the sense of
Bryant, Moulton, Spillner 2007**: the support `ω ≠ 0` of the paper is the support `ω > 0` of the source, for `ω ≥ 0`;
an interval `{x_p, …, x_q}`, `q < n`, of Definition 11 is a run of consecutive taxa, and the complement of a run holding
`x_n` is a run without it. -/
theorem isCircularWeighted_comp_splitToSource_iff {ω : External.BandeltDress1992.Split X → ℝ} (hω : ∀ S, 0 ≤ ω S) :
    IsCircularWeighted (ω ∘ splitToSource) ↔ External.BryantMoultonSpillner2007.IsCircularWeightFunction ω := by
  constructor
  · -- the interval `{x_p, …, x_q}` is the run `L[p], …, L[q]` of the listing `L = x_1, …, x_n`
    rintro ⟨σ, hσ⟩
    obtain ⟨L, hLdef⟩ : ∃ L, L = List.ofFn σ := ⟨_, rfl⟩
    have hlen : L.length = Fintype.card X := hLdef ▸ List.length_ofFn
    have hσL : ∀ x, ∃ h, L[((σ.symm x : Fin _) : ℕ)]'h = x := fun x =>
      ⟨hlen.symm ▸ (σ.symm x).isLt, by subst hLdef; simp⟩
    have hnd : L.Nodup := hLdef ▸ List.nodup_ofFn.2 σ.injective
    refine ⟨L, ⟨hnd, fun x => iff_of_true ?_ (mem_univ x)⟩, fun S hS => ?_⟩
    · exact hLdef ▸ List.mem_ofFn.2 ⟨σ.symm x, σ.apply_symm_apply x⟩
    have hS' : splitToSource.symm S ∈ (splitSupport (ω ∘ splitToSource) : Set (Split X)) :=
      mem_coe.2 (mem_filter.2 ⟨mem_univ _, by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (show 0 < ω S from hS).ne'⟩)
    obtain ⟨p, q, hpq, hq, hpqS⟩ := hσ _ hS'
    have hsplit : L = L.take p ++ (L.drop p).take (q + 1 - p) ++ (L.drop p).drop (q + 1 - p) := by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    have h₁ : (L.take p).length = p := by simp only [List.length_take, hlen]; omega
    have h₂ : ((L.drop p).take (q + 1 - p)).length = q + 1 - p := by
      simp only [List.length_take, List.length_drop, hlen]; omega
    refine ⟨(L.drop p).take (q + 1 - p), ⟨_, _, hsplit.symm⟩, fun h => ?_, ?_⟩
    · have := congrArg List.length h
      rw [h₂, List.length_nil] at this
      omega
    · have heq : ((L.drop p).take (q + 1 - p)).toFinset = orderInterval σ p q := by
        ext x
        simp only [List.mem_toFinset, S4.mem_block_iff hsplit hnd hσL x, h₁, h₂, orderInterval, mem_filter,
          mem_univ, true_and]
        omega
      rw [heq]
      exact hpqS
  · -- a run `L[p], …, L[q]` of the listing `L` is an interval, or its complement is one when `q` is the last position
    rintro ⟨L, ⟨hnd, hmem⟩, hL⟩
    have hall : ∀ x, x ∈ L := fun x => (hmem x).2 (mem_univ x)
    have hlen : L.length = Fintype.card X := by
      rw [← Fintype.card_fin L.length]
      exact Fintype.card_congr (List.Nodup.getEquivOfForallMemList L hnd hall)
    let σ : Fin (Fintype.card X) ≃ X :=
      (finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList L hnd hall)
    have hσL : ∀ x, ∃ h, L[((σ.symm x : Fin _) : ℕ)]'h = x := fun x => ⟨hlen.symm ▸ (σ.symm x).isLt, by
      conv_rhs => rw [← σ.apply_symm_apply x]
      rfl⟩
    refine ⟨σ, fun s hs => ?_⟩
    have hpos : 0 < ω (splitToSource s) :=
      lt_of_le_of_ne (hω _) (Ne.symm (mem_filter.1 (mem_coe.1 hs)).2)
    obtain ⟨l, ⟨a, b, hab⟩, hl, hls⟩ := hL (splitToSource s) hpos
    have hls' : l.toFinset ∈ s.val := hls
    have hsplit : L = a ++ l ++ b := hab.symm
    have hlens : a.length + l.length + b.length = Fintype.card X := by
      rw [← hlen, hsplit, List.length_append, List.length_append]
    have hl₁ : 1 ≤ l.length := List.length_pos_iff.2 hl
    have hblock := S4.mem_block_iff hsplit hnd hσL
    by_cases hlast : a.length + l.length < Fintype.card X
    · refine ⟨a.length, a.length + l.length - 1, by omega, by omega, ?_⟩
      convert hls' using 1
      ext x
      simp only [List.mem_toFinset, hblock x, orderInterval, mem_filter, mem_univ, true_and]
      omega
    · -- the run ends at the last taxon, and does not start at the first
      have ha : 1 ≤ a.length := by
        by_contra ha
        refine S4.univ_not_mem_val s ?_
        convert hls' using 1
        ext x
        have := (σ.symm x).isLt
        simp only [List.mem_toFinset, hblock x, mem_univ, true_iff]
        omega
      refine ⟨0, a.length - 1, by omega, by omega, ?_⟩
      convert S4.compl_mem_val hls' using 1
      ext x
      have := (σ.symm x).isLt
      simp only [List.mem_toFinset, hblock x, orderInterval, mem_filter, mem_univ, true_and, mem_compl]
      omega

/-! ### Step 4 -/

/-- **Step 4** (`item:NN`): "Use the NeighborNet Algorithm [Bryant2004] to determine a weighted circular split system
approximating the quartet distance" (lines 1696-1698). The weighted split systems of the paper that Neighbor-Net,
with the reduction coefficients `c` and the least squares weights `W d` on the input distance `d`, can return on `d`
(`External.BryantMoulton2004.IsNeighborNetOutput`), whatever the choices that the algorithm leaves open. The weights may
depend on the input, as those of weighted least squares do, `1/var(d_xy)` ((8) of Bryant, Moulton 2004); ordinary least
squares has `W d = 1`. -/
def step4 (c : ReductionCoeffs) (W : (X → X → ℝ) → X → X → ℝ) (d : X → X → ℝ) : Set (Split X → ℝ) :=
  {ω | IsNeighborNetOutput c (W d) d (ω ∘ splitToSource.symm)}

/-- **Step 4 on the distance of a weighted circular split system**: Neighbor-Net returns it, and only it, for least
squares weights positive at that distance. In the sources' terms (`splitDist_comp_splitToSource`,
`isCircularWeighted_comp_splitToSource_iff`) it is a circular split weight function, and this is
`External.BryantMoultonSpillner2007.isNeighborNetOutput_splitDist_iff`. -/
private theorem S4.step4_eq_singleton (c : ReductionCoeffs) {W : (X → X → ℝ) → X → X → ℝ} {d : X → X → ℝ}
    (hW : ∀ x y, x ≠ y → 0 < W d x y) {ω₀ : Split X → ℝ} (h₀ : IsWeightedSplitSystem ω₀)
    (hc₀ : IsCircularWeighted ω₀) (hd : splitDist ω₀ = d) : step4 c W d = {ω₀} := by
  have hcomp : (ω₀ ∘ splitToSource.symm) ∘ splitToSource = ω₀ := by
    funext s
    simp
  have hc₀' : External.BryantMoultonSpillner2007.IsCircularWeightFunction (ω₀ ∘ splitToSource.symm) := by
    rw [← isCircularWeighted_comp_splitToSource_iff (ω := ω₀ ∘ splitToSource.symm) fun S => h₀ _, hcomp]
    exact hc₀
  have hd' : d = External.BandeltDress1992.splitDist (ω₀ ∘ splitToSource.symm) := by
    rw [← splitDist_comp_splitToSource, hcomp, hd]
  ext ω
  have h := External.BryantMoultonSpillner2007.isNeighborNetOutput_splitDist_iff c hW
    (ω₀ := ω₀ ∘ splitToSource.symm) (fun S => h₀ _) hc₀' (ω ∘ splitToSource.symm)
  rw [← hd'] at h
  rw [Set.mem_singleton_iff, step4, Set.mem_ofPred_eq, h]
  constructor
  · intro h'
    funext s
    simpa using congrFun h' (splitToSource s)
  · rintro rfl
    rfl

/-- `ω_{N⁻}` is nonnegative: each quartet weight `w_T` is a sum of products of sizes of blocks, or `0`. -/
private theorem S4.omegaMinus_nonneg (N : RootedNetwork V E X) (s : Split X) : 0 ≤ omegaMinus N s :=
  sum_nonneg fun T _ => by
    unfold treeQuartetWeight
    split_ifs
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _
    · exact le_rfl

/-- **Step 4 on the theoretical distance**: Neighbor-Net on `d_{Q,N⁻}` (`networkDistance N`, which is
`Quartet.sourceDistance` by `Quartet.networkDistance_eq_sourceDistance`) returns `2^{-k} ω_{N⁻}`, and only it, for
least squares weights positive at that distance. By Theorem 23, `d_{Q,N⁻}` is the distance of `2^{-k} ω_{N⁻}`, which is
circular (`isCircularWeighted_omegaMinus`); Neighbor-Net returns it, and only it, by Bryant, Moulton, Spillner 2007
(`External.BryantMoultonSpillner2007.isNeighborNetOutput_splitDist_iff`: their Theorem 4.1, and the uniqueness of
Bandelt, Dress 1992).

The paper's proof of Theorem 36 leaves this step implicit. It shows that the quartet distance computed by NANUQ is
`d_{Q,N⁻}` ("It is enough to show that the `α_m` can be chosen so that with probability approaching 1 the quartet
distance computed in the NANUQ algorithm exactly agrees with the theoretical quartet distance", lines 1967-1970); the
weighted split system then comes from Step 4 on that distance (lines 1696-1698) and from the uniqueness of the weighted
split system of a circular distance (lines 939-940), which this theorem supplies. -/
theorem step4_networkDistance {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (c : ReductionCoeffs) {W : (X → X → ℝ) → X → X → ℝ}
    (hW : ∀ x y, x ≠ y → 0 < W (networkDistance N) x y) :
    step4 c W (networkDistance N) = {fun s => omegaMinus N s / 2 ^ (bigCycles N).card} := by
  set k := (bigCycles N).card
  have hk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsupp : splitSupport (fun s => omegaMinus N s / 2 ^ k) = splitSupport (omegaMinus N) := by
    ext s
    simp only [splitSupport, mem_filter, mem_univ, true_and, ne_eq, div_eq_zero_iff, hk, or_false]
  refine S4.step4_eq_singleton c hW (fun s => div_nonneg ?_ (by positivity)) ?_ ?_
  · exact S4.omegaMinus_nonneg N s
  · unfold IsCircularWeighted
    rw [hsupp]
    exact isCircularWeighted_omegaMinus hN hBin hLevel
  · funext x y
    have h23 := theorem23 hN hBin hLevel x y
    unfold splitDist at h23
    rw [Quartet.networkDistance_eq_sourceDistance hN hBin hLevel, splitDist, ← sum_div, h23]
    field_simp
    exact mul_comm _ _

/-- **What Step 4 returns on the theoretical distance**: a weighted circular split system for `N⁻` (Definition 14,
with support `𝒮(N⁻)`) whose distance is `d_{Q,N⁻}`, the one of Corollary 24, on any number of taxa but two
(`not_corollary24_of_card_eq_two`). The system of Corollary 24 is nonnegative and circular with distance `d_{Q,N⁻}`, so
Neighbor-Net returns it, and only it, by Bryant, Moulton, Spillner 2007, as in `step4_networkDistance`. -/
theorem step4_output {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : Fintype.card X ≠ 2) {c : ReductionCoeffs} {W : (X → X → ℝ) → X → X → ℝ}
    (hW : ∀ x y, x ≠ y → 0 < W (networkDistance N) x y)
    {ω : Split X → ℝ} (hω : ω ∈ step4 c W (networkDistance N)) :
    IsMinusWeighting N ω ∧ IsCircularWeighted ω ∧ splitDist ω = networkDistance N := by
  obtain ⟨ω', hω'm, hω'c, hω'd⟩ := corollary24 hN hBin hLevel hX
  have hd : splitDist ω' = networkDistance N := by
    funext x y
    rw [Quartet.networkDistance_eq_sourceDistance hN hBin hLevel, hω'd]
  rw [S4.step4_eq_singleton c hW hω'm.1 hω'c hd, Set.mem_singleton_iff] at hω
  subst hω
  exact ⟨hω'm, hω'c, hd⟩

/-! ### Theorem 36 through Step 4 -/

variable {N : RootedNetwork V E X} {θ : MetricData E}

/-- **Theorem 36 through Step 4** (`nanuq:theorem36`): under the hypotheses of `theorem36`, for the levels `α_m` it
gives, any `0 < β < 1`, the maximum likelihood selections, and Neighbor-Net with any reduction coefficients and least
squares weights positive off the diagonal, with probability tending to one Step 4 on `m` gene trees returns
`2^{-k} ω_{N⁻}`, and only it. On any number of taxa but two, it is the weighted circular split system for `N⁻` with
distance `d_{Q,N⁻}` (`step4_output`); on two taxa it is `0` (`not_corollary24_of_card_eq_two`). It is
`theorem36_output` for `step4` and `step4_networkDistance`. -/
theorem theorem36_step4 [Nonempty X] (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (hθ : N.IsMetric θ) (h32 : ThreeTwoTreelike N (nmscCF N θ 0)) (hcen : Tinnik.NoCentroidCF (nmscCF N θ 0)) :
    ∃ α : ℕ → ℝ, (∀ m, 0 < α m) ∧ (∀ m, 1 ≤ m → α m < 1) ∧ Tendsto α atTop (𝓝 0) ∧
      ∀ β : ℝ, 0 < β → β < 1 → ∀ mlT mlC : (QuartetTree X → ℝ) → Finset X → QuartetTree X,
        IsMaxCountSelection mlT → IsMinCountSelection mlC →
        ∀ (c : ReductionCoeffs) (W : (X → X → ℝ) → X → X → ℝ), (∀ d x y, x ≠ y → 0 < W d x y) →
        Tendsto (fun m => iidProb (geneTreeDist N θ 0) m fun ω =>
          step4 c W (nanuqDistance (classify mlT mlC (α m) β (quartetCount unroot ω))) =
            {fun s => omegaMinus N s / 2 ^ (bigCycles N).card}) atTop (𝓝 1) := by
  obtain ⟨α, hαpos, hαlt, hα₀, h⟩ := theorem36_output hN hBin hLevel hθ h32 hcen
  exact ⟨α, hαpos, hαlt, hα₀, fun β hβ hβ₁ mlT mlC hmlT hmlC c W hW =>
    h β hβ hβ₁ mlT mlC hmlT hmlC (step4 c W) _
      (step4_networkDistance hN hBin hLevel c (hW (networkDistance N)))⟩

end Nanuq
