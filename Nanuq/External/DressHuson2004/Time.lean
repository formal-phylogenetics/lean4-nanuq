module

public import Nanuq.External.DressHuson2004.Correctness
public import Cslib.Algorithms.Lean.TimeM
public import Nanuq.Basic.Planar.CombinatorialMap.Local

/-!
# Dress, Huson 2004: the running time of the Circular Network Algorithm

Algorithms 1 to 4 (`star`, `pathDarts`, `ladder`, `step`, `run`) as programs in CSLib's time monad `TimeM ℕ`, whose
steps are counted in a unit-cost model, the source counting "steps" without defining them: a read or a write of an entry
of a table, a comparison, an arithmetic operation each count one. The map is stored as the tables of `rot`, `rot⁻¹` and
`rev` on the darts, with a colour for each dart and the dart of each leaf; a change of the map costs the entries it
writes, which `CombinatorialMap.splitVertex` and `CombinatorialMap.insertEdge` keep to four darts for `rot` and two for
`rev` (`Nanuq/Basic/Planar/CombinatorialMap/Local.lean`).

* `starM`: **Algorithm 1**, the `2n` darts of the star written.
* `sortBySize`, `sortM`, `isProcessingOrder_sortBySize`: Algorithm 4 orders the nontrivial splits "by increasing size of
  the split part containing `x₁`": the sizes are computed in a pass over the taxa for each split, and the splits of
  each size `0, …, n` collected in a pass over the splits, `O(nk)` steps ("sort the nontrivial splits in `O(nk)`
  steps", proof of Lemma 2).
* `nextOutsideM`, `walkDartsM`, `pathDartsM`: **Algorithm 2**, the walk turning at each vertex from the dart of arrival
  to the first dart outside the skipped ones, three steps for each dart passed (a read of `rot`, a read of its mark
  and a comparison).
* `lemma1_time`: **Lemma 1**, the count: "Algorithm 2 finds a shortest path `P` from `ν(x_p)` to `ν(x_q)` in `O(n + k)`
  steps", `ν` being `λ` here: `O(h + n)` steps, `h ≤ k` the number of splits added before and incompatible with the new
  one. The proof of Lemma 1 bounds the edges of `P` by `k`; the path has one edge for each of the `h` splits (as in the
  proofs of Lemmas 2 and 3) and the edges `f_p`, `f_q`, so up to `k + 1` (`CNA.PathFacts.length`). As in the proof of
  Lemma 1, "we only skip over edges in the set of leaf edges `{f₁, …, f_n}`, skipping each such edge at most once and,
  thus, skipping `n` edges in total" (`CNA.PathFacts.skip`, the inner vertices being distinct).
* `stepM`: **Algorithm 3** along the path, a bounded number of steps at each inner vertex.
* `runM`, `runM_ret`: **Algorithm 4**, counted, computes `run` on the order of processing `sortBySize`.
* `lemma2`: **Lemma 2**: "Algorithm 4 requires at most `O(k² + nk)` steps", for `k` nontrivial splits: `O(k² + nk + n)`
  with the `O(n)` steps of Algorithm 1, which the source's `O(k² + nk)` leaves out when `k = 0`. The source's proof:
  the initial graph and the sort take `O(nk)` steps; the insertion of a split, `O(h + n)` steps for the path of
  Algorithm 2 and as many for the ladder, `h ≤ k` being the number of splits incompatible with it.

The source's Theorem 4 adds the coordinates of Algorithm 5 (Lemma 4, "Algorithm 5 runs in time bounded by the number of
edges of the graph"). The formalization's output is the map of Algorithm 4, which the realization theorem draws
(`exists_isDrawing`), so the count is that of Lemma 2.
-/

@[expose] public noncomputable section

open Finset Cslib.Algorithms.Lean
open scoped Classical

namespace External.DressHuson2004

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Algorithm 1 and the order of processing -/

/-- **Algorithm 1**, counted: for each of the `2n` darts of the star, its entries of `rot`, `rot⁻¹` and `rev` and its
colour, four steps; and the dart of each of the `n` leaves. -/
def starM (σ : Fin (Fintype.card X) ≃ X) : TimeM ℕ (State X) := do
  TimeM.tick (9 * Fintype.card X)
  pure (star σ)

/-- The order of processing by sizes: the splits of `L₀` whose side containing `x₁` has `0` taxa, then those with `1`,
…, then those with `n`. -/
def sortBySize (σ : Fin (Fintype.card X) ≃ X) (L₀ : List (Split X)) : List (Split X) :=
  (List.range (Fintype.card X + 1)).flatMap fun i => L₀.filter fun s => (homeSide σ s).card = i

/-- The order of processing, counted: the size `|S(x₁)|` of each split in a pass over the taxa (a test of membership
and an addition for each taxon), then, for each size `0, …, n`, a pass over the splits collecting those of that size
(a read and a comparison for each split, and an append for each split collected). -/
def sortM (σ : Fin (Fintype.card X) ≃ X) (L₀ : List (Split X)) : TimeM ℕ (List (Split X)) := do
  TimeM.tick (2 * Fintype.card X * L₀.length)
  TimeM.tick ((2 * Fintype.card X + 3) * L₀.length)
  pure (sortBySize σ L₀)

/-- **The sort gives an order of processing**: when `L₀` lists the nontrivial splits of `S`, once each, `sortBySize`
lists them by increasing size of the side containing `x₁`. -/
theorem isProcessingOrder_sortBySize (σ : Fin (Fintype.card X) ≃ X) {S : Set (Split X)} {L₀ : List (Split X)}
    (hnd : L₀.Nodup) (hmem : ∀ s, s ∈ L₀ ↔ s ∈ S ∧ ¬ IsTrivialSplit s) :
    IsProcessingOrder σ S (sortBySize σ L₀) := by
  have hcard : ∀ s : Split X, (homeSide σ s).card < Fintype.card X + 1 := fun s =>
    Nat.lt_succ_of_le (Finset.card_le_univ _)
  have hmemL : ∀ s, s ∈ sortBySize σ L₀ ↔ s ∈ L₀ := by
    intro s
    simp only [sortBySize, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, hcard s, h, rfl⟩⟩
  refine ⟨?_, fun s => (hmemL s).trans (hmem s), ?_⟩
  · rw [sortBySize, List.nodup_flatMap]
    refine ⟨fun i _ => hnd.filter _, List.pairwise_lt_range.imp fun {i j} hij s hs hs' => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hs hs'
    omega
  · rw [sortBySize, List.pairwise_flatMap]
    refine ⟨fun i _ => List.pairwise_of_forall_mem_list fun a ha b hb => ?_,
      List.pairwise_lt_range.imp fun {i j} hij a ha b hb => ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      omega
    · simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      omega

/-! ### Algorithm 2 -/

/-- The turn at a vertex from the dart `d` to the first dart after it, in the rotation, outside `skip`: for each of the
`returnTime` darts passed, a read of `rot`, a read of its mark and a comparison. -/
def nextOutsideM (M : CombinatorialMap ℕ) (skip : Set ℕ) (d : ℕ) : TimeM ℕ ℕ :=
  ⟨(M.rot ^ Equiv.Perm.returnTime M.rot skipᶜ d) d, 3 * Equiv.Perm.returnTime M.rot skipᶜ d⟩

/-- The walk of `walkDarts`, counted: at each dart, a comparison with the target and the write of the dart in the
path, then a read of `rev` and the turn to the next dart outside `skip`. -/
def walkDartsM (M : CombinatorialMap ℕ) (skip : Set ℕ) (target : ℕ) : ℕ → ℕ → TimeM ℕ (List ℕ)
  | 0, d => pure [d]
  | fuel + 1, d => do
    TimeM.tick 2
    if d = target then pure [d]
    else do
      TimeM.tick 1
      let d' ← nextOutsideM M skip (M.rev d)
      let rest ← walkDartsM M skip target fuel d'
      pure (d :: rest)

theorem walkDartsM_ret (M : CombinatorialMap ℕ) (skip : Set ℕ) (target fuel d : ℕ) :
    (walkDartsM M skip target fuel d).ret = walkDarts M skip target fuel d := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [walkDartsM, walkDarts]
    by_cases h : d = target
    · simp [h]
    · simp [h, ih, nextOutsideM]

/-- The walk lists at least its first dart. -/
private theorem walkDarts_ne_nil (M : CombinatorialMap ℕ) (skip : Set ℕ) (target : ℕ) :
    ∀ fuel d, walkDarts M skip target fuel d ≠ []
  | 0, d => by simp [walkDarts]
  | fuel + 1, d => by
    by_cases hd : d = target <;> simp [walkDarts, hd]

/-- The walk starts at its first dart. -/
private theorem walkDarts_getD_zero (M : CombinatorialMap ℕ) (skip : Set ℕ) (target : ℕ) :
    ∀ fuel d, (walkDarts M skip target fuel d).getD 0 0 = d
  | 0, d => rfl
  | fuel + 1, d => by
    by_cases hd : d = target <;> simp [walkDarts, hd]

/-- Each dart of the walk after the first is the turn from the reverse of the dart before it. -/
private theorem walkDarts_getD_succ (M : CombinatorialMap ℕ) (skip : Set ℕ) (target : ℕ) :
    ∀ fuel d j, j + 1 < (walkDarts M skip target fuel d).length →
      (walkDarts M skip target fuel d).getD (j + 1) 0 =
        (M.rot ^ Equiv.Perm.returnTime M.rot skipᶜ (M.rev ((walkDarts M skip target fuel d).getD j 0)))
          (M.rev ((walkDarts M skip target fuel d).getD j 0))
  | 0, d, j, h => by simp [walkDarts] at h
  | fuel + 1, d, j, h => by
    by_cases hd : d = target
    · simp [walkDarts, hd] at h
    · rw [walkDarts, ite_eq_right hd] at h ⊢
      rcases j with _ | j
      · rw [List.getD_cons_succ, List.getD_cons_zero, walkDarts_getD_zero]
      · rw [List.getD_cons_succ, List.getD_cons_succ]
        exact walkDarts_getD_succ M skip target fuel _ j (by simpa using h)

/-- The count of the walk: at each dart but the last, three steps and three for each dart that the turn passes; two
steps at the last. -/
private theorem walkDartsM_time_le (M : CombinatorialMap ℕ) (skip : Set ℕ) (target : ℕ) :
    ∀ fuel d, (walkDartsM M skip target fuel d).time ≤
      ∑ j ∈ Finset.range ((walkDarts M skip target fuel d).length - 1),
        (3 + 3 * Equiv.Perm.returnTime M.rot skipᶜ (M.rev ((walkDarts M skip target fuel d).getD j 0))) + 2
  | 0, d => by simp [walkDartsM, walkDarts]
  | fuel + 1, d => by
    by_cases hd : d = target
    · simp [walkDartsM, walkDarts, hd]
    · simp only [walkDartsM, walkDarts, hd, ite_false, nextOutsideM, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, walkDartsM_ret, List.length_cons, Nat.add_sub_cancel]
      generalize (M.rot ^ Equiv.Perm.returnTime M.rot skipᶜ (M.rev d)) (M.rev d) = d'
      have ih := walkDartsM_time_le M skip target fuel d'
      obtain ⟨m, hm⟩ : ∃ m, (walkDarts M skip target fuel d').length = m + 1 :=
        ⟨_, (Nat.sub_add_cancel (List.length_pos_of_ne_nil (walkDarts_ne_nil M skip target fuel d'))).symm⟩
      rw [hm, Nat.add_sub_cancel] at ih
      rw [hm, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      omega

/-- **Algorithm 2**, counted: the side `S'(x₁)` of `s` and its first and last positions `p`, `q`, in passes over the
taxa; the skipped darts `rev (leaf x)`, `x ≠ x_q`, marked, and their marks cleared after the walk (for each taxon the
test `pos σ x ≠ q`, reads of `σ`, `leaf` and `rev`, and a write, five steps, and as many to clear); the end darts
`leafAt σ st p` and `rev (leafAt σ st q)` (five reads); and the walk. -/
def pathDartsM (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) : TimeM ℕ (List ℕ) := do
  TimeM.tick (3 * Fintype.card X)
  TimeM.tick (10 * Fintype.card X + 5)
  walkDartsM st.map {d | ∃ x, pos σ x ≠ lastPos σ s ∧ d = st.map.rev (st.leaf x)}
    (st.map.rev (leafAt σ st (lastPos σ s))) st.next (leafAt σ st (firstPos σ s))

theorem pathDartsM_ret (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) :
    (pathDartsM σ st s).ret = pathDarts σ st s := by
  simp [pathDartsM, pathDarts, walkDartsM_ret]

/-- The count of Algorithm 2 by the length of the path: six steps for each dart of the path, three for each dart
skipped, the skipped darts being the inner darts of the edges `f_x` of the taxa strictly between `x_p` and `x_q`, each
skipped at most once; and the passes over the taxa. -/
private theorem pathDartsM_time_le_length (h3 : 3 ≤ Fintype.card X) {σ : Fin (Fintype.card X) ≃ X}
    {T : Set (Split X)} {st : State X} {s : Split X} (hI : CNA.Inv σ T st) (hS : CNA.StepHyp σ T s) :
    (pathDartsM σ st s).time ≤ 6 * (pathDarts σ st s).length + 16 * Fintype.card X := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have hF := CNA.pathFacts h3 hI hS hseg
  obtain ⟨hp, -, hqn⟩ := hF.bounds
  have hlen := hF.ladder.two_le
  set M := st.map
  set skip : Set ℕ := {d | ∃ x, pos σ x ≠ lastPos σ s ∧ d = st.map.rev (st.leaf x)}
  set P := pathDarts σ st s
  have hPw : P = walkDarts M skip (M.rev (leafAt σ st (lastPos σ s))) st.next (leafAt σ st (firstPos σ s)) := rfl
  set r : ℕ → ℕ := fun j => Equiv.Perm.returnTime M.rot skipᶜ (M.rev (P.getD j 0))
  set m := P.length - 1
  -- the passes over the taxa, and the walk
  have htime : (pathDartsM σ st s).time ≤ 13 * Fintype.card X + 5 + (∑ j ∈ Finset.range m, (3 + 3 * r j) + 2) := by
    have h : (walkDartsM M skip (M.rev (leafAt σ st (lastPos σ s))) st.next (leafAt σ st (firstPos σ s))).time ≤
        ∑ j ∈ Finset.range m, (3 + 3 * r j) + 2 :=
      walkDartsM_time_le M skip (M.rev (leafAt σ st (lastPos σ s))) st.next (leafAt σ st (firstPos σ s))
    have e : (pathDartsM σ st s).time = 3 * Fintype.card X + (10 * Fintype.card X + 5 +
        (walkDartsM M skip (M.rev (leafAt σ st (lastPos σ s))) st.next (leafAt σ st (firstPos σ s))).time) := rfl
    omega
  -- the walk turns from `rev d_j` to `d_{j+1}` after `r j > 0` darts, passing the darts strictly between them
  have hnext : ∀ j, j + 1 < P.length → P.getD (j + 1) 0 = (M.rot ^ r j) (M.rev (P.getD j 0)) :=
    fun j hj => walkDarts_getD_succ _ _ _ _ _ j hj
  have hpos : ∀ j, j + 1 < P.length → 0 < r j := by
    intro j hj
    by_contra h0
    apply hF.ladder.ne j hj
    rw [hnext j hj, show r j = 0 by omega, pow_zero, Equiv.Perm.one_apply]
  have hret : ∀ j, j + 1 < P.length →
      Equiv.Perm.returnTime M.rot {P.getD (j + 1) 0} (M.rev (P.getD j 0)) = r j := by
    intro j hj
    obtain ⟨hmem, hmin⟩ := Equiv.Perm.returnTime_spec_of_pos M.rot (s := skipᶜ) (x := M.rev (P.getD j 0))
      (hpos j hj)
    refine Equiv.Perm.returnTime_eq _ (hpos j hj) (by rw [hnext j hj]; rfl) fun i hi hir h => hmin i hi hir ?_
    rw [Set.mem_singleton_iff.1 h, hnext j hj]
    exact hmem
  -- the darts passed are distinct
  have hinj : ∀ j, j + 1 < P.length → ∀ i i', i < r j → i' < r j →
      (M.rot ^ i) (M.rev (P.getD j 0)) = (M.rot ^ i') (M.rev (P.getD j 0)) → i = i' := by
    intro j hj i i' hi hi' h
    obtain ⟨-, hmin⟩ := Equiv.Perm.returnTime_spec_of_pos M.rot (s := {P.getD (j + 1) 0})
      (x := M.rev (P.getD j 0)) (by rw [hret j hj]; exact hpos j hj)
    rw [hret j hj] at hmin
    have key : ∀ a b, a < b → b < r j → (M.rot ^ a) (M.rev (P.getD j 0)) ≠ (M.rot ^ b) (M.rev (P.getD j 0)) := by
      intro a b hab hb hab'
      apply hmin (r j - b + a) (by omega) (by omega)
      rw [Set.mem_singleton_iff, hnext j hj, pow_add, Equiv.Perm.mul_apply, hab', ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel hb.le]
    rcases lt_trichotomy i i' with h' | h' | h'
    · exact absurd h (key _ _ h' hi')
    · exact h'
    · exact absurd h.symm (key _ _ h' hi)
  -- the darts passed are the inner darts of the edges `f_x` strictly between `x_p` and `x_q`, each passed at most once
  set A : Finset (Σ _ : ℕ, ℕ) := (Finset.range m).sigma fun j => Finset.Ioo 0 (r j) with hA
  set B : Finset ℕ := (Finset.Ioo (firstPos σ s) (lastPos σ s)).image fun i => M.rev (leafAt σ st i) with hB
  have hAB : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun a => (M.rot ^ a.2) (M.rev (P.getD a.1 0))) ?_ ?_
    · rintro ⟨j, i⟩ ha
      simp only [hA, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range, Finset.mem_Ioo] at ha
      have hj : j + 1 < P.length := by omega
      obtain ⟨i', h1, h2, h3⟩ := hF.skip j hj _ ⟨i, ha.2.1, by rw [hret j hj]; exact ha.2.2, rfl⟩
      simp only [hB, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Ioo]
      exact ⟨i', ⟨h1, h2⟩, h3.symm⟩
    · rintro ⟨j, i⟩ ha ⟨j', i'⟩ ha' h
      simp only [hA, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range, Finset.mem_Ioo] at ha ha'
      have hj : j + 1 < P.length := by omega
      have hj' : j' + 1 < P.length := by omega
      -- both darts lie at `u_{j+1}` and at `u_{j'+1}`, which are distinct vertices unless `j = j'`
      have hv : M.SameVertex (P.getD (j + 1) 0) (P.getD (j' + 1) 0) := by
        have e1 : M.SameVertex (P.getD (j + 1) 0) ((M.rot ^ i) (M.rev (P.getD j 0))) :=
          Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm (hF.ladder.step j hj))
            (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
        have e2 : M.SameVertex (P.getD (j' + 1) 0) ((M.rot ^ i') (M.rev (P.getD j' 0))) :=
          Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm (hF.ladder.step j' hj'))
            (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
        have h' : (M.rot ^ i) (M.rev (P.getD j 0)) = (M.rot ^ i') (M.rev (P.getD j' 0)) := h
        rw [h'] at e1
        exact Equiv.Perm.SameCycle.trans e1 (Equiv.Perm.SameCycle.symm e2)
      obtain rfl : j = j' := by
        rcases lt_trichotomy j j' with hlt | heq | hlt
        · exact absurd hv (hF.ladder.distinct (j + 1) (j' + 1) (by omega) (by omega) hj')
        · exact heq
        · exact absurd (Equiv.Perm.SameCycle.symm hv) (hF.ladder.distinct (j' + 1) (j + 1) (by omega) (by omega) hj)
      rw [hinj j hj i i' ha.2.2 ha'.2.2 h]
  have hBc : B.card ≤ lastPos σ s - firstPos σ s - 1 := Finset.card_image_le.trans (Nat.card_Ioo _ _).le
  have hAc : A.card = ∑ j ∈ Finset.range m, (r j - 1) := by
    simp [hA, Finset.card_sigma, Nat.card_Ioo]
  have hsum : ∑ j ∈ Finset.range m, (3 + 3 * r j) = 6 * m + 3 * ∑ j ∈ Finset.range m, (r j - 1) := by
    have h : ∀ j ∈ Finset.range m, 3 + 3 * r j = 6 + 3 * (r j - 1) := fun j hj => by
      have := hpos j (by rw [Finset.mem_range] at hj; omega)
      omega
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Finset.mul_sum, mul_comm]
  omega

/-- **Lemma 1** of Dress, Huson 2004, the count: "Algorithm 2 finds a shortest path `P` from `ν(x_p)` to `ν(x_q)` in
`O(n + k)` steps". As in the source's proofs of Lemmas 1 and 2, the path has one edge for each of the `h` splits added
before `s` and incompatible with it, and the edges `f_p` and `f_q` (`CNA.PathFacts.length`), and the walk skips only
the inner darts of the edges `f_x`, each at most once: `O(h + n)` steps, with `h ≤ k`. The proof of Lemma 1 bounds the
edges of `P` by `k`, where the path can have `k + 1`. -/
theorem lemma1_time (h3 : 3 ≤ Fintype.card X) {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X}
    {s : Split X} (hI : CNA.Inv σ T st) (hS : CNA.StepHyp σ T s) :
    (pathDartsM σ st s).time ≤ 6 * (2 + {t | t ∈ T ∧ ¬ t.Compatible s}.ncard) + 16 * Fintype.card X := by
  obtain ⟨seg, hseg⟩ := hI.outer
  rw [← (CNA.pathFacts h3 hI hS hseg).length]
  exact pathDartsM_time_le_length h3 hI hS

/-! ### Algorithms 3 and 4 -/

/-- **Algorithms 2 and 3**, counted: the path, then, at each of its `g` inner vertices, the corner `y_j` read from the
map before any change and stored (reads of `P[j]`, `rev`, `rot⁻¹`, `P[j+1]`, a write), the split of the vertex
(`splitAt`: a comparison, the old entries `rot y`, `rot z` read, and the entries of `rot`, `rot⁻¹` and `rev` that
`CombinatorialMap.splitVertex` writes), the inserted edge `e'_i` (`insertAt`: its corner, the old entries of `rot`
read, and the entries written), the names of the four numbers reserved for the vertex (`nx + 4j`, …, `nx + 4j + 3`),
and their colours (the colour of `e_i` read from `P[i]`), at most `44` steps for each dart of the path. The count of
the step is that of the path and these steps, the path being a list of numbers and the state one over the taxa. -/
def stepM (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) : TimeM ℕ (State X) :=
  let P := pathDartsM σ st s
  ⟨{ map := ladder st.map P.ret st.next
     color := fun k =>
       if st.next ≤ k ∧ k < st.next + 4 * (P.ret.length - 1) then
         (if (k - st.next) % 4 < 2 then some s else st.color (P.ret.getD ((k - st.next) / 4 + 1) 0))
       else st.color k
     leaf := st.leaf
     next := st.next + 4 * (P.ret.length - 1) },
    P.time + 44 * P.ret.length⟩

theorem stepM_ret (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) :
    (stepM σ st s).ret = step σ st s := by
  simp [stepM, step, pathDartsM_ret]

/-- A loop over a list computes the fold of the values. -/
private theorem ret_foldlM_timeM {β α : Type*} (f : β → α → TimeM ℕ β) (b : β) (l : List α) :
    (l.foldlM f b).ret = l.foldl (fun b a => (f b a).ret) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [List.foldlM_cons, ih]

/-- **Algorithm 4**, counted: the order of processing, Algorithm 1, and Algorithms 2 and 3 for each split in turn. -/
def runM (σ : Fin (Fintype.card X) ≃ X) (L₀ : List (Split X)) : TimeM ℕ (State X) := do
  let L ← sortM σ L₀
  let st ← starM σ
  L.foldlM (stepM σ) st

/-- The program computes Algorithm 4 on the order of processing `sortBySize σ L₀`. -/
theorem runM_ret (σ : Fin (Fintype.card X) ≃ X) (L₀ : List (Split X)) :
    (runM σ L₀).ret = run σ (sortBySize σ L₀) := by
  simp only [runM, sortM, starM, TimeM.ret_bind, TimeM.ret_pure, ret_foldlM_timeM, stepM_ret]
  rfl

/-- **Lemma 2** of Dress, Huson 2004: "Suppose we are given `X = {x₁, …, x_n}` and a set of nontrivial `X`-splits
`Σ^I = {S₁, …, S_k}` that is circular with respect to the ordering `(x₁, …, x_n)`. Algorithm 4 requires at most
`O(k² + nk)` steps", here with the `9n` steps of Algorithm 1, for `L₀` listing the `k` nontrivial splits of `S` once
each. As in the source's proof, each split costs `O(n + k)` steps, the path of Algorithm 2 having at most `k + 1`
darts. -/
theorem lemma2 (h3 : 3 ≤ Fintype.card X) {σ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)}
    (hσ : IsCircularFor σ S) {L₀ : List (Split X)} (hnd : L₀.Nodup)
    (hmem : ∀ s, s ∈ L₀ ↔ s ∈ S ∧ ¬ IsTrivialSplit s) :
    (runM σ L₀).time ≤ 110 * (L₀.length ^ 2 + Fintype.card X * L₀.length + Fintype.card X) := by
  have hL := isProcessingOrder_sortBySize σ hnd hmem
  have hLk : (sortBySize σ L₀).length = L₀.length :=
    ((List.perm_ext_iff_of_nodup hL.1 hnd).2 fun s => by rw [hL.2.1 s, hmem s]).length_eq
  -- a step after the splits `T` costs the path of Algorithm 2 and `44` steps for each of its darts
  have hstep : ∀ {T : Set (Split X)} {st : State X} {s : Split X}, CNA.Inv σ T st → CNA.StepHyp σ T s →
      (stepM σ st s).time ≤ 50 * (2 + {t | t ∈ T ∧ ¬ t.Compatible s}.ncard) + 16 * Fintype.card X := by
    intro T st s hI hS
    obtain ⟨seg, hseg⟩ := hI.outer
    have hlen := (CNA.pathFacts h3 hI hS hseg).length
    have h1 := lemma1_time h3 hI hS
    simp only [stepM, pathDartsM_ret]
    rw [hlen]
    omega
  -- the steps over a prefix of the order of processing, each after fewer than `k = |L₀|` splits
  have hfold : ∀ l : List (Split X), l.Nodup → (∀ s ∈ l, ¬ IsTrivialSplit s ∧ IsIntervalRealizable σ s) →
      l.Pairwise (fun s t => (homeSide σ s).card ≤ (homeSide σ t).card) → l.length ≤ L₀.length →
      (l.foldlM (stepM σ) (star σ)).time ≤ l.length * (50 * (L₀.length + 1) + 16 * Fintype.card X) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intros; simp
    | append_singleton l s ih =>
      intro hnd' hsplits hpw hlk
      rw [List.nodup_append] at hnd'
      rw [List.pairwise_append] at hpw
      rw [List.length_append, List.length_singleton] at hlk ⊢
      have hsl : ∀ t ∈ l, ¬ IsTrivialSplit t ∧ IsIntervalRealizable σ t :=
        fun t ht => hsplits t (List.mem_append_left _ ht)
      have hs := hsplits s (List.mem_append_right _ (List.mem_singleton_self s))
      have hI : CNA.Inv σ {t | t ∈ l} (run σ l) :=
        CNA.inv_run h3 (S := {t | t ∈ l}) (fun t ht => (hsl t ht).2)
          ⟨hnd'.1, fun t => ⟨fun h => ⟨h, (hsl t h).1⟩, fun h => h.1⟩, hpw.1⟩
      have hS : CNA.StepHyp σ {t | t ∈ l} s :=
        ⟨hs.1, hs.2, fun h => hnd'.2.2 s h s (List.mem_singleton_self s) rfl,
          fun t ht => hpw.2.2 t ht s (List.mem_singleton_self s)⟩
      have h1 := ih hnd'.1 hsl hpw.1 (by omega)
      have h2 := hstep hI hS
      -- the splits incompatible with `s` are among the `|l| < k` splits before it
      have hh : {t | t ∈ {t | t ∈ l} ∧ ¬ t.Compatible s}.ncard ≤ l.length :=
        calc {t | t ∈ {t | t ∈ l} ∧ ¬ t.Compatible s}.ncard
            ≤ (↑l.toFinset : Set (Split X)).ncard :=
              Set.ncard_le_ncard (fun t ht => by simpa using ht.1) (Finset.finite_toSet _)
          _ = l.toFinset.card := Set.ncard_coe_finset _
          _ ≤ l.length := List.toFinset_card_le l
      have hret : (l.foldlM (stepM σ) (star σ)).ret = run σ l := by
        rw [ret_foldlM_timeM]
        simp only [stepM_ret]
        rfl
      rw [List.foldlM_append, TimeM.time_bind, hret]
      simp only [List.foldlM_cons, List.foldlM_nil, TimeM.time_bind, TimeM.time_pure]
      rw [Nat.add_mul, one_mul]
      omega
  have hfL := hfold (sortBySize σ L₀) hL.1
    (fun s hs => ⟨((hL.2.1 s).1 hs).2, hσ s ((hL.2.1 s).1 hs).1⟩) hL.2.2 hLk.le
  rw [hLk] at hfL
  -- the sort, Algorithm 1, and the steps
  simp only [runM, sortM, starM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_pure]
  have hkk : L₀.length ≤ L₀.length ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self _
  nlinarith

end External.DressHuson2004
