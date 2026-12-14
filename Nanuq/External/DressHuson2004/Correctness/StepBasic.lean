module

public import Nanuq.External.DressHuson2004.Correctness.Path

/-!
# The step of the induction: darts, colours, simplicity, planarity and the number of darts

One step of Algorithm 4 (`step`: Algorithms 2 and 3 for the split `s`) keeps the parts of the invariant `Inv` that
concern the darts and their colours, the simple graph and planarity. A split compatible with all others colours a
single edge: `s` when `g = 1`, and the others are not on the path, which carries the splits incompatible with `s`
(`PathFacts.color_iff`), so they get no copy. The step adds `4g - 2` darts, one rung `f_{j+1}` for
each `j < g` and one copy `e'_{j+1}` for each `j + 1 < g`, where `g - 1` splits of `T` are incompatible with `s`
(`PathFacts.length`), so that the count `2(|Σ| + |incPairs T|)` goes on (the count of the proof of Lemma 3: "the path
`P` computed in Algorithm 4 contains precisely one edge for each processed split `S_i` that is incompatible with the
current split `S_t`").

The vertices after the ladder are those of `sameVertex_ladder_iff`. No new edge is a loop: a rung joins `u_{j+1}` to
`u'_{j+1}`, a copy joins `u'_{j+1}` to `u'_{j+2}`, and an old edge keeps ends over different vertices. No two edges are
parallel: two old edges were not, a rung is the only edge between `u_{j+1}` and `u'_{j+1}`, and an edge parallel to the
copy `e'_{j+1}` would be an edge `l` at `u_{j+1}` to `u_{j+2}`, which `PathFacts.chord` excludes. Planarity is
`isPlanar_toFin_ladder`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

/-! ### Darts of a map -/

section Map

variable {M : CombinatorialMap ℕ}

/-- The other dart of an edge is a dart. -/
private theorem rev_mem_darts {k : ℕ} (hk : k ∈ M.darts) : M.rev k ∈ M.darts := by
  intro h
  rw [M.rev_rev] at h
  exact hk h.symm

/-- A point at the vertex of a dart is a dart. -/
private theorem mem_darts_of_sameVertex {a b : ℕ} (hab : M.SameVertex a b) (ha : a ∈ M.darts) : b ∈ M.darts := by
  by_contra hb
  have hfix : M.rot b = b := M.rot_eq_self b (by simpa [CombinatorialMap.darts] using hb)
  exact hb (Equiv.Perm.SameCycle.eq_of_right hab hfix ▸ ha)

end Map

/-! ### The darts and the vertices after the ladder

The darts of the map are below `nx`; the new darts `α_j = nx + 4j`, `β_j = nx + 4j + 1`, `γ_j = nx + 4j + 2`,
`δ_j = nx + 4j + 3` are numbered from `nx` on. By `sameVertex_ladder_iff`, two old darts at one vertex after the ladder
were at one vertex before it; a new dart is at `u_{j+1}` (`α_j`) or at `u'_{j+1}` (`β_j`, `γ_j`, `δ_{j-1}`), and an old
dart at `u'_{j+1}` is one of the darts `l₁, …, l_h` strictly between `d_{j+1}` and `rev d_j`. -/

section Ladder

variable {M : CombinatorialMap ℕ} {P : List ℕ} {nx : ℕ}

/-- The darts of `M` are below `nx`. -/
private theorem lt_of_mem_darts (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ M.darts) : k < nx := by
  by_contra hlt
  exact hk (h.free k (not_lt.1 hlt))

/-- The darts of the path are darts. -/
private theorem getD_mem_darts (h : LadderHyp M P nx) {j : ℕ} (hj : j < P.length) : P.getD j 0 ∈ M.darts :=
  h.mem _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj)

/-- A dart of `M` is at no vertex of a number from `nx` on. -/
private theorem not_sameVertex_of_le (h : LadderHyp M P nx) {k k' : ℕ} (hk : k < nx) (hk' : nx ≤ k') :
    ¬ M.SameVertex k k' := fun hv => by
  have := Equiv.Perm.SameCycle.eq_of_right hv (M.rot_eq_self k' (h.free k' hk'))
  omega

/-- A point strictly between `x` and `y` on the cycle of `f` through `x` is on that cycle. -/
private theorem sameCycle_of_mem_between {f : Equiv.Perm ℕ} {x y z : ℕ} (hz : z ∈ f.between x y) :
    f.SameCycle x z := by
  obtain ⟨i, -, -, rfl⟩ := hz
  exact ⟨i, by rw [zpow_natCast]⟩

/-- The darts strictly between `rev d_j` and `d_{j+1}` are at `u_{j+1}`. -/
private theorem sameVertex_of_mem_betweenA (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {k : ℕ}
    (hk : k ∈ M.rot.between (M.rev (P.getD j 0)) (P.getD (j + 1) 0)) : M.SameVertex (P.getD (j + 1) 0) k :=
  Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm (h.step j hj)) (sameCycle_of_mem_between hk)

/-- The darts strictly between `d_{j+1}` and `rev d_j` are at `u_{j+1}`. -/
private theorem sameVertex_of_mem_betweenB {j : ℕ} {k : ℕ}
    (hk : k ∈ M.rot.between (P.getD (j + 1) 0) (M.rev (P.getD j 0))) : M.SameVertex (P.getD (j + 1) 0) k :=
  sameCycle_of_mem_between hk

/-- The darts strictly between `rev d_j` and `d_{j+1}` are darts of `M`. -/
private theorem lt_of_mem_betweenA (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {k : ℕ}
    (hk : k ∈ M.rot.between (M.rev (P.getD j 0)) (P.getD (j + 1) 0)) : k < nx :=
  lt_of_mem_darts h (mem_darts_of_sameVertex (sameVertex_of_mem_betweenA h hj hk) (getD_mem_darts h hj))

/-- The darts strictly between `d_{j+1}` and `rev d_j` are darts of `M`. -/
private theorem lt_of_mem_betweenB (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {k : ℕ}
    (hk : k ∈ M.rot.between (P.getD (j + 1) 0) (M.rev (P.getD j 0))) : k < nx :=
  lt_of_mem_darts h (mem_darts_of_sameVertex (sameVertex_of_mem_betweenB hk) (getD_mem_darts h hj))

/-- An old dart that stays at `u_{j+1}` was at `u_{j+1}`. -/
private theorem sameVertex_of_mem_ladA (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {k : ℕ}
    (hk : k ∈ ladA M P nx j) (hlt : k < nx) : M.SameVertex (P.getD (j + 1) 0) k := by
  simp only [ladA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with (rfl | rfl | rfl) | hk
  · exact Equiv.Perm.SameCycle.symm (h.step j hj)
  · exact Equiv.Perm.SameCycle.refl _ _
  · omega
  · exact sameVertex_of_mem_betweenA h hj hk

/-- The only new dart at `u_{j+1}` is `α_j`. -/
private theorem eq_of_mem_ladA (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {k : ℕ}
    (hk : k ∈ ladA M P nx j) (hle : nx ≤ k) : k = nx + 4 * j := by
  simp only [ladA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with (rfl | rfl | rfl) | hk
  · have := lt_of_mem_darts h (rev_mem_darts (getD_mem_darts h (by omega : j < P.length)))
    omega
  · have := lt_of_mem_darts h (getD_mem_darts h hj)
    omega
  · rfl
  · have := lt_of_mem_betweenA h hj hk
    omega

/-- An old dart at the new vertex `u'_{j+1}` is one of `l₁, …, l_h`. -/
private theorem mem_betweenB_of_mem_ladB {j : ℕ} {k : ℕ} (hk : k ∈ ladB M P nx j) (hlt : k < nx) :
    k ∈ M.rot.between (P.getD (j + 1) 0) (M.rev (P.getD j 0)) := by
  simp only [ladB, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hk
  rcases hk with ((hk | hk) | hk) | hk
  · exact hk
  · omega
  · omega
  · omega

/-- The new darts at `u'_{j+1}` are `β_j`, `δ_{j-1}` and `γ_j`. -/
private theorem eq_of_mem_ladB (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {k : ℕ}
    (hk : k ∈ ladB M P nx j) (hle : nx ≤ k) :
    k = nx + 4 * j + 1 ∨ (0 < j ∧ k = nx + 4 * (j - 1) + 3) ∨ (j + 2 < P.length ∧ k = nx + 4 * j + 2) := by
  simp only [ladB, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hk
  rcases hk with ((hk | hk) | hk) | hk
  · have := lt_of_mem_betweenB h hj hk
    omega
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr hk)

/-- The darts of `M` are darts after the ladder. -/
private theorem mem_ladder_darts (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ M.darts) : k ∈ (ladder M P nx).darts := by
  rw [ladder_darts h]
  exact Or.inl hk

/-- A dart below `nx` after the ladder is a dart of `M`. -/
private theorem mem_darts_of_ladder (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hlt : k < nx) : k ∈ M.darts := by
  rw [ladder_darts h] at hk
  rcases hk with hk | ⟨hle, -⟩
  · exact hk
  · omega

/-- The new darts: `α_j, β_j` for `j < g`, `γ_j, δ_j` for `j + 1 < g`. -/
private theorem mem_ladder_darts_new (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hle : nx ≤ k) : k < nx + 4 * (P.length - 1) ∧ ((k - nx) % 4 < 2 ∨ (k - nx) / 4 + 2 < P.length) := by
  rw [ladder_darts h] at hk
  rcases hk with hk | ⟨-, hk⟩
  · have := lt_of_mem_darts h hk
    omega
  · exact hk

/-- The reversal of the new darts: `α_j ↔ β_j` and `γ_j ↔ δ_j`. -/
private theorem ladder_rev_new (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ (ladder M P nx).darts) (hle : nx ≤ k) :
    (ladder M P nx).rev k = k + 1 - 2 * ((k - nx) % 2) := by
  obtain ⟨hlt, hcase⟩ := mem_ladder_darts_new h hk hle
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ k = nx + 4 * j + r :=
    ⟨(k - nx) / 4, (k - nx) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · rw [Nat.add_zero, ladder_rev_alpha h (by omega)]
    omega
  · rw [ladder_rev_beta h (by omega)]
    omega
  · rw [ladder_rev_gamma h (by omega)]
    omega
  · rw [ladder_rev_delta h (by omega)]
    omega

/-- The vertex of a new dart `nx + m`, numbered: `2j` for `u_{j+1}`, which has `α_j`, and `2j + 1` for `u'_{j+1}`,
which has `β_j`, `γ_j` and `δ_{j-1}`. -/
private def newVtx (nx k : ℕ) : ℕ := 2 * ((k - nx + 1) / 4) + ((k - nx) % 4 + 3) / 4

/-- A new dart is determined by the vertex numbers of its two ends. -/
private theorem newVtx_inj {nx k k' : ℕ} (hle : nx ≤ k) (hle' : nx ≤ k') (e1 : newVtx nx k = newVtx nx k')
    (e2 : newVtx nx (k + 1 - 2 * ((k - nx) % 2)) = newVtx nx (k' + 1 - 2 * ((k' - nx) % 2))) : k = k' := by
  obtain ⟨m, rfl⟩ : ∃ m, k = nx + m := ⟨k - nx, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', k' = nx + m' := ⟨k' - nx, by omega⟩
  simp only [newVtx, Nat.add_sub_cancel_left] at e1 e2
  obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < 4 ∧ m = 4 * a + r := ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨b, r', hr', rfl⟩ : ∃ b r', r' < 4 ∧ m' = 4 * b + r' :=
    ⟨m' / 4, m' % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3) with rfl | rfl | rfl | rfl <;>
  omega

/-- Two new darts at one vertex after the ladder have the same vertex number. -/
private theorem newVtx_eq (h : LadderHyp M P nx) {k k' : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hk' : k' ∈ (ladder M P nx).darts) (hle : nx ≤ k) (hle' : nx ≤ k') (hv : (ladder M P nx).SameVertex k k') :
    newVtx nx k = newVtx nx k' := by
  rcases (sameVertex_ladder_iff h hk hk').1 hv with ⟨hlt, -, -⟩ | ⟨j, hj, hA, hA'⟩ | ⟨j, hj, hB, hB'⟩
  · omega
  · rw [eq_of_mem_ladA h hj hA hle, eq_of_mem_ladA h hj hA' hle']
  · have := eq_of_mem_ladB h hj hB hle
    have := eq_of_mem_ladB h hj hB' hle'
    unfold newVtx
    omega

/-- **The vertex projection** on the old darts: two darts of `M` at one vertex after the ladder were at one vertex of
`M`. -/
private theorem sameVertex_of_ladder (h : LadderHyp M P nx) {k k' : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hk' : k' ∈ (ladder M P nx).darts) (hlt : k < nx) (hlt' : k' < nx) (hv : (ladder M P nx).SameVertex k k') :
    M.SameVertex k k' := by
  rcases (sameVertex_ladder_iff h hk hk').1 hv with ⟨-, -, hv⟩ | ⟨j, hj, hA, hA'⟩ | ⟨j, hj, hB, hB'⟩
  · exact hv
  · exact Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm (sameVertex_of_mem_ladA h hj hA hlt))
      (sameVertex_of_mem_ladA h hj hA' hlt')
  · exact Equiv.Perm.SameCycle.trans
      (Equiv.Perm.SameCycle.symm (sameVertex_of_mem_betweenB (mem_betweenB_of_mem_ladB hB hlt)))
      (sameVertex_of_mem_betweenB (mem_betweenB_of_mem_ladB hB' hlt'))

/-- An old dart at the vertex of a new dart after the ladder: at `u_{j+1}` with `α_j`, where it was, or at `u'_{j+1}`,
as one of `l₁, …, l_h`. -/
private theorem sameVertex_ladder_old_new (h : LadderHyp M P nx) {k k' : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hk' : k' ∈ (ladder M P nx).darts) (hlt : k < nx) (hle' : nx ≤ k') (hv : (ladder M P nx).SameVertex k k') :
    ∃ j, j + 1 < P.length ∧ ((k' = nx + 4 * j ∧ M.SameVertex (P.getD (j + 1) 0) k) ∨
      (newVtx nx k' = 2 * j + 1 ∧ k ∈ M.rot.between (P.getD (j + 1) 0) (M.rev (P.getD j 0)))) := by
  rcases (sameVertex_ladder_iff h hk hk').1 hv with ⟨-, -, hv⟩ | ⟨j, hj, hA, hA'⟩ | ⟨j, hj, hB, hB'⟩
  · exact absurd hv (not_sameVertex_of_le h hlt hle')
  · exact ⟨j, hj, Or.inl ⟨eq_of_mem_ladA h hj hA' hle', sameVertex_of_mem_ladA h hj hA hlt⟩⟩
  · refine ⟨j, hj, Or.inr ⟨?_, mem_betweenB_of_mem_ladB hB hlt⟩⟩
    have := eq_of_mem_ladB h hj hB' hle'
    unfold newVtx
    omega

end Ladder

/-! ### Compatibility and the counts of splits -/

section Splits

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Compatibility of splits is symmetric. -/
private theorem compatible_comm {a b : Split X} (h : a.Compatible b) : b.Compatible a := by
  obtain ⟨A, hA, B, hB, hAB⟩ := h
  exact ⟨B, hB, A, hA, hAB.symm⟩

/-- A split is compatible with itself. -/
private theorem compatible_self (a : Split X) : a.Compatible a := by
  obtain ⟨A, -, -, hA⟩ := a.2
  refine ⟨A, ?_, Aᶜ, ?_, disjoint_compl_right⟩
  · rw [hA]
    exact Finset.mem_insert_self _ _
  · rw [hA]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- A split of `withTrivial T` is one of `withTrivial (insert s T)`. -/
private theorem mem_withTrivial_insert {T : Set (Split X)} {s c : Split X} (hc : c ∈ withTrivial T) :
    c ∈ withTrivial (insert s T) := by
  rcases hc with hc | hc
  · exact Or.inl (Set.mem_insert_of_mem _ hc)
  · exact Or.inr hc

/-- The ordered pairs of incompatible splits of `T` and `s`: those of `T`, and `(s, t)` and `(t, s)` for the splits `t`
of `T` incompatible with `s`. -/
private theorem incPairs_insert {T : Set (Split X)} {s : Split X} :
    incPairs (insert s T) = incPairs T ∪ ((fun t => (s, t)) '' {t | t ∈ T ∧ ¬ t.Compatible s} ∪
      (fun t => (t, s)) '' {t | t ∈ T ∧ ¬ t.Compatible s}) := by
  ext ⟨a, b⟩
  simp only [incPairs, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_insert_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, hab⟩
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd (compatible_self _) hab
    · exact Or.inr (Or.inl ⟨b, ⟨hb, fun h => hab (compatible_comm h)⟩, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ⟨ha, hab⟩, rfl, rfl⟩)
    · exact Or.inl ⟨ha, hb, hab⟩
  · rintro (⟨ha, hb, hab⟩ | ⟨t, ⟨ht, hts⟩, rfl, rfl⟩ | ⟨t, ⟨ht, hts⟩, rfl, rfl⟩)
    · exact ⟨Or.inr ha, Or.inr hb, hab⟩
    · exact ⟨Or.inl rfl, Or.inr ht, fun h => hts (compatible_comm h)⟩
    · exact ⟨Or.inr ht, Or.inl rfl, hts⟩

/-- Adding a new split `s` adds two ordered pairs of incompatible splits for each split of `T` incompatible with `s`. -/
private theorem ncard_incPairs_insert {T : Set (Split X)} {s : Split X} (hs : s ∉ T) :
    (incPairs (insert s T)).ncard = (incPairs T).ncard + 2 * {t | t ∈ T ∧ ¬ t.Compatible s}.ncard := by
  rw [incPairs_insert, Set.ncard_union_eq, Set.ncard_union_eq, Set.ncard_image_of_injective,
    Set.ncard_image_of_injective]
  · omega
  · exact fun a b hab => (Prod.ext_iff.1 hab).1
  · exact fun a b hab => (Prod.ext_iff.1 hab).2
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ⟨ht, -⟩, rfl⟩ ⟨t', ⟨ht', -⟩, he⟩
    simp only [Prod.mk.injEq] at he
    exact hs (he.1 ▸ ht')
  · refine Set.disjoint_left.2 ?_
    rintro ⟨a, b⟩ ⟨ha, hb, -⟩ (⟨t, -, he⟩ | ⟨t, -, he⟩)
    · simp only [Prod.mk.injEq] at he
      exact hs (he.1 ▸ ha)
    · simp only [Prod.mk.injEq] at he
      exact hs (he.2 ▸ hb)

end Splits

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X}
  {s : Split X}

/-! ### The state after the step -/

/-- The map after the step is the ladder along the path. -/
private theorem step_map : (step σ st s).map = ladder st.map (pathDarts σ st s) st.next := rfl

/-- The counter after the step. -/
private theorem step_next : (step σ st s).next = st.next + 4 * ((pathDarts σ st s).length - 1) := rfl

/-- The colours of the old darts stay. -/
private theorem step_color_old {k : ℕ} (hk : k < st.next) : (step σ st s).color k = st.color k := by
  show (if _ then _ else _) = _
  rw [ite_eq_right (by omega)]

/-- The colours of the new darts: `s` for the rungs, that of `e_{j+1}` for its copy. -/
private theorem step_color_new {k : ℕ} (hle : st.next ≤ k) (hlt : k < st.next + 4 * ((pathDarts σ st s).length - 1)) :
    (step σ st s).color k = if (k - st.next) % 4 < 2 then some s
      else st.color ((pathDarts σ st s).getD ((k - st.next) / 4 + 1) 0) := by
  show (if _ then _ else _) = _
  rw [ite_eq_left ⟨hle, hlt⟩]

/-- The new split is not among the splits represented before the step. -/
private theorem not_mem_withTrivial (hS : StepHyp σ T s) : s ∉ withTrivial T :=
  fun hs => hs.elim hS.not_mem hS.nontrivial

/-- The darts after the step are below the new counter. -/
theorem lt_next_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, k < (step σ st s).next := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have h := (pathFacts h3 hI hS hseg).ladder
  intro k hk
  rw [step_map, ladder_darts h] at hk
  rw [step_next]
  rcases hk with hk | ⟨-, hk, -⟩
  · have := hI.lt_next k hk
    omega
  · exact hk

/-- Each dart after the step has a colour, `s` for the rungs, that of `e_{j+1}` for the copy `e'_{j+1}`. -/
theorem color_mem_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ∃ c, (step σ st s).color k = some c ∧ c ∈ withTrivial (insert s T) := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have h := (pathFacts h3 hI hS hseg).ladder
  intro k hk
  rw [step_map] at hk
  by_cases hlt : k < st.next
  · obtain ⟨c, hc, hcT⟩ := hI.color_mem k (mem_darts_of_ladder h hk hlt)
    exact ⟨c, by rw [step_color_old hlt, hc], mem_withTrivial_insert hcT⟩
  · obtain ⟨hlt', hcase⟩ := mem_ladder_darts_new h hk (not_lt.1 hlt)
    rw [step_color_new (not_lt.1 hlt) hlt']
    split_ifs with hr
    · exact ⟨s, rfl, Or.inl (Set.mem_insert _ _)⟩
    · obtain ⟨c, hc, hcT⟩ := hI.color_mem _ (getD_mem_darts h (j := (k - st.next) / 4 + 1) (by omega))
      exact ⟨c, hc, mem_withTrivial_insert hcT⟩

/-- The two darts of an edge have its colour after the step. -/
theorem color_rev_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, (step σ st s).color ((step σ st s).map.rev k) = (step σ st s).color k := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have h := (pathFacts h3 hI hS hseg).ladder
  intro k hk
  rw [step_map] at hk ⊢
  by_cases hlt : k < st.next
  · have hkM := mem_darts_of_ladder h hk hlt
    rw [ladder_rev_of_lt h hlt, step_color_old (lt_of_mem_darts h (rev_mem_darts hkM)), step_color_old hlt,
      hI.color_rev k hkM]
  · have hle := not_lt.1 hlt
    obtain ⟨hlt', hcase⟩ := mem_ladder_darts_new h hk hle
    rw [ladder_rev_new h hk hle]
    have hle2 : st.next ≤ k + 1 - 2 * ((k - st.next) % 2) := by omega
    have hlt2 : k + 1 - 2 * ((k - st.next) % 2) < st.next + 4 * ((pathDarts σ st s).length - 1) := by omega
    rw [step_color_new hle hlt', step_color_new hle2 hlt2]
    have e1 : (k + 1 - 2 * ((k - st.next) % 2) - st.next) / 4 = (k - st.next) / 4 := by omega
    rw [e1]
    split_ifs <;> first | rfl | omega

/-- The edges `f_x` of the labelled vertices stay, alone at their vertices, with their colours: "Algorithm 3 changes
only the inner vertices of the path". -/
theorem leaf_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) (x : X) :
    (step σ st s).leaf x ∈ (step σ st s).map.darts ∧
      (step σ st s).map.rot ((step σ st s).leaf x) = (step σ st s).leaf x ∧
      (step σ st s).color ((step σ st s).leaf x) = trivialSplit x := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have h := (pathFacts h3 hI hS hseg).ladder
  have hlt := hI.lt_next _ (hI.leaf_mem x)
  show st.leaf x ∈ (ladder st.map (pathDarts σ st s) st.next).darts ∧
    (ladder st.map (pathDarts σ st s) st.next).rot (st.leaf x) = st.leaf x ∧
      (step σ st s).color (st.leaf x) = trivialSplit x
  refine ⟨mem_ladder_darts h (hI.leaf_mem x),
    (ladder_rot_of_lt h hlt fun j hj => ⟨fun he => ?_, fun he => ?_⟩).trans (hI.leaf_rot x),
    by rw [step_color_old hlt, hI.leaf_color x]⟩
  · -- `λ(x)` has no other dart, so `rev d_j` would be `d_{j+1}`
    have hv := h.step j hj
    rw [← he] at hv
    exact h.ne j hj ((Equiv.Perm.SameCycle.eq_of_right hv (hI.leaf_rot x)).trans he)
  · -- `λ(x)` would be `rev d_j`, and `d_{j+1}`, at its vertex, would be `λ(x)` as well
    have hrev : st.leaf x = st.map.rev ((pathDarts σ st s).getD j 0) := by
      rw [← hI.leaf_rot x, he, ladY, Equiv.apply_symm_apply]
    have hv := h.step j hj
    rw [← hrev] at hv
    exact h.ne j hj (hrev.symm.trans (Equiv.Perm.SameCycle.eq_of_left hv (hI.leaf_rot x)))

/-- No old dart and new dart are parallel after the step: an old edge with an end at the vertex of a rung `f_{j+1}`
and the other at its other end would be a loop at `u_{j+1}` before the step, and one parallel to a copy `e'_{j+1}`
would be an edge `l` at `u_{j+1}` to `u_{j+2}` (`PathFacts.chord`). -/
private theorem not_parallel_old_new {seg : ℕ → List ℕ} (hI : Inv σ T st) (pf : PathFacts σ T st s seg) {k k' : ℕ}
    (hk : k ∈ (ladder st.map (pathDarts σ st s) st.next).darts)
    (hk' : k' ∈ (ladder st.map (pathDarts σ st s) st.next).darts) (hlt : k < st.next) (hle' : st.next ≤ k')
    (hv : (ladder st.map (pathDarts σ st s) st.next).SameVertex k k')
    (hrv : (ladder st.map (pathDarts σ st s) st.next).SameVertex
      ((ladder st.map (pathDarts σ st s) st.next).rev k) ((ladder st.map (pathDarts σ st s) st.next).rev k')) :
    False := by
  have h := pf.ladder
  have hkM := mem_darts_of_ladder h hk hlt
  have hrM := rev_mem_darts hkM
  have hr' := rev_mem_darts hk'
  rw [ladder_rev_new h hk' hle'] at hr'
  rw [ladder_rev_of_lt h hlt, ladder_rev_new h hk' hle'] at hrv
  obtain ⟨j, hj, hA⟩ := sameVertex_ladder_old_new h hk hk' hlt hle' hv
  obtain ⟨j', hj', hA'⟩ := sameVertex_ladder_old_new h (mem_ladder_darts h hrM) hr' (lt_of_mem_darts h hrM)
    (by omega) hrv
  rcases hA with ⟨hk'e, hvk⟩ | ⟨hvk', hkB⟩ <;> rcases hA' with ⟨hre, hvr⟩ | ⟨hvr', hrB⟩
  · omega
  · -- `k'` is `α_j`: the edge of `k` would be a loop at `u_{j+1}`
    have hjj : j' = j := by
      unfold newVtx at hvr'
      omega
    subst hjj
    exact hI.no_loop k hkM (Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm hvk)
      (sameVertex_of_mem_betweenB hrB))
  · -- `k'` is `β_j`: the edge of `k` would be a loop at `u_{j+1}`
    have hjj : j' = j := by
      unfold newVtx at hvk'
      omega
    subst hjj
    exact hI.no_loop k hkM (Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm
      (sameVertex_of_mem_betweenB hkB)) hvr)
  · -- `k'` is `γ_j` or `δ_j`: the edge of `k` would join a dart `l` at `u_{j+1}` to an inner vertex
    exact pf.chord j hj k hkB (j' + 1) (Nat.succ_pos _) hj'
      (Equiv.Perm.SameCycle.symm (sameVertex_of_mem_betweenB hrB))

/-- No edge is a loop after the step. -/
theorem no_loop_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ¬ (step σ st s).map.SameVertex k ((step σ st s).map.rev k) := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have h := (pathFacts h3 hI hS hseg).ladder
  intro k hk hv
  rw [step_map] at hk hv
  by_cases hlt : k < st.next
  · have hkM := mem_darts_of_ladder h hk hlt
    have hrM := rev_mem_darts hkM
    rw [ladder_rev_of_lt h hlt] at hv
    exact hI.no_loop k hkM
      (sameVertex_of_ladder h hk (mem_ladder_darts h hrM) hlt (lt_of_mem_darts h hrM) hv)
  · have hle := not_lt.1 hlt
    have hrle : st.next ≤ (ladder st.map (pathDarts σ st s) st.next).rev k := by
      rw [ladder_rev_new h hk hle]
      omega
    have e := newVtx_eq h hk (rev_mem_darts hk) hle hrle hv
    rw [ladder_rev_new h hk hle] at e
    unfold newVtx at e
    omega

/-- No two edges are parallel after the step. -/
theorem no_multi_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ∀ k' ∈ (step σ st s).map.darts, (step σ st s).map.SameVertex k k' →
      (step σ st s).map.SameVertex ((step σ st s).map.rev k) ((step σ st s).map.rev k') → k = k' := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have pf := pathFacts h3 hI hS hseg
  have h := pf.ladder
  intro k hk k' hk' hv hrv
  rw [step_map] at hk hk' hv hrv
  by_cases hlt : k < st.next <;> by_cases hlt' : k' < st.next
  · -- two old edges
    have hkM := mem_darts_of_ladder h hk hlt
    have hkM' := mem_darts_of_ladder h hk' hlt'
    have hrM := rev_mem_darts hkM
    have hrM' := rev_mem_darts hkM'
    rw [ladder_rev_of_lt h hlt, ladder_rev_of_lt h hlt'] at hrv
    exact hI.no_multi k hkM k' hkM' (sameVertex_of_ladder h hk hk' hlt hlt' hv)
      (sameVertex_of_ladder h (mem_ladder_darts h hrM) (mem_ladder_darts h hrM') (lt_of_mem_darts h hrM)
        (lt_of_mem_darts h hrM') hrv)
  · exact (not_parallel_old_new hI pf hk hk' hlt (not_lt.1 hlt') hv hrv).elim
  · exact (not_parallel_old_new hI pf hk' hk hlt' (not_lt.1 hlt) (Equiv.Perm.SameCycle.symm hv)
      (Equiv.Perm.SameCycle.symm hrv)).elim
  · -- two new edges: their vertex numbers at both ends determine them
    have hle := not_lt.1 hlt
    have hle' := not_lt.1 hlt'
    have e1 := newVtx_eq h hk hk' hle hle' hv
    have hr := rev_mem_darts hk
    have hr' := rev_mem_darts hk'
    rw [ladder_rev_new h hk hle] at hr hrv
    rw [ladder_rev_new h hk' hle'] at hr' hrv
    exact newVtx_inj hle hle' e1 (newVtx_eq h hr hr' (by omega) (by omega) hrv)

/-- A split compatible with all others colours a single edge after the step: the new split when `g = 1`, the rung
`f_1`; the other splits compatible with `s` are not on the path and get no copy. -/
theorem single_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ∀ k' ∈ (step σ st s).map.darts, (step σ st s).color k' = (step σ st s).color k →
      (∀ c, (step σ st s).color k = some c → ∀ t ∈ insert s T, c.Compatible t) →
      k' = k ∨ k' = (step σ st s).map.rev k := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have pf := pathFacts h3 hI hS hseg
  have h := pf.ladder
  have hsW := not_mem_withTrivial hS
  -- a rung is coloured by `s`
  have hrung : ∀ k ∈ (ladder st.map (pathDarts σ st s) st.next).darts, st.next ≤ k → (k - st.next) % 4 < 2 →
      (step σ st s).color k = some s := by
    intro k hk hle hr
    rw [step_color_new hle (mem_ladder_darts_new h hk hle).1, ite_eq_left hr]
  -- a copy is coloured by a split of `T` incompatible with `s` (Lemma 1)
  have hcopy : ∀ k ∈ (ladder st.map (pathDarts σ st s) st.next).darts, st.next ≤ k → ¬ (k - st.next) % 4 < 2 →
      ∃ c, (step σ st s).color k = some c ∧ c ∈ T ∧ ¬ c.Compatible s := by
    intro k hk hle hr
    obtain ⟨hlt, hcase⟩ := mem_ladder_darts_new h hk hle
    obtain ⟨c, hc, -⟩ := hI.color_mem _ (getD_mem_darts h (by omega : (k - st.next) / 4 + 1 < _))
    rw [step_color_new hle hlt, ite_eq_right hr]
    exact ⟨c, hc, pf.color_iff _ c (by omega) (by omega) hc⟩
  intro k hk k' hk' hcol hcomp
  rw [step_map] at hk hk' ⊢
  by_cases hlt : k < st.next
  · have hkM := mem_darts_of_ladder h hk hlt
    obtain ⟨c, hc, hcW⟩ := hI.color_mem k hkM
    have hck : (step σ st s).color k = some c := by rw [step_color_old hlt, hc]
    have hcs := hcomp c hck
    by_cases hlt' : k' < st.next
    · rw [step_color_old hlt', step_color_old hlt] at hcol
      rw [ladder_rev_of_lt h hlt]
      refine hI.single k hkM k' (mem_darts_of_ladder h hk' hlt') hcol fun c' hc' t ht => ?_
      rw [hc] at hc'
      cases hc'
      exact hcs t (Set.mem_insert_of_mem _ ht)
    · have hle' := not_lt.1 hlt'
      by_cases hr : (k' - st.next) % 4 < 2
      · rw [hrung k' hk' hle' hr, hck] at hcol
        cases hcol
        exact absurd hcW hsW
      · obtain ⟨c', hc', -, hc's⟩ := hcopy k' hk' hle' hr
        rw [hc', hck] at hcol
        cases hcol
        exact absurd (hcs s (Set.mem_insert _ _)) hc's
  · have hle := not_lt.1 hlt
    by_cases hr : (k - st.next) % 4 < 2
    · -- `s` is compatible with all of `T`: `g = 1`, one rung
      have hck := hrung k hk hle hr
      have hcs := hcomp s hck
      have hI0 : {t | t ∈ T ∧ ¬ t.Compatible s} = ∅ :=
        Set.eq_empty_of_forall_notMem fun t ht => ht.2 (compatible_comm (hcs t (Set.mem_insert_of_mem _ ht.1)))
      have hlen : (pathDarts σ st s).length = 2 := by rw [pf.length, hI0, Set.ncard_empty]
      have hlt1 := (mem_ladder_darts_new h hk hle).1
      by_cases hlt' : k' < st.next
      · obtain ⟨c', hc', hc'W⟩ := hI.color_mem k' (mem_darts_of_ladder h hk' hlt')
        rw [step_color_old hlt', hc', hck] at hcol
        cases hcol
        exact absurd hc'W hsW
      · have hle' := not_lt.1 hlt'
        obtain ⟨hlt1', hcase'⟩ := mem_ladder_darts_new h hk' hle'
        rw [ladder_rev_new h hk hle]
        rw [hlen] at hlt1 hlt1' hcase'
        omega
    · obtain ⟨c, hc, -, hcs⟩ := hcopy k hk hle hr
      exact absurd (hcomp c hc s (Set.mem_insert _ _)) hcs

/-- The map stays planar (`isPlanar_toFin_ladder`). -/
theorem planar_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    (toFin (step σ st s).map (step σ st s).next).IsPlanar := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have h := (pathFacts h3 hI hS hseg).ladder
  rw [step_map, step_next]
  exact isPlanar_toFin_ladder h le_rfl ((isPlanar_toFin_iff_of_le h.free (by omega)).2 hI.planar)

/-- The number of darts after the step: `4g - 2` more, for one more split and `g - 1` more incompatible pairs each
way. -/
theorem ncard_darts_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    (step σ st s).map.darts.ncard = 2 * ((withTrivial (insert s T)).ncard + (incPairs (insert s T)).ncard) := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have pf := pathFacts h3 hI hS hseg
  have h := pf.ladder
  have hlen := pf.length
  have hnew : {k | st.next ≤ k ∧ k < st.next + 4 * ((pathDarts σ st s).length - 1) ∧
      ((k - st.next) % 4 < 2 ∨ (k - st.next) / 4 + 2 < (pathDarts σ st s).length)} =
      ↑(Finset.Ico st.next (st.next + (4 * {t | t ∈ T ∧ ¬ t.Compatible s}.ncard + 2))) := by
    ext k
    rw [Finset.coe_Ico, Set.mem_Ico, Set.mem_ofPred_eq, hlen]
    omega
  have hdisj : Disjoint st.map.darts
      ↑(Finset.Ico st.next (st.next + (4 * {t | t ∈ T ∧ ¬ t.Compatible s}.ncard + 2))) := by
    refine Set.disjoint_left.2 fun k hk hk' => ?_
    rw [Finset.coe_Ico, Set.mem_Ico] at hk'
    have := hI.lt_next k hk
    omega
  have hW : withTrivial (insert s T) = insert s (withTrivial T) := Set.insert_union
  rw [step_map, ladder_darts h, hnew,
    Set.ncard_union_eq hdisj ((Set.finite_Iio st.next).subset fun k hk => hI.lt_next k hk) (Finset.finite_toSet _),
    Set.ncard_coe_finset, Nat.card_Ico, hI.ncard_darts, hW,
    Set.ncard_insert_of_notMem (not_mem_withTrivial hS), ncard_incPairs_insert hS.not_mem]
  omega

end External.DressHuson2004.CNA
