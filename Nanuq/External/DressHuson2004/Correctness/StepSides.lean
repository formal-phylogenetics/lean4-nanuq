module

public import Nanuq.External.DressHuson2004.Correctness.Path

/-!
# The step of the induction: the isometric colouring and the blobs

One step of Algorithm 4 keeps the sides of the splits (`Sides`), so the colouring stays isometric, the source's
"Claim: `G_t` is a splits graph with isometric coloring" in the proof of Theorem 3, argued through the sides in place of
the source's "clearly" and "by induction" (the departure is described at `Sides`). It also keeps the blobs of NANUQ's
Lemma 28, facts about the algorithm that the source does not state: "Then any two edges colored by the same split lie
in the same blob, as do frontier edges coloring incompatible splits".

## The sides after the ladder

The side `S'(x₁)` of `s` holds exactly the vertices `u_1, …, u_g` of the path and the labelled vertices `λ(x_p), …,
λ(x_q)`: the splits being processed by decreasing `|S'(x₁)|`, the darts at `u_{j+1}` between `rev d_j` and `d_{j+1}`
are the edges `f_x`, `x_p < x < x_q` (`PathFacts.skip`, `PathFacts.aleaf`). The new sides `Φ'` are those of the vertex
of `M` below (`u_{j+1}` for `u'_{j+1}`), with `s` added on that side. Every edge then changes `Φ'` by its colour. A walk
with as many edges as splits separate its ends is found in three cases. The first two, both ends on one side of `s`,
are the source's "If `v` and `w` lie in the same connected component of `G_t`, then clearly
`d_{G_t}(v, w) = |C_t(v, w)|`", for which it gives no argument; the arguments are the formalization's. The third is
the source's construction ("Consider the set of shortest paths `U` from `v` to `w` in `G_{t-1}`").

* both ends off `S'(x₁)`: a shortest walk of `G_{t-1}` between the vertices below meets no labelled vertex `λ(x)` in its
  inside, and moves to the copy (`u'_j` for `u_j`, `e'_j` for `e_j`, the edges `l` at `u'_j`);
* both ends in `S'(x₁)`: along the path `P`, whose colours are distinct (`PathFacts.color_nodup`), and the edges `f_x`;
* one end `v` in `S'(x₁)` and one `w` off it: a shortest walk of `G_{t-1}` from `v` to the vertex below `w` leaves
  `S'(x₁)` last at some `u_k`; replace its part up to `u_k` by the path `P` (the source: "alter it to run along `P` from
  where it originally first meets `P` to where it last leaves `P`") and insert the rung `f_k` ("by inserting an edge of
  color `S_t` into `R` appropriately, we obtain a shortest path from `v` to `w` in `G_t`").

## The blobs after the ladder

Off the labelled vertices `λ(x_p), …, λ(x_q)`, the map before the step embeds in the map after it, `u_j` to `u'_j`
(`d_j` to `γ_{j-1}`, `rev d_j` to `δ_{j-1}` for `1 ≤ j < g`, the other darts fixed), keeping rotations up to the new
darts and reversals (`sameVertex_ladder_iff`); a cycle never passes a vertex of degree one, so every cycle moves, and
blobs stay blobs. The parallelogram `rev d_{j+1}, α_j, γ_j, β_{j+1}` is a cycle through `e_{j+1}`, its copy and the two
rungs `f_{j+1}`, `f_{j+2}`: it puts the rungs of `s` in one blob, each edge `e_{j+1}` with its copy, and `s` with each
split incompatible with it (`PathFacts.color_mem`).

## The proofs

`below` sends a dart after the step to a dart of the vertex below it, `awayPart` is the side `S'(x₁)` of `s` (the darts
of `u_1, …, u_g` and the edges `f_x`, `x ∈ S'(x₁)`), and `newSides` gives the sides after the step. A walk with
distinct colours has as many edges as colours separate its ends (`DartWalk.card_symmDiff_eq`), so each of the three
cases builds a walk with distinct colours (`walk_off_off`, `walk_on_on`, `walk_on_off`). `lift` is the embedding of the
old map off the labelled vertices `λ(x_p), …, λ(x_q)` (`dartWalk_lift`, `dartCycle_lift`, `dartBlob_lift`), and
`quad_cycle` the parallelogram `rev d_{j+1}, α_j, γ_j, β_{j+1}`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

/-! ### Darts, vertices and the ladder -/

/-- A set kept by a permutation, in both directions, is kept by its integer powers. -/
private theorem zpow_apply_mem_iff' {f : Equiv.Perm ℕ} {S : Set ℕ} (hf : ∀ x, f x ∈ S ↔ x ∈ S) (i : ℤ)
    (x : ℕ) : (f ^ i) x ∈ S ↔ x ∈ S := by
  induction i using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hf]
    simp

/-- A point at the vertex of a dart is a dart. -/
private theorem mem_darts_of_sameVertex' {M : CombinatorialMap ℕ} {x y : ℕ} (h : M.SameVertex x y)
    (hx : x ∈ M.darts) : y ∈ M.darts := by
  obtain ⟨i, rfl⟩ := h
  exact (zpow_apply_mem_iff' (fun _ => M.rot_mem_darts_iff) i x).2 hx

/-- The reverse of a dart is a dart. -/
private theorem rev_mem_darts' {M : CombinatorialMap ℕ} {x : ℕ} (hx : x ∈ M.darts) : M.rev x ∈ M.darts := by
  intro h
  rw [M.rev_rev] at h
  exact hx h.symm

/-- A positive return time is the least positive return to the set, on any type of points. -/
private theorem returnTime_spec_of_pos {f : Equiv.Perm ℕ} {s : Set ℕ} {x : ℕ}
    (h : 0 < Equiv.Perm.returnTime f s x) :
    (f ^ Equiv.Perm.returnTime f s x) x ∈ s ∧
      ∀ k, 0 < k → k < Equiv.Perm.returnTime f s x → (f ^ k) x ∉ s := by
  have hex : ∃ k, 0 < k ∧ (f ^ k) x ∈ s := by
    by_contra hne
    simp [Equiv.Perm.returnTime, hne] at h
  exact (Equiv.Perm.returnTime_spec_of_exists f hex).2

/-- A point strictly between `q` and `p` on a cycle is on the cycle of `q`, and is neither `p` nor `q`. -/
private theorem mem_between' {f : Equiv.Perm ℕ} {q p z : ℕ} (hz : z ∈ f.between q p) :
    f.SameCycle q z ∧ z ≠ p ∧ z ≠ q := by
  obtain ⟨i, hi, hlt, rfl⟩ := hz
  obtain ⟨hret, hmin⟩ := returnTime_spec_of_pos (s := {p}) (f := f) (x := q) (by omega)
  refine ⟨⟨i, by simp⟩, fun h => hmin i hi hlt h, fun h => ?_⟩
  apply hmin (Equiv.Perm.returnTime f {p} q - i) (by omega) (by omega)
  have e : (f ^ (Equiv.Perm.returnTime f {p} q - i)) ((f ^ i) q) = (f ^ Equiv.Perm.returnTime f {p} q) q := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [h] at e
  rw [e]
  exact hret

/-- No point lies both strictly between `p` and `q` and strictly between `q` and `p`. -/
private theorem not_mem_between_of_mem_between {f : Equiv.Perm ℕ} {p q z : ℕ} (hne : p ≠ q)
    (hz : z ∈ f.between p q) : z ∉ f.between q p := by
  rintro ⟨k, hk, hkb, hkz⟩
  obtain ⟨i, hi, hia, hiz⟩ := hz
  obtain ⟨ha, hamin⟩ := returnTime_spec_of_pos (s := {q}) (f := f) (x := p) (by omega)
  obtain ⟨hb, hbmin⟩ := returnTime_spec_of_pos (s := {p}) (f := f) (x := q) (by omega)
  set a := Equiv.Perm.returnTime f {q} p
  set b := Equiv.Perm.returnTime f {p} q
  have ha' : (f ^ a) p = q := ha
  have hb' : (f ^ b) q = p := hb
  -- `z = f^k q = f^(k + a) p = f^i p`
  have e : (f ^ (k + a)) p = (f ^ i) p := by
    rw [pow_add, Equiv.Perm.mul_apply, ha', hkz, hiz]
  rcases lt_or_ge i k with hik | hik
  · apply hbmin (k - i) (by omega) (by omega)
    show (f ^ (k - i)) q = p
    have e2 : (f ^ i) ((f ^ (k - i + a)) p) = (f ^ i) p := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (k - i + a) = k + a by omega, e]
    have e3 := (f ^ i).injective e2
    rw [pow_add, Equiv.Perm.mul_apply, ha'] at e3
    exact e3
  · have e2 : (f ^ k) ((f ^ a) p) = (f ^ k) ((f ^ (i - k)) p) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add,
        show k + (i - k) = i by omega, show k + a = k + a from rfl, add_comm k a, ← e, add_comm]
    have e3 := (f ^ k).injective e2
    rw [ha'] at e3
    rcases Nat.eq_zero_or_pos (i - k) with h0 | hpos
    · rw [h0, pow_zero, Equiv.Perm.one_apply] at e3
      exact hne e3.symm
    · exact hamin (i - k) hpos (by omega) (by rw [← e3]; rfl)


section Ladder

variable {M : CombinatorialMap ℕ} {P : List ℕ} {nx : ℕ}

/-- The dart of `M` below a dart after the ladder: an old dart is its own; `α_j, β_j, γ_j` lie over the vertex
`u_{j+1}` of `d_{j+1}`, and `δ_j` over the vertex `u_{j+2}` of `d_{j+2}`. -/
private def below (P : List ℕ) (nx k : ℕ) : ℕ :=
  if k < nx then k else P.getD ((k - nx) / 4 + if (k - nx) % 4 = 3 then 2 else 1) 0

/-- An old dart lies over itself. -/
private theorem below_of_lt {k : ℕ} (hk : k < nx) : below P nx k = k := ite_eq_left hk

/-- `α_j` lies over `d_{j+1}`. -/
private theorem below_alpha (j : ℕ) : below P nx (nx + 4 * j) = P.getD (j + 1) 0 := by
  unfold below
  rw [ite_eq_right (by omega)]
  congr 1
  split_ifs <;> omega

/-- `β_j` lies over `d_{j+1}`. -/
private theorem below_beta (j : ℕ) : below P nx (nx + 4 * j + 1) = P.getD (j + 1) 0 := by
  unfold below
  rw [ite_eq_right (by omega)]
  congr 1
  split_ifs <;> omega

/-- `γ_j` lies over `d_{j+1}`. -/
private theorem below_gamma (j : ℕ) : below P nx (nx + 4 * j + 2) = P.getD (j + 1) 0 := by
  unfold below
  rw [ite_eq_right (by omega)]
  congr 1
  split_ifs <;> omega

/-- `δ_j` lies over `d_{j+2}`. -/
private theorem below_delta (j : ℕ) : below P nx (nx + 4 * j + 3) = P.getD (j + 2) 0 := by
  unfold below
  rw [ite_eq_right (by omega)]
  congr 1
  split_ifs <;> omega

/-- The darts of `M` are below `nx`. -/
private theorem LadderHyp.lt_of_mem (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ M.darts) : k < nx := by
  by_contra h'
  exact hk (h.free k (not_lt.1 h'))

/-- The darts of the path are darts of `M`. -/
private theorem LadderHyp.getD_mem (h : LadderHyp M P nx) {i : ℕ} (hi : i < P.length) :
    P.getD i 0 ∈ M.darts := by
  apply h.mem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- The darts of the path are below `nx`. -/
private theorem LadderHyp.getD_lt (h : LadderHyp M P nx) {i : ℕ} (hi : i < P.length) : P.getD i 0 < nx :=
  h.lt_of_mem (h.getD_mem hi)

/-- The reverses of the darts of the path are below `nx`. -/
private theorem LadderHyp.rev_getD_lt (h : LadderHyp M P nx) {i : ℕ} (hi : i < P.length) :
    M.rev (P.getD i 0) < nx :=
  h.lt_of_mem (rev_mem_darts' (h.getD_mem hi))

/-- The inner vertices of the path are distinct: two darts `d_{j+1}`, `d_{j'+1}` at one vertex have one index. -/
private theorem LadderHyp.idx_eq (h : LadderHyp M P nx) {j j' : ℕ} (hj : j + 1 < P.length) (hj' : j' + 1 < P.length)
    (hv : M.SameVertex (P.getD (j + 1) 0) (P.getD (j' + 1) 0)) : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd hv (h.distinct (j + 1) (j' + 1) (by omega) (by omega) hj')
  · exact heq
  · exact absurd hv.symm (h.distinct (j' + 1) (j + 1) (by omega) (by omega) hj)

/-- The old darts of `u_{j+1}` after the ladder: `rev d_j`, `d_{j+1}` and the darts between them. -/
private theorem mem_ladA_of_lt {j k : ℕ} (hk : k < nx) :
    k ∈ ladA M P nx j ↔ k = M.rev (P.getD j 0) ∨ k = P.getD (j + 1) 0 ∨
      k ∈ M.rot.between (M.rev (P.getD j 0)) (P.getD (j + 1) 0) := by
  simp only [ladA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ((h | h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · omega
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr h

/-- The old darts of `u'_{j+1}` after the ladder: the darts between `d_{j+1}` and `rev d_j`. -/
private theorem mem_ladB_of_lt {j k : ℕ} (hk : k < nx) :
    k ∈ ladB M P nx j ↔ k ∈ M.rot.between (P.getD (j + 1) 0) (M.rev (P.getD j 0)) := by
  simp only [ladB, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (((h | h) | h) | h)
    · exact h
    · omega
    · omega
    · omega
  · intro h
    exact Or.inl (Or.inl (Or.inl h))

/-- The darts between two darts of an inner vertex of the path are old darts. -/
private theorem LadderHyp.lt_of_mem_between (h : LadderHyp M P nx) {j k : ℕ} (hj : j + 1 < P.length)
    {a : ℕ} (ha : a = M.rev (P.getD j 0) ∨ a = P.getD (j + 1) 0) {b : ℕ} (hk : k ∈ M.rot.between a b) :
    k < nx := by
  have ha' : a ∈ M.darts := by
    rcases ha with rfl | rfl
    · exact rev_mem_darts' (h.getD_mem (by omega))
    · exact h.getD_mem hj
  exact h.lt_of_mem (mem_darts_of_sameVertex' (mem_between' hk).1 ha')

/-- The new dart of `u_{j+1}` after the ladder is `α_j`. -/
private theorem LadderHyp.mem_ladA_of_ge (h : LadderHyp M P nx) {j k : ℕ} (hj : j + 1 < P.length)
    (hk : nx ≤ k) : k ∈ ladA M P nx j ↔ k = nx + 4 * j := by
  simp only [ladA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 := h.rev_getD_lt (i := j) (by omega)
  have h2 := h.getD_lt hj
  constructor
  · rintro ((h' | h' | h') | h')
    · omega
    · omega
    · exact h'
    · have := h.lt_of_mem_between hj (Or.inl rfl) h'
      omega
  · intro h'
    exact Or.inl (Or.inr (Or.inr h'))

/-- The new darts of `u'_{j+1}` after the ladder are `β_j`, `δ_{j-1}` and `γ_j`. -/
private theorem LadderHyp.mem_ladB_of_ge (h : LadderHyp M P nx) {j k : ℕ} (hj : j + 1 < P.length)
    (hk : nx ≤ k) : k ∈ ladB M P nx j ↔ k = nx + 4 * j + 1 ∨ (0 < j ∧ k = nx + 4 * (j - 1) + 3) ∨
      (j + 2 < P.length ∧ k = nx + 4 * j + 2) := by
  simp only [ladB, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (((h' | h') | h') | h')
    · have := h.lt_of_mem_between hj (Or.inr rfl) h'
      omega
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · rintro (h' | h' | h')
    · exact Or.inl (Or.inl (Or.inr h'))
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'

/-- The darts at `u_{j+1}` after the ladder lie over `u_{j+1}`. -/
private theorem LadderHyp.below_ladA (h : LadderHyp M P nx) {j k : ℕ} (hj : j + 1 < P.length)
    (hk : k ∈ ladA M P nx j) : M.SameVertex (below P nx k) (P.getD (j + 1) 0) := by
  rcases lt_or_ge k nx with hlt | hge
  · rw [below_of_lt hlt]
    rcases (mem_ladA_of_lt hlt).1 hk with rfl | rfl | hb
    · exact h.step j hj
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact (mem_between' hb).1.symm.trans (h.step j hj)
  · rw [(h.mem_ladA_of_ge hj hge).1 hk, below_alpha]
    exact Equiv.Perm.SameCycle.refl _ _

/-- The darts at `u'_{j+1}` after the ladder lie over `u_{j+1}`. -/
private theorem LadderHyp.below_ladB (h : LadderHyp M P nx) {j k : ℕ} (hj : j + 1 < P.length)
    (hk : k ∈ ladB M P nx j) : M.SameVertex (below P nx k) (P.getD (j + 1) 0) := by
  rcases lt_or_ge k nx with hlt | hge
  · rw [below_of_lt hlt]
    exact (mem_between' ((mem_ladB_of_lt hlt).1 hk)).1.symm
  · rcases (h.mem_ladB_of_ge hj hge).1 hk with rfl | ⟨hj0, rfl⟩ | ⟨-, rfl⟩
    · rw [below_beta]
      exact Equiv.Perm.SameCycle.refl _ _
    · rw [below_delta, show j - 1 + 2 = j + 1 by omega]
      exact Equiv.Perm.SameCycle.refl _ _
    · rw [below_gamma]
      exact Equiv.Perm.SameCycle.refl _ _

/-- The darts of `u_{j+1}` and of `u'_{j+1}` are different. -/
private theorem LadderHyp.not_mem_ladA_ladB (h : LadderHyp M P nx) {j j' k : ℕ} (hj : j + 1 < P.length)
    (hj' : j' + 1 < P.length) (hA : k ∈ ladA M P nx j) (hB : k ∈ ladB M P nx j') : False := by
  have e : j = j' := h.idx_eq hj hj' ((h.below_ladA hj hA).symm.trans (h.below_ladB hj' hB))
  subst e
  rcases lt_or_ge k nx with hlt | hge
  · have hB' := (mem_ladB_of_lt hlt).1 hB
    rcases (mem_ladA_of_lt hlt).1 hA with rfl | rfl | hb
    · exact (mem_between' hB').2.1 rfl
    · exact (mem_between' hB').2.2 rfl
    · exact not_mem_between_of_mem_between (h.ne j hj) hb hB'
  · have := (h.mem_ladA_of_ge hj hge).1 hA
    rcases (h.mem_ladB_of_ge hj hge).1 hB with h' | h' | h' <;> omega

/-- The vertices `u_{j+1}` after the ladder are distinct. -/
private theorem LadderHyp.ladA_inj (h : LadderHyp M P nx) {j j' k : ℕ} (hj : j + 1 < P.length)
    (hj' : j' + 1 < P.length) (hA : k ∈ ladA M P nx j) (hA' : k ∈ ladA M P nx j') : j = j' :=
  h.idx_eq hj hj' ((h.below_ladA hj hA).symm.trans (h.below_ladA hj' hA'))

/-- The new vertices `u'_{j+1}` are distinct. -/
private theorem LadderHyp.ladB_inj (h : LadderHyp M P nx) {j j' k : ℕ} (hj : j + 1 < P.length)
    (hj' : j' + 1 < P.length) (hB : k ∈ ladB M P nx j) (hB' : k ∈ ladB M P nx j') : j = j' :=
  h.idx_eq hj hj' ((h.below_ladB hj hB).symm.trans (h.below_ladB hj' hB'))

/-- Every dart after the ladder is an old dart away from the path, or a dart of `u_{j+1}` or of `u'_{j+1}`. -/
private theorem LadderHyp.classify (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ (ladder M P nx).darts) :
    (k < nx ∧ ∀ j, j + 1 < P.length → ¬ M.SameVertex k (P.getD (j + 1) 0)) ∨
      (∃ j, j + 1 < P.length ∧ k ∈ ladA M P nx j) ∨ (∃ j, j + 1 < P.length ∧ k ∈ ladB M P nx j) := by
  rcases (sameVertex_ladder_iff h hk hk).1 (Equiv.Perm.SameCycle.refl _ _) with
    ⟨h1, h2, -⟩ | ⟨j, hj, h', -⟩ | ⟨j, hj, h', -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨j, hj, h'⟩)
  · exact Or.inr (Or.inr ⟨j, hj, h'⟩)

/-- The ladder keeps the darts of `M`. -/
private theorem LadderHyp.mem_darts_ladder (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ M.darts) :
    k ∈ (ladder M P nx).darts := by
  rw [ladder_darts h]
  exact Or.inl hk

/-- The darts after the ladder below `nx` are darts of `M`. -/
private theorem LadderHyp.mem_darts_of_lt (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hlt : k < nx) : k ∈ M.darts := by
  rw [ladder_darts h] at hk
  rcases hk with hk | hk
  · exact hk
  · exact absurd hk.1 (not_le.2 hlt)

/-- `α_j` is a dart after the ladder. -/
private theorem LadderHyp.alpha_mem (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    nx + 4 * j ∈ (ladder M P nx).darts := by
  rw [ladder_darts h]
  right
  refine ⟨by omega, by omega, Or.inl (by omega)⟩

/-- `β_j` is a dart after the ladder. -/
private theorem LadderHyp.beta_mem (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    nx + 4 * j + 1 ∈ (ladder M P nx).darts := by
  rw [ladder_darts h]
  right
  refine ⟨by omega, by omega, Or.inl (by omega)⟩

/-- `γ_j` is a dart after the ladder. -/
private theorem LadderHyp.gamma_mem (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    nx + 4 * j + 2 ∈ (ladder M P nx).darts := by
  rw [ladder_darts h]
  right
  refine ⟨by omega, by omega, Or.inr (by omega)⟩

/-- `δ_j` is a dart after the ladder. -/
private theorem LadderHyp.delta_mem (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    nx + 4 * j + 3 ∈ (ladder M P nx).darts := by
  rw [ladder_darts h]
  right
  refine ⟨by omega, by omega, Or.inr (by omega)⟩

/-- `α_j` is at `u_{j+1}`. -/
private theorem alpha_mem_ladA (j : ℕ) : nx + 4 * j ∈ ladA M P nx j := by
  simp [ladA]

/-- `d_{j+1}` stays at `u_{j+1}`. -/
private theorem path_mem_ladA (j : ℕ) : P.getD (j + 1) 0 ∈ ladA M P nx j := by
  simp [ladA]

/-- `rev d_j` stays at `u_{j+1}`. -/
private theorem rev_path_mem_ladA (j : ℕ) : M.rev (P.getD j 0) ∈ ladA M P nx j := by
  simp [ladA]

/-- `β_j` is at `u'_{j+1}`. -/
private theorem beta_mem_ladB (j : ℕ) : nx + 4 * j + 1 ∈ ladB M P nx j := by
  simp [ladB]

/-- `γ_j` is at `u'_{j+1}`. -/
private theorem gamma_mem_ladB {j : ℕ} (hj : j + 2 < P.length) : nx + 4 * j + 2 ∈ ladB M P nx j := by
  simp [ladB, hj]

/-- `δ_j` is at `u'_{j+2}`. -/
private theorem delta_mem_ladB (j : ℕ) : nx + 4 * j + 3 ∈ ladB M P nx (j + 1) := by
  simp [ladB]

/-- The dart below a dart after the ladder is a dart of `M`. -/
private theorem LadderHyp.below_mem (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ (ladder M P nx).darts) :
    below P nx k ∈ M.darts := by
  rcases h.classify hk with ⟨hlt, -⟩ | ⟨j, hj, hA⟩ | ⟨j, hj, hB⟩
  · rw [below_of_lt hlt]
    exact h.mem_darts_of_lt hk hlt
  · exact mem_darts_of_sameVertex' (h.below_ladA hj hA).symm (h.getD_mem hj)
  · exact mem_darts_of_sameVertex' (h.below_ladB hj hB).symm (h.getD_mem hj)

/-- Two darts at one vertex after the ladder lie over one vertex before it. -/
private theorem LadderHyp.sameVertex_below (h : LadderHyp M P nx) {k k' : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hk' : k' ∈ (ladder M P nx).darts) (hv : (ladder M P nx).SameVertex k k') :
    M.SameVertex (below P nx k) (below P nx k') := by
  rcases (sameVertex_ladder_iff h hk hk').1 hv with ⟨hlt, -, hv'⟩ | ⟨j, hj, hA, hA'⟩ | ⟨j, hj, hB, hB'⟩
  · have hk'd : k' ∈ M.darts := mem_darts_of_sameVertex' hv' (h.mem_darts_of_lt hk hlt)
    rw [below_of_lt hlt, below_of_lt (h.lt_of_mem hk'd)]
    exact hv'
  · exact (h.below_ladA hj hA).trans (h.below_ladA hj hA').symm
  · exact (h.below_ladB hj hB).trans (h.below_ladB hj hB').symm

/-- A new dart lies over an inner vertex of the path. -/
private theorem LadderHyp.below_of_ge (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hge : nx ≤ k) : ∃ j, j + 1 < P.length ∧ M.SameVertex (below P nx k) (P.getD (j + 1) 0) := by
  rcases h.classify hk with ⟨hlt, -⟩ | ⟨j, hj, hA⟩ | ⟨j, hj, hB⟩
  · omega
  · exact ⟨j, hj, h.below_ladA hj hA⟩
  · exact ⟨j, hj, h.below_ladB hj hB⟩

/-- A dart alone at its vertex is at no inner vertex of the path. -/
private theorem LadderHyp.not_sameVertex_of_fixed (h : LadderHyp M P nx) {j k : ℕ} (hj : j + 1 < P.length)
    (hk : M.rot k = k) : ¬ M.SameVertex k (P.getD (j + 1) 0) := by
  intro hv
  have e1 : k = P.getD (j + 1) 0 := hv.eq_of_left hk
  have e2 : k = M.rev (P.getD j 0) := ((h.step j hj).trans hv.symm).symm.eq_of_left hk
  exact h.ne j hj (e2.symm.trans e1)

/-- The copy of an old dart after the step, away from `S'(x₁)`: `d_j ↦ γ_{j-1}` and `rev d_j ↦ δ_{j-1}` for
`1 ≤ j < g` (the edge `e_j` to its copy `e'_j`), the other darts fixed. -/
private def lift (M : CombinatorialMap ℕ) (P : List ℕ) (nx x : ℕ) : ℕ :=
  if h : ∃ j, 1 ≤ j ∧ j + 1 < P.length ∧ x = M.rev (P.getD j 0) then nx + 4 * (Nat.find h - 1) + 3
  else if h' : ∃ j, j + 2 < P.length ∧ x = P.getD (j + 1) 0 then nx + 4 * Nat.find h' + 2
  else x

/-- The copy of `rev d_j` is `δ_{j-1}`. -/
private theorem LadderHyp.lift_rev (h : LadderHyp M P nx) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < P.length) :
    lift M P nx (M.rev (P.getD j 0)) = nx + 4 * (j - 1) + 3 := by
  have hex : ∃ i, 1 ≤ i ∧ i + 1 < P.length ∧ M.rev (P.getD j 0) = M.rev (P.getD i 0) := ⟨j, hj1, hj, rfl⟩
  have key : Nat.find hex = j := by
    obtain ⟨hm1, hm, he⟩ := Nat.find_spec hex
    generalize Nat.find hex = m at hm1 hm he ⊢
    have he' := M.rev.injective he
    have := h.idx_eq (j := j - 1) (j' := m - 1) (by omega) (by omega)
      (by rw [show j - 1 + 1 = j by omega, show m - 1 + 1 = m by omega, he']; exact Equiv.Perm.SameCycle.refl _ _)
    omega
  unfold lift
  rw [dite_eq_left hex, key]

/-- The copy of `d_{j+1}` is `γ_j`. -/
private theorem LadderHyp.lift_path (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    lift M P nx (P.getD (j + 1) 0) = nx + 4 * j + 2 := by
  have hne : ¬ ∃ i, 1 ≤ i ∧ i + 1 < P.length ∧ P.getD (j + 1) 0 = M.rev (P.getD i 0) := by
    rintro ⟨i, -, hi, he⟩
    have hv := h.step i hi
    rw [← he] at hv
    obtain rfl : i = j := (h.idx_eq (j := j) (j' := i) (by omega) hi hv).symm
    exact h.ne i hi he.symm
  have hex : ∃ i, i + 2 < P.length ∧ P.getD (j + 1) 0 = P.getD (i + 1) 0 := ⟨j, hj, rfl⟩
  have key : Nat.find hex = j := by
    obtain ⟨hm, he⟩ := Nat.find_spec hex
    generalize Nat.find hex = m at hm he ⊢
    have := h.idx_eq (j := j) (j' := m) (by omega) (by omega) (by rw [← he]; exact Equiv.Perm.SameCycle.refl _ _)
    omega
  unfold lift
  rw [dite_eq_right hne, dite_eq_left hex, key]

/-- A dart other than `d_j`, `rev d_j` (`1 ≤ j < g`) is its own copy. -/
private theorem lift_of_ne {x : ℕ} (h1 : ∀ j, 1 ≤ j → j + 1 < P.length → x ≠ M.rev (P.getD j 0))
    (h2 : ∀ j, j + 2 < P.length → x ≠ P.getD (j + 1) 0) : lift M P nx x = x := by
  unfold lift
  rw [dite_eq_right (fun ⟨j, hj1, hj, he⟩ => h1 j hj1 hj he), dite_eq_right (fun ⟨j, hj, he⟩ => h2 j hj he)]

end Ladder

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X}
  {s : Split X}

variable {seg : ℕ → List ℕ}

/-! ### The state after the step -/

/-- The map after the step is the ladder along the path. -/
private theorem step_map : (step σ st s).map = ladder st.map (pathDarts σ st s) st.next := rfl

/-- The step keeps the colours of the old darts. -/
private theorem step_color_of_lt {k : ℕ} (hk : k < st.next) : (step σ st s).color k = st.color k := by
  simp only [step]
  rw [ite_eq_right (by omega)]

/-- The rung `α_j` is coloured by `s`. -/
private theorem step_color_alpha {j : ℕ} (hj : j + 1 < (pathDarts σ st s).length) :
    (step σ st s).color (st.next + 4 * j) = some s := by
  simp only [step]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- The rung `β_j` is coloured by `s`. -/
private theorem step_color_beta {j : ℕ} (hj : j + 1 < (pathDarts σ st s).length) :
    (step σ st s).color (st.next + 4 * j + 1) = some s := by
  simp only [step]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- The copy `γ_j` has the colour of `e_{j+1}`. -/
private theorem step_color_gamma {j : ℕ} (hj : j + 1 < (pathDarts σ st s).length) :
    (step σ st s).color (st.next + 4 * j + 2) = st.color ((pathDarts σ st s).getD (j + 1) 0) := by
  simp only [step]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), show (st.next + 4 * j + 2 - st.next) / 4 = j by omega]

/-- The copy `δ_j` has the colour of `e_{j+1}`. -/
private theorem step_color_delta {j : ℕ} (hj : j + 1 < (pathDarts σ st s).length) :
    (step σ st s).color (st.next + 4 * j + 3) = st.color ((pathDarts σ st s).getD (j + 1) 0) := by
  simp only [step]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), show (st.next + 4 * j + 3 - st.next) / 4 = j by omega]

/-- The dart of the edge `f` at the position `i`. -/
private theorem leafAt_eq {i : ℕ} (hi : i < Fintype.card X) : leafAt σ st i = st.leaf (σ ⟨i, hi⟩) := dite_eq_left hi

omit [DecidableEq X] in
/-- The position of the taxon at the position `i`. -/
private theorem pos_apply (i : Fin (Fintype.card X)) : External.DressHuson2004.pos σ (σ i) = i := by
  simp [External.DressHuson2004.pos]

/-- The dart of the edge `f` at the position of a taxon. -/
private theorem leafAt_pos (x : X) : leafAt σ st (External.DressHuson2004.pos σ x) = st.leaf x := by
  have hi : External.DressHuson2004.pos σ x < Fintype.card X := (σ.symm x).isLt
  rw [leafAt_eq hi]
  congr 1
  simp [External.DressHuson2004.pos]

/-- The path starts with the edge `f_p`. -/
private theorem PathFacts.getD_zero (hP : PathFacts σ T st s seg) :
    (pathDarts σ st s).getD 0 0 = leafAt σ st (firstPos σ s) := by
  rw [hP.eq]
  rfl

/-- The path ends with the edge `f_q`. -/
private theorem PathFacts.getD_last (hP : PathFacts σ T st s seg) :
    (pathDarts σ st s).getD ((pathDarts σ st s).length - 1) 0 = st.map.rev (leafAt σ st (lastPos σ s)) := by
  rw [hP.eq]
  simp [List.getD_eq_getElem?_getD]

/-- The taxon at the position `i` of `S'(x₁) = {x_p, …, x_q}`. -/
private theorem PathFacts.mem_away (hP : PathFacts σ T st s seg) {i : ℕ} (hi : i < Fintype.card X)
    (hpi : firstPos σ s ≤ i) (hiq : i ≤ lastPos σ s) : σ ⟨i, hi⟩ ∈ awaySide σ s := by
  rw [hP.away, pos_apply]
  exact ⟨hpi, hiq⟩

/-! ### The side `S'(x₁)` of the new split -/

/-- The darts on the side `S'(x₁)` of `s` after the step: those of the vertices `u_1, …, u_g` of the path, and the
edges `f_x` leaving the labelled vertices `λ(x)`, `x ∈ S'(x₁)`. -/
private def awayPart (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) (k : ℕ) : Prop :=
  (∃ j, j + 1 < (pathDarts σ st s).length ∧ k ∈ ladA st.map (pathDarts σ st s) st.next j) ∨
    ∃ x ∈ awaySide σ s, k = st.leaf x

/-- The darts of `u_{j+1}` are on `S'(x₁)`. -/
private theorem awayPart_of_ladA {j k : ℕ} (hj : j + 1 < (pathDarts σ st s).length)
    (hA : k ∈ ladA st.map (pathDarts σ st s) st.next j) : awayPart σ st s k :=
  Or.inl ⟨j, hj, hA⟩

/-- The darts of the edges `f_x`, `x ∈ S'(x₁)`. -/
private def AwayLeafDart (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) (k : ℕ) : Prop :=
  ∃ x ∈ awaySide σ s, k = st.leaf x ∨ k = st.map.rev (st.leaf x)

/-- The dart of `f_x` arriving at the path, for `x ∈ S'(x₁)`, is at an inner vertex `u_{j+1}` and stays there. -/
private theorem rev_leaf_mem_ladA (hP : PathFacts σ T st s seg) {x : X} (hx : x ∈ awaySide σ s) :
    ∃ j, j + 1 < (pathDarts σ st s).length ∧
      st.map.rev (st.leaf x) ∈ ladA st.map (pathDarts σ st s) st.next j := by
  have h2 := hP.ladder.two_le
  obtain ⟨hpx, hxq⟩ := (hP.away x).1 hx
  rcases eq_or_lt_of_le hpx with hp | hp
  · refine ⟨0, by omega, ?_⟩
    rw [← leafAt_pos, ← hp, ← hP.getD_zero]
    exact rev_path_mem_ladA 0
  rcases eq_or_lt_of_le hxq with hq | hq
  · refine ⟨(pathDarts σ st s).length - 2, by omega, ?_⟩
    rw [← leafAt_pos, hq, ← hP.getD_last, show (pathDarts σ st s).length - 1 =
      (pathDarts σ st s).length - 2 + 1 by omega]
    exact path_mem_ladA _
  · obtain ⟨j, hj, hmem⟩ := hP.aleaf _ hp hq
    rw [leafAt_pos] at hmem
    exact ⟨j, hj, Or.inr hmem⟩

/-- The edges at the darts of `S'(x₁)` stay on that side. -/
private theorem awayPart_rev (hP : PathFacts σ T st s seg) {k : ℕ} (hk : k < st.next)
    (h : awayPart σ st s k) : awayPart σ st s (st.map.rev k) := by
  have hL := hP.ladder
  have h2 := hL.two_le
  have hq := hP.bounds
  rcases h with ⟨j, hj, hA⟩ | ⟨x, hx, rfl⟩
  · rcases (mem_ladA_of_lt hk).1 hA with rfl | rfl | hb
    · rw [st.map.rev_rev]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · right
        refine ⟨σ ⟨firstPos σ s, by omega⟩, hP.mem_away _ le_rfl hq.2.1.le, ?_⟩
        rw [hP.getD_zero, leafAt_eq]
      · left
        refine ⟨j - 1, by omega, ?_⟩
        rw [show j = j - 1 + 1 by omega]
        simpa using path_mem_ladA (M := st.map) (nx := st.next) (P := pathDarts σ st s) (j - 1)
    · rcases lt_or_ge (j + 2) (pathDarts σ st s).length with hj2 | hj2
      · left
        exact ⟨j + 1, hj2, rev_path_mem_ladA (j + 1)⟩
      · right
        refine ⟨σ ⟨lastPos σ s, hq.2.2⟩, hP.mem_away _ hq.2.1.le le_rfl, ?_⟩
        rw [show j + 1 = (pathDarts σ st s).length - 1 by omega, hP.getD_last, st.map.rev_rev, leafAt_eq]
    · obtain ⟨i, hpi, hiq, rfl⟩ := hP.skip j hj _ hb
      right
      refine ⟨σ ⟨i, by omega⟩, hP.mem_away _ hpi.le hiq.le, ?_⟩
      rw [st.map.rev_rev, leafAt_eq]
  · obtain ⟨j, hj, hA⟩ := rev_leaf_mem_ladA hP hx
    exact Or.inl ⟨j, hj, hA⟩

/-- The edge `f_x` leaving a labelled vertex `λ(x)` is at no inner vertex of the path. -/
private theorem leaf_not_sameVertex (hI : Inv σ T st) (hP : PathFacts σ T st s seg) (x : X) {j : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) :
    ¬ st.map.SameVertex (st.leaf x) ((pathDarts σ st s).getD (j + 1) 0) :=
  hP.ladder.not_sameVertex_of_fixed hj (hI.leaf_rot x)

/-- The edges `f_x` are old darts. -/
private theorem leaf_lt (hI : Inv σ T st) (x : X) : st.leaf x < st.next := hI.lt_next _ (hI.leaf_mem x)

/-- The edge `f_x` leaving `λ(x)` is no dart of `u_{j+1}`. -/
private theorem leaf_not_mem_ladA (hI : Inv σ T st) (hP : PathFacts σ T st s seg) (x : X) {j : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) : st.leaf x ∉ ladA st.map (pathDarts σ st s) st.next j := by
  intro hA
  have := hP.ladder.below_ladA hj hA
  rw [below_of_lt (leaf_lt hI x)] at this
  exact leaf_not_sameVertex hI hP x hj this

/-- The edge `f_x` leaving `λ(x)` is no dart of `u'_{j+1}`. -/
private theorem leaf_not_mem_ladB (hI : Inv σ T st) (hP : PathFacts σ T st s seg) (x : X) {j : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) : st.leaf x ∉ ladB st.map (pathDarts σ st s) st.next j := by
  intro hB
  have := hP.ladder.below_ladB hj hB
  rw [below_of_lt (leaf_lt hI x)] at this
  exact leaf_not_sameVertex hI hP x hj this

/-- The darts of a new vertex `u'_{j+1}` are off `S'(x₁)`. -/
private theorem not_awayPart_of_ladB (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {j k : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) (hB : k ∈ ladB st.map (pathDarts σ st s) st.next j) :
    ¬ awayPart σ st s k := by
  rintro (⟨j', hj', hA⟩ | ⟨x, -, rfl⟩)
  · exact hP.ladder.not_mem_ladA_ladB hj' hj hA hB
  · exact leaf_not_mem_ladB hI hP x hj hB

/-- An old dart at no inner vertex of the path is on `S'(x₁)` only as an edge `f_x`. -/
private theorem awayPart_iff_of_away (hP : PathFacts σ T st s seg) {k : ℕ} (hk : k < st.next)
    (hu : ∀ j, j + 1 < (pathDarts σ st s).length → ¬ st.map.SameVertex k ((pathDarts σ st s).getD (j + 1) 0)) :
    awayPart σ st s k ↔ ∃ x ∈ awaySide σ s, k = st.leaf x := by
  constructor
  · rintro (⟨j, hj, hA⟩ | h)
    · have := hP.ladder.below_ladA hj hA
      rw [below_of_lt hk] at this
      exact absurd this (hu j hj)
    · exact h
  · exact Or.inr

/-- **`S'(x₁)` is a union of vertices after the step.** -/
private theorem awayPart_iff_of_sameVertex (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k k' : ℕ}
    (hk : k ∈ (step σ st s).map.darts) (hk' : k' ∈ (step σ st s).map.darts)
    (hv : (step σ st s).map.SameVertex k k') : awayPart σ st s k ↔ awayPart σ st s k' := by
  have hL := hP.ladder
  rcases (sameVertex_ladder_iff hL hk hk').1 hv with ⟨hlt, hu, hv'⟩ | ⟨j, hj, hA, hA'⟩ | ⟨j, hj, hB, hB'⟩
  · have hk'd : k' ∈ st.map.darts := mem_darts_of_sameVertex' hv' (hL.mem_darts_of_lt hk hlt)
    have hu' : ∀ j, j + 1 < (pathDarts σ st s).length →
        ¬ st.map.SameVertex k' ((pathDarts σ st s).getD (j + 1) 0) :=
      fun j hj h => hu j hj (hv'.trans h)
    rw [awayPart_iff_of_away hP hlt hu, awayPart_iff_of_away hP (hI.lt_next _ hk'd) hu']
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hv'.eq_of_left (hI.leaf_rot x)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hv'.eq_of_right (hI.leaf_rot x)⟩
  · exact iff_of_true (Or.inl ⟨j, hj, hA⟩) (Or.inl ⟨j, hj, hA'⟩)
  · exact iff_of_false (not_awayPart_of_ladB hI hP hj hB) (not_awayPart_of_ladB hI hP hj hB')

/-- Two darts off `S'(x₁)` over one vertex before the step are at one vertex after it. -/
private theorem sameVertex_of_below (hP : PathFacts σ T st s seg) {k k' : ℕ}
    (hk : k ∈ (step σ st s).map.darts) (hk' : k' ∈ (step σ st s).map.darts) (ha : ¬ awayPart σ st s k)
    (ha' : ¬ awayPart σ st s k')
    (hv : st.map.SameVertex (below (pathDarts σ st s) st.next k) (below (pathDarts σ st s) st.next k')) :
    (step σ st s).map.SameVertex k k' := by
  have hL := hP.ladder
  rw [step_map, sameVertex_ladder_iff hL hk hk']
  rcases hL.classify hk with ⟨hlt, hu⟩ | ⟨j, hj, hA⟩ | ⟨j, hj, hB⟩
  · rw [below_of_lt hlt] at hv
    rcases hL.classify hk' with ⟨hlt', -⟩ | ⟨j', hj', hA'⟩ | ⟨j', hj', hB'⟩
    · rw [below_of_lt hlt'] at hv
      exact Or.inl ⟨hlt, hu, hv⟩
    · exact absurd (Or.inl ⟨j', hj', hA'⟩) ha'
    · exact absurd (hv.trans (hL.below_ladB hj' hB')) (hu j' hj')
  · exact absurd (Or.inl ⟨j, hj, hA⟩) ha
  · rcases hL.classify hk' with ⟨hlt', hu'⟩ | ⟨j', hj', hA'⟩ | ⟨j', hj', hB'⟩
    · rw [below_of_lt hlt'] at hv
      exact absurd ((hv.symm.trans (hL.below_ladB hj hB))) (hu' j hj)
    · exact absurd (Or.inl ⟨j', hj', hA'⟩) ha'
    · obtain rfl := hL.idx_eq hj hj' ((hL.below_ladB hj hB).symm.trans (hv.trans (hL.below_ladB hj' hB')))
      exact Or.inr (Or.inr ⟨j, hj, hB, hB'⟩)

/-- Two darts of `u_{j+1}` after the step are at one vertex. -/
private theorem sameVertex_ladA (hP : PathFacts σ T st s seg) {j k k' : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) (hk : k ∈ (step σ st s).map.darts)
    (hk' : k' ∈ (step σ st s).map.darts) (hA : k ∈ ladA st.map (pathDarts σ st s) st.next j)
    (hA' : k' ∈ ladA st.map (pathDarts σ st s) st.next j) : (step σ st s).map.SameVertex k k' := by
  rw [step_map, sameVertex_ladder_iff hP.ladder hk hk']
  exact Or.inr (Or.inl ⟨j, hj, hA, hA'⟩)

/-- Two darts of `u'_{j+1}` after the step are at one vertex. -/
private theorem sameVertex_ladB (hP : PathFacts σ T st s seg) {j k k' : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) (hk : k ∈ (step σ st s).map.darts)
    (hk' : k' ∈ (step σ st s).map.darts) (hB : k ∈ ladB st.map (pathDarts σ st s) st.next j)
    (hB' : k' ∈ ladB st.map (pathDarts σ st s) st.next j) : (step σ st s).map.SameVertex k k' := by
  rw [step_map, sameVertex_ladder_iff hP.ladder hk hk']
  exact Or.inr (Or.inr ⟨j, hj, hB, hB'⟩)

/-! ### Colours and sides along walks -/

/-- A colour of a sum of sides comes from one of them. -/
private theorem mem_foldr_symmDiff {α β : Type*} [DecidableEq β] (f : α → Finset β) (L : List α) {c : β}
    (hc : c ∈ (L.map f).foldr symmDiff ∅) : ∃ k ∈ L, c ∈ f k := by
  induction L with
  | nil => simp at hc
  | cons k L ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_symmDiff] at hc
    rcases hc with ⟨hc, -⟩ | ⟨hc, -⟩
    · exact ⟨k, List.mem_cons_self, hc⟩
    · obtain ⟨k', hk', hc'⟩ := ih hc
      exact ⟨k', List.mem_cons_of_mem _ hk', hc'⟩

/-- Distinct colours of a list of darts add up to a set with as many splits as darts. -/
private theorem card_foldr_symmDiff {α β : Type*} [DecidableEq β] (col : α → Option β) (L : List α)
    (hnd : (L.map col).Nodup) (hsome : ∀ k ∈ L, (col k).isSome) :
    ((L.map fun k => (col k).toFinset).foldr symmDiff ∅).card = L.length := by
  induction L with
  | nil => simp
  | cons k L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hsome k List.mem_cons_self)
    have hcF : c ∉ (L.map fun k => (col k).toFinset).foldr symmDiff ∅ := by
      intro hmem
      obtain ⟨k', hk', hc'⟩ := mem_foldr_symmDiff _ L hmem
      rw [Option.mem_toFinset, Option.mem_def] at hc'
      exact hnd.1 (List.mem_map.2 ⟨k', hk', hc'.trans hc.symm⟩)
    simp only [List.map_cons, List.foldr_cons, hc, Option.toFinset_some, List.length_cons]
    rw [Disjoint.symmDiff_eq_sup (Finset.disjoint_singleton_left.2 hcF), 
      Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 hcF), Finset.card_singleton,
      ih hnd.2 (fun k' hk' => hsome k' (List.mem_cons_of_mem _ hk')), add_comm]

/-- A walk with distinct colours has as many darts as colours separate its ends. -/
private theorem DartWalk.card_symmDiff_eq {M : CombinatorialMap ℕ} {α : Type*} [DecidableEq α]
    {Φ : ℕ → Finset α} {col : ℕ → Option α} (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k)
    (hrev : ∀ k ∈ M.darts, Φ (M.rev k) = symmDiff (Φ k) (col k).toFinset)
    (hcol : ∀ k ∈ M.darts, (col k).isSome) {a b : ℕ} {w : List ℕ} (ha : a ∈ M.darts) (hw : DartWalk M a w b)
    (hnd : (w.map col).Nodup) : (symmDiff (Φ a) (Φ b)).card = w.length := by
  rw [hw.symmDiff_phi hrot hrev ha]
  exact card_foldr_symmDiff col w hnd fun k hk => hcol k (hw.mem_darts hk)

/-- The sides at a dart before the step are splits of `Σ`. -/
private theorem Sides.mem_withTrivial (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) {Φ : ℕ → Finset (Split X)}
    (hΦ : Sides σ T st Φ) {k : ℕ} (hk : k ∈ st.map.darts) {c : Split X} (hc : c ∈ Φ k) : c ∈ withTrivial T := by
  set y := σ ⟨0, by omega⟩
  obtain ⟨w, hw, -⟩ := hΦ.walk _ (hI.leaf_mem y) k hk
  by_cases hcy : c ∈ Φ (st.leaf y)
  · exact ((hΦ.leaf y c).1 hcy).1
  have hmem : c ∈ symmDiff (Φ (st.leaf y)) (Φ k) := Finset.mem_symmDiff.2 (Or.inr ⟨hc, hcy⟩)
  rw [hw.symmDiff_phi hΦ.rot hΦ.rev (hI.leaf_mem y)] at hmem
  obtain ⟨k', hk', hc'⟩ := mem_foldr_symmDiff _ w hmem
  obtain ⟨c', hc'k, hc'T⟩ := hI.color_mem k' (hw.mem_darts hk')
  rw [hc'k, Option.toFinset_some, Finset.mem_singleton] at hc'
  rw [hc']
  exact hc'T

/-- The new split is not among the splits represented before the step. -/
private theorem not_mem_withTrivial (hS : StepHyp σ T s) : s ∉ withTrivial T := by
  rintro (h | h)
  · exact hS.not_mem h
  · exact hS.nontrivial h

/-- The trivial splits are determined by their taxon. -/
private theorem trivialSplit_inj (h3 : 3 ≤ Fintype.card X) {x y : X} (h : trivialSplit x = trivialSplit y) :
    x = y := by
  have hx : ({x}ᶜ : Finset X).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
    omega
  have hy : ({y}ᶜ : Finset X).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
    omega
  simp only [trivialSplit, hx, hy, ↓reduceDIte, Option.some.injEq] at h
  have h' : ({{x}, {x}ᶜ} : Finset (Finset X)) = {{y}, {y}ᶜ} := congrArg Subtype.val h
  have hmem : ({x} : Finset X) ∈ ({{y}, {y}ᶜ} : Finset (Finset X)) := by
    rw [← h']
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hmem with h1 | h1
  · exact Finset.singleton_inj.1 h1
  · rw [Finset.mem_singleton] at h1
    have := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_compl, Finset.card_singleton] at this
    omega

/-- The edges `f_x` of different taxa are different. -/
private theorem leaf_inj (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) {x y : X} (h : st.leaf x = st.leaf y) :
    x = y := by
  apply trivialSplit_inj h3
  rw [← hI.leaf_color, ← hI.leaf_color, h]

/-- The sides after the step: those of the vertex below, with `s` on `S'(x₁)`. -/
private def newSides (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) (Φ : ℕ → Finset (Split X))
    (k : ℕ) : Finset (Split X) :=
  if awayPart σ st s k then insert s (Φ (below (pathDarts σ st s) st.next k))
  else Φ (below (pathDarts σ st s) st.next k)

/-- The sides after the step are constant at each vertex. -/
private theorem newSides_rot (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {Φ : ℕ → Finset (Split X)}
    (hΦ : Sides σ T st Φ) {k : ℕ} (hk : k ∈ (step σ st s).map.darts) :
    newSides σ st s Φ ((step σ st s).map.rot k) = newSides σ st s Φ k := by
  have hL := hP.ladder
  have hk' : (step σ st s).map.rot k ∈ (step σ st s).map.darts := (step σ st s).map.rot_mem_darts_iff.2 hk
  have hv : (step σ st s).map.SameVertex k ((step σ st s).map.rot k) :=
    Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have hb : Φ (below (pathDarts σ st s) st.next ((step σ st s).map.rot k)) =
      Φ (below (pathDarts σ st s) st.next k) :=
    phi_eq_of_sameVertex hΦ.rot (hL.below_mem hk) (hL.sameVertex_below hk hk' hv)
  unfold newSides
  rw [hb, ← awayPart_iff_of_sameVertex hI hP hk hk' hv]

/-- Adding `s` commutes with changing by colours other than `s`. -/
private theorem insert_symmDiff_of_not_mem {A B : Finset (Split X)} (hs : s ∉ B) :
    insert s (symmDiff A B) = symmDiff (insert s A) B := by
  ext c
  simp only [Finset.mem_insert, Finset.mem_symmDiff]
  by_cases hc : c = s
  · subst hc
    tauto
  · tauto

/-- The sides after the step change by the colour of an edge across it. -/
private theorem newSides_rev (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s)
    (hP : PathFacts σ T st s seg) {Φ : ℕ → Finset (Split X)} (hΦ : Sides σ T st Φ) {k : ℕ}
    (hk : k ∈ (step σ st s).map.darts) :
    newSides σ st s Φ ((step σ st s).map.rev k) =
      symmDiff (newSides σ st s Φ k) ((step σ st s).color k).toFinset := by
  have hL := hP.ladder
  have hs := not_mem_withTrivial hS
  have hk0 := hk
  rw [step_map, ladder_darts hL] at hk0
  rcases hk0 with hkd | ⟨hge, hlt, hmod⟩
  · have hkn := hI.lt_next k hkd
    have hrk := hI.lt_next _ (rev_mem_darts' hkd)
    rw [step_map, ladder_rev_of_lt hL hkn, step_color_of_lt hkn]
    unfold newSides
    rw [below_of_lt hkn, below_of_lt hrk, hΦ.rev k hkd]
    have hiff : awayPart σ st s (st.map.rev k) ↔ awayPart σ st s k := by
      refine ⟨fun h => ?_, awayPart_rev hP hkn⟩
      have := awayPart_rev hP hrk h
      rwa [st.map.rev_rev] at this
    obtain ⟨c, hc, hcT⟩ := hI.color_mem k hkd
    have hcs : s ∉ (st.color k).toFinset := by
      rw [hc, Option.toFinset_some, Finset.mem_singleton]
      rintro rfl
      exact hs hcT
    by_cases ha : awayPart σ st s k
    · rw [ite_eq_left (hiff.2 ha), ite_eq_left ha, insert_symmDiff_of_not_mem hcs]
    · rw [ite_eq_right (fun h => ha (hiff.1 h)), ite_eq_right ha]
  · obtain ⟨j, hj, hcases⟩ : ∃ j, j + 1 < (pathDarts σ st s).length ∧ (k = st.next + 4 * j ∨
        k = st.next + 4 * j + 1 ∨ (k = st.next + 4 * j + 2 ∧ j + 2 < (pathDarts σ st s).length) ∨
        (k = st.next + 4 * j + 3 ∧ j + 2 < (pathDarts σ st s).length)) :=
      ⟨(k - st.next) / 4, by omega, by omega⟩
    have hsub : ∀ m, m < (pathDarts σ st s).length →
        s ∉ Φ ((pathDarts σ st s).getD m 0) := fun m hm hmem =>
      hs (Sides.mem_withTrivial h3 hI hΦ (hL.getD_mem hm) hmem)
    rcases hcases with rfl | rfl | ⟨rfl, hj2⟩ | ⟨rfl, hj2⟩
    · rw [step_map, ladder_rev_alpha hL hj, step_color_alpha hj, Option.toFinset_some]
      unfold newSides
      rw [ite_eq_right (not_awayPart_of_ladB hI hP hj (beta_mem_ladB j)),
        ite_eq_left (awayPart_of_ladA hj (alpha_mem_ladA j)), below_alpha, below_beta]
      have := hsub (j + 1) hj
      ext c
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hc : c = s
      · subst hc
        tauto
      · tauto
    · rw [step_map, ladder_rev_beta hL hj, step_color_beta hj, Option.toFinset_some]
      unfold newSides
      rw [ite_eq_right (not_awayPart_of_ladB hI hP hj (beta_mem_ladB j)),
        ite_eq_left (awayPart_of_ladA hj (alpha_mem_ladA j)), below_alpha, below_beta]
      have := hsub (j + 1) hj
      ext c
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hc : c = s
      · subst hc
        tauto
      · tauto
    · rw [step_map, ladder_rev_gamma hL hj2, step_color_gamma hj]
      unfold newSides
      rw [ite_eq_right (not_awayPart_of_ladB hI hP hj (gamma_mem_ladB hj2)),
        ite_eq_right (not_awayPart_of_ladB hI hP hj2 (delta_mem_ladB j)), below_gamma, below_delta,
        phi_eq_of_sameVertex hΦ.rot (rev_mem_darts' (hL.getD_mem hj)) (hL.step (j + 1) hj2),
        hΦ.rev _ (hL.getD_mem hj)]
    · rw [step_map, ladder_rev_delta hL hj2, step_color_delta hj]
      unfold newSides
      rw [ite_eq_right (not_awayPart_of_ladB hI hP hj (gamma_mem_ladB hj2)),
        ite_eq_right (not_awayPart_of_ladB hI hP hj2 (delta_mem_ladB j)), below_gamma, below_delta,
        phi_eq_of_sameVertex hΦ.rot (rev_mem_darts' (hL.getD_mem hj)) (hL.step (j + 1) hj2),
        hΦ.rev _ (hL.getD_mem hj), symmDiff_symmDiff_cancel_right]

/-- The sides after the step at the labelled vertices. -/
private theorem newSides_leaf (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hP : PathFacts σ T st s seg)
    {Φ : ℕ → Finset (Split X)} (hΦ : Sides σ T st Φ) (x : X) (c : Split X) :
    c ∈ newSides σ st s Φ ((step σ st s).leaf x) ↔ c ∈ withTrivial (insert s T) ∧ x ∈ awaySide σ c := by
  have hlt := leaf_lt hI x
  have hiff : awayPart σ st s (st.leaf x) ↔ x ∈ awaySide σ s := by
    constructor
    · rintro (⟨j, hj, hA⟩ | ⟨y, hy, hxy⟩)
      · exact absurd hA (leaf_not_mem_ladA hI hP x hj)
      · rwa [leaf_inj h3 hI hxy]
    · intro hx
      exact Or.inr ⟨x, hx, rfl⟩
  show c ∈ newSides σ st s Φ (st.leaf x) ↔ _
  unfold newSides
  rw [below_of_lt hlt]
  have hw : c ∈ withTrivial (insert s T) ↔ c = s ∨ c ∈ withTrivial T := by
    simp only [withTrivial, Set.mem_union, Set.mem_insert_iff]
    tauto
  rw [hw]
  by_cases ha : awayPart σ st s (st.leaf x)
  · rw [ite_eq_left ha, Finset.mem_insert, hΦ.leaf x c]
    have hx := hiff.1 ha
    constructor
    · rintro (rfl | h)
      · exact ⟨Or.inl rfl, hx⟩
      · exact ⟨Or.inr h.1, h.2⟩
    · rintro ⟨rfl | h, h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h, h'⟩
  · rw [ite_eq_right ha, hΦ.leaf x c]
    have hx : x ∉ awaySide σ s := fun h => ha (hiff.2 h)
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨Or.inr h, h'⟩
    · rintro ⟨rfl | h, h'⟩
      · exact absurd h' hx
      · exact ⟨h, h'⟩

/-! ### The copy of the map off `S'(x₁)` -/

/-- The darts of the edges `f_x`, `x ∈ S'(x₁)`, come in pairs. -/
private theorem not_awayLeafDart_rev {k : ℕ} (h : ¬ AwayLeafDart σ st s k) : ¬ AwayLeafDart σ st s (st.map.rev k) := by
  rintro ⟨y, hy, he | he⟩
  · exact h ⟨y, hy, Or.inr (by rw [← he, st.map.rev_rev])⟩
  · exact h ⟨y, hy, Or.inl (by rw [← st.map.rev_rev k, he, st.map.rev_rev])⟩

/-- An old dart off the edges `f_x`, `x ∈ S'(x₁)`, and its copy after the step: the copy is a dart off `S'(x₁)`,
over the vertex of the old dart, with its colour, and the copy of its reverse is its reverse. -/
private theorem lift_spec (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {x : ℕ} (hx : x ∈ st.map.darts)
    (hxa : ¬ AwayLeafDart σ st s x) :
    lift st.map (pathDarts σ st s) st.next x ∈ (step σ st s).map.darts ∧
      ¬ awayPart σ st s (lift st.map (pathDarts σ st s) st.next x) ∧
      st.map.SameVertex (below (pathDarts σ st s) st.next (lift st.map (pathDarts σ st s) st.next x)) x ∧
      (step σ st s).color (lift st.map (pathDarts σ st s) st.next x) = st.color x ∧
      (step σ st s).map.rev (lift st.map (pathDarts σ st s) st.next x) =
        lift st.map (pathDarts σ st s) st.next (st.map.rev x) := by
  have hL := hP.ladder
  have h2 := hL.two_le
  have hq := hP.bounds
  by_cases h1 : ∃ j, 1 ≤ j ∧ j + 1 < (pathDarts σ st s).length ∧ x = st.map.rev ((pathDarts σ st s).getD j 0)
  · obtain ⟨j, hj1, hj, rfl⟩ := h1
    have hj' : j - 1 + 2 < (pathDarts σ st s).length := by omega
    have e1 : j - 1 + 1 = j := by omega
    rw [hL.lift_rev hj1 hj]
    refine ⟨hL.delta_mem hj', not_awayPart_of_ladB hI hP (by omega) (delta_mem_ladB (j - 1)), ?_, ?_, ?_⟩
    · rw [below_delta, show j - 1 + 2 = j + 1 by omega]
      exact (hL.step j hj).symm
    · rw [step_color_delta (by omega), e1, hI.color_rev _ (hL.getD_mem (by omega))]
    · rw [st.map.rev_rev, show (step σ st s).map = ladder _ _ _ from rfl, ladder_rev_delta hL hj', ← e1,
        hL.lift_path (by omega), e1]
  by_cases h2' : ∃ j, j + 2 < (pathDarts σ st s).length ∧ x = (pathDarts σ st s).getD (j + 1) 0
  · obtain ⟨j, hj, rfl⟩ := h2'
    rw [hL.lift_path hj]
    refine ⟨hL.gamma_mem hj, not_awayPart_of_ladB hI hP (by omega) (gamma_mem_ladB hj), ?_, ?_, ?_⟩
    · rw [below_gamma]
      exact Equiv.Perm.SameCycle.refl _ _
    · exact step_color_gamma (by omega)
    · rw [show (step σ st s).map = ladder _ _ _ from rfl, ladder_rev_gamma hL hj, hL.lift_rev (by omega) (by omega)]
      rfl
  have hxl := hI.lt_next x hx
  rw [lift_of_ne (fun j hj1 hj he => h1 ⟨j, hj1, hj, he⟩) (fun j hj he => h2' ⟨j, hj, he⟩)]
  refine ⟨hL.mem_darts_ladder hx, ?_, by rw [below_of_lt hxl]; exact Equiv.Perm.SameCycle.refl _ _,
    step_color_of_lt hxl, ?_⟩
  · rintro (⟨j, hj, hA⟩ | ⟨y, hy, rfl⟩)
    · rcases (mem_ladA_of_lt hxl).1 hA with rfl | rfl | hb
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · apply hxa
          refine ⟨σ ⟨firstPos σ s, by omega⟩, hP.mem_away _ le_rfl hq.2.1.le, Or.inr ?_⟩
          rw [hP.getD_zero, leafAt_eq]
        · exact h1 ⟨j, hj0, hj, rfl⟩
      · rcases lt_or_ge (j + 2) (pathDarts σ st s).length with hj2 | hj2
        · exact h2' ⟨j, hj2, rfl⟩
        · apply hxa
          refine ⟨σ ⟨lastPos σ s, hq.2.2⟩, hP.mem_away _ hq.2.1.le le_rfl, Or.inr ?_⟩
          rw [show j + 1 = (pathDarts σ st s).length - 1 by omega, hP.getD_last, leafAt_eq]
      · obtain ⟨i, hpi, hiq, rfl⟩ := hP.skip j hj _ hb
        exact hxa ⟨σ ⟨i, by omega⟩, hP.mem_away _ hpi.le hiq.le, Or.inr (by rw [leafAt_eq])⟩
    · exact hxa ⟨y, hy, Or.inl rfl⟩
  · rw [show (step σ st s).map = ladder _ _ _ from rfl, ladder_rev_of_lt hL hxl]
    symm
    apply lift_of_ne
    · intro j hj1 hj he
      apply h2' ⟨j - 1, by omega, ?_⟩
      rw [show j - 1 + 1 = j by omega, ← st.map.rev_rev x, he, st.map.rev_rev]
    · intro j hj he
      apply h1 ⟨j + 1, by omega, by omega, ?_⟩
      rw [← st.map.rev_rev x, he]

/-- A walk with distinct colours passes no edge `f_x`, `x ∈ S'(x₁)`, unless it ends at `λ(x)`. -/
private theorem not_awayLeafDart_of_walk (hI : Inv σ T st) {b : ℕ}
    (hb : ∀ y ∈ awaySide σ s, b ≠ st.leaf y) :
    ∀ (W : List ℕ) (a : ℕ), DartWalk st.map a W b → (W.map st.color).Nodup →
      (∀ y ∈ awaySide σ s, a ≠ st.leaf y) → ∀ x ∈ W, ¬ AwayLeafDart σ st s x := by
  intro W
  induction W with
  | nil => intro a _ _ _ x hx; simp at hx
  | cons x W ih =>
    intro a hW hnd ha
    obtain ⟨hx, hax, hW'⟩ := hW
    rw [List.map_cons, List.nodup_cons] at hnd
    have hxa : ¬ AwayLeafDart σ st s x := by
      rintro ⟨y, hy, rfl | rfl⟩
      · exact ha y hy (hax.eq_of_right (hI.leaf_rot y))
      · rw [st.map.rev_rev] at hW'
        cases W with
        | nil => exact hb y hy (hW'.eq_of_left (hI.leaf_rot y)).symm
        | cons x₂ W₂ =>
          obtain ⟨-, hv, -⟩ := hW'
          have e : st.leaf y = x₂ := hv.eq_of_left (hI.leaf_rot y)
          apply hnd.1
          rw [hI.color_rev _ (hI.leaf_mem y), e]
          exact List.mem_map_of_mem List.mem_cons_self
    intro x' hx'
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact hxa
    · refine ih (st.map.rev x) hW' hnd.2 (fun y hy he => hxa ⟨y, hy, Or.inr ?_⟩) x' hx'
      rw [← he, st.map.rev_rev]

/-- **An old walk off the edges `f_x`, `x ∈ S'(x₁)`, moves to the copy**: from a dart off `S'(x₁)` over its start to
one over its end, through the copies of its darts. -/
private theorem dartWalk_lift (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {b k' : ℕ}
    (hk' : k' ∈ (step σ st s).map.darts) (ha' : ¬ awayPart σ st s k')
    (hb : st.map.SameVertex b (below (pathDarts σ st s) st.next k')) :
    ∀ (W : List ℕ) (a k : ℕ), (∀ x ∈ W, ¬ AwayLeafDart σ st s x) → DartWalk st.map a W b →
      k ∈ (step σ st s).map.darts → ¬ awayPart σ st s k →
      st.map.SameVertex (below (pathDarts σ st s) st.next k) a →
      DartWalk (step σ st s).map k (W.map (lift st.map (pathDarts σ st s) st.next)) k' := by
  intro W
  induction W with
  | nil =>
    intro a k _ hW hk ha hka
    exact sameVertex_of_below hP hk hk' ha ha' ((hka.trans hW).trans hb)
  | cons x W ih =>
    intro a k hWa hW hk ha hka
    obtain ⟨hx, hax, hW'⟩ := hW
    have hxa := hWa x List.mem_cons_self
    obtain ⟨h1, h2, h3, -, h5⟩ := lift_spec hI hP hx hxa
    obtain ⟨g1, g2, g3, -, -⟩ := lift_spec hI hP (rev_mem_darts' hx) (not_awayLeafDart_rev hxa)
    refine ⟨h1, sameVertex_of_below hP hk h1 ha h2 ((hka.trans hax).trans h3.symm), ?_⟩
    rw [h5]
    exact ih _ _ (fun y hy => hWa y (List.mem_cons_of_mem _ hy)) hW' g1 g2 g3

/-- The copy of a walk has its colours. -/
private theorem map_color_lift (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {W : List ℕ}
    (hW : ∀ x ∈ W, x ∈ st.map.darts) (hWa : ∀ x ∈ W, ¬ AwayLeafDart σ st s x) :
    (W.map (lift st.map (pathDarts σ st s) st.next)).map (step σ st s).color = W.map st.color := by
  rw [List.map_map]
  exact List.map_congr_left fun x hx => (lift_spec hI hP (hW x hx) (hWa x hx)).2.2.2.1

/-- The dart below a dart off `S'(x₁)` is no edge `f_x` leaving `λ(x)`, `x ∈ S'(x₁)`. -/
private theorem below_ne_leaf (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k : ℕ}
    (hk : k ∈ (step σ st s).map.darts) (ha : ¬ awayPart σ st s k) :
    ∀ y ∈ awaySide σ s, below (pathDarts σ st s) st.next k ≠ st.leaf y := by
  intro y hy he
  rcases lt_or_ge k st.next with hlt | hge
  · rw [below_of_lt hlt] at he
    exact ha (Or.inr ⟨y, hy, he⟩)
  · obtain ⟨j, hj, hv⟩ := hP.ladder.below_of_ge hk hge
    rw [he] at hv
    exact leaf_not_sameVertex hI hP y hj hv

/-! ### Walks after the step -/

/-- The darts after the step: the old ones, the rungs `α_j, β_j`, and the copies `γ_j, δ_j`. -/
private theorem step_dart_cases (hP : PathFacts σ T st s seg) {k : ℕ} (hk : k ∈ (step σ st s).map.darts) :
    k ∈ st.map.darts ∨ ∃ j, j + 1 < (pathDarts σ st s).length ∧ (k = st.next + 4 * j ∨
      k = st.next + 4 * j + 1 ∨ (j + 2 < (pathDarts σ st s).length ∧
        (k = st.next + 4 * j + 2 ∨ k = st.next + 4 * j + 3))) := by
  rw [step_map, ladder_darts hP.ladder] at hk
  rcases hk with h | ⟨hge, hlt, hmod⟩
  · exact Or.inl h
  · exact Or.inr ⟨(k - st.next) / 4, by omega, by omega⟩

/-- The two darts of an edge have its colour after the step. -/
private theorem step_color_rev (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k : ℕ}
    (hk : k ∈ (step σ st s).map.darts) : (step σ st s).color ((step σ st s).map.rev k) = (step σ st s).color k := by
  have hL := hP.ladder
  have e : (step σ st s).map = ladder st.map (pathDarts σ st s) st.next := rfl
  rcases step_dart_cases hP hk with hkd | ⟨j, hj, rfl | rfl | ⟨hj2, rfl | rfl⟩⟩
  · have hkn := hI.lt_next k hkd
    rw [e, ladder_rev_of_lt hL hkn, step_color_of_lt (hI.lt_next _ (rev_mem_darts' hkd)), step_color_of_lt hkn,
      hI.color_rev k hkd]
  · rw [e, ladder_rev_alpha hL hj, step_color_alpha hj, step_color_beta hj]
  · rw [e, ladder_rev_beta hL hj, step_color_alpha hj, step_color_beta hj]
  · rw [e, ladder_rev_gamma hL hj2, step_color_gamma hj, step_color_delta hj]
  · rw [e, ladder_rev_delta hL hj2, step_color_gamma hj, step_color_delta hj]

/-- Every dart after the step has a colour. -/
private theorem step_color_isSome (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k : ℕ}
    (hk : k ∈ (step σ st s).map.darts) : ((step σ st s).color k).isSome := by
  have hL := hP.ladder
  have hd : ∀ m, m < (pathDarts σ st s).length → (st.color ((pathDarts σ st s).getD m 0)).isSome := by
    intro m hm
    obtain ⟨c, hc, -⟩ := hI.color_mem _ (hL.getD_mem hm)
    rw [hc]
    rfl
  rcases step_dart_cases hP hk with hkd | ⟨j, hj, rfl | rfl | ⟨hj2, rfl | rfl⟩⟩
  · obtain ⟨c, hc, -⟩ := hI.color_mem k hkd
    rw [step_color_of_lt (hI.lt_next k hkd), hc]
    rfl
  · rw [step_color_alpha hj]
    rfl
  · rw [step_color_beta hj]
    rfl
  · rw [step_color_gamma hj]
    exact hd _ hj
  · rw [step_color_delta hj]
    exact hd _ hj

/-- A walk read backwards keeps distinct colours. -/
private theorem walk_reverse (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k k' : ℕ} {w : List ℕ}
    (hw : DartWalk (step σ st s).map k w k') (hnd : (w.map (step σ st s).color).Nodup) :
    ∃ w', DartWalk (step σ st s).map k' w' k ∧ (w'.map (step σ st s).color).Nodup := by
  refine ⟨w.reverse.map (step σ st s).map.rev, hw.reverse, ?_⟩
  rw [List.map_map, List.map_reverse, List.nodup_reverse]
  have e : ((step σ st s).color ∘ (step σ st s).map.rev) = fun x => (step σ st s).color ((step σ st s).map.rev x) :=
    rfl
  rwa [e, List.map_congr_left fun x hx => step_color_rev hI hP (hw.mem_darts hx)]

/-- The old walks have distinct colours when they are as short as the sides allow. -/
private theorem Sides.exists_walk (hI : Inv σ T st) {Φ : ℕ → Finset (Split X)} (hΦ : Sides σ T st Φ) {a b : ℕ}
    (ha : a ∈ st.map.darts) (hb : b ∈ st.map.darts) :
    ∃ W, DartWalk st.map a W b ∧ (W.map st.color).Nodup := by
  obtain ⟨W, hW, hlen⟩ := hΦ.walk a ha b hb
  have hcol : ∀ k ∈ st.map.darts, (st.color k).isSome := fun k hk => by
    obtain ⟨c, hc, -⟩ := hI.color_mem k hk
    rw [hc]
    rfl
  exact ⟨W, hW, (hW.nodup_of_length_eq hΦ.rot hΦ.rev hcol ha hlen).1⟩

/-- An old walk does not use the new split. -/
private theorem not_some_mem_of_walk (hI : Inv σ T st) (hS : StepHyp σ T s) {a b : ℕ} {W : List ℕ}
    (hW : DartWalk st.map a W b) : some s ∉ W.map st.color := by
  intro hmem
  obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hmem
  obtain ⟨c, hc, hcT⟩ := hI.color_mem x (hW.mem_darts hx)
  rw [hc, Option.some.injEq] at hxs
  exact not_mem_withTrivial hS (hxs ▸ hcT)

/-- **Both ends off `S'(x₁)`**: a shortest old walk between the vertices below moves to the copy. -/
private theorem walk_off_off (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {Φ : ℕ → Finset (Split X)}
    (hΦ : Sides σ T st Φ) {k k' : ℕ} (hk : k ∈ (step σ st s).map.darts) (hk' : k' ∈ (step σ st s).map.darts)
    (ha : ¬ awayPart σ st s k) (ha' : ¬ awayPart σ st s k') :
    ∃ w, DartWalk (step σ st s).map k w k' ∧ (w.map (step σ st s).color).Nodup := by
  have hL := hP.ladder
  obtain ⟨W, hW, hnd⟩ := Sides.exists_walk hI hΦ (hL.below_mem hk) (hL.below_mem hk')
  have hWa := not_awayLeafDart_of_walk hI (below_ne_leaf hI hP hk' ha') W _ hW hnd (below_ne_leaf hI hP hk ha)
  refine ⟨W.map (lift st.map (pathDarts σ st s) st.next),
    dartWalk_lift hI hP hk' ha' (Equiv.Perm.SameCycle.refl _ _) W _ k hWa hW hk ha (Equiv.Perm.SameCycle.refl _ _),
    ?_⟩
  rwa [map_color_lift hI hP (fun x hx => hW.mem_darts hx) hWa]

/-- A dart on `S'(x₁)` joins an inner vertex `u_m` of the path through no dart, or through its edge `f_y`. -/
private theorem half_walk (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k : ℕ}
    (hk : k ∈ (step σ st s).map.darts) (ha : awayPart σ st s k) :
    ∃ m, 1 ≤ m ∧ m < (pathDarts σ st s).length ∧ ∃ H, DartWalk (step σ st s).map k H ((pathDarts σ st s).getD m 0) ∧
      (H = [] ∨ ∃ y ∈ awaySide σ s, k = st.leaf y ∧ H = [st.leaf y]) := by
  have hL := hP.ladder
  rcases ha with ⟨j, hj, hA⟩ | ⟨y, hy, rfl⟩
  · exact ⟨j + 1, by omega, hj, [], sameVertex_ladA hP hj hk (hL.mem_darts_ladder (hL.getD_mem hj)) hA
      (path_mem_ladA j), Or.inl rfl⟩
  · obtain ⟨j, hj, hA⟩ := rev_leaf_mem_ladA hP hy
    refine ⟨j + 1, by omega, hj, [st.leaf y], ⟨hk, Equiv.Perm.SameCycle.refl _ _, ?_⟩, Or.inr ⟨y, hy, rfl, rfl⟩⟩
    rw [show (step σ st s).map = ladder _ _ _ from rfl, ladder_rev_of_lt hL (leaf_lt hI y)]
    exact sameVertex_ladA hP hj (hL.mem_darts_ladder (rev_mem_darts' (hI.leaf_mem y)))
      (hL.mem_darts_ladder (hL.getD_mem hj)) hA (path_mem_ladA j)

/-- The part of the path `P` from `u_m` to `u_{m+n}`, a walk after the step. -/
private theorem spine_walk (hP : PathFacts σ T st s seg) :
    ∀ n m, 1 ≤ m → m + n < (pathDarts σ st s).length →
      DartWalk (step σ st s).map ((pathDarts σ st s).getD m 0)
        ((List.range' m n).map fun i => (pathDarts σ st s).getD i 0) ((pathDarts σ st s).getD (m + n) 0) := by
  have hL := hP.ladder
  intro n
  induction n with
  | zero =>
    intro m _ _
    exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    intro m hm hmn
    rw [List.range'_succ, List.map_cons]
    refine ⟨hL.mem_darts_ladder (hL.getD_mem (by omega)), Equiv.Perm.SameCycle.refl _ _, ?_⟩
    rw [show (step σ st s).map = ladder _ _ _ from rfl, ladder_rev_of_lt hL (hL.getD_lt (by omega)),
      show m + (n + 1) = m + 1 + n by omega]
    refine DartWalk.congr_left ?_ (ih (m + 1) (by omega) (by omega))
    exact sameVertex_ladA hP (by omega) (hL.mem_darts_ladder (rev_mem_darts' (hL.getD_mem (by omega))))
      (hL.mem_darts_ladder (hL.getD_mem (by omega))) (rev_path_mem_ladA m) (path_mem_ladA m)

/-- `getD` below the length. -/
private theorem getD_eq_getElem' {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- The inner edges of the path have distinct colours, splits of `T` (Lemma 1). -/
private theorem spine_colors (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m + n < (pathDarts σ st s).length) :
    (((List.range' m n).map fun i => (pathDarts σ st s).getD i 0).map (step σ st s).color).Nodup ∧
      ∀ c ∈ ((List.range' m n).map fun i => (pathDarts σ st s).getD i 0).map (step σ st s).color,
        ∃ t ∈ T, c = some t := by
  have hL := hP.ladder
  rw [List.map_map]
  constructor
  · refine List.Nodup.map_on ?_ List.nodup_range'
    intro i hi j hj he
    rw [List.mem_range'_1] at hi hj
    simp only [Function.comp_apply] at he
    rw [step_color_of_lt (hL.getD_lt (by omega)), step_color_of_lt (hL.getD_lt (by omega)),
      getD_eq_getElem' (by omega), getD_eq_getElem' (by omega)] at he
    have hnd := hP.color_nodup
    rwa [← List.getElem_map st.color (h := by simp; omega), ← List.getElem_map st.color (h := by simp; omega),
      hnd.getElem_inj_iff] at he
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    rw [List.mem_range'_1] at hi
    simp only [Function.comp_apply]
    rw [step_color_of_lt (hL.getD_lt (by omega))]
    obtain ⟨c, hc, -⟩ := hI.color_mem _ (hL.getD_mem (i := i) (by omega))
    exact ⟨c, (hP.color_iff i c (by omega) (by omega) hc).1, hc⟩

/-- The trivial splits are not in `T`. -/
private theorem trivialSplit_ne_some (hI : Inv σ T st) (y : X) {t : Split X} (ht : t ∈ T) :
    trivialSplit y ≠ some t := by
  intro h
  apply hI.nontrivial t ht
  unfold trivialSplit at h
  split_ifs at h with hy
  rw [Option.some.injEq] at h
  subst h
  exact ⟨{y}, Finset.mem_insert_self _ _, Finset.card_singleton y⟩

/-- The edge `f_y` keeps its colour. -/
private theorem step_color_leaf (hI : Inv σ T st) (y : X) :
    (step σ st s).color (st.leaf y) = trivialSplit y := by
  rw [step_color_of_lt (leaf_lt hI y), hI.leaf_color]

/-- The reverse of the edge `f_y` keeps its colour. -/
private theorem step_color_rev_leaf (hI : Inv σ T st) (hP : PathFacts σ T st s seg) (y : X) :
    (step σ st s).color ((step σ st s).map.rev (st.leaf y)) = trivialSplit y := by
  rw [step_color_rev hI hP (hP.ladder.mem_darts_ladder (hI.leaf_mem y)), step_color_leaf hI y]

/-- **Both ends on `S'(x₁)`**, the first nearer to `λ(x_p)` along the path: along the path `P`, whose colours are
distinct, and the edges `f_x`. -/
private theorem walk_on_on_le (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hP : PathFacts σ T st s seg)
    {k k' : ℕ} (hkk : k ≠ k') {m m' : ℕ} (hm : 1 ≤ m) (hmm : m ≤ m') (hm' : m' < (pathDarts σ st s).length)
    {H H' : List ℕ} (hH : DartWalk (step σ st s).map k H ((pathDarts σ st s).getD m 0))
    (hH' : DartWalk (step σ st s).map k' H' ((pathDarts σ st s).getD m' 0))
    (hHc : H = [] ∨ ∃ y ∈ awaySide σ s, k = st.leaf y ∧ H = [st.leaf y])
    (hH'c : H' = [] ∨ ∃ y ∈ awaySide σ s, k' = st.leaf y ∧ H' = [st.leaf y]) :
    ∃ w, DartWalk (step σ st s).map k w k' ∧ (w.map (step σ st s).color).Nodup := by
  have hsp := spine_walk hP (m' - m) m hm (by omega)
  rw [show m + (m' - m) = m' by omega] at hsp
  obtain ⟨hnd, hT⟩ := spine_colors hI hP (n := m' - m) hm (by omega)
  refine ⟨H ++ (((List.range' m (m' - m)).map fun i => (pathDarts σ st s).getD i 0) ++
    H'.reverse.map (step σ st s).map.rev), hH.append (hsp.append hH'.reverse), ?_⟩
  set L := ((List.range' m (m' - m)).map fun i => (pathDarts σ st s).getD i 0).map (step σ st s).color
  have hnot : ∀ y, trivialSplit y ∉ L := fun y hy => by
    obtain ⟨t, ht, he⟩ := hT _ hy
    exact trivialSplit_ne_some hI y ht he
  rw [List.map_append, List.map_append]
  rcases hHc with rfl | ⟨y, -, rfl, rfl⟩ <;> rcases hH'c with rfl | ⟨y', -, rfl, rfl⟩
  · simp only [List.map_nil, List.nil_append, List.append_nil, List.reverse_nil]
    exact hnd
  · simp only [List.map_nil, List.nil_append, List.reverse_cons, List.reverse_nil, List.map_cons,
      step_color_rev_leaf hI hP, List.nodup_append, List.nodup_cons, List.not_mem_nil, List.nodup_nil]
    refine ⟨hnd, ⟨not_false, trivial⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a ha b rfl rfl
    exact hnot y' ha
  · simp only [List.map_nil, List.append_nil, List.map_cons, step_color_leaf hI y, List.nodup_append,
      List.nodup_cons, List.not_mem_nil, List.nodup_nil, List.reverse_nil]
    refine ⟨⟨not_false, trivial⟩, hnd, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl b hb rfl
    exact hnot y hb
  · have hyy : y ≠ y' := fun h => hkk (by rw [h])
    simp only [List.map_nil, List.map_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
      step_color_leaf hI y, step_color_rev_leaf hI hP, List.nodup_append, List.nodup_cons, List.not_mem_nil,
      List.nodup_nil]
    refine ⟨⟨not_false, trivial⟩, ⟨hnd, ⟨not_false, trivial⟩, ?_⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a ha b rfl rfl
      exact hnot y' ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append]
      rintro a rfl b (hb | rfl) he
      · exact hnot y (he ▸ hb)
      · exact hyy (trivialSplit_inj h3 he)

/-- **Both ends on `S'(x₁)`.** -/
private theorem walk_on_on (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k k' : ℕ}
    (hk : k ∈ (step σ st s).map.darts) (hk' : k' ∈ (step σ st s).map.darts) (ha : awayPart σ st s k)
    (ha' : awayPart σ st s k') :
    ∃ w, DartWalk (step σ st s).map k w k' ∧ (w.map (step σ st s).color).Nodup := by
  by_cases hkk : k = k'
  · subst hkk
    exact ⟨[], Equiv.Perm.SameCycle.refl _ _, List.nodup_nil⟩
  obtain ⟨m, hm1, hm, H, hH, hHc⟩ := half_walk hI hP hk ha
  obtain ⟨m', hm1', hm', H', hH', hH'c⟩ := half_walk hI hP hk' ha'
  rcases le_total m m' with hle | hle
  · exact walk_on_on_le h3 hI hP hkk hm1 hle hm' hH hH' hHc hH'c
  · obtain ⟨w, hw, hnd⟩ := walk_on_on_le h3 hI hP (Ne.symm hkk) hm1' hle hm hH' hH hH'c hHc
    exact walk_reverse hI hP hw hnd

/-- The darts of the vertices along a walk from `a` through `R`: `z_0 = a` and `z_{i+1} = rev R_i`. -/
private def walkVert (M : CombinatorialMap ℕ) (a : ℕ) (R : List ℕ) (i : ℕ) : ℕ := (a :: R.map M.rev).getD i 0

/-- A walk splits at each of its vertices. -/
private theorem DartWalk.split {M : CombinatorialMap ℕ} {a b : ℕ} {R : List ℕ} (hR : DartWalk M a R b) {i : ℕ}
    (hi : i ≤ R.length) :
    DartWalk M a (R.take i) (walkVert M a R i) ∧ DartWalk M (walkVert M a R i) (R.drop i) b := by
  induction R generalizing a i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨Equiv.Perm.SameCycle.refl _ _, hR⟩
  | cons x R ih =>
    rcases i with _ | i
    · exact ⟨Equiv.Perm.SameCycle.refl _ _, hR⟩
    · obtain ⟨hx, hax, hR'⟩ := hR
      obtain ⟨h1, h2⟩ := ih hR' (i := i) (by simpa using hi)
      have e : walkVert M a (x :: R) (i + 1) = walkVert M (M.rev x) R i := by
        simp only [walkVert, List.map_cons, List.getD_cons_succ]
      rw [e]
      exact ⟨⟨hx, hax, h1⟩, h2⟩

/-- A sum of distinct colours holds exactly these colours. -/
private theorem mem_foldr_symmDiff_iff {α β : Type*} [DecidableEq β] (col : α → Option β) (L : List α)
    (hnd : (L.map col).Nodup) {c : β} :
    c ∈ (L.map fun k => (col k).toFinset).foldr symmDiff ∅ ↔ some c ∈ L.map col := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.foldr_cons, Finset.mem_symmDiff, ih hnd.2, List.mem_cons, Option.mem_toFinset,
      Option.mem_def]
    by_cases h : col x = some c
    · rw [h] at hnd
      have := hnd.1
      tauto
    · have h' : ¬ some c = col x := fun e => h e.symm
      tauto

/-- The colours of a walk with distinct colours are the colours separating its ends. -/
private theorem DartWalk.mem_colors_iff {M : CombinatorialMap ℕ} {α : Type*} [DecidableEq α]
    {Φ : ℕ → Finset α} {col : ℕ → Option α} (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k)
    (hrev : ∀ k ∈ M.darts, Φ (M.rev k) = symmDiff (Φ k) (col k).toFinset) {a b : ℕ} {w : List ℕ}
    (ha : a ∈ M.darts) (hw : DartWalk M a w b) (hnd : (w.map col).Nodup) (c : α) :
    c ∈ symmDiff (Φ a) (Φ b) ↔ some c ∈ w.map col := by
  rw [hw.symmDiff_phi hrot hrev ha]
  exact mem_foldr_symmDiff_iff col w hnd

/-- **One end on `S'(x₁)`, the other off it**, the source's argument: a shortest old walk `R` from the vertex below
the first end to the vertex below the second leaves the path last at some `u_m`; the walk runs along the path from the
first end to `u_m` instead ("alter it to run along `P` from where it originally first meets `P` to where it last leaves
`P`"), crosses the rung `f_m` ("by inserting an edge of color `S_t` into `R` appropriately, we obtain a shortest path
from `v` to `w` in `G_t`"), and goes on along the rest of `R`, which leaves `u'_m`. The colours of the part along the
path are those of the part of `R` it replaces, those separating its ends. -/
private theorem walk_on_off (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s)
    (hP : PathFacts σ T st s seg) {Φ : ℕ → Finset (Split X)} (hΦ : Sides σ T st Φ) {k k' : ℕ}
    (hk : k ∈ (step σ st s).map.darts) (hk' : k' ∈ (step σ st s).map.darts) (ha : awayPart σ st s k)
    (ha' : ¬ awayPart σ st s k') :
    ∃ w, DartWalk (step σ st s).map k w k' ∧ (w.map (step σ st s).color).Nodup := by
  have hL := hP.ladder
  have e : (step σ st s).map = ladder st.map (pathDarts σ st s) st.next := rfl
  have hka := hL.below_mem hk
  obtain ⟨R, hR, hnd⟩ := Sides.exists_walk hI hΦ hka (hL.below_mem hk')
  -- the vertices of `R` at inner vertices of the path; the first or the second is one
  let Q : ℕ → Prop := fun i => ∃ m, 1 ≤ m ∧ m < (pathDarts σ st s).length ∧
    st.map.SameVertex (walkVert st.map (below (pathDarts σ st s) st.next k) R i) ((pathDarts σ st s).getD m 0)
  have hex : ∃ i, i ≤ R.length ∧ Q i := by
    rcases ha with ⟨j, hj, hA⟩ | ⟨y, hy, rfl⟩
    · exact ⟨0, Nat.zero_le _, j + 1, by omega, hj, hL.below_ladA hj hA⟩
    · obtain ⟨j, hj, hA⟩ := rev_leaf_mem_ladA hP hy
      have hlt := leaf_lt hI y
      simp only [Q]
      rw [below_of_lt hlt] at hR ⊢
      obtain ⟨x, R', rfl⟩ : ∃ x R', R = x :: R' := by
        cases R with
        | nil => exact absurd (hR.eq_of_left (hI.leaf_rot y)).symm (below_ne_leaf hI hP hk' ha' y hy)
        | cons x R' => exact ⟨x, R', rfl⟩
      obtain rfl : st.leaf y = x := hR.2.1.eq_of_left (hI.leaf_rot y)
      have hv := hL.below_ladA hj hA
      rw [below_of_lt (hI.lt_next _ (rev_mem_darts' (hI.leaf_mem y)))] at hv
      exact ⟨1, by simp, j + 1, by omega, hj, hv⟩
  -- the last of them, `u_m`
  set i₀ := Nat.findGreatest Q R.length
  have hi₀ : i₀ ≤ R.length := Nat.findGreatest_le _
  obtain ⟨m, hm1, hm, hv⟩ : Q i₀ := by
    obtain ⟨i, hi, hOn⟩ := hex
    exact Nat.findGreatest_spec (P := Q) hi hOn
  have hm' : m - 1 + 1 = m := by omega
  obtain ⟨hR1, hR2⟩ := hR.split hi₀
  have hsplit : ((R.take i₀).map st.color ++ (R.drop i₀).map st.color).Nodup := by
    rw [← List.map_append, List.take_append_drop]
    exact hnd
  obtain ⟨hnd1, hnd2, hdisj⟩ := List.nodup_append.1 hsplit
  -- the walk along the path from `k` to `u_m`
  have hdm : (pathDarts σ st s).getD m 0 ∈ (step σ st s).map.darts := hL.mem_darts_ladder (hL.getD_mem hm)
  have hAm : (pathDarts σ st s).getD m 0 ∈ ladA st.map (pathDarts σ st s) st.next (m - 1) := by
    rw [← hm']
    exact path_mem_ladA (m - 1)
  obtain ⟨W, hW, hWnd⟩ := walk_on_on h3 hI hP hk hdm ha (awayPart_of_ladA (by omega) hAm)
  -- its colours are those of the part of `R` up to `u_m`
  have hWc : ∀ c', c' ∈ W.map (step σ st s).color → c' ∈ (R.take i₀).map st.color := by
    intro c' hc'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (step_color_isSome hI hP (hW.mem_darts hx))
    rw [hc] at hc' ⊢
    have h1 := (hW.mem_colors_iff (fun _ hk => newSides_rot hI hP hΦ hk) (fun _ hk => newSides_rev h3 hI hS hP hΦ hk)
      hk hWnd c).2 hc'
    have hz : walkVert st.map (below (pathDarts σ st s) st.next k) R i₀ ∈ st.map.darts :=
      mem_darts_of_sameVertex' hv.symm (hL.getD_mem hm)
    rw [← hR1.mem_colors_iff hΦ.rot hΦ.rev hka hnd1, ← phi_eq_of_sameVertex hΦ.rot hz hv]
    unfold newSides at h1
    rw [ite_eq_left ha, ite_eq_left (awayPart_of_ladA (by omega) hAm), below_of_lt (hL.getD_lt hm)] at h1
    simp only [Finset.mem_symmDiff, Finset.mem_insert] at h1 ⊢
    tauto
  -- the rest of `R` after `u_m`, from `u'_m`
  have hWa := not_awayLeafDart_of_walk hI (below_ne_leaf hI hP hk' ha') _ _ hR2 hnd2
    (fun y _ he => leaf_not_sameVertex hI hP y (j := m - 1) (by omega) (by rw [hm', ← he]; exact hv))
  have hβ : DartWalk (step σ st s).map (st.next + 4 * (m - 1) + 1)
      ((R.drop i₀).map (lift st.map (pathDarts σ st s) st.next)) k' := by
    refine dartWalk_lift hI hP hk' ha' (Equiv.Perm.SameCycle.refl _ _) _ _ _ hWa hR2 (hL.beta_mem (by omega))
      (not_awayPart_of_ladB hI hP (by omega) (beta_mem_ladB (m - 1))) ?_
    rw [below_beta, hm']
    exact hv.symm
  refine ⟨W ++ ((st.next + 4 * (m - 1)) :: (R.drop i₀).map (lift st.map (pathDarts σ st s) st.next)),
    hW.append ⟨hL.alpha_mem (by omega), sameVertex_ladA hP (by omega) hdm (hL.alpha_mem (by omega)) hAm
      (alpha_mem_ladA (m - 1)), ?_⟩, ?_⟩
  · rw [e, ladder_rev_alpha hL (by omega)]
    exact hβ
  · rw [List.map_append, List.map_cons, map_color_lift hI hP (fun x hx => hR2.mem_darts hx) hWa,
      step_color_alpha (by omega), List.nodup_append, List.nodup_cons]
    refine ⟨hWnd, ⟨not_some_mem_of_walk hI hS hR2, hnd2⟩, ?_⟩
    intro a ha b hb hab
    subst hab
    have ha' := hWc a ha
    rcases List.mem_cons.1 hb with rfl | hb
    · exact not_some_mem_of_walk hI hS hR1 ha'
    · exact hdisj a ha' a hb rfl

/-- The sides after the step make the colouring isometric. -/
private theorem newSides_sides (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s)
    (hP : PathFacts σ T st s seg) {Φ : ℕ → Finset (Split X)} (hΦ : Sides σ T st Φ) :
    Sides σ (insert s T) (step σ st s) (newSides σ st s Φ) where
  rot _ hk := newSides_rot hI hP hΦ hk
  rev _ hk := newSides_rev h3 hI hS hP hΦ hk
  leaf x c := newSides_leaf h3 hI hP hΦ x c
  walk k hk k' hk' := by
    have hw : ∃ w, DartWalk (step σ st s).map k w k' ∧ (w.map (step σ st s).color).Nodup := by
      by_cases ha : awayPart σ st s k <;> by_cases ha' : awayPart σ st s k'
      · exact walk_on_on h3 hI hP hk hk' ha ha'
      · exact walk_on_off h3 hI hS hP hΦ hk hk' ha ha'
      · obtain ⟨w, hw, hnd⟩ := walk_on_off h3 hI hS hP hΦ hk' hk ha' ha
        exact walk_reverse hI hP hw hnd
      · exact walk_off_off hI hP hΦ hk hk' ha ha'
    obtain ⟨w, hw, hnd⟩ := hw
    exact ⟨w, hw, (DartWalk.card_symmDiff_eq (fun _ hk => newSides_rot hI hP hΦ hk)
      (fun _ hk => newSides_rev h3 hI hS hP hΦ hk) (fun _ hk => step_color_isSome hI hP hk) hk hw hnd).symm⟩

/-! ### Cycles and blobs after the step -/

/-- Lying on a common cycle is symmetric. -/
private theorem onDartCycle_symm {M : CombinatorialMap ℕ} {k k' : ℕ} (h : OnDartCycle M k k') :
    OnDartCycle M k' k := by
  obtain ⟨w, hw, h1, h2⟩ := h
  exact ⟨w, hw, h2, h1⟩

/-- Lying in a common blob is symmetric. -/
private theorem dartBlob_symm {M : CombinatorialMap ℕ} {k k' : ℕ} (h : DartBlob M k k') : DartBlob M k' k := by
  induction h with
  | single h => exact .single (onDartCycle_symm h)
  | tail _ h ih => exact .head (onDartCycle_symm h) ih

/-- Lying on a cycle is a property of an edge, not of its dart. -/
private theorem onDartCycle_rev_left {M : CombinatorialMap ℕ} {k k' : ℕ} (h : OnDartCycle M k k') :
    OnDartCycle M (M.rev k) k' := by
  obtain ⟨w, hw, h1, h2⟩ := h
  exact ⟨w, hw, by rw [M.rev_rev]; exact h1.symm, h2⟩

/-- Lying in a blob is a property of an edge, not of its dart. -/
private theorem dartBlob_rev_left {M : CombinatorialMap ℕ} {k k' : ℕ} (h : DartBlob M k k') :
    DartBlob M (M.rev k) k' := by
  induction h with
  | single h => exact .single (onDartCycle_rev_left h)
  | tail _ h ih => exact .tail ih h

/-- Lying in a blob is a property of an edge, not of its dart. -/
private theorem dartBlob_rev_right {M : CombinatorialMap ℕ} {k k' : ℕ} (h : DartBlob M k k') :
    DartBlob M k (M.rev k') :=
  dartBlob_symm (dartBlob_rev_left (dartBlob_symm h))

/-- A dart of `u_{j+1}` after the step has only darts of `u_{j+1}` at its vertex. -/
private theorem mem_ladA_of_sameVertex (hP : PathFacts σ T st s seg) {j k k' : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) (hk : k ∈ (step σ st s).map.darts)
    (hk' : k' ∈ (step σ st s).map.darts) (hA : k ∈ ladA st.map (pathDarts σ st s) st.next j)
    (hv : (step σ st s).map.SameVertex k k') : k' ∈ ladA st.map (pathDarts σ st s) st.next j := by
  have hL := hP.ladder
  rcases (sameVertex_ladder_iff hL hk hk').1 hv with ⟨hlt, hu, -⟩ | ⟨j', hj', hA1, hA2⟩ | ⟨j', hj', hB1, -⟩
  · have := hL.below_ladA hj hA
    rw [below_of_lt hlt] at this
    exact absurd this (hu j hj)
  · rwa [hL.ladA_inj hj hj' hA hA1]
  · exact (hL.not_mem_ladA_ladB hj hj' hA hB1).elim

/-- A dart of `u'_{j+1}` after the step has only darts of `u'_{j+1}` at its vertex. -/
private theorem mem_ladB_of_sameVertex (hP : PathFacts σ T st s seg) {j k k' : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) (hk : k ∈ (step σ st s).map.darts)
    (hk' : k' ∈ (step σ st s).map.darts) (hB : k ∈ ladB st.map (pathDarts σ st s) st.next j)
    (hv : (step σ st s).map.SameVertex k k') : k' ∈ ladB st.map (pathDarts σ st s) st.next j := by
  have hL := hP.ladder
  rcases (sameVertex_ladder_iff hL hk hk').1 hv with ⟨hlt, hu, -⟩ | ⟨j', hj', hA1, -⟩ | ⟨j', hj', hB1, hB2⟩
  · have := hL.below_ladB hj hB
    rw [below_of_lt hlt] at this
    exact absurd this (hu j hj)
  · exact (hL.not_mem_ladA_ladB hj' hj hA1 hB).elim
  · rwa [hL.ladB_inj hj hj' hB hB1]

/-- **The parallelogram** `rev d_{j+1}, α_j, γ_j, β_{j+1}`, of the vertices `u_{j+2}, u_{j+1}, u'_{j+1}, u'_{j+2}`, is
a cycle after the step. -/
private theorem quad_cycle (hP : PathFacts σ T st s seg) {j : ℕ} (hj : j + 2 < (pathDarts σ st s).length) :
    DartCycle (step σ st s).map [st.map.rev ((pathDarts σ st s).getD (j + 1) 0), st.next + 4 * j,
      st.next + 4 * j + 2, st.next + 4 * (j + 1) + 1] := by
  have hL := hP.ladder
  have e : (step σ st s).map = ladder st.map (pathDarts σ st s) st.next := rfl
  have hj1 : j + 1 < (pathDarts σ st s).length := by omega
  have d0 : st.map.rev ((pathDarts σ st s).getD (j + 1) 0) ∈ (step σ st s).map.darts :=
    hL.mem_darts_ladder (rev_mem_darts' (hL.getD_mem hj1))
  have d0' : (pathDarts σ st s).getD (j + 1) 0 ∈ (step σ st s).map.darts := hL.mem_darts_ladder (hL.getD_mem hj1)
  have d1 : st.next + 4 * j ∈ (step σ st s).map.darts := hL.alpha_mem hj1
  have d1' : st.next + 4 * j + 1 ∈ (step σ st s).map.darts := hL.beta_mem hj1
  have d2 : st.next + 4 * j + 2 ∈ (step σ st s).map.darts := hL.gamma_mem hj
  have d2' : st.next + 4 * j + 3 ∈ (step σ st s).map.darts := hL.delta_mem hj
  have d3 : st.next + 4 * (j + 1) + 1 ∈ (step σ st s).map.darts := hL.beta_mem hj
  have d3' : st.next + 4 * (j + 1) ∈ (step σ st s).map.darts := hL.alpha_mem hj
  have A0 : st.map.rev ((pathDarts σ st s).getD (j + 1) 0) ∈ ladA st.map (pathDarts σ st s) st.next (j + 1) :=
    rev_path_mem_ladA (j + 1)
  have A1 : st.next + 4 * j ∈ ladA st.map (pathDarts σ st s) st.next j := alpha_mem_ladA j
  have B2 : st.next + 4 * j + 2 ∈ ladB st.map (pathDarts σ st s) st.next j := gamma_mem_ladB hj
  have B3 : st.next + 4 * (j + 1) + 1 ∈ ladB st.map (pathDarts σ st s) st.next (j + 1) := beta_mem_ladB (j + 1)
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ =>
      show (step σ st s).map.SameVertex ((step σ st s).map.rev (st.map.rev ((pathDarts σ st s).getD (j + 1) 0)))
        (st.next + 4 * j)
      rw [e, ladder_rev_of_lt hL (hL.rev_getD_lt hj1), st.map.rev_rev]
      exact sameVertex_ladA hP hj1 d0' d1 (path_mem_ladA j) A1
    | 1, _ =>
      show (step σ st s).map.SameVertex ((step σ st s).map.rev (st.next + 4 * j)) (st.next + 4 * j + 2)
      rw [e, ladder_rev_alpha hL hj1]
      exact sameVertex_ladB hP hj1 d1' d2 (beta_mem_ladB j) B2
    | 2, _ =>
      show (step σ st s).map.SameVertex ((step σ st s).map.rev (st.next + 4 * j + 2)) (st.next + 4 * (j + 1) + 1)
      rw [e, ladder_rev_gamma hL hj]
      exact sameVertex_ladB hP hj d2' d3 (delta_mem_ladB j) B3
    | 3, _ =>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, List.getD_cons_succ,
        List.getD_cons_zero]
      rw [e, ladder_rev_beta hL hj]
      exact sameVertex_ladA hP hj d3' d0 (alpha_mem_ladA (j + 1)) A0
    | n + 4, h => omega
  · have nAA : ∀ {a b j₁ j₂}, j₁ + 1 < (pathDarts σ st s).length → j₂ + 1 < (pathDarts σ st s).length → j₁ ≠ j₂ →
        a ∈ (step σ st s).map.darts → b ∈ (step σ st s).map.darts →
        a ∈ ladA st.map (pathDarts σ st s) st.next j₁ → b ∈ ladA st.map (pathDarts σ st s) st.next j₂ →
        ¬ (step σ st s).map.SameVertex a b := fun h1 h2 hne ha hb hA hA' hv =>
      hne (hL.ladA_inj h1 h2 (mem_ladA_of_sameVertex hP h1 ha hb hA hv) hA')
    have nBB : ∀ {a b j₁ j₂}, j₁ + 1 < (pathDarts σ st s).length → j₂ + 1 < (pathDarts σ st s).length → j₁ ≠ j₂ →
        a ∈ (step σ st s).map.darts → b ∈ (step σ st s).map.darts →
        a ∈ ladB st.map (pathDarts σ st s) st.next j₁ → b ∈ ladB st.map (pathDarts σ st s) st.next j₂ →
        ¬ (step σ st s).map.SameVertex a b := fun h1 h2 hne ha hb hB hB' hv =>
      hne (hL.ladB_inj h1 h2 (mem_ladB_of_sameVertex hP h1 ha hb hB hv) hB')
    have nAB : ∀ {a b j₁ j₂}, j₁ + 1 < (pathDarts σ st s).length → j₂ + 1 < (pathDarts σ st s).length →
        a ∈ (step σ st s).map.darts → b ∈ (step σ st s).map.darts →
        a ∈ ladA st.map (pathDarts σ st s) st.next j₁ → b ∈ ladB st.map (pathDarts σ st s) st.next j₂ →
        ¬ (step σ st s).map.SameVertex a b := fun h1 h2 ha hb hA hB hv =>
      hL.not_mem_ladA_ladB h1 h2 (mem_ladA_of_sameVertex hP h1 ha hb hA hv) hB
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true]
    refine ⟨⟨nAA hj hj1 (by omega) d0 d1 A0 A1, nAB hj hj1 d0 d2 A0 B2, nAB hj hj d0 d3 A0 B3⟩,
      ⟨nAB hj1 hj1 d1 d2 A1 B2, nAB hj1 hj d1 d3 A1 B3⟩, nBB hj1 hj (by omega) d2 d3 B2 B3, fun _ h => h.elim⟩

/-- The edges of the parallelogram `j` lie on a common cycle. -/
private theorem onDartCycle_quad (hP : PathFacts σ T st s seg) {j : ℕ} (hj : j + 2 < (pathDarts σ st s).length)
    {k k' : ℕ}
    (hk : k ∈ [st.map.rev ((pathDarts σ st s).getD (j + 1) 0), st.next + 4 * j, st.next + 4 * j + 2,
      st.next + 4 * (j + 1) + 1] ∨ (step σ st s).map.rev k ∈ [st.map.rev ((pathDarts σ st s).getD (j + 1) 0),
      st.next + 4 * j, st.next + 4 * j + 2, st.next + 4 * (j + 1) + 1])
    (hk' : k' ∈ [st.map.rev ((pathDarts σ st s).getD (j + 1) 0), st.next + 4 * j, st.next + 4 * j + 2,
      st.next + 4 * (j + 1) + 1] ∨ (step σ st s).map.rev k' ∈ [st.map.rev ((pathDarts σ st s).getD (j + 1) 0),
      st.next + 4 * j, st.next + 4 * j + 2, st.next + 4 * (j + 1) + 1]) :
    OnDartCycle (step σ st s).map k k' :=
  ⟨_, quad_cycle hP hj, hk, hk'⟩

/-- The next position on a cycle of length `L`. -/
private theorem mod_succ_eq {i L : ℕ} (hi : i < L) : (i + 1) % L = if i + 1 < L then i + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i + 1 = L by omega, Nat.mod_self]

/-- On a cycle, no dart arrives at a vertex of degree one. -/
private theorem DartCycle.rot_rev_ne {M : CombinatorialMap ℕ} {w : List ℕ} (hw : DartCycle M w) {i : ℕ}
    (hi : i < w.length) : M.rot (M.rev (w.getD i 0)) ≠ M.rev (w.getD i 0) := by
  intro hfix
  obtain ⟨hL, -, hnext, hpair⟩ := hw
  have hi1 : (i + 1) % w.length < w.length := Nat.mod_lt _ (by omega)
  have e1 : M.rev (w.getD i 0) = w.getD ((i + 1) % w.length) 0 := (hnext i hi).eq_of_left hfix
  have h2 := hnext _ hi1
  rw [← e1, M.rev_rev] at h2
  have hi2 : ((i + 1) % w.length + 1) % w.length < w.length := Nat.mod_lt _ (by omega)
  have hne : i ≠ ((i + 1) % w.length + 1) % w.length := by
    rw [mod_succ_eq hi]
    split_ifs with h1
    · rw [mod_succ_eq h1]
      split_ifs <;> omega
    · rw [mod_succ_eq (show 0 < w.length by omega)]
      split_ifs <;> omega
  rw [List.pairwise_iff_getElem] at hpair
  rw [getD_eq_getElem' hi, getD_eq_getElem' hi2] at h2
  rcases lt_or_gt_of_ne hne with h | h
  · exact hpair _ _ hi hi2 h h2
  · exact hpair _ _ hi2 hi h h2.symm

/-- On a cycle, no dart is alone at its vertex. -/
private theorem DartCycle.rot_ne {M : CombinatorialMap ℕ} {w : List ℕ} (hw : DartCycle M w) {i : ℕ}
    (hi : i < w.length) : M.rot (w.getD i 0) ≠ w.getD i 0 := by
  intro hfix
  have hL := hw.1
  have hi' : (if i = 0 then w.length - 1 else i - 1) < w.length := by split_ifs <;> omega
  have he : ((if i = 0 then w.length - 1 else i - 1) + 1) % w.length = i := by
    split_ifs with h0
    · rw [show w.length - 1 + 1 = w.length by omega, Nat.mod_self, h0]
    · rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
  have h1 := hw.2.2.1 _ hi'
  rw [he] at h1
  apply hw.rot_rev_ne hi'
  rw [h1.eq_of_right hfix]
  exact hfix

/-- A cycle passes no edge `f_x`. -/
private theorem DartCycle.not_awayLeafDart (hI : Inv σ T st) {w : List ℕ} (hw : DartCycle st.map w) :
    ∀ x ∈ w, ¬ AwayLeafDart σ st s x := by
  rintro x hx ⟨y, -, hxy⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  rw [← getD_eq_getElem' hi] at hxy
  rcases hxy with he | he
  · exact hw.rot_ne hi (by rw [he]; exact hI.leaf_rot y)
  · apply hw.rot_rev_ne hi
    rw [he, st.map.rev_rev]
    exact hI.leaf_rot y

/-- `getD` of a mapped list below its length. -/
private theorem getD_map_eq {f : ℕ → ℕ} {w : List ℕ} {i : ℕ} (hi : i < w.length) :
    (w.map f).getD i 0 = f (w.getD i 0) := by
  rw [getD_eq_getElem' (by simpa using hi), List.getElem_map, getD_eq_getElem' hi]

/-- **A cycle before the step moves to the copy.** -/
private theorem dartCycle_lift (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {w : List ℕ}
    (hw : DartCycle st.map w) :
    DartCycle (step σ st s).map (w.map (lift st.map (pathDarts σ st s) st.next)) := by
  have hL := hP.ladder
  have hwa := hw.not_awayLeafDart (s := s) hI
  have hwd := hw.2.1
  have spec := fun x (hx : x ∈ w) => lift_spec hI hP (hwd x hx) (hwa x hx)
  refine ⟨by simpa using hw.1, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact (spec x hx).1
  · intro i hi
    rw [List.length_map] at hi ⊢
    have hi1 : (i + 1) % w.length < w.length := Nat.mod_lt _ (by omega)
    have hx : w.getD i 0 ∈ w := by rw [getD_eq_getElem' hi]; exact List.getElem_mem hi
    have hx1 : w.getD ((i + 1) % w.length) 0 ∈ w := by rw [getD_eq_getElem' hi1]; exact List.getElem_mem hi1
    rw [getD_map_eq hi, getD_map_eq hi1, (spec _ hx).2.2.2.2]
    obtain ⟨a1, a2, a3, -, -⟩ := lift_spec hI hP (rev_mem_darts' (hwd _ hx)) (not_awayLeafDart_rev (hwa _ hx))
    obtain ⟨b1, b2, b3, -, -⟩ := spec _ hx1
    exact sameVertex_of_below hP a1 b1 a2 b2 ((a3.trans (hw.2.2.1 i hi)).trans b3.symm)
  · rw [List.pairwise_map]
    refine hw.2.2.2.imp_of_mem fun ha hb hab hv => hab ?_
    obtain ⟨a1, -, a3, -, -⟩ := spec _ ha
    obtain ⟨b1, -, b3, -, -⟩ := spec _ hb
    exact (a3.symm.trans (hL.sameVertex_below a1 b1 hv)).trans b3

/-- An edge on an old cycle has its copy on the copy of the cycle. -/
private theorem lift_mem_or {w : List ℕ} (hI : Inv σ T st) (hP : PathFacts σ T st s seg) (hw : DartCycle st.map w)
    {k : ℕ} (hk : k ∈ w ∨ st.map.rev k ∈ w) :
    lift st.map (pathDarts σ st s) st.next k ∈ w.map (lift st.map (pathDarts σ st s) st.next) ∨
      (step σ st s).map.rev (lift st.map (pathDarts σ st s) st.next k) ∈
        w.map (lift st.map (pathDarts σ st s) st.next) := by
  rcases hk with hk | hk
  · exact Or.inl (List.mem_map_of_mem hk)
  · right
    have hd : k ∈ st.map.darts := by
      have := rev_mem_darts' (hw.2.1 _ hk)
      rwa [st.map.rev_rev] at this
    have ha : ¬ AwayLeafDart σ st s k := by
      have := not_awayLeafDart_rev (hw.not_awayLeafDart (s := s) hI _ hk)
      rwa [st.map.rev_rev] at this
    rw [(lift_spec hI hP hd ha).2.2.2.2]
    exact List.mem_map_of_mem hk

/-- **Blobs before the step move to the copy.** -/
private theorem dartBlob_lift (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k k' : ℕ}
    (h : DartBlob st.map k k') :
    DartBlob (step σ st s).map (lift st.map (pathDarts σ st s) st.next k)
      (lift st.map (pathDarts σ st s) st.next k') := by
  have hon : ∀ a b, OnDartCycle st.map a b → OnDartCycle (step σ st s).map (lift st.map (pathDarts σ st s) st.next a)
      (lift st.map (pathDarts σ st s) st.next b) := by
    rintro a b ⟨w, hw, ha, hb⟩
    exact ⟨_, dartCycle_lift hI hP hw, lift_mem_or hI hP hw ha, lift_mem_or hI hP hw hb⟩
  induction h with
  | single h => exact .single (hon _ _ h)
  | tail _ h ih => exact .tail ih (hon _ _ h)

/-! ### Splits -/

/-- A split is compatible with itself. -/
private theorem compatible_refl (c : Split X) : c.Compatible c := by
  obtain ⟨A, -, -, hA⟩ := c.2
  refine ⟨A, ?_, Aᶜ, ?_, disjoint_compl_right⟩ <;> rw [hA] <;> simp

/-- Compatibility is symmetric. -/
private theorem compatible_symm {c t : Split X} (h : c.Compatible t) : t.Compatible c := by
  obtain ⟨A, hA, B, hB, hd⟩ := h
  exact ⟨B, hB, A, hA, hd.symm⟩

/-- A trivial split is compatible with every split. -/
private theorem compatible_of_trivial {c : Split X} (hc : IsTrivialSplit c) (t : Split X) : c.Compatible t := by
  obtain ⟨A, hA, hcard⟩ := hc
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard
  obtain ⟨B, -, -, hB⟩ := t.2
  by_cases hx : x ∈ B
  · refine ⟨{x}, hA, Bᶜ, by rw [hB]; simp, ?_⟩
    rw [Finset.disjoint_singleton_left, Finset.mem_compl, not_not]
    exact hx
  · exact ⟨{x}, hA, B, by rw [hB]; simp, Finset.disjoint_singleton_left.2 hx⟩

/-- The colours after the step are `s` and the splits represented before it. -/
private theorem step_color_mem (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k : ℕ}
    (hk : k ∈ (step σ st s).map.darts) {c : Split X} (hc : (step σ st s).color k = some c) :
    c = s ∨ c ∈ withTrivial T := by
  have hL := hP.ladder
  rcases step_dart_cases hP hk with hkd | ⟨j, hj, rfl | rfl | ⟨hj2, rfl | rfl⟩⟩
  · rw [step_color_of_lt (hI.lt_next k hkd)] at hc
    obtain ⟨c', hc', hT⟩ := hI.color_mem k hkd
    rw [hc', Option.some.injEq] at hc
    exact Or.inr (hc ▸ hT)
  · rw [step_color_alpha hj, Option.some.injEq] at hc
    exact Or.inl hc.symm
  · rw [step_color_beta hj, Option.some.injEq] at hc
    exact Or.inl hc.symm
  all_goals
    first | rw [step_color_gamma hj] at hc | rw [step_color_delta hj] at hc
    obtain ⟨c', hc', hT⟩ := hI.color_mem _ (hL.getD_mem hj)
    rw [hc', Option.some.injEq] at hc
    exact Or.inr (hc ▸ hT)

/-- The edges of the path have distinct colours. -/
private theorem path_color_inj (hP : PathFacts σ T st s seg) {i j : ℕ} (hi : i < (pathDarts σ st s).length)
    (hj : j < (pathDarts σ st s).length)
    (h : st.color ((pathDarts σ st s).getD i 0) = st.color ((pathDarts σ st s).getD j 0)) : i = j := by
  rw [getD_eq_getElem' hi, getD_eq_getElem' hj, ← List.getElem_map st.color (h := by simpa using hi),
    ← List.getElem_map st.color (h := by simpa using hj), hP.color_nodup.getElem_inj_iff] at h
  exact h

/-- The rungs `f_{j+1}` and `f_{j+2}` lie on the parallelogram `j`. -/
private theorem onDartCycle_rungs (hP : PathFacts σ T st s seg) {j : ℕ} (hj : j + 2 < (pathDarts σ st s).length) :
    OnDartCycle (step σ st s).map (st.next + 4 * j) (st.next + 4 * (j + 1)) := by
  refine onDartCycle_quad hP hj (Or.inl (by simp)) (Or.inr ?_)
  rw [show (step σ st s).map = ladder _ _ _ from rfl, ladder_rev_alpha hP.ladder hj]
  simp

/-- The rung `f_{j+1}` lies on a cycle when the path has two inner edges. -/
private theorem onDartCycle_rung_self (hP : PathFacts σ T st s seg) {j : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) (hg : 3 ≤ (pathDarts σ st s).length) :
    OnDartCycle (step σ st s).map (st.next + 4 * j) (st.next + 4 * j) := by
  rcases lt_or_ge (j + 2) (pathDarts σ st s).length with hj2 | hj2
  · exact onDartCycle_quad hP hj2 (Or.inl (by simp)) (Or.inl (by simp))
  · have hj' : j - 1 + 2 < (pathDarts σ st s).length := by omega
    have e : (step σ st s).map.rev (st.next + 4 * j) = st.next + 4 * (j - 1 + 1) + 1 := by
      rw [show (step σ st s).map = ladder _ _ _ from rfl, ladder_rev_alpha hP.ladder hj,
        show j - 1 + 1 = j by omega]
    refine onDartCycle_quad hP hj' (Or.inr ?_) (Or.inr ?_) <;> rw [e] <;> simp

/-- **The rungs of `s` lie in one blob** when `s` is incompatible with a split of `T`. -/
private theorem dartBlob_rungs (hP : PathFacts σ T st s seg) (hg : 3 ≤ (pathDarts σ st s).length) {j j' : ℕ}
    (hj : j + 1 < (pathDarts σ st s).length) (hj' : j' + 1 < (pathDarts σ st s).length) :
    DartBlob (step σ st s).map (st.next + 4 * j) (st.next + 4 * j') := by
  have chain : ∀ n, ∀ j, j + n + 1 < (pathDarts σ st s).length →
      DartBlob (step σ st s).map (st.next + 4 * j) (st.next + 4 * (j + n)) := by
    intro n
    induction n with
    | zero => exact fun j hj => .single (onDartCycle_rung_self hP hj hg)
    | succ n ih =>
      intro j hj
      exact .tail (ih j (by omega)) (by
        rw [show j + (n + 1) = j + n + 1 by omega]
        exact onDartCycle_rungs hP (by omega))
  rcases le_total j j' with h | h
  · have := chain (j' - j) j (by omega)
    rwa [show j + (j' - j) = j' by omega] at this
  · have := chain (j - j') j' (by omega)
    rw [show j' + (j - j') = j by omega] at this
    exact dartBlob_symm this

/-- The darts coloured by `s` after the step are the rungs. -/
private theorem eq_rung_of_color (hI : Inv σ T st) (hS : StepHyp σ T s) (hP : PathFacts σ T st s seg) {k : ℕ}
    (hk : k ∈ (step σ st s).map.darts) (hc : (step σ st s).color k = some s) :
    ∃ j, j + 1 < (pathDarts σ st s).length ∧ (k = st.next + 4 * j ∨ k = st.next + 4 * j + 1) := by
  have hL := hP.ladder
  have hs := not_mem_withTrivial hS
  rcases step_dart_cases hP hk with hkd | ⟨j, hj, rfl | rfl | ⟨hj2, rfl | rfl⟩⟩
  · rw [step_color_of_lt (hI.lt_next k hkd)] at hc
    obtain ⟨c', hc', hT⟩ := hI.color_mem k hkd
    rw [hc', Option.some.injEq] at hc
    exact absurd (hc ▸ hT) hs
  · exact ⟨j, hj, Or.inl rfl⟩
  · exact ⟨j, hj, Or.inr rfl⟩
  all_goals
    first | rw [step_color_gamma hj] at hc | rw [step_color_delta hj] at hc
    obtain ⟨c', hc', hT⟩ := hI.color_mem _ (hL.getD_mem hj)
    rw [hc', Option.some.injEq] at hc
    exact absurd (hc ▸ hT) hs

/-- A dart of an old colour after the step: an old dart of that colour, whose copy is the dart itself or lies with it
on a parallelogram. -/
private theorem exists_old_of_color (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {k : ℕ}
    (hk : k ∈ (step σ st s).map.darts) {c : Split X} (hc : (step σ st s).color k = some c) (hcs : c ≠ s) :
    ∃ k₀ ∈ st.map.darts, st.color k₀ = some c ∧ (k = lift st.map (pathDarts σ st s) st.next k₀ ∨
      OnDartCycle (step σ st s).map k (lift st.map (pathDarts σ st s) st.next k₀)) := by
  have hL := hP.ladder
  have e : (step σ st s).map = ladder st.map (pathDarts σ st s) st.next := rfl
  rcases step_dart_cases hP hk with hkd | ⟨j, hj, rfl | rfl | ⟨hj2, rfl | rfl⟩⟩
  · have hkn := hI.lt_next k hkd
    rw [step_color_of_lt hkn] at hc
    refine ⟨k, hkd, hc, ?_⟩
    by_cases h1 : ∃ j, 1 ≤ j ∧ j + 1 < (pathDarts σ st s).length ∧ k = st.map.rev ((pathDarts σ st s).getD j 0)
    · obtain ⟨j, hj1, hj, rfl⟩ := h1
      right
      rw [hL.lift_rev hj1 hj]
      have hj' : j - 1 + 2 < (pathDarts σ st s).length := by omega
      refine onDartCycle_quad hP hj' (Or.inl ?_) (Or.inr ?_)
      · rw [show j - 1 + 1 = j by omega]
        simp
      · rw [e, ladder_rev_delta hL hj']
        simp
    by_cases h2 : ∃ j, j + 2 < (pathDarts σ st s).length ∧ k = (pathDarts σ st s).getD (j + 1) 0
    · obtain ⟨j, hj, rfl⟩ := h2
      right
      rw [hL.lift_path hj]
      refine onDartCycle_quad hP hj (Or.inr ?_) (Or.inl (by simp))
      rw [e, ladder_rev_of_lt hL (hL.getD_lt (by omega))]
      simp
    · left
      exact (lift_of_ne (fun j hj1 hj he => h1 ⟨j, hj1, hj, he⟩) (fun j hj he => h2 ⟨j, hj, he⟩)).symm
  · rw [step_color_alpha hj, Option.some.injEq] at hc
    exact absurd hc.symm hcs
  · rw [step_color_beta hj, Option.some.injEq] at hc
    exact absurd hc.symm hcs
  · rw [step_color_gamma hj] at hc
    exact ⟨_, hL.getD_mem hj, hc, Or.inl (hL.lift_path hj2).symm⟩
  · rw [step_color_delta hj] at hc
    refine ⟨_, rev_mem_darts' (hL.getD_mem hj), by rw [hI.color_rev _ (hL.getD_mem hj), hc], Or.inl ?_⟩
    rw [hL.lift_rev (by omega) hj2]
    rfl

/-- The darts of the colour `c = c(e_j)` after the step, when `c` colours the single edge `e_j`: those of `e_j` and of
its copy, on the parallelogram `j - 1`. -/
private theorem mem_quad_of_single (hI : Inv σ T st) (hP : PathFacts σ T st s seg) {j : ℕ} (hj0 : 0 < j)
    (hj : j + 1 < (pathDarts σ st s).length) {c : Split X}
    (hcj : st.color ((pathDarts σ st s).getD j 0) = some c) (hcs : c ≠ s) (hcomp : ∀ t ∈ T, c.Compatible t)
    {k : ℕ} (hk : k ∈ (step σ st s).map.darts) (hc : (step σ st s).color k = some c) :
    k ∈ [st.map.rev ((pathDarts σ st s).getD (j - 1 + 1) 0), st.next + 4 * (j - 1), st.next + 4 * (j - 1) + 2,
        st.next + 4 * (j - 1 + 1) + 1] ∨
      (step σ st s).map.rev k ∈ [st.map.rev ((pathDarts σ st s).getD (j - 1 + 1) 0), st.next + 4 * (j - 1),
        st.next + 4 * (j - 1) + 2, st.next + 4 * (j - 1 + 1) + 1] := by
  have hL := hP.ladder
  have e : (step σ st s).map = ladder st.map (pathDarts σ st s) st.next := rfl
  have e1 : j - 1 + 1 = j := by omega
  have hj' : j - 1 + 2 < (pathDarts σ st s).length := by omega
  rw [e1]
  rcases step_dart_cases hP hk with hkd | ⟨i, hi, rfl | rfl | ⟨hi2, rfl | rfl⟩⟩
  · have hkn := hI.lt_next k hkd
    rw [step_color_of_lt hkn] at hc
    rcases hI.single _ (hL.getD_mem (by omega)) k hkd (hc.trans hcj.symm)
      (fun c' hc' t ht => by rw [hcj, Option.some.injEq] at hc'; exact hc' ▸ hcomp t ht) with rfl | rfl
    · right
      rw [e, ladder_rev_of_lt hL hkn]
      simp
    · left
      simp
  · rw [step_color_alpha hi, Option.some.injEq] at hc
    exact absurd hc.symm hcs
  · rw [step_color_beta hi, Option.some.injEq] at hc
    exact absurd hc.symm hcs
  · rw [step_color_gamma hi] at hc
    obtain rfl : i + 1 = j := path_color_inj hP hi (by omega) (hc.trans hcj.symm)
    left
    simp
  · rw [step_color_delta hi] at hc
    obtain rfl : i + 1 = j := path_color_inj hP hi (by omega) (hc.trans hcj.symm)
    right
    rw [e, ladder_rev_delta hL hi2]
    simp

/-- **The edges of a split incompatible with another stay in one blob.** -/
private theorem blob_step' (hI : Inv σ T st) (hS : StepHyp σ T s)
    (hP : PathFacts σ T st s seg) :
    ∀ k ∈ (step σ st s).map.darts, ∀ k' ∈ (step σ st s).map.darts,
      (step σ st s).color k' = (step σ st s).color k →
      (∃ c, (step σ st s).color k = some c ∧ ∃ t ∈ insert s T, ¬ c.Compatible t) →
      DartBlob (step σ st s).map k k' := by
  have hL := hP.ladder
  intro k hk k' hk' hkk ⟨c, hc, t, ht, hct⟩
  have hc' := hkk.trans hc
  by_cases hcs : c = s
  · subst c
    -- `s` is incompatible with a split of `T`, which colours an inner edge of the path: `g ≥ 2`
    have htT : t ∈ T := by
      rcases Set.mem_insert_iff.1 ht with rfl | h
      · exact absurd (compatible_refl _) hct
      · exact h
    obtain ⟨j₀, hj₀, hj₀', -⟩ := hP.color_mem t htT (fun h => hct (compatible_symm h))
    have hg : 3 ≤ (pathDarts σ st s).length := by omega
    obtain ⟨j, hj, hkj⟩ := eq_rung_of_color hI hS hP hk hc
    obtain ⟨j', hj', hkj'⟩ := eq_rung_of_color hI hS hP hk' hc'
    have hB := dartBlob_rungs hP hg hj hj'
    have eα : ∀ i, i + 1 < (pathDarts σ st s).length →
        (step σ st s).map.rev (st.next + 4 * i) = st.next + 4 * i + 1 := fun i hi => ladder_rev_alpha hL hi
    have hB1 : DartBlob (step σ st s).map k (st.next + 4 * j') := by
      rcases hkj with rfl | rfl
      · exact hB
      · have := dartBlob_rev_left hB
        rwa [eα j hj] at this
    rcases hkj' with rfl | rfl
    · exact hB1
    · have := dartBlob_rev_right hB1
      rwa [eα j' hj'] at this
  · have hcT : c ∈ T := by
      rcases step_color_mem hI hP hk hc with h | h
      · exact absurd h hcs
      · rcases h with h | h
        · exact h
        · exact absurd (compatible_of_trivial h t) hct
    by_cases hinc : ∃ t ∈ T, ¬ c.Compatible t
    · obtain ⟨k₀, hk₀, hc₀, hl₀⟩ := exists_old_of_color hI hP hk hc hcs
      obtain ⟨k₀', hk₀', hc₀', hl₀'⟩ := exists_old_of_color hI hP hk' hc' hcs
      have hB := dartBlob_lift hI hP (hI.blob k₀ hk₀ k₀' hk₀' (hc₀'.trans hc₀.symm) ⟨c, hc₀, hinc⟩)
      have hB1 : DartBlob (step σ st s).map k (lift st.map (pathDarts σ st s) st.next k₀') := by
        rcases hl₀ with h | h
        · rw [h]
          exact hB
        · exact .head h hB
      rcases hl₀' with h | h
      · rw [h]
        exact hB1
      · exact .tail hB1 (onDartCycle_symm h)
    · simp only [not_exists, not_and, not_not] at hinc
      have hts : t = s := by
        rcases Set.mem_insert_iff.1 ht with h | h
        · exact h
        · exact absurd (hinc t h) hct
      subst t
      obtain ⟨j, hj0, hj, hcj⟩ := hP.color_mem c hcT hct
      have hj' : j - 1 + 2 < (pathDarts σ st s).length := by omega
      exact .single (onDartCycle_quad hP hj' (mem_quad_of_single hI hP hj0 hj hcj hcs hinc hk hc)
        (mem_quad_of_single hI hP hj0 hj hcj hcs hinc hk' hc'))

/-- **Two incompatible splits colour edges in one blob.** -/
private theorem blob_pair_step' (hI : Inv σ T st) (hS : StepHyp σ T s)
    (hP : PathFacts σ T st s seg) :
    ∀ c ∈ insert s T, ∀ c' ∈ insert s T, ¬ c.Compatible c' →
      ∃ k ∈ (step σ st s).map.darts, ∃ k' ∈ (step σ st s).map.darts,
        (step σ st s).color k = some c ∧ (step σ st s).color k' = some c' ∧ DartBlob (step σ st s).map k k' := by
  have hL := hP.ladder
  have e : (step σ st s).map = ladder st.map (pathDarts σ st s) st.next := rfl
  -- a split of `T` incompatible with `s` colours an edge `e_j` of the path, on the parallelogram `j - 1` with the
  -- rung `f_j`
  have key : ∀ c ∈ T, ¬ c.Compatible s → ∃ j, 0 < j ∧ j + 1 < (pathDarts σ st s).length ∧
      st.color ((pathDarts σ st s).getD j 0) = some c ∧
      OnDartCycle (step σ st s).map (st.next + 4 * (j - 1)) ((pathDarts σ st s).getD j 0) := by
    intro c hc hcs
    obtain ⟨j, hj0, hj, hcj⟩ := hP.color_mem c hc hcs
    refine ⟨j, hj0, hj, hcj, onDartCycle_quad hP (show j - 1 + 2 < _ by omega) (Or.inl (by simp)) (Or.inr ?_)⟩
    rw [e, ladder_rev_of_lt hL (hL.getD_lt (by omega)), show j - 1 + 1 = j by omega]
    simp
  intro c hc c' hc' hcc
  rcases Set.mem_insert_iff.1 hc with rfl | hcT <;> rcases Set.mem_insert_iff.1 hc' with rfl | hcT'
  · exact absurd (compatible_refl _) hcc
  · obtain ⟨j, hj0, hj, hcj, hon⟩ := key c' hcT' (fun h => hcc (compatible_symm h))
    exact ⟨_, hL.alpha_mem (j := j - 1) (by omega), _, hL.mem_darts_ladder (hL.getD_mem (i := j) (by omega)),
      step_color_alpha (j := j - 1) (by omega), by rw [step_color_of_lt (hL.getD_lt (i := j) (by omega)), hcj],
      .single hon⟩
  · obtain ⟨j, hj0, hj, hcj, hon⟩ := key c hcT hcc
    exact ⟨_, hL.mem_darts_ladder (hL.getD_mem (i := j) (by omega)), _, hL.alpha_mem (j := j - 1) (by omega),
      by rw [step_color_of_lt (hL.getD_lt (i := j) (by omega)), hcj], step_color_alpha (j := j - 1) (by omega),
      .single (onDartCycle_symm hon)⟩
  · obtain ⟨k₀, hk₀, k₀', hk₀', hc₀, hc₀', hB⟩ := hI.blob_pair c hcT c' hcT' hcc
    have hna : ∀ {k c}, k ∈ st.map.darts → st.color k = some c → c ∈ T → ¬ AwayLeafDart σ st s k := by
      rintro k c hk hkc hcT ⟨y, -, rfl | rfl⟩
      · rw [hI.leaf_color] at hkc
        exact trivialSplit_ne_some hI y hcT hkc
      · rw [hI.color_rev _ (hI.leaf_mem y), hI.leaf_color] at hkc
        exact trivialSplit_ne_some hI y hcT hkc
    obtain ⟨a1, -, -, a4, -⟩ := lift_spec hI hP hk₀ (hna hk₀ hc₀ hcT)
    obtain ⟨b1, -, -, b4, -⟩ := lift_spec hI hP hk₀' (hna hk₀' hc₀' hcT')
    exact ⟨_, a1, _, b1, a4.trans hc₀, b4.trans hc₀', dartBlob_lift hI hP hB⟩

/-! ### The theorems -/

/-- **The sides after the step**: the colouring stays isometric. The sides are those of the vertex below, with `s` on
`S'(x₁)` (`newSides`); a walk between two vertices with as many edges as splits separate them is found in the three
cases of the module docstring: both ends on one side of `s` (`walk_off_off`, `walk_on_on`), in place of the source's
"clearly", and the ends on the two sides (`walk_on_off`), the source's construction. With the lower bound that the
sides give every walk, this takes the place of the source's "by induction, no shortest path from `v` to `w` in `G_t`
can use other colors" (the departure is described at `Sides`). -/
theorem sides_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∃ Φ, Sides σ (insert s T) (step σ st s) Φ := by
  obtain ⟨seg, hseg⟩ := hI.outer
  obtain ⟨Φ, hΦ⟩ := hI.sides
  exact ⟨newSides σ st s Φ, newSides_sides h3 hI hS (pathFacts h3 hI hS hseg) hΦ⟩

/-- **The edges of a split incompatible with another stay in one blob.** The rungs lie in one blob through the
parallelograms; the blobs before the step move to the copy, and each edge `e_j` lies on a parallelogram with its copy;
a split compatible with all the others before the step and incompatible with `s` colours one edge `e_j` of the path and
its copy, on one parallelogram. -/
theorem blob_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ∀ k' ∈ (step σ st s).map.darts,
      (step σ st s).color k' = (step σ st s).color k →
      (∃ c, (step σ st s).color k = some c ∧ ∃ t ∈ insert s T, ¬ c.Compatible t) →
      DartBlob (step σ st s).map k k' := by
  obtain ⟨seg, hseg⟩ := hI.outer
  exact blob_step' hI hS (pathFacts h3 hI hS hseg)

/-- **Two incompatible splits colour edges in one blob.** Two splits of `T`: their blob before the step moves to the
copy; `s` and a split of `T` incompatible with it: the rung `f_j` and the edge `e_j` of the path coloured by that split
lie on the parallelogram `j - 1`. -/
theorem blob_pair_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ c ∈ insert s T, ∀ c' ∈ insert s T, ¬ c.Compatible c' →
      ∃ k ∈ (step σ st s).map.darts, ∃ k' ∈ (step σ st s).map.darts,
        (step σ st s).color k = some c ∧ (step σ st s).color k' = some c' ∧ DartBlob (step σ st s).map k k' := by
  obtain ⟨seg, hseg⟩ := hI.outer
  exact blob_pair_step' hI hS (pathFacts h3 hI hS hseg)

end External.DressHuson2004.CNA
