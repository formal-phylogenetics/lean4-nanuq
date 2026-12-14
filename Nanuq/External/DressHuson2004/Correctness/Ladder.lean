module

public import Nanuq.External.DressHuson2004.Correctness.Finite

/-!
# Algorithm 3: the ladder along a path

The effect of `ladder M P nx` (Algorithm 3) on the map, for a path `P = [d₀, …, d_g]` of darts (`d_j` leaves `u_j`,
`M.rev d_j` arrives at `u_{j+1}`) whose inner vertices `u_1, …, u_g` are distinct, with the numbers from `nx` on free.
For `j < g` the new darts are `α_j = nx + 4j` (the dart of the rung `f_{j+1}` at `u_{j+1}`), `β_j = nx + 4j + 1` (its
dart at the new vertex `u'_{j+1}`), and for `j + 1 < g`, `γ_j = nx + 4j + 2` and `δ_j = nx + 4j + 3` (the darts of the
copy `e'_{j+1}` of `e_{j+1}` at `u'_{j+1}` and at `u'_{j+2}`). With `y_j = rot⁻¹ (rev d_j)` (`ladY`), the dart before
`rev d_j` at `u_{j+1}`, the rotation at `u_{j+1}` was
`(rev d_j, r₁, …, r_a, d_{j+1}, l₁, …, l_h)` with `l_h = y_j` (when `h > 0`), and becomes

* at `u_{j+1}`: `(rev d_j, r₁, …, r_a, d_{j+1}, α_j)` (`ladA`);
* at `u'_{j+1}`: `(l₁, …, l_h, δ_{j-1}, β_j, γ_j)`, without `δ_{j-1}` when `j = 0` and without `γ_j` when `j + 1 = g`
  (`ladB`).

This is the source's "`E(u_i) = (e_{i-1}, r₁, …, r_g, e_i, f_i)` and `E(u'_i) = (e'_{i-1}, f_i, e'_i, l₁, …, l_h)`".

* `ladder_rev_of_lt`, `ladder_rev_alpha`, `ladder_rev_beta`, `ladder_rev_gamma`, `ladder_rev_delta`, `ladder_darts`:
  the reversal and the darts.
* `ladder_rot_path`, `ladder_rot_alpha`, `ladder_rot_y`, `ladder_rot_beta`, `ladder_rot_gamma`, `ladder_rot_delta`,
  `ladder_rot_of_lt`: the rotation, which changes only at `d_{j+1}`, `y_j` and the new darts.
* `sameVertex_ladder_iff`: the vertices after the ladder.
* `isPlanar_toFin_ladder`: the ladder keeps the map planar: each vertex split is at two corners of one vertex, each
  inserted edge `e'_{j+1}` joins two corners of one face (`isPlanar_toFin_splitAt`, `isPlanar_toFin_insertAt`).

## The proofs

`ladder` is two folds: the splits of `u_1, …, u_g`, then the insertions of `e'_1, …, e'_{g-1}`. Each fold is unfolded
step by step, with the rotation after the first `m` steps described as above for `j < m`; the vertices `u_i` being
distinct, the split of `u_{j+1}` meets darts that the earlier steps did not move.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

/-- The hypotheses of Algorithm 3 on a path `P = [d₀, …, d_g]` of darts of `M`, `g ≥ 1`, with the numbers from `nx` on
free: each dart leaves the vertex where the previous one arrives, without going back along it, and the vertices
`u_1, …, u_g` of `d_1, …, d_g` are distinct. -/
structure LadderHyp (M : CombinatorialMap ℕ) (P : List ℕ) (nx : ℕ) : Prop where
  two_le : 2 ≤ P.length
  mem : ∀ k ∈ P, k ∈ M.darts
  free : ∀ k, nx ≤ k → M.rev k = k
  step : ∀ j, j + 1 < P.length → M.SameVertex (M.rev (P.getD j 0)) (P.getD (j + 1) 0)
  ne : ∀ j, j + 1 < P.length → M.rev (P.getD j 0) ≠ P.getD (j + 1) 0
  distinct : ∀ i j, 1 ≤ i → i < j → j < P.length → ¬ M.SameVertex (P.getD i 0) (P.getD j 0)

/-- `y_j`, the dart before `rev d_j` at `u_{j+1}`: the corner where `ladder` splits `u_{j+1}`. -/
def ladY (M : CombinatorialMap ℕ) (P : List ℕ) (j : ℕ) : ℕ := M.rot.symm (M.rev (P.getD j 0))

/-- The dart after `β_j` and `γ_j` at `u'_{j+1}`: `l₁ = rot d_{j+1}` when `u_{j+1}` has darts `l₁, …, l_h`, otherwise
`δ_{j-1}`, or `β_0` itself when `j = 0`. -/
def ladNext (M : CombinatorialMap ℕ) (P : List ℕ) (nx j : ℕ) : ℕ :=
  if ladY M P j ≠ P.getD (j + 1) 0 then M.rot (P.getD (j + 1) 0)
  else if j = 0 then nx + 1 else nx + 4 * (j - 1) + 3

/-- The darts at `u_{j+1}` after the ladder: `rev d_j`, the darts `r₁, …, r_a` strictly between `rev d_j` and
`d_{j+1}`, `d_{j+1}`, and `α_j`. -/
def ladA (M : CombinatorialMap ℕ) (P : List ℕ) (nx j : ℕ) : Set ℕ :=
  {M.rev (P.getD j 0), P.getD (j + 1) 0, nx + 4 * j} ∪ M.rot.between (M.rev (P.getD j 0)) (P.getD (j + 1) 0)

/-- The darts at the new vertex `u'_{j+1}`: the darts `l₁, …, l_h` strictly between `d_{j+1}` and `rev d_j`, `β_j`,
`δ_{j-1}` when `0 < j`, and `γ_j` when `j + 2 < |P|`. -/
def ladB (M : CombinatorialMap ℕ) (P : List ℕ) (nx j : ℕ) : Set ℕ :=
  M.rot.between (P.getD (j + 1) 0) (M.rev (P.getD j 0)) ∪ {nx + 4 * j + 1} ∪
    {k | 0 < j ∧ k = nx + 4 * (j - 1) + 3} ∪ {k | j + 2 < P.length ∧ k = nx + 4 * j + 2}

variable {M : CombinatorialMap ℕ} {P : List ℕ} {nx : ℕ}

/-! ### The reversal and the darts -/

/-- The ladder keeps the edges of `M`. -/
theorem ladder_rev_of_lt (h : LadderHyp M P nx) {k : ℕ} (hk : k < nx) : (ladder M P nx).rev k = M.rev k := by
  sorry

/-- The rung `f_{j+1}`: `rev α_j = β_j`. -/
theorem ladder_rev_alpha (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rev (nx + 4 * j) = nx + 4 * j + 1 := by
  sorry

/-- The rung `f_{j+1}`: `rev β_j = α_j`. -/
theorem ladder_rev_beta (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rev (nx + 4 * j + 1) = nx + 4 * j := by
  sorry

/-- The copy `e'_{j+1}`: `rev γ_j = δ_j`. -/
theorem ladder_rev_gamma (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    (ladder M P nx).rev (nx + 4 * j + 2) = nx + 4 * j + 3 := by
  sorry

/-- The copy `e'_{j+1}`: `rev δ_j = γ_j`. -/
theorem ladder_rev_delta (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    (ladder M P nx).rev (nx + 4 * j + 3) = nx + 4 * j + 2 := by
  sorry

/-- The darts after the ladder: those of `M`, the `α_j, β_j` for `j < g`, and the `γ_j, δ_j` for `j + 1 < g`. -/
theorem ladder_darts (h : LadderHyp M P nx) :
    (ladder M P nx).darts = M.darts ∪ {k | nx ≤ k ∧ k < nx + 4 * (P.length - 1) ∧
      ((k - nx) % 4 < 2 ∨ (k - nx) / 4 + 2 < P.length)} := by
  sorry

/-! ### The rotation -/

/-- At `u_{j+1}`, `α_j` follows `d_{j+1}`. -/
theorem ladder_rot_path (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rot (P.getD (j + 1) 0) = nx + 4 * j := by
  sorry

/-- At `u_{j+1}`, `rev d_j` follows `α_j`. -/
theorem ladder_rot_alpha (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rot (nx + 4 * j) = M.rev (P.getD j 0) := by
  sorry

/-- At `u'_{j+1}`, `l_h = y_j` is followed by `δ_{j-1}`, or by `β_0` when `j = 0`. -/
theorem ladder_rot_y (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) (hy : ladY M P j ≠ P.getD (j + 1) 0) :
    (ladder M P nx).rot (ladY M P j) = if j = 0 then nx + 1 else nx + 4 * (j - 1) + 3 := by
  sorry

/-- At `u'_{j+1}`, `β_j` is followed by `γ_j`, or, when `j + 1 = g`, by `ladNext`. -/
theorem ladder_rot_beta (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rot (nx + 4 * j + 1) = if j + 2 < P.length then nx + 4 * j + 2 else ladNext M P nx j := by
  sorry

/-- At `u'_{j+1}`, `γ_j` is followed by `ladNext`. -/
theorem ladder_rot_gamma (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    (ladder M P nx).rot (nx + 4 * j + 2) = ladNext M P nx j := by
  sorry

/-- At `u'_{j+2}`, `δ_j` is followed by `β_{j+1}`. -/
theorem ladder_rot_delta (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    (ladder M P nx).rot (nx + 4 * j + 3) = nx + 4 * (j + 1) + 1 := by
  sorry

/-- Elsewhere the rotation is that of `M`. -/
theorem ladder_rot_of_lt (h : LadderHyp M P nx) {k : ℕ} (hk : k < nx)
    (hP : ∀ j, j + 1 < P.length → k ≠ P.getD (j + 1) 0 ∧ k ≠ ladY M P j) :
    (ladder M P nx).rot k = M.rot k := by
  sorry

/-! ### Vertices and planarity -/

/-- **The vertices after the ladder**: the vertices of `M` other than `u_1, …, u_g` stay; `u_{j+1}` keeps the darts
`ladA j` and the new vertex `u'_{j+1}` has the darts `ladB j`. -/
theorem sameVertex_ladder_iff (h : LadderHyp M P nx) {k k' : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hk' : k' ∈ (ladder M P nx).darts) :
    (ladder M P nx).SameVertex k k' ↔
      (k < nx ∧ (∀ j, j + 1 < P.length → ¬ M.SameVertex k (P.getD (j + 1) 0)) ∧ M.SameVertex k k') ∨
      (∃ j, j + 1 < P.length ∧ k ∈ ladA M P nx j ∧ k' ∈ ladA M P nx j) ∨
      (∃ j, j + 1 < P.length ∧ k ∈ ladB M P nx j ∧ k' ∈ ladB M P nx j) := by
  sorry

/-- **The ladder keeps the map planar.** -/
theorem isPlanar_toFin_ladder (h : LadderHyp M P nx) {N : ℕ} (hN : nx + 4 * (P.length - 1) ≤ N)
    (hM : (toFin M N).IsPlanar) : (toFin (ladder M P nx) N).IsPlanar := by
  sorry

end External.DressHuson2004.CNA
