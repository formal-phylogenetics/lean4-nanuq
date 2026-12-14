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

The vertices after the ladder are read off the rotation: it maps each of `ladA j`, `ladB j` and the vertices of `M`
away from the path into itself, and joins the darts of each, `rev d_j, r₁, …, r_a, d_{j+1}, α_j` and
`β_j, γ_j, l₁, …, l_h, δ_{j-1}` in turn. The darts `r₁, …, r_a` and `l₁, …, l_h` are the iterates of the rotation of
`M` before its first return to `d_{j+1}` from `rev d_j`, and to `rev d_j` from `d_{j+1}` (`Equiv.Perm.returnTime`);
the darts in use being finitely many, the cycles of the rotation are reached by its positive powers.

Planarity follows the folds. When `u_{m+1}` is split, `y_m` and `d_{m+1}` are still at one vertex. When `e'_{m+1}` is
inserted, the face walk runs `rev y_{m+1}, β_{m+1}, rev d_{m+1}, α_m`, or `α_{m+1}, β_{m+1}, rev d_{m+1}, α_m` when
`u'_{m+2}` has no other dart: the corner after `β_m`, on the face of `rev β_m = α_m`, and the corner of `u'_{m+2}` where
`δ_m` goes are on one face.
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

/-! ### The path -/

/-- The darts of `M` are below `nx`. -/
private theorem lad_lt (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ M.darts) : k < nx := by
  by_contra h'
  exact hk (h.free k (not_lt.1 h'))

/-- The darts of the path are darts of `M`. -/
private theorem lad_mem (h : LadderHyp M P nx) {j : ℕ} (hj : j < P.length) : P.getD j 0 ∈ M.darts := by
  apply h.mem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

/-- The reversal maps darts to darts. -/
private theorem lad_rev_mem {M' : CombinatorialMap ℕ} {x : ℕ} (hx : x ∈ M'.darts) : M'.rev x ∈ M'.darts := by
  show M'.rev (M'.rev x) ≠ M'.rev x
  rw [M'.rev_rev]
  exact fun e => hx e.symm

/-- `rot y_j = rev d_j`. -/
private theorem lad_rot_y {j : ℕ} : M.rot (ladY M P j) = M.rev (P.getD j 0) := Equiv.apply_symm_apply _ _

/-- `y_j` is a dart. -/
private theorem lad_y_mem (h : LadderHyp M P nx) {j : ℕ} (hj : j < P.length) : ladY M P j ∈ M.darts := by
  rw [← M.rot_mem_darts_iff, lad_rot_y]
  exact lad_rev_mem (lad_mem h hj)

/-- `y_j` is at `u_{j+1}`. -/
private theorem lad_sv_y (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    M.rot.SameCycle (ladY M P j) (P.getD (j + 1) 0) := by
  have h1 : M.rot.SameCycle (ladY M P j) (M.rot (ladY M P j)) :=
    Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  rw [lad_rot_y] at h1
  exact h1.trans (h.step j hj)

/-- The inner vertices `u_{i+1}` and `u_{j+1}`, `i ≠ j`, are distinct. -/
private theorem lad_nsv (h : LadderHyp M P nx) {i j : ℕ} (hi : i + 1 < P.length) (hj : j + 1 < P.length)
    (hij : i ≠ j) : ¬ M.rot.SameCycle (P.getD (i + 1) 0) (P.getD (j + 1) 0) := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact h.distinct (i + 1) (j + 1) (by omega) (by omega) hj
  · exact fun hs => h.distinct (j + 1) (i + 1) (by omega) (by omega) hi hs.symm

/-- A dart at `u_{i+1}` is neither `d_{j+1}` nor `y_j` for `j ≠ i`. -/
private theorem lad_sep (h : LadderHyp M P nx) {i j k : ℕ} (hi : i + 1 < P.length) (hj : j + 1 < P.length)
    (hij : i ≠ j) (hk : M.rot.SameCycle k (P.getD (i + 1) 0)) : k ≠ P.getD (j + 1) 0 ∧ k ≠ ladY M P j := by
  constructor
  · rintro rfl
    exact lad_nsv h hj hi (Ne.symm hij) hk
  · rintro rfl
    exact lad_nsv h hj hi (Ne.symm hij) ((lad_sv_y h hj).symm.trans hk)

/-- A dart at `u_{j+1}` other than `d_{j+1}` and `y_j` is none of the darts where the ladder changes the rotation. -/
private theorem lad_notSpecial (h : LadderHyp M P nx) {j k : ℕ} (hj : j + 1 < P.length)
    (hk : M.rot.SameCycle k (P.getD (j + 1) 0)) (hkd : k ≠ P.getD (j + 1) 0) (hky : k ≠ ladY M P j) :
    ∀ i, i + 1 < P.length → k ≠ P.getD (i + 1) 0 ∧ k ≠ ladY M P i := by
  intro i hi
  by_cases hij : j = i
  · subst hij
    exact ⟨hkd, hky⟩
  · exact lad_sep h hj hi hij hk

/-- A dart at none of the vertices `u_{j+1}` is none of the darts where the ladder changes the rotation. -/
private theorem lad_notSpecial' (h : LadderHyp M P nx) {k : ℕ}
    (hk : ∀ j, j + 1 < P.length → ¬ M.SameVertex k (P.getD (j + 1) 0)) :
    ∀ j, j + 1 < P.length → k ≠ P.getD (j + 1) 0 ∧ k ≠ ladY M P j := fun j hj =>
  ⟨fun e => hk j hj (by rw [e]; exact Equiv.Perm.SameCycle.refl _ _),
    fun e => hk j hj (by rw [e]; exact lad_sv_y h hj)⟩

/-! ### Cycles of a permutation of `ℕ` with finitely many moved darts -/

/-- A map whose darts are below `N` has finitely many darts. -/
private theorem lad_finite {M' : CombinatorialMap ℕ} {N : ℕ} (hN : ∀ k, N ≤ k → M'.rev k = k) :
    M'.darts.Finite :=
  (Set.finite_Iio N).subset fun k hk => by
    by_contra h'
    exact hk (hN k (not_lt.1 h'))

/-- On a finite set kept by `σ`, a point of the cycle of `x` is an iterate of `x`. -/
private theorem lad_exists_pow {σ : Equiv.Perm ℕ} {S : Set ℕ} (hS : S.Finite) (hσ : ∀ k, σ k ∈ S ↔ k ∈ S)
    {x y : ℕ} (hx : x ∈ S) (hxy : σ.SameCycle x y) : ∃ n : ℕ, (σ ^ n) x = y := by
  have : Finite S := hS.to_subtype
  obtain ⟨i, rfl⟩ := hxy
  have h1 : (σ.subtypePerm hσ).SameCycle ⟨x, hx⟩ ((σ.subtypePerm hσ ^ i) ⟨x, hx⟩) := ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := h1.exists_nat_pow_eq
  refine ⟨n, ?_⟩
  have := congrArg Subtype.val hn
  simpa [Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_zpow] using this

/-- Two distinct darts at one vertex of `M`: the second is a positive iterate of the first. -/
private theorem lad_exists_pos_pow (h : LadderHyp M P nx) {x y : ℕ} (hx : x ∈ M.darts)
    (hxy : M.rot.SameCycle x y) (hne : x ≠ y) : ∃ k, 0 < k ∧ (M.rot ^ k) x = y := by
  obtain ⟨n, hn⟩ := lad_exists_pow (lad_finite h.free) (fun k => M.rot_mem_darts_iff) hx hxy
  refine ⟨n, Nat.pos_of_ne_zero fun h0 => hne ?_, hn⟩
  rw [h0, pow_zero, Equiv.Perm.one_apply] at hn
  exact hn

/-- The return time `T` of `s` to `t`: `σ ^ T s = t`, and the earlier iterates are neither `t` nor `s`. -/
private theorem lad_rt {σ : Equiv.Perm ℕ} {s t : ℕ} (hex : ∃ k, 0 < k ∧ (σ ^ k) s = t) :
    0 < σ.returnTime {t} s ∧ (σ ^ σ.returnTime {t} s) s = t ∧
      (∀ i, 0 < i → i < σ.returnTime {t} s → (σ ^ i) s ≠ t) ∧
      (∀ i, 0 < i → i < σ.returnTime {t} s → (σ ^ i) s ≠ s) := by
  obtain ⟨h0, hm, hmin⟩ := Equiv.Perm.returnTime_spec_of_exists σ (s := {t}) (x := s) hex
  refine ⟨h0, hm, fun i hi hlt e => hmin i hi hlt e, fun i hi hlt e => ?_⟩
  have e2 : (σ ^ (σ.returnTime {t} s - i)) ((σ ^ i) s) = (σ ^ σ.returnTime {t} s) s := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [e] at e2
  exact hmin (σ.returnTime {t} s - i) (by omega) (by omega) (by rw [e2]; exact hm)

/-- The iterates of a dart under the rotation are darts. -/
private theorem lad_pow_mem {M' : CombinatorialMap ℕ} {x : ℕ} (hx : x ∈ M'.darts) (n : ℕ) :
    (M'.rot ^ n) x ∈ M'.darts := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact M'.rot_mem_darts_iff.2 ih

/-- The iterates of a point of a set that a permutation maps into itself stay in the set. -/
private theorem lad_pow_maps {L : Equiv.Perm ℕ} {C : Set ℕ} (hC : ∀ x ∈ C, L x ∈ C) {x : ℕ} (hx : x ∈ C)
    (n : ℕ) : (L ^ n) x ∈ C := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hC _ ih

/-! ### The two operations of Algorithm 3 -/

/-- `splitAt` at two distinct darts is `CombinatorialMap.splitVertex`. -/
private theorem lad_splitAt_ne {M' : CombinatorialMap ℕ} {a b y z : ℕ} (hyz : y ≠ z) (ha : M'.rev a = a)
    (hb : M'.rev b = b) (hab : a ≠ b) (hy : y ∈ M'.darts) (hz : z ∈ M'.darts) :
    splitAt M' a b y z = M'.splitVertex a b y z ha hb hab hy hz := by
  unfold splitAt
  rw [ite_eq_right hyz, dite_eq_left ⟨ha, hb, hab, hy, hz⟩]

/-- `splitAt` at one dart inserts an edge with a new end. -/
private theorem lad_splitAt_eq {M' : CombinatorialMap ℕ} {a b z : ℕ} (ha : M'.rev a = a) (hb : M'.rev b = b)
    (hab : a ≠ b) (hz : z ∈ M'.darts) :
    splitAt M' a b z z = M'.insertEdge a b z b ha hb hab (Or.inl hz) (Or.inr rfl) := by
  unfold splitAt insertAt
  rw [ite_eq_left rfl, dite_eq_left ⟨ha, hb, hab, Or.inl hz, Or.inr rfl⟩]

/-- `insertAt` at two darts is `CombinatorialMap.insertEdge`. -/
private theorem lad_insertAt {M' : CombinatorialMap ℕ} {a b y z : ℕ} (ha : M'.rev a = a) (hb : M'.rev b = b)
    (hab : a ≠ b) (hy : y ∈ M'.darts) (hz : z ∈ M'.darts) :
    insertAt M' a b y z = M'.insertEdge a b y z ha hb hab (Or.inl hy) (Or.inl hz) := by
  unfold insertAt
  rw [dite_eq_left ⟨ha, hb, hab, Or.inl hy, Or.inl hz⟩]

/-- `Equiv.swap a b a = b`, for any decidability instance (the operations of `CombinatorialMap` use the classical
one). -/
private theorem lad_sw_left {inst : DecidableEq ℕ} (a b : ℕ) : @Equiv.swap ℕ inst a b a = b :=
  @Equiv.swap_apply_left ℕ inst a b

/-- `Equiv.swap a b b = a`, for any decidability instance. -/
private theorem lad_sw_right {inst : DecidableEq ℕ} (a b : ℕ) : @Equiv.swap ℕ inst a b b = a :=
  @Equiv.swap_apply_right ℕ inst a b

/-- `Equiv.swap a b` fixes the other points, for any decidability instance. -/
private theorem lad_sw_ne {inst : DecidableEq ℕ} {a b x : ℕ} (ha : x ≠ a) (hb : x ≠ b) :
    @Equiv.swap ℕ inst a b x = x :=
  @Equiv.swap_apply_of_ne_of_ne ℕ inst a b x ha hb

/-- `Equiv.swap a a` is the identity, for any decidability instance. -/
private theorem lad_sw_self {inst : DecidableEq ℕ} (a x : ℕ) : @Equiv.swap ℕ inst a a x = x := by
  rw [@Equiv.swap_self ℕ inst]
  rfl

/-- Pairing two fixed points `a` and `b` of the reversal. -/
private theorem lad_swap_rev {M' : CombinatorialMap ℕ} {a b : ℕ} (ha : M'.rev a = a)
    (hb : M'.rev b = b) (k : ℕ) :
    (@Equiv.swap ℕ (fun a b => Classical.propDecidable (a = b)) a b * M'.rev) k = if k = a then b else if k = b then a else M'.rev k := by
  rw [Equiv.Perm.mul_apply]
  by_cases hka : k = a
  · subst hka
    rw [ha, lad_sw_left, ite_eq_left rfl]
  · by_cases hkb : k = b
    · subst hkb
      rw [hb, lad_sw_right, ite_eq_right hka, ite_eq_left rfl]
    · rw [ite_eq_right hka, ite_eq_right hkb]
      apply lad_sw_ne
      · intro e
        apply hka
        rw [← M'.rev_rev k, e, ha]
      · intro e
        apply hkb
        rw [← M'.rev_rev k, e, hb]

/-- The reversal after `splitAt`. -/
private theorem lad_rev_splitAt {M' : CombinatorialMap ℕ} {a b y z : ℕ} (ha : M'.rev a = a) (hb : M'.rev b = b)
    (hab : a ≠ b) (hy : y ∈ M'.darts) (hz : z ∈ M'.darts) (k : ℕ) :
    (splitAt M' a b y z).rev k = if k = a then b else if k = b then a else M'.rev k := by
  by_cases hyz : y = z
  · subst hyz
    rw [lad_splitAt_eq ha hb hab hz]
    exact lad_swap_rev ha hb k
  · rw [lad_splitAt_ne hyz ha hb hab hy hz]
    exact lad_swap_rev ha hb k

/-- The rotation after `splitAt M' a b y z`: `a` after `z`, then the dart after `y`; `b` after `y`, then the dart after
`z`; when `y = z`, `b` alone. -/
private theorem lad_rot_splitAt {M' : CombinatorialMap ℕ} {a b y z : ℕ} (ha : M'.rev a = a)
    (hb : M'.rev b = b) (hab : a ≠ b) (hy : y ∈ M'.darts) (hz : z ∈ M'.darts) :
    (splitAt M' a b y z).rot z = a ∧ (splitAt M' a b y z).rot a = M'.rot y ∧
      (y ≠ z → (splitAt M' a b y z).rot y = b) ∧
      (splitAt M' a b y z).rot b = (if y ≠ z then M'.rot z else b) ∧
      (∀ x, x ≠ y → x ≠ z → x ≠ a → x ≠ b → (splitAt M' a b y z).rot x = M'.rot x) := by
  have hya : y ≠ a := fun e => hy (e ▸ ha)
  have hyb : y ≠ b := fun e => hy (e ▸ hb)
  have hza : z ≠ a := fun e => hz (e ▸ ha)
  have hzb : z ≠ b := fun e => hz (e ▸ hb)
  have hra : M'.rot a = a := M'.rot_eq_self a ha
  have hrb : M'.rot b = b := M'.rot_eq_self b hb
  by_cases hyz : y = z
  · subst hyz
    rw [lad_splitAt_eq ha hb hab hz]
    simp only [CombinatorialMap.insertEdge, Equiv.Perm.mul_apply, ne_eq, not_true_eq_false, ite_false,
      IsEmpty.forall_iff, true_and]
    refine ⟨by rw [lad_sw_self, lad_sw_left, hra], by rw [lad_sw_self, lad_sw_right],
      by rw [lad_sw_self, lad_sw_ne (Ne.symm hyb) (Ne.symm hab), hrb], fun x h1 _ h3 h4 => ?_⟩
    rw [lad_sw_self, lad_sw_ne h1 h3]
  · rw [lad_splitAt_ne hyz ha hb hab hy hz]
    simp only [CombinatorialMap.splitVertex, Equiv.Perm.mul_apply, ne_eq, hyz, not_false_eq_true, ite_true,
      forall_const]
    refine ⟨?_, ?_, ?_, ?_, fun x h1 h2 h3 h4 => ?_⟩
    · rw [lad_sw_ne (Ne.symm hyz) hzb, lad_sw_left, lad_sw_ne (Ne.symm hya) (Ne.symm hza), hra]
    · rw [lad_sw_ne (Ne.symm hya) hab, lad_sw_right, lad_sw_right]
    · rw [lad_sw_left, lad_sw_ne (Ne.symm hzb) hab.symm, lad_sw_ne (Ne.symm hyb) (Ne.symm hzb), hrb]
    · rw [lad_sw_right, lad_sw_ne hyz hya, lad_sw_left]
    · rw [lad_sw_ne h1 h4, lad_sw_ne h2 h3, lad_sw_ne h1 h2]

/-- The rotation after `insertAt M' a b y z` at two distinct darts: `a` after `y`, then the dart after `y`; `b` after
`z`, then the dart after `z`. -/
private theorem lad_rot_insertAt {M' : CombinatorialMap ℕ} {a b y z : ℕ} (ha : M'.rev a = a)
    (hb : M'.rev b = b) (hab : a ≠ b) (hy : y ∈ M'.darts) (hz : z ∈ M'.darts) (hyz : y ≠ z) :
    (insertAt M' a b y z).rot y = a ∧ (insertAt M' a b y z).rot a = M'.rot y ∧
      (insertAt M' a b y z).rot z = b ∧ (insertAt M' a b y z).rot b = M'.rot z ∧
      (∀ x, x ≠ y → x ≠ z → x ≠ a → x ≠ b → (insertAt M' a b y z).rot x = M'.rot x) := by
  have hya : y ≠ a := fun e => hy (e ▸ ha)
  have hyb : y ≠ b := fun e => hy (e ▸ hb)
  have hza : z ≠ a := fun e => hz (e ▸ ha)
  have hzb : z ≠ b := fun e => hz (e ▸ hb)
  have hra : M'.rot a = a := M'.rot_eq_self a ha
  have hrb : M'.rot b = b := M'.rot_eq_self b hb
  rw [lad_insertAt ha hb hab hy hz]
  simp only [CombinatorialMap.insertEdge, Equiv.Perm.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, fun x h1 h2 h3 h4 => ?_⟩
  · rw [lad_sw_ne hyz hyb, lad_sw_left, hra]
  · rw [lad_sw_ne (Ne.symm hza) hab, lad_sw_right]
  · rw [lad_sw_left, lad_sw_ne (Ne.symm hyb) hab.symm, hrb]
  · rw [lad_sw_right, lad_sw_ne (Ne.symm hyz) hza]
  · rw [lad_sw_ne h2 h4, lad_sw_ne h1 h3]

/-- The reversal after `insertAt` at two darts. -/
private theorem lad_rev_insertAt {M' : CombinatorialMap ℕ} {a b y z : ℕ} (ha : M'.rev a = a) (hb : M'.rev b = b)
    (hab : a ≠ b) (hy : y ∈ M'.darts) (hz : z ∈ M'.darts) (k : ℕ) :
    (insertAt M' a b y z).rev k = if k = a then b else if k = b then a else M'.rev k := by
  rw [lad_insertAt ha hb hab hy hz]
  exact lad_swap_rev ha hb k

/-! ### The two folds of `ladder` -/

/-- The map after the splits of `u_1, …, u_m`: the first `m` steps of the first fold of `ladder`. -/
private def ladS (M : CombinatorialMap ℕ) (P : List ℕ) (nx m : ℕ) : CombinatorialMap ℕ :=
  (List.range m).foldl
    (fun M' j => splitAt M' (nx + 4 * j) (nx + 4 * j + 1) (ladY M P j) (P.getD (j + 1) 0)) M

/-- One more split. -/
private theorem ladS_succ (m : ℕ) :
    ladS M P nx (m + 1) =
      splitAt (ladS M P nx m) (nx + 4 * m) (nx + 4 * m + 1) (ladY M P m) (P.getD (m + 1) 0) := by
  simp only [ladS, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The corner of `u'_{j+1}` after which `δ_{j-1}` is inserted: after `y_j`, or after `β_j` when `u'_{j+1}` has no
other dart. -/
private def ladCorner (M : CombinatorialMap ℕ) (P : List ℕ) (nx j : ℕ) : ℕ :=
  if ladY M P j = P.getD (j + 1) 0 then nx + 4 * j + 1 else ladY M P j

/-- The map after the splits of `u_1, …, u_g` and the insertions of `e'_1, …, e'_m`. -/
private def ladI (M : CombinatorialMap ℕ) (P : List ℕ) (nx m : ℕ) : CombinatorialMap ℕ :=
  (List.range m).foldl
    (fun M' j => insertAt M' (nx + 4 * j + 2) (nx + 4 * j + 3) (nx + 4 * j + 1) (ladCorner M P nx (j + 1)))
    (ladS M P nx (P.length - 1))

/-- One more insertion. -/
private theorem ladI_succ (m : ℕ) :
    ladI M P nx (m + 1) = insertAt (ladI M P nx m) (nx + 4 * m + 2) (nx + 4 * m + 3) (nx + 4 * m + 1)
      (ladCorner M P nx (m + 1)) := by
  simp only [ladI, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `ladder` is the two folds. -/
private theorem ladder_eq_ladI : ladder M P nx = ladI M P nx (P.length - 2) := rfl

/-- The reversal during the ladder: the numbers `nx + 4j, nx + 4j + 1` for `j < m`, and `nx + 4j + 2, nx + 4j + 3` for
`j < m'`, are paired, and the others are reversed as in `M`. -/
private def revL (M : CombinatorialMap ℕ) (nx m m' k : ℕ) : ℕ :=
  if nx ≤ k ∧ k < nx + 4 * m ∧ ((k - nx) % 4 < 2 ∨ (k - nx) / 4 < m') then
    (if (k - nx) % 2 = 0 then k + 1 else k - 1)
  else M.rev k

/-- Below `nx`, the reversal is that of `M`. -/
private theorem revL_of_lt {m m' k : ℕ} (hk : k < nx) : revL M nx m m' k = M.rev k := by
  unfold revL
  rw [ite_eq_right (by omega)]

/-- The map after the splits of `u_1, …, u_m`: the rotation and the reversal. -/
private structure SInv (M : CombinatorialMap ℕ) (P : List ℕ) (nx m : ℕ) (M' : CombinatorialMap ℕ) : Prop where
  rev : ∀ k, M'.rev k = revL M nx m 0 k
  path : ∀ j < m, M'.rot (P.getD (j + 1) 0) = nx + 4 * j
  alpha : ∀ j < m, M'.rot (nx + 4 * j) = M.rev (P.getD j 0)
  y : ∀ j < m, ladY M P j ≠ P.getD (j + 1) 0 → M'.rot (ladY M P j) = nx + 4 * j + 1
  beta : ∀ j < m, M'.rot (nx + 4 * j + 1) =
    if ladY M P j ≠ P.getD (j + 1) 0 then M.rot (P.getD (j + 1) 0) else nx + 4 * j + 1
  other : ∀ k < nx, (∀ j < m, k ≠ P.getD (j + 1) 0 ∧ k ≠ ladY M P j) → M'.rot k = M.rot k

/-- Before the splits. -/
private theorem lad_sInv_zero : SInv M P nx 0 M where
  rev k := by
    unfold revL
    rw [ite_eq_right (by omega)]
  path j hj := absurd hj (Nat.not_lt_zero j)
  alpha j hj := absurd hj (Nat.not_lt_zero j)
  y j hj := absurd hj (Nat.not_lt_zero j)
  beta j hj := absurd hj (Nat.not_lt_zero j)
  other _ _ _ := rfl

/-- The split of `u_{m+1}` at the corners after `d_{m+1}` and after `y_m`: the darts at `u_{m+1}` were not moved by the
earlier splits, the vertices `u_i` being distinct. -/
private theorem lad_sInv_succ (h : LadderHyp M P nx) {m : ℕ} (hm : m + 1 < P.length) {M' : CombinatorialMap ℕ}
    (hS : SInv M P nx m M') :
    SInv M P nx (m + 1) (splitAt M' (nx + 4 * m) (nx + 4 * m + 1) (ladY M P m) (P.getD (m + 1) 0)) := by
  have hyM := lad_y_mem h (j := m) (by omega)
  have hzM := lad_mem h hm
  have hyl := lad_lt h hyM
  have hzl := lad_lt h hzM
  have ha : M'.rev (nx + 4 * m) = nx + 4 * m := by
    rw [hS.rev]
    unfold revL
    rw [ite_eq_right (by omega)]
    exact h.free _ (by omega)
  have hb : M'.rev (nx + 4 * m + 1) = nx + 4 * m + 1 := by
    rw [hS.rev]
    unfold revL
    rw [ite_eq_right (by omega)]
    exact h.free _ (by omega)
  have hy : ladY M P m ∈ M'.darts := by
    show M'.rev _ ≠ _
    rw [hS.rev, revL_of_lt hyl]
    exact hyM
  have hz : P.getD (m + 1) 0 ∈ M'.darts := by
    show M'.rev _ ≠ _
    rw [hS.rev, revL_of_lt hzl]
    exact hzM
  have hab : nx + 4 * m ≠ nx + 4 * m + 1 := by omega
  have hoth : ∀ k, M.rot.SameCycle k (P.getD (m + 1) 0) → k < nx → M'.rot k = M.rot k := fun k hk hkl =>
    hS.other k hkl fun j hj => lad_sep h hm (by omega) (by omega) hk
  have hry : M'.rot (ladY M P m) = M.rev (P.getD m 0) := by rw [hoth _ (lad_sv_y h hm) hyl, lad_rot_y]
  have hrz : M'.rot (P.getD (m + 1) 0) = M.rot (P.getD (m + 1) 0) :=
    hoth _ (Equiv.Perm.SameCycle.refl _ _) hzl
  obtain ⟨r_z, r_a, r_y, r_b, r_x⟩ := lad_rot_splitAt ha hb hab hy hz
  have sepd : ∀ j < m, P.getD (j + 1) 0 ≠ P.getD (m + 1) 0 ∧ P.getD (j + 1) 0 ≠ ladY M P m := fun j hj =>
    lad_sep h (by omega) hm (by omega) (Equiv.Perm.SameCycle.refl _ _)
  have sepy : ∀ j < m, ladY M P j ≠ P.getD (m + 1) 0 ∧ ladY M P j ≠ ladY M P m := fun j hj =>
    lad_sep h (by omega) hm (by omega) (lad_sv_y h (by omega))
  refine ⟨fun k => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj hjy => ?_, fun j hj => ?_, fun k hk hkj => ?_⟩
  · rw [lad_rev_splitAt ha hb hab hy hz, hS.rev]
    unfold revL
    split_ifs <;> omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have hdl := lad_lt h (lad_mem h (by omega : j + 1 < P.length))
      rw [r_x _ (sepd j hj).2 (sepd j hj).1 (by omega) (by omega), hS.path j hj]
    · exact r_z
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [r_x _ (by omega) (by omega) (by omega) (by omega), hS.alpha j hj]
    · exact r_a.trans hry
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have hyl' := lad_lt h (lad_y_mem h (j := j) (by omega))
      rw [r_x _ (sepy j hj).2 (sepy j hj).1 (by omega) (by omega), hS.y j hj hjy]
    · exact r_y hjy
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [r_x _ (by omega) (by omega) (by omega) (by omega), hS.beta j hj]
    · rw [r_b, hrz]
  · have h1 := hkj m (by omega)
    rw [r_x _ h1.2 h1.1 (by omega) (by omega), hS.other k hk fun j hj => hkj j (by omega)]

/-- The splits of `u_1, …, u_m`. -/
private theorem lad_sInv (h : LadderHyp M P nx) : ∀ m, m ≤ P.length - 1 → SInv M P nx m (ladS M P nx m)
  | 0, _ => lad_sInv_zero
  | m + 1, hm => by
    rw [ladS_succ]
    exact lad_sInv_succ h (by omega) (lad_sInv h m (by omega))

/-- The map after the splits of `u_1, …, u_g` and the insertions of `e'_1, …, e'_m`: the rotation and the reversal. -/
private structure IInv (M : CombinatorialMap ℕ) (P : List ℕ) (nx m : ℕ) (M' : CombinatorialMap ℕ) : Prop where
  rev : ∀ k, M'.rev k = revL M nx (P.length - 1) m k
  path : ∀ j, j + 1 < P.length → M'.rot (P.getD (j + 1) 0) = nx + 4 * j
  alpha : ∀ j, j + 1 < P.length → M'.rot (nx + 4 * j) = M.rev (P.getD j 0)
  y : ∀ j, j + 1 < P.length → ladY M P j ≠ P.getD (j + 1) 0 →
    M'.rot (ladY M P j) = if 0 < j ∧ j - 1 < m then nx + 4 * (j - 1) + 3 else nx + 4 * j + 1
  beta : ∀ j, j + 1 < P.length → M'.rot (nx + 4 * j + 1) =
    if j < m then nx + 4 * j + 2 else if ladY M P j ≠ P.getD (j + 1) 0 then M.rot (P.getD (j + 1) 0)
    else if 0 < j ∧ j = m then nx + 4 * (j - 1) + 3 else nx + 4 * j + 1
  gamma : ∀ j < m, M'.rot (nx + 4 * j + 2) = ladNext M P nx j
  delta : ∀ j < m, M'.rot (nx + 4 * j + 3) = nx + 4 * (j + 1) + 1
  other : ∀ k < nx, (∀ j, j + 1 < P.length → k ≠ P.getD (j + 1) 0 ∧ k ≠ ladY M P j) → M'.rot k = M.rot k

/-- After the splits, before the insertions. -/
private theorem lad_iInv_zero {M' : CombinatorialMap ℕ} (hS : SInv M P nx (P.length - 1) M') :
    IInv M P nx 0 M' where
  rev := hS.rev
  path j hj := hS.path j (by omega)
  alpha j hj := hS.alpha j (by omega)
  y j hj hy := by rw [hS.y j (by omega) hy, ite_eq_right (by omega)]
  beta j hj := by
    rw [hS.beta j (by omega)]
    split_ifs <;> omega
  gamma j hj := absurd hj (Nat.not_lt_zero j)
  delta j hj := absurd hj (Nat.not_lt_zero j)
  other k hk hkj := hS.other k hk fun j hj => hkj j (by omega)

/-- The insertion of `e'_{m+1}`, with `γ_m` after `β_m` and `δ_m` after the corner of `u'_{m+2}`. -/
private theorem lad_iInv_succ (h : LadderHyp M P nx) {m : ℕ} (hm : m + 2 < P.length) {M' : CombinatorialMap ℕ}
    (hI : IInv M P nx m M') :
    IInv M P nx (m + 1)
      (insertAt M' (nx + 4 * m + 2) (nx + 4 * m + 3) (nx + 4 * m + 1) (ladCorner M P nx (m + 1))) := by
  have hy1l := lad_lt h (lad_y_mem h (j := m + 1) (by omega))
  have ha : M'.rev (nx + 4 * m + 2) = nx + 4 * m + 2 := by
    rw [hI.rev]
    unfold revL
    rw [ite_eq_right (by omega)]
    exact h.free _ (by omega)
  have hb : M'.rev (nx + 4 * m + 3) = nx + 4 * m + 3 := by
    rw [hI.rev]
    unfold revL
    rw [ite_eq_right (by omega)]
    exact h.free _ (by omega)
  have hab : nx + 4 * m + 2 ≠ nx + 4 * m + 3 := by omega
  have hy : nx + 4 * m + 1 ∈ M'.darts := by
    show M'.rev _ ≠ _
    rw [hI.rev]
    unfold revL
    rw [ite_eq_left (by omega)]
    split_ifs <;> omega
  have hz : ladCorner M P nx (m + 1) ∈ M'.darts := by
    unfold ladCorner
    split_ifs
    · show M'.rev _ ≠ _
      rw [hI.rev]
      unfold revL
      rw [ite_eq_left (by omega)]
      split_ifs <;> omega
    · show M'.rev _ ≠ _
      rw [hI.rev, revL_of_lt hy1l]
      exact lad_y_mem h (by omega)
  have hnc : ∀ x, nx ≤ x → x ≠ nx + 4 * (m + 1) + 1 → x ≠ ladCorner M P nx (m + 1) := by
    intro x hx hxb
    unfold ladCorner
    split_ifs
    · exact hxb
    · omega
  have hyz : nx + 4 * m + 1 ≠ ladCorner M P nx (m + 1) := hnc _ (by omega) (by omega)
  obtain ⟨r_y, r_a, r_z, r_b, r_x⟩ := lad_rot_insertAt ha hb hab hy hz hyz
  have hrb : M'.rot (nx + 4 * m + 1) = ladNext M P nx m := by
    rw [hI.beta m (by omega)]
    unfold ladNext
    split_ifs <;> omega
  have hrc : M'.rot (ladCorner M P nx (m + 1)) = nx + 4 * (m + 1) + 1 := by
    unfold ladCorner
    split_ifs with hyd
    · rw [hI.beta (m + 1) (by omega)]
      split_ifs <;> omega
    · rw [hI.y (m + 1) (by omega) hyd]
      split_ifs <;> omega
  have hdc : ∀ j, j + 1 < P.length → P.getD (j + 1) 0 ≠ ladCorner M P nx (m + 1) := by
    intro j hj
    have hdl := lad_lt h (lad_mem h hj)
    unfold ladCorner
    split_ifs with hyd
    · omega
    · by_cases hjm : j = m + 1
      · subst hjm
        exact Ne.symm hyd
      · exact (lad_sep h hj (by omega) hjm (Equiv.Perm.SameCycle.refl _ _)).2
  have hyc : ∀ j, j + 1 < P.length → j ≠ m + 1 → ladY M P j ≠ ladCorner M P nx (m + 1) := by
    intro j hj hjm
    have hyl := lad_lt h (lad_y_mem h (j := j) (by omega))
    unfold ladCorner
    split_ifs
    · omega
    · exact (lad_sep h hj (by omega) hjm (lad_sv_y h hj)).2
  refine ⟨fun k => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj hjy => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_, fun k hk hkj => ?_⟩
  · rw [lad_rev_insertAt ha hb hab hy hz, hI.rev]
    unfold revL
    split_ifs <;> omega
  · have hdl := lad_lt h (lad_mem h hj)
    rw [r_x _ (by omega) (hdc j hj) (by omega) (by omega), hI.path j hj]
  · rw [r_x _ (by omega) (hnc _ (by omega) (by omega)) (by omega) (by omega), hI.alpha j hj]
  · by_cases hjm : j = m + 1
    · subst hjm
      have hc : ladCorner M P nx (m + 1) = ladY M P (m + 1) := by
        unfold ladCorner
        rw [ite_eq_right hjy]
      rw [← hc, r_z, ite_eq_left (by omega)]
      omega
    · have hyl := lad_lt h (lad_y_mem h (j := j) (by omega))
      rw [r_x _ (by omega) (hyc j hj hjm) (by omega) (by omega), hI.y j hj hjy]
      split_ifs <;> omega
  · by_cases hjm : j = m
    · subst hjm
      rw [r_y, ite_eq_left (by omega)]
    by_cases hjm1 : j = m + 1
    · subst hjm1
      by_cases hyd : ladY M P (m + 1) = P.getD (m + 1 + 1) 0
      · have hc : ladCorner M P nx (m + 1) = nx + 4 * (m + 1) + 1 := by
          unfold ladCorner
          rw [ite_eq_left hyd]
        have e : (insertAt M' (nx + 4 * m + 2) (nx + 4 * m + 3) (nx + 4 * m + 1)
            (ladCorner M P nx (m + 1))).rot (nx + 4 * (m + 1) + 1) = nx + 4 * m + 3 := by
          rw [← hc]
          exact r_z
        rw [e]
        split_ifs <;> omega
      · have hc : ladCorner M P nx (m + 1) = ladY M P (m + 1) := by
          unfold ladCorner
          rw [ite_eq_right hyd]
        rw [r_x _ (by omega) (by rw [hc]; omega) (by omega) (by omega), hI.beta (m + 1) hj]
        split_ifs <;> omega
    · rw [r_x _ (by omega) (hnc _ (by omega) (by omega)) (by omega) (by omega), hI.beta j hj]
      split_ifs <;> omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [r_x _ (by omega) (hnc _ (by omega) (by omega)) (by omega) (by omega), hI.gamma j hj]
    · exact r_a.trans hrb
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [r_x _ (by omega) (hnc _ (by omega) (by omega)) (by omega) (by omega), hI.delta j hj]
    · exact r_b.trans hrc
  · have hkc : k ≠ ladCorner M P nx (m + 1) := by
      unfold ladCorner
      split_ifs
      · omega
      · exact (hkj (m + 1) (by omega)).2
    rw [r_x _ (by omega) hkc (by omega) (by omega), hI.other k hk hkj]

/-- The splits and the insertions of `e'_1, …, e'_m`. -/
private theorem lad_iInv (h : LadderHyp M P nx) : ∀ m, m ≤ P.length - 2 → IInv M P nx m (ladI M P nx m)
  | 0, _ => lad_iInv_zero (lad_sInv h _ le_rfl)
  | m + 1, hm => by
    rw [ladI_succ]
    exact lad_iInv_succ h (by have := h.two_le; omega) (lad_iInv h m (by omega))

/-- The ladder: the rotation and the reversal. -/
private theorem lad_inv (h : LadderHyp M P nx) : IInv M P nx (P.length - 2) (ladder M P nx) := by
  rw [ladder_eq_ladI]
  exact lad_iInv h _ le_rfl

/-! ### The reversal and the darts -/

/-- The ladder keeps the edges of `M`. -/
theorem ladder_rev_of_lt (h : LadderHyp M P nx) {k : ℕ} (hk : k < nx) : (ladder M P nx).rev k = M.rev k := by
  rw [(lad_inv h).rev, revL_of_lt hk]

/-- The rung `f_{j+1}`: `rev α_j = β_j`. -/
theorem ladder_rev_alpha (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rev (nx + 4 * j) = nx + 4 * j + 1 := by
  rw [(lad_inv h).rev]
  unfold revL
  rw [ite_eq_left (by omega)]
  split_ifs <;> omega

/-- The rung `f_{j+1}`: `rev β_j = α_j`. -/
theorem ladder_rev_beta (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rev (nx + 4 * j + 1) = nx + 4 * j := by
  rw [(lad_inv h).rev]
  unfold revL
  rw [ite_eq_left (by omega)]
  split_ifs <;> omega

/-- The copy `e'_{j+1}`: `rev γ_j = δ_j`. -/
theorem ladder_rev_gamma (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    (ladder M P nx).rev (nx + 4 * j + 2) = nx + 4 * j + 3 := by
  rw [(lad_inv h).rev]
  unfold revL
  rw [ite_eq_left (by omega)]
  split_ifs <;> omega

/-- The copy `e'_{j+1}`: `rev δ_j = γ_j`. -/
theorem ladder_rev_delta (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    (ladder M P nx).rev (nx + 4 * j + 3) = nx + 4 * j + 2 := by
  rw [(lad_inv h).rev]
  unfold revL
  rw [ite_eq_left (by omega)]
  split_ifs <;> omega

/-- The darts after the ladder: those of `M`, the `α_j, β_j` for `j < g`, and the `γ_j, δ_j` for `j + 1 < g`. -/
theorem ladder_darts (h : LadderHyp M P nx) :
    (ladder M P nx).darts = M.darts ∪ {k | nx ≤ k ∧ k < nx + 4 * (P.length - 1) ∧
      ((k - nx) % 4 < 2 ∨ (k - nx) / 4 + 2 < P.length)} := by
  ext k
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  show (ladder M P nx).rev k ≠ k ↔ M.rev k ≠ k ∨ _
  rw [(lad_inv h).rev]
  unfold revL
  by_cases hk : nx ≤ k
  · rw [h.free k hk]
    split_ifs <;> omega
  · rw [ite_eq_right (by omega)]
    constructor
    · exact Or.inl
    · rintro (h' | h')
      · exact h'
      · omega

/-! ### The rotation -/

/-- At `u_{j+1}`, `α_j` follows `d_{j+1}`. -/
theorem ladder_rot_path (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rot (P.getD (j + 1) 0) = nx + 4 * j :=
  (lad_inv h).path j hj

/-- At `u_{j+1}`, `rev d_j` follows `α_j`. -/
theorem ladder_rot_alpha (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rot (nx + 4 * j) = M.rev (P.getD j 0) :=
  (lad_inv h).alpha j hj

/-- At `u'_{j+1}`, `l_h = y_j` is followed by `δ_{j-1}`, or by `β_0` when `j = 0`. -/
theorem ladder_rot_y (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) (hy : ladY M P j ≠ P.getD (j + 1) 0) :
    (ladder M P nx).rot (ladY M P j) = if j = 0 then nx + 1 else nx + 4 * (j - 1) + 3 := by
  rw [(lad_inv h).y j hj hy]
  split_ifs <;> omega

/-- At `u'_{j+1}`, `β_j` is followed by `γ_j`, or, when `j + 1 = g`, by `ladNext`. -/
theorem ladder_rot_beta (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (ladder M P nx).rot (nx + 4 * j + 1) = if j + 2 < P.length then nx + 4 * j + 2 else ladNext M P nx j := by
  rw [(lad_inv h).beta j hj]
  unfold ladNext
  split_ifs <;> omega

/-- At `u'_{j+1}`, `γ_j` is followed by `ladNext`. -/
theorem ladder_rot_gamma (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    (ladder M P nx).rot (nx + 4 * j + 2) = ladNext M P nx j :=
  (lad_inv h).gamma j (by omega)

/-- At `u'_{j+2}`, `δ_j` is followed by `β_{j+1}`. -/
theorem ladder_rot_delta (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    (ladder M P nx).rot (nx + 4 * j + 3) = nx + 4 * (j + 1) + 1 :=
  (lad_inv h).delta j (by omega)

/-- Elsewhere the rotation is that of `M`. -/
theorem ladder_rot_of_lt (h : LadderHyp M P nx) {k : ℕ} (hk : k < nx)
    (hP : ∀ j, j + 1 < P.length → k ≠ P.getD (j + 1) 0 ∧ k ≠ ladY M P j) :
    (ladder M P nx).rot k = M.rot k :=
  (lad_inv h).other k hk hP

/-! ### The cycle of `u_{j+1}` -/

/-- The cycle of a permutation through `q` and `p`, two points each an iterate of the other: from `p`, the iterates are
`q`, `p`, or strictly between `q` and `p`, or strictly between `p` and `q`. -/
private theorem lad_cycle_cover {σ : Equiv.Perm ℕ} {q p : ℕ} (hA : ∃ k, 0 < k ∧ (σ ^ k) q = p)
    (hB : ∃ k, 0 < k ∧ (σ ^ k) p = q) (n : ℕ) :
    (σ ^ n) p = q ∨ (σ ^ n) p = p ∨ (σ ^ n) p ∈ σ.between q p ∨ (σ ^ n) p ∈ σ.between p q := by
  obtain ⟨hA0, hAT, -, -⟩ := lad_rt hA
  obtain ⟨hB0, hBT, -, -⟩ := lad_rt hB
  induction n with
  | zero =>
    right; left
    rw [pow_zero, Equiv.Perm.one_apply]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with e | e | ⟨i, hi0, hi, e⟩ | ⟨i, hi0, hi, e⟩
    · rw [e]
      rcases Nat.lt_or_ge 1 (σ.returnTime {p} q) with hlt | hge
      · exact Or.inr (Or.inr (Or.inl ⟨1, one_pos, hlt, pow_one σ ▸ rfl⟩))
      · rw [show σ.returnTime {p} q = 1 by omega, pow_one] at hAT
        exact Or.inr (Or.inl hAT)
    · rw [e]
      rcases Nat.lt_or_ge 1 (σ.returnTime {q} p) with hlt | hge
      · exact Or.inr (Or.inr (Or.inr ⟨1, one_pos, hlt, pow_one σ ▸ rfl⟩))
      · rw [show σ.returnTime {q} p = 1 by omega, pow_one] at hBT
        exact Or.inl hBT
    · rw [← e, ← Equiv.Perm.mul_apply, ← pow_succ']
      rcases Nat.lt_or_ge (i + 1) (σ.returnTime {p} q) with hlt | hge
      · exact Or.inr (Or.inr (Or.inl ⟨i + 1, by omega, hlt, rfl⟩))
      · rw [show i + 1 = σ.returnTime {p} q by omega, hAT]
        exact Or.inr (Or.inl rfl)
    · rw [← e, ← Equiv.Perm.mul_apply, ← pow_succ']
      rcases Nat.lt_or_ge (i + 1) (σ.returnTime {q} p) with hlt | hge
      · exact Or.inr (Or.inr (Or.inr ⟨i + 1, by omega, hlt, rfl⟩))
      · rw [show i + 1 = σ.returnTime {q} p by omega, hBT]
        exact Or.inl rfl

/-- The return time from `rev d_j` to `d_{j+1}` round `u_{j+1}`: the darts `r₁, …, r_a` are the iterates before it. -/
private theorem lad_rtA (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    0 < M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0)) ∧
      (M.rot ^ M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0))) (M.rev (P.getD j 0)) =
        P.getD (j + 1) 0 ∧
      (∀ i, 0 < i → i < M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0)) →
        (M.rot ^ i) (M.rev (P.getD j 0)) ≠ P.getD (j + 1) 0) ∧
      (∀ i, 0 < i → i < M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0)) →
        (M.rot ^ i) (M.rev (P.getD j 0)) ≠ M.rev (P.getD j 0)) :=
  lad_rt (lad_exists_pos_pow h (lad_rev_mem (lad_mem h (by omega))) (h.step j hj) (h.ne j hj))

/-- The return time from `d_{j+1}` to `rev d_j` round `u_{j+1}`: the darts `l₁, …, l_h` are the iterates before it. -/
private theorem lad_rtB (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    0 < M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0) ∧
      (M.rot ^ M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0)) (P.getD (j + 1) 0) =
        M.rev (P.getD j 0) ∧
      (∀ i, 0 < i → i < M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0) →
        (M.rot ^ i) (P.getD (j + 1) 0) ≠ M.rev (P.getD j 0)) ∧
      (∀ i, 0 < i → i < M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0) →
        (M.rot ^ i) (P.getD (j + 1) 0) ≠ P.getD (j + 1) 0) :=
  lad_rt (lad_exists_pos_pow h (lad_mem h hj) (Equiv.Perm.SameCycle.symm (h.step j hj)) (h.ne j hj).symm)

/-- The ladder turns as `M` at `rev d_j, r₁, …, r_a`. -/
private theorem lad_innerA (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {i : ℕ}
    (hi : i < M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0))) :
    (ladder M P nx).rot ((M.rot ^ i) (M.rev (P.getD j 0))) = (M.rot ^ (i + 1)) (M.rev (P.getD j 0)) := by
  obtain ⟨-, hT, hmin, hminq⟩ := lad_rtA h hj
  have hq := lad_rev_mem (lad_mem h (by omega : j < P.length))
  rw [pow_succ', Equiv.Perm.mul_apply]
  apply ladder_rot_of_lt h (lad_lt h (lad_pow_mem hq i))
  apply lad_notSpecial h hj (Equiv.Perm.sameCycle_pow_left.2 (h.step j hj))
  · intro e
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [pow_zero, Equiv.Perm.one_apply] at e
      exact h.ne j hj e
    · exact hmin i hi0 hi e
  · intro e
    have e2 : (M.rot ^ (i + 1)) (M.rev (P.getD j 0)) = M.rev (P.getD j 0) := by
      rw [pow_succ', Equiv.Perm.mul_apply, e, lad_rot_y]
    rcases Nat.lt_or_ge (i + 1) (M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0))) with hlt | hge
    · exact hminq (i + 1) (by omega) hlt e2
    · rw [show i + 1 = M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0)) by omega, hT] at e2
      exact h.ne j hj e2.symm

/-- The ladder turns as `M` at `l₁, …, l_{h-1}`. -/
private theorem lad_innerB (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 1 < M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0)) :
    (ladder M P nx).rot ((M.rot ^ i) (P.getD (j + 1) 0)) = (M.rot ^ (i + 1)) (P.getD (j + 1) 0) := by
  obtain ⟨-, -, hmin, hminp⟩ := lad_rtB h hj
  rw [pow_succ', Equiv.Perm.mul_apply]
  apply ladder_rot_of_lt h (lad_lt h (lad_pow_mem (lad_mem h hj) i))
  apply lad_notSpecial h hj (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  · exact hminp i hi0 (by omega)
  · intro e
    apply hmin (i + 1) (by omega) hi
    rw [pow_succ', Equiv.Perm.mul_apply, e, lad_rot_y]

/-- The last of `l₁, …, l_h` is `y_j`. -/
private theorem lad_lastB (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    (M.rot ^ (M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0) - 1)) (P.getD (j + 1) 0) = ladY M P j := by
  obtain ⟨h0, hT, -, -⟩ := lad_rtB h hj
  apply M.rot.injective
  rw [lad_rot_y, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel h0]
  exact hT

/-- `u_{j+1}` has darts `l₁, …, l_h` (`h > 0`) exactly when `y_j ≠ d_{j+1}`. -/
private theorem lad_y_ne_iff (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    ladY M P j ≠ P.getD (j + 1) 0 ↔ 1 < M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0) := by
  obtain ⟨h0, -, -, hminp⟩ := lad_rtB h hj
  rw [← lad_lastB h hj]
  constructor
  · intro hne
    by_contra hle
    apply hne
    rw [show M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0) - 1 = 0 by omega, pow_zero,
      Equiv.Perm.one_apply]
  · intro hlt
    exact hminp _ (by omega) (by omega)

/-- From `rev d_j` to `d_{j+1}`, the ladder turns as `M`. -/
private theorem lad_powA (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {i : ℕ}
    (hi : i ≤ M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0))) :
    ((ladder M P nx).rot ^ i) (M.rev (P.getD j 0)) = (M.rot ^ i) (M.rev (P.getD j 0)) :=
  Equiv.Perm.pow_apply_eq_pow_apply_of_forall_lt fun m hm => by
    rw [lad_innerA h hj (by omega), pow_succ', Equiv.Perm.mul_apply]

/-- From `l₁` to `l_h`, the ladder turns as `M`. -/
private theorem lad_powB (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {n : ℕ}
    (hn : n + 1 < M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0)) :
    ((ladder M P nx).rot ^ n) (M.rot (P.getD (j + 1) 0)) = (M.rot ^ (n + 1)) (P.getD (j + 1) 0) := by
  rw [pow_succ, Equiv.Perm.mul_apply]
  exact Equiv.Perm.pow_apply_eq_pow_apply_of_forall_lt fun m hm => by
    have e : (M.rot ^ m) (M.rot (P.getD (j + 1) 0)) = (M.rot ^ (m + 1)) (P.getD (j + 1) 0) := by
      rw [pow_succ, Equiv.Perm.mul_apply]
    rw [e, lad_innerB h hj (by omega) (by omega), pow_succ', Equiv.Perm.mul_apply]

/-- A point strictly between `x` and `y`. -/
private theorem lad_mem_between {σ : Equiv.Perm ℕ} {x y i : ℕ} (hi0 : 0 < i) (hi : i < σ.returnTime {y} x) :
    (σ ^ i) x ∈ σ.between x y :=
  ⟨i, hi0, hi, rfl⟩

/-- `rev d_j` stays at `u_{j+1}`. -/
private theorem lad_memA_q {j : ℕ} : M.rev (P.getD j 0) ∈ ladA M P nx j := Or.inl (Or.inl rfl)

/-- `d_{j+1}` stays at `u_{j+1}`. -/
private theorem lad_memA_p {j : ℕ} : P.getD (j + 1) 0 ∈ ladA M P nx j := Or.inl (Or.inr (Or.inl rfl))

/-- `α_j` is at `u_{j+1}`. -/
private theorem lad_memA_a {j : ℕ} : nx + 4 * j ∈ ladA M P nx j := Or.inl (Or.inr (Or.inr rfl))

/-- `r₁, …, r_a` stay at `u_{j+1}`. -/
private theorem lad_memA_between {j x : ℕ} (hx : x ∈ M.rot.between (M.rev (P.getD j 0)) (P.getD (j + 1) 0)) :
    x ∈ ladA M P nx j :=
  Or.inr hx

/-- `l₁, …, l_h` go to `u'_{j+1}`. -/
private theorem lad_memB_between {j x : ℕ} (hx : x ∈ M.rot.between (P.getD (j + 1) 0) (M.rev (P.getD j 0))) :
    x ∈ ladB M P nx j :=
  Or.inl (Or.inl (Or.inl hx))

/-- `β_j` is at `u'_{j+1}`. -/
private theorem lad_memB_b {j : ℕ} : nx + 4 * j + 1 ∈ ladB M P nx j := Or.inl (Or.inl (Or.inr rfl))

/-- `δ_{j-1}` is at `u'_{j+1}`. -/
private theorem lad_memB_d {j : ℕ} (hj0 : 0 < j) : nx + 4 * (j - 1) + 3 ∈ ladB M P nx j :=
  Or.inl (Or.inr ⟨hj0, rfl⟩)

/-- `γ_j` is at `u'_{j+1}`. -/
private theorem lad_memB_g {j : ℕ} (hj2 : j + 2 < P.length) : nx + 4 * j + 2 ∈ ladB M P nx j :=
  Or.inr ⟨hj2, rfl⟩

/-- The darts of `ladA j` are at the vertex of `rev d_j` after the ladder. -/
private theorem lad_svA (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {x : ℕ}
    (hx : x ∈ ladA M P nx j) : (ladder M P nx).rot.SameCycle (M.rev (P.getD j 0)) x := by
  obtain ⟨-, hT, -, -⟩ := lad_rtA h hj
  have hpow : ∀ i, i ≤ M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0)) →
      (ladder M P nx).rot.SameCycle (M.rev (P.getD j 0)) ((M.rot ^ i) (M.rev (P.getD j 0))) := by
    intro i hi
    rw [← lad_powA h hj hi]
    exact Equiv.Perm.sameCycle_pow_apply _ _ _
  have hp := hpow _ le_rfl
  rw [hT] at hp
  rcases hx with (rfl | rfl | rfl) | ⟨i, -, hi, rfl⟩
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact hp
  · rw [← ladder_rot_path h hj]
    exact hp.trans (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
  · exact hpow i hi.le

/-- The darts of `ladB j` are at the vertex of `β_j` after the ladder. -/
private theorem lad_svB (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {x : ℕ}
    (hx : x ∈ ladB M P nx j) : (ladder M P nx).rot.SameCycle (nx + 4 * j + 1) x := by
  rcases hx with ((⟨i, hi0, hi, rfl⟩ | rfl) | ⟨hj0, rfl⟩) | ⟨hj2, rfl⟩
  · have hy : ladY M P j ≠ P.getD (j + 1) 0 := (lad_y_ne_iff h hj).2 (by omega)
    have hnext : ladNext M P nx j = M.rot (P.getD (j + 1) 0) := by
      unfold ladNext
      rw [ite_eq_left hy]
    have h1 : (ladder M P nx).rot.SameCycle (nx + 4 * j + 1) (M.rot (P.getD (j + 1) 0)) := by
      have e1 := ladder_rot_beta h hj
      by_cases hj2 : j + 2 < P.length
      · rw [ite_eq_left hj2] at e1
        rw [← hnext, ← ladder_rot_gamma h hj2, ← e1]
        exact Equiv.Perm.sameCycle_apply_right.2
          (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
      · rw [ite_eq_right hj2, hnext] at e1
        rw [← e1]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have h2 := Equiv.Perm.sameCycle_pow_apply (ladder M P nx).rot (M.rot (P.getD (j + 1) 0)) (i - 1)
    rw [lad_powB h hj (by omega), Nat.sub_add_cancel hi0] at h2
    exact h1.trans h2
  · exact Equiv.Perm.SameCycle.refl _ _
  · have e := ladder_rot_delta h (j := j - 1) (by omega)
    rw [show nx + 4 * (j - 1 + 1) + 1 = nx + 4 * j + 1 by omega] at e
    rw [← e]
    exact (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)).symm
  · have e1 := ladder_rot_beta h hj
    rw [ite_eq_left hj2] at e1
    rw [← e1]
    exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- `ladNext j` is a dart of `ladB j`. -/
private theorem lad_ladNext_mem (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) :
    ladNext M P nx j ∈ ladB M P nx j := by
  unfold ladNext
  split_ifs with hy hj0
  · have := lad_mem_between (σ := M.rot) (x := P.getD (j + 1) 0) (y := M.rev (P.getD j 0)) one_pos
      ((lad_y_ne_iff h hj).1 hy)
    rw [pow_one] at this
    exact lad_memB_between this
  · subst hj0
    exact lad_memB_b
  · exact lad_memB_d (by omega)

/-- The ladder maps `ladA j` into itself. -/
private theorem lad_mapsA (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {x : ℕ}
    (hx : x ∈ ladA M P nx j) : (ladder M P nx).rot x ∈ ladA M P nx j := by
  obtain ⟨h0, hT, -, -⟩ := lad_rtA h hj
  have key : ∀ i, i < M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0)) →
      (ladder M P nx).rot ((M.rot ^ i) (M.rev (P.getD j 0))) ∈ ladA M P nx j := by
    intro i hi
    rw [lad_innerA h hj hi]
    rcases Nat.lt_or_ge (i + 1) (M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0))) with hlt | hge
    · exact lad_memA_between (lad_mem_between (by omega) hlt)
    · rw [show i + 1 = M.rot.returnTime {P.getD (j + 1) 0} (M.rev (P.getD j 0)) by omega, hT]
      exact lad_memA_p
  rcases hx with (rfl | rfl | rfl) | ⟨i, -, hi, rfl⟩
  · have := key 0 h0
    rwa [pow_zero, Equiv.Perm.one_apply] at this
  · rw [ladder_rot_path h hj]
    exact lad_memA_a
  · rw [ladder_rot_alpha h hj]
    exact lad_memA_q
  · exact key i hi

/-- The ladder maps `ladB j` into itself. -/
private theorem lad_mapsB (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {x : ℕ}
    (hx : x ∈ ladB M P nx j) : (ladder M P nx).rot x ∈ ladB M P nx j := by
  rcases hx with ((⟨i, hi0, hi, rfl⟩ | rfl) | ⟨hj0, rfl⟩) | ⟨hj2, rfl⟩
  · rcases Nat.lt_or_ge (i + 1) (M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0)) with hlt | hge
    · rw [lad_innerB h hj hi0 hlt]
      exact lad_memB_between (lad_mem_between (by omega) hlt)
    · have hy : ladY M P j ≠ P.getD (j + 1) 0 := (lad_y_ne_iff h hj).2 (by omega)
      rw [show i = M.rot.returnTime {M.rev (P.getD j 0)} (P.getD (j + 1) 0) - 1 by omega, lad_lastB h hj,
        ladder_rot_y h hj hy]
      split_ifs with hj0
      · subst hj0
        exact lad_memB_b
      · exact lad_memB_d (by omega)
  · rw [ladder_rot_beta h hj]
    split_ifs with hj2
    · exact lad_memB_g hj2
    · exact lad_ladNext_mem h hj
  · rw [ladder_rot_delta h (j := j - 1) (by omega), show nx + 4 * (j - 1 + 1) + 1 = nx + 4 * j + 1 by omega]
    exact lad_memB_b
  · rw [ladder_rot_gamma h hj2]
    exact lad_ladNext_mem h hj

/-- The ladder maps into itself the set of the darts below `nx` at a vertex of `M` other than `u_1, …, u_g`. -/
private theorem lad_mapsO (h : LadderHyp M P nx) (k : ℕ) :
    ∀ x ∈ {x | x < nx ∧ (∀ j, j + 1 < P.length → ¬ M.SameVertex x (P.getD (j + 1) 0)) ∧ M.rot.SameCycle k x},
      (ladder M P nx).rot x ∈
        {x | x < nx ∧ (∀ j, j + 1 < P.length → ¬ M.SameVertex x (P.getD (j + 1) 0)) ∧ M.rot.SameCycle k x} := by
  rintro x ⟨hxl, hxn, hkx⟩
  rw [ladder_rot_of_lt h hxl (lad_notSpecial' h hxn)]
  refine ⟨?_, fun j hj hs => hxn j hj (Equiv.Perm.sameCycle_apply_left.1 hs),
    Equiv.Perm.sameCycle_apply_right.2 hkx⟩
  by_cases hxM : x ∈ M.darts
  · exact lad_lt h (M.rot_mem_darts_iff.2 hxM)
  · rw [M.rot_eq_self x (not_not.1 hxM)]
    exact hxl

/-- The darts at `u_{j+1}` in `M` are in `ladA j` or `ladB j`. -/
private theorem lad_mem_AB (h : LadderHyp M P nx) {j : ℕ} (hj : j + 1 < P.length) {x : ℕ}
    (hx : M.rot.SameCycle x (P.getD (j + 1) 0)) : x ∈ ladA M P nx j ∨ x ∈ ladB M P nx j := by
  obtain ⟨n, rfl⟩ := lad_exists_pow (lad_finite h.free) (fun k => M.rot_mem_darts_iff) (lad_mem h hj) hx.symm
  rcases lad_cycle_cover (lad_exists_pos_pow h (lad_rev_mem (lad_mem h (by omega))) (h.step j hj) (h.ne j hj))
    (lad_exists_pos_pow h (lad_mem h hj) (Equiv.Perm.SameCycle.symm (h.step j hj)) (h.ne j hj).symm) n
    with e | e | e | e
  · rw [e]
    exact Or.inl lad_memA_q
  · rw [e]
    exact Or.inl lad_memA_p
  · exact Or.inl (lad_memA_between e)
  · exact Or.inr (lad_memB_between e)

/-- Each dart of the ladder is at a vertex of `M` other than `u_1, …, u_g`, or in `ladA j` or `ladB j`. -/
private theorem lad_classify (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ (ladder M P nx).darts) :
    (k < nx ∧ ∀ j, j + 1 < P.length → ¬ M.SameVertex k (P.getD (j + 1) 0)) ∨
      (∃ j, j + 1 < P.length ∧ k ∈ ladA M P nx j) ∨ (∃ j, j + 1 < P.length ∧ k ∈ ladB M P nx j) := by
  by_cases hkl : k < nx
  · by_cases hu : ∃ j, j + 1 < P.length ∧ M.SameVertex k (P.getD (j + 1) 0)
    · obtain ⟨j, hj, hsv⟩ := hu
      rcases lad_mem_AB h hj hsv with hA | hB
      · exact Or.inr (Or.inl ⟨j, hj, hA⟩)
      · exact Or.inr (Or.inr ⟨j, hj, hB⟩)
    · simp only [not_exists, not_and] at hu
      exact Or.inl ⟨hkl, hu⟩
  · rw [ladder_darts h] at hk
    rcases hk with hkM | ⟨hk1, hk2, hk3⟩
    · exact absurd (lad_lt h hkM) hkl
    · obtain ⟨j, hjdef⟩ : ∃ j, j = (k - nx) / 4 := ⟨_, rfl⟩
      rcases (show (k - nx) % 4 = 0 ∨ (k - nx) % 4 = 1 ∨ (k - nx) % 4 = 2 ∨ (k - nx) % 4 = 3 by omega)
        with r | r | r | r
      · refine Or.inr (Or.inl ⟨j, by omega, ?_⟩)
        rw [show k = nx + 4 * j by omega]
        exact lad_memA_a
      · refine Or.inr (Or.inr ⟨j, by omega, ?_⟩)
        rw [show k = nx + 4 * j + 1 by omega]
        exact lad_memB_b
      · refine Or.inr (Or.inr ⟨j, by omega, ?_⟩)
        rw [show k = nx + 4 * j + 2 by omega]
        exact lad_memB_g (by omega)
      · refine Or.inr (Or.inr ⟨j + 1, by omega, ?_⟩)
        rw [show k = nx + 4 * (j + 1 - 1) + 3 by omega]
        exact lad_memB_d (by omega)

/-! ### Vertices and planarity -/

/-- **The vertices after the ladder**: the vertices of `M` other than `u_1, …, u_g` stay; `u_{j+1}` keeps the darts
`ladA j` and the new vertex `u'_{j+1}` has the darts `ladB j`. -/
theorem sameVertex_ladder_iff (h : LadderHyp M P nx) {k k' : ℕ} (hk : k ∈ (ladder M P nx).darts)
    (hk' : k' ∈ (ladder M P nx).darts) :
    (ladder M P nx).SameVertex k k' ↔
      (k < nx ∧ (∀ j, j + 1 < P.length → ¬ M.SameVertex k (P.getD (j + 1) 0)) ∧ M.SameVertex k k') ∨
      (∃ j, j + 1 < P.length ∧ k ∈ ladA M P nx j ∧ k' ∈ ladA M P nx j) ∨
      (∃ j, j + 1 < P.length ∧ k ∈ ladB M P nx j ∧ k' ∈ ladB M P nx j) := by
  constructor
  · intro hs
    have hfin : (ladder M P nx).darts.Finite := lad_finite (N := nx + 4 * (P.length - 1)) fun k hk => by
      rw [(lad_inv h).rev]
      unfold revL
      rw [ite_eq_right (by omega)]
      exact h.free k (by omega)
    obtain ⟨n, rfl⟩ := lad_exists_pow hfin (fun k => (ladder M P nx).rot_mem_darts_iff) hk hs
    rcases lad_classify h hk with ⟨hkl, hnot⟩ | ⟨j, hj, hA⟩ | ⟨j, hj, hB⟩
    · have hO := lad_pow_maps (lad_mapsO h k) (x := k) ⟨hkl, hnot, Equiv.Perm.SameCycle.refl _ _⟩ n
      exact Or.inl ⟨hkl, hnot, hO.2.2⟩
    · exact Or.inr (Or.inl ⟨j, hj, hA, lad_pow_maps (fun x hx => lad_mapsA h hj hx) hA n⟩)
    · exact Or.inr (Or.inr ⟨j, hj, hB, lad_pow_maps (fun x hx => lad_mapsB h hj hx) hB n⟩)
  · rintro (⟨hkl, hnot, hs⟩ | ⟨j, hj, hA, hA'⟩ | ⟨j, hj, hB, hB'⟩)
    · have hkM : k ∈ M.darts := by
        show M.rev k ≠ k
        rw [← ladder_rev_of_lt h hkl]
        exact hk
      obtain ⟨n, rfl⟩ := lad_exists_pow (lad_finite h.free) (fun k => M.rot_mem_darts_iff) hkM hs
      have e : ((ladder M P nx).rot ^ n) k = (M.rot ^ n) k :=
        Equiv.Perm.pow_apply_eq_pow_apply_of_forall_lt fun i _ =>
          ladder_rot_of_lt h (lad_lt h (lad_pow_mem hkM i))
            (lad_notSpecial' h fun j hj hsv => hnot j hj (Equiv.Perm.sameCycle_pow_left.1 hsv))
      show (ladder M P nx).rot.SameCycle _ _
      rw [← e]
      exact Equiv.Perm.sameCycle_pow_apply _ _ _
    · exact (lad_svA h hj hA).symm.trans (lad_svA h hj hA')
    · exact (lad_svB h hj hB).symm.trans (lad_svB h hj hB')

/-- **The ladder keeps the map planar.** -/
theorem isPlanar_toFin_ladder (h : LadderHyp M P nx) {N : ℕ} (hN : nx + 4 * (P.length - 1) ≤ N)
    (hM : (toFin M N).IsPlanar) : (toFin (ladder M P nx) N).IsPlanar := by
  have h2 := h.two_le
  have hS : ∀ m, m ≤ P.length - 1 → (toFin (ladS M P nx m) N).IsPlanar := by
    intro m
    induction m with
    | zero => exact fun _ => hM
    | succ m ih =>
      intro hm
      have hSm := lad_sInv h m (by omega)
      have hyM := lad_y_mem h (j := m) (by omega)
      rw [ladS_succ]
      refine isPlanar_toFin_splitAt (fun k hk => ?_) (by omega) (by omega) (ih (by omega)) ?_
      · rw [hSm.rev]
        unfold revL
        rw [ite_eq_right (by omega)]
        exact h.free k (by omega)
      · obtain ⟨n, hn⟩ := lad_exists_pow (lad_finite h.free) (fun k => M.rot_mem_darts_iff) hyM
          (lad_sv_y h (by omega))
        have e : ((ladS M P nx m).rot ^ n) (ladY M P m) = (M.rot ^ n) (ladY M P m) :=
          Equiv.Perm.pow_apply_eq_pow_apply_of_forall_lt fun i _ =>
            hSm.other _ (lad_lt h (lad_pow_mem hyM i)) fun j hj =>
              lad_sep h (by omega) (by omega) (by omega)
                (Equiv.Perm.sameCycle_pow_left.2 (lad_sv_y h (by omega)))
        show (ladS M P nx m).rot.SameCycle _ _
        rw [← hn, ← e]
        exact Equiv.Perm.sameCycle_pow_apply _ _ _
  have hI : ∀ m, m ≤ P.length - 2 → (toFin (ladI M P nx m) N).IsPlanar := by
    intro m
    induction m with
    | zero => exact fun _ => hS _ le_rfl
    | succ m ih =>
      intro hm
      have hIm := lad_iInv h m (by omega)
      rw [ladI_succ]
      refine isPlanar_toFin_insertAt (fun k hk => ?_) (by omega) (by omega) (ih (by omega))
        (Or.inr (Or.inr ?_))
      · rw [hIm.rev]
        unfold revL
        rw [ite_eq_right (by omega)]
        exact h.free k (by omega)
      · have hface : ∀ x, (ladI M P nx m).face x = (ladI M P nx m).rot ((ladI M P nx m).rev x) := fun _ => rfl
        have hrev : ∀ x, nx ≤ x → x < nx + 4 * (P.length - 1) → (x - nx) % 4 < 2 →
            (ladI M P nx m).rev x = if (x - nx) % 2 = 0 then x + 1 else x - 1 := by
          intro x hx1 hx2 hx3
          rw [hIm.rev]
          unfold revL
          rw [ite_eq_left (by omega)]
        have f2 : (ladI M P nx m).face (nx + 4 * (m + 1) + 1) = M.rev (P.getD (m + 1) 0) := by
          rw [hface, hrev _ (by omega) (by omega) (by omega), ite_eq_right (by omega),
            show nx + 4 * (m + 1) + 1 - 1 = nx + 4 * (m + 1) by omega, hIm.alpha (m + 1) (by omega)]
        have f3 : (ladI M P nx m).face (M.rev (P.getD (m + 1) 0)) = nx + 4 * m := by
          have hl := lad_lt h (lad_rev_mem (lad_mem h (by omega : m + 1 < P.length)))
          rw [hface, hIm.rev, revL_of_lt hl, M.rev_rev, hIm.path m (by omega)]
        have chain : ∀ x, (ladI M P nx m).face x = nx + 4 * (m + 1) + 1 →
            (ladI M P nx m).face.SameCycle (nx + 4 * m) x := fun x hx => by
          have e : (ladI M P nx m).face ((ladI M P nx m).face ((ladI M P nx m).face x)) = nx + 4 * m := by
            rw [hx, f2, f3]
          rw [← e]
          exact (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.sameCycle_apply_right.2
            (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)))).symm
        show (ladI M P nx m).face.SameCycle _ _
        rw [hrev _ (by omega) (by omega) (by omega), ite_eq_right (by omega),
          show nx + 4 * m + 1 - 1 = nx + 4 * m by omega]
        unfold ladCorner
        split_ifs with hyd
        · rw [hrev _ (by omega) (by omega) (by omega), ite_eq_right (by omega),
            show nx + 4 * (m + 1) + 1 - 1 = nx + 4 * (m + 1) by omega]
          apply chain
          rw [hface, hrev _ (by omega) (by omega) (by omega), ite_eq_left (by omega),
            hIm.beta (m + 1) (by omega)]
          split_ifs <;> omega
        · have hyM := lad_y_mem h (j := m + 1) (by omega)
          rw [hIm.rev, revL_of_lt (lad_lt h hyM)]
          apply chain
          rw [hface, hIm.rev, revL_of_lt (lad_lt h (lad_rev_mem hyM)), M.rev_rev, hIm.y (m + 1) (by omega) hyd]
          split_ifs <;> omega
  rw [ladder_eq_ladI]
  exact hI _ le_rfl

end External.DressHuson2004.CNA
