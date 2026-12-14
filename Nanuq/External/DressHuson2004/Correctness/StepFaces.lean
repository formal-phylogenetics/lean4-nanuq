module

public import Nanuq.External.DressHuson2004.Correctness.Path

/-!
# The step of the induction: the outer face and the parallelograms

One step of Algorithm 4 keeps the description of the outer face (`OuterFace`) and makes every other face a
parallelogram, the source's "By construction, all bounded faces of the plane graph computed by Algorithm 4 are
parallelograms" and the frontier of NANUQ's Lemma 28: "This makes the frontier grow by 2 edges colored by `s`, and
ensures that any splits incompatible with `s` previously coloring only one frontier edge in `G_i`, now color two
frontier edges in `G_{i+1}`".

## The faces after the ladder

With the path `P = [d₀, …, d_g]` and the new darts `α_j, β_j, γ_j, δ_j` of `Nanuq/External/DressHuson2004/Correctness/
Ladder.lean`, let `ι'` send `rev d_j` to `δ_{j-1}` for `1 ≤ j < g` (the reverse of `e_j` to the reverse of its copy)
and fix the other darts of the map. Let `pre` be the dart whose face successor is `rev d₀`, the dart of `f_p` arriving
at `u_1`. From the rotation after the ladder (`ladder_rot_path`, …, `ladder_rot_of_lt`):

* `face (ι' a) = ι' (face a)` after the ladder, for every dart `a` other than `rev d_g` (the dart of `f_q` leaving
  `λ(x_q)`) and `pre`;
* `face (rev d_g) = α_{g-1}` and `face α_{g-1} = ι' (face (rev d_g))`: the rung `f_g` enters the outer face after
  `λ(x_q)`;
* `face (ι' pre) = β_0` and `face β_0 = rev d₀`: the rung `f_1` enters it before `λ(x_p)`;
* for `j + 2 ≤ g`, the darts `rev d_{j+1}, α_j, γ_j, β_{j+1}` form a face, the parallelogram
  `u_{j+2}, u_{j+1}, u'_{j+1}, u'_{j+2}` of colours `c(e_{j+1}), s, c(e_{j+1}), s`.

So the new pieces of the outer face are the old ones under `ι'`, with `α_{g-1}` at the start of the piece from position
`q` and `β_0` at the end of the piece from position `p - 1`; the darts of `s` on it are `α_{g-1}` and `β_0`, one edge
exactly when `g = 1`, that is when `s` is compatible with all of `T`; a split `c` incompatible with `s` has its dart
`d_j` on the path and keeps it, and if its other dart on the outer face was `rev d_j` (one edge, `c` compatible with
all of `T`) that dart becomes `δ_{j-1}`, of another edge. The other faces are the old bounded faces under `ι'` and the
new parallelograms.

## The proofs

The source gives no proof beyond "By construction"; the argument is the face description above. The face permutation
after the ladder is computed at every dart from the ladder lemmas (`ladder_rot_*`, `ladder_rev_*`), and the new pieces
are chains of it. Their darts are distinct, `ι'` being injective on the darts and `α_{g-1}`, `β₀` new; they carry `s`
from the positions `q` and `p - 1` only; and the pair condition follows from the old one, with `Inv.single` and Lemma 1
(`PathFacts.color_iff`, `PathFacts.color_mem`, `PathFacts.length`) for the colours of the path. Each vertex after the
ladder lies over a vertex before it (`sameVertex_ladder_iff`), so an old parallelogram off the outer face stays one
under `ι'`, and every dart after the step is on the new outer face, on a ladder parallelogram, or the image under `ι'`
of a dart of an old parallelogram.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

/-! ### Darts of a map on `ℕ` -/

/-- The reversal keeps the darts. -/
private theorem sf_rev_mem_darts_iff {M : CombinatorialMap ℕ} {k : ℕ} : M.rev k ∈ M.darts ↔ k ∈ M.darts := by
  show M.rev (M.rev k) ≠ M.rev k ↔ M.rev k ≠ k
  rw [M.rev_rev]
  exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

/-- The face permutation keeps the darts. -/
private theorem sf_face_mem_darts_iff {M : CombinatorialMap ℕ} {k : ℕ} : M.face k ∈ M.darts ↔ k ∈ M.darts := by
  show M.rot (M.rev k) ∈ M.darts ↔ _
  rw [M.rot_mem_darts_iff, sf_rev_mem_darts_iff]

/-- The powers of a permutation that keeps the darts keep them. -/
private theorem sf_pow_mem_darts_iff {M : CombinatorialMap ℕ} {f : Equiv.Perm ℕ}
    (hf : ∀ k, f k ∈ M.darts ↔ k ∈ M.darts) (m : ℕ) {k : ℕ} : (f ^ m) k ∈ M.darts ↔ k ∈ M.darts := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]

/-- The integer powers of a permutation that keeps the darts keep them. -/
private theorem sf_zpow_mem_darts_iff {M : CombinatorialMap ℕ} {f : Equiv.Perm ℕ}
    (hf : ∀ k, f k ∈ M.darts ↔ k ∈ M.darts) (m : ℤ) {k : ℕ} : (f ^ m) k ∈ M.darts ↔ k ∈ M.darts := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast]
    exact sf_pow_mem_darts_iff hf m
  · rw [zpow_neg, zpow_natCast]
    have e : (f ^ m) ((f ^ m)⁻¹ k) = k := by simp
    conv_rhs => rw [← e]
    exact (sf_pow_mem_darts_iff hf m).symm

/-- The face permutation: `face k = rot (rev k)`. -/
private theorem sf_face_apply (M : CombinatorialMap ℕ) (k : ℕ) : M.face k = M.rot (M.rev k) := rfl

/-- A point that is not a dart is alone at its vertex. -/
private theorem sf_eq_of_sameVertex_of_not_mem {M : CombinatorialMap ℕ} {a b : ℕ} (hb : M.rev b = b)
    (h : M.SameVertex a b) : a = b :=
  Equiv.Perm.SameCycle.eq_of_right h (M.rot_eq_self b hb)

/-- On a permutation of `ℕ` whose iterates at `x` stay below `N`, the cycle of `x` is reached by nonnegative powers. -/
private theorem sf_exists_pow_of_sameCycle {f : Equiv.Perm ℕ} {x y N : ℕ} (hN : ∀ m : ℕ, (f ^ m) x < N)
    (h : f.SameCycle x y) : ∃ m : ℕ, (f ^ m) x = y := by
  -- a period of `x`
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := Finset.range N) (f := fun m => (f ^ m) x) (by simp)
    (fun m _ => by simpa using hN m)
  obtain ⟨P, hP0, hP⟩ : ∃ P, 0 < P ∧ (f ^ P) x = x := by
    have key : ∀ a b : ℕ, a < b → (f ^ a) x = (f ^ b) x → (f ^ (b - a)) x = x := by
      intro a b hlt he
      apply (f ^ a).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
      exact he.symm
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨b - a, by omega, key a b hlt heq⟩
    · exact ⟨a - b, by omega, key b a hlt heq.symm⟩
  have hPm : ∀ m : ℕ, (f ^ (P * m)) x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hP, ih]
  obtain ⟨i, rfl⟩ := h
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · exact ⟨k, by simp⟩
  · refine ⟨P * k - k, ?_⟩
    have hk : k ≤ P * k := Nat.le_mul_of_pos_left k hP0
    have e : (f ^ (P * k)) x = (f ^ k) ((f ^ (P * k - k)) x) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hk]
    rw [hPm] at e
    rw [zpow_neg, zpow_natCast, Equiv.Perm.eq_inv_iff_eq]
    exact e.symm

/-! ### The ladder -/

/-- `ι'`: the reverse `rev d_j` of an inner edge of the path, `1 ≤ j < g`, goes to the reverse `δ_{j-1}` of its copy;
the other numbers stay. -/
private def sfIota (M : CombinatorialMap ℕ) (P : List ℕ) (nx k : ℕ) : ℕ :=
  if h : ∃ j, 0 < j ∧ j + 1 < P.length ∧ k = M.rev (P.getD j 0) then nx + 4 * (Nat.find h - 1) + 3 else k

section Ladder

variable {M : CombinatorialMap ℕ} {P : List ℕ} {nx : ℕ}

/-- The darts of the map are below the numbers left free for the ladder. -/
private theorem sf_lt_of_mem (h : LadderHyp M P nx) {k : ℕ} (hk : k ∈ M.darts) : k < nx := by
  by_contra h'
  exact hk (h.free k (not_lt.1 h'))

/-- `getD` inside the list is indexing. -/
private theorem sf_getD_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The darts `d_j` of the path are darts. -/
private theorem sf_getD_mem (h : LadderHyp M P nx) {j : ℕ} (hj : j < P.length) : P.getD j 0 ∈ M.darts :=
  h.mem _ (by rw [sf_getD_eq hj]; exact List.getElem_mem hj)

/-- The darts `rev d_j` are darts. -/
private theorem sf_rev_getD_mem (h : LadderHyp M P nx) {j : ℕ} (hj : j < P.length) :
    M.rev (P.getD j 0) ∈ M.darts :=
  sf_rev_mem_darts_iff.2 (sf_getD_mem h hj)

/-- On a list without repetition, `getD` is injective on the indices. -/
private theorem sf_getD_inj (hnd : P.Nodup) {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (he : P.getD i 0 = P.getD j 0) : i = j := by
  rw [sf_getD_eq hi, sf_getD_eq hj] at he
  exact hnd.getElem_inj_iff.1 he

/-- The vertices `u_1, …, u_g` of the darts `d_1, …, d_g` are distinct. -/
private theorem sf_eq_of_sameVertex (h : LadderHyp M P nx) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a < P.length) (hb' : b < P.length) (hab : M.SameVertex (P.getD a 0) (P.getD b 0)) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hlt
  · exact absurd hab (h.distinct a b ha hlt hb')
  · rfl
  · exact absurd hab.symm (h.distinct b a hb hlt ha')

/-- A dart alone at its vertex is no dart `d_j`, `1 ≤ j`, of the path. -/
private theorem sf_ne_getD_of_rot (h : LadderHyp M P nx) {x : ℕ} (hx : M.rot x = x) {j : ℕ} (hj0 : 0 < j)
    (hj : j < P.length) : x ≠ P.getD j 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rintro rfl
  exact h.ne i hj ((h.step i hj).symm.eq_of_left hx).symm

/-- A dart alone at its vertex is no dart `rev d_j`, `j < g`, of the path. -/
private theorem sf_ne_rev_getD_of_rot (h : LadderHyp M P nx) {x : ℕ} (hx : M.rot x = x) {j : ℕ}
    (hj : j + 1 < P.length) : x ≠ M.rev (P.getD j 0) := by
  rintro rfl
  exact h.ne j hj ((h.step j hj).eq_of_left hx)

/-- A dart alone at its vertex is not `ladY j`. -/
private theorem sf_ne_ladY_of_rot (h : LadderHyp M P nx) {x : ℕ} (hx : M.rot x = x) {j : ℕ}
    (hj : j + 1 < P.length) : x ≠ ladY M P j := by
  intro he
  have : M.rot x = M.rev (P.getD j 0) := by rw [he, ladY, Equiv.apply_symm_apply]
  rw [hx] at this
  exact sf_ne_rev_getD_of_rot h hx hj this

/-- `ι' (rev d_j) = δ_{j-1}` for `1 ≤ j < g`. -/
private theorem sf_iota_rev (hnd : P.Nodup) {j : ℕ} (hj0 : 0 < j) (hj : j + 1 < P.length) :
    sfIota M P nx (M.rev (P.getD j 0)) = nx + 4 * (j - 1) + 3 := by
  have hex : ∃ i, 0 < i ∧ i + 1 < P.length ∧ M.rev (P.getD j 0) = M.rev (P.getD i 0) := ⟨j, hj0, hj, rfl⟩
  rw [sfIota, dite_eq_left hex]
  have : Nat.find hex = j := by
    refine (Nat.find_eq_iff hex).2 ⟨⟨hj0, hj, rfl⟩, fun i hi ⟨_, hi1, he⟩ => ?_⟩
    exact absurd (sf_getD_inj hnd (by omega) (by omega) (M.rev.injective he)) (by omega)
  rw [this]

/-- `ι'` fixes the numbers that are no `rev d_j`, `1 ≤ j < g`. -/
private theorem sf_iota_of_not {k : ℕ} (hk : ∀ j, 0 < j → j + 1 < P.length → k ≠ M.rev (P.getD j 0)) :
    sfIota M P nx k = k := by
  rw [sfIota, dite_eq_right]
  rintro ⟨j, hj0, hj, he⟩
  exact hk j hj0 hj he

/-- `ι'` fixes a number, or it is some `rev d_j`, `1 ≤ j < g`, sent to `δ_{j-1}`. -/
private theorem sf_iota_cases (k : ℕ) : sfIota M P nx k = k ∨
    ∃ j, 0 < j ∧ j + 1 < P.length ∧ k = M.rev (P.getD j 0) ∧ sfIota M P nx k = nx + 4 * (j - 1) + 3 := by
  by_cases hex : ∃ j, 0 < j ∧ j + 1 < P.length ∧ k = M.rev (P.getD j 0)
  · right
    obtain ⟨h0, h1, h2⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex, h0, h1, h2, by rw [sfIota, dite_eq_left hex]⟩
  · left
    rw [sfIota, dite_eq_right hex]

/-- A value of `ι'` below the free numbers is a fixed point of `ι'`. -/
private theorem sf_iota_eq_of_lt {k : ℕ} (hk : sfIota M P nx k < nx) :
    sfIota M P nx k = k := by
  rcases sf_iota_cases (M := M) (P := P) (nx := nx) k with h' | ⟨j, -, -, -, h'⟩
  · exact h'
  · omega

/-- `ι'` is injective on the darts. -/
private theorem sf_iota_inj (h : LadderHyp M P nx) {a b : ℕ} (ha : a ∈ M.darts)
    (hb : b ∈ M.darts) (hab : sfIota M P nx a = sfIota M P nx b) : a = b := by
  have ha' := sf_lt_of_mem h ha
  have hb' := sf_lt_of_mem h hb
  rcases sf_iota_cases (M := M) (P := P) (nx := nx) a with h1 | ⟨i, hi0, hi, rfl, h1⟩ <;>
    rcases sf_iota_cases (M := M) (P := P) (nx := nx) b with h2 | ⟨j, hj0, hj, rfl, h2⟩
  · rwa [h1, h2] at hab
  · omega
  · omega
  · have : i = j := by omega
    rw [this]

/-- `ladY j` is the dart before `rev d_j` in the rotation. -/
private theorem sf_ladY_eq_iff {j k : ℕ} : ladY M P j = k ↔ M.rot k = M.rev (P.getD j 0) := by
  rw [ladY, Equiv.symm_apply_eq, eq_comm]

/-- `ladY j` is at the vertex of `rev d_j`. -/
private theorem sf_sameVertex_ladY (j : ℕ) : M.SameVertex (ladY M P j) (M.rev (P.getD j 0)) := by
  have : M.rot (ladY M P j) = M.rev (P.getD j 0) := sf_ladY_eq_iff.1 rfl
  rw [← this]
  exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- `ladNext j` is `ι'` of the dart after `d_{j+1}`, unless that dart is `rev d₀`. -/
private theorem sf_ladNext (h : LadderHyp M P nx) (hnd : P.Nodup) {j : ℕ} (hj : j + 1 < P.length)
    (hrot : M.rot (P.getD (j + 1) 0) ≠ M.rev (P.getD 0 0)) :
    ladNext M P nx j = sfIota M P nx (M.rot (P.getD (j + 1) 0)) := by
  unfold ladNext
  split_ifs with hy hj0
  · refine (sf_iota_of_not fun i hi0 hi he => hy ?_).symm
    have hsv : M.SameVertex (P.getD (j + 1) 0) (P.getD (i + 1) 0) :=
      (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)).trans (he ▸ h.step i hi)
    have hij := sf_eq_of_sameVertex h (by omega) (by omega) hj hi hsv
    obtain rfl : i = j := by omega
    exact sf_ladY_eq_iff.2 he
  · push Not at hy
    subst hj0
    exact absurd (sf_ladY_eq_iff.1 hy) hrot
  · push Not at hy
    rw [sf_ladY_eq_iff.1 hy, sf_iota_rev hnd (by omega) (by omega)]

/-- The face permutation after the ladder at `ι' a`, for a dart `a` other than `rev d_g` whose face successor is not
`rev d₀`: `face (ι' a) = ι' (face a)`. -/
private theorem sf_face_iota (h : LadderHyp M P nx) (hnd : P.Nodup) {a : ℕ} (ha : a ∈ M.darts)
    (hq : a ≠ M.rev (P.getD (P.length - 1) 0)) (hp : M.face a ≠ M.rev (P.getD 0 0)) :
    (ladder M P nx).face (sfIota M P nx a) = sfIota M P nx (M.face a) := by
  rcases sf_iota_cases (M := M) (P := P) (nx := nx) a with hfix | ⟨j, hj0, hj, rfl, hval⟩
  · have ha' := sf_lt_of_mem h ha
    have hra' := sf_lt_of_mem h (sf_rev_mem_darts_iff.2 ha)
    rw [hfix, sf_face_apply, ladder_rev_of_lt h ha']
    by_cases hA : ∃ j, j + 1 < P.length ∧ M.rev a = P.getD (j + 1) 0
    · exfalso
      obtain ⟨j, hj, he⟩ := hA
      have ha2 : a = M.rev (P.getD (j + 1) 0) := by rw [← he, M.rev_rev]
      by_cases hj2 : j + 2 < P.length
      · have := sf_iota_rev (M := M) (nx := nx) hnd (j := j + 1) (by omega) (by omega)
        rw [← ha2, hfix] at this
        omega
      · exact hq (by rw [ha2]; congr 2; omega)
    push Not at hA
    by_cases hB : ∃ j, j + 1 < P.length ∧ M.rev a = ladY M P j
    · obtain ⟨j, hj, he⟩ := hB
      have hfa : M.face a = M.rev (P.getD j 0) := by rw [sf_face_apply, he]; exact sf_ladY_eq_iff.1 rfl
      rw [he, ladder_rot_y h hj (by rw [← he]; exact hA j hj)]
      split_ifs with hj0
      · subst hj0
        exact absurd hfa hp
      · rw [hfa, sf_iota_rev hnd (by omega) hj]
    push Not at hB
    rw [ladder_rot_of_lt h hra' fun j hj => ⟨hA j hj, hB j hj⟩, ← sf_face_apply]
    refine (sf_iota_of_not fun i hi0 hi he => hB i hi ?_).symm
    exact (sf_ladY_eq_iff.2 he).symm
  · rw [hval]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [show i + 1 - 1 = i by omega, sf_face_apply, ladder_rev_delta h (by omega), ladder_rot_gamma h (by omega),
      sf_face_apply, M.rev_rev]
    rw [sf_face_apply, M.rev_rev] at hp
    exact sf_ladNext h hnd (by omega) hp

/-- The face permutation after the ladder at `ι'` of the dart before `rev d₀` on its face: `β₀`. -/
private theorem sf_face_iota_pre (h : LadderHyp M P nx) (hnd : P.Nodup) {a : ℕ}
    (hp : M.face a = M.rev (P.getD 0 0)) (hq : a ≠ M.rev (P.getD (P.length - 1) 0)) :
    (ladder M P nx).face (sfIota M P nx a) = nx + 1 := by
  have hy : M.rev a = ladY M P 0 := (sf_ladY_eq_iff.2 hp).symm
  have hya : ladY M P 0 ∈ M.darts := by
    rw [← M.rot_mem_darts_iff, sf_ladY_eq_iff.1 rfl]
    exact sf_rev_getD_mem h (by have := h.two_le; omega)
  have ha : a ∈ M.darts := by rw [← sf_rev_mem_darts_iff, hy]; exact hya
  have ha' := sf_lt_of_mem h ha
  have h2 := h.two_le
  by_cases hy1 : ladY M P 0 = P.getD 1 0
  · have ha1 : a = M.rev (P.getD 1 0) := by rw [← hy1, ← hy, M.rev_rev]
    by_cases h3 : 2 < P.length
    · rw [ha1, sf_iota_rev hnd (by omega) (by omega), sf_face_apply]
      have e1 := ladder_rev_delta h (j := 0) (by omega)
      have e2 := ladder_rot_gamma h (j := 0) (by omega)
      simp only [mul_zero, add_zero] at e1 e2
      rw [show nx + 4 * (1 - 1) + 3 = nx + 3 by omega, e1, e2, ladNext, ite_eq_right (by simpa using hy1),
        ite_eq_left rfl]
    · exact absurd ha1 (by rw [show P.length - 1 = 1 by omega] at hq; exact hq)
  · have hfix : sfIota M P nx a = a := by
      refine sf_iota_of_not fun i hi0 hi he => hy1 ?_
      have hd : M.rev a = P.getD i 0 := by rw [he, M.rev_rev]
      have hsv : M.SameVertex (P.getD i 0) (P.getD 1 0) := by
        rw [← hd, hy]
        exact (sf_sameVertex_ladY 0).trans (h.step 0 (by omega))
      have := sf_eq_of_sameVertex h hi0 one_pos (by omega) (by omega) hsv
      subst this
      rw [← hy, hd]
    rw [hfix, sf_face_apply, ladder_rev_of_lt h ha', hy, ladder_rot_y h (by omega) hy1, ite_eq_left rfl]

/-- `face (rev d_g) = α_{g-1}` after the ladder. -/
private theorem sf_face_q (h : LadderHyp M P nx) :
    (ladder M P nx).face (M.rev (P.getD (P.length - 1) 0)) = nx + 4 * (P.length - 2) := by
  have h2 := h.two_le
  rw [sf_face_apply, ladder_rev_of_lt h (sf_lt_of_mem h (sf_rev_getD_mem h (by omega))), M.rev_rev]
  have := ladder_rot_path h (j := P.length - 2) (by omega)
  rwa [show P.length - 2 + 1 = P.length - 1 by omega] at this

/-- `face α_{g-1} = ι' (face (rev d_g))` after the ladder, unless `face (rev d_g) = rev d₀`. -/
private theorem sf_face_alpha_last (h : LadderHyp M P nx) (hnd : P.Nodup)
    (hrot : M.face (M.rev (P.getD (P.length - 1) 0)) ≠ M.rev (P.getD 0 0)) :
    (ladder M P nx).face (nx + 4 * (P.length - 2)) =
      sfIota M P nx (M.face (M.rev (P.getD (P.length - 1) 0))) := by
  have h2 := h.two_le
  rw [sf_face_apply, ladder_rev_alpha h (by omega), ladder_rot_beta h (by omega), ite_eq_right (by omega)]
  rw [sf_face_apply, M.rev_rev] at hrot ⊢
  have := sf_ladNext h hnd (j := P.length - 2) (by omega)
  rw [show P.length - 2 + 1 = P.length - 1 by omega] at this
  exact this hrot

/-- `face β₀ = rev d₀` after the ladder. -/
private theorem sf_face_beta_zero (h : LadderHyp M P nx) :
    (ladder M P nx).face (nx + 1) = M.rev (P.getD 0 0) := by
  have h2 := h.two_le
  have e1 := ladder_rev_beta h (j := 0) (by omega)
  have e2 := ladder_rot_alpha h (j := 0) (by omega)
  simp only [mul_zero, add_zero] at e1 e2
  rw [sf_face_apply, e1, e2]

/-- The parallelogram `rev d_{j+1}, α_j, γ_j, β_{j+1}` after the ladder. -/
private theorem sf_face_quad (h : LadderHyp M P nx) {j : ℕ} (hj : j + 2 < P.length) :
    (ladder M P nx).face (M.rev (P.getD (j + 1) 0)) = nx + 4 * j ∧
      (ladder M P nx).face (nx + 4 * j) = nx + 4 * j + 2 ∧
      (ladder M P nx).face (nx + 4 * j + 2) = nx + 4 * (j + 1) + 1 ∧
      (ladder M P nx).face (nx + 4 * (j + 1) + 1) = M.rev (P.getD (j + 1) 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sf_face_apply, ladder_rev_of_lt h (sf_lt_of_mem h (sf_rev_getD_mem h (by omega))), M.rev_rev,
      ladder_rot_path h (by omega)]
  · rw [sf_face_apply, ladder_rev_alpha h (by omega), ladder_rot_beta h (by omega), ite_eq_left hj]
  · rw [sf_face_apply, ladder_rev_gamma h hj, ladder_rot_delta h hj]
  · rw [sf_face_apply, ladder_rev_beta h (by omega), ladder_rot_alpha h (by omega)]

/-- A point strictly between `u` and `v` on the cycle of `u` is at the vertex of `u`, and is a dart when `u` is. -/
private theorem sf_of_mem_between {u v x : ℕ} (hx : x ∈ M.rot.between u v) :
    M.SameVertex u x ∧ (u ∈ M.darts → x ∈ M.darts) := by
  obtain ⟨m, -, -, rfl⟩ := hx
  exact ⟨Equiv.Perm.sameCycle_pow_apply _ _ _,
    fun hu => (sf_pow_mem_darts_iff (fun k => M.rot_mem_darts_iff) m).2 hu⟩

/-- `ι'` sends the darts before the ladder to darts after it. -/
private theorem sf_iota_mem_darts (h : LadderHyp M P nx) {a : ℕ} (ha : a ∈ M.darts) :
    sfIota M P nx a ∈ (ladder M P nx).darts := by
  rw [ladder_darts h]
  rcases sf_iota_cases (M := M) (P := P) (nx := nx) a with h1 | ⟨j, hj0, hj, -, h1⟩
  · rw [h1]
    exact Or.inl ha
  · right
    rw [h1]
    refine ⟨by omega, by omega, Or.inr ?_⟩
    omega

/-- An old dart whose image under `ι'` is at `u_{j+1}` or at `u'_{j+1}` after the ladder was at `u_{j+1}`. -/
private theorem sf_sameVertex_of_mem_lad (h : LadderHyp M P nx) {x j : ℕ} (hx : x ∈ M.darts)
    (hj : j + 1 < P.length) (hmem : sfIota M P nx x ∈ ladA M P nx j ∨ sfIota M P nx x ∈ ladB M P nx j) :
    M.SameVertex x (P.getD (j + 1) 0) := by
  have hx' := sf_lt_of_mem h hx
  have hstep := h.step j hj
  rcases sf_iota_cases (M := M) (P := P) (nx := nx) x with h1 | ⟨i, hi0, hi, rfl, h1⟩
  · rw [h1] at hmem
    simp only [ladA, ladB, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmem
    rcases hmem with ((rfl | rfl | rfl) | hb) | (((hb | rfl) | ⟨-, rfl⟩) | ⟨-, rfl⟩)
    · exact hstep
    · exact Equiv.Perm.SameCycle.refl _ _
    · omega
    · exact (sf_of_mem_between hb).1.symm.trans hstep
    · exact (sf_of_mem_between hb).1.symm
    all_goals omega
  · rw [h1] at hmem
    simp only [ladA, ladB, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmem
    rcases hmem with ((he | he | he) | hb) | (((hb | he) | ⟨hj0, he⟩) | ⟨-, he⟩)
    · have := sf_lt_of_mem h (sf_rev_getD_mem h (j := j) (by omega)); omega
    · have := sf_lt_of_mem h (sf_getD_mem h hj); omega
    · omega
    · have := sf_lt_of_mem h ((sf_of_mem_between hb).2 (sf_rev_getD_mem h (by omega))); omega
    · have := sf_lt_of_mem h ((sf_of_mem_between hb).2 (sf_getD_mem h hj)); omega
    · omega
    · obtain rfl : i = j := by omega
      exact hstep
    · omega

/-- **The vertex projection**: two old darts whose images under `ι'` are at one vertex after the ladder were at one
vertex. -/
private theorem sf_sameVertex_of_iota (h : LadderHyp M P nx) {a b : ℕ} (ha : a ∈ M.darts) (hb : b ∈ M.darts)
    (hab : (ladder M P nx).SameVertex (sfIota M P nx a) (sfIota M P nx b)) : M.SameVertex a b := by
  rw [sameVertex_ladder_iff h (sf_iota_mem_darts h ha) (sf_iota_mem_darts h hb)] at hab
  rcases hab with ⟨hlt, -, hsv⟩ | ⟨j, hj, hA, hB⟩ | ⟨j, hj, hA, hB⟩
  · rw [sf_iota_eq_of_lt hlt] at hsv
    rcases sf_iota_cases (M := M) (P := P) (nx := nx) b with h1 | ⟨i, -, -, -, h1⟩
    · rwa [h1] at hsv
    · rw [h1] at hsv
      have := sf_eq_of_sameVertex_of_not_mem (h.free _ (by omega)) hsv
      have := sf_lt_of_mem h ha
      omega
  · exact (sf_sameVertex_of_mem_lad h ha hj (Or.inl hA)).trans
      (sf_sameVertex_of_mem_lad h hb hj (Or.inl hB)).symm
  · exact (sf_sameVertex_of_mem_lad h ha hj (Or.inr hA)).trans
      (sf_sameVertex_of_mem_lad h hb hj (Or.inr hB)).symm

/-- The opposite vertices of the parallelogram `rev d_{j+1}, α_j, γ_j, β_{j+1}` are distinct. -/
private theorem sf_not_sameVertex_quad (h : LadderHyp M P nx)
    (hloop : ∀ k ∈ M.darts, ¬ M.SameVertex k (M.rev k)) {j : ℕ} (hj : j + 2 < P.length) :
    ¬ (ladder M P nx).SameVertex (M.rev (P.getD (j + 1) 0)) (nx + 4 * j + 2) ∧
      ¬ (ladder M P nx).SameVertex (nx + 4 * j) (nx + 4 * (j + 1) + 1) := by
  have hr := sf_rev_getD_mem h (j := j + 1) (by omega)
  have hr' := sf_lt_of_mem h hr
  have hnew : ∀ k, nx ≤ k → k < nx + 4 * (P.length - 1) → ((k - nx) % 4 < 2 ∨ (k - nx) / 4 + 2 < P.length) →
      k ∈ (ladder M P nx).darts := fun k h1 h2 h3 => by
    rw [ladder_darts h]; exact Or.inr ⟨h1, h2, h3⟩
  have hbet : ∀ {u v x : ℕ}, u ∈ M.darts → x ∈ M.rot.between u v → x < nx := fun hu hx =>
    sf_lt_of_mem h ((sf_of_mem_between hx).2 hu)
  constructor
  · rw [sameVertex_ladder_iff h (by rw [ladder_darts h]; exact Or.inl hr) (hnew _ (by omega) (by omega)
      (Or.inr (by omega)))]
    rintro (⟨-, -, hsv⟩ | ⟨i, hi, hA, hB⟩ | ⟨i, hi, hA, hB⟩)
    · have := sf_eq_of_sameVertex_of_not_mem (h.free _ (by omega)) hsv
      omega
    · simp only [ladA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with (he | he | he) | hb
      · have := sf_lt_of_mem h (sf_rev_getD_mem h (j := i) (by omega)); omega
      · have := sf_lt_of_mem h (sf_getD_mem h hi); omega
      · omega
      · have := hbet (sf_rev_getD_mem h (by omega)) hb; omega
    · simp only [ladB, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hA hB
      rcases hB with ((hb | he) | ⟨-, he⟩) | ⟨-, he⟩
      · have := hbet (sf_getD_mem h hi) hb; omega
      · omega
      · omega
      obtain rfl : i = j := by omega
      rcases hA with ((hb | he) | ⟨-, he⟩) | ⟨-, he⟩
      · exact hloop (P.getD (i + 1) 0) (sf_getD_mem h (by omega)) (sf_of_mem_between hb).1
      all_goals omega
  · rw [sameVertex_ladder_iff h (hnew _ (by omega) (by omega) (Or.inl (by omega)))
      (hnew _ (by omega) (by omega) (Or.inl (by omega)))]
    rintro (⟨hlt, -, -⟩ | ⟨i, hi, hA, hB⟩ | ⟨i, hi, hA, hB⟩)
    · omega
    · simp only [ladA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with (he | he | he) | hb
      · have := sf_lt_of_mem h (sf_rev_getD_mem h (j := i) (by omega)); omega
      · have := sf_lt_of_mem h (sf_getD_mem h hi); omega
      · omega
      · have := hbet (sf_rev_getD_mem h (by omega)) hb; omega
    · simp only [ladB, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hA
      rcases hA with ((hb | he) | ⟨-, he⟩) | ⟨-, he⟩
      · have := hbet (sf_getD_mem h hi) hb; omega
      all_goals omega

/-- `ι' b` is the reverse of `ι' a` after the ladder only when `b = rev a` and `ι'` fixes `a`. -/
private theorem sf_iota_eq_rev (h : LadderHyp M P nx) {a b : ℕ} (ha : a ∈ M.darts) (hb : b ∈ M.darts)
    (he : sfIota M P nx b = (ladder M P nx).rev (sfIota M P nx a)) : sfIota M P nx a = a ∧ b = M.rev a := by
  rcases sf_iota_cases (M := M) (P := P) (nx := nx) a with h1 | ⟨j, hj0, hj, rfl, h1⟩
  · rw [h1, ladder_rev_of_lt h (sf_lt_of_mem h ha)] at he
    have hlt := sf_lt_of_mem h (sf_rev_mem_darts_iff.2 ha)
    rw [← he] at hlt
    rw [sf_iota_eq_of_lt hlt] at he
    exact ⟨h1, he⟩
  · exfalso
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [h1, show i + 1 - 1 = i by omega, ladder_rev_delta h (by omega)] at he
    have hb' := sf_lt_of_mem h hb
    rcases sf_iota_cases (M := M) (P := P) (nx := nx) b with h2 | ⟨k, -, -, -, h2⟩ <;> omega

end Ladder

/-! ### Chains of a permutation -/

/-- A chain of a permutation stays on the cycle of its first point. -/
private theorem sf_sameCycle_of_isChain {f : Equiv.Perm ℕ} :
    ∀ {a : ℕ} {l : List ℕ}, (a :: l).IsChain (fun x y => f x = y) → ∀ x ∈ a :: l, f.SameCycle a x
  | a, [], _, x, hx => by rw [List.mem_singleton.1 hx]
  | a, b :: l, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Equiv.Perm.SameCycle.refl _ _
    · have hab : f.SameCycle a b := by
        rw [← h.1]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
      exact hab.trans (sf_sameCycle_of_isChain h.2 x hx)

/-- In a chain of a permutation ending at `z`, the image of each point but `z` is in the chain. -/
private theorem sf_apply_mem_of_isChain {f : Equiv.Perm ℕ} {z : ℕ} :
    ∀ {l : List ℕ}, (l ++ [z]).IsChain (fun x y => f x = y) → ∀ x ∈ l ++ [z], f x ∈ l ++ [z] ∨ x = z
  | [], _, x, hx => Or.inr (List.mem_singleton.1 hx)
  | a :: l, h, x, hx => by
    obtain ⟨b, l', hbl⟩ : ∃ b l', l ++ [z] = b :: l' := List.exists_cons_of_ne_nil (by simp)
    have h' : (a :: b :: l').IsChain (fun x y => f x = y) := by rw [← hbl]; exact h
    rw [List.isChain_cons_cons] at h'
    rw [List.cons_append, hbl] at hx ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl (by rw [h'.1]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · have := sf_apply_mem_of_isChain (l := l) (by rw [hbl]; exact h'.2) x (by rw [hbl]; exact hx)
      rw [hbl] at this
      exact this.imp_left (List.mem_cons_of_mem _)

/-! ### Splits -/

section Splits

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A split is the pair of any of its sides and its complement. -/
private theorem sf_val_eq_of_mem {c : Split X} {A : Finset X} (hA : A ∈ c.val) : c.val = {A, Aᶜ} := by
  obtain ⟨B, -, -, hB⟩ := c.property
  rw [hB] at hA ⊢
  rcases Finset.mem_insert.1 hA with rfl | hA
  · rfl
  · rw [Finset.mem_singleton.1 hA, compl_compl, Finset.pair_comm]

/-- A split separates two taxa when one side holds exactly one of them. -/
private theorem sf_sep_iff {c : Split X} {A : Finset X} (hA : A ∈ c.val) {x y : X} :
    Sep c x y ↔ ¬ (x ∈ A ↔ y ∈ A) := by
  rw [Sep, sf_val_eq_of_mem hA]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Finset.mem_compl]
  tauto

/-- The side `S'(x₁)` avoiding `x₁` is a side of the split. -/
private theorem sf_awaySide_mem (h : 0 < Fintype.card X) (σ : Fin (Fintype.card X) ≃ X) (c : Split X) :
    awaySide σ c ∈ c.val := by
  obtain ⟨B, -, -, hB⟩ := c.property
  have hx0 : External.DressHuson2004.pos σ (σ ⟨0, h⟩) = 0 := by simp [External.DressHuson2004.pos]
  have key : ∀ A, c.val = {A, Aᶜ} → σ ⟨0, h⟩ ∉ A → awaySide σ c = A := by
    intro A hcA hA
    have hne : A ≠ Aᶜ := by
      intro he
      have : σ ⟨0, h⟩ ∈ Aᶜ := Finset.mem_compl.2 hA
      rw [← he] at this
      exact hA this
    have hf : c.val.filter (fun B => ∀ x ∈ B, External.DressHuson2004.pos σ x ≠ 0) = {A} := by
      rw [hcA, Finset.filter_insert, Finset.filter_singleton]
      have h1 : ∀ x ∈ A, External.DressHuson2004.pos σ x ≠ 0 := by
        intro x hx hx0'
        have : x = σ ⟨0, h⟩ := by
          rw [External.DressHuson2004.pos] at hx0'
          rw [← Equiv.apply_symm_apply σ x]
          congr 1
          exact Fin.ext hx0'
        exact hA (this ▸ hx)
      have h2 : ¬ ∀ x ∈ Aᶜ, External.DressHuson2004.pos σ x ≠ 0 :=
        fun h' => h' _ (Finset.mem_compl.2 hA) hx0
      rw [ite_eq_left h1, ite_eq_right h2, Finset.insert_empty]
    rw [awaySide, hf, Finset.sup_singleton, id]
  by_cases hx : σ ⟨0, h⟩ ∈ B
  · have e : c.val = {Bᶜ, Bᶜᶜ} := by rw [hB, compl_compl, Finset.pair_comm]
    rw [key _ e (by simpa using hx), hB]
    simp
  · rw [key _ hB hx, hB]
    simp

/-- A trivial split is compatible with every split. -/
private theorem sf_compatible_of_trivial {t : Split X} (ht : IsTrivialSplit t) (c : Split X) :
    t.Compatible c := by
  obtain ⟨A, hA, hA1⟩ := ht
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hA1
  obtain ⟨B, -, -, hB⟩ := c.property
  by_cases hx : x ∈ B
  · exact ⟨{x}, hA, Bᶜ, by rw [hB]; simp, Finset.disjoint_singleton_left.2 (by simpa using hx)⟩
  · exact ⟨{x}, hA, B, by rw [hB]; simp, Finset.disjoint_singleton_left.2 hx⟩

/-- Compatibility is symmetric. -/
private theorem sf_compatible_comm {c t : Split X} (h : c.Compatible t) : t.Compatible c := by
  obtain ⟨A, hA, B, hB, hAB⟩ := h
  exact ⟨B, hB, A, hA, hAB.symm⟩

/-- A split is compatible with itself. -/
private theorem sf_compatible_self (c : Split X) : c.Compatible c := by
  obtain ⟨A, -, -, hA⟩ := c.property
  exact ⟨A, by rw [hA]; simp, Aᶜ, by rw [hA]; simp, disjoint_compl_right⟩

/-- The position after `i`, modulo `n`. -/
private theorem sf_val_finRotate {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = (i + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simp
  · rw [Nat.mod_eq_of_lt (by have := Fin.val_lt_last h; omega)]

end Splits

/-! ### The step: the state after the ladder -/

section Step

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)}
  {st : State X} {s : Split X} {seg : ℕ → List ℕ}

/-- The new pieces of the outer face: the old ones under `ι'`, with `α_{g-1}` first in the piece from position `q`
and `β₀` last in the piece from position `p - 1`. -/
private def sfSeg (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) (seg : ℕ → List ℕ) (i : ℕ) :
    List ℕ :=
  (if i = lastPos σ s then [st.next + 4 * ((pathDarts σ st s).length - 2)] else []) ++
    (seg i).map (sfIota st.map (pathDarts σ st s) st.next) ++
    (if i + 1 = firstPos σ s then [st.next + 1] else [])

/-- The map after the step is the ladder along the path. -/
private theorem sf_step_map : (step σ st s).map = ladder st.map (pathDarts σ st s) st.next := rfl

/-- The step keeps the labelled darts. -/
private theorem sf_step_leafAt (i : ℕ) : leafAt σ (step σ st s) i = leafAt σ st i := rfl

/-- The colours after the step. -/
private theorem sf_step_color (k : ℕ) : (step σ st s).color k =
    if st.next ≤ k ∧ k < st.next + 4 * ((pathDarts σ st s).length - 1) then
      (if (k - st.next) % 4 < 2 then some s else st.color ((pathDarts σ st s).getD ((k - st.next) / 4 + 1) 0))
    else st.color k := rfl

/-- The labelled dart at a position. -/
private theorem sf_leafAt_of_lt {i : ℕ} (h : i < Fintype.card X) : leafAt σ st i = st.leaf (σ ⟨i, h⟩) :=
  dite_eq_left h

/-- The labelled darts are darts. -/
private theorem sf_leafAt_mem (hI : Inv σ T st) {i : ℕ} (h : i < Fintype.card X) : leafAt σ st i ∈ st.map.darts := by
  rw [sf_leafAt_of_lt h]
  exact hI.leaf_mem _

/-- The labelled darts are alone at their vertices. -/
private theorem sf_leafAt_rot (hI : Inv σ T st) {i : ℕ} (h : i < Fintype.card X) :
    st.map.rot (leafAt σ st i) = leafAt σ st i := by
  rw [sf_leafAt_of_lt h]
  exact hI.leaf_rot _

/-! #### The path -/

/-- The darts of the path are distinct, their colours being distinct. -/
private theorem sf_nodup (hPF : PathFacts σ T st s seg) : (pathDarts σ st s).Nodup :=
  List.Nodup.of_map _ hPF.color_nodup

/-- `d₀` is the dart of `f_p` leaving `λ(x_p)`. -/
private theorem sf_d0 (hPF : PathFacts σ T st s seg) : (pathDarts σ st s).getD 0 0 = leafAt σ st (firstPos σ s) := by
  rw [hPF.eq]
  rfl

/-- `rev d_g` is the dart of `f_q` leaving `λ(x_q)`. -/
private theorem sf_rev_dg (hPF : PathFacts σ T st s seg) :
    st.map.rev ((pathDarts σ st s).getD ((pathDarts σ st s).length - 1) 0) = leafAt σ st (lastPos σ s) := by
  rw [hPF.eq]
  simp [List.getD_eq_getElem?_getD, st.map.rev_rev]

/-! #### The old outer face -/

/-- The darts of the outer face are those of its pieces. -/
private theorem sf_mem_outerList {st' : State X} {seg' : ℕ → List ℕ} {x : ℕ} :
    x ∈ outerList σ st' seg' ↔ ∃ i < Fintype.card X, x ∈ outerPiece σ st' seg' i := by
  simp [outerList, List.mem_flatMap]

/-- A piece of the outer face ends with the dart of `f` arriving at the next labelled vertex. -/
private theorem sf_piece_eq_append (i : ℕ) : outerPiece σ st seg i =
    (leafAt σ st i :: seg i) ++ [st.map.rev (leafAt σ st ((i + 1) % Fintype.card X))] := rfl

/-- The darts of a piece of the outer face are distinct. -/
private theorem sf_piece_nodup (hseg : OuterFace σ T st seg) {i : ℕ} (hi : i < Fintype.card X) :
    (outerPiece σ st seg i).Nodup :=
  (List.nodup_flatMap.1 hseg.nodup).1 i (List.mem_range.2 hi)

/-- Two pieces of the outer face share no dart. -/
private theorem sf_piece_eq (hseg : OuterFace σ T st seg) {i j x : ℕ} (hi : i < Fintype.card X)
    (hj : j < Fintype.card X) (hxi : x ∈ outerPiece σ st seg i) (hxj : x ∈ outerPiece σ st seg j) : i = j := by
  by_contra hne
  have hpw := (List.nodup_flatMap.1 hseg.nodup).2
  have : Std.Symm (Function.onFun List.Disjoint (outerPiece σ st seg)) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact hpw.forall (List.mem_range.2 hi) (List.mem_range.2 hj) hne hxi hxj

/-- A piece of the outer face lies on the face of its first dart. -/
private theorem sf_sameFace_of_mem_piece (hseg : OuterFace σ T st seg) {i x : ℕ} (hi : i < Fintype.card X)
    (hx : x ∈ outerPiece σ st seg i) : st.map.SameFace (leafAt σ st i) x :=
  sf_sameCycle_of_isChain (hseg.chain i hi) x hx

/-- The darts of the outer face are darts. -/
private theorem sf_mem_darts_of_mem (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {x : ℕ}
    (hx : x ∈ outerList σ st seg) : x ∈ st.map.darts := by
  obtain ⟨i, hi, hx⟩ := sf_mem_outerList.1 hx
  obtain ⟨m, rfl⟩ := sf_sameFace_of_mem_piece hseg hi hx
  exact (sf_zpow_mem_darts_iff (fun k => sf_face_mem_darts_iff) m).2 (sf_leafAt_mem hI hi)

/-- The darts of a piece are on the outer face. -/
private theorem sf_mem_piece_of_lt {i : ℕ} (hi : i < Fintype.card X) {x : ℕ} (hx : x ∈ outerPiece σ st seg i) :
    x ∈ outerList σ st seg :=
  sf_mem_outerList.2 ⟨i, hi, hx⟩

/-- The darts of the outer face are closed under the face permutation. -/
private theorem sf_face_mem (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {x : ℕ}
    (hx : x ∈ outerList σ st seg) : st.map.face x ∈ outerList σ st seg := by
  obtain ⟨i, hi, hx⟩ := sf_mem_outerList.1 hx
  have hch := hseg.chain i hi
  rw [sf_piece_eq_append] at hch hx
  rcases sf_apply_mem_of_isChain hch x hx with h | rfl
  · exact sf_mem_outerList.2 ⟨i, hi, by rw [sf_piece_eq_append]; exact h⟩
  · have hj : (i + 1) % Fintype.card X < Fintype.card X := Nat.mod_lt _ (by omega)
    rw [sf_face_apply, st.map.rev_rev, sf_leafAt_rot hI hj]
    exact sf_mem_outerList.2 ⟨_, hj, List.mem_cons_self ..⟩

/-- The darts of the outer face are closed under the powers of the face permutation. -/
private theorem sf_pow_face_mem (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {x : ℕ}
    (hx : x ∈ outerList σ st seg) (m : ℕ) : (st.map.face ^ m) x ∈ outerList σ st seg := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact sf_face_mem hI hseg ih

/-- The face of `λ(x₁)` is the outer face: a dart off the list of the outer face is not on it. -/
private theorem sf_not_sameFace (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hn : 0 < Fintype.card X)
    {a : ℕ} (ha : a ∉ outerList σ st seg) : ¬ st.map.SameFace (leafAt σ st 0) a := by
  intro hsf
  have h0 : leafAt σ st 0 ∈ outerList σ st seg := sf_mem_outerList.2 ⟨0, hn, List.mem_cons_self ..⟩
  obtain ⟨m, rfl⟩ := sf_exists_pow_of_sameCycle (N := st.next)
    (fun m => hI.lt_next _ (sf_mem_darts_of_mem hI hseg (sf_pow_face_mem hI hseg h0 m))) hsf
  exact ha (sf_pow_face_mem hI hseg h0 m)

/-! #### `ι'` on the labelled darts, the reversal and the colours after the step -/

/-- `ι'` fixes the labelled darts. -/
private theorem sf_iota_leafAt (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {i : ℕ}
    (hi : i < Fintype.card X) : sfIota st.map (pathDarts σ st s) st.next (leafAt σ st i) = leafAt σ st i :=
  sf_iota_of_not fun _ _ hj => sf_ne_rev_getD_of_rot hPF.ladder (sf_leafAt_rot hI hi) hj

/-- `ι'` fixes the reverses of the labelled darts. -/
private theorem sf_iota_rev_leafAt (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {i : ℕ}
    (hi : i < Fintype.card X) :
    sfIota st.map (pathDarts σ st s) st.next (st.map.rev (leafAt σ st i)) = st.map.rev (leafAt σ st i) :=
  sf_iota_of_not fun _ hj0 hj he =>
    sf_ne_getD_of_rot hPF.ladder (sf_leafAt_rot hI hi) hj0 (by omega) (st.map.rev.injective he)

/-- The labelled darts stay alone at their vertices after the step. -/
private theorem sf_rot_step_leafAt (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {i : ℕ}
    (hi : i < Fintype.card X) : (step σ st s).map.rot (leafAt σ st i) = leafAt σ st i := by
  rw [sf_step_map, ladder_rot_of_lt hPF.ladder (hI.lt_next _ (sf_leafAt_mem hI hi)) fun j hj =>
    ⟨sf_ne_getD_of_rot hPF.ladder (sf_leafAt_rot hI hi) (by omega) hj,
      sf_ne_ladY_of_rot hPF.ladder (sf_leafAt_rot hI hi) hj⟩, sf_leafAt_rot hI hi]

/-- The step keeps the reversal of the old darts. -/
private theorem sf_rev_step_of_lt (hPF : PathFacts σ T st s seg) {k : ℕ} (hk : k < st.next) :
    (step σ st s).map.rev k = st.map.rev k := by
  rw [sf_step_map]
  exact ladder_rev_of_lt hPF.ladder hk

/-- The step keeps the reverses of the labelled darts. -/
private theorem sf_rev_step_leafAt (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {i : ℕ}
    (hi : i < Fintype.card X) : (step σ st s).map.rev (leafAt σ st i) = st.map.rev (leafAt σ st i) :=
  sf_rev_step_of_lt hPF (hI.lt_next _ (sf_leafAt_mem hI hi))

/-- The step keeps the colours of the old darts. -/
private theorem sf_color_step_lt {k : ℕ} (hk : k < st.next) : (step σ st s).color k = st.color k := by
  rw [sf_step_color, ite_eq_right (by omega)]

/-- The rungs `f_{j+1}` have the colour `s`. -/
private theorem sf_color_step_new {k : ℕ} (h1 : st.next ≤ k)
    (h2 : k < st.next + 4 * ((pathDarts σ st s).length - 1)) (h3 : (k - st.next) % 4 < 2) :
    (step σ st s).color k = some s := by
  rw [sf_step_color, ite_eq_left ⟨h1, h2⟩, ite_eq_left h3]

/-- The copy `e'_{j+1}` has the colour of `e_{j+1}`. -/
private theorem sf_color_step_copy {k : ℕ} (h1 : st.next ≤ k)
    (h2 : k < st.next + 4 * ((pathDarts σ st s).length - 1)) (h3 : 2 ≤ (k - st.next) % 4) :
    (step σ st s).color k = st.color ((pathDarts σ st s).getD ((k - st.next) / 4 + 1) 0) := by
  rw [sf_step_color, ite_eq_left ⟨h1, h2⟩, ite_eq_right (by omega)]

/-- `ι'` keeps the colours of the darts. -/
private theorem sf_color_step_iota (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {a : ℕ}
    (ha : a ∈ st.map.darts) : (step σ st s).color (sfIota st.map (pathDarts σ st s) st.next a) = st.color a := by
  rcases sf_iota_cases (M := st.map) (P := pathDarts σ st s) (nx := st.next) a with h1 | ⟨j, hj0, hj, rfl, h1⟩
  · rw [h1, sf_color_step_lt (hI.lt_next a ha)]
  · rw [h1, sf_color_step_copy (by omega) (by omega) (by omega),
      hI.color_rev _ (sf_getD_mem hPF.ladder (by omega))]
    congr 2
    omega

/-- `ι'` of a dart is an old dart or a dart `δ`, of residue `3` modulo `4` past the counter. -/
private theorem sf_iota_lt_or (hI : Inv σ T st) {a : ℕ} (ha : a ∈ st.map.darts) :
    sfIota st.map (pathDarts σ st s) st.next a < st.next ∨
      (st.next ≤ sfIota st.map (pathDarts σ st s) st.next a ∧
        (sfIota st.map (pathDarts σ st s) st.next a - st.next) % 4 = 3) := by
  rcases sf_iota_cases (M := st.map) (P := pathDarts σ st s) (nx := st.next) a with h1 | ⟨j, -, -, -, h1⟩
  · rw [h1]; exact Or.inl (hI.lt_next a ha)
  · rw [h1]; right; omega

/-! #### The new pieces -/

/-- A new piece other than those from positions `q` and `p - 1` is the old one under `ι'`. -/
private theorem sf_piece'_gen (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {i : ℕ}
    (hi : i < Fintype.card X) (hq : i ≠ lastPos σ s) (hp : i + 1 ≠ firstPos σ s) :
    outerPiece σ (step σ st s) (sfSeg σ st s seg) i =
      (outerPiece σ st seg i).map (sfIota st.map (pathDarts σ st s) st.next) := by
  have hj : (i + 1) % Fintype.card X < Fintype.card X := Nat.mod_lt _ (by omega)
  simp only [outerPiece, sfSeg, ite_eq_right hq, ite_eq_right hp, List.nil_append, List.append_nil, List.map_cons,
    List.map_append, List.map_nil, sf_step_leafAt, sf_iota_leafAt hI hPF hi, sf_iota_rev_leafAt hI hPF hj,
    sf_rev_step_leafAt hI hPF hj]

/-- The new piece from position `q`: `α_{g-1}` after `λ(x_q)`. -/
private theorem sf_piece'_q (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) :
    outerPiece σ (step σ st s) (sfSeg σ st s seg) (lastPos σ s) =
      leafAt σ st (lastPos σ s) :: (st.next + 4 * ((pathDarts σ st s).length - 2)) ::
        (seg (lastPos σ s) ++ [st.map.rev (leafAt σ st ((lastPos σ s + 1) % Fintype.card X))]).map
          (sfIota st.map (pathDarts σ st s) st.next) := by
  have hb := hPF.bounds
  have hj : (lastPos σ s + 1) % Fintype.card X < Fintype.card X := Nat.mod_lt _ (by omega)
  simp only [outerPiece, sfSeg, ↓reduceIte, ite_eq_right (show lastPos σ s + 1 ≠ firstPos σ s by omega),
    List.append_nil, List.nil_append, List.map_append, List.map_cons, List.map_nil, sf_step_leafAt,
    sf_iota_rev_leafAt hI hPF hj, sf_rev_step_leafAt hI hPF hj, List.cons_append]

/-- The new piece from position `p - 1`: `β₀` before `λ(x_p)`. -/
private theorem sf_piece'_p (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {i : ℕ}
    (hp : i + 1 = firstPos σ s) :
    outerPiece σ (step σ st s) (sfSeg σ st s seg) i =
      (leafAt σ st i :: seg i).map (sfIota st.map (pathDarts σ st s) st.next) ++
        [st.next + 1, st.map.rev (leafAt σ st (firstPos σ s))] := by
  have hb := hPF.bounds
  have hi : i < Fintype.card X := by omega
  have hmod : (i + 1) % Fintype.card X = firstPos σ s := by rw [hp, Nat.mod_eq_of_lt (by omega)]
  have hj : firstPos σ s < Fintype.card X := by omega
  simp only [outerPiece, sfSeg, ite_eq_right (show i ≠ lastPos σ s by omega), ite_eq_left hp, List.nil_append,
    List.map_cons, sf_step_leafAt, hmod, sf_rev_step_leafAt hI hPF hj, sf_iota_leafAt hI hPF hi,
    List.append_assoc, List.cons_append]

/-- The darts of a new piece: the old ones under `ι'`, and `α_{g-1}` or `β₀`. -/
private theorem sf_mem_piece' (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {i : ℕ}
    (hi : i < Fintype.card X) {x : ℕ} :
    x ∈ outerPiece σ (step σ st s) (sfSeg σ st s seg) i ↔
      (∃ a ∈ outerPiece σ st seg i, sfIota st.map (pathDarts σ st s) st.next a = x) ∨
        (i = lastPos σ s ∧ x = st.next + 4 * ((pathDarts σ st s).length - 2)) ∨
        (i + 1 = firstPos σ s ∧ x = st.next + 1) := by
  have hb := hPF.bounds
  by_cases hq : i = lastPos σ s
  · subst hq
    rw [sf_piece'_q hI hPF]
    have hfix := sf_iota_leafAt hI hPF hi
    rw [show outerPiece σ st seg (lastPos σ s) = leafAt σ st (lastPos σ s) :: (seg (lastPos σ s) ++
      [st.map.rev (leafAt σ st ((lastPos σ s + 1) % Fintype.card X))]) from rfl]
    simp only [List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | rfl | ⟨a, ha, rfl⟩)
      · exact Or.inl ⟨_, Or.inl rfl, hfix⟩
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · exact Or.inl ⟨a, Or.inr ha, rfl⟩
    · rintro (⟨a, rfl | ha, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩)
      · exact Or.inl hfix
      · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · omega
  by_cases hp : i + 1 = firstPos σ s
  · rw [sf_piece'_p hI hPF hp]
    have hj : firstPos σ s < Fintype.card X := by omega
    have hmod : (i + 1) % Fintype.card X = firstPos σ s := by rw [hp, Nat.mod_eq_of_lt (by omega)]
    rw [sf_piece_eq_append, hmod]
    have hfix := sf_iota_rev_leafAt hI hPF hj
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨a, ha, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨a, Or.inl ha, rfl⟩
      · exact Or.inr (Or.inr ⟨hp, rfl⟩)
      · exact Or.inl ⟨_, Or.inr rfl, hfix⟩
    · rintro (⟨a, ha | rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl⟩)
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr (Or.inr hfix)
      · exact absurd h hq
      · exact Or.inr (Or.inl rfl)
  · rw [sf_piece'_gen hI hPF hi hq hp, List.mem_map]
    simp [hq, hp]

/-! #### The faces after the step -/

/-- `face (ι' a) = ι' (face a)` after the step, for a dart `a` other than `λ(x_q)`'s whose face successor is not `rev
d₀`. -/
private theorem sf_face_iota_st (hPF : PathFacts σ T st s seg) {a : ℕ} (ha : a ∈ st.map.darts)
    (hq : a ≠ leafAt σ st (lastPos σ s)) (hp : st.map.face a ≠ st.map.rev (leafAt σ st (firstPos σ s))) :
    (step σ st s).map.face (sfIota st.map (pathDarts σ st s) st.next a) =
      sfIota st.map (pathDarts σ st s) st.next (st.map.face a) := by
  rw [sf_step_map]
  exact sf_face_iota hPF.ladder (sf_nodup hPF) ha (by rwa [sf_rev_dg hPF]) (by rwa [sf_d0 hPF])

/-- The dart of `f_q` leaving `λ(x_q)` heads the piece from position `q`. -/
private theorem sf_mem_L_q :
    leafAt σ st (lastPos σ s) ∈ outerPiece σ st seg (lastPos σ s) := List.mem_cons_self ..

/-- The dart of `f_p` arriving at `λ(x_p)` ends the piece from position `p - 1`. -/
private theorem sf_mem_L_p (hPF : PathFacts σ T st s seg) {i : ℕ} (hp : i + 1 = firstPos σ s) :
    st.map.rev (leafAt σ st (firstPos σ s)) ∈ outerPiece σ st seg i := by
  have hb := hPF.bounds
  rw [sf_piece_eq_append, hp, Nat.mod_eq_of_lt (by omega)]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- A chain of the face permutation that avoids the two exceptions stays one under `ι'` after the step. -/
private theorem sf_map_chain (hPF : PathFacts σ T st s seg) {l : List ℕ}
    (hl : l.IsChain fun a b => st.map.face a = b) (hd : ∀ a ∈ l, a ∈ st.map.darts)
    (hq : ∀ a ∈ l, a ≠ leafAt σ st (lastPos σ s)) (hp : ∀ b ∈ l, b ≠ st.map.rev (leafAt σ st (firstPos σ s))) :
    (l.map (sfIota st.map (pathDarts σ st s) st.next)).IsChain fun a b => (step σ st s).map.face a = b := by
  rw [List.isChain_map]
  refine hl.imp_of_mem_imp fun a b ha hb hab => ?_
  rw [sf_face_iota_st hPF (hd a ha) (hq a ha) (by rw [hab]; exact hp b hb), hab]

/-- The new pieces are chains of the face permutation after the step. -/
private theorem sf_chain' (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hPF : PathFacts σ T st s seg) {i : ℕ}
    (hi : i < Fintype.card X) :
    (outerPiece σ (step σ st s) (sfSeg σ st s seg) i).IsChain fun a b => (step σ st s).map.face a = b := by
  have hb := hPF.bounds
  have hdL : ∀ {j a}, j < Fintype.card X → a ∈ outerPiece σ st seg j → a ∈ st.map.darts :=
    fun hj ha => sf_mem_darts_of_mem hI hseg (sf_mem_piece_of_lt hj ha)
  have hqmem := sf_mem_L_q (σ := σ) (st := st) (s := s) (seg := seg)
  have hpm : firstPos σ s - 1 + 1 = firstPos σ s := by omega
  have hpmem := sf_mem_L_p hPF hpm
  by_cases hq : i = lastPos σ s
  · subst hq
    rw [sf_piece'_q hI hPF]
    have hch := hseg.chain _ hi
    rw [outerPiece, List.isChain_cons] at hch
    have hnd := sf_piece_nodup hseg hi
    rw [outerPiece, List.nodup_cons] at hnd
    have hsub : ∀ a ∈ seg (lastPos σ s) ++ [st.map.rev (leafAt σ st ((lastPos σ s + 1) % Fintype.card X))],
        a ∈ outerPiece σ st seg (lastPos σ s) := fun a ha => List.mem_cons_of_mem _ ha
    rw [List.isChain_cons_cons, List.isChain_cons]
    refine ⟨?_, ?_, sf_map_chain hPF hch.2 (fun a ha => hdL hi (hsub a ha))
      (fun a ha he => hnd.1 (he ▸ ha))
      (fun b hb he => by
        have := sf_piece_eq hseg hi (by omega) (hsub b hb) (he ▸ hpmem)
        omega)⟩
    · rw [sf_step_map, ← sf_rev_dg hPF]
      exact sf_face_q hPF.ladder
    · intro y hy
      rw [List.head?_map, Option.mem_map] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      have hfr := hch.1 r hr
      have hrmem : r ∈ outerPiece σ st seg (lastPos σ s) := hsub r (List.mem_of_mem_head? hr)
      rw [sf_step_map, sf_face_alpha_last hPF.ladder (sf_nodup hPF), sf_rev_dg hPF, hfr]
      rw [sf_rev_dg hPF, sf_d0 hPF, hfr]
      intro he
      have := sf_piece_eq hseg hi (by omega) hrmem (he ▸ hpmem)
      omega
  by_cases hp : i + 1 = firstPos σ s
  · rw [sf_piece'_p hI hPF hp]
    have hch := hseg.chain i hi
    have hmod : (i + 1) % Fintype.card X = firstPos σ s := by rw [hp, Nat.mod_eq_of_lt (by omega)]
    rw [sf_piece_eq_append, hmod, List.isChain_append] at hch
    have hnd := sf_piece_nodup hseg hi
    rw [sf_piece_eq_append, hmod, List.nodup_append] at hnd
    have hsub : ∀ a ∈ leafAt σ st i :: seg i, a ∈ outerPiece σ st seg i := fun a ha => by
      rw [sf_piece_eq_append]; exact List.mem_append_left _ ha
    rw [List.isChain_append]
    refine ⟨sf_map_chain hPF hch.1 (fun a ha => hdL hi (hsub a ha))
      (fun a ha he => hq (sf_piece_eq hseg hi (by omega) (hsub a ha) (he ▸ hqmem)))
      (fun b hb he => hnd.2.2 b hb _ (List.mem_singleton_self _) he), ?_, ?_⟩
    · rw [List.isChain_pair, sf_step_map, sf_face_beta_zero hPF.ladder, sf_d0 hPF]
    · intro x hx y hy
      rw [List.getLast?_map, Option.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      obtain rfl : y = st.next + 1 := by simp at hy; exact hy.symm
      have hfw := hch.2.2 w hw (st.map.rev (leafAt σ st (firstPos σ s))) (by simp)
      have hwmem : w ∈ outerPiece σ st seg i := hsub w (List.mem_of_getLast? hw)
      rw [sf_step_map]
      refine sf_face_iota_pre hPF.ladder (sf_nodup hPF) (by rw [sf_d0 hPF]; exact hfw) ?_
      rw [sf_rev_dg hPF]
      intro he
      exact hq (sf_piece_eq hseg hi (by omega) hwmem (he ▸ hqmem))
  · rw [sf_piece'_gen hI hPF hi hq hp]
    exact sf_map_chain hPF (hseg.chain i hi) (fun a ha => hdL hi ha)
      (fun a ha he => hq (sf_piece_eq hseg hi (by omega) ha (he ▸ hqmem)))
      (fun b hb he => by
        have := sf_piece_eq hseg hi (by omega) hb (he ▸ hpmem)
        omega)

/-! #### The outer face after the step -/

/-- After the step, the labelled darts are on the outer face. -/
private theorem sf_sameFace'_leafAt (hI : Inv σ T st) (hseg : OuterFace σ T st seg)
    (hPF : PathFacts σ T st s seg) {i : ℕ} (hi : i < Fintype.card X) :
    (step σ st s).map.SameFace (leafAt σ st 0) (leafAt σ st i) := by
  induction i with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ i ih =>
    have hi' : i < Fintype.card X := by omega
    have hlast : (step σ st s).map.rev (leafAt σ st (i + 1)) ∈
        outerPiece σ (step σ st s) (sfSeg σ st s seg) i := by
      rw [show outerPiece σ (step σ st s) (sfSeg σ st s seg) i = leafAt σ (step σ st s) i ::
        (sfSeg σ st s seg i ++ [(step σ st s).map.rev (leafAt σ (step σ st s) ((i + 1) % Fintype.card X))])
        from rfl, Nat.mod_eq_of_lt hi]
      simp [sf_step_leafAt]
    have h1 := sf_sameCycle_of_isChain (sf_chain' hI hseg hPF hi') _ hlast
    have h2 : (step σ st s).map.face ((step σ st s).map.rev (leafAt σ st (i + 1))) = leafAt σ st (i + 1) := by
      rw [sf_face_apply, (step σ st s).map.rev_rev, sf_rot_step_leafAt hI hPF hi]
    have h3 : (step σ st s).map.SameFace ((step σ st s).map.rev (leafAt σ st (i + 1)))
        ((step σ st s).map.face ((step σ st s).map.rev (leafAt σ st (i + 1)))) :=
      Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    rw [h2] at h3
    exact (ih hi').trans (h1.trans h3)

/-- After the step, the darts of the new pieces are on the outer face. -/
private theorem sf_sameFace'_of_mem (hI : Inv σ T st) (hseg : OuterFace σ T st seg)
    (hPF : PathFacts σ T st s seg) {i x : ℕ} (hi : i < Fintype.card X)
    (hx : x ∈ outerPiece σ (step σ st s) (sfSeg σ st s seg) i) :
    (step σ st s).map.SameFace (leafAt σ (step σ st s) 0) x :=
  (sf_sameFace'_leafAt hI hseg hPF hi).trans (sf_sameCycle_of_isChain (sf_chain' hI hseg hPF hi) x hx)

/-- The darts of a new piece are distinct. -/
private theorem sf_piece'_nodup (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hPF : PathFacts σ T st s seg)
    {i : ℕ} (hi : i < Fintype.card X) : (outerPiece σ (step σ st s) (sfSeg σ st s seg) i).Nodup := by
  have hb := hPF.bounds
  have h2 := hPF.ladder.two_le
  have hinj : ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ st.map.darts) → l.Nodup →
      (l.map (sfIota st.map (pathDarts σ st s) st.next)).Nodup := fun hd hnd =>
    hnd.map_on fun a ha b hb e => sf_iota_inj hPF.ladder (hd a ha) (hd b hb) e
  have hdL : ∀ a ∈ outerPiece σ st seg i, a ∈ st.map.darts :=
    fun a ha => sf_mem_darts_of_mem hI hseg (sf_mem_piece_of_lt hi ha)
  have hnd := sf_piece_nodup hseg hi
  by_cases hq : i = lastPos σ s
  · subst hq
    rw [sf_piece'_q hI hPF]
    rw [outerPiece, List.nodup_cons] at hnd
    have hdR : ∀ a ∈ seg (lastPos σ s) ++ [st.map.rev (leafAt σ st ((lastPos σ s + 1) % Fintype.card X))],
        a ∈ st.map.darts := fun a ha => hdL a (List.mem_cons_of_mem _ ha)
    have hlt := hI.lt_next _ (sf_leafAt_mem hI hi)
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hinj hdR hnd.2⟩
    · simp only [List.mem_cons, List.mem_map]
      rintro (he | ⟨r, hr, he⟩)
      · omega
      · have hr' : sfIota st.map (pathDarts σ st s) st.next r < st.next := he ▸ hlt
        rw [sf_iota_eq_of_lt hr'] at he
        exact hnd.1 (he ▸ hr)
    · simp only [List.mem_map]
      rintro ⟨r, hr, he⟩
      rcases sf_iota_lt_or (s := s) hI (hdR r hr) with h1 | h1 <;> omega
  by_cases hp : i + 1 = firstPos σ s
  · rw [sf_piece'_p hI hPF hp]
    have hmod : (i + 1) % Fintype.card X = firstPos σ s := by rw [hp, Nat.mod_eq_of_lt (by omega)]
    rw [sf_piece_eq_append, hmod, List.nodup_append] at hnd
    have hdA : ∀ a ∈ leafAt σ st i :: seg i, a ∈ st.map.darts := fun a ha =>
      hdL a (by rw [sf_piece_eq_append]; exact List.mem_append_left _ ha)
    have hlt := hI.lt_next _ (sf_rev_mem_darts_iff.2 (sf_leafAt_mem hI (show firstPos σ s < Fintype.card X by
      omega)))
    rw [List.nodup_append]
    refine ⟨hinj hdA hnd.1, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        and_true]
      omega
    · intro x hx b hb he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · rcases sf_iota_lt_or (s := s) hI (hdA r hr) with h1 | h1 <;> omega
      · have hr' : sfIota st.map (pathDarts σ st s) st.next r < st.next := he ▸ hlt
        rw [sf_iota_eq_of_lt hr'] at he
        exact hnd.2.2 r hr _ (List.mem_singleton_self _) he
  · rw [sf_piece'_gen hI hPF hi hq hp]
    exact hinj hdL hnd

/-- The darts of the new outer face are distinct. -/
private theorem sf_nodup' (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hPF : PathFacts σ T st s seg) :
    (outerList σ (step σ st s) (sfSeg σ st s seg)).Nodup := by
  have hb := hPF.bounds
  have h2 := hPF.ladder.two_le
  rw [outerList, List.nodup_flatMap]
  refine ⟨fun i hi => sf_piece'_nodup hI hseg hPF (List.mem_range.1 hi),
    List.nodup_range.pairwise_of_forall_ne fun i hi j hj hne x hxi hxj => ?_⟩
  rw [List.mem_range] at hi hj
  rw [sf_mem_piece' hI hPF hi] at hxi
  rw [sf_mem_piece' hI hPF hj] at hxj
  have hdL : ∀ {k a}, k < Fintype.card X → a ∈ outerPiece σ st seg k → a ∈ st.map.darts :=
    fun hk ha => sf_mem_darts_of_mem hI hseg (sf_mem_piece_of_lt hk ha)
  rcases hxi with ⟨a, ha, rfl⟩ | ⟨hqi, rfl⟩ | ⟨hpi, rfl⟩ <;>
    rcases hxj with ⟨b, hb', he⟩ | ⟨hqj, he⟩ | ⟨hpj, he⟩
  · have := sf_iota_inj hPF.ladder (hdL hj hb') (hdL hi ha) he
    subst this
    exact hne (sf_piece_eq hseg hi hj ha hb')
  · rcases sf_iota_lt_or (s := s) hI (hdL hi ha) with h1 | h1 <;> omega
  · rcases sf_iota_lt_or (s := s) hI (hdL hi ha) with h1 | h1 <;> omega
  · rcases sf_iota_lt_or (s := s) hI (hdL hj hb') with h1 | h1 <;> omega
  · omega
  · omega
  · rcases sf_iota_lt_or (s := s) hI (hdL hj hb') with h1 | h1 <;> omega
  · omega
  · omega

/-- A dart of the new outer face is the image under `ι'` of one of the old outer face, `α_{g-1}` or `β₀`. -/
private theorem sf_mem_L' (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {x : ℕ}
    (hx : x ∈ outerList σ (step σ st s) (sfSeg σ st s seg)) :
    (∃ a ∈ outerList σ st seg, sfIota st.map (pathDarts σ st s) st.next a = x) ∨
      x = st.next + 4 * ((pathDarts σ st s).length - 2) ∨ x = st.next + 1 := by
  obtain ⟨i, hi, hx⟩ := sf_mem_outerList.1 hx
  rcases (sf_mem_piece' hI hPF hi).1 hx with ⟨a, ha, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl ⟨a, sf_mem_piece_of_lt hi ha, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! #### Colours on the outer face after the step -/

/-- `α_{g-1}` has the colour `s`. -/
private theorem sf_color_alpha (hPF : PathFacts σ T st s seg) :
    (step σ st s).color (st.next + 4 * ((pathDarts σ st s).length - 2)) = some s := by
  have h2 := hPF.ladder.two_le
  exact sf_color_step_new (by omega) (by omega) (by omega)

/-- `β₀` has the colour `s`. -/
private theorem sf_color_beta (hPF : PathFacts σ T st s seg) : (step σ st s).color (st.next + 1) = some s := by
  have h2 := hPF.ladder.two_le
  exact sf_color_step_new (by omega) (by omega) (by omega)

/-- The colours of a new piece: the old ones, with `s` first from position `q` and last from position `p - 1`. -/
private theorem sf_map_color_seg' (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hPF : PathFacts σ T st s seg)
    {i : ℕ} (hi : i < Fintype.card X) :
    (sfSeg σ st s seg i).map (step σ st s).color =
      (if i = lastPos σ s then [some s] else []) ++ (seg i).map st.color ++
        (if i + 1 = firstPos σ s then [some s] else []) := by
  have hmap : (seg i).map ((step σ st s).color ∘ sfIota st.map (pathDarts σ st s) st.next) =
      (seg i).map st.color := List.map_congr_left fun a ha => sf_color_step_iota hI hPF
        (sf_mem_darts_of_mem hI hseg (sf_mem_piece_of_lt hi (List.mem_cons_of_mem _ (List.mem_append_left _ ha))))
  rw [sfSeg, List.map_append, List.map_append, List.map_map, hmap]
  split_ifs <;> simp [sf_color_alpha hPF, sf_color_beta hPF]

/-- No dart before the step has the colour `s`. -/
private theorem sf_color_ne_s (hI : Inv σ T st) (hS : StepHyp σ T s) {a : ℕ} (ha : a ∈ st.map.darts) :
    st.color a ≠ some s := by
  obtain ⟨c, hc, hcT⟩ := hI.color_mem a ha
  rw [hc]
  intro he
  obtain rfl := Option.some.inj he
  rcases hcT with hcT | hcT
  · exact hS.not_mem hcT
  · exact hS.nontrivial hcT

/-- The new split separates the consecutive positions `q, q + 1` and `p - 1, p`, and no others. -/
private theorem sf_sep_s (hPF : PathFacts σ T st s seg) (i : Fin (Fintype.card X)) :
    Sep s (σ i) (σ (finRotate _ i)) ↔ (i : ℕ) = lastPos σ s ∨ (i : ℕ) + 1 = firstPos σ s := by
  have hb := hPF.bounds
  rw [sf_sep_iff (sf_awaySide_mem (by omega) σ s), hPF.away, hPF.away]
  simp only [External.DressHuson2004.pos, Equiv.symm_apply_apply]
  rw [sf_val_finRotate]
  rcases Nat.lt_or_ge ((i : ℕ) + 1) (Fintype.card X) with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show (i : ℕ) + 1 = Fintype.card X by omega, Nat.mod_self]
    omega

/-- Membership in a list of at most one colour. -/
private theorem sf_mem_ite_iff {p : Prop} [Decidable p] {c : Split X} :
    some c ∈ (if p then [some s] else []) ↔ p ∧ c = s := by
  split_ifs with h <;> simp [h]

/-- The path is `f_p, f_q` (`g = 1`) exactly when `s` is compatible with all the splits of `T`. -/
private theorem sf_len_two_iff (hPF : PathFacts σ T st s seg) :
    (pathDarts σ st s).length = 2 ↔ ∀ c, some s = some c → ∀ t ∈ insert s T, c.Compatible t := by
  rw [hPF.length]
  simp only [Option.some.injEq, forall_eq', Set.mem_insert_iff, forall_eq_or_imp]
  rw [show 2 + {t | t ∈ T ∧ ¬ t.Compatible s}.ncard = 2 ↔ {t | t ∈ T ∧ ¬ t.Compatible s}.ncard = 0 by omega,
    Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, not_and, not_not]
  exact ⟨fun h => ⟨sf_compatible_self s, fun t ht => sf_compatible_comm (h t ht)⟩,
    fun h t ht => sf_compatible_comm (h.2 t ht)⟩

/-- `ι'` fixes a dart whose colour is compatible with `s`: the inner edges of the path carry the splits incompatible
with `s`. -/
private theorem sf_iota_fix_of_compat (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) {a : ℕ} {c : Split X}
    (hc : st.color a = some c) (hcs : c.Compatible s) : sfIota st.map (pathDarts σ st s) st.next a = a :=
  sf_iota_of_not fun j hj0 hj he => by
    have := hPF.color_iff j c hj0 hj (by rw [← hI.color_rev _ (sf_getD_mem hPF.ladder (by omega)), ← he, hc])
    exact this.2 hcs

/-- The colours of a new piece are distinct. -/
private theorem sf_color_nodup' (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hPF : PathFacts σ T st s seg)
    (hS : StepHyp σ T s) {i : ℕ} (hi : i < Fintype.card X) :
    ((sfSeg σ st s seg i).map (step σ st s).color).Nodup := by
  have hb := hPF.bounds
  rw [sf_map_color_seg' hI hseg hPF hi]
  have hold := hseg.color_nodup i hi
  have hns : some s ∉ (seg i).map st.color := fun h => hS.not_mem ((hseg.color_iff ⟨i, hi⟩ s).1 h).1
  split_ifs with h1 h2 h2
  · omega
  · rw [List.append_nil, List.singleton_append, List.nodup_cons]
    exact ⟨hns, hold⟩
  · rw [List.nil_append, List.nodup_append]
    refine ⟨hold, List.nodup_singleton _, fun a ha b hb he => hns ?_⟩
    rw [List.mem_singleton] at hb
    rwa [he, hb] at ha
  · simpa using hold

/-- A new piece crosses the splits of `insert s T` separating its two labels. -/
private theorem sf_color_iff' (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hPF : PathFacts σ T st s seg)
    (hS : StepHyp σ T s) (i : Fin (Fintype.card X)) (c : Split X) :
    some c ∈ (sfSeg σ st s seg i).map (step σ st s).color ↔
      c ∈ insert s T ∧ Sep c (σ i) (σ (finRotate _ i)) := by
  rw [sf_map_color_seg' hI hseg hPF i.isLt, List.mem_append, List.mem_append, sf_mem_ite_iff, sf_mem_ite_iff,
    hseg.color_iff i c, Set.mem_insert_iff]
  by_cases hc : c = s
  · subst hc
    rw [sf_sep_s hPF i]
    have := hS.not_mem
    tauto
  · tauto

/-- Two darts of the new outer face with one colour are the darts of one edge exactly when the colour is compatible
with all the splits of `insert s T`. -/
private theorem sf_pair' (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hPF : PathFacts σ T st s seg)
    (hS : StepHyp σ T s) :
    ∀ k ∈ outerList σ (step σ st s) (sfSeg σ st s seg), ∀ k' ∈ outerList σ (step σ st s) (sfSeg σ st s seg),
      k ≠ k' → (step σ st s).color k' = (step σ st s).color k →
      (k' = (step σ st s).map.rev k ↔
        ∀ c, (step σ st s).color k = some c → ∀ t ∈ insert s T, c.Compatible t) := by
  have h2 := hPF.ladder.two_le
  have hdL : ∀ {a}, a ∈ outerList σ st seg → a ∈ st.map.darts := fun ha => sf_mem_darts_of_mem hI hseg ha
  have hrα : (step σ st s).map.rev (st.next + 4 * ((pathDarts σ st s).length - 2)) =
      st.next + 4 * ((pathDarts σ st s).length - 2) + 1 := by
    rw [sf_step_map]; exact ladder_rev_alpha hPF.ladder (by omega)
  have hrβ : (step σ st s).map.rev (st.next + 1) = st.next := by
    have := ladder_rev_beta hPF.ladder (j := 0) (by omega)
    simp only [mul_zero, add_zero] at this
    rw [sf_step_map]; exact this
  intro k hk k' hk' hne hcol
  rcases sf_mem_L' hI hPF hk with ⟨a, ha, rfl⟩ | rfl | rfl <;>
    rcases sf_mem_L' hI hPF hk' with ⟨b, hb, rfl⟩ | rfl | rfl
  · -- two old darts
    have hab : a ≠ b := fun h => hne (by rw [h])
    have ha' := hdL ha
    have hb' := hdL hb
    rw [sf_color_step_iota hI hPF ha', sf_color_step_iota hI hPF hb'] at hcol
    rw [sf_color_step_iota hI hPF ha']
    obtain ⟨c, hc, hcT⟩ := hI.color_mem a ha'
    have hold := hseg.pair a ha b hb hab hcol
    simp only [hc, Option.some.injEq, forall_eq'] at hold ⊢
    constructor
    · intro hL
      rw [sf_step_map] at hL
      obtain ⟨hfix, hba⟩ := sf_iota_eq_rev hPF.ladder ha' hb' hL
      have hcT' := hold.1 hba
      intro t ht
      rcases ht with ht | ht
      · rw [ht]
        by_contra hcs
        have hcT'' : c ∈ T := hcT.resolve_right fun htr => hcs (sf_compatible_of_trivial htr _)
        obtain ⟨j, hj0, hj, hcj⟩ := hPF.color_mem c hcT'' hcs
        have hdj := sf_getD_mem hPF.ladder (show j < (pathDarts σ st s).length by omega)
        rcases hI.single _ hdj a ha' (by rw [hcj, hc])
            (by rw [hcj]; intro c' hc'; obtain rfl := Option.some.inj hc'; exact hcT') with rfl | rfl
        · rw [hba, sf_iota_rev (sf_nodup hPF) hj0 hj, hfix, ladder_rev_of_lt hPF.ladder (hI.lt_next _ hdj)] at hL
          have := hI.lt_next _ (sf_rev_mem_darts_iff.2 hdj)
          omega
        · rw [sf_iota_rev (sf_nodup hPF) hj0 hj] at hfix
          have := hI.lt_next _ (sf_rev_mem_darts_iff.2 hdj)
          omega
      · exact hcT' t ht
    · intro hR
      have hcs : c.Compatible s := hR s (Set.mem_insert _ _)
      have hba := hold.2 fun t ht => hR t (Set.mem_insert_of_mem _ ht)
      rw [sf_iota_fix_of_compat hI hPF hc hcs, sf_iota_fix_of_compat hI hPF (hcol.trans hc) hcs,
        sf_rev_step_of_lt hPF (hI.lt_next a ha'), hba]
  · rw [sf_color_step_iota hI hPF (hdL ha), sf_color_alpha hPF] at hcol
    exact absurd hcol.symm (sf_color_ne_s hI hS (hdL ha))
  · rw [sf_color_step_iota hI hPF (hdL ha), sf_color_beta hPF] at hcol
    exact absurd hcol.symm (sf_color_ne_s hI hS (hdL ha))
  · rw [sf_color_step_iota hI hPF (hdL hb), sf_color_alpha hPF] at hcol
    exact absurd hcol (sf_color_ne_s hI hS (hdL hb))
  · exact absurd rfl hne
  · rw [sf_color_alpha hPF, hrα, ← sf_len_two_iff hPF]
    omega
  · rw [sf_color_step_iota hI hPF (hdL hb), sf_color_beta hPF] at hcol
    exact absurd hcol (sf_color_ne_s hI hS (hdL hb))
  · rw [sf_color_beta hPF, hrβ, ← sf_len_two_iff hPF]
    omega
  · exact absurd rfl hne

/-! #### The parallelograms after the step -/

/-- The square of a permutation. -/
private theorem sf_pow_two (f : Equiv.Perm ℕ) (x : ℕ) : (f ^ 2) x = f (f x) := by
  simp [pow_succ, Equiv.Perm.mul_apply]

/-- The cube of a permutation. -/
private theorem sf_pow_three (f : Equiv.Perm ℕ) (x : ℕ) : (f ^ 3) x = f (f (f x)) := by
  simp [pow_succ, Equiv.Perm.mul_apply]

/-- The fourth power of a permutation. -/
private theorem sf_pow_four (f : Equiv.Perm ℕ) (x : ℕ) : (f ^ 4) x = f (f (f (f x))) := by
  simp [pow_succ, Equiv.Perm.mul_apply]

/-- A cycle of four darts of the face permutation, the opposite ones of one colour and at different vertices, is a
parallelogram at each of its darts. -/
private theorem sf_isQuad_of_cycle {st' : State X} {w0 w1 w2 w3 : ℕ} (h01 : st'.map.face w0 = w1)
    (h12 : st'.map.face w1 = w2) (h23 : st'.map.face w2 = w3) (h30 : st'.map.face w3 = w0)
    (hc02 : st'.color w2 = st'.color w0) (hc13 : st'.color w3 = st'.color w1) (hc01 : st'.color w0 ≠ st'.color w1)
    (hv02 : ¬ st'.map.SameVertex w0 w2) (hv13 : ¬ st'.map.SameVertex w1 w3) :
    IsQuad st' w0 ∧ IsQuad st' w1 ∧ IsQuad st' w2 ∧ IsQuad st' w3 := by
  have hv20 : ¬ st'.map.SameVertex w2 w0 := fun h => hv02 h.symm
  have hv31 : ¬ st'.map.SameVertex w3 w1 := fun h => hv13 h.symm
  have key : ∀ {a b c d : ℕ}, st'.map.face a = b → st'.map.face b = c → st'.map.face c = d →
      st'.map.face d = a → st'.color c = st'.color a → st'.color d = st'.color b → st'.color a ≠ st'.color b →
      ¬ st'.map.SameVertex a c → ¬ st'.map.SameVertex b d → IsQuad st' a := by
    intro a b c d hab hbc hcd hda h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [sf_pow_two, sf_pow_three, sf_pow_four, hab, hbc, hcd, hda] <;> assumption
  exact ⟨key h01 h12 h23 h30 hc02 hc13 hc01 hv02 hv13,
    key h12 h23 h30 h01 hc13 hc02.symm (fun h => hc01 (hc02.symm.trans h.symm)) hv13 hv20,
    key h23 h30 h01 h12 hc02.symm hc13.symm (fun h => hc01 (hc02.symm.trans (h.trans hc13))) hv20 hv31,
    key h30 h01 h12 h23 hc13.symm hc02 (fun h => hc01 (h.symm.trans hc13)) hv31 hv02⟩

/-- The parallelogram `rev d_{j+1}, α_j, γ_j, β_{j+1}` of colours `c(e_{j+1}), s, c(e_{j+1}), s`. -/
private theorem sf_quad (hI : Inv σ T st) (hPF : PathFacts σ T st s seg) (hS : StepHyp σ T s) {j : ℕ}
    (hj : j + 2 < (pathDarts σ st s).length) :
    IsQuad (step σ st s) (st.map.rev ((pathDarts σ st s).getD (j + 1) 0)) ∧
      IsQuad (step σ st s) (st.next + 4 * j) ∧ IsQuad (step σ st s) (st.next + 4 * j + 2) ∧
      IsQuad (step σ st s) (st.next + 4 * (j + 1) + 1) := by
  obtain ⟨f0, f1, f2, f3⟩ := sf_face_quad hPF.ladder hj
  obtain ⟨v02, v13⟩ := sf_not_sameVertex_quad hPF.ladder hI.no_loop hj
  have hd := sf_getD_mem hPF.ladder (show j + 1 < (pathDarts σ st s).length by omega)
  have hrd := sf_rev_mem_darts_iff.2 hd
  have c0 : (step σ st s).color (st.map.rev ((pathDarts σ st s).getD (j + 1) 0)) =
      st.color ((pathDarts σ st s).getD (j + 1) 0) := by
    rw [sf_color_step_lt (hI.lt_next _ hrd), hI.color_rev _ hd]
  have c2 : (step σ st s).color (st.next + 4 * j + 2) = st.color ((pathDarts σ st s).getD (j + 1) 0) := by
    rw [sf_color_step_copy (by omega) (by omega) (by omega)]
    congr 2
    omega
  have c1 : (step σ st s).color (st.next + 4 * j) = some s := sf_color_step_new (by omega) (by omega) (by omega)
  have c3 : (step σ st s).color (st.next + 4 * (j + 1) + 1) = some s :=
    sf_color_step_new (by omega) (by omega) (by omega)
  exact sf_isQuad_of_cycle f0 f1 f2 f3 (by rw [c0, c2]) (by rw [c1, c3])
    (by rw [c0, c1]; exact sf_color_ne_s hI hS hd) v02 v13

/-- **The image of an old parallelogram**: a bounded face of the map before the step is, under `ι'`, a parallelogram
after it. -/
private theorem sf_isQuad_iota (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hPF : PathFacts σ T st s seg)
    {a : ℕ} (ha : a ∈ st.map.darts) (haL : a ∉ outerList σ st seg) (hq : IsQuad st a) :
    IsQuad (step σ st s) (sfIota st.map (pathDarts σ st s) st.next a) := by
  have hb := hPF.bounds
  obtain ⟨h4, hc2, hc3, hc1, hv2, hv3⟩ := hq
  have hper : ∀ i, (st.map.face ^ (4 * i)) a = a := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h4, ih]
  have hnot : ∀ i, (st.map.face ^ i) a ∉ outerList σ st seg := by
    intro i hi
    apply haL
    have := sf_pow_face_mem hI hseg hi (3 * i)
    rwa [← Equiv.Perm.mul_apply, ← pow_add, show 3 * i + i = 4 * i by omega, hper] at this
  have hdart : ∀ i, (st.map.face ^ i) a ∈ st.map.darts := fun i =>
    (sf_pow_mem_darts_iff (fun k => sf_face_mem_darts_iff) i).2 ha
  have hqL : leafAt σ st (lastPos σ s) ∈ outerList σ st seg :=
    sf_mem_piece_of_lt (by omega) sf_mem_L_q
  have hpL : st.map.rev (leafAt σ st (firstPos σ s)) ∈ outerList σ st seg :=
    sf_mem_piece_of_lt (show firstPos σ s - 1 < Fintype.card X by omega) (sf_mem_L_p hPF (by omega))
  have hstep : ∀ i, (step σ st s).map.face (sfIota st.map (pathDarts σ st s) st.next ((st.map.face ^ i) a)) =
      sfIota st.map (pathDarts σ st s) st.next ((st.map.face ^ (i + 1)) a) := by
    intro i
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine sf_face_iota_st hPF (hdart i) (fun he => hnot i (he ▸ hqL)) (fun he => hnot (i + 1) ?_)
    rw [pow_succ', Equiv.Perm.mul_apply, he]
    exact hpL
  have hpow : ∀ i, ((step σ st s).map.face ^ i) (sfIota st.map (pathDarts σ st s) st.next a) =
      sfIota st.map (pathDarts σ st s) st.next ((st.map.face ^ i) a) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep]
  have h1 : (step σ st s).map.face (sfIota st.map (pathDarts σ st s) st.next a) =
      sfIota st.map (pathDarts σ st s) st.next (st.map.face a) := by simpa using hpow 1
  have hfa : st.map.face a ∈ st.map.darts := sf_face_mem_darts_iff.2 ha
  have hvp : ∀ {x y : ℕ}, x ∈ st.map.darts → y ∈ st.map.darts →
      (step σ st s).map.SameVertex (sfIota st.map (pathDarts σ st s) st.next x)
        (sfIota st.map (pathDarts σ st s) st.next y) → st.map.SameVertex x y := fun hx hy h =>
    sf_sameVertex_of_iota hPF.ladder hx hy (by rwa [sf_step_map] at h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpow 4, h4]
  · rw [hpow 2, sf_color_step_iota hI hPF (hdart 2), sf_color_step_iota hI hPF ha, hc2]
  · rw [hpow 3, h1, sf_color_step_iota hI hPF (hdart 3), sf_color_step_iota hI hPF hfa, hc3]
  · rw [h1, sf_color_step_iota hI hPF hfa, sf_color_step_iota hI hPF ha]
    exact hc1
  · rw [hpow 2]
    exact fun h => hv2 (hvp ha (hdart 2) h)
  · rw [hpow 3, h1]
    exact fun h => hv3 (hvp hfa (hdart 3) h)

/-- The bounded faces after the step are parallelograms. -/
private theorem sf_bounded' (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (hPF : PathFacts σ T st s seg)
    (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ¬ (step σ st s).map.SameFace (leafAt σ (step σ st s) 0) k →
      IsQuad (step σ st s) k := by
  have hb := hPF.bounds
  have h2 := hPF.ladder.two_le
  have hn : 0 < Fintype.card X := by omega
  intro k hk hnf
  have hL' : ∀ {x}, x ∈ outerList σ (step σ st s) (sfSeg σ st s seg) → x ≠ k := by
    intro x hx he
    obtain ⟨i, hi, hx⟩ := sf_mem_outerList.1 hx
    exact hnf (he ▸ sf_sameFace'_of_mem hI hseg hPF hi hx)
  have hold : ∀ {a}, a ∈ outerList σ st seg →
      sfIota st.map (pathDarts σ st s) st.next a ∈ outerList σ (step σ st s) (sfSeg σ st s seg) := by
    intro a ha
    obtain ⟨i, hi, ha⟩ := sf_mem_outerList.1 ha
    exact sf_mem_outerList.2 ⟨i, hi, (sf_mem_piece' hI hPF hi).2 (Or.inl ⟨a, ha, rfl⟩)⟩
  have hα : st.next + 4 * ((pathDarts σ st s).length - 2) ∈ outerList σ (step σ st s) (sfSeg σ st s seg) :=
    sf_mem_outerList.2 ⟨_, hb.2.2, (sf_mem_piece' hI hPF hb.2.2).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hβ : st.next + 1 ∈ outerList σ (step σ st s) (sfSeg σ st s seg) :=
    sf_mem_outerList.2 ⟨firstPos σ s - 1, by omega,
      (sf_mem_piece' hI hPF (by omega)).2 (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩
  rw [sf_step_map, ladder_darts hPF.ladder] at hk
  rcases hk with hk | ⟨hk1, hk2, hk3⟩
  · by_cases hkr : ∃ j, j + 2 < (pathDarts σ st s).length ∧ k = st.map.rev ((pathDarts σ st s).getD (j + 1) 0)
    · obtain ⟨j, hj, rfl⟩ := hkr
      exact (sf_quad hI hPF hS hj).1
    · push Not at hkr
      have hfix : sfIota st.map (pathDarts σ st s) st.next k = k := sf_iota_of_not fun j hj0 hj he => by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        exact hkr i (by omega) he
      by_cases hkL : k ∈ outerList σ st seg
      · exact absurd hfix (hL' (hold hkL))
      · have := sf_isQuad_iota hI hseg hPF hk hkL (hI.bounded k hk (sf_not_sameFace hI hseg hn hkL))
        rwa [hfix] at this
  · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ k = st.next + 4 * j + r :=
      ⟨(k - st.next) / 4, (k - st.next) % 4, Nat.mod_lt _ (by omega), by omega⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    · by_cases hj : j + 2 < (pathDarts σ st s).length
      · rw [Nat.add_zero]
        exact (sf_quad hI hPF hS hj).2.1
      · exact absurd (by omega) (hL' hα)
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact absurd (by omega) (hL' hβ)
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact (sf_quad hI hPF hS (j := j') (by omega)).2.2.2
    · exact (sf_quad hI hPF hS (j := j) (by omega)).2.2.1
    · have hj : j + 2 < (pathDarts σ st s).length := by omega
      have hr' := sf_rev_getD_mem hPF.ladder (j := j + 1) (by omega)
      have hiota : sfIota st.map (pathDarts σ st s) st.next (st.map.rev ((pathDarts σ st s).getD (j + 1) 0)) =
          st.next + 4 * j + 3 := by
        rw [sf_iota_rev (sf_nodup hPF) (by omega) (by omega), Nat.add_sub_cancel]
      by_cases hkL : st.map.rev ((pathDarts σ st s).getD (j + 1) 0) ∈ outerList σ st seg
      · exact absurd hiota (hL' (hold hkL))
      · rw [← hiota]
        exact sf_isQuad_iota hI hseg hPF hr' hkL (hI.bounded _ hr' (sf_not_sameFace hI hseg hn hkL))

end Step

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X}
  {s : Split X}

/-- **The outer face after the step**: the old pieces under `ι'`, with `α_{g-1}` first in the piece from position `q`
and `β₀` last in the piece from position `p - 1` (`sfSeg`). -/
theorem outer_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∃ seg, OuterFace σ (insert s T) (step σ st s) seg := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have hPF := pathFacts h3 hI hS hseg
  exact ⟨sfSeg σ st s seg,
    { chain := fun i hi => sf_chain' hI hseg hPF hi
      nodup := sf_nodup' hI hseg hPF
      color_nodup := fun i hi => sf_color_nodup' hI hseg hPF hS hi
      color_iff := sf_color_iff' hI hseg hPF hS
      pair := sf_pair' hI hseg hPF hS }⟩

/-- **The bounded faces after the step are parallelograms**: the ladder parallelograms
`rev d_{j+1}, α_j, γ_j, β_{j+1}`, and the old bounded faces under `ι'`. -/
theorem bounded_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ¬ (step σ st s).map.SameFace (leafAt σ (step σ st s) 0) k →
      IsQuad (step σ st s) k := by
  obtain ⟨seg, hseg⟩ := hI.outer
  exact sf_bounded' hI hseg (pathFacts h3 hI hS hseg) hS

end External.DressHuson2004.CNA
