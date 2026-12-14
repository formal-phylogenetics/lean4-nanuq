module

public import Nanuq.External.DressHuson2004.Correctness.Basic

/-!
# Maps on `ℕ` read on `Fin N`

The algorithm keeps its map on the darts `ℕ`, and the theorems of `Nanuq/Basic/Planar/CombinatorialMap.lean` that count
vertices, edges and faces need a finite type of darts. When no number from `N` on is a dart, the map read on `Fin N`
(`toFin`) has the same rotation, reversal, vertices and faces, and the two operations of Algorithm 3 commute with this
reading. Inserting an edge in two corners of one face and splitting a vertex keep it planar.

* `finite_sameCycle_iff_of_semiconj`: along an injection that carries one permutation to another, the cycles
  correspond.
* `val_rot_toFin`, `val_rev_toFin`, `mem_darts_toFin_iff`, `sameVertex_toFin_iff`, `sameFace_toFin_iff`: the reading
  on `Fin N`.
* `isPlanar_toFin_iff_of_le`: the reading does not depend on the bound.
* `rev_insertAt_of_le`, `rev_splitAt_of_le`: Algorithm 3's operations take their new darts below the bound.
* `isPlanar_toFin_insertAt`, `isPlanar_toFin_splitAt`: they keep the map planar
  (`CombinatorialMap.eulerGenus_insertEdge`, `CombinatorialMap.eulerGenus_splitVertex`).
* `swap_apply_left'`, `swap_apply_right'`, `swap_apply_of_ne_of_ne'`, `swap_self_apply'`, `swap_apply_def'`:
  transpositions, whatever the decision of equality.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

/-! ### Orbits along an injection -/

/-- Along an injection that carries the permutation `σ'` to `σ`, the integer powers correspond. -/
theorem finite_apply_zpow_of_semiconj {α β : Type*} {f : α → β} {σ' : Equiv.Perm α} {σ : Equiv.Perm β}
    (hσ : ∀ x, f (σ' x) = σ (f x)) (i : ℤ) (x : α) : f ((σ' ^ i) x) = (σ ^ i) (f x) := by
  have hinv : ∀ x, f (σ'⁻¹ x) = σ⁻¹ (f x) := fun x => by
    apply σ.injective
    rw [← hσ]
    simp
  induction i using Int.induction_on generalizing x with
  | zero => rfl
  | succ i ih => rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hσ]
  | pred i ih => rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hinv]

/-- Along an injection that carries the permutation `σ'` to `σ`, two points are on one cycle of `σ'` iff their images
are on one cycle of `σ`. -/
theorem finite_sameCycle_iff_of_semiconj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {σ' : Equiv.Perm α} {σ : Equiv.Perm β} (hσ : ∀ x, f (σ' x) = σ (f x)) {x y : α} :
    σ'.SameCycle x y ↔ σ.SameCycle (f x) (f y) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (finite_apply_zpow_of_semiconj hσ i x).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hf ((finite_apply_zpow_of_semiconj hσ i x).trans hi)⟩

/-- Two maps with the same rotation and reversal are equal. -/
private theorem map_ext {D : Type*} {M₁ M₂ : CombinatorialMap D} (hrot : ∀ x, M₁.rot x = M₂.rot x)
    (hrev : ∀ x, M₁.rev x = M₂.rev x) : M₁ = M₂ := by
  obtain ⟨r₁, v₁, _, _⟩ := M₁
  obtain ⟨r₂, v₂, _, _⟩ := M₂
  obtain rfl : r₁ = r₂ := Equiv.ext hrot
  obtain rfl : v₁ = v₂ := Equiv.ext hrev
  rfl

/-! ### Transpositions, whatever the decision of equality

The operations of `CombinatorialMap` use the classical decision of equality and the maps on `ℕ` meet the instance of
`ℕ`: `Equiv.swap_apply_left`, `Equiv.swap_apply_right`, `Equiv.swap_apply_of_ne_of_ne`, `Equiv.swap_self` and
`Equiv.swap_apply_def` for any instance. -/

/-- A transposition sends its first point to its second, whatever the decision of equality. -/
theorem swap_apply_left' {α : Type*} {inst : DecidableEq α} (a b : α) : @Equiv.swap α inst a b a = b :=
  @Equiv.swap_apply_left α inst a b

/-- A transposition sends its second point to its first, whatever the decision of equality. -/
theorem swap_apply_right' {α : Type*} {inst : DecidableEq α} (a b : α) : @Equiv.swap α inst a b b = a :=
  @Equiv.swap_apply_right α inst a b

/-- A transposition fixes the other points, whatever the decision of equality. -/
theorem swap_apply_of_ne_of_ne' {α : Type*} {inst : DecidableEq α} {a b x : α} (ha : x ≠ a) (hb : x ≠ b) :
    @Equiv.swap α inst a b x = x :=
  @Equiv.swap_apply_of_ne_of_ne α inst a b x ha hb

/-- The transposition of a point with itself is the identity, whatever the decision of equality. -/
theorem swap_self_apply' {α : Type*} {inst : DecidableEq α} (a x : α) : @Equiv.swap α inst a a x = x := by
  rw [@Equiv.swap_self α inst]
  rfl

/-- A transposition, whatever the decision of equality. -/
theorem swap_apply_def' {α : Type*} {inst : DecidableEq α} (a b x : α) :
    @Equiv.swap α inst a b x = if x = a then b else if x = b then a else x :=
  @Equiv.swap_apply_def α inst a b x

/-- A transposition of `Fin N` read on `ℕ`. -/
private theorem val_swap' {N : ℕ} {i₁ : DecidableEq ℕ} {i₂ : DecidableEq (Fin N)} (x y j : Fin N) :
    ((@Equiv.swap (Fin N) i₂ x y j : Fin N) : ℕ) = @Equiv.swap ℕ i₁ x y j := by
  rw [swap_apply_def', swap_apply_def']
  split_ifs <;> simp_all [Fin.ext_iff]

variable {M : CombinatorialMap ℕ} {N : ℕ}

/-- Read on `Fin N`, the rotation is that of `M`. -/
theorem val_rot_toFin (hN : ∀ k, N ≤ k → M.rev k = k) (i : Fin N) : ((toFin M N).rot i : ℕ) = M.rot i := by
  rw [toFin, dite_eq_left_of_eq_true (eq_true hN)]
  exact CombinatorialMap.apply_rot_comap i

/-- Read on `Fin N`, the reversal is that of `M`. -/
theorem val_rev_toFin (hN : ∀ k, N ≤ k → M.rev k = k) (i : Fin N) : ((toFin M N).rev i : ℕ) = M.rev i := by
  rw [toFin, dite_eq_left_of_eq_true (eq_true hN)]
  exact CombinatorialMap.apply_rev_comap i

/-- Read on `Fin N`, the darts are those of `M`. -/
theorem mem_darts_toFin_iff (hN : ∀ k, N ≤ k → M.rev k = k) (i : Fin N) :
    i ∈ (toFin M N).darts ↔ (i : ℕ) ∈ M.darts := by
  show (toFin M N).rev i ≠ i ↔ M.rev i ≠ i
  rw [Ne, Ne, Fin.ext_iff, val_rev_toFin hN]

/-- Read on `Fin N`, the vertices are those of `M`. -/
theorem sameVertex_toFin_iff (hN : ∀ k, N ≤ k → M.rev k = k) (i j : Fin N) :
    (toFin M N).SameVertex i j ↔ M.SameVertex i j := by
  exact finite_sameCycle_iff_of_semiconj Fin.val_injective (val_rot_toFin hN)

/-- Read on `Fin N`, the faces are those of `M`. -/
theorem sameFace_toFin_iff (hN : ∀ k, N ≤ k → M.rev k = k) (i j : Fin N) :
    (toFin M N).SameFace i j ↔ M.SameFace i j := by
  refine finite_sameCycle_iff_of_semiconj Fin.val_injective fun k => ?_
  show (((toFin M N).rot ((toFin M N).rev k) : Fin N) : ℕ) = M.rot (M.rev k)
  rw [val_rot_toFin hN, val_rev_toFin hN]

/-- The darts of a map that fixes the numbers from `N` on are below `N`. -/
private theorem lt_of_mem_darts (hN : ∀ k, N ≤ k → M.rev k = k) {k : ℕ} (hk : k ∈ M.darts) : k < N := by
  by_contra h
  exact hk (hN k (not_lt.1 h))

/-- The reading on `Fin N` is planar or not whatever the bound `N` above the darts
(`CombinatorialMap.isPlanar_comap_iff`, the smaller reading being the larger one pulled back). -/
theorem isPlanar_toFin_iff_of_le (hN : ∀ k, N ≤ k → M.rev k = k) {N' : ℕ} (hNN' : N ≤ N') :
    (toFin M N').IsPlanar ↔ (toFin M N).IsPlanar := by
  have hN' : ∀ k, N' ≤ k → M.rev k = k := fun k hk => hN k (hNN'.trans hk)
  have hrange : (toFin M N').darts ⊆ Set.range (Fin.castLE hNN') := by
    intro i hi
    have hi' : (i : ℕ) ∈ M.darts := (mem_darts_toFin_iff hN' i).1 hi
    exact ⟨⟨i, lt_of_mem_darts hN hi'⟩, rfl⟩
  have heq : toFin M N = (toFin M N').comap (Fin.castLE hNN') (Fin.castLE_injective hNN') hrange := by
    apply map_ext
    · intro i
      apply Fin.ext
      have h := CombinatorialMap.apply_rot_comap (M := toFin M N') (hf := Fin.castLE_injective hNN')
        (h := hrange) i
      have h2 := congrArg Fin.val h
      rw [Fin.val_castLE, val_rot_toFin hN', Fin.val_castLE] at h2
      rw [val_rot_toFin hN, h2]
    · intro i
      apply Fin.ext
      have h := CombinatorialMap.apply_rev_comap (M := toFin M N') (hf := Fin.castLE_injective hNN')
        (h := hrange) i
      have h2 := congrArg Fin.val h
      rw [Fin.val_castLE, val_rev_toFin hN', Fin.val_castLE] at h2
      rw [val_rev_toFin hN, h2]
  rw [heq, CombinatorialMap.isPlanar_comap_iff]

/-- Inserting an edge with darts below `N` leaves the numbers from `N` on free. -/
theorem rev_insertAt_of_le (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N) {k : ℕ}
    (hk : N ≤ k) : (insertAt M a b y z).rev k = k := by
  unfold insertAt
  split_ifs
  · simp only [CombinatorialMap.insertEdge, Equiv.Perm.mul_apply]
    rw [hN k hk, swap_apply_of_ne_of_ne' (by omega) (by omega)]
  · exact hN k hk

/-- Splitting a vertex with new darts below `N` leaves the numbers from `N` on free. -/
theorem rev_splitAt_of_le (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N) {k : ℕ}
    (hk : N ≤ k) : (splitAt M a b y z).rev k = k := by
  unfold splitAt
  split_ifs
  · exact rev_insertAt_of_le hN ha hb hk
  · simp only [CombinatorialMap.splitVertex, Equiv.Perm.mul_apply]
    rw [hN k hk, swap_apply_of_ne_of_ne' (by omega) (by omega)]
  · exact hN k hk

/-- Read on `Fin N`, inserting an edge is inserting it in the reading. -/
private theorem toFin_insertEdge (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N)
    (hy : y < N) (hz : z < N) {hra : M.rev a = a} {hrb : M.rev b = b} {hab : a ≠ b} {hy' : y ∈ M.darts ∨ y = a}
    {hz' : z ∈ M.darts ∨ z = b} :
    toFin (M.insertEdge a b y z hra hrb hab hy' hz') N =
      (toFin M N).insertEdge ⟨a, ha⟩ ⟨b, hb⟩ ⟨y, hy⟩ ⟨z, hz⟩ (Fin.ext ((val_rev_toFin hN _).trans hra))
        (Fin.ext ((val_rev_toFin hN _).trans hrb)) (fun h => hab (congrArg Fin.val h))
        (hy'.imp (fun h => (mem_darts_toFin_iff hN _).2 h) Fin.ext)
        (hz'.imp (fun h => (mem_darts_toFin_iff hN _).2 h) Fin.ext) := by
  have hN' : ∀ k, N ≤ k → (M.insertEdge a b y z hra hrb hab hy' hz').rev k = k := fun k hk => by
    simp only [CombinatorialMap.insertEdge, Equiv.Perm.mul_apply]
    rw [hN k hk, swap_apply_of_ne_of_ne' (by omega) (by omega)]
  apply map_ext
  · intro i
    apply Fin.ext
    rw [val_rot_toFin hN']
    simp only [CombinatorialMap.insertEdge, Equiv.Perm.mul_apply]
    rw [val_rot_toFin hN, val_swap', val_swap']
  · intro i
    apply Fin.ext
    rw [val_rev_toFin hN']
    simp only [CombinatorialMap.insertEdge, Equiv.Perm.mul_apply]
    rw [val_swap', val_rev_toFin hN]

/-- Read on `Fin N`, splitting a vertex is splitting it in the reading. -/
private theorem toFin_splitVertex (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N)
    (hy : y < N) (hz : z < N) {hra : M.rev a = a} {hrb : M.rev b = b} {hab : a ≠ b} {hy' : y ∈ M.darts}
    {hz' : z ∈ M.darts} :
    toFin (M.splitVertex a b y z hra hrb hab hy' hz') N =
      (toFin M N).splitVertex ⟨a, ha⟩ ⟨b, hb⟩ ⟨y, hy⟩ ⟨z, hz⟩ (Fin.ext ((val_rev_toFin hN _).trans hra))
        (Fin.ext ((val_rev_toFin hN _).trans hrb)) (fun h => hab (congrArg Fin.val h))
        ((mem_darts_toFin_iff hN _).2 hy') ((mem_darts_toFin_iff hN _).2 hz') := by
  have hN' : ∀ k, N ≤ k → (M.splitVertex a b y z hra hrb hab hy' hz').rev k = k := fun k hk => by
    simp only [CombinatorialMap.splitVertex, Equiv.Perm.mul_apply]
    rw [hN k hk, swap_apply_of_ne_of_ne' (by omega) (by omega)]
  apply map_ext
  · intro i
    apply Fin.ext
    rw [val_rot_toFin hN']
    simp only [CombinatorialMap.splitVertex, Equiv.Perm.mul_apply]
    rw [val_rot_toFin hN, val_swap', val_swap', val_swap']
  · intro i
    apply Fin.ext
    rw [val_rev_toFin hN']
    simp only [CombinatorialMap.splitVertex, Equiv.Perm.mul_apply]
    rw [val_swap', val_rev_toFin hN]

/-- Inserting an edge in two corners of one face, or with a new end, keeps the map planar
(`CombinatorialMap.isPlanar_insertEdge`, read on `Fin N`). -/
theorem isPlanar_toFin_insertAt (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N)
    (hM : (toFin M N).IsPlanar) (hyz : y = a ∨ z = b ∨ M.SameFace (M.rev y) (M.rev z)) :
    (toFin (insertAt M a b y z) N).IsPlanar := by
  unfold insertAt
  split_ifs with h
  · obtain ⟨hra, hrb, hab, hy, hz⟩ := h
    have hyN : y < N := by
      rcases hy with hy | rfl
      exacts [lt_of_mem_darts hN hy, ha]
    have hzN : z < N := by
      rcases hz with hz | rfl
      exacts [lt_of_mem_darts hN hz, hb]
    rw [toFin_insertEdge hN ha hb hyN hzN]
    refine CombinatorialMap.isPlanar_insertEdge hM ?_
    rcases hyz with rfl | rfl | hf
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ?_)
      rw [sameFace_toFin_iff hN, val_rev_toFin hN, val_rev_toFin hN]
      exact hf
  · exact hM

/-- Splitting a vertex at two of its corners keeps the map planar (`CombinatorialMap.isPlanar_splitVertex`, read on
`Fin N`; when `y = z`, `splitAt` inserts an edge with a new end). -/
theorem isPlanar_toFin_splitAt (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N)
    (hM : (toFin M N).IsPlanar) (hv : M.SameVertex y z) : (toFin (splitAt M a b y z) N).IsPlanar := by
  unfold splitAt
  split_ifs with hyz h
  · subst hyz
    exact isPlanar_toFin_insertAt hN ha hb hM (Or.inr (Or.inl rfl))
  · obtain ⟨hra, hrb, hab, hy, hz⟩ := h
    rw [toFin_splitVertex hN ha hb (lt_of_mem_darts hN hy) (lt_of_mem_darts hN hz)]
    refine CombinatorialMap.isPlanar_splitVertex (fun h => hyz (congrArg Fin.val h)) ?_ hM
    rw [sameVertex_toFin_iff hN]
    exact hv
  · exact hM

end External.DressHuson2004.CNA
