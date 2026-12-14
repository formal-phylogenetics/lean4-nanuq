module

public import Nanuq.External.DressHuson2004.Correctness.Basic

/-!
# Maps on `ℕ` read on `Fin N`

The algorithm keeps its map on the darts `ℕ`, and the theorems of `Nanuq/Basic/Planar/CombinatorialMap.lean` that count
vertices, edges and faces need a finite type of darts. When no number from `N` on is a dart, the map read on `Fin N`
(`toFin`) has the same rotation, reversal, vertices and faces, and the two operations of Algorithm 3 commute with this
reading. Inserting an edge in two corners of one face and splitting a vertex keep it planar.

* `val_rot_toFin`, `val_rev_toFin`, `sameVertex_toFin_iff`, `sameFace_toFin_iff`: the reading on `Fin N`.
* `isPlanar_toFin_iff_of_le`: the reading does not depend on the bound.
* `rev_insertAt_of_le`, `rev_splitAt_of_le`: Algorithm 3's operations take their new darts below the bound.
* `isPlanar_toFin_insertAt`, `isPlanar_toFin_splitAt`: they keep the map planar
  (`CombinatorialMap.eulerGenus_insertEdge`, `CombinatorialMap.eulerGenus_splitVertex`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

variable {M : CombinatorialMap ℕ} {N : ℕ}

/-- Read on `Fin N`, the rotation is that of `M`. -/
theorem val_rot_toFin (hN : ∀ k, N ≤ k → M.rev k = k) (i : Fin N) : ((toFin M N).rot i : ℕ) = M.rot i := by
  sorry

/-- Read on `Fin N`, the reversal is that of `M`. -/
theorem val_rev_toFin (hN : ∀ k, N ≤ k → M.rev k = k) (i : Fin N) : ((toFin M N).rev i : ℕ) = M.rev i := by
  sorry

/-- Read on `Fin N`, the darts are those of `M`. -/
theorem mem_darts_toFin_iff (hN : ∀ k, N ≤ k → M.rev k = k) (i : Fin N) :
    i ∈ (toFin M N).darts ↔ (i : ℕ) ∈ M.darts := by
  sorry

/-- Read on `Fin N`, the vertices are those of `M`. -/
theorem sameVertex_toFin_iff (hN : ∀ k, N ≤ k → M.rev k = k) (i j : Fin N) :
    (toFin M N).SameVertex i j ↔ M.SameVertex i j := by
  sorry

/-- Read on `Fin N`, the faces are those of `M`. -/
theorem sameFace_toFin_iff (hN : ∀ k, N ≤ k → M.rev k = k) (i j : Fin N) :
    (toFin M N).SameFace i j ↔ M.SameFace i j := by
  sorry

/-- The reading on `Fin N` is planar or not whatever the bound `N` above the darts
(`CombinatorialMap.isPlanar_comap_iff`, the smaller reading being the larger one pulled back). -/
theorem isPlanar_toFin_iff_of_le (hN : ∀ k, N ≤ k → M.rev k = k) {N' : ℕ} (hNN' : N ≤ N') :
    (toFin M N').IsPlanar ↔ (toFin M N).IsPlanar := by
  sorry

/-- Inserting an edge with darts below `N` leaves the numbers from `N` on free. -/
theorem rev_insertAt_of_le (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N) {k : ℕ}
    (hk : N ≤ k) : (insertAt M a b y z).rev k = k := by
  sorry

/-- Splitting a vertex with new darts below `N` leaves the numbers from `N` on free. -/
theorem rev_splitAt_of_le (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N) {k : ℕ}
    (hk : N ≤ k) : (splitAt M a b y z).rev k = k := by
  sorry

/-- Inserting an edge in two corners of one face, or with a new end, keeps the map planar
(`CombinatorialMap.isPlanar_insertEdge`, read on `Fin N`). -/
theorem isPlanar_toFin_insertAt (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N)
    (hM : (toFin M N).IsPlanar) (hyz : y = a ∨ z = b ∨ M.SameFace (M.rev y) (M.rev z)) :
    (toFin (insertAt M a b y z) N).IsPlanar := by
  sorry

/-- Splitting a vertex at two of its corners keeps the map planar (`CombinatorialMap.isPlanar_splitVertex`, read on
`Fin N`; when `y = z`, `splitAt` inserts an edge with a new end). -/
theorem isPlanar_toFin_splitAt (hN : ∀ k, N ≤ k → M.rev k = k) {a b y z : ℕ} (ha : a < N) (hb : b < N)
    (hM : (toFin M N).IsPlanar) (hv : M.SameVertex y z) : (toFin (splitAt M a b y z) N).IsPlanar := by
  sorry

end External.DressHuson2004.CNA
