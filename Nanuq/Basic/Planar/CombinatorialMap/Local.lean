module

public import Nanuq.Basic.Planar.CombinatorialMap

/-!
# The darts that splitting a vertex and inserting an edge change

`CombinatorialMap.splitVertex` and `CombinatorialMap.insertEdge` change `rot` at no dart other than the two corners and
the two new darts, and `rev` at no dart other than the two new darts. Stored as tables of `rot` and `rev` (and of
`rot⁻¹`, which changes at the images of these darts), the map changes in a bounded number of entries: this is what the
count of the Circular Network Algorithm charges for these operations (`External.DressHuson2004.stepM`).
-/

@[expose] public noncomputable section

open scoped Classical

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-- Splitting a vertex changes `rot` only at the corners `y`, `z` and the new darts `a`, `b`. -/
theorem splitVertex_rot_apply_of_ne {a b y z : D} (ha : M.rev a = a) (hb : M.rev b = b) (hab : a ≠ b)
    (hy : y ∈ M.darts) (hz : z ∈ M.darts) {d : D} (hdy : d ≠ y) (hdz : d ≠ z) (hda : d ≠ a) (hdb : d ≠ b) :
    (M.splitVertex a b y z ha hb hab hy hz).rot d = M.rot d := by
  simp [splitVertex, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdy hdb,
    Equiv.swap_apply_of_ne_of_ne hdz hda, Equiv.swap_apply_of_ne_of_ne hdy hdz]

/-- Splitting a vertex changes `rev` only at the new darts `a`, `b`. -/
theorem splitVertex_rev_apply_of_ne {a b y z : D} (ha : M.rev a = a) (hb : M.rev b = b) (hab : a ≠ b)
    (hy : y ∈ M.darts) (hz : z ∈ M.darts) {d : D} (hda : d ≠ a) (hdb : d ≠ b) :
    (M.splitVertex a b y z ha hb hab hy hz).rev d = M.rev d := by
  have h₁ : M.rev d ≠ a := fun h => hda (by rw [← M.rev_rev d, h, ha])
  have h₂ : M.rev d ≠ b := fun h => hdb (by rw [← M.rev_rev d, h, hb])
  simp [splitVertex, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Inserting an edge changes `rot` only at the corners `y`, `z` and the new darts `a`, `b`. -/
theorem insertEdge_rot_apply_of_ne {a b y z : D} (ha : M.rev a = a) (hb : M.rev b = b) (hab : a ≠ b)
    (hy : y ∈ M.darts ∨ y = a) (hz : z ∈ M.darts ∨ z = b) {d : D} (hdy : d ≠ y) (hdz : d ≠ z) (hda : d ≠ a)
    (hdb : d ≠ b) :
    (M.insertEdge a b y z ha hb hab hy hz).rot d = M.rot d := by
  simp [insertEdge, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdz hdb,
    Equiv.swap_apply_of_ne_of_ne hdy hda]

/-- Inserting an edge changes `rev` only at the new darts `a`, `b`. -/
theorem insertEdge_rev_apply_of_ne {a b y z : D} (ha : M.rev a = a) (hb : M.rev b = b) (hab : a ≠ b)
    (hy : y ∈ M.darts ∨ y = a) (hz : z ∈ M.darts ∨ z = b) {d : D} (hda : d ≠ a) (hdb : d ≠ b) :
    (M.insertEdge a b y z ha hb hab hy hz).rev d = M.rev d := by
  have h₁ : M.rev d ≠ a := fun h => hda (by rw [← M.rev_rev d, h, ha])
  have h₂ : M.rev d ≠ b := fun h => hdb (by rw [← M.rev_rev d, h, hb])
  simp [insertEdge, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

end CombinatorialMap
