module

public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Successor, predecessor and opposite in `Fin m`

The values of `i + 1`, `i - 1`, `-i` and `-1` in `Fin m` for any `m ≠ 0`, as natural numbers: Mathlib states them for
`Fin (n + 1)` (`Fin.val_add_one`, `Fin.coe_neg_one`). The positions of the attachments around a cycle of a network are
read in `Fin m`.
-/

@[expose] public section

namespace Fin

variable {m : ℕ} [NeZero m]

/-- The successor of `i` in `Fin m` is the next number, or `0` after `m - 1`. -/
theorem val_add_one_of_neZero (i : Fin m) : (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := by
  rw [Fin.val_add, Fin.val_one']
  have := i.isLt
  rcases Nat.lt_or_ge 1 m with hm | hm
  · rw [Nat.mod_eq_of_lt hm]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · have hm1 : m = 1 := by have := Nat.pos_of_neZero m; omega
    subst hm1
    simp

/-- The successor of `i` in `Fin m` is the next number if it is below `m`, and `0` otherwise. -/
theorem val_add_one_of_neZero' (i : Fin m) : (i + 1).val = if i.val + 1 < m then i.val + 1 else 0 := by
  rw [val_add_one_of_neZero]
  have := i.isLt
  split_ifs <;> omega

/-- The successor of `i` in `Fin m` is the next number, or `0` after `-1 = m - 1`. -/
theorem add_one_cases (i : Fin m) : (i.val + 1 < m ∧ (i + 1).val = i.val + 1) ∨ (i.val + 1 = m ∧ i = -1) := by
  rcases Nat.lt_or_ge (i.val + 1) m with h | h
  · left
    refine ⟨h, ?_⟩
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt h]
  · right
    have hi : i.val + 1 = m := by have := i.isLt; omega
    refine ⟨hi, ?_⟩
    rw [eq_neg_iff_add_eq_zero, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod, hi, Nat.mod_self]
    rfl

/-- `-1 = m - 1` in `Fin m`. -/
theorem val_neg_one_of_neZero : (-1 : Fin m).val = m - 1 := by
  rcases add_one_cases (-1 : Fin m) with ⟨h, h'⟩ | ⟨h, -⟩
  · rw [neg_add_cancel] at h'
    simp at h'
  · omega

/-- The predecessor of `i` in `Fin m` is the previous number, or `m - 1` before `0`. -/
theorem val_sub_one_of_neZero (i : Fin m) : (i - 1).val = if i.val = 0 then m - 1 else i.val - 1 := by
  have h := val_add_one_of_neZero (i - 1)
  rw [sub_add_cancel] at h
  have := (i - 1).isLt
  have := i.isLt
  split_ifs at h ⊢ with h₁ h₂ h₂ <;> omega

/-- The opposite of `i` in `Fin m` is `m - i`, or `0` at `0`. -/
theorem val_neg_of_neZero (i : Fin m) : (-i).val = if i.val = 0 then 0 else m - i.val := by
  rw [Fin.val_neg]
  simp only [Fin.ext_iff, Fin.val_zero]

end Fin
