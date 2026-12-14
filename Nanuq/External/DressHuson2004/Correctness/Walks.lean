module

public import Nanuq.External.DressHuson2004.Correctness.Basic

/-!
# Walks of a map and the sides of its splits

Walks of a map on `ℕ` as lists of darts (`DartWalk`), and a labelling `Φ` of the darts by sets of colours that is
constant at each vertex and changes by the colour of an edge across it: along a walk `Φ` changes by the colours of its
edges, so a walk has at least as many edges as colours separate its ends, and a walk with exactly that many edges uses
each of these colours once and no other. The proof of Theorem 1 of Dress and Huson says the first of a splits graph
with an isometric colouring ("any path `P` from `v` to `w`, shortest or not, must use all colors from `C(v, w)`"); here
both follow from `Φ`, and give the isometric colouring in the proof of Theorem 3 in place of the source's "by
induction" (the departure is described at `Sides`).

* `DartWalk.append`, `DartWalk.reverse`, `DartWalk.congr_left`, `DartWalk.congr_right`: walks join, reverse, and start
  or end at any dart of their end vertices.
* `phi_eq_of_sameVertex`: `Φ` is constant on vertices.
* `DartWalk.symmDiff_phi`: along a walk, `Φ` changes by the colours of its darts.
* `DartWalk.card_symmDiff_le`, `DartWalk.nodup_of_length_eq`: a walk is at least as long as the number of colours
  separating its ends; one exactly as long uses each of them once.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

variable {M : CombinatorialMap ℕ}

/-! ### Walks -/

/-- The reverse of a dart is a dart. -/
private theorem rev_mem_darts {k : ℕ} (hk : k ∈ M.darts) : M.rev k ∈ M.darts := fun h =>
  hk (by rw [M.rev_rev] at h; exact h.symm)

/-- A walk starts at any dart of its first vertex. -/
private theorem dartWalk_congr_left {a a' b : ℕ} {w : List ℕ} (h : M.SameVertex a' a) (hw : DartWalk M a w b) :
    DartWalk M a' w b := by
  cases w with
  | nil => exact Equiv.Perm.SameCycle.trans h hw
  | cons k w => exact ⟨hw.1, Equiv.Perm.SameCycle.trans h hw.2.1, hw.2.2⟩

/-- Two walks with a common end join. -/
theorem DartWalk.append {a b c : ℕ} {w w' : List ℕ} (hw : DartWalk M a w b) (hw' : DartWalk M b w' c) :
    DartWalk M a (w ++ w') c := by
  induction w generalizing a with
  | nil => exact dartWalk_congr_left hw hw'
  | cons k w ih => exact ⟨hw.1, hw.2.1, ih hw.2.2⟩

/-- A walk read backwards, through the reversed darts. -/
theorem DartWalk.reverse {a b : ℕ} {w : List ℕ} (hw : DartWalk M a w b) :
    DartWalk M b (w.reverse.map M.rev) a := by
  induction w generalizing a with
  | nil => exact Equiv.Perm.SameCycle.symm hw
  | cons k w ih =>
    obtain ⟨hk, hak, hw⟩ := hw
    rw [List.reverse_cons, List.map_append]
    refine DartWalk.append (ih hw) ⟨rev_mem_darts hk, Equiv.Perm.SameCycle.refl _ _, ?_⟩
    show M.SameVertex (M.rev (M.rev k)) a
    rw [M.rev_rev]
    exact Equiv.Perm.SameCycle.symm hak

/-- A walk starts at any dart of its first vertex. -/
theorem DartWalk.congr_left {a a' b : ℕ} {w : List ℕ} (h : M.SameVertex a' a) (hw : DartWalk M a w b) :
    DartWalk M a' w b := by
  exact dartWalk_congr_left h hw

/-- A walk ends at any dart of its last vertex. -/
theorem DartWalk.congr_right {a b b' : ℕ} {w : List ℕ} (h : M.SameVertex b b') (hw : DartWalk M a w b) :
    DartWalk M a w b' := by
  induction w generalizing a with
  | nil => exact Equiv.Perm.SameCycle.trans hw h
  | cons k w ih => exact ⟨hw.1, hw.2.1, ih hw.2.2⟩

/-- The darts of a walk are darts. -/
theorem DartWalk.mem_darts {a b : ℕ} {w : List ℕ} (hw : DartWalk M a w b) {k : ℕ} (hk : k ∈ w) : k ∈ M.darts := by
  induction w generalizing a with
  | nil => exact absurd hk List.not_mem_nil
  | cons k' w ih =>
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hw.1
    · exact ih hw.2.2 hk

/-! ### Sides along walks -/

variable {α : Type*} [DecidableEq α] {Φ : ℕ → Finset α} {col : ℕ → Option α}

omit [DecidableEq α] in
/-- The powers of the rotation keep the darts and a labelling constant along the rotation at darts. -/
private theorem phi_zpow (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k) (i : ℤ) :
    ∀ x ∈ M.darts, (M.rot ^ i) x ∈ M.darts ∧ Φ ((M.rot ^ i) x) = Φ x := by
  induction i using Int.induction_on with
  | zero => exact fun x hx => ⟨hx, rfl⟩
  | succ i ih =>
    intro x hx
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    obtain ⟨h1, h2⟩ := ih (M.rot x) (M.rot_mem_darts_iff.2 hx)
    exact ⟨h1, h2.trans (hrot x hx)⟩
  | pred i ih =>
    intro x hx
    have hinv : M.rot (M.rot⁻¹ x) = x := Equiv.apply_symm_apply M.rot x
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    have hx' : M.rot⁻¹ x ∈ M.darts := M.rot_mem_darts_iff.1 (by rwa [hinv])
    obtain ⟨h1, h2⟩ := ih _ hx'
    refine ⟨h1, h2.trans ?_⟩
    have := hrot _ hx'
    rw [hinv] at this
    exact this.symm

/-- A symmetric difference with a singleton removes or adds the point. -/
private theorem card_singleton_symmDiff (c : α) (F : Finset α) :
    (c ∈ F → symmDiff {c} F = F.erase c) ∧ (c ∉ F → symmDiff {c} F = insert c F) := by
  constructor <;> intro hc <;> ext x <;> by_cases hx : x = c <;> simp_all [Finset.mem_symmDiff]

/-- Folding symmetric differences of the colours of a list: at most as many colours as entries, and exactly as many
only when the entries are distinct, the colours being then those of the list. -/
private theorem foldr_symmDiff_aux (l : List (Option α)) (hl : ∀ o ∈ l, o.isSome) :
    ((l.map Option.toFinset).foldr symmDiff ∅).card ≤ l.length ∧
      (((l.map Option.toFinset).foldr symmDiff ∅).card = l.length →
        l.Nodup ∧ ∀ c, some c ∈ l ↔ c ∈ (l.map Option.toFinset).foldr symmDiff ∅) := by
  induction l with
  | nil => simp
  | cons o l ih =>
    obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 (hl o List.mem_cons_self)
    obtain ⟨ih1, ih2⟩ := ih fun o ho => hl o (List.mem_cons_of_mem _ ho)
    set F := (l.map Option.toFinset).foldr symmDiff ∅ with hF
    simp only [List.map_cons, List.foldr_cons, Option.toFinset_some, List.length_cons]
    by_cases hc : c ∈ F
    · rw [(card_singleton_symmDiff c F).1 hc, Finset.card_erase_of_mem hc]
      exact ⟨by omega, fun h => by omega⟩
    · rw [(card_singleton_symmDiff c F).2 hc, Finset.card_insert_of_notMem hc]
      refine ⟨by omega, fun h => ?_⟩
      obtain ⟨hnd, hmem⟩ := ih2 (by omega)
      refine ⟨List.nodup_cons.2 ⟨fun h' => hc ((hmem c).1 h'), hnd⟩, fun c' => ?_⟩
      rw [List.mem_cons, Finset.mem_insert, hmem c', Option.some_inj]

set_option linter.unusedSectionVars false in
/-- A labelling constant along the rotation at darts is constant on vertices. -/
theorem phi_eq_of_sameVertex (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k) {a b : ℕ} (ha : a ∈ M.darts)
    (hab : M.SameVertex a b) : Φ b = Φ a := by
  obtain ⟨i, rfl⟩ := hab
  exact (phi_zpow hrot i a ha).2

/-- Along a walk, the labelling changes by the colours of its darts. -/
theorem DartWalk.symmDiff_phi (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k)
    (hrev : ∀ k ∈ M.darts, Φ (M.rev k) = symmDiff (Φ k) (col k).toFinset) {a b : ℕ} {w : List ℕ}
    (ha : a ∈ M.darts) (hw : DartWalk M a w b) :
    symmDiff (Φ a) (Φ b) = (w.map fun k => (col k).toFinset).foldr symmDiff ∅ := by
  induction w generalizing a with
  | nil =>
    rw [phi_eq_of_sameVertex hrot ha hw]
    simp
  | cons k w ih =>
    obtain ⟨hk, hak, hw⟩ := hw
    have h2 := ih (rev_mem_darts hk) hw
    rw [hrev k hk, phi_eq_of_sameVertex hrot ha hak] at h2
    rw [List.map_cons, List.foldr_cons, ← h2, symmDiff_comm (Φ a) (col k).toFinset, symmDiff_assoc,
      symmDiff_symmDiff_cancel_left]

/-- A walk has at least as many darts as colours separate its ends, when each dart has a colour. -/
theorem DartWalk.card_symmDiff_le (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k)
    (hrev : ∀ k ∈ M.darts, Φ (M.rev k) = symmDiff (Φ k) (col k).toFinset) (hcol : ∀ k ∈ M.darts, (col k).isSome)
    {a b : ℕ} {w : List ℕ} (ha : a ∈ M.darts) (hw : DartWalk M a w b) : (symmDiff (Φ a) (Φ b)).card ≤ w.length := by
  have h := (foldr_symmDiff_aux (w.map col) fun o ho => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    exact hcol k (hw.mem_darts hk)).1
  rw [List.map_map, List.length_map] at h
  rw [hw.symmDiff_phi hrot hrev ha]
  exact h

/-- A walk with exactly as many darts as colours separate its ends uses each of these colours once, and no other. -/
theorem DartWalk.nodup_of_length_eq (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k)
    (hrev : ∀ k ∈ M.darts, Φ (M.rev k) = symmDiff (Φ k) (col k).toFinset) (hcol : ∀ k ∈ M.darts, (col k).isSome)
    {a b : ℕ} {w : List ℕ} (ha : a ∈ M.darts) (hw : DartWalk M a w b)
    (hlen : w.length = (symmDiff (Φ a) (Φ b)).card) :
    (w.map col).Nodup ∧ ∀ c, some c ∈ w.map col ↔ c ∈ symmDiff (Φ a) (Φ b) := by
  have h := (foldr_symmDiff_aux (w.map col) fun o ho => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    exact hcol k (hw.mem_darts hk)).2
  rw [List.map_map, List.length_map] at h
  rw [hw.symmDiff_phi hrot hrev ha] at hlen ⊢
  exact h hlen.symm

end External.DressHuson2004.CNA
