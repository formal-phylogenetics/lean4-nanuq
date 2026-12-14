module

public import Nanuq.External.DressHuson2004.Correctness.Basic

/-!
# Walks of a map and the sides of its splits

Walks of a map on `ℕ` as lists of darts (`DartWalk`), and a labelling `Φ` of the darts by sets of colours that is
constant at each vertex and changes by the colour of an edge across it: along a walk `Φ` changes by the colours of its
edges, so a walk has at least as many edges as colours separate its ends, and a walk with exactly that many edges uses
each of these colours once and no other (the proof of Theorem 1 of Dress and Huson, "any path `P` from `v` to `w`,
shortest or not, must use all colors from `C(v, w)`").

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

/-- Two walks with a common end join. -/
theorem DartWalk.append {a b c : ℕ} {w w' : List ℕ} (hw : DartWalk M a w b) (hw' : DartWalk M b w' c) :
    DartWalk M a (w ++ w') c := by
  sorry

/-- A walk read backwards, through the reversed darts. -/
theorem DartWalk.reverse {a b : ℕ} {w : List ℕ} (hw : DartWalk M a w b) :
    DartWalk M b (w.reverse.map M.rev) a := by
  sorry

/-- A walk starts at any dart of its first vertex. -/
theorem DartWalk.congr_left {a a' b : ℕ} {w : List ℕ} (h : M.SameVertex a' a) (hw : DartWalk M a w b) :
    DartWalk M a' w b := by
  sorry

/-- A walk ends at any dart of its last vertex. -/
theorem DartWalk.congr_right {a b b' : ℕ} {w : List ℕ} (h : M.SameVertex b b') (hw : DartWalk M a w b) :
    DartWalk M a w b' := by
  sorry

/-- The darts of a walk are darts. -/
theorem DartWalk.mem_darts {a b : ℕ} {w : List ℕ} (hw : DartWalk M a w b) {k : ℕ} (hk : k ∈ w) : k ∈ M.darts := by
  sorry

/-! ### Sides along walks -/

variable {α : Type*} [DecidableEq α] {Φ : ℕ → Finset α} {col : ℕ → Option α}

/-- A labelling constant along the rotation at darts is constant on vertices. -/
theorem phi_eq_of_sameVertex (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k) {a b : ℕ} (ha : a ∈ M.darts)
    (hab : M.SameVertex a b) : Φ b = Φ a := by
  sorry

/-- Along a walk, the labelling changes by the colours of its darts. -/
theorem DartWalk.symmDiff_phi (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k)
    (hrev : ∀ k ∈ M.darts, Φ (M.rev k) = symmDiff (Φ k) (col k).toFinset) {a b : ℕ} {w : List ℕ}
    (ha : a ∈ M.darts) (hw : DartWalk M a w b) :
    symmDiff (Φ a) (Φ b) = (w.map fun k => (col k).toFinset).foldr symmDiff ∅ := by
  sorry

/-- A walk has at least as many darts as colours separate its ends, when each dart has a colour. -/
theorem DartWalk.card_symmDiff_le (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k)
    (hrev : ∀ k ∈ M.darts, Φ (M.rev k) = symmDiff (Φ k) (col k).toFinset) (hcol : ∀ k ∈ M.darts, (col k).isSome)
    {a b : ℕ} {w : List ℕ} (ha : a ∈ M.darts) (hw : DartWalk M a w b) : (symmDiff (Φ a) (Φ b)).card ≤ w.length := by
  sorry

/-- A walk with exactly as many darts as colours separate its ends uses each of these colours once, and no other. -/
theorem DartWalk.nodup_of_length_eq (hrot : ∀ k ∈ M.darts, Φ (M.rot k) = Φ k)
    (hrev : ∀ k ∈ M.darts, Φ (M.rev k) = symmDiff (Φ k) (col k).toFinset) (hcol : ∀ k ∈ M.darts, (col k).isSome)
    {a b : ℕ} {w : List ℕ} (ha : a ∈ M.darts) (hw : DartWalk M a w b)
    (hlen : w.length = (symmDiff (Φ a) (Φ b)).card) :
    (w.map col).Nodup ∧ ∀ c, some c ∈ w.map col ↔ c ∈ symmDiff (Φ a) (Φ b) := by
  sorry

end External.DressHuson2004.CNA
