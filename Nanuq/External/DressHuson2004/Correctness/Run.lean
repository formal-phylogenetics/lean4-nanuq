module

public import Nanuq.External.DressHuson2004.Correctness.StepBasic
public import Nanuq.External.DressHuson2004.Correctness.StepFaces
public import Nanuq.External.DressHuson2004.Correctness.StepSides

/-!
# The induction of Algorithm 4

The source's induction ("By induction. Algorithm 1 starts the induction"): the star of Algorithm 1 satisfies the
invariant `Inv` with no nontrivial split (`inv_star`); each step keeps it (`inv_step`, from `Nanuq/External/
DressHuson2004/Correctness/StepBasic.lean`, `StepFaces.lean` and `StepSides.lean`); so the output of Algorithm 4
satisfies it for the splits of the order of processing (`inv_run`). The rest of this module reads off the invariant
what the theorems of `Correctness.lean` and NANUQ's Lemma 28 use.

* `inv_star`: the star has the darts `0, …, 2n - 1`, the edges `f_i` of darts `2i`, `2i + 1`, one face
  `0, 1, 2, …, 2n - 1` (`face (2i) = 2i + 1`, `face (2i + 1) = 2i + 2`), with empty pieces between the labelled
  vertices; its sides are `{x₁}|X - {x₁}` at `v₀` and `{x}|X - {x}` with it at `λ(x)`, `x ≠ x₁`; it is planar
  (one face, `n + 1` vertices, `n` edges).
* `inv_step`, `inv_run`.
* `compatible_of_isTrivialSplit`, `incPairs_withTrivial`: a trivial split is compatible with every split.
* `awaySide_mem`: `S'(x₁)` is a side.
* `Inv.sameFace_leaf`: the edges `f_x` leave the labelled vertices on one face.
* `Inv.exists_color`: every split of `Σ` colours an edge.
* `Inv.outer_compatible`, `Inv.outer_incompatible`: on the outer face, a split compatible with all others has the two
  darts of one edge; any other split has two darts of two edges.
* `Inv.ncard_outerEdges`: the outer face has `|Σ_c| + 2|Σ_i|` edges.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X}

/-! ### The induction -/

/-- **Algorithm 1 starts the induction.** -/
theorem inv_star (h3 : 3 ≤ Fintype.card X) (σ : Fin (Fintype.card X) ≃ X) : Inv σ ∅ (star σ) := by
  sorry

/-- **One step of Algorithm 4 keeps the invariant.** -/
theorem inv_step (h3 : 3 ≤ Fintype.card X) {s : Split X} (hI : Inv σ T st) (hS : StepHyp σ T s) :
    Inv σ (insert s T) (step σ st s) := by
  sorry

/-- **The output of Algorithm 4 satisfies the invariant** for the splits of the order of processing. -/
theorem inv_run (h3 : 3 ≤ Fintype.card X) {S : Set (Split X)} {L : List (Split X)} (hσ : IsCircularFor σ S)
    (hL : IsProcessingOrder σ S L) : Inv σ {s | s ∈ L} (run σ L) := by
  sorry

/-! ### Trivial splits -/

/-- A trivial split is compatible with every split. -/
theorem compatible_of_isTrivialSplit {t : Split X} (ht : IsTrivialSplit t) (c : Split X) :
    c.Compatible t ∧ t.Compatible c := by
  sorry

/-- The side `S'(x₁)` of a split avoiding `x₁` is one of its sides. -/
theorem awaySide_mem (h : 0 < Fintype.card X) (σ : Fin (Fintype.card X) ≃ X) (c : Split X) : awaySide σ c ∈ c.val := by
  sorry

/-- Adding the trivial splits adds no incompatible pair. -/
theorem incPairs_withTrivial (T : Set (Split X)) : incPairs (withTrivial T) = incPairs T := by
  sorry

/-! ### Reading the invariant -/

/-- The edges `f_x` leave the labelled vertices on one face, the outer face. -/
theorem Inv.sameFace_leaf (hI : Inv σ T st) (x y : X) : st.map.SameFace (st.leaf x) (st.leaf y) := by
  sorry

/-- Every split of `Σ` colours an edge. -/
theorem Inv.exists_color (hI : Inv σ T st) {c : Split X} (hc : c ∈ withTrivial T) :
    ∃ k ∈ st.map.darts, st.color k = some c := by
  sorry

/-- On the outer face, a split compatible with all others has exactly the two darts of one edge. -/
theorem Inv.outer_compatible (hI : Inv σ T st) {c : Split X} (hc : c ∈ withTrivial T)
    (hcomp : ∀ t ∈ withTrivial T, c.Compatible t) :
    ∃ k, {k' | k' ∈ st.map.darts ∧ st.map.SameFace (leafAt σ st 0) k' ∧ st.color k' = some c} = {k, st.map.rev k} := by
  sorry

/-- On the outer face, a split incompatible with another has exactly two darts, of two different edges. -/
theorem Inv.outer_incompatible (hI : Inv σ T st) {c : Split X} (hc : c ∈ withTrivial T)
    (hinc : ∃ t ∈ withTrivial T, ¬ c.Compatible t) :
    ∃ k k', k' ≠ k ∧ k' ≠ st.map.rev k ∧
      {k'' | k'' ∈ st.map.darts ∧ st.map.SameFace (leafAt σ st 0) k'' ∧ st.color k'' = some c} = {k, k'} := by
  sorry

/-- **The outer face has `|Σ_c| + 2|Σ_i|` edges**, as sets of two darts. -/
theorem Inv.ncard_outerEdges (hI : Inv σ T st) :
    {e : Set ℕ | ∃ k ∈ st.map.darts, st.map.SameFace (leafAt σ st 0) k ∧ e = {k, st.map.rev k}}.ncard =
      {c | c ∈ withTrivial T ∧ ∀ t ∈ withTrivial T, c.Compatible t}.ncard +
        2 * {c | c ∈ withTrivial T ∧ ∃ t ∈ withTrivial T, ¬ c.Compatible t}.ncard := by
  sorry

end External.DressHuson2004.CNA
