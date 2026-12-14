module

public import Nanuq.External.DressHuson2004.Correctness.Path

/-!
# The step of the induction: darts, colours, simplicity, planarity and the number of darts

One step of Algorithm 4 (`step`: Algorithms 2 and 3 for the split `s`) keeps the parts of the invariant `Inv` that
concern the darts and their colours, the simple graph and planarity. A split compatible with all others colours a
single edge: `s` when `g = 1`, and the others are not on the path, which carries the splits incompatible with `s`
(`PathFacts.color_iff`), so they get no copy. The step adds `4g - 2` darts, one rung `f_{j+1}` for
each `j < g` and one copy `e'_{j+1}` for each `j + 1 < g`, where `g - 1` splits of `T` are incompatible with `s`
(`PathFacts.length`), so that the count `2(|Σ| + |incPairs T|)` goes on (the count of the proof of Lemma 3: "the path
`P` computed in Algorithm 4 contains precisely one edge for each processed split `S_i` that is incompatible with the
current split `S_t`").

The vertices after the ladder are those of `sameVertex_ladder_iff`. No new edge is a loop: a rung joins `u_{j+1}` to
`u'_{j+1}`, a copy joins `u'_{j+1}` to `u'_{j+2}`, and an old edge keeps ends over different vertices. No two edges are
parallel: two old edges were not, a rung is the only edge between `u_{j+1}` and `u'_{j+1}`, and an edge parallel to the
copy `e'_{j+1}` would be an edge `l` at `u_{j+1}` to `u_{j+2}`, which `PathFacts.chord` excludes. Planarity is
`isPlanar_toFin_ladder`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X}
  {s : Split X}

/-- The darts after the step are below the new counter. -/
theorem lt_next_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, k < (step σ st s).next := by
  sorry

/-- Each dart after the step has a colour, `s` for the rungs, that of `e_{j+1}` for the copy `e'_{j+1}`. -/
theorem color_mem_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ∃ c, (step σ st s).color k = some c ∧ c ∈ withTrivial (insert s T) := by
  sorry

/-- The two darts of an edge have its colour after the step. -/
theorem color_rev_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, (step σ st s).color ((step σ st s).map.rev k) = (step σ st s).color k := by
  sorry

/-- The edges `f_x` of the labelled vertices stay, alone at their vertices, with their colours: "Algorithm 3 changes
only the inner vertices of the path". -/
theorem leaf_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) (x : X) :
    (step σ st s).leaf x ∈ (step σ st s).map.darts ∧
      (step σ st s).map.rot ((step σ st s).leaf x) = (step σ st s).leaf x ∧
      (step σ st s).color ((step σ st s).leaf x) = trivialSplit x := by
  sorry

/-- No edge is a loop after the step. -/
theorem no_loop_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ¬ (step σ st s).map.SameVertex k ((step σ st s).map.rev k) := by
  sorry

/-- No two edges are parallel after the step. -/
theorem no_multi_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ∀ k' ∈ (step σ st s).map.darts, (step σ st s).map.SameVertex k k' →
      (step σ st s).map.SameVertex ((step σ st s).map.rev k) ((step σ st s).map.rev k') → k = k' := by
  sorry

/-- A split compatible with all others colours a single edge after the step: the new split when `g = 1`, the rung
`f_1`; the other splits compatible with `s` are not on the path and get no copy. -/
theorem single_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ∀ k' ∈ (step σ st s).map.darts, (step σ st s).color k' = (step σ st s).color k →
      (∀ c, (step σ st s).color k = some c → ∀ t ∈ insert s T, c.Compatible t) →
      k' = k ∨ k' = (step σ st s).map.rev k := by
  sorry

/-- The map stays planar (`isPlanar_toFin_ladder`). -/
theorem planar_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    (toFin (step σ st s).map (step σ st s).next).IsPlanar := by
  sorry

/-- The number of darts after the step: `4g - 2` more, for one more split and `g - 1` more incompatible pairs each
way. -/
theorem ncard_darts_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    (step σ st s).map.darts.ncard = 2 * ((withTrivial (insert s T)).ncard + (incPairs (insert s T)).ncard) := by
  sorry

end External.DressHuson2004.CNA
