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
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X}
  {s : Split X}

/-- **The outer face after the step.** -/
theorem outer_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∃ seg, OuterFace σ (insert s T) (step σ st s) seg := by
  sorry

/-- **The bounded faces after the step are parallelograms.** -/
theorem bounded_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ¬ (step σ st s).map.SameFace (leafAt σ (step σ st s) 0) k →
      IsQuad (step σ st s) k := by
  sorry

end External.DressHuson2004.CNA
