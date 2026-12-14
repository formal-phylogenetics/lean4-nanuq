module

public import Nanuq.External.DressHuson2004.Correctness.Path

/-!
# The step of the induction: the isometric colouring and the blobs

One step of Algorithm 4 keeps the sides of the splits (`Sides`), so the colouring stays isometric: the source's proof
of Theorem 3, "Claim: `G_t` is a splits graph with isometric coloring". It also keeps the blobs of NANUQ's Lemma 28:
"Then any two edges colored by the same split lie in the same blob, as do frontier edges coloring incompatible
splits".

## The sides after the ladder

The side `S'(x₁)` of `s` holds exactly the vertices `u_1, …, u_g` of the path and the labelled vertices `λ(x_p), …,
λ(x_q)`: the splits being processed by decreasing `|S'(x₁)|`, the darts at `u_{j+1}` between `rev d_j` and `d_{j+1}`
are the edges `f_x`, `x_p < x < x_q` (`PathFacts.skip`, `PathFacts.aleaf`). The new sides `Φ'` are those of the vertex
of `M` below (`u_{j+1}` for `u'_{j+1}`), with `s` added on that side. Every edge then changes `Φ'` by its colour. A walk
with as many edges as splits separate its ends (the source: "Consider the set of shortest paths `U` from `v` to `w` in
`G_{t-1}`") is found in three cases:

* both ends off `S'(x₁)`: a shortest walk of `G_{t-1}` between the vertices below meets no labelled vertex `λ(x)` in its
  inside, and moves to the copy (`u'_j` for `u_j`, `e'_j` for `e_j`, the edges `l` at `u'_j`);
* both ends in `S'(x₁)`: along the path `P`, whose colours are distinct (`PathFacts.color_nodup`), and the edges `f_x`;
* one end `v` in `S'(x₁)` and one `w` off it: a shortest walk of `G_{t-1}` from `v` to the vertex below `w` leaves
  `S'(x₁)` last at some `u_k`; replace its part up to `u_k` by the path `P` (the source: "alter it to run along `P` from
  where it originally first meets `P` to where it last leaves `P`") and insert the rung `f_k` ("by inserting an edge of
  color `S_t` into `R` appropriately, we obtain a shortest path from `v` to `w` in `G_t`").

## The blobs after the ladder

Off the labelled vertices `λ(x_p), …, λ(x_q)`, the map before the step embeds in the map after it, `u_j` to `u'_j`
(`d_j` to `γ_{j-1}`, `rev d_j` to `δ_{j-1}` for `1 ≤ j < g`, the other darts fixed), keeping rotations up to the new
darts and reversals (`sameVertex_ladder_iff`); a cycle never passes a vertex of degree one, so every cycle moves, and
blobs stay blobs. The parallelogram `rev d_{j+1}, α_j, γ_j, β_{j+1}` is a cycle through `e_{j+1}`, its copy and the two
rungs `f_{j+1}`, `f_{j+2}`: it puts the rungs of `s` in one blob, each edge `e_{j+1}` with its copy, and `s` with each
split incompatible with it (`PathFacts.color_mem`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X}
  {s : Split X}

/-- **The sides after the step**: the colouring stays isometric. -/
theorem sides_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∃ Φ, Sides σ (insert s T) (step σ st s) Φ := by
  sorry

/-- **The edges of a split incompatible with another stay in one blob.** -/
theorem blob_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ k ∈ (step σ st s).map.darts, ∀ k' ∈ (step σ st s).map.darts,
      (step σ st s).color k' = (step σ st s).color k →
      (∃ c, (step σ st s).color k = some c ∧ ∃ t ∈ insert s T, ¬ c.Compatible t) →
      DartBlob (step σ st s).map k k' := by
  sorry

/-- **Two incompatible splits colour edges in one blob.** -/
theorem blob_pair_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) :
    ∀ c ∈ insert s T, ∀ c' ∈ insert s T, ¬ c.Compatible c' →
      ∃ k ∈ (step σ st s).map.darts, ∃ k' ∈ (step σ st s).map.darts,
        (step σ st s).color k = some c ∧ (step σ st s).color k' = some c' ∧ DartBlob (step σ st s).map k k' := by
  sorry

end External.DressHuson2004.CNA
