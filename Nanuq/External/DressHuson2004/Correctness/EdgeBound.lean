module

public import Nanuq.External.DressHuson2004.Correctness.Basic
public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork
public import Nanuq.Basic.Planar.Bridge
public import Nanuq.Basic.Planar.Jordan

/-!
# Lemma 3: the lower bound on the edges

The source's Lemma 3, "Any splits graph produced by Algorithm 4 has the minimum number of edges among all splits graphs
whose bounded faces are parallelograms", is proved there by counting the edges of the output only. This module gives
the lower bound for the other plane splits graphs, which the source does not argue: a plane split network representing
`K` whose bounded faces are parallelograms has at least `|K| + |incPairs K|` edges, one per split and two per pair of
incompatible splits. The argument is ours.

## The argument

Let `c ∈ K`, and `A` one of the two sides that deleting the edges of colour `c` leaves
(`External.HusonRuppScornavacca2010.theorem5_5_2`). The edges of colour `c` form a matching (a path `v-u-w` with two
edges of one colour is a shortest path that is not properly coloured), so they have as many ends in `A` as there are of
them.

* `reachable_colorEnds`: the ends in `A` of the edges of colour `c` are joined by walks through such ends, without the
  colour `c`. This is where the parallelograms and the plane are used. Take two such ends `a, a'` in different classes,
  at least distance; their partners `b, b'` across `c`; a shortest walk from `a` to `a'` (inside `A`, which is convex)
  and the corresponding walk from `b` to `b'`, through no other ends; with the two edges `ab`, `a'b'` they form a cycle,
  a polygon of the drawing (`SimpleGraph.PlaneDrawing.exists_isSimple_cycle`), whose bounded region
  (`Polygon.IsSimple.regions_compl`) is a union of bounded faces, parallelograms. The face inside the polygon along
  `ab` has a second edge of colour `c`, opposite to `ab`, whose end in `A` is adjacent to `a` and lies inside the
  polygon; following the faces inside, from edge of colour `c` to the opposite one, reaches `a'b'`, the only other edge
  of colour `c` on the polygon, through ends in `A` adjacent one to the next: `a` and `a'` are in one class.
* `card_colorClass_ge`: a split `c'` incompatible with `c` has labelled vertices in the four classes of the sides of
  `c` and `c'`, so a shortest walk between two of them crosses `c` once and not `c'`: the ends in `A` of the edges of
  colour `c` lie on both sides of `c'`. These ends form a connected graph (`reachable_colorEnds`) in which each edge
  changes the side of one split, its colour; a spanning tree has one edge fewer than vertices, and changes the side of
  every split incompatible with `c`. So `c` colours at least `1 + |{c' ∈ K | c' incompatible with c}|` edges.
* `ncard_add_ncard_incPairs_le`: summing over the colours.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split IsSplitNetwork)

variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W]

/-- Every bounded face is a parallelogram: its boundary is a cycle `a b c d` of four edges, the opposite edges of the
same colour (`External.DressHuson2004.HasParallelogramFaces`, of `Correctness.lean`, which imports this module). -/
def ParallelogramFaces (G : SimpleGraph W) (col : Sym2 W → Split X) (D : G.PlaneDrawing) : Prop :=
  ∀ F ∈ D.faces, F ≠ D.outerFace → ∃ a b c d : W, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d ∧
    (∀ u v, (D.boundary F).Adj u v ↔ s(u, v) = s(a, b) ∨ s(u, v) = s(b, c) ∨ s(u, v) = s(c, d) ∨ s(u, v) = s(d, a)) ∧
    col s(a, b) = col s(c, d) ∧ col s(b, c) = col s(d, a)

/-- The ends of the edges of colour `c`. -/
def colorEnds (G : SimpleGraph W) (col : Sym2 W → Split X) (c : Split X) : Set W :=
  {v | ∃ w, G.Adj v w ∧ col s(v, w) = c}

variable {G : SimpleGraph W} {col : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing} {K : Set (Split X)}

/-- **The ends on one side of a colour class are connected through such ends**, in a plane split network whose bounded
faces are parallelograms. -/
theorem reachable_colorEnds (hS : IsSplitNetwork G col lab K) (hP : ParallelogramFaces G col D) {c : Split X}
    (hc : c ∈ K) {u v : W} (hu : u ∈ colorEnds G col c) (hv : v ∈ colorEnds G col c)
    (huv : (G.deleteEdges {e | col e = c}).Reachable u v) :
    ((G.deleteEdges {e | col e = c}).induce (colorEnds G col c)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  sorry

/-- **A split colours at least one edge more than the splits incompatible with it.** -/
theorem card_colorClass_ge (hS : IsSplitNetwork G col lab K) (hP : ParallelogramFaces G col D) {c : Split X}
    (hc : c ∈ K) : 1 + {c' | c' ∈ K ∧ ¬ c.Compatible c'}.ncard ≤ {e | e ∈ G.edgeSet ∧ col e = c}.ncard := by
  sorry

/-- **The lower bound of Lemma 3**: a plane split network representing `K` whose bounded faces are parallelograms has
at least `|K| + |incPairs K|` edges. -/
theorem ncard_add_ncard_incPairs_le (hS : IsSplitNetwork G col lab K) (hP : ParallelogramFaces G col D) :
    K.ncard + (incPairs K).ncard ≤ G.edgeSet.ncard := by
  sorry

end External.DressHuson2004.CNA
