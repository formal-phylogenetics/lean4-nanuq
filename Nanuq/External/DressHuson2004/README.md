# Dress, Huson 2004: the Circular Network Algorithm

Source: A. W. M. Dress, D. H. Huson, *Constructing splits graphs*, IEEE/ACM Trans. Comput. Biol. Bioinform. 1 (2004),
109-115, <https://doi.org/10.1109/TCBB.2004.27>, Sections 2, 3 and 4.1. The source was read.

NANUQ cites it as [Dress2004] for the Circular Network Algorithm: Step 5 ("Use the Circular Network Algorithm
[Dress2004] to determine a frontier minimal splits graph for the circular system", lines 1699-1702), Lemma 28 (the
algorithm produces an outer-labelled planar splits graph with properties (1)-(3),
[`Nanuq.lemma28`](../../SplitsGraphs/Lemma28.lean)), Proposition 30 (it produces a frontier-minimal one,
[`Nanuq.proposition30_cna`](../../SplitsGraphs/Proposition30.lean)), and the remark that it has "the smallest number of
edges among all splits graphs whose bounded faces are parallelograms" (lines 1434-1441,
[`Nanuq.cna_min_edges`](../../SplitsGraphs/Proposition30.lean)). Theorem 36 passes through Step 5
([`Nanuq.theorem36_full`](../../Algorithm/Theorem36Full.lean)), and the running time of NANUQ through Lemma 2: "results
from [Dress2004] show that the time for the Circular Network Algorithm in Step 5 is `O(n⁴)`" (lines 1713-1717,
[`Nanuq.step5M_time_le`](../../Algorithm/RunningTime.lean)).

The statements are in the namespace `External.DressHuson2004`, on the splits, compatibility and split networks of
[`../HusonRuppScornavacca2010/`](../HusonRuppScornavacca2010) (the source's Section 2 defines the same splits and
compatibility, its Section 3 the same splits graphs and representations). The paper's library reads its splits as these
through `Nanuq.splitToHRS` ([`../../SplitsGraphs/PlaneSplitsGraph.lean`](../../SplitsGraphs/PlaneSplitsGraph.lean)), and
compares the source's circular orderings with those of NANUQ's Definition 11
([`Nanuq.isCircularFor_iff`](../../SplitsGraphs/Lemma28.lean)). The algorithm keeps "a topological embedding of `G` that
is given by specifying, for each vertex `v`, the anticlockwise circular ordering of the set of all edges `E(v)` that are
incident to `v`": here a combinatorial map on the darts `ℕ` (`CombinatorialMap`,
[`../../Basic/Planar/`](../../Basic/Planar)). Algorithm 1 gives the edge `f_i` the darts `2(i - 1)` and `2(i - 1) + 1`;
Algorithm 3 reserves the next four numbers for each inner vertex `u_i` of the path, two for the darts of the new edge
`f_i` and two for those of the copy `e'_i`, and the last two stay unused, there being no `e'_g`. Algorithm 3 is a
sequence of vertex splits (`CombinatorialMap.splitVertex`) and edge insertions (`CombinatorialMap.insertEdge`). The
output is read as the rotation system of a simple graph on `Fin n` each of whose vertices has a dart (`IsReading`) and
drawn in the plane (`IsDrawing`), by the realization theorem of planar rotation systems
(`SimpleGraph.RotationSystem.exists_planeDrawing`).

The choices the source leaves open are not fixed: the ordering `σ` of the taxa is an input, any ordering for which the
splits are interval-realizable; and Algorithm 4 orders the nontrivial splits "by increasing size of the split part that
contains taxon `x₁`", which leaves the order of splits with parts of the same size open: `IsProcessingOrder` allows
every such order, and `run σ L` is the algorithm on the order `L`.

Departure from the source: a split is interval-realizable when "there exist `p, q`, with `1 < p < q ≤ n`, such that
`S = {x_p, …, x_q} | X - {x_p, …, x_q}`"; [`IsIntervalRealizable`](Algorithm.lean) reads `p ≤ q`. With `p < q` no
trivial split `{x_p} | X - {x_p}`, `p ≥ 2`, is interval-realizable, and `Σ ∪ Σ^O` is never circular, against the
source's Theorem 2. For a nontrivial split, as in Algorithm 4, the two conditions agree.

| Statement | In the source | Argument |
| --- | --- | --- |
| [`IsTrivialSplit`](Algorithm.lean), [`IsIntervalRealizable`](Algorithm.lean), [`IsCircularFor`](Algorithm.lean), [`homeSide`](Algorithm.lean), [`IsProcessingOrder`](Algorithm.lean) | trivial splits, interval-realizable splits for an ordering, `S(x₁)`, the order of Algorithm 4 (Sections 2, 4.1) | definitions |
| [`State`](Algorithm.lean), [`star`](Algorithm.lean), [`pathDarts`](Algorithm.lean), [`ladder`](Algorithm.lean), [`step`](Algorithm.lean), [`run`](Algorithm.lean) | **Algorithms 1-4** | definitions |
| [`IsReading`](Correctness.lean), [`IsDrawing`](Correctness.lean), [`IsOuterLabeledPlaneSplitsGraph`](Correctness.lean), [`HasParallelogramFaces`](Correctness.lean) | the output as a graph with an embedding; "outer-labeled": "all labeled vertices of `G` are of degree one and contained in the frontier of `G`" (Section 4) | definitions |
| [`exists_isProcessingOrder`](Correctness.lean) | "Order the set `Σ^I` by increasing size of the split part containing `x₁`" | sorting |
| [`exists_isReading`](Correctness.lean) | the output is a simple graph | the source's Lemma 1: the path of Algorithm 2 is shortest, so its inner vertices are distinct and the ladder makes no loop or parallel edge |
| [`theorem3`](Correctness.lean) | **Theorem 3** (Algorithm 4 is correct): the output is a split network representing `Σ^O ∪ Σ^I` | the source's induction on the splits added. For the isometric colouring, the source's construction for two vertices on the two sides of the new split; where the source says "clearly" (two vertices on one side) and "by induction" (no shortest path uses other colours), the formalization's argument, by the sides of the splits at each vertex (a departure, below). The rest of the definition of a split network from the sides |
| [`isPlanar_of_isReading`](Correctness.lean), [`sameFace_of_isReading`](Correctness.lean), [`degree_of_isReading`](Correctness.lean) | the embedding is planar, the labelled vertices have degree one and lie on the outer face | asserted by the source, with no proof; the formalization's: splitting a vertex and inserting an edge in one face keep the Euler genus, Algorithm 3 changes only the inner vertices of the path, which are not labelled, and Algorithm 2 walks along the outer face |
| [`exists_isDrawing`](Correctness.lean), [`isOuterLabeledPlaneSplitsGraph_of_isDrawing`](Correctness.lean) | "Output: Outer-labeled plane splits graph `G` representing `Σ^I ∪ Σ^O`" | the above, and the realization theorem |
| [`ncard_frontierEdges_of_isDrawing`](Correctness.lean) | not in the source: the frontier has `\|Σ_c\| + 2\|Σ_i\|` edges, which NANUQ uses in the proof of Proposition 30 (lines 1411-1413) | induction on the splits added: Algorithm 3 adds two frontier edges of the new colour (one when the path has a single inner vertex), and the copy of each bridge of the path is a frontier edge |
| [`hasParallelogramFaces_of_isDrawing`](Correctness.lean) | "By construction, all bounded faces of the plane graph computed by Algorithm 4 are parallelograms" | the formalization's, by induction: each step keeps the bounded faces and adds the faces of its ladder, which are parallelograms |
| [`starM`](Time.lean), [`sortBySize`](Time.lean), [`sortM`](Time.lean), [`nextOutsideM`](Time.lean), [`walkDartsM`](Time.lean), [`pathDartsM`](Time.lean), [`stepM`](Time.lean), [`runM`](Time.lean) | Algorithms 1-4 counted in "steps" | programs in CSLib's time monad `TimeM ℕ`, in a unit-cost model (a read or a write of a table entry, a comparison, an arithmetic operation, one step each), the map stored as the tables of `rot`, `rot⁻¹` and `rev`; they compute the algorithms as defined ([`runM_ret`](Time.lean), [`isProcessingOrder_sortBySize`](Time.lean)) |
| [`lemma1_time`](Time.lean) | **Lemma 1**, the count: "Algorithm 2 finds a shortest path `P` from `ν(x_p)` to `ν(x_q)` in `O(n + k)` steps": `O(h + n)`, `h ≤ k` the splits added before and incompatible with the new one | the source's: "we only skip over edges in the set of leaf edges `{f₁, …, f_n}`, skipping each such edge at most once"; the path has one dart for each of the `h` splits and two more. The source's proof bounds the edges of the path by `k`, where the path can have `k + 1` |
| [`lemma2`](Time.lean) | **Lemma 2**: "Algorithm 4 requires at most `O(k² + nk)` steps": `O(k² + nk + n)` | the source's: the star and the sort in `O(nk)` steps, each split in `O(n + k)`; with the `O(n)` steps of Algorithm 1, which the source's bound leaves out when `k = 0` |
| [`lemma3`](Correctness.lean) | **Lemma 3**: "Any splits graph produced by Algorithm 4 has the minimum number of edges among all splits graphs whose bounded faces are parallelograms" | the source counts the edges of the output only; the lower bound for the other graphs is by the chains of faces between the edges of one colour |

## What the source proves

The proof of Theorem 3 covers the isometric colouring ("Claim: `G_t` is a splits graph with isometric coloring"); the
two components of each colour (the source's Theorem 1, `External.HusonRuppScornavacca2010.theorem5_5_2`), the labels and
the connectedness follow by the same induction. Planarity, the labelled vertices on the outer face, and the
parallelograms are asserted "by construction"; the source has no proof of them, nor of the number of frontier edges,
which is not in the source. The proof of Lemma 3 counts the edges of the output and gives no argument that another
splits graph with parallelogram faces has as many.

For two vertices `v, w`, the source's argument for the isometric colouring has three steps. For `v, w` "in the same
connected component of `G_t`" (on one side of the new split `S_t`), "clearly `d_{G_t}(v, w) = |C_t(v, w)|`". For `v, w`
on the two sides, a shortest path of `G_{t-1}`, rerouted along the path `P` of Algorithm 2 and with an edge of colour
`S_t` inserted, is a shortest path of `G_t`. And "by induction, no shortest path from `v` to `w` in `G_t` can use other
colors". Departure from the source: it gives no argument for the first and the last step, and the formalization carries
the sides of the splits at each vertex through the induction ([`CNA.Sides`](Correctness/Basic.lean)). Every walk
changes the sides by the colours of its edges, so it has at least as many edges as splits separate its ends, and one
with that many uses each of them once and no other colour, in place of "by induction"; each step builds such a walk
between any two vertices, by the formalization's arguments for two vertices on one side of `S_t`, in place of
"clearly", and by the source's construction for vertices on the two sides
([`CNA.sides_step`](Correctness/StepSides.lean)).

The invariant of the induction ([`CNA.Inv`](Correctness/Basic.lean)) also carries facts on the blobs of the output: the
edges of a split incompatible with another lie in one blob, and two incompatible splits colour edges in one blob. They
are facts about the source's algorithm, in its terms, which the source does not state: NANUQ's Lemma 28 uses them ("Then
any two edges colored by the same split lie in the same blob, as do frontier edges coloring incompatible splits",
[`Nanuq.lemma28`](../../SplitsGraphs/Lemma28.lean)), and the steps keep them
([`CNA.blob_step`](Correctness/StepSides.lean), [`CNA.blob_pair_step`](Correctness/StepSides.lean)).

Departure from the source: Algorithm 4 puts no bound on the number of taxa, and the theorems take `3 ≤ |X|`. The star
of Algorithm 1 is a splits graph only on three taxa or more: on two taxa its two edges have the same colour.

"Outer-labeled" asks the labelled vertices to have degree one, which NANUQ's "outer-labelled" does not
([`Nanuq.isOuterLabelledPlanarSplitsGraph_of_isOuterLabeled`](../../SplitsGraphs/Lemma28.lean)).

Not formalized: the source's Theorem 2 (a split system is circular iff an outer-labeled plane splits graph represents
it, with the trivial splits), Section 4.2 (coordinates, Algorithm 5, with its running time, Lemma 4, and Theorem 4,
which joins Lemmas 2 and 4), Section 5 (Algorithm 6, the nonplanar case), and Section 6 (the ordering by Neighbor-Net).
The map that Algorithm 4 computes is drawn by the realization theorem ([`exists_isDrawing`](Correctness.lean)).
