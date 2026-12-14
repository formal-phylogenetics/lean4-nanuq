# Huson, Rupp, Scornavacca 2010: split networks

Source: D. H. Huson, R. Rupp, C. Scornavacca, *Phylogenetic Networks: Concepts, Algorithms and Applications*, Cambridge
University Press, 2010, ISBN 978-0-521-75596-2, <https://doi.org/10.1017/CBO9780511974076>, Chapter 5, Sections 5.2,
5.3, 5.5 and 5.10. The source was read.

NANUQ cites the book for split networks, which it calls splits graphs: "Split networks [HusonRuppScorn], also known as
splits graphs, provide a valuable visual tool for interpreting split systems. [...] In a splits graph, each edge is
colored by exactly one of the splits, with each split possibly coloring multiple edges. Deleting all edges with a common
color leaves two connected components, with taxon labels on the components giving the split sets" (lines 1313-1322).
The paper's library reads its splits graphs as the book's split networks
(`Nanuq.IsOuterLabelledPlanarSplitsGraph`, its splits read through `Nanuq.splitToHRS`,
[`../../SplitsGraphs/PlaneSplitsGraph.lean`](../../SplitsGraphs/PlaneSplitsGraph.lean)).

It cites the book again for the contraction of a split, in the proof of Proposition 30: "the operation of contraction of
a split `s` in a splits graph for `𝒮`, which identifies the two endpoints of each edge labelled by `s` and deletes the
edge, yields a splits graph for `𝒮 ∖ {s}` (Lemma 5.10.1 of [HusonRuppScorn])" (lines 1395-1397). The book states this
in the text of Section 5.10 before its Lemma 5.10.1, which is the consequence that contracting the splits outside the
split encoding of a tree contained in the network gives the tree. The paper's library contracts splits in
`Nanuq.exists_contract` ([`../../SplitsGraphs/Contraction.lean`](../../SplitsGraphs/Contraction.lean)), used in the
proofs of Proposition 30, Lemma 33 and Theorem 34, and uses Theorem 5.5.2 in the proof of Proposition 30
([`../../SplitsGraphs/Proposition30.lean`](../../SplitsGraphs/Proposition30.lean)). The two parts of the proof of
Theorem 5.5.2 and the colour classes being matchings are public lemmas, which the paper's library reads on its splits
graphs (`Nanuq.not_reachable_colour`, `Nanuq.reachable_colour_or`) and Dress and Huson 2004 use. The statements of
Dress and Huson 2004 ([`../DressHuson2004/`](../DressHuson2004)) are on these definitions.

The statements are in the namespace `External.HusonRuppScornavacca2010`, in [`SplitNetwork.lean`](SplitNetwork.lean),
and proved.

| Statement | In the book | Argument |
| --- | --- | --- |
| `IsSplit`, `Split` | **Definition 5.2.1**, a split `A \| B` of `X` | definitions |
| `Split.Compatible` | **Definition 5.3.1**, compatible splits | definition |
| `walkColors`, `IsIsometricColoring` | the colours `σ(P)` of a path (equation (5.6)), properly coloured paths, isometric colourings (Section 5.5) | definitions |
| `IsSplitGraph` | **Definition 5.5.1**, split graphs | definition |
| `IsSplitNetwork` | **Definition 5.5.3**, split networks | definition |
| `theorem5_5_2` | **Theorem 5.5.2** (Deletion of split produces two components; Dress-Huson 2004, Theorem 1) | the book's proof |
| `not_reachable_of_adj` | the first part of the proof of Theorem 5.5.2: deleting the edges of the colour of an edge separates its ends | the book's proof |
| `reachable_or_reachable` | the second part of the proof of Theorem 5.5.2: after deleting the edges of the colour of an edge, every vertex is joined to one of its ends | the book's proof |
| `eq_of_adj_adj_color`, `color_ne_of_adj_adj` | a colour class is a matching: two edges at a vertex have different colours | two such edges would make a shortest walk that is not properly coloured |
| `color_eq_of_square` | the opposite edges of a square with two edges of one colour have one colour | the two walks around the square are shortest |
| `contractSetoid`, `contractSplit` | the contraction of a split (Section 5.10) | definitions |
| `isSplitNetwork_contractSplit` | "It follows from the definition of a split network that `N'` is a split network representing `𝒮 - {S}`" (Section 5.10) | the book gives none; the argument below |

## The Lean forms of the definitions

A split `A | B` (Definition 5.2.1) is "a bipartition of a set of taxa `X` into two non-empty subsets `A, B`", with "no
ordering in a split": `Split X` holds the unordered pairs `{A, Aᶜ}` of two nonempty complementary sets. Two splits are
compatible (Definition 5.3.1) when a side of one is disjoint from a side of the other, which is one of the four
intersections of their parts being empty.

The book's colouring is `σ : E → K` on the edges; here it is a function `σ : Sym2 W → K` on the unordered pairs of
vertices, of which only the values on the edges `G.edgeSet` are read. The book's paths `P = (u₀, e₁, u₁, …, e_t, u_t)`
are walks (`SimpleGraph.Walk`): a shortest walk is a path, so the two readings of "all shortest paths" agree. The
colours of a walk, in order, are `walkColors σ P`; "properly colored", "all edges in `P` have different colors", is
`(walkColors σ P).Nodup`, and the set of colours `σ(P)` is `(walkColors σ P).toFinset`. `IsIsometricColoring G σ` asks,
for any two vertices, that all shortest walks between them be properly coloured and have the same set of colours.

Definition 5.5.1: "A split graph consists of a finite, simple, connected, bipartite graph `G = (V, E)`, together with an
edge coloring `σ : E → K` that is surjective and isometric." `IsSplitGraph G σ` is this for a simple graph on a finite
type of vertices, surjectivity meaning that every colour is the colour of an edge.

Definition 5.5.3: "A split network `N = (V, E, σ, λ)` that represents `𝒮` is given by a split graph
`(G = (V, E), σ : E → 𝒮)` and a node labeling `λ : X → V`, with the property that for every split `S = A | B` in `𝒮` we
have `A = ⋃_{v ∈ V_S^0} λ⁻¹(v)` and `B = ⋃_{v ∈ V_S^1} λ⁻¹(v)` (or vice versa), in other words, deletion of all edges
of color `S` produces a graph consisting of precisely two connected components, one containing all nodes labeled with
elements of `A` and the other containing all nodes labeled with elements of `B`." `IsSplitNetwork G σ lab S` has the
fields of a split graph, with the colours of the edges in `S` (`colors`) and every split of `S` the colour of an edge
(`onto`), and `separates`: for each split of `S`, one of its sides `A` such that two labels are joined after deleting
the edges of its colour exactly when both or neither are in `A`. The two components `V_S^0` and `V_S^1` are those of
Theorem 5.5.2; as the two sides of a split are nonempty, `separates` puts the labels of `A` in one and those of `B` in
the other, which is equation (5.13).

The contraction of a split `S` (Section 5.10): "For each edge `e = (v, w)` in `E_S` merge the source node `v` and the
target node `w` and then delete `e`." `contractSetoid G σ s` is the equivalence relation generated by the edges of
colour `s`, and `contractSplit G σ lab s` is the graph on its classes in which two distinct classes are adjacent when
an edge of another colour joins them, with the colour of such an edge, and the labels sent to their classes. Merging the
ends can make parallel edges; the simple graph keeps one, and in a split network they have the same colour (below).

## The arguments

**Theorem 5.5.2** is proved by the book's argument. With `σ(v, w)` the colours of the shortest walks from `v` to `w`:

1. Every walk `P` from `v` to `w` uses every colour of `σ(v, w)`, by induction on `P`, removing its last edge `w'w`. If
   `P` is shortest, this is isometry. Otherwise, as `G` is bipartite, `d(v, w)` and `d(v, w')` differ by one
   (equation (5.7)): if `d(v, w') = d(v, w) + 1`, a shortest walk to `w` followed by `ww'` is a shortest walk to `w'`
   (equations (5.8), (5.9)); if `d(v, w) = d(v, w') + 1`, a shortest walk to `w'` followed by `w'w` is a shortest walk
   to `w` (equations (5.10)-(5.12)).
2. So the two ends of an edge of colour `c`, the edge being a shortest walk between them, are separated by deleting the
   edges of colour `c`, and the deletion leaves at least two components.
3. For an edge `w'w` of colour `c` and a vertex `v`, with `P` a shortest walk from `v` to `w'`: if
   `d(v, w) = d(v, w') + 1`, `P` followed by `w'w` is shortest, so by isometry `P` avoids `c` and joins `v` to `w'`; if
   `d(v, w) = d(v, w') - 1`, a shortest walk from `v` to `w` followed by `ww'` is shortest, so it avoids `c` and joins
   `v` to `w`. The deletion leaves at most two components.

**The contraction of a split** (`isSplitNetwork_contractSplit`). The book gives no argument beyond "It follows from the
definition of a split network". The proof here:

1. Two edges of colour `s` have no common end: they would form a walk of length two between distinct vertices, a
   shortest walk as `G` is bipartite, with a repeated colour. So a class of `contractSetoid` is a vertex or the two ends
   of an edge of colour `s`, and no edge of another colour joins two vertices of one class.
2. Two edges of other colours between the same two classes have the same colour: if they are distinct, they are
   opposite sides of a square whose two other sides have colour `s` (a bipartite graph has no triangle), and the two
   walks of length two between opposite corners are shortest, so they have the same colours. So the colour of an edge
   of the contraction does not depend on the edge of `G` it is read from.
3. A walk of `G` gives a walk of the contraction whose colours are its colours other than `s`; a walk of the
   contraction that avoids a colour `c ≠ s` lifts to a walk of `G` that avoids `c`, through the edges of colour `s`
   inside the classes. So for `c ≠ s`, deleting the edges of colour `c` separates two vertices of `G` exactly when it
   separates their classes in the contraction. This gives `separates` from that of `G`, and with step 2 `colors`,
   `onto` and connectedness.
4. The colouring is isometric: the distance between two classes is the number of colours that separate them. Every
   walk between them uses each of these colours. A shortest walk of `G` between vertices of the two classes has
   distinct colours, each separating its ends (step 1 of Theorem 5.5.2), and its contraction is a walk between the
   classes whose colours, those other than `s`, separate the classes (step 3). So a shortest walk of the contraction
   has exactly the colours that separate its ends, each once.
5. The contraction is bipartite: with `a` a vertex, the two ends of an edge of colour `s` are one joined to `a` and one
   not after deleting the edges of colour `s` (steps 2 and 3 of Theorem 5.5.2), and the two ends of an edge of another
   colour are both joined to `a` or both not. A 2-colouring of `G`, switched on the vertices joined to `a`, is constant
   on the classes and is a 2-colouring of the contraction.

`isSplitNetwork_contractSplit` holds for every split `s`, in `S` or not: without an edge of colour `s` the
contraction changes nothing.

## Modules

| Module | Content |
| --- | --- |
| [`SplitNetwork.lean`](SplitNetwork.lean) | the book's splits, split graphs and split networks, Theorem 5.5.2, the contraction of a split |

This module imports Mathlib only.
