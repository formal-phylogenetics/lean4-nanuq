# Gambette, Berry, Paul 2012

Source: P. Gambette, V. Berry, C. Paul, *Quartets and unrooted phylogenetic networks*, J. Bioinform. Comput. Biol.
10 (2012), 1250004, <https://doi.org/10.1142/S0219720012500047>. NANUQ cites its Theorem 2 as Theorem 15
(`thm:gambette`), and derives from it Corollary 16: the splits of a level-1 unrooted network form a circular split
system ([`Nanuq.corollary16`](../../SplitSystems/Circular.lean#L294)). Its Theorem 2 is stated here in the source's
terms, in the namespace `External.Gambette2012`, and proved.

## The statement

The source's Theorem 2 reads: "Let `S` be a split system on a set `X` of taxa. Then `S` is circular if and only if
there exists an unrooted level-1 network `N` such that `S ⊆ 𝒮(N)`." Its Lean form is
[`External.Gambette2012.theorem2`](Theorem2.lean#L537):

```lean
theorem theorem2 (hX : 2 ≤ Fintype.card X) (S : Set (Split X)) :
    IsCircularG S ↔
      ∃ (n : ℕ) (N : UnrootedNetwork (Fin n) X), N.IsLevelOneNetwork ∧ S ⊆ N.networkSplits
```

The definitions of [`Theorem2.lean`](Theorem2.lean) are the source's terms of its Section 2: a split `A|Ā` (`Split`) is
the unordered pair `{A, Aᶜ}` of two nonempty complementary sets of taxa; a network is a simple graph
whose vertices have degree `3` or `1`, the vertices of degree `1` labelled bijectively by `X` (Definition 2); it is of
level 1 when one edge per blob can be removed to leave a spanning tree, a blob being a maximal bridgeless component;
the source's convention that no blob has fewer than four vertices is part of `IsLevelOneNetwork`. A tree is contained in
`N` when it is obtained by edge removals and edge contractions, read as a map of the vertices of `N` onto those of the
tree with connected fibers, the leaves to the leaves, each edge of the tree coming from an edge of `N`. `𝒮(N)`
(`networkSplits`, Definition 5) holds the splits consistent with a phylogenetic tree contained in `N`, and `S` is
circular (`IsCircularG`) when, for an order of `X`, each split of `S` has a side that is an interval.

## How it relates to NANUQ's Theorem 15

NANUQ states the theorem for "an undirected level-1 network `N`" with `𝒮(N)` "the set of all splits of all trees on
`X` displayed on `N`". These are the source's networks, with no multiple edge and no blob of fewer than four vertices.
The network `N^u` underlying NANUQ's `N⁻` can have 2- and 3-cycles, and Corollary 16 applies the theorem to the network
with these cycles contracted (`Nanuq/SplitSystems/Circular.lean`).

The source's splits are NANUQ's, in the same representation `{A, Aᶜ}` (`Nanuq.splitToGambette`), and its circular
split systems are those of NANUQ's Definition 11
([`Nanuq.isCircularG_iff`](../../SplitSystems/Circular/Gambette.lean#L40)): Definition 11 asks for an interval
`x_p, …, x_q` with `q < n - 1`, and a side that is an interval ending at the last taxon has a complement that is an
interval avoiding it. Both are in the paper's library (`Nanuq/SplitSystems/Circular/Gambette.lean`).

`theorem2` has its networks on `Fin n`. Its converse,
[`External.Gambette2012.isCircularG_of_isLevelOneNetwork`](Theorem2.lean#L264), holds for networks on any finite type of
vertices.

## The argument

The forward direction ([`exists_isLevelOneNetwork_of_isCircularG`](Theorem2.lean#L518)) is the source's on `n ≥ 4`
taxa: the taxa are attached to a cycle in the circular order, the network [`cycleNet`](CycleNetwork.lean#L135),
whose cycle is one blob of `n` vertices; without one edge of the cycle it is a tree. For an interval `A` of the order,
the source's Proposition 2 builds a contained tree from the minimal cut of the two edges of the cycle at the ends of the
run of `A`: here it is the [`caterpillar`](CycleNetwork.lean#L300), the cycle without the edge entering the run of `A`,
with an edge contracted at each end of the path left ([`catMap`](CycleNetwork.lean#L486)), and the edge after the run
of `A` separates `A` from the other taxa ([`caterpillar_split`](CycleNetwork.lean#L351),
[`exists_cycleNetwork`](Theorem2.lean#L407)).

On two or three taxa the forward direction departs from the source. The source attaches the taxa to a cycle for every
number of taxa, and on two or three taxa that cycle is a double edge or a blob of three vertices, which the source's own
conventions exclude: its graphs "do not have multiple edges or arcs", and its networks have no "block or blob with less
than four vertices". There every split has a single taxon on one side, and the network is an edge or a star
([`exists_isLevelOneNetwork_small`](Theorem2.lean#L342)).

The converse is not the source's argument. The source orders the leaves around the outer face of an outerplanar
embedding of `N` and shows that each split of `N` is a split of the cycle network on this order (its Definition 8 and
Lemma 1); the repository has no planar embeddings. Here:

1. A split consistent with a tree contained in `N` is a bipartition of the vertices of `N` into two connected sets, the
   preimages of the two sides of the edge of the tree
   ([`exists_isConnSet_of_mem_networkSplits`](Theorem2.lean#L235)): the direction "Definition 5 gives Definition 7" of
   the source's Proposition 2.
2. Removing one edge per blob leaves a spanning tree, rooted at a leaf
   ([`RootedTree`](RootedTree.lean#L25), [`Frame`](LevelOneOrder.lean#L62)). Each removed edge closes a cycle with the
   path of the tree between its ends, and no two of these cycles meet, since a common vertex would put two removed edges
   in one blob ([`Frame.uniqueCrossing_of_blob`](LevelOneOrder.lean#L231)).
3. With the root on the other side, the side `P` of a connected bipartition is the subtree below a vertex, the union of
   two disjoint subtrees below vertices of one cycle, or the subtree below a vertex of a cycle without the subtree below
   a vertex of the same cycle further down ([`Frame.classify`](LevelOneOrder.lean#L300)): the bipartition cuts one edge
   of the tree, or two edges of one cycle.
4. The taxa are ordered by a traversal of the tree that goes around each cycle: below the top of a cycle, the side
   towards one end of its removed edge comes first and the side towards the other end next; on the first side the child
   on the cycle comes last, on the second side first ([`Frame.rank`](LevelOneOrder.lean#L448)). This is the
   lexicographic order of the lists of the ranks met on the way down from the root
   ([`Frame.key`](LevelOneOrder.lean#L539)), in which the three kinds of sides are intervals
   ([`Lex.lean`](Lex.lean), [`Frame.keyConvex_of_isConnSet`](LevelOneOrder.lean#L811),
   [`Frame.exists_order`](LevelOneOrder.lean#L896)).

## Two taxa at least

[`External.Gambette2012.not_theorem2_of_card_eq_one`](Theorem2.lean#L548): on one taxon the theorem fails, so the
hypothesis `2 ≤ |X|` is needed. The empty split system is circular, and there is no unrooted level-1 network with a
single taxon: a leaf of the spanning tree left by the removal of one edge per blob is a leaf of the network, since a
vertex of degree `3` with one edge in the tree would have two removed edges in its blob, and a tree with an edge has two
leaves.

## Modules

| Module | Content |
| --- | --- |
| [`Theorem2.lean`](Theorem2.lean) | the source's terms, `theorem2`, `not_theorem2_of_card_eq_one`, and the two directions |
| [`CycleNetwork.lean`](CycleNetwork.lean) | the cycle network, the caterpillar, and the map that contracts the one onto the other |
| [`RootedTree.lean`](RootedTree.lean) | rooted trees: parents, depths, ancestors, the two sides of an edge, common ancestors |
| [`Lex.lean`](Lex.lean) | intervals of the lexicographic order on lists of naturals |
| [`LevelOneOrder.lean`](LevelOneOrder.lean) | the connected bipartitions of a graph whose cycles do not meet, and the order of the traversal |

These modules import Mathlib and the library lean4-phylogenetics.
