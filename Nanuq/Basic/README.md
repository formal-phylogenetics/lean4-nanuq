# General mathematics

Lemmas that say nothing about phylogenetics, filed by field as Mathlib files them and named as
Mathlib would name them, in Mathlib's namespaces, so that they can be contributed to Mathlib. They
import only Mathlib and one another.

| File | Contents | Where it could go |
| --- | --- | --- |
| [`Analysis/Convex/Topology.lean`](Analysis/Convex/Topology.lean) | a segment of a topological vector space over a locally compact ordered field is compact ([`isCompact_segment`](Analysis/Convex/Topology.lean#L20)), the convex hull of its two ends. The plane-graph modules of [`Planar/`](Planar) use it for the sides of polygons and the segments of arcs | `Mathlib/Analysis/Convex/Topology.lean` |
| [`Data/Fin/Basic.lean`](Data/Fin/Basic.lean) | the values of `i + 1`, `i - 1`, `-i` and `-1` in `Fin m` for any `m ≠ 0` ([`Fin.val_add_one_of_neZero`](Data/Fin/Basic.lean#L20), [`Fin.add_one_cases`](Data/Fin/Basic.lean#L39), [`Fin.val_sub_one_of_neZero`](Data/Fin/Basic.lean#L58), [`Fin.val_neg_of_neZero`](Data/Fin/Basic.lean#L66), [`Fin.val_neg_one_of_neZero`](Data/Fin/Basic.lean#L51)). The positions of the attachments around a cycle of a network are read in `Fin m` | `Mathlib/Algebra/Group/Fin/Basic.lean` |
| [`Data/List/Basic.lean`](Data/List/Basic.lean) | two or three distinct members of a list, given as values of a function, come in some order, and the list splits around them ([`List.exists_sort_two`](Data/List/Basic.lean#L21), [`List.exists_sort_three`](Data/List/Basic.lean#L40)); a pair in order is a sublist ([`List.pair_sublist`](Data/List/Basic.lean#L69)). The proof that `Q̃` on a set of four taxa with no cut-edge split is the 4-cycle orders the attachments of the four taxa around the cycle with them; in a list without repetition split in three blocks, the entries of the middle block are those at its positions ([`List.getElem_mem_iff_of_nodup_append`](Data/List/Basic.lean)), which the listings of Definition 11 and Step 4 use | `Mathlib/Data/List/Basic.lean`, `Mathlib/Data/List/Infix.lean` |
| [`Planar/`](Planar) | plane graphs: polygonal arcs, the Jordan curve theorem for polygons, Diestel's lemmas on plane graphs, rotation systems and combinatorial maps, and the bridge between drawings and rotation systems; [`Planar/README.md`](Planar/README.md) lists its modules | `Mathlib/Topology/`, `Mathlib/Combinatorics/SimpleGraph/` |

Some general facts stay where they are used, because they rest on the paper's objects: the
walks and directed paths of a network in [`Nanuq/QuartetDistance/Form.lean`](../QuartetDistance/Form.lean), and the limit
`log β / n → 0` of a constant level ([`Nanuq.tendsto_log_const_div`](../Algorithm/Consistency.lean#L492)), a special case of Mathlib's
`tendsto_const_div_atTop_nhds_zero_nat` that lean4-ectoblob uses under its name.

Corollary 31 and the proof of Theorem 34 use lean4-phylogenetics's lemmas on deleting an edge of a
connected graph ([`SimpleGraph.Connected.reachable_or_reachable_deleteEdges`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Combinatorics/SimpleGraph/DeleteEdges.lean#L38),
[`SimpleGraph.Connected.exists_adj_reachable_deleteEdges`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Combinatorics/SimpleGraph/DeleteEdges.lean#L61), [`SimpleGraph.reachable_deleteEdges_iso`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Combinatorics/SimpleGraph/DeleteEdges.lean#L75)),
and the counts of the grove trees and the sides of a cycle use its [`Finset.card_image_eq_of_iff`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Data/Finset/Card.lean#L111) and
[`Fin.add_one_ne_self`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Data/Fin/Basic.lean#L23), all in `Phylogenetics/ForMathlib/`.

Before adding a lemma, search Mathlib and lean4-phylogenetics (`Phylogenetics/ForMathlib/`): a
lemma that a second repository of the collection needs moves up the tree, to the lowest node above
both (lean4-phylogenetics, docs/CONVENTIONS.md, Section 4).
