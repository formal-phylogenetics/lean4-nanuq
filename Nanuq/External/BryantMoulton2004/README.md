# Bryant, Moulton 2004: Neighbor-Net

Source: D. Bryant, V. Moulton, *Neighbor-Net: an agglomerative method for the construction of phylogenetic networks*,
Mol. Biol. Evol. 21 (2004), 255-265, <https://doi.org/10.1093/molbev/msh018>. It is a paper of the catalog of the hub
lean4-phylo-network; what NANUQ uses of it is stated and proved in this directory and in
[`../BryantMoultonSpillner2007/`](../BryantMoultonSpillner2007). The source was read.

NANUQ cites it as [Bryant2004] for Step 4 of its algorithm: "Use the NeighborNet Algorithm [Bryant2004] to determine a
weighted circular split system approximating the quartet distance" (lines 1696-1698). The formalization defines
Neighbor-Net here, as an algorithm, and [`Nanuq.step4`](../../Algorithm/Step4.lean) is Step 4 with it.

## The algorithm as defined here

The source describes Neighbor-Net in words: clusters of nodes selected by (1)-(3) of Bryant, Moulton 2004, three linked
nodes replaced by two with the reduction formulas, and split weights by least squares, (4)-(8) of Bryant, Moulton 2004.
Bryant, Moulton, Spillner 2007 (Section 3, Figure 2, and (1)-(4) of Bryant, Moulton, Spillner 2007) write the procedure
as pseudo-code, "as implemented in the current
version of SplitsTree", "using the same notation as in [2]", [2] being the source. The definitions here follow that
pseudo-code where the source is informal:

* the clusters are ordered lists `Θ_C = c₁, …, c_k`; the ordering of the taxa is obtained by expanding the reductions
  back ((2) of Bryant, Moulton, Spillner 2007);
* the reduction formulas are (1) of Bryant, Moulton, Spillner 2007, `d'(u, a) = (α + β) d(x, a) + γ d(y, a)`, `d'(v, a) = α d(y, a) + (β + γ) d(z, a)`,
  `d'(u, v) = α d(x, y) + β d(x, z) + γ d(y, z)`: the source's `d(u, a) = a d(x, a) + b d(y, a)` and
  `d(v, a) = b d(y, a) + c d(z, a)` contain "a typographical error" (Bryant, Moulton, Spillner 2007, Section 3). With
  the default `α = β = γ = 1/3` these are the formulas (10.11)-(10.13) of Huson, Rupp, Scornavacca 2010;
* the source allows nonnegative coefficients `a, b, c`, Bryant, Moulton, Spillner 2007 require positive ones:
  [`ReductionCoeffs`](NeighborNet.lean) has positive ones. Positivity is necessary for consistency, not only used by
  their proof: with `(α, β, γ) = (1, 0, 0)`, on five taxa in the circular order `0, 1, 2, 3, 4` with the weight `1` on
  the splits `{0, 1} | {2, 3, 4}` and `{1, 2} | {0, 3, 4}`, a resolution of the ties returns the ordering
  `1, 4, 3, 2, 0`, with which `{1, 2} | {0, 3, 4}` is not compatible;
* the new nodes `u, v` are named `x` and `z`, as in Huson, Rupp, Scornavacca 2010, Section 10.4.1, so no node is
  created: [`reduceDist`](NeighborNet.lean), [`IsExpansion`](NeighborNet.lean).

The procedure leaves choices open: the pair of clusters and the pair of nodes when several minimize (2) and (3) of
Bryant, Moulton 2004 ((3) and (4) of Bryant, Moulton, Spillner 2007), the orientation of the merged cluster, the ordering returned on at most three nodes, the cluster reduced when several have
three nodes or more. [`FindOrdering`](NeighborNet.lean) is an inductive relation, one constructor per case of the
procedure, whose hypotheses are the conditions the source puts on each choice: `FindOrdering c 𝒞 d Θ` holds for every
ordering `Θ` that the procedure returns for some resolution of the choices, and the consistency theorem holds for each.

The split weights: "we always compute optimal least squares estimates with a non-negativity constraint". The criterion
is ordinary least squares, (7) of Bryant, Moulton 2004, or weighted, (8) of Bryant, Moulton 2004, with the weights
`1/var(d_ij)`. [`IsLeastSquaresFit`](NeighborNet.lean) takes the weights `W` of the criterion as a parameter, with no
condition in the definitions, and the split weights as a minimizer of the criterion among the nonnegative weights on
the splits of the ordering. A run of Neighbor-Net, [`IsNeighborNetRun`](NeighborNet.lean), is an ordering and the
weighted splits fitted to it, and its output, [`IsNeighborNetOutput`](NeighborNet.lean), the weighted splits. The
consistency theorem
([`External.BryantMoultonSpillner2007.theorem4_1`](../BryantMoultonSpillner2007/Consistency.lean)) takes `W` positive
off the diagonal, a hypothesis of the formalization: Bryant, Moulton, Spillner 2007 have no `W` (their non-negative least
squares "finds the distance function [...] that is closest to `d`"), and with `W = 0` every weighting would be a
minimizer. In NANUQ's Step 4
([`Nanuq.step4`](../../Algorithm/Step4.lean)) the weights may depend on the input distance, as `1/var(d_ij)` does.

## Statements

The statements are in the namespace `External.BryantMoulton2004`. They import the splits of
[`../BandeltDress1992/`](../BandeltDress1992) and Mathlib, and the count of FINDORDERING imports CSLib's time monad
(`Cslib.Algorithms.Lean.TimeM`).

| Statement | In the source | Argument |
| --- | --- | --- |
| [`IsOrdering`](NeighborNet.lean), [`Adjacent`](NeighborNet.lean), [`IsCompatibleSplit`](NeighborNet.lean), [`IsCircular`](NeighborNet.lean) | orderings of the taxa, neighbours, splits `{x_i, …, x_j} \| X - {x_i, …, x_j}`, circular collections of splits | definitions |
| [`clusterSet`](NeighborNet.lean), [`IsClusterSet`](NeighborNet.lean), [`IsCompatibleWithClusters`](NeighborNet.lean), [`clusterDist`](NeighborNet.lean), [`qCriterion`](NeighborNet.lean), [`qHat`](NeighborNet.lean), [`IsMergedCluster`](NeighborNet.lean) | clusters and the selection formulas (1), (2), (3) of Bryant, Moulton 2004 | definitions |
| [`ReductionCoeffs`](NeighborNet.lean), [`reduceDist`](NeighborNet.lean), [`IsExpansion`](NeighborNet.lean), [`FindOrdering`](NeighborNet.lean) | the reduction formulas, and the ordering that Neighbor-Net computes | definitions |
| [`singletons`](NeighborNet.lean), [`lsResidual`](NeighborNet.lean), [`IsLeastSquaresFit`](NeighborNet.lean), [`IsNeighborNetRun`](NeighborNet.lean), [`IsNeighborNetOutput`](NeighborNet.lean) | the split weights, (4)-(8) of Bryant, Moulton 2004, a run of the method (the ordering and the weighted splits) and its output | definitions |
| [`FindOrdering.isOrdering`](NeighborNet.lean) | the procedure returns an ordering of the nodes compatible with the clusters | induction on `FindOrdering`: a reduction inserts `y` between `x` and `z`, adjacent in the reduced ordering since they begin the cluster `x, z, c₄, …`; a merged cluster keeps the neighbours of the two clusters it replaces |
| [`FindOrdering.exists`](NeighborNet.lean) | the procedure terminates | strong induction on the number of nodes plus the number of clusters: on at most three nodes, the concatenation of the clusters is an ordering compatible with them; on more, a cluster of three or more can be reduced, and otherwise there are two clusters or more, minimizers of (2) and (3) of Bryant, Moulton 2004 exist, and the merged cluster exists since the clusters have at most two nodes (`C₁` read so as to end with `x₁`, followed by `C₂` read so as to begin with `x₂`) |
| [`isClusterSet_singletons`](NeighborNet.lean), [`clusterSet_singletons`](NeighborNet.lean), [`card_singletons`](NeighborNet.lean) | "We start with one node for each taxon": the singletons, a collection of clusters with one cluster for each taxon | from the definitions |
| [`isCircular_of_isNeighborNetOutput`](NeighborNet.lean) | "The end-product of the Neighbor-Net process is a circular collection of splits, as can be proved using mathematical induction" | `FindOrdering.isOrdering` on the singletons, and the weights vanish off the splits of the ordering |
| [`rowSum`](Time.lean), [`qCriterion_eq_rowSum`](Time.lean), [`selectionTime`](Time.lean), [`findOrderingM`](Time.lean) | FINDORDERING counted | a program in CSLib's time monad `TimeM ℕ`, in a unit-cost model (an arithmetic operation on reals, a comparison, a read or a write of a table entry, one step each), its choices resolved by choice; (2) of Bryant, Moulton 2004 computed for all pairs of clusters from the row sums |
| [`findOrdering_findOrderingM`](Time.lean), [`findOrdering_findOrderingM_singletons`](Time.lean) | the program computes an ordering of FINDORDERING | induction on the levels, as for `FindOrdering.exists` |
| [`findOrderingM_time_le`](Time.lean) | "The basic algorithm takes `O(n³)` time on `n` sequences", the basic algorithm read as the ordering | the formalization's count, the source stating the bound without a proof: at most `2n` levels, each reducing a cluster or merging two, of `O(n²)` steps each |

## Consistency

The source states the consistency of Neighbor-Net: "If the input distance matrix is circular, Neighbor-Net is
guaranteed to return the corresponding circular splits with their split weights. The proof is non-trivial: refer to
Bryant and Moulton (2003) for details", a technical report. The published proof is Bryant, Moulton, Spillner 2007,
whose Theorem 4.1 is stated in [`../BryantMoultonSpillner2007/`](../BryantMoultonSpillner2007), with the consistency
in the source's form
([`External.BryantMoultonSpillner2007.isNeighborNetOutput_splitDist_iff`](../BryantMoultonSpillner2007/Consistency.lean)).
Dress, Huson 2004 attribute the consistency to Bryant, Moulton's conference paper of WABI 2002.

## The running time

"Neighbor-Net is fast. The basic algorithm takes `O(n³)` time on `n` sequences, the same order of complexity as NJ. The
major computational difficulty comes with edge weighting, which uses a least squares estimation under a non-negativity
constraint" (source, Discussion). The basic algorithm is read as the agglomeration that computes the ordering, which the
next sentence sets against the edge weighting: FINDORDERING ([`Time.lean`](Time.lean)). The source gives no bound for
the split weights, which [`IsLeastSquaresFit`](NeighborNet.lean) defines as a minimizer, not as an algorithm.
