# Allman, Baños, Rhodes 2019: NANUQ

The library of the formalization of E. S. Allman, H. Baños, J. A. Rhodes, *NANUQ: a method for inferring species
networks from gene trees under the coalescent model*, Algorithms Mol. Biol. 14 (2019), 24,
<https://doi.org/10.1186/s13015-019-0159-2>. "Line N" in the docstrings is line N of the LaTeX source of arXiv
[1905.07050](https://arxiv.org/abs/1905.07050) v1, and the docstrings of the paper's results carry its TeX labels
(`prop:CF`, `thm:statcons`), or labels of the formalization (`cl:…`, `def:…`) for the claims and definitions that have
none.

The library is in the namespace `Nanuq`, by the paper's sections. General mathematics is in [`Basic/`](Basic), in
Mathlib's namespaces; the results of the works the paper cites are in [`External/`](External), in `External.<Source>`;
the definitions of the Challenge are in [`Defs.lean`](Defs.lean), in `Nanuq.Model`. The statements of record are those
of the Challenge, [`palomar/Nanuq/Challenge.lean`](../palomar/Nanuq/Challenge.lean): [`Bridge/Model.lean`](Bridge/Model.lean)
proves that its definitions are the library's, and [`Bridge/Statements.lean`](Bridge/Statements.lean) proves its
theorems from [`Nanuq.theorem36`](Algorithm/Theorem36.lean#L55) and [`Nanuq.theorem36_generic`](Algorithm/Theorem36.lean#L85).

[The report](../docs/Nanuq/REPORT.md) audits the paper against this library: the errors and corrections (Sections 3
and 4), how the library reads the paper's definitions (Section 6), and the departures from the paper's proofs
(Section 7). The docstrings say, at each result, what is corrected and where the argument is the formalization's.

## The results, by section

The results that [`scripts/Audit.lean`](../scripts/Audit.lean) checks, in the paper's order within each directory.
Each module's docstring lists its other declarations.

### [`Networks/`](Networks): phylogenetic networks (lines 410-570)

| Result | Lean | Module |
| --- | --- | --- |
| Definition 4 | [`Nanuq.Quartet.IsMinusArc`](Networks/QuartetNetwork.lean#L60) | [`QuartetNetwork`](Networks/QuartetNetwork.lean) |
| Definition 5, the arcs of the treks (trekArcs) | [`Nanuq.Quartet.trekArcs`](Networks/QuartetNetwork.lean#L86) | [`QuartetNetwork`](Networks/QuartetNetwork.lean) |
| Definition 5, on N⁻ of Allman et al. 2023 (sTrekEdges) | [`Nanuq.Quartet.sTrekEdges`](Networks/Semidirected.lean#L65) | [`Semidirected`](Networks/Semidirected.lean) |

### [`ConcordanceFactors/`](ConcordanceFactors): concordance factors and the `3₂`-cycles (lines 574-885)

| Result | Lean | Module |
| --- | --- | --- |
| Proposition 9, parts 1 and 3 | [`Nanuq.proposition9`](ConcordanceFactors/Proposition9.lean#L1472) | [`Proposition9`](ConcordanceFactors/Proposition9.lean) |
| Proposition 9, part 2 | [`Nanuq.proposition9_part2`](ConcordanceFactors/Proposition9Part2.lean#L725) | [`Proposition9Part2`](ConcordanceFactors/Proposition9Part2.lean) |
| The concordance factors of a 3₂-cycle, the first entry | [`Nanuq.ThreeTwo.nmscCF_N₃_abcd`](ConcordanceFactors/ThreeTwoCycle.lean#L693) | [`ThreeTwoCycle`](ConcordanceFactors/ThreeTwoCycle.lean) |
| The concordance factors of a 3₂-cycle, the second entry | [`Nanuq.ThreeTwo.nmscCF_N₃_acbd`](ConcordanceFactors/ThreeTwoCycle.lean#L707) | [`ThreeTwoCycle`](ConcordanceFactors/ThreeTwoCycle.lean) |
| The concordance factors of a 3₂-cycle, the third entry | [`Nanuq.ThreeTwo.nmscCF_N₃_adbc`](ConcordanceFactors/ThreeTwoCycle.lean#L721) | [`ThreeTwoCycle`](ConcordanceFactors/ThreeTwoCycle.lean) |
| The tree-like parameters of a 3₂-cycle are a polynomial region | [`Nanuq.figure5_treelike_iff`](ConcordanceFactors/Proposition10.lean#L48) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| Uniform x is exponential t | [`Nanuq.map_neg_log_uniform`](ConcordanceFactors/Proposition10.lean#L62) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| The tree-like region of (x₁, x₃) | [`Nanuq.figure5_le_of_x₁`](ConcordanceFactors/Proposition10.lean#L112) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| The area of the tree-like region | [`Nanuq.area_figure5_region`](ConcordanceFactors/Proposition10.lean#L136) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| Incomplete lineage sorting on a rooted 3-taxon tree | [`Nanuq.msc_rooted_match_lt_half`](ConcordanceFactors/Proposition10.lean#L325) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| A 3₂-cycle with a long edge below its hybrid node is tree-like | [`Nanuq.three_two_treelike_of_length`](ConcordanceFactors/Proposition10.lean#L733) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| Proposition 10 | [`Nanuq.proposition10`](ConcordanceFactors/Proposition10.lean#L871) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| The branch length hypotheses of Proposition 10 are not necessary | [`Nanuq.figure5_treelike_of_short`](ConcordanceFactors/Proposition10.lean#L415) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| The tree-like region of (x₁, M) | [`Nanuq.figure5_le_of_M`](ConcordanceFactors/Proposition10.lean#L191) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| The area of the region of (x₁, M) | [`Nanuq.area_figure5_M_region`](ConcordanceFactors/Proposition10.lean#L226) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |
| M ≤ 1/2 | [`Nanuq.figure5_le_of_M_half`](ConcordanceFactors/Proposition10.lean#L309) | [`Proposition10`](ConcordanceFactors/Proposition10.lean) |

### [`SplitSystems/`](SplitSystems): network split systems (lines 886-1003)

| Result | Lean | Module |
| --- | --- | --- |
| Definition 11, for a given ordering | [`Nanuq.IsCircularOrdering`](SplitSystems/Splits.lean#L76) | [`Splits`](SplitSystems/Splits.lean) |
| Definition 11 | [`Nanuq.IsCircular`](SplitSystems/Splits.lean#L81) | [`Splits`](SplitSystems/Splits.lean) |
| A cyclic permutation of a circular ordering | [`Nanuq.isCircularOrdering_rotate`](SplitSystems/Splits.lean#L204) | [`Splits`](SplitSystems/Splits.lean) |
| The inversion of a circular ordering | [`Nanuq.isCircularOrdering_reverse`](SplitSystems/Splits.lean#L232) | [`Splits`](SplitSystems/Splits.lean) |
| The splits of a tree are circular | [`Nanuq.isCircular_splitsOf`](SplitSystems/Splits.lean#L261) | [`Splits`](SplitSystems/Splits.lean) |
| Weighted split systems | [`Nanuq.IsWeightedSplitSystem`](SplitSystems/Splits.lean#L87) | [`Splits`](SplitSystems/Splits.lean) |
| The distance of a weighted split system | [`Nanuq.splitDist`](SplitSystems/Splits.lean#L91) | [`Splits`](SplitSystems/Splits.lean) |
| The support of a weighted split system | [`Nanuq.splitSupport`](SplitSystems/Splits.lean#L96) | [`Splits`](SplitSystems/Splits.lean) |
| d_ω is nonnegative | [`Nanuq.splitDist_nonneg`](SplitSystems/Splits.lean#L310) | [`Splits`](SplitSystems/Splits.lean) |
| d_ω(x, x) = 0 | [`Nanuq.splitDist_self`](SplitSystems/Splits.lean#L314) | [`Splits`](SplitSystems/Splits.lean) |
| d_ω is symmetric | [`Nanuq.splitDist_comm`](SplitSystems/Splits.lean#L319) | [`Splits`](SplitSystems/Splits.lean) |
| Definition 12, weighted split systems | [`Nanuq.IsCircularWeighted`](SplitSystems/Splits.lean#L100) | [`Splits`](SplitSystems/Splits.lean) |
| Definition 12, distances | [`Nanuq.IsCircularDistance`](SplitSystems/Splits.lean#L104) | [`Splits`](SplitSystems/Splits.lean) |
| Definition 13, as printed | [`Nanuq.IsDisplayedTree`](SplitSystems/Grove.lean#L59) | [`Grove`](SplitSystems/Grove.lean) |
| Definition 13 | [`Nanuq.grove`](SplitSystems/Grove.lean#L83) | [`Grove`](SplitSystems/Grove.lean) |
| The grove is a proper part of the trees of N^u | [`Nanuq.grove_ssubset_containedTrees`](SplitSystems/Circular/GroveTrees.lean#L60) | [`GroveTrees`](SplitSystems/Circular/GroveTrees.lean) |
| The 2- and 3-cycles | [`Nanuq.displayedSides_eq_of_small_cycle`](SplitSystems/Grove.lean#L106) | [`Grove`](SplitSystems/Grove.lean) |
| The size of the grove | [`Nanuq.card_grove`](SplitSystems/Grove.lean#L117) | [`Grove`](SplitSystems/Grove.lean) |
| Definition 14, the splits | [`Nanuq.minusSplits`](SplitSystems/Grove.lean#L130) | [`Grove`](SplitSystems/Grove.lean) |
| Definition 14, the weighted split systems | [`Nanuq.IsMinusWeighting`](SplitSystems/Grove.lean#L134) | [`Grove`](SplitSystems/Grove.lean) |
| Theorem 15 (Gambette et al. 2012, Theorem 2) | [`External.Gambette2012.theorem2`](External/Gambette2012/Theorem2.lean#L537) | [`Theorem2`](External/Gambette2012/Theorem2.lean) |
| 𝒮(N⁻) ⊆ 𝒮(N^u) | [`Nanuq.minusSplits_subset_minusUnderlying`](SplitSystems/Circular.lean#L256) | [`Circular`](SplitSystems/Circular.lean) |
| Corollary 16 | [`Nanuq.corollary16`](SplitSystems/Circular.lean#L294) | [`Circular`](SplitSystems/Circular.lean) |
| The undirected edges of a cycle | [`Nanuq.card_cycle_undirected`](SplitSystems/GroveBridge.lean#L1060) | [`GroveBridge`](SplitSystems/GroveBridge.lean) |
| The hybrid edges of a cycle | [`Nanuq.card_cycle_directed`](SplitSystems/GroveBridge.lean#L1079) | [`GroveBridge`](SplitSystems/GroveBridge.lean) |
| Cycle splits | [`Nanuq.IsCycleSplit`](SplitSystems/GroveStructure.lean#L91) | [`GroveStructure`](SplitSystems/GroveStructure.lean) |
| Cut splits | [`Nanuq.IsCutSplit`](SplitSystems/GroveStructure.lean#L88) | [`GroveStructure`](SplitSystems/GroveStructure.lean) |

### [`QuartetDistance/`](QuartetDistance): the quartet distance (lines 1007-1181), and the quartet networks of Definition 20

| Result | Lean | Module |
| --- | --- | --- |
| The types of cycles of a level-1 quartet network | [`Nanuq.Quartet.cycleType_bounds`](QuartetDistance/Class.lean#L495) | [`Class`](QuartetDistance/Class.lean) |
| A 4₁-cycle or a 3₂-cycle, but not both | [`Nanuq.Quartet.not_hasCycleType_four_one_and_three_two`](QuartetDistance/Class.lean#L530) | [`Class`](QuartetDistance/Class.lean) |
| Proposition 9, in the source's terms | [`Nanuq.Quartet.proposition9_source`](QuartetDistance/Class.lean#L565) | [`Class`](QuartetDistance/Class.lean) |
| The quartet weight function w_T | [`Nanuq.treeQuartetWeight`](QuartetDistance/SplitWeights.lean#L48) | [`SplitWeights`](QuartetDistance/SplitWeights.lean) |
| d_{w_T} is a tree metric | [`Nanuq.splitDist_treeQuartetWeight_eq_treeMetric`](QuartetDistance/SplitWeights.lean#L157) | [`SplitWeights`](QuartetDistance/SplitWeights.lean) |
| The weights w_T are positive | [`Nanuq.quartetWeight_pos`](QuartetDistance/SplitWeights.lean#L196) | [`SplitWeights`](QuartetDistance/SplitWeights.lean) |
| Theorem 17 | [`Nanuq.theorem17`](QuartetDistance/SplitWeights.lean#L238) | [`SplitWeights`](QuartetDistance/SplitWeights.lean) |
| Definition 18 | [`Nanuq.omegaMinus`](QuartetDistance/SplitWeights.lean#L273) | [`SplitWeights`](QuartetDistance/SplitWeights.lean) |
| The support of w_T | [`Nanuq.splitSupport_treeQuartetWeight`](QuartetDistance/SplitWeights.lean#L213) | [`SplitWeights`](QuartetDistance/SplitWeights.lean) |
| The support of ω_{N⁻} | [`Nanuq.splitSupport_omegaMinus`](QuartetDistance/Theorem23.lean#L103) | [`Theorem23`](QuartetDistance/Theorem23.lean) |
| ω_{N⁻} is circular | [`Nanuq.isCircularWeighted_omegaMinus`](QuartetDistance/Corollary24.lean#L37) | [`Corollary24`](QuartetDistance/Corollary24.lean) |
| Lemma 19 | [`Nanuq.lemma19`](QuartetDistance/SplitWeights.lean#L286) | [`SplitWeights`](QuartetDistance/SplitWeights.lean) |
| Definition 20 (qTilde) | [`Nanuq.Quartet.qTilde`](QuartetDistance/Contract.lean#L423) | [`Contract`](QuartetDistance/Contract.lean) |
| Definition 20, Q̃ is a tree or a 4-cycle | [`Nanuq.Quartet.qTilde_tree_or_cycle`](QuartetDistance/Class.lean#L337) | [`Class`](QuartetDistance/Class.lean) |
| Definition 20 (rhoTilde) | [`Nanuq.Quartet.rhoTilde`](QuartetDistance/Class.lean#L38) | [`Class`](QuartetDistance/Class.lean) |
| ρ_xy on a tree | [`Nanuq.rhoTilde_of_hasQuartetTopology`](QuartetDistance/SplitWeights.lean#L370) | [`SplitWeights`](QuartetDistance/SplitWeights.lean) |
| ρ_xy on a 4-cycle is the average over its two trees | [`Nanuq.rhoTilde_of_hasFourCycleTopology`](QuartetDistance/SplitWeights.lean#L416) | [`SplitWeights`](QuartetDistance/SplitWeights.lean) |
| Lemma 21 | [`Nanuq.lemma21`](QuartetDistance/Theorem23.lean#L275) | [`Theorem23`](QuartetDistance/Theorem23.lean) |
| Definition 22 | [`Nanuq.Quartet.sourceDistance`](QuartetDistance/Class.lean#L47) | [`Class`](QuartetDistance/Class.lean) |
| On a tree, d_{Q,N⁻} is the distance of Theorem 17 | [`Nanuq.sourceDistance_of_tree`](QuartetDistance/Theorem23.lean#L496) | [`Theorem23`](QuartetDistance/Theorem23.lean) |
| Theorem 23 | [`Nanuq.theorem23`](QuartetDistance/Theorem23.lean#L453) | [`Theorem23`](QuartetDistance/Theorem23.lean) |
| Corollary 24 | [`Nanuq.corollary24`](QuartetDistance/Corollary24.lean#L46) | [`Corollary24`](QuartetDistance/Corollary24.lean) |

### [`SplitsGraphs/`](SplitsGraphs): splits graphs (lines 1183-1665)

| Result | Lean | Module |
| --- | --- | --- |
| A circular distance determines its circular weighted split system | [`Nanuq.C35.eq_of_splitDist_eq`](SplitsGraphs/Corollary35.lean#L140) | [`Corollary35`](SplitsGraphs/Corollary35.lean) |
| An edge of a tree of the grove is a cycle edge or a cut edge | [`Nanuq.isCutEdgeOf_or_single`](SplitsGraphs/NetworkSplits.lean#L712) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| A cut split is on every tree of the grove | [`Nanuq.mem_of_isCutSplit`](SplitsGraphs/NetworkSplits.lean#L724) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| A cycle split is not on every tree of the grove | [`Nanuq.exists_not_mem_of_isCycleSplit`](SplitsGraphs/NetworkSplits.lean#L736) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| The edges of 2- and 3-cycles induce only cut edges | [`Nanuq.not_inducesCycleEdge_of_small`](SplitsGraphs/NetworkSplits.lean#L786) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| A k-cycle, k ≥ 4, induces k - 3 cycle edges on any tree of the grove | [`Nanuq.card_inducesCycleEdge`](SplitsGraphs/NetworkSplits.lean#L807) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| Cut splits are the splits of the cut edges of N⁻ | [`Nanuq.isCutSplit_iff`](SplitsGraphs/NetworkSplits.lean#L886) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| Cycle splits and cut splits partition 𝒮(N⁻) | [`Nanuq.isCycleSplit_iff_not_isCutSplit`](SplitsGraphs/NetworkSplits.lean#L896) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| Lemma 25, its proof | [`Nanuq.groveOf_contractedMinus`](SplitsGraphs/Lemma25.lean#L621) | [`Lemma25`](SplitsGraphs/Lemma25.lean) |
| Lemma 25 | [`Nanuq.lemma25`](SplitsGraphs/Lemma25.lean#L640) | [`Lemma25`](SplitsGraphs/Lemma25.lean) |
| Lemma 26 | [`Nanuq.lemma26`](SplitsGraphs/NetworkSplits.lean#L923) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| Lemma 27, only if | [`Nanuq.lemma27_imp`](SplitsGraphs/NetworkSplits.lean#L953) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| Lemma 27, corrected | [`Nanuq.lemma27`](SplitsGraphs/NetworkSplits.lean#L1162) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| A cycle split is incompatible with a cycle split of another tree | [`Nanuq.exists_incompatible_of_isCycleSplit`](SplitsGraphs/NetworkSplits.lean#L1202) | [`NetworkSplits`](SplitsGraphs/NetworkSplits.lean) |
| Outer-labelled planar splits graphs | [`Nanuq.IsOuterLabelledPlanarSplitsGraph`](SplitsGraphs/PlaneSplitsGraph.lean#L108) | [`PlaneSplitsGraph`](SplitsGraphs/PlaneSplitsGraph.lean) |
| The blobs of a graph | [`Nanuq.InSameBlob`](SplitsGraphs/PlaneSplitsGraph.lean#L128) | [`PlaneSplitsGraph`](SplitsGraphs/PlaneSplitsGraph.lean) |
| Properties (1)-(3) of Lemma 28 | [`Nanuq.HasFrontierProperties`](SplitsGraphs/PlaneSplitsGraph.lean#L148) | [`PlaneSplitsGraph`](SplitsGraphs/PlaneSplitsGraph.lean) |
| Lemma 28 | [`Nanuq.lemma28`](SplitsGraphs/Lemma28.lean#L108) | [`Lemma28`](SplitsGraphs/Lemma28.lean) |
| Definition 29 | [`Nanuq.IsFrontierMinimal`](SplitsGraphs/PlaneSplitsGraph.lean#L160) | [`PlaneSplitsGraph`](SplitsGraphs/PlaneSplitsGraph.lean) |
| Proposition 30 | [`Nanuq.proposition30`](SplitsGraphs/Proposition30.lean#L1056) | [`Proposition30`](SplitsGraphs/Proposition30.lean) |
| Proposition 30, the Circular Network Algorithm | [`Nanuq.proposition30_cna`](SplitsGraphs/Proposition30.lean#L1134) | [`Proposition30`](SplitsGraphs/Proposition30.lean) |
| The minimality of Dress and Huson | [`Nanuq.cna_min_edges`](SplitsGraphs/Proposition30.lean#L1150) | [`Proposition30`](SplitsGraphs/Proposition30.lean) |
| The tree of blobs of a graph | [`Nanuq.graphTreeOfBlobs`](SplitsGraphs/PlaneSplitsGraph.lean#L136) | [`PlaneSplitsGraph`](SplitsGraphs/PlaneSplitsGraph.lean) |
| Corollary 31 | [`Nanuq.corollary31`](SplitsGraphs/Corollary31.lean#L195) | [`Corollary31`](SplitsGraphs/Corollary31.lean) |
| Lemma 32, the splits | [`Nanuq.lemma32_splits`](SplitsGraphs/CycleSplits.lean#L579) | [`CycleSplits`](SplitsGraphs/CycleSplits.lean) |
| Lemma 32, the blocks | [`Nanuq.lemma32_blocks`](SplitsGraphs/CycleSplits.lean#L608) | [`CycleSplits`](SplitsGraphs/CycleSplits.lean) |
| Lemma 32, the weights, corrected | [`Nanuq.lemma32_card`](SplitsGraphs/CycleSplits.lean#L663) | [`CycleSplits`](SplitsGraphs/CycleSplits.lean) |
| Lemma 32, compatibility | [`Nanuq.lemma32_compatible`](SplitsGraphs/CycleSplits.lean#L761) | [`CycleSplits`](SplitsGraphs/CycleSplits.lean) |
| Lemma 32, the circular ordering | [`Nanuq.lemma32_order`](SplitsGraphs/CycleSplits.lean#L904) | [`CycleSplits`](SplitsGraphs/CycleSplits.lean) |
| Lemma 32, the counts | [`Nanuq.lemma32_count`](SplitsGraphs/CycleSplits.lean#L1005) | [`CycleSplits`](SplitsGraphs/CycleSplits.lean) |
| Lemma 33 | [`Nanuq.lemma33`](SplitsGraphs/Lemma33.lean#L1173) | [`Lemma33`](SplitsGraphs/Lemma33.lean) |
| Lemma 33 as an m-dart | [`Nanuq.lemma33_isDartFrontier`](SplitsGraphs/Lemma33.lean#L1312) | [`Lemma33`](SplitsGraphs/Lemma33.lean) |
| The frontier of an m-dart | [`Nanuq.IsDartFrontier`](SplitsGraphs/Lemma33.lean#L150) | [`Lemma33`](SplitsGraphs/Lemma33.lean) |
| The graph of Theorem 34 | [`Nanuq.dartGraph`](SplitsGraphs/DartGraph.lean#L112) | [`DartGraph`](SplitsGraphs/DartGraph.lean) |
| Theorem 34 | [`Nanuq.theorem34`](SplitsGraphs/Theorem34.lean#L220) | [`Theorem34`](SplitsGraphs/Theorem34.lean) |
| Figure 6 | [`Nanuq.Figure6.figure6`](SplitsGraphs/Figure6.lean#L209) | [`Figure6`](SplitsGraphs/Figure6.lean) |
| Theorem 34 in reverse | [`Nanuq.reverse_interp`](SplitsGraphs/DartGraph.lean#L481) | [`DartGraph`](SplitsGraphs/DartGraph.lean) |
| Corollary 35 | [`Nanuq.corollary35`](SplitsGraphs/Corollary35.lean#L267) | [`Corollary35`](SplitsGraphs/Corollary35.lean) |

### [`Algorithm/`](Algorithm): the algorithm (lines 1669-2133)

| Result | Lean | Module |
| --- | --- | --- |
| Step 2 | [`Nanuq.classify`](Algorithm/Consistency.lean#L98) | [`Consistency`](Algorithm/Consistency.lean) |
| Step 3 | [`Nanuq.nanuqDistance`](Algorithm/Consistency.lean#L116) | [`Consistency`](Algorithm/Consistency.lean) |
| Step 4 | [`Nanuq.step4`](Algorithm/Step4.lean#L158) | [`Step4`](Algorithm/Step4.lean) |
| Step 5 | [`Nanuq.IsStep5Output`](Algorithm/Theorem36Full.lean#L46) | [`Theorem36Full`](Algorithm/Theorem36Full.lean) |
| All O(n²) splits consistent with some circular ordering of the taxa | [`Nanuq.card_circularSplits_le`](Algorithm/Counts.lean#L29) | [`Counts`](Algorithm/Counts.lean) |
| The time of Steps 1 to 3, and the sum of the steps | [`Nanuq.nanuqOperations_le`](Algorithm/Counts.lean#L38) | [`Counts`](Algorithm/Counts.lean) |
| The program's ordering gives an output of Step 4 | [`Nanuq.mem_step4_of_findOrderingM`](Algorithm/RunningTime.lean#L65) | [`RunningTime`](Algorithm/RunningTime.lean) |
| Step 5, counted | [`Nanuq.step5M`](Algorithm/RunningTime.lean#L89), [`Nanuq.step5M_ret`](Algorithm/RunningTime.lean#L304), [`Nanuq.isStep5Output_of_isDrawing`](Algorithm/RunningTime.lean#L321) | [`RunningTime`](Algorithm/RunningTime.lean) |
| The time for the Circular Network Algorithm in Step 5 is O(n⁴) | [`Nanuq.step5M_time_le`](Algorithm/RunningTime.lean#L332) | [`RunningTime`](Algorithm/RunningTime.lean) |
| Steps 1 to 5, counted, given a bound on the time of the least squares fit of Step 4 | [`Nanuq.nanuqOperations_counted_le`](Algorithm/RunningTime.lean#L358) | [`RunningTime`](Algorithm/RunningTime.lean) |
| Thus the total time for NANUQ is O(n⁴ m), when the least squares fit of Step 4 takes O(n⁴ m) | [`Nanuq.runningTime`](Algorithm/RunningTime.lean#L388) | [`RunningTime`](Algorithm/RunningTime.lean) |
| Theorem 36, corrected | [`Nanuq.theorem36`](Algorithm/Theorem36.lean#L55) | [`Theorem36`](Algorithm/Theorem36.lean) |
| Theorem 36, the steps after the distance | [`Nanuq.theorem36_output`](Algorithm/Theorem36.lean#L73) | [`Theorem36`](Algorithm/Theorem36.lean) |
| Theorem 36 for generic parameters | [`Nanuq.theorem36_generic`](Algorithm/Theorem36.lean#L85) | [`Theorem36`](Algorithm/Theorem36.lean) |
| Theorem 36 through Step 4 | [`Nanuq.theorem36_step4`](Algorithm/Step4.lean#L248) | [`Step4`](Algorithm/Step4.lean) |
| Theorem 36, the whole conclusion | [`Nanuq.theorem36_full`](Algorithm/Theorem36Full.lean#L135) | [`Theorem36Full`](Algorithm/Theorem36Full.lean) |
| Theorem 36 with gene trees on subsets of the taxa, given Proposition 9 | [`Nanuq.theorem36_missing_of_proposition9`](Algorithm/MissingTaxa.lean#L169) | [`MissingTaxa`](Algorithm/MissingTaxa.lean) |
| Theorem 36 with gene trees on subsets of the taxa | [`Nanuq.theorem36_missing`](Algorithm/MissingTaxa.lean#L196) | [`MissingTaxa`](Algorithm/MissingTaxa.lean) |
| Theorem 36 for generic parameters, with gene trees on subsets of the taxa | [`Nanuq.theorem36_generic_missing`](Algorithm/MissingTaxa.lean#L211) | [`MissingTaxa`](Algorithm/MissingTaxa.lean) |
| Consistency without ILS | [`Nanuq.theorem36_noILS`](Algorithm/NoILS.lean#L436) | [`NoILS`](Algorithm/NoILS.lean) |
| Consistency without ILS, the whole algorithm | [`Nanuq.theorem36_full_noILS`](Algorithm/NoILSFull.lean#L36) | [`NoILSFull`](Algorithm/NoILSFull.lean) |
| Consistency without ILS, the limit of the gene tree distribution | [`Nanuq.tendsto_geneTreeDist_hybridDist`](Algorithm/NoILSLimit.lean#L668) | [`NoILSLimit`](Algorithm/NoILSLimit.lean) |
| Consistency without ILS, the limit of the concordance factors | [`Nanuq.tendsto_nmscCF_hybridCF`](Algorithm/NoILSLimit.lean#L700) | [`NoILSLimit`](Algorithm/NoILSLimit.lean) |

### The Challenge's definitions

[`Defs.lean`](Defs.lean) restates in Mathlib's vocabulary the definitions that the Challenge needs, between the markers
that [`scripts/sync_challenge_defs.py`](../scripts/sync_challenge_defs.py) copies; [`Nanuq.Model.theorem36`](Bridge/Statements.lean#L39) and
[`Nanuq.Model.theorem36_generic`](Bridge/Statements.lean#L65) ([`Bridge/Statements.lean`](Bridge/Statements.lean)) are Theorem 36 on them.

## Helper modules

The proofs of the longer results keep their steps in a directory beside them, with names that say what they hold:
[`SplitSystems/GroveStructure/`](SplitSystems/GroveStructure) (the trees of the parent choices, the order of a cycle,
their clusters and splits), [`SplitSystems/Circular/`](SplitSystems/Circular) (`N^u`, `N_c^u`, the trees they contain,
and why `N_c^u` is a network of Gambette et al.), [`SplitsGraphs/Contraction/`](SplitsGraphs/Contraction) (contracting
splits in a plane splits graph through its rotation system), [`SplitsGraphs/Lemma28/`](SplitsGraphs/Lemma28),
[`SplitsGraphs/DartGraph/`](SplitsGraphs/DartGraph) (the cycles of `N_c^u` and the subdivisions of the graph of
Theorem 34), [`SplitsGraphs/Theorem34/`](SplitsGraphs/Theorem34) (the bridges, blobs, corners and frontier of a
frontier-minimal splits graph for `𝒮(N⁻)`, and the isomorphism), [`SplitsGraphs/Figure6/`](SplitsGraphs/Figure6) (the
network of Table 1). [`ConcordanceFactors/Placement.lean`](ConcordanceFactors/Placement.lean) is the calculus of
lineages placed at vertices on which the proof of Proposition 9 runs.

## Names kept for other repositories

lean4-ectoblob uses some declarations under their names in the namespace `External.AllmanBanosRhodes2019`, which the
modules that declare them give as deprecated aliases of the theorems and exports of the definitions.
