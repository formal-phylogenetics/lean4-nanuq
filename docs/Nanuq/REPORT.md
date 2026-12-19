# Audit of NANUQ and its formalization

Paper: E. S. Allman, H. Baños, J. A. Rhodes, *NANUQ: a method for inferring species networks from gene trees under the
coalescent model*, Algorithms Mol. Biol. 14 (2019), 24, <https://doi.org/10.1186/s13015-019-0159-2>, arXiv
[1905.07050](https://arxiv.org/abs/1905.07050) v1, the only version. The audit was made against the LaTeX source of
arXiv v1 (`nanuq_bmc.tex`); the published text (Europe PMC, PMC6896299) has the same wording in the passages quoted
below. "Line N" is line N of that source. Result numbers are the paper's, on its shared counter (Definition 6 is
level-1, Definition 8 tree-like, Definitions 11-14 the split systems, Definition 29 frontier-minimality).

Status of the formalization:

- **Proved.** Every result of the paper: Propositions 9, 10 and 30, Theorems 15, 17, 23 and 34, Corollaries 16, 24, 31
  and 35, Lemmas 19, 21, 25-28, 32 and 33, and Theorem 36 in full, through Steps 4 and 5 and the reading of the output
  by Theorem 34; the claims of the running text (the `3₂`-cycles, the grove, the cycle and cut splits, the m-darts,
  Theorem 34 in reverse, the network of Figure 6, the remark that NANUQ is consistent without incomplete lineage
  sorting); the five steps of the algorithm; and its running time, with the ordering of Step 4 and Step 5 counted as
  programs in a unit-cost model, given a bound on the time of the least squares fit of Step 4 (below). The definitions
  are stated as printed, or are the library's with bridges to the printed ones. Where a printed statement is false, its
  corrected form is proved and the failure is a theorem (Sections 3 and 4).
- **Cited results** (Section 2). Those of Gambette, Berry, Paul 2012, Huson, Rupp, Scornavacca 2010, Dress, Huson 2004,
  Bandelt, Dress 1992, Bryant, Moulton 2004 and Bryant, Moulton, Spillner 2007 are stated in their sources' terms in
  [`Nanuq/External/`](../../Nanuq/External) and proved there, the running times of the ordering of Neighbor-Net and of
  the Circular Network Algorithm included, in a unit-cost model. Those of Mitchell, Allman, Rhodes 2019, Rhodes 2020 and
  Huber et al. 2025 are proved in the hub's library, lean4-phylo-network; those of Allman et al. 2023 and TINNiK in
  their repositories, lean4-allman2023 and lean4-tinnik, and restated in [`Nanuq/External/`](../../Nanuq/External).
  Proposition 9, which the paper takes from Baños 2019, is proved by the formalization's own argument. The other facts
  that the paper takes from Baños 2019 and Solís-Lemus, Ané 2016 are used by no proof: that `CF_abcd` depends only on
  the quartet network `Q_abcd` (lines 631-633), which the root library proves at every inheritance correlation
  ([`Phylogenetics.NMSC.nmscCF_inducedNetwork`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Induced.lean#L76)), and the formula of Figure 5 (lines 769-787), which is not proved in
  general.
  Proposition 9 is stated on four taxa of the whole network (Section 6), Proposition 10 is proved on `N⁺` from the
  definition of the concordance factor (Section 7), and the formula of Figure 5 is derived only for the network of
  Figure 5 at independent inheritance.
- **Assumed.** The time of the non-negative least squares fit of the split weights in Step 4: a parameter `ls` of
  [`Nanuq.runningTime`](../../Nanuq/Algorithm/RunningTime.lean#L388), the running time `O(n⁴ m)`, which holds when `ls` is `O(n⁴ m)`. The paper bounds all of Step 4 by
  `O(n³)`, citing Bryant, Moulton 2004, whose bound is for "the basic algorithm", which they set apart from the
  weighting (E24); no cited source gives a bound for the fit. No other theorem uses this hypothesis. Everything else is
  proved.
- **Build.** `lake build` passes; the only `sorry`s are the statements of the Challenge. There is no `axiom`,
  `native_decide` or `implemented_by`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks every declaration of
  this repository and of the libraries it requires: all depend only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- **Challenge.** [`palomar/Nanuq/Challenge.lean`](../../palomar/Nanuq/Challenge.lean), which imports only Mathlib,
  states Theorem 36 down to the distance of Step 3, the statement of record: [`NanuqChallenge.theorem36`](../../palomar/Nanuq/Challenge.lean#L591), with the
  correction of E18, and [`NanuqChallenge.theorem36_generic`](../../palomar/Nanuq/Challenge.lean#L611), with the printed hypothesis, for generic parameters.
  Theorem 36 in full is [`Nanuq.theorem36_full`](../../Nanuq/Algorithm/Theorem36Full.lean#L135), in the library; its splits graphs and plane drawings do not fit in a
  Challenge. Comparator accepts the Solution under Lean's kernel and NanoDa.
- **Statements changed.** Definition 11, Theorems 15, 17, 34 and 36, Corollary 24, Lemmas 27, 28 and 32, Proposition
  30, and the claims of the running text on the grove (E4) and on the supports of `w_T` and `ω_{N⁻}` (E8) are false as
  printed and are proved in corrected form; the uniqueness of lines 939-940, imprecise as printed, is proved in its
  precise form (E3). Section 6 lists the corrections.
- **Proofs.** They follow the paper's arguments, except the departures of Section 7, each forced by an error or a gap
  of the paper or of a source, or by the representation. The route check compares every proof with the paper's.
- **Review.** The statements and the proofs had independent reviews, which [`CREDITS.md`](CREDITS.md) describes; no
  person has reviewed them.

## 1. Summary

| Kind | E | Finding |
| --- | --- | --- |
| Error | E2 | Definition 11 asks `p < q`, which excludes the trivial splits; `p ≤ q` is meant |
| Error | E4 | The grove is a proper part of the trees of `N^u` for a cycle of size `m ≥ 5`, not for `m = 4` |
| Error | E9 | Lemma 27, "if": false for cycles of size `m ≥ 5`; the corrected statement needs `k < ℓ` |
| Error | E10 | Lemma 28 and Proposition 30 (second part) are false for split systems without the trivial splits |
| Error | E12 | Lemma 32: `2^{k-1}` is the number of trees, not the weight; "(eq:s1) are incompatible with (eq:s2)" holds only for `i < j` |
| Error | E13 | Proofs of Lemma 33 and Theorem 34: two cycle splits need not be incompatible or both incompatible with a third |
| Error | E15 | Theorem 34, step 1, must also suppress the vertex of degree two that a 2-cycle leaves |
| Error | E18 | Theorem 36 is false as printed: its hypothesis allows the centroid concordance factor, at which it fails |
| Error | E22 | Proof of Theorem 36: the level must be the maximum of the `α'_m`, not the minimum |
| Gap | E1 | Proposition 10's proof rests on an extension of the `3₂`-cycle computation asserted "without difficulty" |
| Gap | E6 | Corollary 16 applies Theorem 15 to `N^u`, which is not one of Gambette et al.'s networks when `N⁻` has 2- or 3-cycles |
| Gap | E11 | Proposition 30's proof uses the algorithm's frontier count for systems without the trivial splits |
| Gap | E14 | Proof of Lemma 33: the bounds on the frontier paths do not put the blocks in order |
| Gap | E16 | Proof of Theorem 34: Lemma 33 is applied to a contraction without checking that it is frontier-minimal |
| Gap | E17 | Corollary 35's derivation tells trees from 4-cycles by tree-like concordance factors, which fails on an open set of parameters |
| Gap | E19 | Proof of Theorem 36: it stops at the distance; Steps 4 and 5 need the consistency of Neighbor-Net, which is not cited for it |
| Gap | E20 | Proof of Theorem 36: the maximum likelihood topologies are the true ones with probability tending to one, used without proof |
| Gap | E21 | Proof of Theorem 36: `α'_m = P(W_m > md/2)` is not a number |
| Gap | E24 | The running time takes `O(n³)` for Step 4 from Bryant, Moulton 2004, who state it for "the basic algorithm", which they set apart from the least squares weighting; the weights have no bound in the sources |
| Missing hypothesis | E5 | Theorem 15 needs two taxa |
| Missing hypothesis | E7 | Theorem 17 needs `x ≠ y` |
| Missing hypothesis | E8 | `supp(ω_{N⁻}) = 𝒮(N⁻)` and Corollary 24 need `\|X\| ≠ 2` |
| Missing hypothesis | E10, E18 | the trivial splits and three taxa in Lemma 28 and Proposition 30; no centroid concordance factor in Theorem 36 |
| Imprecise statement | E3 | A circular distance determines its weighted split system among the circular ones only |
| Typo | E23 | "Lemma 5.10.1 of [HusonRuppScorn]" for the text before that lemma |
| Redundant hypotheses | Section 5 | Lemma 26 holds for every split; several claims hold without the level-1 hypothesis; Theorem 36 to the distance uses binarity only through Proposition 9 |
| Use of cited results | Section 2 | Theorem 15 applied outside its class (E6); Dress, Huson 2004 used beyond its statements (E10, E11); Neighbor-Net's consistency used without citation (E19); the running time of Neighbor-Net's basic algorithm applied to its least squares weights (E24) |

Every result holds in a corrected form. Theorem 36 at the centroid and Lemma 27's "if" for `m ≥ 5` are false; Lemma 28
and Proposition 30 hold with the trivial splits in the system, which is how NANUQ applies them through its algorithm.

## 2. Results from prior work and how the paper uses them

### Proved in `External/` and in the required libraries

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| Theorem 2: a split system is circular iff it is consistent with an unrooted level-1 network (the paper's Theorem 15) | Corollary 16 (lines 997-1003) | Gambette, Berry, Paul 2012 | [`External.Gambette2012.theorem2`](../../Nanuq/External/Gambette2012/Theorem2.lean#L538) | forward: the source's on four taxa or more, an edge or a star on two or three (Section 7); converse: the formalization's, by a traversal of a spanning tree around each cycle, where the source orders the leaves around an outerplanar embedding (Section 7) |
| Theorem 2: on a binary tree the quartet distance is the tree metric of `w_T` (the paper's Theorem 17) | Theorem 23 (line 1145), the distance on a tree (line 1136) | Rhodes 2020 | [`External.Rhodes2020.theorem2`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/Rhodes2020/Theorem2.lean#L767), restated as [`Nanuq.theorem17`](../../Nanuq/QuartetDistance/SplitWeights.lean#L238) | proved in lean4-phylo-network |
| Theorem 3 on circular collections: a circular distance determines its circular weighted split system | lines 939-940; Corollary 35; Step 4, through Bryant, Moulton, Spillner 2007 | Bandelt, Dress 1992, through Bryant, Moulton, Spillner 2007 | [`External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular`](../../Nanuq/External/BandeltDress1992/Theorem3.lean#L233) | the first step of the source's proof of Theorem 3 and two kinds of partial splits of the polygon (its Theorem 5), in place of its Theorems 1 and 2 (Section 7) |
| Split networks (Definitions 5.2.1-5.5.3); Theorem 5.5.2, the edges of one colour leave two components; the contraction of a split | splits graphs (lines 1313-1322); Proposition 30 (line 1397); Lemma 33, Theorem 34 | Huson, Rupp, Scornavacca 2010 | [`External.HusonRuppScornavacca2010.theorem5_5_2`](../../Nanuq/External/HusonRuppScornavacca2010/SplitNetwork.lean#L259), [`External.HusonRuppScornavacca2010.isSplitNetwork_contractSplit`](../../Nanuq/External/HusonRuppScornavacca2010/SplitNetwork.lean#L619) | Theorem 5.5.2: the book's proof. The contraction: the formalization's, the book saying "It follows from the definition" |
| The Circular Network Algorithm (Algorithms 1-4); Theorem 3, its output is a splits graph; Lemma 3, it has the fewest edges among the splits graphs with parallelogram faces | Step 5 (lines 1699-1702), Lemma 28, Proposition 30, lines 1434-1437, Theorem 36 | Dress, Huson 2004 | [`External.DressHuson2004.theorem3`](../../Nanuq/External/DressHuson2004/Correctness.lean#L195), [`External.DressHuson2004.exists_isDrawing`](../../Nanuq/External/DressHuson2004/Correctness.lean#L266), [`External.DressHuson2004.ncard_frontierEdges_of_isDrawing`](../../Nanuq/External/DressHuson2004/Correctness.lean#L301), [`External.DressHuson2004.lemma3`](../../Nanuq/External/DressHuson2004/Correctness.lean#L445) | Theorem 3: the source's induction, with the isometric colouring through the sides of the splits where the source says "clearly" and "by induction" (Section 7). The formalization's: planarity, the leaves on the frontier and the parallelogram faces, which the source asserts "by construction"; the number of frontier edges, not in the source; the lower bound of Lemma 3, for which the source counts only the edges of the output. **Used beyond its statements**: Lemma 28 needs facts on the blobs of the output and Proposition 30 the frontier count, which the source does not state; the invariant of the induction carries them. Lemmas 1 and 2, the running time ([`External.DressHuson2004.lemma1_time`](../../Nanuq/External/DressHuson2004/Time.lean#L298), [`External.DressHuson2004.lemma2`](../../Nanuq/External/DressHuson2004/Time.lean#L353)): the source's arguments, counted in a unit-cost model, the darts of the path and the skipped leaf edges from the invariant of the induction; the proof of Lemma 1 bounds the edges of the path by `k`, where the path can have `k + 1` (one for each split processed before the new one and incompatible with it, and `f_p`, `f_q`; Section 7) |
| Neighbor-Net, as an algorithm | Step 4 (lines 1696-1698) | Bryant, Moulton 2004 | [`External.BryantMoulton2004.IsNeighborNetOutput`](../../Nanuq/External/BryantMoulton2004/NeighborNet.lean#L686), [`External.BryantMoulton2004.isCircular_of_isNeighborNetOutput`](../../Nanuq/External/BryantMoulton2004/NeighborNet.lean#L711) | definitions after the pseudo-code of Bryant, Moulton, Spillner 2007, every resolution of its ties allowed, with positive reduction coefficients (Section 7); the circular output by the formalization's induction, the source saying "as can be proved using mathematical induction". The running time of the ordering, `O(n³)` ([`External.BryantMoulton2004.findOrderingM_time_le`](../../Nanuq/External/BryantMoulton2004/Time.lean#L497)): the formalization's count in a unit-cost model, the source stating it without a proof |
| Theorem 4.1: on a circular distance, Neighbor-Net returns its circular weighted split system | Step 4, in Theorem 36; not cited for it (E19) | Bryant, Moulton, Spillner 2007 | [`External.BryantMoultonSpillner2007.isNeighborNetOutput_splitDist_iff`](../../Nanuq/External/BryantMoultonSpillner2007/Consistency.lean#L272) | the source's proof, with the range of Theorem 4.8 and Lemma 4.7 repaired and the triangle inequality added to Proposition 4.3 (Section 7); the characterization of Chepoi and Fichet, which the source cites, by the formalization's argument |
| The T3 test of Step 2, and the bounds of its p-value by the tails of `χ²₁` and `χ²₂` | Step 2 (lines 1684-1690), Theorem 36 | Mitchell, Allman, Rhodes 2019 | [`Phylogenetics.t3PValue`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/MitchellAllmanRhodes2019/T3Test.lean#L83), [`Phylogenetics.QuartetTests.t3PValue_le_chiSqTwoTail`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/MitchellAllmanRhodes2019/T3Test.lean#L725), [`Phylogenetics.QuartetTests.half_chiSqOneTail_le_t3PValue`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/MitchellAllmanRhodes2019/T3Test.lean#L731) | proved in lean4-phylo-network |
| Theorem 5.1, forward: the split of a cut edge induces a cut-edge split on four taxa | not cited by the paper; the proof of Proposition 9 here | Huber et al. 2025 | [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25) | proved in lean4-phylo-network |
| The quartet trees, the LSA network, suppressing nodes of degree 2 | not cited by the paper, which is earlier; the reading of `N⁻` and `Q̃` | Allman et al. 2023 | [`Nanuq/External/Allman2023/`](../../Nanuq/External/Allman2023) | proved from lean4-allman2023 |
| Steps of the proof of Theorem 4: one quartet tree per gene tree, the centroid is non-generic, the tails of `χ²₂` | not cited by the paper, which is earlier; the proof of Theorem 36 repeats this argument | TINNiK | [`Nanuq/External/Tinnik/`](../../Nanuq/External/Tinnik) | proved from lean4-tinnik |
| Proposition 9 | its statement (lines 684-710) | Baños 2019 (line 684): part 1 is its Proposition 6 (pp. 518-519) with its equation (1); part 2 its Proposition 7 (p. 520), the segment of the taxa below the hybrid node in its proof and the bound strict, `CF_AB\|CD > 1/6`; part 3 the Cycle property of its Proposition 10 (p. 522), with the inequalities of its equation (8) (p. 517) and of its formula for Figure 21 (p. 524) | not used | the paper prints no proof; Proposition 9 is proved by the formalization's argument (Section 7) |

[`Nanuq/External/README.md`](../../Nanuq/External/README.md) and the README of each source's directory give the
statements, the sources' terms and the arguments in detail.

### Assumed

| Result | Where the paper uses it | Source | Hypothesis in the formalization | Why it is still assumed |
| --- | --- | --- | --- | --- |
| The least squares fit of the split weights of Step 4 takes `O(n³)` steps | the running time, Step 4 (lines 1712-1713) | none: the paper cites Bryant, Moulton 2004, whose `O(n³)` is for "the basic algorithm" and who call the weighting "the major computational difficulty" (E24) | `hls : ls ≤ c₁ (n⁴ m)` in [`Nanuq.runningTime`](../../Nanuq/Algorithm/RunningTime.lean#L388), for the time `ls` of the fit, weaker than the paper's `O(n³)` | no cited source bounds the time of the non-negative least squares fit; the formalization defines the fit as a minimizer ([`External.BryantMoulton2004.IsLeastSquaresFit`](../../Nanuq/External/BryantMoulton2004/NeighborNet.lean#L672)), not as an algorithm |

The ordering of Step 4 and Step 5 are programs in a unit-cost model (CSLib's time monad `TimeM ℕ`: an arithmetic
operation on reals, a comparison, a read or a write of a table entry, one step each), which compute the algorithms as
defined
([`External.BryantMoulton2004.findOrdering_findOrderingM_singletons`](../../Nanuq/External/BryantMoulton2004/Time.lean#L489),
[`External.DressHuson2004.runM_ret`](../../Nanuq/External/DressHuson2004/Time.lean#L343),
[`Nanuq.step5M_ret`](../../Nanuq/Algorithm/RunningTime.lean#L304)): the ordering takes at most `236 n³` steps, by the
formalization's count, and Step 5, which computes the map whose drawings are its outputs, at most `160 n⁴`
([`Nanuq.step5M_time_le`](../../Nanuq/Algorithm/RunningTime.lean#L332)), by Lemma 2 of Dress, Huson 2004 on the at most
`n²` splits of the ordering.

The facts that the paper takes from Solís-Lemus, Ané 2016 and Baños 2019 besides Proposition 9 are not assumed, and
no proof uses them: that `CF_abcd` depends only on the quartet network `Q_abcd` (lines 631-633), which the root library
proves at every inheritance correlation ([`Phylogenetics.NMSC.nmscCF_inducedNetwork`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Induced.lean#L76)), and the formula of Figure 5 for a
quartet network with a `3₂`-cycle (lines 769-787), which is not proved in general. Proposition 9 is stated on four
taxa of the whole network (Section 6), Proposition 10 is proved on `N⁺` from the definition of the concordance factor
(Section 7), and the formula of Figure 5 is derived for the network of Figure 5 at independent inheritance
([`Nanuq.ThreeTwo.nmscCF_N₃_abcd`](../../Nanuq/ConcordanceFactors/ThreeTwoCycle.lean#L693)).

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The Jordan curve theorem for polygons, the faces of a plane graph, Euler's formula | the frontier (lines 1332-1335), Proposition 30 (3) (lines 1425-1431), Lemma 33 ("whose frontier is a cycle", line 1519) | built in [`Nanuq/Basic/Planar/`](../../Nanuq/Basic/Planar) after Diestel, *Graph Theory*, Chapter 4: [`Polygon.IsSimple.regions_compl`](../../Nanuq/Basic/Planar/Jordan.lean#L295), [`SimpleGraph.PlaneDrawing.euler`](../../Nanuq/Basic/Planar/PlaneGraph.lean#L963), [`SimpleGraph.PlaneDrawing.exists_isCycle_boundary_eq`](../../Nanuq/Basic/Planar/Blocks.lean#L32) |
| Planar embeddings as rotation systems | the embedding that the Circular Network Algorithm keeps | [`CombinatorialMap`](../../Nanuq/Basic/Planar/CombinatorialMap.lean#L614), [`SimpleGraph.RotationSystem`](../../Nanuq/Basic/Planar/RotationSystem.lean#L50), and the realization of a planar rotation system by a drawing, [`SimpleGraph.RotationSystem.exists_planeDrawing`](../../Nanuq/Basic/Planar/Realization.lean#L44) |
| The splits of a binary tree are maximal for compatibility | Lemma 26 (lines 1268-1271) | proved in [`Nanuq/SplitsGraphs/NetworkSplits.lean`](../../Nanuq/SplitsGraphs/NetworkSplits.lean) |
| The splits of a tree are circular | line 920 | [`Nanuq.isCircular_splitsOf`](../../Nanuq/SplitSystems/Splits.lean#L256) |
| The law of large numbers, the continuous mapping theorem | Theorem 36 (lines 2001-2002, 2033) | the independent samples of lean4-phylo-network |
| On a rooted 3-taxon tree a gene tree matches the species tree with probability `1 - (2/3)e^{-t}` | lines 819-820 | [`Nanuq.msc_rooted_match_lt_half`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L325) |
| A uniform `x = e^{-t}` makes `t` exponential with mean 1 | lines 797-799 | [`Nanuq.map_neg_log_uniform`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L62) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Gambette et al. 2012, Theorem 2 | Corollary 16 | applied outside its class: `N^u` with 2- or 3-cycles is not one of the source's networks (E6); as restated, Theorem 15 also needs two taxa (E5). The corollary holds |
| Rhodes 2020, Theorem 2 | Theorem 23 | correct, at `x ≠ y` (E7), where the proof of Theorem 23 uses it |
| Bandelt, Dress 1992, through Bryant, Moulton, Spillner 2007 | lines 939-940 | stated loosely (E3); used correctly, among circular weighted split systems |
| Huson, Rupp, Scornavacca 2010 | splits graphs; Proposition 30 | correct. The paper paraphrases splits graphs without the isometric colouring (lines 1319-1322), and the formalization takes the book's definition. The contraction is cited as Lemma 5.10.1 (E23), and the book gives it no proof |
| Dress, Huson 2004 | Lemma 28, Proposition 30, lines 1434-1441, the running time (lines 1713-1717) | used beyond its statements; correct on systems with the trivial splits (E10), and the frontier count is applied without them (E11). The algorithm needs three taxa. The running time is correct: Lemma 2's `O(k² + nk)` is `O(n⁴)` for `k = O(n²)`; the source's `O(k² + nk)` leaves out the `O(n)` steps of Algorithm 1 when `k = 0` |
| Bryant, Moulton 2004 | Step 4, the running time (lines 1712-1713) | correct as a citation of the method. Its `O(n³)` is for "the basic algorithm", which its next sentence sets against the least squares weighting, for which it gives no bound: it does not bound Step 4 (E24). Its consistency on circular distances, which Theorem 36 needs past the distance, is stated there with its proof left to a technical report; the published proof is Bryant, Moulton, Spillner 2007, which the paper cites only for its terminology and for the uniqueness (E19) |
| Mitchell, Allman, Rhodes 2019 | Step 2, Theorem 36 | correct for the tests; the proof of Theorem 36 treats the law of `W_m` as fixed (E21) |
| Baños 2019; Solís-Lemus, Ané 2016 | the concordance factor depending only on `Q_abcd` (lines 631-633), Proposition 9 (line 684), the formula of Figure 5 (lines 769-787) | correct. That `CF_abcd` depends only on `Q_abcd`, so only on `N⁻`, is Corollary 3 of Baños 2019 (p. 516), from its Theorem 2 (p. 510) and Proposition 5 (p. 516), for metric level-1 networks; its `Q⁻_abcd` is the paper's `Q_abcd` by its Definition 10 (p. 501) and Proposition 1 (p. 502). Solís-Lemus, Ané 2016 state that the concordance factors do not depend on the placement of the root (pp. 4-6) and reduce level-1 quartet networks case by case in their S1 Text, with no definition of the induced quartet network. Proposition 9 is from Baños 2019 alone: part 1 is its Proposition 6 (pp. 518-519) with its equation (1); part 2 is its Proposition 7 (p. 520), whose proof puts the concordance factor on the open segment from `(1, 0, 0)` to `(1/6, 5/12, 5/12)` fixed by the taxa below the hybrid node, so `CF_AB\|CD > 1/6` where the paper prints `≥ 1/6`; part 3 is the Cycle property of its Proposition 10 (p. 522), and the two inequalities are read off its equation (8) (p. 517) and its formula for Figure 21 (p. 524), not stated as a result. The formula of Figure 5 is equation (9) of Baños 2019 (Example 5, Figure 18, p. 518) and Network 1 in Section 1 of the S1 Text of Solís-Lemus, Ané 2016, term for term, with the same roles of `t₁, …, t₄` and `γ` and the same order of the entries; the formula of their main text (p. 6, Fig 3) is for a `2₂`-cycle. Baños 2019 takes every edge length positive (Definition 2, p. 497), the paper only those of tree edges; the lengths that these conclusions need positive are those of tree edges. Proposition 9 is proved here, and the formula of Figure 5 is derived from the definition of the coalescent for the network of Figure 5 ([`Nanuq.ThreeTwo.nmscCF_N₃_abcd`](../../Nanuq/ConcordanceFactors/ThreeTwoCycle.lean#L693)) |

The other citations only give context:

- pseudolikelihood and Bayesian methods (Yu, Nakhleh 2015; Wen, Nakhleh 2018; Zhang, Ogilvie, Drummond, Stadler 2018);
- SplitsTree4 (Huson, Bryant), and Huson et al. 2005 on splits graphs of gene trees;
- the definitions of networks and of level 1 (Steel 2016; Rosselló, Valiente 2009);
- the multispecies coalescent and its network version (Pamilo, Nei 1988; Liu, Yu, Kubatko, Pearl, Edwards 2009; Meng,
  Kubatko 2009; Yu, Degnan, Nakhleh 2012; Zhu, Yu, Nakhleh 2016), and the concordance factors of trees (Allman, Degnan,
  Rhodes 2011);
- T-theory (Dress, Moulton, Terhalle 1996);
- other ways to obtain the quartet networks (Chifman, Kubatko 2019; Allman, Long, Rhodes 2019) and to pass to a
  circular split system (Roch, Wang 2018);
- the examples: the simulator Hybrid-Lambda (Zhu, Degnan, Goldstien, Eldon 2015), the sources of the data, and the
  earlier analyses of the yeast data (Bloomquist, Suchard 2010; Holland, Huber, Moulton, Lockhart 2004; Wu, James,
  Roberts, Moulton, Huber 2008; Yu, Than, Degnan, Nakhleh 2011; Wen, Nakhleh 2018; Zhang et al. 2018).

## 3. Errors and gaps in the paper

**E1. Proposition 10's proof (lines 822-825, 840-845).** "The result generalizes without difficulty to these more
general networks, with `t₁` the length of the edge descended from the `3₂`-hybrid node", and the proof: "The argument
following equation (eq:CFdiff) now applies". The argument after (eq:CFdiff) is a computation on the formula of Figure 5
for a quartet network with a single `3₂`-cycle; quartet networks that also have `2₁`-, `2₂`- or `3₁`-cycles are
asserted, not computed, and the proof also needs that `CF_abcd` depends only on the metric quartet network (lines
631-633, cited from the references). The proposition holds: [`Nanuq.proposition10`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L871) proves on `N⁺` itself, at any
inheritance correlation, the bound of the argument after (eq:CFdiff), `CF_AB|CD - CF_AC|BD ≥ 1 - (5/4)x` for
`x = e^{-t}`, from the definition of the concordance factor and with no formula (Section 7,
[`Nanuq.three_two_treelike_of_length`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L733)). The arithmetic of the section is right: `CF_AB|CD - CF_AC|BD = 1 - x₁((1-γ)²x₂ + γ(1-γ)(3-x₃) + γ²x₄)`;
the region `x₁ ≤ 4/(5-x₃)` has area `4 ln(5/4) ≈ 0.893`; `log(5/4) ≈ 0.2231`; the region of `(x₁, M)` has area
`2 log(5/4) + 0.5 ≈ 0.946`; and `M ≤ 1/2` is `min(t₂, t₄) ≥ log 2 ≈ 0.693` ([`Nanuq.figure5_treelike_iff`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L48),
[`Nanuq.area_figure5_region`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L136), [`Nanuq.area_figure5_M_region`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L226)). The comparison of lines 819-820 holds and is not sharp: a
gene tree matches a rooted 3-taxon tree with probability below `1/2` exactly when `t < log(4/3)`.

**E2. Definition 11 (line 909), a misprint.** "for appropriately chosen `1 ≤ p < q < n`". With `p < q` the side `A`
has two taxa or more and misses `x_n`, so on three taxa or more the only split with one taxon on one side that has the
printed form is `{x_1, …, x_{n-1}} | {x_n}`. A tree displays the split of each taxon, so `𝒮(T)` is circular for no
tree `T` on three taxa or more, though line 920 says that it is circular for every tree. Read `p ≤ q`, as
[`Nanuq.IsCircularOrdering`](../../Nanuq/SplitSystems/Splits.lean#L71) does. Dress, Huson 2004 have the same misprint (Section 7).

**E3. Lines 939-940, imprecise.** "a circular distance function `d` uniquely determines the weighted split system `ω`
such that `d = d_ω`". Among all weighted split systems this fails: on four taxa, the weight `1` on each of the three
splits with two taxa on each side, and the weight `1` on each of the four splits of a single taxon, both give the
distance `2` between any two taxa, and the second is circular. It holds among the circular ones, as Bryant, Moulton,
Spillner 2007 state it, and the paper uses it so; the formalization states it so
([`External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular`](../../Nanuq/External/BandeltDress1992/Theorem3.lean#L233)).

**E4. The grove and the trees of `N^u` (lines 960-962).** "If `N⁻` has an `m`-cycle with `m ≥ 4`, then the grove
`𝒢(N⁻)` is a proper subset of the displayed trees on the undirected network `N^u`". False for `m = 4`: a 4-cycle on the
blocks `a, b, c, d`, with the hybrid node at `a`, gives the trees `ab|cd` and `ad|bc` whichever of its four edges is
deleted, so when every cycle has size at most `4` the two sets are equal ([`Nanuq.grove_eq_containedTrees`](../../Nanuq/SplitSystems/Circular/GroveTrees.lean#L81)). For
`m ≥ 5` the claim holds ([`Nanuq.grove_ssubset_containedTrees`](../../Nanuq/SplitSystems/Circular/GroveTrees.lean#L60)).

**E5. Theorem 15 (lines 991-995), two taxa.** On one taxon the empty split system is circular and there is no unrooted
level-1 network, so the theorem needs `|X| ≥ 2` ([`External.Gambette2012.not_theorem2_of_card_eq_one`](../../Nanuq/External/Gambette2012/Theorem2.lean#L549)).

**E6. Corollary 16's proof (lines 997-999).** "Note that if `N^u` is the undirected network underlying the unrooted
network `N⁻`, then `𝒮(N⁻) ⊆ 𝒮(N^u)`. As a consequence, we obtain the following." Theorem 15 is about the networks of
Gambette et al., which have no multiple edges and no blob of fewer than four vertices; `N^u` has a double edge at a
2-cycle and a triangle at a 3-cycle ([`Nanuq.not_isLevelOneNetwork_minusUnderlying`](../../Nanuq/SplitSystems/Circular/LevelOne.lean#L139)). The corollary holds: with its
2- and 3-cycles contracted and its vertices of degree two suppressed, `N^u` is one of these networks
([`Nanuq.isLevelOneNetwork_contractedUnderlying`](../../Nanuq/SplitSystems/Circular/LevelOne.lean#L312)), and `𝒮(N⁻)` is consistent with it
([`Nanuq.minusSplits_subset_contractedUnderlying`](../../Nanuq/SplitSystems/Circular.lean#L53), [`Nanuq.corollary16`](../../Nanuq/SplitSystems/Circular.lean#L294)).

**E7. Theorem 17 (lines 1040-1046), `x ≠ y`.** "for an unrooted binary tree `T` on `X`, and any `x, y ∈ X`": at
`x = y` the left side is `0` and the right side `2n - 4`. The theorem is for `x ≠ y` ([`Nanuq.theorem17`](../../Nanuq/QuartetDistance/SplitWeights.lean#L238)), as the proof
of Theorem 23 uses it.

**E8. The support of `ω_{N⁻}` (line 1062) and Corollary 24 (lines 1171-1175), two taxa.** On two taxa `a, b`,
`d_{Q,N⁻}(a, b) = 2n - 4 = 0`, so the only weighted split system with this distance is zero, whose support is empty and
not `𝒮(N⁻) = {a|b}`; by Theorem 23 the support of `ω_{N⁻}` is empty too ([`Nanuq.not_corollary24_of_card_eq_two`](../../Nanuq/QuartetDistance/Corollary24.lean#L69)). Both
claims hold on any other number of taxa ([`Nanuq.splitSupport_omegaMinus`](../../Nanuq/QuartetDistance/Theorem23.lean#L103), [`Nanuq.corollary24`](../../Nanuq/QuartetDistance/Corollary24.lean#L46)). The claim
`supp(w_T) = 𝒮(T)` of the same line fails only on two taxa, where `w_T(a|b) = 0`;
[`Nanuq.splitSupport_treeQuartetWeight`](../../Nanuq/QuartetDistance/SplitWeights.lean#L213) states it on three taxa or more.

**E9. Lemma 27, "if" (lines 1278-1283, proof 1301-1310).** "Then `s, s'` are incompatible if, and only if, there are
cycle edges `e, e'` (not necessarily distinct) on `N⁻` in the same cycle `C`, and `T, T' ∈ 𝒢` such that [...] `T, T'`
were obtained by deleting different hybrid edges from `C`." In the proof's notation `s` is
`X_0 ∪ ⋯ ∪ X_k | X_{k+1} ∪ ⋯ ∪ X_{m-1}` and `s'` is `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{ℓ+1} | X_ℓ ∪ ⋯ ∪ X_1`. The second sides meet
in `X_{k+1} ∪ ⋯ ∪ X_ℓ`, which is empty when `k ≥ ℓ`, so "These splits are incompatible as claimed" holds only for
`k < ℓ`. For `m ≥ 5` one edge `e = e'` with `k = ℓ = 2` gives compatible splits ([`Nanuq.not_lemma27_converse`](../../Nanuq/SplitsGraphs/NetworkSplits.lean#L1018)), and for
`m ≥ 6` two distinct edges do (`k = 3`, `ℓ = 2`). The "only if" holds ([`Nanuq.lemma27_imp`](../../Nanuq/SplitsGraphs/NetworkSplits.lean#L953)), and the equivalence holds
with `k < ℓ` ([`Nanuq.lemma27`](../../Nanuq/SplitsGraphs/NetworkSplits.lean#L1162)).

**E10. Lemma 28 (lines 1340-1353) and Proposition 30, second part (lines 1388-1389).** "Then the Circular Network
Algorithm of [Dress2004] produces an outer-labelled planar splits graph `N_S`" for a circular split system `S`, and
"the CNA produces a frontier-minimal splits graph". The algorithm starts from a star of the trivial splits, so for `S`
without them its output colours edges with splits not in `S`: for `S = {ab|cd}` on four taxa the output is a tree whose
edges at the leaves carry the trivial splits, and it is not a splits graph on `S`. The proof says "We may assume the
trivial splits are in the system" (line 1358). The algorithm also needs three taxa: on two, the two edges of its star
carry the one split. The formalization states both with the trivial splits in `S` and `|X| ≥ 3` ([`Nanuq.lemma28`](../../Nanuq/SplitsGraphs/Lemma28.lean#L108),
[`Nanuq.proposition30_cna`](../../Nanuq/SplitsGraphs/Proposition30.lean#L1134)). NANUQ applies the algorithm to `𝒮(N⁻)`, which has the trivial splits, so Step 5 and
Theorem 36 are not affected.

**E11. Proposition 30's proof (lines 1411-1423).** "since this minimal count is achieved by the splits graph output
from the CNA, a frontier-minimal splits graph has `|S_c| + 2|S_i|` frontier edges". The count is that of a system with
the trivial splits, and Lemma 33 applies the proposition to the splits of one cycle, which have none (E10). The step
holds: the output on the system with the trivial splits added, with those not in the system contracted
([`Nanuq.exists_contract`](../../Nanuq/SplitsGraphs/Contraction.lean#L109)), has `|S_c| + 2|S_i|` frontier edges. Also, "The single frontier edge labelled by an element
of `S_c` cannot lie in a blob, since otherwise deleting it would not disconnect the graph" presumes that the split
colours no other edge; a colour class with a single frontier edge is a single edge, and a bridge
([`Nanuq.isBridge_of_frontier_eq_singleton`](../../Nanuq/SplitsGraphs/Proposition30.lean#L463)).

**E12. Lemma 32 (lines 1480-1510), two sentences.** The paper omits the proof, as following "straightforwardly from
definitions" (lines 1463-1465). "all with `ω_{N⁻}(s) = 2^{k-1}`" (line 1494): `2^{k-1}` is the number of trees of the
grove that display `s` ([`Nanuq.lemma32_card`](../../Nanuq/SplitsGraphs/CycleSplits.lean#L663)), and each contributes `w_T(s) = |Y_1||Y_2| + |Y_3||Y_4| ≥ 2`, where
`Y_1, …, Y_4` are the four blocks of the edge of `s` in `T` (the `X_1, …, X_4` of line 1019, not the blocks of the
cycle), both sides of `s` holding two blocks. So `ω_{N⁻}(s) ≥ 2^k`, and in particular `ω_{N⁻}(s) > 2^{k-1}`, which is
what [`Nanuq.lemma32_weight_gt`](../../Nanuq/SplitsGraphs/CycleSplits.lean#L720) states. "Splits of the form (eq:s1) are
incompatible with those of the form (eq:s2)" (lines 1496-1497): the split (eq:s1) with index `i` and the split (eq:s2)
with index `j` are incompatible exactly when `i < j` ([`Nanuq.lemma32_compatible`](../../Nanuq/SplitsGraphs/CycleSplits.lean#L761)); for `m = 5`,
`X_0 ∪ X_1 ∪ X_2 | X_3 ∪ X_4` and `X_0 ∪ X_4 ∪ X_3 | X_2 ∪ X_1` are compatible ([`Nanuq.lemma32_printed_false`](../../Nanuq/SplitsGraphs/CycleSplits.lean#L812)). The
rest of the lemma holds, the counts of splits between consecutive blocks included: `m - 3`, `1` and `2`, which sum to
`4(m - 3)` ([`Nanuq.lemma32_count`](../../Nanuq/SplitsGraphs/CycleSplits.lean#L1005)).

**E13. The proofs of Lemma 33 (lines 1526-1528) and Theorem 34 (lines 1590-1593).** "By Lemma 32, they are either
incompatible, or they are both incompatible with a third split from the same cycle." This rests on the false sentence
of E12. For `m ≥ 5` the splits (eq:s1) with index `i` and (eq:s2) with index `j ≤ i` are compatible, and no split of the
cycle is incompatible with both, the splits (eq:s1) being pairwise compatible and so the splits (eq:s2). The conclusion,
one blob for the splits of a cycle, holds: the incompatibility graph on these splits is connected, since (eq:s1) with
any `i` is incompatible with (eq:s2) with `m - 2`, (eq:s2) with any `j` with (eq:s1) with `1`, and these two with each
other ([`Nanuq.rel_of_isCycleSplitAt`](../../Nanuq/SplitsGraphs/Lemma33.lean#L915)).

**E14. Lemma 33's proof, the order of the blocks (lines 1537-1540).** "the number of edges in a minimal frontier path
between `X_i` and `X_{i+1}` is at least the number of splits separating them. This then implies that the `X_i` must be
in order along the frontier, at the distances claimed." The bounds do not give the order. For `m = 5` the frontier is
a cycle of `8` edges and the bounds are `2, 1, 2, 1, 2`; the positions `0, 2, 7, 4, 6` for `X_0, …, X_4` give minimal
frontier paths of `2, 3, 3, 2, 2` edges, which meet every bound, and are not in circular order. The lemma holds: each
split colours exactly two frontier edges, which cut the frontier into two arcs holding its two sides, so the blocks lie
along the frontier in a circular ordering for the splits of the cycle, which Lemma 32's uniqueness clause fixes; the
bounds, which sum to the length of the frontier, then give the distances ([`Nanuq.lemma33`](../../Nanuq/SplitsGraphs/Lemma33.lean#L1173)).

**E15. Theorem 34, step 1 (line 1570).** "Contract any 2- and 3-cycles". Contracting a 2-cycle leaves a vertex of
degree two whose two edges carry one split, which a splits graph colours once: for the quartet tree `ab|cd` with a
2-cycle on its internal edge, the contracted graph has six edges and the frontier five. The vertex must also be
suppressed, as in `N_c⁻` of Lemma 25 (lines 1242-1244). The graph of the theorem in the formalization,
[`Nanuq.dartGraph`](../../Nanuq/SplitsGraphs/DartGraph.lean#L112), is built on the suppressed graph, and [`Nanuq.theorem34`](../../Nanuq/SplitsGraphs/Theorem34.lean#L220) holds for it.

**E16. Theorem 34's proof (lines 1602-1605).** "Fixing a cycle `C` on `N⁻`, and contracting all edges of `G` not
labeled by splits associated to `C` preserves the frontier of the blob of `G` corresponding to `C`. By Lemma 33, this
frontier is either a 4-cycle (if `m = 4`) or an `m`-dart". Lemma 33 is about frontier-minimal splits graphs, and the
contraction is not checked to be one. It is: its frontier has at most `4(m - 3)` edges, the least possible
([`Nanuq/SplitsGraphs/Theorem34/Corners.lean`](../../Nanuq/SplitsGraphs/Theorem34/Corners.lean)).

**E17. Corollary 35 (lines 1648-1656).** "In conjunction with previous sections of this paper, this recovers the main
result of [Banos2018]": for generic parameters, `N⁻` with its 2- and 3-cycles contracted and its 4-cycles undirected is
identifiable. The previous sections tell a quartet tree from a 4-cycle by whether the concordance factor is tree-like
(Definition 8, Proposition 9). A quartet network with a `3₂`-cycle has a tree as `Q̃`, and a concordance factor that is
not tree-like on an open set of parameters (lines 743-746, 796-801), so that reading fails on an open set. The corollary
holds, by Baños 2019's rule: two equal entries and a third different give the quartet tree of the third, three distinct
entries a 4-cycle, for generic parameters ([`Nanuq.genericClass_eq_networkClass`](../../Nanuq/SplitsGraphs/Corollary35.lean#L179), [`Nanuq.corollary35`](../../Nanuq/SplitsGraphs/Corollary35.lean#L267)).

**E18. Theorem 36 is false as printed (lines 1959-1965).** Its hypothesis, "all induced quartet networks with
`3₂`-cycles are tree-like", allows the centroid `CF = (1/3, 1/3, 1/3)`, which Definition 8 calls tree-like (lines 661-665);
the proof says "Since the network is binary, the true multinomial parameter values are `CF = (p₁, p₂, p₃)` with
`p_i ≠ 1/3` or `0`" (lines 1983-1985). A binary level-1 network with a `3₂`-cycle has the centroid as concordance factor
at positive branch lengths ([`Nanuq.ThreeTwo.centroid_N₃`](../../Nanuq/ConcordanceFactors/ThreeTwoCycle.lean#L1024), from the definition of the coalescent through
[`Nanuq.ThreeTwo.nmscCF_N₃_abcd`](../../Nanuq/ConcordanceFactors/ThreeTwoCycle.lean#L693), which gives the formula of Figure 5). There the star test rejects with probability
tending to `β` only ([`Nanuq.tendsto_star_le_of_centroid`](../../Nanuq/Algorithm/Consistency.lean#L1113)), and for no levels does the distance agree with the
theoretical one with probability tending to one ([`Nanuq.not_tendsto_of_centroid`](../../Nanuq/Algorithm/Consistency.lean#L1123), [`Nanuq.ThreeTwo.not_theorem36AsPrinted_N₃`](../../Nanuq/ConcordanceFactors/ThreeTwoCycle.lean#L1089), on [`Nanuq.Theorem36AsPrinted`](../../Nanuq/Algorithm/Consistency.lean#L1458), the
printed hypothesis and quantifiers with the conclusion at the distance). The theorem holds with no centroid
concordance factor ([`Nanuq.theorem36`](../../Nanuq/Algorithm/Theorem36.lean#L55)), which holds off a null set of parameters ([`Nanuq.theorem36_generic`](../../Nanuq/Algorithm/Theorem36.lean#L85)) and under
the condition of Proposition 10 ([`Nanuq.figure5_lt`](../../Nanuq/Algorithm/Consistency.lean#L1097); [`Nanuq.ThreeTwo.theorem36_N₃`](../../Nanuq/ConcordanceFactors/ThreeTwoCycle.lean#L1128) on the network `N₃`).

**E19. Theorem 36's proof stops at the distance (lines 1967-1970).** "It is enough to show that the `α_m` can be
chosen so that with probability approaching 1 the quartet distance computed in the NANUQ algorithm exactly agrees with
the theoretical quartet distance". The rest needs that Neighbor-Net returns `2^{-k} ω_{N⁻}`, and only it, on the
theoretical distance, by Theorem 23, Corollary 24, the consistency of Neighbor-Net (Bryant, Moulton, Spillner 2007,
Theorem 4.1, which the paper does not cite for it) and the uniqueness of lines 939-940; that the Circular Network
Algorithm then gives a frontier-minimal splits graph for `𝒮(N⁻)` (Proposition 30), which has the trivial splits (E10),
on three taxa or more; and that Theorem 34 reads it. All hold ([`Nanuq.step4_networkDistance`](../../Nanuq/Algorithm/Step4.lean#L200), [`Nanuq.theorem36_step4`](../../Nanuq/Algorithm/Step4.lean#L248),
[`Nanuq.exists_step5`](../../Nanuq/Algorithm/Theorem36Full.lean#L87), [`Nanuq.step5_output`](../../Nanuq/Algorithm/Theorem36Full.lean#L107), [`Nanuq.theorem36_full`](../../Nanuq/Algorithm/Theorem36Full.lean#L135)).

**E20. Theorem 36's proof, the selected topologies.** Step 2 selects the tree or the 4-cycle by maximum likelihood
(lines 1689-1690); the proof uses, without saying so, that the selections are the true ones with probability tending to
one. They are ([`Nanuq.tendsto_maxCount_t3`](../../Nanuq/Algorithm/Consistency.lean#L521), [`Nanuq.tendsto_minCount`](../../Nanuq/Algorithm/Consistency.lean#L543)).

**E21. Theorem 36's proof, `α'_m` (line 2037).** "Let `α'_m = P(W_m > md/2)`". The law of `W_m` depends on the
parameter of the null, which the test estimates from the data, so this is not a number. The proof holds with the bound
`P(χ²₂ > md/2)` of the tail for every value of the parameter ([`Nanuq.tendsto_t3PValue_lt_level`](../../Nanuq/Algorithm/Consistency.lean#L645)).

**E22. Theorem 36's proof, the minimum (lines 2044-2046).** "we choose `α_m` to be the minimum of the `α'_m` for these
subsets, to ensure the probability of rejecting the null hypothesis for all of them goes to 1". A test rejects when the
p-value is below the level, so rejecting on every such set needs a level at least each `α'_m`: the maximum. At the
minimum the test need not reject ([`Nanuq.not_rejects_at_minimum`](../../Nanuq/Algorithm/Consistency.lean#L1052), for two sets of four taxa whose limits of the
statistic have `40 d₁ < d₂`). The maximum also tends to zero, and the theorem is not affected ([`Nanuq.exists_levels`](../../Nanuq/Algorithm/Consistency.lean#L663)).

**E23. Typo.** "(Lemma 5.10.1 of [HusonRuppScorn])" (line 1397): the book states the contraction of a split in the text
of Section 5.10 before its Lemma 5.10.1, which is a consequence of it.

**E24. The running time of Step 4 (lines 1712-1713).** "The NeighborNet algorithm in Step 4 takes time `O(n³)`
[Bryant2004]". Step 4 determines "a weighted circular split system" (lines 1696-1698): the ordering of Neighbor-Net and
split weights fitted to it by non-negative least squares. The source states `O(n³)` for "the basic algorithm" and goes
on: "The major computational difficulty comes with edge weighting, which uses a least squares estimation under a
non-negativity constraint. At present we use a combination of iterative techniques and combinatorial algorithms"
(Bryant, Moulton 2004, Discussion). It gives no bound for the weights, and the paper cites no other. The ordering takes
`O(n³)` steps ([`External.BryantMoulton2004.findOrderingM_time_le`](../../Nanuq/External/BryantMoulton2004/Time.lean#L497), by the formalization's count, the source giving
none), and the total `O(n⁴ m)` holds when the fit takes `O(n⁴ m)` steps ([`Nanuq.runningTime`](../../Nanuq/Algorithm/RunningTime.lean#L388)).

No erratum or later version of the paper corrects any of these (Section 10).

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorem 15 (E5) | `\|X\| ≥ 2` | one taxon | [`External.Gambette2012.theorem2`](../../Nanuq/External/Gambette2012/Theorem2.lean#L538) |
| Theorem 17 (E7) | `x ≠ y` | `x = y`: `0` against `2n - 4` | [`Nanuq.theorem17`](../../Nanuq/QuartetDistance/SplitWeights.lean#L238) |
| `supp(ω_{N⁻}) = 𝒮(N⁻)`, Corollary 24 (E8) | `\|X\| ≠ 2` | two taxa: `d_{Q,N⁻} = 0` | [`Nanuq.splitSupport_omegaMinus`](../../Nanuq/QuartetDistance/Theorem23.lean#L103), [`Nanuq.corollary24`](../../Nanuq/QuartetDistance/Corollary24.lean#L46) |
| Lemma 28, Proposition 30, second part (E10) | the trivial splits are in `S`; `\|X\| ≥ 3` | `S = {ab\|cd}`; two taxa | [`Nanuq.lemma28`](../../Nanuq/SplitsGraphs/Lemma28.lean#L108), [`Nanuq.proposition30_cna`](../../Nanuq/SplitsGraphs/Proposition30.lean#L1134) |
| Theorem 36 (E18) | no set of four taxa has the centroid as concordance factor | a `3₂`-cycle at the centroid | [`NanuqChallenge.theorem36`](../../palomar/Nanuq/Challenge.lean#L591), [`Nanuq.theorem36`](../../Nanuq/Algorithm/Theorem36.lean#L55); for generic parameters, [`NanuqChallenge.theorem36_generic`](../../palomar/Nanuq/Challenge.lean#L611) |
| Theorem 36 in full (E10, E19) | `\|X\| ≥ 3`, for Step 5 | two taxa: the algorithm's star is not a splits graph | [`Nanuq.theorem36_full`](../../Nanuq/Algorithm/Theorem36Full.lean#L135) |

The formalization adds `2 ≤ |X|` to Lemma 25, Theorem 34, Theorem 34 in reverse and Corollary 35, where the
constructions of `N_c⁻` and of the graph of Theorem 34 need it; with fewer taxa there is no split.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Lemma 26 | `s ∈ 𝒮(N⁻)`: the three conditions are equivalent for every split | [`Nanuq.lemma26`](../../Nanuq/SplitsGraphs/NetworkSplits.lean#L923) leaves it out |
| Lemma 32, the blocks around a cycle | the size `m ≥ 4` of the cycle | [`Nanuq.lemma32_blocks`](../../Nanuq/SplitsGraphs/CycleSplits.lean#L608) leaves it out |
| `𝒮(N⁻) ⊆ 𝒮(N^u)` (lines 997-998) | level-1 | [`Nanuq.minusSplits_subset_minusUnderlying`](../../Nanuq/SplitSystems/Circular.lean#L256) leaves it out |
| `supp(ω_{N⁻}) = 𝒮(N⁻)` (line 1062), and `ω_{N⁻}` a weighted split system for `N⁻` | level-1 | [`Nanuq.splitSupport_omegaMinus`](../../Nanuq/QuartetDistance/Theorem23.lean#L103), [`Nanuq.isMinusWeighting_omegaMinus`](../../Nanuq/QuartetDistance/Theorem23.lean#L133) leave it out |
| Theorem 36 down to the distance, given Proposition 9 | binary, which enters only through Proposition 9 | [`Nanuq.theorem36_of_proposition9`](../../Nanuq/Algorithm/Consistency.lean#L1364) leaves it out; the Challenge keeps the paper's hypotheses |
| The limit of the remark on NANUQ without incomplete lineage sorting (lines 2059-2062) | level-1 | [`Nanuq.tendsto_geneTreeDist_hybridDist`](../../Nanuq/Algorithm/NoILSLimit.lean#L668) leaves it out |
| Huson, Rupp, Scornavacca 2010, the contraction of a split | `s ∈ 𝒮` | [`External.HusonRuppScornavacca2010.isSplitNetwork_contractSplit`](../../Nanuq/External/HusonRuppScornavacca2010/SplitNetwork.lean#L619) holds for every split |

## 6. How the formalization reads the paper

- **`N⁻` through `N⁺`.** Networks are the rooted networks of lean4-phylogenetics, and `N⁻` is read on `N⁺`: its quartet
  networks (Definition 5) through the arcs in simple treks ([`Nanuq.Quartet.trekArcs`](../../Nanuq/Networks/QuartetNetwork.lean#L86)), with `LSA(X)` kept as a vertex of
  degree two, which Definition 5 suppresses. [`Nanuq/Networks/Semidirected.lean`](../../Nanuq/Networks/Semidirected.lean)
  reads Definition 5 on the semidirected network of Allman et al. 2023, which carries the suppression out, and proves
  that the two readings keep the same edges with the same degrees. Its semidirected steps are the root library's
  ([`Phylogenetics.SemidirectedNetwork.SDStep`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Network/Semidirected.lean#L60)). `Q̃` and `ρ_xy` (Definition 20) are defined as
  printed ([`Nanuq.Quartet.qTilde`](../../Nanuq/QuartetDistance/Contract.lean#L423), [`Nanuq.Quartet.rhoTilde`](../../Nanuq/QuartetDistance/Class.lean#L38)), and the distance of Definition 22 is the library's
  ([`Nanuq.Quartet.networkDistance_eq_sourceDistance`](../../Nanuq/QuartetDistance/Class.lean#L460)).
- **Splits.** A split is the pair `{A, Aᶜ}` of its sides ([`Nanuq.Split`](../../Nanuq/SplitSystems/Splits.lean#L46)), the root library's [`Phylogenetics.Split`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L70); the sources' splits are the same pairs, and
  [`Nanuq.splitToGambette`](../../Nanuq/SplitSystems/Circular/Gambette.lean#L28), [`Nanuq.splitToHRS`](../../Nanuq/SplitsGraphs/PlaneSplitsGraph.lean#L63) and [`Nanuq.splitToSource`](../../Nanuq/SplitSystems/SourceSplits.lean#L28) identify them with the paper's. The sources'
  circular split systems are those of Definition 11 ([`Nanuq.isCircularG_iff`](../../Nanuq/SplitSystems/Circular/Gambette.lean#L40), [`Nanuq.isCircularFor_iff`](../../Nanuq/SplitsGraphs/Lemma28.lean#L37)).
- **The grove by parent choices.** [`Nanuq.grove`](../../Nanuq/SplitSystems/Grove.lean#L83) is the set of trees of the parent choices of `N⁺`, one entering arc
  kept at each reticulation, each tree given by the sides of its splits. Definition 13 as printed, deleting hybrid edges
  of the semidirected network, is [`Nanuq.IsDisplayedTree`](../../Nanuq/SplitSystems/Grove.lean#L59), and gives the same trees on every binary network, of
  level 1 or not ([`Nanuq.isDisplayedTree_semidirected_iff`](../../Nanuq/SplitSystems/GroveBridge.lean#L1031), [`Nanuq.groveOf_semidirected`](../../Nanuq/SplitSystems/GroveBridge.lean#L1046)). Trees are compared through their splits, on
  which suppressing vertices of degree two has no effect, so `N_c⁻` of Lemma 25 is kept unsuppressed
  ([`Nanuq.contractedMinus`](../../Nanuq/SplitsGraphs/Lemma25.lean#L53)).
- **Proposition 9 on whole networks.** The paper states it on a quartet network; [`Nanuq.proposition9`](../../Nanuq/ConcordanceFactors/Proposition9.lean#L1472) states it on a
  set of four taxa of a whole network, the concordance factor being the marginal of the gene tree on all the taxa, with
  the conditions by blocks, cut edges and the grove. The two agree on a binary level-1 network, and
  [`Nanuq.Quartet.proposition9_source`](../../Nanuq/QuartetDistance/Class.lean#L565) states the proposition in the paper's terms.
- **`N^u` and `N_c^u`.** The undirected networks of Gambette et al. underlying `N⁻` ([`Nanuq.minusUnderlying`](../../Nanuq/SplitSystems/Circular/Defs.lean#L31)) and
  `N_c⁻` ([`Nanuq.contractedUnderlying`](../../Nanuq/SplitSystems/Circular/Defs.lean#L44)). The trees they contain are binary, as in the source.
- **Plane graphs.** A planar graph in the plane (lines 1332-1335) is a simple graph with a polygonal drawing in `ℂ`
  ([`SimpleGraph.PlaneDrawing`](../../Nanuq/Basic/Planar/PlaneGraph.lean#L74)), after Diestel, Chapter 4: injective vertex points, a polygonal arc for each edge,
  interiors disjoint. Faces are the components of the complement, and the frontier is the boundary of the unbounded
  face. The Jordan curve theorem for polygons, the faces at an edge and Euler's formula are proved in
  [`Nanuq/Basic/Planar/`](../../Nanuq/Basic/Planar). The combinatorics goes through rotation systems and combinatorial
  maps, pairs of permutations of darts whose faces are the orbits of `rot * rev`: a drawing induces a planar rotation
  system with the same faces and frontier, and every planar rotation system of a connected graph is induced by a drawing
  with any chosen face outer ([`SimpleGraph.RotationSystem.exists_planeDrawing`](../../Nanuq/Basic/Planar/Realization.lean#L44)).
- **Splits graphs.** A splits graph is a split network of Huson, Rupp, Scornavacca 2010 (Definition 5.5.3): connected,
  bipartite, with an isometric colouring by the splits. This is the definition of the book that the paper cites (line
  1313); its paraphrase, "Deleting all edges with a common color leaves two connected components" (lines 1320-1322),
  follows from it (Theorem 5.5.2). [`Nanuq.IsOuterLabelledPlanarSplitsGraph`](../../Nanuq/SplitsGraphs/PlaneSplitsGraph.lean#L108) adds a drawing with the labelled vertices on
  the frontier, and [`Nanuq.IsFrontierMinimal`](../../Nanuq/SplitsGraphs/PlaneSplitsGraph.lean#L160) (Definition 29) takes the minimum over this class. The blobs of a graph
  are the classes of [`Nanuq.InSameBlob`](../../Nanuq/SplitsGraphs/PlaneSplitsGraph.lean#L128) and its tree of blobs is [`Nanuq.graphTreeOfBlobs`](../../Nanuq/SplitsGraphs/PlaneSplitsGraph.lean#L136); the "isomorphic" of
  Corollary 31 is read as equal sets of splits of the two trees of blobs.
- **Theorem 34.** The frontier is the subgraph of the boundary of the unbounded face. The graph of the theorem,
  [`Nanuq.dartGraph`](../../Nanuq/SplitsGraphs/DartGraph.lean#L112), is `N_c^u` with each cycle of size `m ≥ 5` replaced by the frontier of an `m`-dart
  ([`Nanuq.IsDartFrontier`](../../Nanuq/SplitsGraphs/Lemma33.lean#L150)), and the theorem is an isomorphism that sends each taxon's vertex to its leaf.
- **The algorithm on combinatorial maps.** The Circular Network Algorithm runs on a combinatorial map on the darts `ℕ`,
  as Dress and Huson keep "a topological embedding of `G` that is given by specifying, for each vertex `v`, the
  anticlockwise circular ordering" of its edges; its output is read as the rotation system of a simple graph and drawn by
  the realization theorem. Neighbor-Net is an inductive relation with one case per step of the procedure, so that every
  resolution of its ties is allowed, and its split weights are a nonnegative least squares fit, for weights positive off
  the diagonal that may depend on the distance. Step 4 ([`Nanuq.step4`](../../Nanuq/Algorithm/Step4.lean#L158)) is the set of outputs of Neighbor-Net, and Step 5
  ([`Nanuq.IsStep5Output`](../../Nanuq/Algorithm/Theorem36Full.lean#L46)) the drawings that the algorithm can produce, for any circular ordering and order of
  processing.
- **The conclusion of Theorem 36.** The paper concludes that NANUQ infers "the binary unrooted phylogenetic network
  associated to `N⁺` by Theorem 34". [`Nanuq.theorem36_full`](../../Nanuq/Algorithm/Theorem36Full.lean#L135) says that, with probability tending to one, Step 4 has an
  output, Step 5 has an output for each of them, and every output of Step 5 is a frontier-minimal splits graph for
  `𝒮(N⁻)` whose frontier is isomorphic to the graph of Theorem 34. That Step 4 then returns `2^{-k} ω_{N⁻}`, and only
  it, is [`Nanuq.theorem36_step4`](../../Nanuq/Algorithm/Step4.lean#L248). The Challenge states the conclusion at the distance
  of Step 3, which is what the paper's proof shows (E19).
- **Gene trees on subsets of the taxa.** The input of the algorithm allows them (line 1675), with no model. Here gene
  trees are independent draws from the coalescent, each on a set of taxa fixed in advance, and each set of four taxa is
  on more and more of them ([`Nanuq.theorem36_missing`](../../Nanuq/Algorithm/MissingTaxa.lean#L196)).
- **Without incomplete lineage sorting** (lines 2057-2066). The pure hybridization model is [`Nanuq.hybridDist`](../../Nanuq/Algorithm/NoILS.lean#L164), the tree
  of a random parent choice. [`Nanuq.theorem36_noILS`](../../Nanuq/Algorithm/NoILS.lean#L436) and [`Nanuq.theorem36_full_noILS`](../../Nanuq/Algorithm/NoILSFull.lean#L36) give the conclusion of Theorem 36
  under it, by the remark's second route ("analyzing quartet concordance factors for the pure hybridization model
  directly"), and [`Nanuq.tendsto_geneTreeDist_hybridDist`](../../Nanuq/Algorithm/NoILSLimit.lean#L668) is the remark's limit, for independent inheritance.
- **Corollary 35** is generic identifiability in its symmetric form: both networks carry `CF`-detectable parameters
  (Allman et al. 2023). The one-sided form is false at degenerate parameters of the second network.
- **Figure 6.** The network is that of Table 1 (lines 2162-2166), in extended Newick. [`Nanuq.Figure6.figure6`](../../Nanuq/SplitsGraphs/Figure6.lean#L209) keeps its
  topology, whose cycles of size at least `4` are a 4-, a 5- and a 6-cycle, which is what the claim is about.
- **The running time** counts steps in a unit-cost model: Steps 1 to 3 as numbers of operations, as in TINNiK
  ([`Nanuq.nanuqOperations`](../../Nanuq/Algorithm/Counts.lean#L34)), the ordering of Step 4 and Step 5 as programs in
  CSLib's `TimeM ℕ` that compute the algorithms as defined, Step 5 to the map whose drawings are its outputs. The time
  of the least squares fit is a parameter (Section 2, E24).

The corrected statements (Sections 3 and 4):

- Definition 11 with `p ≤ q` (E2);
- the uniqueness of lines 939-940 among circular systems (E3);
- the grove a proper part of the trees of `N^u` for `m ≥ 5`, and equal to them when every cycle has size at most `4`
  (E4);
- Theorem 15 on two taxa or more (E5), Theorem 17 at `x ≠ y` (E7), and the supports of `w_T` and of `ω_{N⁻}`, and
  Corollary 24, off two taxa (E8);
- Lemma 27 with `k < ℓ` (E9);
- Lemma 28 and Proposition 30 with the trivial splits and three taxa (E10);
- Lemma 32's weights and compatibility (E12);
- Theorem 34 with the suppression (E15);
- Theorem 36 with no centroid concordance factor, or for generic parameters (E18), and in full on three taxa or more.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Proposition 9 | none: "The next proposition summarizes several results from [Banos2018]" (line 684) | lineages placed at vertices and moved up by the Markov property, with no formula in the branch lengths ([`Nanuq.proposition9`](../../Nanuq/ConcordanceFactors/Proposition9.lean#L1472), [`Nanuq.proposition9_part2`](../../Nanuq/ConcordanceFactors/Proposition9Part2.lean#L725)) | the paper prints no proof; Baños 2019 proves the parts on a quartet network (its Propositions 6, 7 and 10) through the reduction formulas of its Section 5, and the formalization states the proposition on four taxa of a whole network (Section 6) | none |
| Proposition 10 | the computation after (eq:CFdiff) on the quartet network, extended "without difficulty" to quartet networks with other small cycles | its bound `CF_AB\|CD - CF_AC\|BD ≥ 1 - (5/4)x`, `x = e^{-t}`, on `N⁺` from the definition of the concordance factor, with no formula: the lineages below the hybrid node coalesce on the arc leaving it with probability `1 - x`, and otherwise the bound `1/6` of Proposition 9 (2) and their exchangeability at the hybrid node bound the difference below by `-1/4` ([`Nanuq.three_two_treelike_of_length`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L733)) | the extension is asserted without proof, and the formula of Figure 5 and the dependence on `Q_abcd` are cited from the references | E1 |
| Corollary 16 | Theorem 15 on `N^u`, with `𝒮(N⁻) ⊆ 𝒮(N^u)` | Theorem 15 on `N_c^u`, whose grove is that of `N⁻` by the proof of Lemma 25 | `N^u` is outside the class of Theorem 15 | E6 |
| Lemma 25 | `N_c⁻` contracted and suppressed | `N_c⁻` contracted, not suppressed ([`Nanuq.contractedMinus`](../../Nanuq/SplitsGraphs/Lemma25.lean#L53)) | the grove is read through the sides of splits, on which suppression has no effect | none |
| Proposition 30 | the frontier count of the algorithm's output | the output on the system with the trivial splits, those not in the system contracted | the count is for systems with the trivial splits | E11 |
| Lemma 33 | one blob: two splits are incompatible or both incompatible with a third | the incompatibility graph on the splits of a cycle is connected | the printed step is false for `m ≥ 5` | E13 |
| Lemma 33 | the order of the blocks from the bounds on frontier paths | the two frontier edges of each split cut the frontier into arcs holding its sides, and Lemma 32's circular ordering is unique | the bounds do not give the order | E14 |
| Theorem 34 | no 2- or 3-cycles by Lemma 25; the trees of blobs identified by Corollary 31; one blob per cycle by the step of E13 | keeps `N` and its cycles of size at least `4`; reads the bridges of the splits graph as the cut splits through Lemma 26 and Proposition 30 (1), the ingredients of Corollary 31; one blob per cycle as in Lemma 33; the final isomorphism built explicitly | `N_c⁻` is a semidirected network, not a rooted network, and Lemma 26, Lemma 32 and the cycles of `N⁻` are stated on rooted networks; Corollary 31 does not say which bridge carries which split; E13 | E13 |
| Corollary 35 | the quartet networks read by tree-like concordance factors | read by Baños 2019's rule for generic parameters ([`Nanuq.genericClass`](../../Nanuq/SplitsGraphs/Corollary35.lean#L53)) | the paper's reading fails on an open set of parameters | E17 |
| Theorem 36 | levels `α'_m = P(W_m > md/2)`, and their minimum | the bound `P(χ²₂ > md/2)`, and the maximum | the printed levels are not numbers, and the minimum does not work | E21, E22 |

Departures from the sources' proofs, in `External/` and `Basic/`:

| Result | The source's argument | The formalization's | Why |
| --- | --- | --- | --- |
| Gambette et al. 2012, Theorem 2, forward, on two or three taxa | the leaves attached to a cycle | an edge or a star ([`External.Gambette2012.exists_isLevelOneNetwork_of_isCircularG`](../../Nanuq/External/Gambette2012/Theorem2.lean#L519)) | the source's cycle is then a double edge or a triangle, which its own conventions exclude |
| Gambette et al. 2012, Theorem 2, converse | the order of the leaves around an outerplanar embedding (its Lemma 1) | a traversal of a spanning tree around each cycle, in which the sides of the connected bipartitions are intervals ([`External.Gambette2012.isCircularG_of_isLevelOneNetwork`](../../Nanuq/External/Gambette2012/Theorem2.lean#L265)) | the formalization has no outerplanar embeddings of these networks |
| Bandelt, Dress 1992, Theorem 3 | on weakly compatible collections, through Theorems 1 and 2 | on circular collections, by the first step of the source's proof and two kinds of partial splits of the polygon ([`External.BandeltDress1992.isolationIndex_splitDist`](../../Nanuq/External/BandeltDress1992/Theorem3.lean#L142)) | the paper and its sources need only circular collections |
| Dress, Huson 2004, interval-realizable splits | `1 < p < q ≤ n` | `p ≤ q` ([`External.DressHuson2004.IsIntervalRealizable`](../../Nanuq/External/DressHuson2004/Algorithm.lean#L84)) | with `p < q` the only realizable trivial split is that of `x_1`, so that `Σ ∪ Σ^O` is not circular on three taxa or more, against the source's Theorem 2: the misprint of E2 |
| Dress, Huson 2004, Theorem 3 | "clearly" for two vertices on one side of the new split; "by induction, no shortest path [...] can use other colors" | the sides of the splits at each vertex carried by the induction, and walks built in three cases, the third the source's ([`External.DressHuson2004.CNA.Sides`](../../Nanuq/External/DressHuson2004/Correctness/Basic.lean#L280)) | the source gives no argument for the two steps |
| Dress, Huson 2004, Algorithm 4 | no bound on the number of taxa | `3 ≤ \|X\|` | on two taxa the star is not a splits graph |
| Dress, Huson 2004, proof of Lemma 1 | "The number of edges in `P` is at most `k`" | at most `k + 1`: one for each split processed before the new one and incompatible with it, and `f_p`, `f_q` ([`External.DressHuson2004.lemma1_time`](../../Nanuq/External/DressHuson2004/Time.lean#L298)) | with one nontrivial split the path is `f_p, f_q`; the bound `O(n + k)` is unchanged |
| Bryant, Moulton 2004, the reduction | nonnegative coefficients | positive ones ([`External.BryantMoulton2004.ReductionCoeffs`](../../Nanuq/External/BryantMoulton2004/NeighborNet.lean#L156)) | consistency fails with `(1, 0, 0)`: on five taxa a resolution of the ties returns an ordering incompatible with a split of positive weight |
| Bryant, Moulton, Spillner 2007, Theorem 4.8 and Lemma 4.7 | "without loss of generality, `2 ≤ r ≤ ⌈n/2⌉`"; `λ(S) < 0` in case (iii) | `2 ≤ r ≤ ⌊n/2⌋ + 1`, and `λ(S) ≤ 0` in case (iii) ([`BMS.lemma4_7`](../../Nanuq/External/BryantMoultonSpillner2007/Theorem48.lean#L174), [`BMS.theorem4_8_list`](../../Nanuq/External/BryantMoultonSpillner2007/Theorem48.lean#L413)) | the bound misses `y` opposite `x` for an even `n`; in that range, at `n = 6`, `r = 4`, `A = {x₂, x₃}`, `λ(S) = 0` |
| Bryant, Moulton, Spillner 2007, Proposition 4.3 | Kalmanson's inequalities for the reduced distance | the same, and the triangle inequality ([`BMS.prop4_3`](../../Nanuq/External/BryantMoultonSpillner2007/Reduction.lean#L297)) | the characterization of Chepoi and Fichet is for metrics, and the source does not check that the reduced distance is one |
| Bryant, Moulton, Spillner 2007, Theorem 4.2 | induction on the number of nodes, then of clusters | induction on the derivation of the procedure ([`BMS.findOrdering_lcompat`](../../Nanuq/External/BryantMoultonSpillner2007/Theorem42.lean#L169)) | the procedure is an inductive relation; the inductive hypothesis is used at the same calls |
| Diestel, Lemma 4.2.2 | the two faces carried along the edge by a chain of discs, "one easily proves" | the inner points of the edge on the frontier of a face form an open and closed subset of the connected interior | Diestel leaves the induction to the reader |

Where the paper or a source states a fact without proof (Lemma 32 and the claims of the paper's running text, Diestel's
Section 4.1, the planarity and the parallelograms of Dress and Huson, the contraction of Huson, Rupp and Scornavacca,
the characterization of Chepoi and Fichet, the `O(n³)` of Bryant and Moulton), the argument is the formalization's, and
its docstring says so.

## 8. What each result depends on

From [`scripts/Audit.lean`](../../scripts/Audit.lean): every declaration of the library, and of the libraries it
requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). The results from prior work that each main
result uses, with the facts of Allman et al. 2023 ([`Nanuq/External/Allman2023/`](../../Nanuq/External/Allman2023)) grouped:

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Proposition 9, parts 1 and 3 | [`Nanuq.proposition9`](../../Nanuq/ConcordanceFactors/Proposition9.lean#L1472) | [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25) |
| Proposition 9, part 2 | [`Nanuq.proposition9_part2`](../../Nanuq/ConcordanceFactors/Proposition9Part2.lean#L725) | [`External.Tinnik.displaysOne_nmsc`](../../Nanuq/External/Tinnik/Consistency.lean#L32) |
| Proposition 9, in the paper's terms | [`Nanuq.Quartet.proposition9_source`](../../Nanuq/QuartetDistance/Class.lean#L565) | [`External.Tinnik.displaysOne_nmsc`](../../Nanuq/External/Tinnik/Consistency.lean#L32), [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25), the facts of Allman et al. 2023 |
| Proposition 10 | [`Nanuq.proposition10`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L871) | [`External.Tinnik.displaysOne_nmsc`](../../Nanuq/External/Tinnik/Consistency.lean#L32), [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25) |
| The grove is a proper part of the trees of `N^u` | [`Nanuq.grove_ssubset_containedTrees`](../../Nanuq/SplitSystems/Circular/GroveTrees.lean#L60) | the facts of Allman et al. 2023 |
| Theorem 15 | [`External.Gambette2012.theorem2`](../../Nanuq/External/Gambette2012/Theorem2.lean#L538) | none |
| Corollary 16 | [`Nanuq.corollary16`](../../Nanuq/SplitSystems/Circular.lean#L294) | [`External.Gambette2012.theorem2`](../../Nanuq/External/Gambette2012/Theorem2.lean#L538) |
| Theorem 17 | [`Nanuq.theorem17`](../../Nanuq/QuartetDistance/SplitWeights.lean#L238) | [`External.Rhodes2020.theorem2`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/Rhodes2020/Theorem2.lean#L767) |
| Lemma 19 | [`Nanuq.lemma19`](../../Nanuq/QuartetDistance/SplitWeights.lean#L286) | none |
| Lemma 21 | [`Nanuq.lemma21`](../../Nanuq/QuartetDistance/Theorem23.lean#L275) | [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25), the facts of Allman et al. 2023 |
| Theorem 23 | [`Nanuq.theorem23`](../../Nanuq/QuartetDistance/Theorem23.lean#L453) | [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25), [`External.Rhodes2020.theorem2`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/Rhodes2020/Theorem2.lean#L767), the facts of Allman et al. 2023 |
| Corollary 24 | [`Nanuq.corollary24`](../../Nanuq/QuartetDistance/Corollary24.lean#L46) | [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25), [`External.Rhodes2020.theorem2`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/Rhodes2020/Theorem2.lean#L767), [`External.Gambette2012.theorem2`](../../Nanuq/External/Gambette2012/Theorem2.lean#L538), the facts of Allman et al. 2023 |
| Lemmas 25, 26, 27 | [`Nanuq.lemma25`](../../Nanuq/SplitsGraphs/Lemma25.lean#L640), [`Nanuq.lemma26`](../../Nanuq/SplitsGraphs/NetworkSplits.lean#L923), [`Nanuq.lemma27`](../../Nanuq/SplitsGraphs/NetworkSplits.lean#L1162) | none |
| Lemma 28 | [`Nanuq.lemma28`](../../Nanuq/SplitsGraphs/Lemma28.lean#L108) | [`External.DressHuson2004.theorem3`](../../Nanuq/External/DressHuson2004/Correctness.lean#L195), [`External.DressHuson2004.exists_isDrawing`](../../Nanuq/External/DressHuson2004/Correctness.lean#L266), [`External.DressHuson2004.isOuterLabeledPlaneSplitsGraph_of_isDrawing`](../../Nanuq/External/DressHuson2004/Correctness.lean#L285) |
| Proposition 30 | [`Nanuq.proposition30`](../../Nanuq/SplitsGraphs/Proposition30.lean#L1056) | [`External.HusonRuppScornavacca2010.theorem5_5_2`](../../Nanuq/External/HusonRuppScornavacca2010/SplitNetwork.lean#L259), [`External.HusonRuppScornavacca2010.isSplitNetwork_contractSplit`](../../Nanuq/External/HusonRuppScornavacca2010/SplitNetwork.lean#L619), [`External.DressHuson2004.exists_isProcessingOrder`](../../Nanuq/External/DressHuson2004/Correctness.lean#L138), [`External.DressHuson2004.exists_isDrawing`](../../Nanuq/External/DressHuson2004/Correctness.lean#L266), [`External.DressHuson2004.isOuterLabeledPlaneSplitsGraph_of_isDrawing`](../../Nanuq/External/DressHuson2004/Correctness.lean#L285), [`External.DressHuson2004.ncard_frontierEdges_of_isDrawing`](../../Nanuq/External/DressHuson2004/Correctness.lean#L301) |
| Proposition 30, the algorithm | [`Nanuq.proposition30_cna`](../../Nanuq/SplitsGraphs/Proposition30.lean#L1134) | [`External.HusonRuppScornavacca2010.theorem5_5_2`](../../Nanuq/External/HusonRuppScornavacca2010/SplitNetwork.lean#L259), [`External.HusonRuppScornavacca2010.isSplitNetwork_contractSplit`](../../Nanuq/External/HusonRuppScornavacca2010/SplitNetwork.lean#L619), [`External.DressHuson2004.isOuterLabeledPlaneSplitsGraph_of_isDrawing`](../../Nanuq/External/DressHuson2004/Correctness.lean#L285), [`External.DressHuson2004.ncard_frontierEdges_of_isDrawing`](../../Nanuq/External/DressHuson2004/Correctness.lean#L301) |
| The minimality of Dress and Huson (lines 1434-1437) | [`Nanuq.cna_min_edges`](../../Nanuq/SplitsGraphs/Proposition30.lean#L1150) | [`External.DressHuson2004.lemma3`](../../Nanuq/External/DressHuson2004/Correctness.lean#L445) |
| Corollary 31 | [`Nanuq.corollary31`](../../Nanuq/SplitsGraphs/Corollary31.lean#L195) | [`External.Gambette2012.theorem2`](../../Nanuq/External/Gambette2012/Theorem2.lean#L538), and those of [`Nanuq.proposition30`](../../Nanuq/SplitsGraphs/Proposition30.lean#L1056) |
| Lemma 32 | [`Nanuq.lemma32_card`](../../Nanuq/SplitsGraphs/CycleSplits.lean#L663), [`Nanuq.lemma32_compatible`](../../Nanuq/SplitsGraphs/CycleSplits.lean#L761), [`Nanuq.lemma32_count`](../../Nanuq/SplitsGraphs/CycleSplits.lean#L1005) | none |
| Lemma 33 | [`Nanuq.lemma33`](../../Nanuq/SplitsGraphs/Lemma33.lean#L1173) | those of [`Nanuq.proposition30`](../../Nanuq/SplitsGraphs/Proposition30.lean#L1056) |
| Theorem 34 | [`Nanuq.theorem34`](../../Nanuq/SplitsGraphs/Theorem34.lean#L220) | [`External.Gambette2012.theorem2`](../../Nanuq/External/Gambette2012/Theorem2.lean#L538), and those of [`Nanuq.proposition30`](../../Nanuq/SplitsGraphs/Proposition30.lean#L1056) |
| Figure 6 | [`Nanuq.Figure6.figure6`](../../Nanuq/SplitsGraphs/Figure6.lean#L209) | those of [`Nanuq.theorem34`](../../Nanuq/SplitsGraphs/Theorem34.lean#L220) |
| Theorem 34 in reverse | [`Nanuq.reverse_interp`](../../Nanuq/SplitsGraphs/DartGraph.lean#L481) | none |
| Corollary 35 | [`Nanuq.corollary35`](../../Nanuq/SplitsGraphs/Corollary35.lean#L267) | [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25), [`External.Rhodes2020.theorem2`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/Rhodes2020/Theorem2.lean#L767), [`External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular`](../../Nanuq/External/BandeltDress1992/Theorem3.lean#L233), [`External.Gambette2012.theorem2`](../../Nanuq/External/Gambette2012/Theorem2.lean#L538), the facts of Allman et al. 2023, and those of [`Nanuq.proposition30`](../../Nanuq/SplitsGraphs/Proposition30.lean#L1056) |
| The running time | [`Nanuq.runningTime`](../../Nanuq/Algorithm/RunningTime.lean#L388) | [`External.BryantMoulton2004.findOrderingM_time_le`](../../Nanuq/External/BryantMoulton2004/Time.lean#L497), [`External.DressHuson2004.lemma2`](../../Nanuq/External/DressHuson2004/Time.lean#L353), and the time of the least squares fit of Step 4, as a hypothesis (Section 2) |
| Theorem 36, corrected | [`Nanuq.theorem36`](../../Nanuq/Algorithm/Theorem36.lean#L55) | [`External.Tinnik.displaysOne_nmsc`](../../Nanuq/External/Tinnik/Consistency.lean#L32), [`External.Tinnik.tendsto_chiSqTwoTail_mul`](../../Nanuq/External/Tinnik/Consistency.lean#L49), [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25) |
| Theorem 36 for generic parameters | [`Nanuq.theorem36_generic`](../../Nanuq/Algorithm/Theorem36.lean#L85) | those of [`Nanuq.theorem36`](../../Nanuq/Algorithm/Theorem36.lean#L55), and [`External.Tinnik.isGenericNull_centroid`](../../Nanuq/External/Tinnik/Consistency.lean#L41) |
| Theorem 36 through Step 4 | [`Nanuq.theorem36_step4`](../../Nanuq/Algorithm/Step4.lean#L248) | those of [`Nanuq.theorem36`](../../Nanuq/Algorithm/Theorem36.lean#L55) and [`Nanuq.corollary24`](../../Nanuq/QuartetDistance/Corollary24.lean#L46), and [`External.BryantMoultonSpillner2007.isNeighborNetOutput_splitDist_iff`](../../Nanuq/External/BryantMoultonSpillner2007/Consistency.lean#L272) |
| Theorem 36 in full | [`Nanuq.theorem36_full`](../../Nanuq/Algorithm/Theorem36Full.lean#L135) | those of [`Nanuq.theorem36_step4`](../../Nanuq/Algorithm/Step4.lean#L248) and [`Nanuq.theorem34`](../../Nanuq/SplitsGraphs/Theorem34.lean#L220) |
| Theorem 36 on the Challenge's definitions | [`Nanuq.Model.theorem36`](../../Nanuq/Bridge/Statements.lean#L39), [`Nanuq.Model.theorem36_generic`](../../Nanuq/Bridge/Statements.lean#L65) | those of [`Nanuq.theorem36`](../../Nanuq/Algorithm/Theorem36.lean#L55) and [`Nanuq.theorem36_generic`](../../Nanuq/Algorithm/Theorem36.lean#L85) |
| Theorem 36 with gene trees on subsets of the taxa | [`Nanuq.theorem36_missing`](../../Nanuq/Algorithm/MissingTaxa.lean#L196), [`Nanuq.theorem36_generic_missing`](../../Nanuq/Algorithm/MissingTaxa.lean#L211) | [`External.Tinnik.displaysOne_nmsc`](../../Nanuq/External/Tinnik/Consistency.lean#L32), [`External.Tinnik.tendsto_chiSqTwoTail_comp`](../../Nanuq/External/Tinnik/Consistency.lean#L56), [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25), and for generic parameters [`External.Tinnik.isGenericNull_centroid`](../../Nanuq/External/Tinnik/Consistency.lean#L41) |
| Without incomplete lineage sorting | [`Nanuq.theorem36_noILS`](../../Nanuq/Algorithm/NoILS.lean#L436), [`Nanuq.theorem36_full_noILS`](../../Nanuq/Algorithm/NoILSFull.lean#L36) | [`External.Tinnik.tendsto_chiSqTwoTail_mul`](../../Nanuq/External/Tinnik/Consistency.lean#L49), [`External.HuberEtAl2025.theorem5_1_forward`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/HuberEtAl2025/Theorem51.lean#L25); in full, those of [`Nanuq.theorem34`](../../Nanuq/SplitsGraphs/Theorem34.lean#L220) and of Step 4 |
| The limit without incomplete lineage sorting | [`Nanuq.tendsto_geneTreeDist_hybridDist`](../../Nanuq/Algorithm/NoILSLimit.lean#L668), [`Nanuq.tendsto_nmscCF_hybridCF`](../../Nanuq/Algorithm/NoILSLimit.lean#L700) | none |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py) on [`paper_routes.tsv`](paper_routes.tsv))
passes: every proof uses the results that the paper's proof cites, except the differences recorded in
[`route_differences.tsv`](route_differences.tsv), each with its reason. They are the departures of Section 7, the
definitions and running-text claims that the proofs use without the paper citing them, the steps that the paper leaves
implicit (E16, E19), and a step taken through lean4-phylo-network's bounds of the p-value of the T3 test rather than
its `χ²₁` limit: on a tree-like concordance factor, the test does not reject at levels tending to zero.

## 9. Not formalized

- The Monte Carlo estimate that about `0.00532` of the sampled parameters of a `3₂`-cycle are not tree-like (lines
  796-801), an empirical figure.
- The data analyses of Examples 37-39 (lines 2134-2314), the measured running times, and the implementation in R and
  SplitsTree4 (lines 1720-1733); the topology of the network of Table 1 and Figure 6 is formalized.
- The discussion of the variants of NANUQ and of the sources of error (lines 2068-2125), which makes no mathematical
  claim; the paper's open questions are in Section 11.
- The citations that only give context (Section 2).

## 10. The paper in the literature

A search was made on 2026-12-14 in the arXiv listings, Crossref, the works citing the paper in Semantic Scholar and
OpenAlex, Europe PMC and PubMed, bioRxiv, GitHub, Mathlib and the Archive of Formal Proofs, and by web search; Google
Scholar was not used. The citing works were screened by title and venue, most of them applications to data; the full
texts of the methodological ones were searched for statements about the paper's results, and the closest are below. No
erratum, correction or later version of the paper was found: arXiv has v1 only, and Crossref and Europe PMC record no
correction. No work found gives a counterexample to, or a correction of, one of its statements. The journal's page could
not be opened.

### Before the paper

- Solís-Lemus, Ané 2016 (PLoS Genetics 12) introduced the quartet concordance factors of level-1 networks for
  inference. Baños 2019 (Bull. Math. Biol. 81, arXiv [1711.10545](https://arxiv.org/abs/1711.10545), 2017) proved that
  every cycle of size at least 4, and the hybrid node of every cycle of size at least 5, are identifiable from them, the
  result that Corollary 35 recovers. The paper takes Proposition 9 from Baños 2019, and the formula of Figure 5 from
  both.
- Rhodes 2020 (IEEE/ACM TCBB 17, arXiv [1704.02004](https://arxiv.org/abs/1704.02004), 2017) defined the quartet
  distance of a tree, which the paper extends to networks, and Mitchell, Allman, Rhodes 2019 (Electron. J. Stat. 13,
  arXiv [1806.08458](https://arxiv.org/abs/1806.08458), 2018) the tests of Step 2.
- Huson, Klöpper, Lockhart, Steel 2005 (RECOMB) read splits graphs of gene trees as reticulate networks, with no
  incomplete lineage sorting and, as the paper says (lines 337-342), a less detailed description of the splits graph.
- Gross, Long 2018 (SIAM J. Appl. Algebra Geom. 2, arXiv [1706.03060](https://arxiv.org/abs/1706.03060)) proved the
  generic identifiability of the semidirected topology of large-cycle networks, "networks with a single undirected
  cycle of length at least four", under the Jukes-Cantor model of sequences, not the coalescent.

Section 2 describes the cited results that the proofs use.

### Concurrent work

Within about a year of the paper's arXiv version (16 May 2019), the search found no other proof of consistency of a
network inference under the coalescent, and no other reading of splits graphs as networks. The closest:

- Zhu, Liu, Ogilvie, Nakhleh, bioRxiv 587725 (March 2019), Bioinformatics 35 (2019): network inference by divide and
  conquer on subproblems, with no consistency claim.
- Durell, Forcey, arXiv [1905.09160](https://arxiv.org/abs/1905.09160) (22 May 2019), J. Math. Biol. 80 (2020):
  balanced minimum evolution polytopes whose vertices correspond to level-1 networks, with a face for every split.
- Huebler, Morris, Rusinko, Tao, arXiv [1910.00048](https://arxiv.org/abs/1910.00048) (30 September 2019), a preprint:
  combinatorial algorithms building semidirected level-1 networks from their quarnets.
- Hollering, Sullivant, arXiv [1909.13754](https://arxiv.org/abs/1909.13754) (30 September 2019), J. Symb. Comput. 104
  (2021): the parameters of `k`-cycle networks are identifiable under the K2P and K3P models.
- Just after: Gross, van Iersel, Janssen, Jones, Long, Murakami, arXiv [2007.08782](https://arxiv.org/abs/2007.08782)
  (July 2020), J. Math. Biol. 83 (2021): triangle-free level-1 semidirected networks are generically identifiable under
  the JC, K2P and K3P models.

### Since the paper

- **Software.** MSCquartets 1.0 (Rhodes, Baños, Mitchell, Allman, Bioinformatics 37 (2021),
  [doi:10.1093/bioinformatics/btaa868](https://doi.org/10.1093/bioinformatics/btaa868)) implements NANUQ, and MSCquartets
  3.3 (Rhodes et al., Bioinformatics 42 (2026),
  [doi:10.1093/bioinformatics/btag775](https://doi.org/10.1093/bioinformatics/btag775)) keeps it, with TINNiK, ECToBlob
  and NANUQ⁺.
- **Identifiability.** Allman, Baños, Garrote-López, Rhodes, Bull. Math. Biol. 86 (2024), 110,
  [doi:10.1007/s11538-024-01339-4](https://doi.org/10.1007/s11538-024-01339-4) (arXiv January 2024): their Theorem 19
  identifies from quartet concordance factors, for generic parameters, the semidirected network with its 2-cycles
  replaced by edges, directions of hybrid edges included, except listed cases of 3-cycles and of 4-cycles. This
  strengthens Corollary 35. Tiley, Liu, Solís-Lemus, Evol. J. Linn. Soc. 4 (2025),
  [doi:10.1093/evolinnean/kzaf019](https://doi.org/10.1093/evolinnean/kzaf019), identify generically the hybrid node of
  a 4-cycle, which NANUQ leaves undirected, under SNaQ's pseudolikelihood model. Allman, Baños, Rhodes, J. Math. Biol.
  84 (2022), [doi:10.1007/s00285-022-01734-2](https://doi.org/10.1007/s00285-022-01734-2), show that logDet distances of
  sequences identify level-1 ultrametric networks, and propose an inference in the framework of NANUQ with a
  rooted-triple distance. Allman, Ané, Baños, Rhodes, Bull. Math. Biol. 87 (2025),
  [doi:10.1007/s11538-025-01545-8](https://doi.org/10.1007/s11538-025-01545-8), go beyond level 1, to classes of galled
  tree-child networks.
- **The tree of blobs.** Allman, Baños, Mitchell, Rhodes, J. Math. Biol. 86 (2023), 10,
  [doi:10.1007/s00285-022-01838-9](https://doi.org/10.1007/s00285-022-01838-9), identify most of the tree of blobs of any
  network from the distribution of gene quartets, with an algorithm "similar in outline to NANUQ" that needs no splits
  graph. TINNiK (Allman, Baños, Mitchell, Rhodes, Algorithms Mol. Biol. 19 (2024), 23,
  [doi:10.1186/s13015-024-00266-2](https://doi.org/10.1186/s13015-024-00266-2)) infers it with NANUQ's tests and proves
  its consistency the same way. Rhodes, Allman, Ané, Baños, *Statistical inference of the tree of blobs of a
  phylogenetic network from quartet concordance factors* (ECToBlob), bioRxiv
  [10.64898/2026.05.28.728501](https://doi.org/10.64898/2026.05.28.728501) (31 May 2026), a preprint, say in their Remark
  8.3 that the argument of their Theorem 8.2 "is easily adapted to strengthen the consistency results for the NANUQ
  [...] and TINNiK [...] algorithms", with explicit sequences of test levels; lean4-ectoblob proves this for NANUQ from
  the theorems here.
- **Circular orders and larger networks.** Rhodes, Baños, Xu, Ané, Adv. Appl. Math. 163 (2025),
  [doi:10.1016/j.aam.2024.102804](https://doi.org/10.1016/j.aam.2024.102804), show that the circular order of an
  outer-labelled planar blob is identified by its 4-taxon subnetworks, beyond level 1. Holtgrefe, Allman, Baños, van
  Iersel, Moulton, Rhodes, Wicke, Bull. Math. Biol. 87 (2025), 168,
  [doi:10.1007/s11538-025-01549-4](https://doi.org/10.1007/s11538-025-01549-4), prove in their Theorem 4.7 that NANUQ's
  distance is circular decomposable, with support the splits of the trees that the network displays (as `𝒮(N⁻)` is for
  level 1), on the outer-labelled planar galled level-2 networks with a single blob and four taxa or more (their class
  `𝔅₂`). This extends Corollary 24 to these networks; they conjecture it for every outer-labelled planar galled level-2
  network.
- **NANUQ⁺.** Allman, Baños, Rhodes, Wicke, Algorithms Mol. Biol. 20 (2025), 14,
  [doi:10.1186/s13015-025-00274-w](https://doi.org/10.1186/s13015-025-00274-w) (bioRxiv November 2024), resolve the
  multifurcations of a tree of blobs into level-1 cycles. Their Theorem 3.10 restates, for a single cycle, that NANUQ's
  distance determines the circular order and, on more than four taxa, the hybrid taxon, with "an alternative, more
  direct argument" in their appendix from explicit distance formulas, in place of the split decomposition and the
  splits graph.
- **Quarnets.** Squirrel (Holtgrefe, Huber, van Iersel, Jones, Martin, Moulton, Mol. Biol. Evol. 42 (2025),
  [doi:10.1093/molbev/msaf067](https://doi.org/10.1093/molbev/msaf067)) builds triangle-free level-1 networks from
  quarnets, "as with NANUQ" up to the contraction of triangles. Frohn, Holtgrefe, van Iersel, Jones, Kelk, J. Comput.
  Syst. Sci. 152 (2025), [doi:10.1016/j.jcss.2025.103655](https://doi.org/10.1016/j.jcss.2025.103655), reconstruct
  level-1 networks from few quarnets. Huber, van Iersel, Jones, Moulton, Veenema-Nipius, Bull. Math. Biol. 87 (2025),
  [doi:10.1007/s11538-025-01510-5](https://doi.org/10.1007/s11538-025-01510-5), show that quarnets encode binary level-2
  networks; the proof of Proposition 9 here uses their Theorem 5.1.
- **Level-1 blobs, 2026.** Dai, Molloy, WABI 2026, LIPIcs 390 (2026), 1:1-1:25,
  [doi:10.4230/LIPIcs.WABI.2026.1](https://doi.org/10.4230/LIPIcs.WABI.2026.1) (also bioRxiv
  [10.64898/2026.06.06.730607](https://doi.org/10.64898/2026.06.06.730607)), resolve level-1 blobs on a known tree of
  blobs, as NANUQ⁺ does, with NetCS, an algorithm they show statistically consistent. Arasti, Mirarab (BROOQS, bioRxiv
  [10.64898/2026.08.31.748319](https://doi.org/10.64898/2026.08.31.748319), a preprint) resolve them too, and claim
  consistency. Cummings, Curiel, Currie, Kagy, Ranasinghe, Rhodes (arXiv
  [2608.03544](https://arxiv.org/abs/2608.03544), a preprint) claim that quintet concordance factors identify features
  that quartets do not.

### Formalizations

No formalization of NANUQ, of Neighbor-Net or its consistency, of the Circular Network Algorithm, of the split
decomposition of Bandelt and Dress, or of Theorem 2 of Gambette et al. was found, in any proof assistant. The plane
topology that the splits graphs need is formalized elsewhere:

- the Jordan curve theorem in HOL Light (Hales, 2005, through polygonal curves), Mizar (Korniłowicz, 2005), Isabelle
  (`HOL-Analysis`, after HOL Light), and Coq for hypermaps (Dufourd, 2009), Gonthier's four colour theorem having a
  theory of combinatorial hypermaps; Mathlib has none, and Lean 4 projects of 2026 prove it outside Mathlib, among them
  [jordan_pick](https://github.com/rkirov/jordan_pick), with the polygonal case, and
  [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean);
- Euler's formula for convex polytopes (HOL Light, Isabelle, and in Lean the eulers-gem project), for hypermaps (Coq),
  and planarity through combinatorial maps in Isabelle (the Archive of Formal Proofs' Planarity_Certificates); Mathlib
  pull requests on planar graphs and combinatorial maps were closed unmerged.

None of these was consulted or used. The maintainer chose to build the polygonal plane graphs, their Jordan curve
theorem and the bridge to rotation systems in this repository, on the collection's Lean and Mathlib.

## 11. What's next

### Open directions

- **Frontier-minimality and edge-minimality.** "We have not investigated whether the two notions of minimality are
  equivalent, nor to what extent a frontier-minimal splits graph for a circular split system is unique" (lines
  1439-1441). The formalization has both notions on the same objects ([`Nanuq.IsFrontierMinimal`](../../Nanuq/SplitsGraphs/PlaneSplitsGraph.lean#L160), and the parallelogram
  faces of [`External.DressHuson2004.lemma3`](../../Nanuq/External/DressHuson2004/Correctness.lean#L445)), so the question can be stated as it is. The
  [open-questions catalogue](https://github.com/vltanh/phylogenetics-open-questions) records it as `nanuq.2`, with a
  draft answer, not reviewed, that claims five- and six-taxon examples against both. The draft reads splits graphs by
  the paper's paraphrase, connected colour cuts, and says that its five-taxon graph need not have the isometric
  colouring that the formalization's splits graphs have.
- **Corollary 35 to Theorem 19 of Allman et al. 2024**, which identifies the directions of hybrid edges and some
  3-cycles from the same concordance factors. The quartet networks, the grove and the generic rule of the formalization
  are what its statement needs.
- **Explicit levels and rates.** The levels of Theorem 36 depend on the network; ECToBlob's Remark 8.3 gives levels that
  do not. A bound on each test's error, away from the centroid, would give the number of gene trees needed.
- **Without incomplete lineage sorting.** The limit [`Nanuq.tendsto_geneTreeDist_hybridDist`](../../Nanuq/Algorithm/NoILSLimit.lean#L668) is for independent
  inheritance; its argument compares the limit at `ρ = 0` with the mixture at `ρ = 1`, and may extend to every `ρ`. The
  remark's first route, taking limits in the proof of Theorem 36, is not formalized.
- **The paper's further questions**, recorded in the catalogue as `nanuq.1` and `nanuq.3` to `nanuq.8`: automating the
  reading of the splits graph, the dependence between the quartet counts of one gene tree, the choice of the levels, a
  test for `3₂`-cycles, and other ways to obtain the quartet networks. Theorem 34 in reverse ([`Nanuq.reverse_interp`](../../Nanuq/SplitsGraphs/DartGraph.lean#L481))
  is the mathematical part of the first.

### Simpler proofs

- **Corollary 16, along the paper's route.** The converse of Gambette et al.'s Theorem 2, as proved here, uses only the
  level-1 structure, the injectivity of the leaves and their degree one, not the degree three of the other vertices
  nor the size of the blobs. Stated for that class, it applies to `N^u` directly with `𝒮(N⁻) ⊆ 𝒮(N^u)`
  ([`Nanuq.minusSplits_subset_minusUnderlying`](../../Nanuq/SplitSystems/Circular.lean#L256)), which is the paper's argument (lines 997-999), and the contraction of
  the 2- and 3-cycles and Lemma 25 leave the proof (E6). Checked on paper only.
- **Proposition 10 from Proposition 9 (2).** With probability at least `1 - x`, `x = e^{-t}`, the lineages of `a` and
  `b` coalesce below the hybrid node of the `3₂`-cycle, on or below the arc of length `t` that leaves it, and the gene
  tree displays `ab|cd`; otherwise two lineages reach the hybrid node, and from there the bound `1/6` of Proposition 9
  (2) holds. So `CF_AB|CD ≥ (1 - x) + x/6`, which is at least `1/3`, the threshold for a tree-like `CF` when
  `CF_AC|BD = CF_AD|BC`, exactly when `x ≤ 4/5`, that is `t ≥ log(5/4)`. This proves Proposition 10 on every level-1
  network without the formula of Figure 5 or its extension (E1). The formal proof
  ([`Nanuq.three_two_treelike_of_length`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L733)) shares the first step and the bound `1/6`, and reaches the bound of the
  argument after (eq:CFdiff), `CF_AB|CD - CF_AC|BD ≥ (1 - x) - x/4`, through an exchangeability argument at the hybrid
  node, which the equality of Proposition 9 (2) makes unnecessary; the shortcut is checked on paper only.
- **Proposition 30, two frontier edges for a split of `S_i`** (lines 1399-1409). Contracting all splits but `s` and an
  incompatible `s'` gives a splits graph on two incompatible splits, which is a 4-cycle with its four edges on the
  frontier, two of colour `s` ([`Nanuq.isFourCycle_of_incompatible`](../../Nanuq/SplitsGraphs/Proposition30.lean#L632), which part (3) of the proof needs anyway), and
  frontier edges of a contraction come from frontier edges of the graph. This replaces the paper's three components.
  Checked on paper only; the formal proof follows the paper's.
- **Cited results needed only in part.** Bandelt, Dress 1992's Theorem 3 is needed only for circular collections, where
  the first step of its proof and two kinds of partial splits of the polygon suffice, without its Theorems 1 and 2.
  Bryant, Moulton, Spillner 2007's Proposition 4.3 follows from writing the reduced distance as
  `α d∘φ₁ + β d∘φ₂ + γ d∘φ₃` for three maps `φᵢ` of the nodes, which gives Kalmanson's inequalities and the triangle
  inequality at once, in place of the source's three cases. The formalization uses both.

The other shorter arguments noticed during the work concern steps that the paper does not prove (Lemma 32, the claim
of E4) or the internal steps of the formal proofs.

### The formalization

- **The Challenge** states Theorem 36 to the distance. Theorem 34 and Theorem 36 in full would need splits graphs,
  polygonal drawings and the Circular Network Algorithm restated in [`Nanuq/Defs.lean`](../../Nanuq/Defs.lean) in Mathlib's vocabulary, with
  their bridges to the library: the main extension of the statements of record.
- **The least squares fit of Step 4**, the hypothesis of Section 2: an algorithm that computes the non-negative least
  squares fit exactly in `O(n⁴ m)` steps (`O(n³)`, as the paper has it) would make the running time of NANUQ
  unconditional. Exact methods, such as active set methods, terminate after finitely many steps; the sources give no
  polynomial bound (E24).
- **Steps 1 to 3** are counted as numbers of operations, from TINNiK; written as programs in CSLib's `TimeM ℕ`, like
  Steps 4 and 5, they would put the whole algorithm in one model.
- **[`Nanuq/Basic/`](../../Nanuq/Basic)** holds general mathematics, for Mathlib, and depends on Mathlib only: plane
  graphs in [`Planar/`](../../Nanuq/Basic/Planar) (polygonal arcs, the Jordan curve theorem for polygons, Diestel's
  lemmas on plane graphs, Euler's formula, rotation systems and combinatorial maps, the bridge between drawings and
  rotation systems, the realization theorem), for `Mathlib/Topology/` and `Mathlib/Combinatorics/SimpleGraph/`; and
  lemmas on `Fin`, lists, deleting an edge and the compactness of segments. For Mathlib, simple polygons would be
  generalized from `ℂ` to an ordered field, the helper namespaces folded into the objects they are about, and the local
  pictures at inner points of arcs and polygons, proved in several places, stated once.
- **[`Nanuq/External/`](../../Nanuq/External)** holds results that other formalizations citing the same sources can
  reuse: Gambette et al.'s Theorem 2, the split networks of Huson, Rupp and Scornavacca, the Circular Network Algorithm
  with its correctness and minimality, the split decomposition of circular collections, and Neighbor-Net with its
  consistency. Under the collection's conventions they move up the tree when a second repository needs them.
- **Arguments closer to the sources.** Gambette et al.'s converse by its outerplanar embedding, with the plane graphs of
  `Basic/`; Diestel's Lemma 4.2.2 by his chain of discs; Proposition 9 by the arguments of Baños 2019, which is
  formalized in its own repository, lean4-banos2019.
- **A witness.** [`Nanuq.figure5_treelike_of_short`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L415), for "sufficient, but not necessary" (lines 847-848), takes the
  centroid, which is tree-like only in the degenerate sense. With `x₁ = x₃ = 9/10` and any `x₂, x₄, γ`, `t₁ < log(5/4)`
  and (eq:CFdiff) gives `CF_AB|CD - CF_AC|BD ≥ 1 - (9/10)(41/10)/4 = 31/400 > 0`, a strictly tree-like concordance
  factor; [`Nanuq.figure5_le_of_x₁`](../../Nanuq/ConcordanceFactors/Proposition10.lean#L112) has the weak inequality.
