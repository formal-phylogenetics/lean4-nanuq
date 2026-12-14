# Bandelt, Dress 1992

Source: H.-J. Bandelt, A. W. M. Dress, *A canonical decomposition theory for metrics on a finite set*, Adv. Math. 92
(1992), 47-105, <https://doi.org/10.1016/0001-8708(92)90061-O>. It is a paper of the catalog of the hub
lean4-phylo-combinatorics; what NANUQ uses of it is stated and proved in this directory. The source was read.

NANUQ cites it as [Dress1992], through [Bryant2007] (Bryant, Moulton, Spillner 2007): "As pointed out in [Bryant2007],
it follows from [Dress1992] that a circular distance function `d` uniquely determines the weighted split system `ω`
such that `d = d_ω`" (NANUQ, lines 939-940). The formalization uses it in Step 4
([`Nanuq/Algorithm/Step4.lean`](../../Algorithm/Step4.lean)): Neighbor-Net returns a circular weighted split system
with the theoretical distance, which is then `2^{-k} ω_{N⁻}`. Bryant, Moulton, Spillner 2007 use it too, in the proof
of their Proposition 4.4 ("there exists a unique circular split weight function `ω'`").

The statements are in the namespace `External.BandeltDress1992`, in the source's terms, on Mathlib alone.

| Statement | In the source | Argument |
| --- | --- | --- |
| [`Split`](Splits.lean), [`Split.Extends`](Splits.lean), [`splitMetric`](Splits.lean), [`splitDist`](Splits.lean) | splits `A, B` of `X`, partial splits extending one another, the split metric `δ_{A,B}`, the function `∑_S λ_S δ_S` (Section 2) | definitions |
| [`IsWeaklyCompatible`](Splits.lean) | weak compatibility (Section 2, before Theorem 3) | definition |
| [`polygonSplits`](Splits.lean), [`IsCircular`](Splits.lean) | the splits of a convex `n`-gon, and circular collections, their subsets (Section 3) | definitions |
| [`isWeaklyCompatible_of_isCircular`](Splits.lean) | "It is clear that the forbidden configuration of partial splits on four points cannot occur here. Hence the collection of all these splits is weakly compatible" (Section 3); Huson, Rupp, Scornavacca 2010, Lemma 5.8.3, which argues by lines through a circle | the source gives none beyond "It is clear"; the formalization's: for four vertices in the cyclic order `t, u, v, w`, no run of consecutive vertices holds `t` and `v` and neither `u` nor `w` ([`BD.not_extends_of_crossing`](Splits.lean)), and one of the three splits of the forbidden configuration extends the pairing of the points opposite in their cyclic order |
| [`beta`](Theorem3.lean), [`isolationIndex`](Theorem3.lean) | `β_{{a,a'},{b,b'}}` and the isolation index `α^d_{A,B}` (Section 2) | definitions |
| [`beta_splitDist`](Theorem3.lean) | the first step of the proof of Theorem 3: "All splits in `𝒮 - (𝒮₀ ∪ 𝒮₁)` equally contribute to each of the three distance sums involving `t, u, v, w`" | the source's: the three distance sums are `2b + 2c + e`, `2a + 2c + e`, `2a + 2b + e` for the sums `a, b, c` of the weights of the splits extending the three partial splits of `t, u, v, w`, and one of `a, b, c` is `0` by weak compatibility; the count is split by split, and holds whether or not some of the points coincide |
| [`isolationIndex_splitDist`](Theorem3.lean) | Theorem 3 on a circular collection: "`𝒮` is the set of all `d`-splits, and moreover, the isolation index `α_S = α^d_S` equals `λ_S` for each `S ∈ 𝒮`" | at least `w(S)` by `beta_splitDist`; at most `w(S)` by a partial split that only `S` extends among the splits of the polygon (Theorem 5, (i) implies (iv)), or, for `S` not a split of the polygon, by a crossing partial split that none extends; the side of `S` avoiding the vertex `x₀` decides which: it is a run of consecutive vertices, or it misses a vertex between its first and last |
| [`eq_of_splitDist_eq_of_isCircular`](Theorem3.lean) | the uniqueness that NANUQ uses (lines 939-940) | both weightings are the isolation indices of the distance |

NANUQ's sentence holds among the circular weighted split systems, as Bryant, Moulton, Spillner 2007 state it ("if
`d = d_{ω₁}` and `d = d_{ω₂}` for circular split weight functions `ω₁` and `ω₂` then `ω₁ = ω₂`"), and it is so stated
here. Among all weighted split systems it fails: on four taxa, the weight `1` on each of the three splits with two taxa
on each side and the weight `1` on each of the four splits of a single taxon give the same distance, `2` between any two
taxa.

The source proves Theorem 3 for every weakly compatible collection, through Theorem 2, the canonical decomposition of a
symmetric function into split metrics and a split-prime residue, which rests on Theorem 1. NANUQ needs Theorem 3 only
on circular collections. There the first step of the source's proof and two kinds of partial splits of the polygon
suffice, and Theorems 1 and 2 are not formalized. Corollary 4 (the split metrics of a weakly compatible collection are
linearly independent), which Bryant, Moulton 2004 invoke for the full rank of their least squares matrix, is not
needed: the split weights of Neighbor-Net are the nonnegative least squares fit, defined as a minimizer.

The splits are those of NANUQ's `Nanuq.Split` (NANUQ, lines 897-901), in the same representation, the set `{A, Aᶜ}` of
the two sides; [`Nanuq.splitToSource`](../../SplitSystems/SourceSplits.lean) identifies the two.
