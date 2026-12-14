# Bryant, Moulton, Spillner 2007: the consistency of Neighbor-Net

Source: D. Bryant, V. Moulton, A. Spillner, *Consistency of the Neighbor-Net algorithm*, Algorithms Mol. Biol. 2
(2007), 8, <https://doi.org/10.1186/1748-7188-2-8>. The source was read.

NANUQ cites it as [Bryant2007] for its terminology on splits ("We adopt standard terminology concerning splits
[Bryant2007]", line 899) and for the uniqueness of the weighted split system of a circular distance (lines 939-940,
from Bandelt, Dress 1992). Its main theorem, Theorem 4.1, is not cited by NANUQ, but Step 4 needs it: on the
theoretical distance, Neighbor-Net returns `2^{-k} ω_{N⁻}`
([`Nanuq.step4_networkDistance`](../../Algorithm/Step4.lean)), and Theorem 36 passes through Step 4
([`Nanuq.theorem36_step4`](../../Algorithm/Step4.lean)). It is the consistency that Bryant, Moulton 2004 state and leave
to a technical report.

The statements are in the namespace `External.BryantMoultonSpillner2007`, in the source's terms (its Section 2) on the
splits of [`../BandeltDress1992/`](../BandeltDress1992), with the procedure FINDORDERING and the output of Neighbor-Net
of [`../BryantMoulton2004/`](../BryantMoulton2004), which follow the source's Section 3. The source takes split systems
nonempty; here the empty one is circular, so that the zero distance is circular.

| Statement | In the source | Argument |
| --- | --- | --- |
| [`IsSplitWeightFunction`](Consistency.lean), [`support`](Consistency.lean), [`IsCircularWeightFunction`](Consistency.lean), [`IsCircularDistance`](Consistency.lean), [`IsCompatibleOrdering`](Consistency.lean) | split weight functions, their supports, circular ones, circular distances, orderings compatible with a distance (Section 2) | definitions |
| [`isCircular_iff`](Consistency.lean) | the circular split systems are those of Bandelt, Dress 1992 | a side that is a run holding the first taxon has a complement that is a run without it |
| [`eq_of_isCircularWeightFunction`](Consistency.lean) | "the representation of a circular distance function `d` is unique" (Section 2, citing Bandelt, Dress 1992) | `External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular` |
| [`IsCompatibleSplitOn`](Consistency.lean), [`theorem4_2`](Consistency.lean) | **Theorem 4.2**: FINDORDERING returns an ordering compatible with the clusters and with `ω` | the source's induction, on `FindOrdering` here: Propositions 4.3, 4.4 for a reduction; Propositions 4.5, 4.6, Theorem 4.8, Corollary 4.9 and Proposition 4.10 for a selection |
| [`qPoints`](Consistency.lean), [`theorem4_8`](Consistency.lean) | **Theorem 4.8**: the `Q`-criterion selects two elements adjacent in some ordering compatible with a circular distance | the source's: move `x_r` next to `x₁`; a split of positive weight compatible with the old ordering and not the new one would have `λ(S) < 0` (Lemma 4.7) |
| [`findOrdering_singletons`](Consistency.lean) | FINDORDERING from the singletons returns an ordering compatible with a circular distance (Section 4) | Theorem 4.2 on the singletons |
| [`theorem4_1`](Consistency.lean) | **Theorem 4.1**: on a circular distance, Neighbor-Net returns a circular split weight function with that distance | the source's: the ordering is compatible with `d`, so the nonnegative least squares fit has criterion `0` |
| [`exists_isNeighborNetOutput`](Consistency.lean) | Neighbor-Net returns something on a circular distance | `FindOrdering.exists`, and the split weight function of `d` on the ordering is a least squares fit |
| [`isNeighborNetOutput_splitDist_iff`](Consistency.lean) | the consistency as Bryant, Moulton 2004 state it: Neighbor-Net returns the circular split weight function of the distance, and only it | `exists_isNeighborNetOutput`, `theorem4_1`, `eq_of_isCircularWeightFunction` |

Every statement is proved. The proofs are in helper modules, in the namespace `BMS`:

| Module | Content |
| --- | --- |
| [`Kalmanson.lean`](Kalmanson.lean) | orderings compatible with a distance on positions (`LCompat`), the weights of the arcs as second differences (`sw`, `rep_sw`), the characterization of Chepoi, Fichet 1998 by Kalmanson's inequalities (`compat_iff_kal`), the invariance under rotation and reversal, the splits of a compatible ordering and the uniqueness of the representation (`isRun_or_sdiff`, from `External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular`) |
| [`Reduction.lean`](Reduction.lean) | Propositions 4.3 (`prop4_3`) and 4.4 (`prop4_4`) |
| [`Merge.lean`](Merge.lean) | Proposition 4.5 (`prop4_5_i`, `prop4_5_ii`) |
| [`Theorem48.lean`](Theorem48.lean) | Lemma 4.7 (`lemma4_7`) and Theorem 4.8 for the elements of an ordering (`theorem4_8_list`) |
| [`Selection.lean`](Selection.lean) | the distance between the clusters (`dBar`), Proposition 4.6 (`prop4_6`), Corollary 4.9 (`corollary4_9`), and the two together as the proof of Proposition 4.10 uses them (`exists_adjacent_clusters`) |
| [`Proposition410.lean`](Proposition410.lean) | Proposition 4.10 (`prop4_10`) |
| [`Theorem42.lean`](Theorem42.lean) | the induction of Theorem 4.2 on the derivation of `FindOrdering` (`findOrdering_lcompat`) |

Beyond the repair of Theorem 4.8 below: Proposition 4.3 also checks the triangle inequality for the reduced distance,
which the characterization of Chepoi and Fichet asks and the source leaves out; for Case 2 of Proposition 4.10, where
the source writes "a similar argument", the argument is the comparison `Q̂(y₁, y₄) ≤ Q̂(y₂, y₃)`, and its case of four
nodes, which the source leaves out (it takes `n ≥ 5`), is handled: there `y₁` and `y₄` are neighbours on the circle,
and the new ordering `y₂, y₁, y₄, y₃` is the reversal of a rotation of `Θ`; and Proposition 4.5, for which the source
points to "convexity arguments, or [...] Propositions 4.3 and 4.4", is proved that way.

## The proof of Theorem 4.2

The source's proof is by induction on the number of nodes, then on the number of clusters; here it is by induction on
the derivation of `FindOrdering`, which follows the recursion of the procedure.

* Reduction (Section 4.1). Proposition 4.3: the reduced distance is compatible with the reduced ordering
  `u, v, y₄, …, yₙ`. It checks Kalmanson's inequalities `d'(z₁, z₃) + d'(z₂, z₄) ≥ d'(z₁, z₂) + d'(z₃, z₄)`,
  `d'(z₁, z₃) + d'(z₂, z₄) ≥ d'(z₁, z₄) + d'(z₂, z₃)` on four nodes in order, which characterize the distances
  compatible with an ordering, with the symmetry, the zero diagonal and the triangle inequality (Chepoi, Fichet 1998,
  the source's [12]). Proposition 4.4: the expanded ordering is compatible with `ω`, by the expression of the weight
  of a split compatible with an ordering as a combination of four distances,
  `2ω'(S') = d'(z₁, z_j) + d'(z_{j-1}, z_{n-1}) - d'(z₁, z_{j-1}) - d'(z_j, z_{n-1})`, in five cases, the third using
  `α + β > 0`. The characterization ([`BMS.compat_iff_kal`](Kalmanson.lean)), which the source cites with no proof, is
  proved by the formalization's argument; the weights as second differences ([`BMS.rep_sw`](Kalmanson.lean)) follow
  the argument of `sum_splitWeights_containing` of lean4-brooqs-k (`BrooqsK/Kalmanson/Circular/`), for one cyclic
  order; and the uniqueness of the weights comes from Bandelt, Dress 1992
  (`External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular`, through [`BMS.isRun_or_sdiff`](Kalmanson.lean)).
* Selection (Section 4.2). Proposition 4.5: replacing two neighbours `x₁, x₂` of a compatible ordering by a node at the
  distances `λ d(x₁, ·) + (1 - λ) d(x₂, ·)` keeps the distance circular, and an ordering compatible with the new
  distance gives one compatible with the old, with `x₁, x₂` or `x₂, x₁` in its place. Proposition 4.6: the distance
  between clusters is circular, and an ordering of the clusters compatible with it, each cluster read in one of its
  two orders, is an ordering of the nodes compatible with the distance, by Proposition 4.5 with `λ = 1/2`, once for
  each cluster of two nodes. Lemma 4.7: the
  signs of `λ(S) = ∑_{l < r} Q_S(x_l, x_{l+1}) - (r - 1) Q_S(x₁, x_r)` on the split metrics, by the cases of the source's
  Tables 1 and 2. Theorem 4.8 and Corollary 4.9: the two clusters selected by (3) of Bryant, Moulton, Spillner 2007
  begin an ordering of the clusters compatible with the distance between clusters, by Theorem 4.8 for that distance on
  the clusters. Proposition 4.10: the two nodes selected
  by (4) of Bryant, Moulton, Spillner 2007 can be made adjacent, in two cases, by the same kind of computation on split
  metrics.

In the proof of Theorem 4.8, the source takes `x = x₁`, `y = x_r` and "without loss of generality, `2 ≤ r ≤ ⌈n/2⌉`",
by a rotation or a reversal of the ordering. For an even `n` and `y` opposite `x` on the circle, `r = n/2 + 1`, which
the bound misses (for `n = 4`, `x₁` and `x₃`). Lemma 4.7 is needed for `3 ≤ r ≤ ⌊n/2⌋ + 1`. There the printed
conclusion of its case (iii), "`λ(S) < 0` if `i < j`", fails: for an even `n ≥ 6` and `r = n/2 + 1`,
`λ(S) = (j - i)(4(j - i) - 2n + 8)` is `0` at `i = 2`, `j = n/2` (for `n = 6`, `r = 4`, `A = {x₂, x₃}`). Only
`λ(S) ≤ 0` holds in case (iii), from `j - i ≤ r - 3 ≤ ⌊n/2⌋ - 2`, and it suffices: the splits of case (iii) avoid `x₁`
and `x_r`, stay compatible with the ordering `Θ*` of the proof of Theorem 4.8, and fall under part (ii) of the lemma,
which asks only `λ(S) ≤ 0`. The lemma for `3 ≤ r ≤ ⌊n/2⌋ + 1` is stated with `λ(S) ≤ 0` in case (iii); the other cases
are as printed.

The positivity of the reduction coefficients is necessary for the consistency, not only used by the proof (Bryant,
Moulton 2004 allow nonnegative ones): with `(α, β, γ) = (1, 0, 0)`, on five taxa in the circular order
`0, 1, 2, 3, 4` with the weight `1` on the splits `{0, 1} | {2, 3, 4}` and `{1, 2} | {0, 3, 4}`, a resolution of the
ties returns the ordering `1, 4, 3, 2, 0`, with which `{1, 2} | {0, 3, 4}` is not compatible.
