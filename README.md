# NANUQ: inferring species networks from gene trees, in Lean

[![CI](https://github.com/formal-phylogenetics/lean4-nanuq/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-nanuq/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Elizabeth S. Allman, Hector Baños and John A. Rhodes (2019), "NANUQ: a method for inferring
species networks from gene trees under the coalescent model", [Algorithms Mol. Biol. 14 (2019), 24](https://doi.org/10.1186/s13015-019-0159-2).
NANUQ infers a level-1 species network from gene trees. On each set of four taxa two hypothesis tests decide between a
star tree, a quartet tree and a 4-cycle; a network quartet distance built from these answers is circular, Neighbor-Net
and the Circular Network Algorithm turn it into a splits graph, and the frontier of that splits graph shows the network
with its 2- and 3-cycles contracted and its 4-cycles undirected (Theorem 34). The main result, Theorem 36, says that
the algorithm recovers this network with probability tending to one as the number of gene trees grows.

The formalization proves every result of the paper, Theorem 36 in full among them, through Neighbor-Net, the Circular
Network Algorithm and Theorem 34, with the split systems, the splits graphs and the plane graphs they need (the Jordan
curve theorem for polygons included). Only the running time is conditional, on the time of the least squares fit of
the split weights in Step 4, for which no cited source gives a bound ([below](#what-is-assumed)); the ordering of Neighbor-Net and the
Circular Network Algorithm are counted in a cost model. The other cited results that the proofs use are proved; the
facts that the paper takes from Solís-Lemus, Ané 2016 and Baños 2019 besides Proposition 9 (that `CF_abcd` depends
only on the quartet network `Q_abcd`, and the formula of Figure 5) are not proved in general, and no proof uses them.
Several printed statements are false and are proved in corrected form, Theorem 36 among them: as printed it allows the
centroid concordance factor, at which it fails. The empirical parts (a Monte Carlo estimate, the data analyses, the
measured running times) are not formalized. No person has reviewed the proofs.

This paper belongs to the hub [lean4-phylo-network](https://github.com/formal-phylogenetics/lean4-phylo-network), on
phylogenetic network estimation, in the collection rooted at [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
The paper builds on Baños 2019, formalized in [lean4-banos2019](https://github.com/formal-phylogenetics/lean4-banos2019);
the proofs use results of Allman et al. 2023 and TINNiK, formalized in
[lean4-allman2023](https://github.com/formal-phylogenetics/lean4-allman2023) and
[lean4-tinnik](https://github.com/formal-phylogenetics/lean4-tinnik).

## What is formalized

| Part of the paper | Results | Status | Where |
| --- | --- | --- | --- |
| Phylogenetic networks | Definitions 1-6 | the library's definitions, with the printed ones and bridges | [`Nanuq/Networks/`](Nanuq/Networks) |
| Concordance factors | Propositions 9 and 10, the `3₂`-cycles | proved; Proposition 9 by an argument of the formalization, the paper printing none | [`Nanuq/ConcordanceFactors/`](Nanuq/ConcordanceFactors) |
| Network split systems | Definitions 11-14, Theorem 15 (Gambette et al. 2012), Corollary 16 | proved; Definition 11 and Theorem 15 corrected | [`Nanuq/SplitSystems/`](Nanuq/SplitSystems), [`Nanuq/External/Gambette2012/`](Nanuq/External/Gambette2012) |
| Quartet distance | Theorem 17, Lemmas 19, 21, Theorem 23, Corollary 24 | proved; Theorem 17 and Corollary 24 corrected | [`Nanuq/QuartetDistance/`](Nanuq/QuartetDistance) |
| Splits graphs | Lemmas 25-28, Proposition 30, Corollary 31, Lemmas 32, 33, Theorem 34, Corollary 35, Figure 6 | proved; Lemmas 27, 28, 32, Proposition 30 and Theorem 34 corrected | [`Nanuq/SplitsGraphs/`](Nanuq/SplitsGraphs), [`Nanuq/External/`](Nanuq/External), [`Nanuq/Basic/Planar/`](Nanuq/Basic/Planar) |
| The algorithm | Steps 1-5, the running time, Theorem 36, the remark without incomplete lineage sorting | proved; the running time conditional on the time of the least squares fit of Step 4; Theorem 36 corrected | [`Nanuq/Algorithm/`](Nanuq/Algorithm) |
| Examples | the data analyses | not formalized; the network of Figure 6 is | |

The main results:

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 36, corrected (**Challenge**) | [`NanuqChallenge.theorem36`](palomar/Nanuq/Challenge.lean#L591) | on a binary level-1 network, at parameters where the `3₂`-cycles are tree-like and no set of four taxa has the centroid concordance factor, there are levels `α_m → 0` such that for any `β` Steps 2 and 3 on `m` gene trees give the network's quartet classes and quartet distance with probability tending to one |
| Theorem 36 for generic parameters (**Challenge**) | [`NanuqChallenge.theorem36_generic`](palomar/Nanuq/Challenge.lean#L611) | with the printed hypothesis, off a null set of parameters, the same for the quartet distance of Step 3 only |
| Theorem 36 in full | [`Nanuq.theorem36_full`](Nanuq/Algorithm/Theorem36Full.lean#L135) | with probability tending to one, Steps 4 and 5 have an output, and every output of Step 5 is a frontier-minimal splits graph whose frontier is the graph of Theorem 34 |
| Theorem 36 as printed | [`Nanuq.ThreeTwo.not_theorem36AsPrinted_N₃`](Nanuq/ConcordanceFactors/ThreeTwoCycle.lean#L1089) | fails on a network with a `3₂`-cycle at the centroid |
| Theorem 34 | [`Nanuq.theorem34`](Nanuq/SplitsGraphs/Theorem34.lean#L220) | the frontier of any frontier-minimal splits graph for `𝒮(N⁻)` is `N⁻` with its 2- and 3-cycles contracted, its 4-cycles undirected and its larger cycles replaced by darts |
| Corollary 35 | [`Nanuq.corollary35`](Nanuq/SplitsGraphs/Corollary35.lean#L267) | for generic parameters, the concordance factors determine that network |
| Theorem 23, Corollary 24 | [`Nanuq.theorem23`](Nanuq/QuartetDistance/Theorem23.lean#L453), [`Nanuq.corollary24`](Nanuq/QuartetDistance/Corollary24.lean#L46) | the quartet distance is `2^{-k}` times the distance of the circular split system `ω_{N⁻}` |
| Corollary 16 | [`Nanuq.corollary16`](Nanuq/SplitSystems/Circular.lean#L294) | the split system of a level-1 network is circular |
| Proposition 30, Lemma 28 | [`Nanuq.proposition30`](Nanuq/SplitsGraphs/Proposition30.lean#L1056), [`Nanuq.proposition30_cna`](Nanuq/SplitsGraphs/Proposition30.lean#L1134), [`Nanuq.lemma28`](Nanuq/SplitsGraphs/Lemma28.lean#L108) | the frontier of a frontier-minimal splits graph, and the Circular Network Algorithm produces one |
| Propositions 9, 10 | [`Nanuq.proposition9`](Nanuq/ConcordanceFactors/Proposition9.lean#L1472), [`Nanuq.proposition9_part2`](Nanuq/ConcordanceFactors/Proposition9Part2.lean#L725), [`Nanuq.proposition10`](Nanuq/ConcordanceFactors/Proposition10.lean#L871) | the concordance factors of the quartet networks, and when the `3₂`-cycles are tree-like |
| The running time | [`Nanuq.runningTime`](Nanuq/Algorithm/RunningTime.lean#L388) | in a unit-cost model, Steps 1 to 5 take `O(n⁴ m)` steps on `n` taxa and `m` gene trees when the least squares fit of Step 4 does; the ordering of Neighbor-Net takes `O(n³)` and the Circular Network Algorithm `O(k² + nk + n)` on `k` splits (Dress, Huson 2004, Lemma 2) |
| Without incomplete lineage sorting | [`Nanuq.theorem36_full_noILS`](Nanuq/Algorithm/NoILSFull.lean#L36), [`Nanuq.tendsto_geneTreeDist_hybridDist`](Nanuq/Algorithm/NoILSLimit.lean#L668) | Theorem 36 under the pure hybridization model, which is the limit of long branches |

[`Nanuq/README.md`](Nanuq/README.md) lists every result with its module, and [the report](docs/Nanuq/REPORT.md) audits
the paper against them.

## What is assumed

[`Nanuq.runningTime`](Nanuq/Algorithm/RunningTime.lean#L388), the running time `O(n⁴ m)`, counts Steps 1 to 3 as numbers of operations, as in TINNiK
([`Nanuq.nanuqOperations`](Nanuq/Algorithm/Counts.lean#L34)), and the ordering of Neighbor-Net ([`External.BryantMoulton2004.findOrderingM_time_le`](Nanuq/External/BryantMoulton2004/Time.lean#L497),
`O(n³)`, the formalization's count, the source giving none) and the Circular Network Algorithm
([`External.DressHuson2004.lemma2`](Nanuq/External/DressHuson2004/Time.lean#L353), Lemma 2 of Dress, Huson 2004) as programs in CSLib's time monad `TimeM ℕ`, in a
unit-cost model. The time `ls` of the non-negative least squares fit of the split weights in Step 4 is a parameter, and
the total is `O(n⁴ m)` when `ls` is. The paper gives `O(n³)` for all of Step 4, citing Bryant, Moulton 2004, who state
it for "the basic algorithm", which they set apart from the weighting, "the major computational difficulty", with no
bound (E24). No other theorem uses this hypothesis ([Section 2 of the report](docs/Nanuq/REPORT.md#assumed)).

## What the audit found

| Finding | E |
| --- | --- |
| Theorem 36 is false as printed: its hypothesis allows the centroid concordance factor, which a `3₂`-cycle reaches | E18 |
| Lemma 27, "if", is false for cycles of five or more vertices | E9 |
| Lemma 28 and Proposition 30 are false for split systems without the trivial splits | E10 |
| Lemma 32 states a wrong weight, and an incompatibility that holds only for some of the splits; the proofs of Lemma 33 and Theorem 34 rely on the latter | E12, E13 |
| The proof of Lemma 33 does not show that the blocks are in order along the frontier | E14 |
| Theorem 34 must also suppress the vertices that contracting a 2-cycle leaves | E15 |
| The grove is a proper part of the trees of `N^u` for cycles of five or more vertices, not four | E4 |
| The proof of Theorem 36 takes the minimum of its levels, where the maximum is needed, and levels that are not numbers | E21, E22 |
| The running time takes `O(n³)` for Step 4 from Bryant, Moulton 2004, whose bound is for "the basic algorithm", which they set apart from the least squares weights | E24 |

The other findings, with the paper's text and the repairs, are in [Section 3 of the report](docs/Nanuq/REPORT.md#3-errors-and-gaps-in-the-paper).
The proofs follow the paper's arguments, except the departures listed, each with its reason, in
[Section 7 of the report](docs/Nanuq/REPORT.md#7-departures-from-the-papers-proofs).

## Trust

- `lake build` passes; the only `sorry`s are the Challenge's statements, and there is no `axiom`, `native_decide` or
  `implemented_by`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks every declaration of this repository and of the libraries it
  requires against [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and writes the routes of the proofs.
- [`scripts/route_check.py`](scripts/route_check.py) compares those routes with the paper's
  ([`docs/Nanuq/paper_routes.tsv`](docs/Nanuq/paper_routes.tsv)); every difference has its reason in
  [`docs/Nanuq/route_differences.tsv`](docs/Nanuq/route_differences.tsv).
- Comparator checks that the Solution proves exactly the Challenge's statements, under Lean's kernel and NanoDa;
  [`scripts/check_kernels.sh`](scripts/check_kernels.sh) runs it, and con-ron on an export of the same theorems.
- Independent AI agents reviewed the statements and the proofs; no person has reviewed them.

## Building and checking

From the root of the repository, with the toolchain of [`lean-toolchain`](lean-toolchain) (Lean and Mathlib
`v4.37.0-rc1`):

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloNetwork TreeOfBlobs Allman2023 Tinnik   # the libraries that the audit reads
lake env lean -Dlinter.deprecated.module=false scripts/Audit.lean     # axioms and routes
python3 scripts/route_check.py check docs/Nanuq/paper_routes.tsv --accept docs/Nanuq/route_differences.tsv
python3 scripts/sync_challenge_defs.py --check                        # the Challenge's copy of the definitions
scripts/check_kernels.sh                                              # Comparator: Lean's kernel, NanoDa; con-ron
python3 scripts/linkify_docs.py --check                               # the documents' links to the code
```

`lake comparator`, `leanexport` and `con-ron` come from the toolchain, under `lake env`; the kernels' replays need much
memory.

## Dependencies, Palomar, layout

- [Mathlib](https://github.com/leanprover-community/mathlib4) `v4.37.0-rc1`, and, pinned by commit in
  [`lakefile.toml`](lakefile.toml): [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics)
  (networks, trees, quartets, the network multispecies coalescent), [lean4-phylo-network](https://github.com/formal-phylogenetics/lean4-phylo-network)
  (the hypothesis tests, level-1 blobs, Mitchell et al. 2019, Rhodes 2020, Huber et al. 2025), and lean4-allman2023 and
  lean4-tinnik, whose results the proofs use through the statements of [`Nanuq/External/`](Nanuq/External).
- [`palomar/Nanuq/`](palomar/Nanuq) holds a Palomar entry: the Challenge, which imports only Mathlib, the Solution,
  [`comparator.json`](palomar/Nanuq/comparator.json) and [`formalization.yaml`](palomar/Nanuq/formalization.yaml).

| Folder | Content |
| --- | --- |
| [`Nanuq/`](Nanuq) | the library, by the paper's sections, in the namespace [`Nanuq`](Nanuq); [its README](Nanuq/README.md) lists the modules and results |
| [`Nanuq/Basic/`](Nanuq/Basic) | general mathematics in Mathlib's namespaces, the plane graphs among it ([README](Nanuq/Basic/README.md)) |
| [`Nanuq/External/`](Nanuq/External) | the results of other works that the proofs use, in `External.<Source>` ([README](Nanuq/External/README.md)) |
| [`palomar/Nanuq/`](palomar/Nanuq) | the Challenge, the Solution, the Comparator configuration and the metadata |
| [`docs/Nanuq/`](docs/Nanuq) | [the report](docs/Nanuq/REPORT.md), [the credits](docs/Nanuq/CREDITS.md) and the routes of the proofs |
| [`scripts/`](scripts) | the audit, the route check, the copy of the definitions into the Challenge, the kernels, the links and the tables |

## Related work and credits

- No other formalization of NANUQ, or of the results it cites, was found; later work identifies more of the network
  from the same data, and extends the circularity of the distance beyond level 1
  ([Section 10 of the report](docs/Nanuq/REPORT.md#10-the-paper-in-the-literature)).
- Maintainer: The-Anh Vu-Le, who chose the paper and its scope and decided the layout.
- Formalization: Claude Opus 5.5 in Claude Code, a main session with sub-agents, wrote the statements, proofs, audit
  and documents, following the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) procedure, from
  2026-10-31 to 2026-12-14. [`docs/Nanuq/CREDITS.md`](docs/Nanuq/CREDITS.md) has the rounds, the agents and the effort.
- Review: no person has reviewed the proofs; independent agents reviewed them, and Lean's kernel checks them.

License: Apache-2.0, [LICENSE](LICENSE).
