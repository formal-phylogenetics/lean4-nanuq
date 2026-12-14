# Credits

How this formalization of NANUQ (Allman, Baños, Rhodes 2019) was made, from the run log and the session transcripts.

## Who

- **Author and maintainer:** The-Anh Vu-Le, who chose the paper, decided its scope and the layout, chose to build the
  plane graphs in this repository, and supplied the source of the Circular Network Algorithm. **No person has reviewed
  the proofs.**
- **Formalization:** Claude Opus 5.5 (`claude-opus-5-5`) in Claude Code, a main session that coordinated sub-agents.
  The round of December 2026 ran in one session, Claude Code 2.1.346; the earlier rounds are described below.
- **Procedure:** the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, a local copy of
  2026-11-29, with the conventions of the collection (lean4-phylogenetics, `docs/CONVENTIONS.md`).
- **Review:** independent agents, Claude Opus 5.5, reviewed the statements of each layer before the proofs, and the
  proofs after them: the split systems and the quartet distance, the splits graphs and the algorithm, the cited
  sources against their texts, and the plane graphs against Diestel. Lean's kernel checks the proofs.

## With the papers on the tree of blobs (2026-10-31 to 2026-11-04)

NANUQ was formalized in [lean4-phylo-tree-of-blobs](https://github.com/formal-phylogenetics/lean4-phylo-tree-of-blobs),
as a source that ECToBlob's Remark 8.3 cites, with the papers on the tree of blobs: Steps 2 and 3, Theorem 36 down to
the distance with its correction, Proposition 9, Definitions 4, 5, 20 and 22, Theorem 17 and the running time. The
rounds, the agents and models, and the time and effort of each are in lean4-phylo-tree-of-blobs's
[`docs/CREDITS.md`](https://github.com/formal-phylogenetics/lean4-phylo-tree-of-blobs/blob/6e7bc494d26f3d7096a17adffbfde1cf559f0ae9/docs/CREDITS.md),
at the last commit before the split; they are not separated by paper.

## Moved to this repository (2026-11-21)

By Claude Opus 5.5 in Claude Code, when lean4-phylo-tree-of-blobs became the library of its papers, with every
declaration's name and type kept, checked against lean4-phylo-tree-of-blobs at commit `6e7bc49`.

## Arranged in the layout of the collection (2026-11-25)

By Claude Opus 5.5 in Claude Code: the library by the paper's sections in the namespace [`Nanuq`](../../Nanuq), general mathematics
in [`Nanuq/Basic/`](../../Nanuq/Basic), the results of Allman et al. 2023 and TINNiK in [`Nanuq/External/`](../../Nanuq/External), proved from their repositories,
and a Challenge that states Theorem 36 on definitions in Mathlib's vocabulary, with the bridges to the library's. The
statements of the library kept their meaning; the declarations moved from the namespace
`External.AllmanBanosRhodes2019` to [`Nanuq`](../../Nanuq). The time of this round was not measured.

## The whole paper (2026-12-13 to 2026-12-14)

The maintainer asked for the rest of the paper: its split systems and splits graphs, Proposition 10 on all level-1
networks, Steps 4 and 5 with Neighbor-Net and the Circular Network Algorithm, and Theorem 34 and Theorem 36 in full,
the cited results proved; plane graphs built here, polygonal after Diestel, with the proofs through combinatorial
maps and the Jordan curve theorem proved, however long it took.

How it was made:

- The main session set up the round (configuration, the inventory of the paper's claims from its TeX source, a plan by
  layers), wrote the statements of the split systems, integrated the agents' work, built, ran the checks and committed
  each layer.
- Statements: design agents stated the plane graphs, the sources of Step 4 (Bandelt, Dress 1992; Bryant, Moulton 2004;
  Bryant, Moulton, Spillner 2007) and the splits graphs with the Circular Network Algorithm; independent agents reviewed
  each layer against the paper and the sources, and their findings (printed statements that are false, missing
  hypotheses, definitions to fix) were applied before the proofs.
- Proofs: waves of proof agents, one per module or group of modules, ran in parallel. They proved the split systems,
  the quartet distance and Gambette et al.'s Theorem 2; Proposition 10; the plane graphs (arcs, the Jordan curve
  theorem, theta graphs, plane graphs, blocks, combinatorial maps, rotation systems, the bridge between drawings and
  rotation systems, the realization theorem); split networks and contraction, Proposition 30, Corollary 31, Lemma 33,
  the graph of Theorem 34 and its reverse, Theorem 34, Corollary 35 and Figure 6; the Circular Network Algorithm, from a
  design of its proof, by a group of agents for its parts; Bandelt and Dress, Neighbor-Net and its consistency, Step 4
  and Theorem 36 in full; the remark on NANUQ without incomplete lineage sorting, and its limit.
- Audit and review: an agent wrote the audit's labels and routes and ran the route check; four independent agents
  reviewed the proofs against the paper and the sources (the split systems and the quartet distance; the splits graphs
  and the algorithm; the cited sources; the plane graphs against Diestel), and four agents applied their findings.
- Cleanup: an agent removed the hypotheses that the proofs do not use, merged duplicated lemmas and moved general ones
  to [`Nanuq/Basic/`](../../Nanuq/Basic).
- Documents: an agent wrote the report, the READMEs, these credits and the Palomar metadata, with an agent for the
  literature search.

Figures, from the first event of the session, 2026-12-13 19:05:57 PST (UTC-8), to the commit that completes
[`REPORT.md`](REPORT.md), 2026-12-14 02:59:28 PST, from the session transcripts (`scripts/session_stats.py` of the skill):

- elapsed time: 7 h 54 min;
- sub-agents: 78, of which 70 launched by the main session and the others by sub-agents; at most 13 running at once;
  4 resumed after finishing; 35.8 h of working time in total;
- tool calls: 6,633 by the sub-agents, 481 by the main session;
- tokens, sub-agents: 13.23M output, 32.25M input, 1,592M cache reads;
- tokens, main session: 0.62M output, 1.42M input, 234M cache reads;
- model calls: `claude-opus-5-5` only, 487 in the main session and 6,394 in the sub-agents.

The figures count the agents still running at the end up to that time, and leave out the spend, which was not tracked.

## The running times of Steps 4 and 5 (2026-12-14)

The maintainer asked for cost models of Neighbor-Net and the Circular Network Algorithm, whose running times the
running time of NANUQ cites and the round before took as hypotheses.

How it was made:

- The main session read the sources' claims of running time (Bryant, Moulton 2004: `O(n³)` for the basic algorithm,
  and no bound for the least squares weights, which became E24; Dress, Huson 2004, Lemmas 1 and 2), wrote the cost
  model (FINDORDERING, Algorithms 1 to 4 and Step 5 as programs in a time monad, counted in a unit-cost model) and the
  statements.
- An independent agent checked the statements against the sources; its findings (operations charged too little, a
  scan charged but not computed, quotations) were applied before the proofs.
- Three proof agents, in parallel, proved the count of FINDORDERING, Lemmas 1 and 2 of Dress and Huson, and the running
  time of NANUQ.
- A second independent agent checked the proofs against the sources, and the documents; its findings were applied:
  the charges raised where operations were left out, the programs written in CSLib's time monad, which lean4-apples
  uses, and the documents corrected.

Figures, from the maintainer's request, 2026-12-14 07:00:21 PST (UTC-8), to 08:18 PST, before the commit of the round,
from the session transcript (`scripts/session_stats.py` of the skill):

- elapsed time: 1 h 19 min;
- sub-agents: 5, all launched by the main session; at most 3 running at once; none resumed; 1.0 h of working time;
- tool calls: 250 by the sub-agents, 204 by the main session;
- tokens, sub-agents: 0.42M output, 1.08M input, 37M cache reads;
- tokens, main session: 0.26M output, 0.54M input, 74M cache reads;
- model calls: `claude-opus-5-5` only, 204 in the main session and 238 in the sub-agents.

The spend was not tracked.
