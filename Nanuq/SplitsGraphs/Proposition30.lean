module

public import Nanuq.SplitsGraphs.Lemma28
public import Nanuq.Basic.Planar.Bridge

/-!
# Frontier-minimal splits graphs: Proposition 30

* `exists_mem_frontierEdges`, `isBridge_of_frontier_eq_singleton`, `mem_compatibleSplits_of_isBridge`,
  `two_le_ncard_frontier`, `le_ncard_frontierEdges`: the first part of the proof of Proposition 30 (lines 1391-1413):
  each split colours a frontier edge; a split with a single frontier edge colours only that edge, a bridge; the colour
  of a bridge is compatible with every split; an incompatible split colours two frontier edges; so there are at least
  `|S_c| + 2|S_i|` frontier edges.
* `exists_contract`: contracting splits (Huson, Rupp, Scornavacca 2010, Section 5.10) in a plane splits graph, "frontier
  edges resulting from contraction must arise from frontier edges in the original splits graph" (lines 1396-1399).
* `isFourCycle_of_incompatible`: "By considering all possible such graphs, these edges must form a 4-cycle with edges
  labelled in order `s, s', s, s'`" (lines 1427-1429).
* `exists_isFrontierMinimal`, `ncard_frontierEdges_of_isFrontierMinimal`: a frontier-minimal splits graph exists for
  every circular split system, with `|S_c| + 2|S_i|` frontier edges.
* `proposition30`, `proposition30_cna`: **Proposition 30** (`prop:minsplitgraph`).
* `cna_min_edges`: the remark `cl:cna-min-edges` (lines 1434-1441), Lemma 3 of Dress and Huson.

## The argument and what it needs

The paper's proof uses the plane graphs of `Nanuq/Basic/Planar/` through rotation systems: the frontier is a face of the
rotation system of the drawing (`SimpleGraph.PlaneDrawing.exists_dartFace_eq_outerFace`), whose boundary is connected
(`SimpleGraph.PlaneDrawing.boundary_connected`) and holds the labels, so a colour class, which separates labels, has an
edge on it (`SimpleGraph.RotationSystem.exists_sameFace_fst_mem_snd_notMem`). The face crosses a colour class in pairs
of darts (`SimpleGraph.RotationSystem.ncard_sameFace_out_eq_in`), so a single frontier edge of the class has both darts
on the outer face and is a bridge (`SimpleGraph.RotationSystem.isBridge_iff_sameFace`); a colour class is a bond (two
components, `External.HusonRuppScornavacca2010.theorem5_5_2`), so a bridge in it is all of it. Contraction is done on
the combinatorial map, one colour class at a time (`CombinatorialMap.contract`,
`CombinatorialMap.setOf_sameFace_contract`), the parallel edges it makes being removed
(`CombinatorialMap.sameFace_delete_of_digon`), and the result is drawn again
(`SimpleGraph.RotationSystem.exists_toMap_eq_comap`, `SimpleGraph.RotationSystem.exists_planeDrawing`).

The count "achieved by the splits graph output from the CNA" (line 1412) is that of a split system with the trivial
splits (`External.DressHuson2004.ncard_frontierEdges_of_isDrawing`). For a circular system without them, as the cycle
splits of Lemma 33, the output of the algorithm on the system with the trivial splits added has its trivial splits not
in the system contracted (`exists_contract`), which leaves `|S_c| + 2|S_i|` frontier edges. Departure from the paper:
the paper applies the count to such systems without this step.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq

open External.HusonRuppScornavacca2010 (IsSplitNetwork)
open External.DressHuson2004 (IsTrivialSplit IsProcessingOrder IsDrawing run HasParallelogramFaces outputSplits)

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
  {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}

/-! ### The lower bound -/

/-- "Each split in `S` must label at least one frontier edge, else deletion of edges labelled by that split would not
disconnect `N_S`" (lines 1392-1393). -/
theorem exists_mem_frontierEdges (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {s : Split X} (hs : s ∈ S) :
    ∃ e ∈ D.frontierEdges, σ e = s := by
  sorry

/-- A split colouring a single frontier edge colours no other edge, and that edge is a bridge: the outer face crosses
the colour class in pairs of darts, so both darts of the edge are on it, and a colour class is a bond ("if it were the
case that only one frontier edge in this splits graph were labelled by `s`, deletion of that edge must separate the
graph", lines 1401-1403). -/
theorem isBridge_of_frontier_eq_singleton (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {s : Split X}
    (hs : s ∈ S) {e : Sym2 W} (he : {f | f ∈ D.frontierEdges ∧ σ f = s} = {e}) :
    G.IsBridge e ∧ {f | f ∈ G.edgeSet ∧ σ f = s} = {e} := by
  sorry

/-- The colour of a bridge is compatible with every split: if `s'` were incompatible with it, deleting the edges of the
colour `s'` would disconnect each side of the bridge and leave at least three components ("this implies that deleting
only the `s'` edges in `N_S` separates the graph into at least 3 components, which contradicts that it is a splits
graph", lines 1405-1407). -/
theorem mem_compatibleSplits_of_isBridge (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {e : Sym2 W}
    (he : e ∈ G.edgeSet) (hb : G.IsBridge e) : σ e ∈ compatibleSplits S := by
  sorry

/-- "Thus `s` labels at least 2 frontier edges" (line 1407): a split incompatible with another of `S` colours at least
two frontier edges. -/
theorem two_le_ncard_frontier (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {s : Split X}
    (hs : s ∈ incompatibleSplits S) : 2 ≤ {f | f ∈ D.frontierEdges ∧ σ f = s}.ncard := by
  sorry

/-- "It follows that any splits graph has at least `|S_c| + 2|S_i|` frontier edges" (lines 1409-1410). -/
theorem le_ncard_frontierEdges (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) :
    (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard ≤ D.frontierEdges.ncard := by
  sorry

/-! ### Contraction -/

/-- **Contracting the splits `T`** of an outer-labelled planar splits graph on `S` (Huson, Rupp, Scornavacca 2010,
Section 5.10: "the operation of contraction of a split `s` in a splits graph for `𝒮`, which identifies the two endpoints
of each edge labelled by `s` and deletes the edge, yields a splits graph for `𝒮 ∖ {s}`", lines 1395-1397) gives an
outer-labelled planar splits graph on `S ∖ T`, with a map `ι` of its edges to edges of the same colour: "frontier edges
resulting from contraction must arise from frontier edges in the original splits graph" (lines 1398-1399), different
ones from different ones, and edges in one blob come from edges in one blob (a cycle through two edges lifts to a cycle
through the edges they come from, through the contracted classes, which are connected). -/
theorem exists_contract (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) (T : Set (Split X)) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing)
      (ι : Sym2 (Fin n) → Sym2 W),
      IsOuterLabelledPlanarSplitsGraph (S \ T) G' σ' lab' D' ∧
      (∀ e ∈ G'.edgeSet, ι e ∈ G.edgeSet ∧ σ (ι e) = σ' e) ∧
      (∀ e ∈ D'.frontierEdges, ι e ∈ D.frontierEdges) ∧ Set.InjOn ι G'.edgeSet ∧
      ∀ e ∈ G'.edgeSet, ∀ f ∈ G'.edgeSet, InSameBlob G' e f → InSameBlob G (ι e) (ι f) := by
  sorry

/-- **Two incompatible splits** (lines 1425-1429): an outer-labelled planar splits graph on two incompatible splits is
a 4-cycle, all of whose edges are frontier edges, "with edges labelled in order `s, s', s, s'`" from a suitable start:
its vertices are the four classes of taxa cut by both splits. -/
theorem isFourCycle_of_incompatible {s s' : Split X} (h : IsOuterLabelledPlanarSplitsGraph {s, s'} G σ lab D)
    (hss : ¬ s.Compatible s') :
    D.frontierEdges = G.edgeSet ∧
      ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = 4 ∧ (∀ e, e ∈ c.edges ↔ e ∈ G.edgeSet) ∧
        c.edges.map σ = [s, s', s, s'] := by
  sorry

/-! ### Existence and the count -/

/-- **A frontier-minimal splits graph exists** for every circular split system: the Circular Network Algorithm draws
one with `|S_c| + 2|S_i|` frontier edges when `S` holds the trivial splits, the least possible
(`le_ncard_frontierEdges`); otherwise its trivial splits not in `S` are contracted (`exists_contract`). On at most two
taxa there is a single vertex or a single edge. -/
theorem exists_isFrontierMinimal (hS : IsCircular S) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing),
      IsFrontierMinimal S G' σ' lab' D' := by
  sorry

/-- "a frontier-minimal splits graph has `|S_c| + 2|S_i|` frontier edges" (lines 1413-1414). -/
theorem ncard_frontierEdges_of_isFrontierMinimal (hS : IsCircular S) (hmin : IsFrontierMinimal S G σ lab D) :
    D.frontierEdges.ncard = (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard := by
  sorry

/-! ### Proposition 30 -/

/-- **Proposition 30** (`prop:minsplitgraph`), first part: "Any frontier-minimal splits graph `N_S` for a circular
split system `S` has properties (1), (2), and (3) of Lemma 28" (lines 1386-1388).

The paper's proof (lines 1391-1431): each split colours a frontier edge, an incompatible one at least two
(`le_ncard_frontierEdges`); the count `|S_c| + 2|S_i|` is reached (`ncard_frontierEdges_of_isFrontierMinimal`), so the
splits of `S_i` colour exactly two frontier edges and those of `S_c` exactly one, which is in no blob, "since otherwise
deleting it would not disconnect the graph" (`isBridge_of_frontier_eq_singleton`). For incompatible `s, s' ∈ S_i`,
"contracting all splits but `s, s'` in a frontier-minimal splits graph must give a splits graph with four frontier
edges" (`exists_contract`), a 4-cycle (`isFourCycle_of_incompatible`), whose edges are in one blob, so their edges of
origin are in one blob. -/
theorem proposition30 (hS : IsCircular S) (hmin : IsFrontierMinimal S G σ lab D) : HasFrontierProperties S G σ D := by
  sorry

/-- **Proposition 30** (`prop:minsplitgraph`), second part: "Moreover, the CNA produces a frontier-minimal splits graph"
(lines 1388-1389): its frontier has `|S_c| + 2|S_i|` edges (`External.DressHuson2004.ncard_frontierEdges_of_isDrawing`),
the least possible (`le_ncard_frontierEdges`). As in Lemma 28, `S` holds the trivial splits, and the algorithm runs on
the splits read as those of Huson, Rupp and Scornavacca (`splitToHRS`). -/
theorem proposition30_cna {σ₀ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)} (hσ : IsCircularOrdering σ₀ S)
    (hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S) (h3 : 3 ≤ Fintype.card X) {L : List (Split X)}
    (hL : IsProcessingOrder σ₀ (splitToHRS '' S) (L.map splitToHRS)) {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing}
    (hD : IsDrawing (run σ₀ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D) : IsFrontierMinimal S G col lab D := by
  sorry

/-- **The minimality of Dress and Huson** (`cl:cna-min-edges`): "In [Dress2004] it is shown that the CNA produces a
splits graph minimal in a different sense: It has the smallest number of edges among all splits graphs whose bounded
faces are parallelograms (i.e., quadrilaterals with opposite sides sharing colors)" (lines 1434-1437). This is
`External.DressHuson2004.lemma3`, for a split system with the trivial splits, read as the splits of Huson, Rupp and
Scornavacca (`splitToHRS`). -/
theorem cna_min_edges {σ₀ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)} (hσ : IsCircularOrdering σ₀ S)
    (hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S) (h3 : 3 ≤ Fintype.card X) {L : List (Split X)}
    (hL : IsProcessingOrder σ₀ (splitToHRS '' S) (L.map splitToHRS)) {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing}
    (hD : IsDrawing (run σ₀ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D) {m : ℕ} {G' : SimpleGraph (Fin m)}
    {col' : Sym2 (Fin m) → Split X} {lab' : X → Fin m} {D' : G'.PlaneDrawing}
    (hS' : IsSplitNetwork G' (splitToHRS ∘ col') lab' (splitToHRS '' S))
    (hP' : HasParallelogramFaces G' (splitToHRS ∘ col') D') : G.edgeSet.ncard ≤ G'.edgeSet.ncard := by
  sorry

end Nanuq
