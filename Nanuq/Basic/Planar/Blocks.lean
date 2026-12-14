module

public import Nanuq.Basic.Planar.Blocks.Faces
public import Nanuq.Basic.Planar.Blocks.Enclose

/-!
# Faces of 2-connected plane graphs, and the frontier of a block

* `exists_isCycle_boundary_eq`: Diestel, Proposition 4.2.6: in a 2-connected plane graph every face is bounded by a cycle.
* `frontierEdges_block`, `exists_isCycle_frontierEdges_block`: the frontier edges of a maximal 2-connected subgraph (a
  block) of a connected plane graph are none of its edges, or those on the frontier of its own drawing, the edges of a
  cycle.
-/

@[expose] public noncomputable section

open Set Bornology

namespace SimpleGraph

variable {V : Type*}

namespace PlaneDrawing

variable {G : SimpleGraph V} (D : G.PlaneDrawing) [Finite V]

/-- **Proposition 4.2.6** (Diestel). In a 2-connected plane graph, every face is bounded by a cycle.

Diestel's proof: by Proposition 3.1.1 (`SimpleGraph.Blocks.earBuilt_top`) the graph is built from a cycle by adding
ears, and the faces are bounded by cycles at every step (`Blocks.frontier_eq_of_earBuilt`, by the Jordan curve
theorem and Lemma 4.1.2). The boundary of a face whose frontier is the point set of a cycle is that cycle. -/
theorem exists_isCycle_boundary_eq (hG : G.IsTwoConnected) {F : Set ℂ} (hF : F ∈ D.faces) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ D.boundary F = c.toSubgraph := by
  have hF' : F ∈ (D.subgraphPoints ⊤)ᶜ.regions := by
    rw [Blocks.subgraphPoints_top]
    exact hF
  obtain ⟨u, c, hc, -, hfr⟩ := Blocks.frontier_eq_of_earBuilt D (SimpleGraph.Blocks.earBuilt_top hG) hF'
  exact ⟨u, c, hc, Blocks.boundary_eq_of_frontier_eq D hfr⟩

set_option linter.unusedVariables false in
/-- A 2-connected block `B` of a connected plane graph: either no edge of `B` is a frontier edge of `G`, or the frontier
edges of `G` in `B` are the edges on the frontier of the drawing of `B` alone. The first case occurs when another
block, attached to `B` at a cut vertex, encloses it.

A frontier edge of `G` in `B` lies on the frontier of the outer face of `B`
(`arc_subset_frontier_subgraphOuterFace`). Conversely, once some edge of `B` is a frontier edge of `G`, every edge on
the frontier of the outer face of `B` is one, by the enclosure dichotomy
(`Blocks.arc_subset_frontier_outerFace_of_block`): a face of `G` beside such an edge, outside `B`, other than the
outer face, would lie inside a cycle of `G` that meets `B` in one vertex at most, and that cycle would enclose all of
`B`. The argument does not use the connectedness of `G`. -/
theorem frontierEdges_block (hG : G.Connected) {B : G.Subgraph} (hB : B.IsMaximalTwoConnected) :
    (∀ e ∈ B.edgeSet, e ∉ D.frontierEdges) ∨
      ∀ e ∈ B.edgeSet, e ∈ D.frontierEdges ↔ (D.arc e).carrier ⊆ frontier (D.subgraphOuterFace B) := by
  by_cases h0 : ∃ e₀ ∈ B.edgeSet, e₀ ∈ D.frontierEdges
  · right
    obtain ⟨e₀, he₀B, he₀⟩ := h0
    intro e heB
    refine ⟨fun he => D.arc_subset_frontier_subgraphOuterFace B heB he, fun he => ⟨B.edgeSet_subset heB, ?_⟩⟩
    exact Blocks.arc_subset_frontier_outerFace_of_block D hB he₀B he₀.2 heB he
  · left
    push Not at h0
    exact h0

/-- The frontier of a 2-connected block of a connected plane graph is empty or a cycle: either no edge of the block is
a frontier edge of `G`, or its frontier edges are the edges of a cycle of the block. By `frontierEdges_block`, they
are in the second case the edges on the frontier of the outer face of the drawing of the block, which is bounded by
a cycle (Proposition 4.2.6 for the drawing of the block). -/
theorem exists_isCycle_frontierEdges_block (hG : G.Connected) {B : G.Subgraph} (hB : B.IsMaximalTwoConnected) :
    (∀ e ∈ B.edgeSet, e ∉ D.frontierEdges) ∨
      ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.toSubgraph ≤ B ∧
        ∀ e, e ∈ c.edges ↔ e ∈ B.edgeSet ∧ e ∈ D.frontierEdges := by
  rcases D.frontierEdges_block hG hB with h | h
  · exact Or.inl h
  right
  -- Proposition 4.2.6 for the drawing of `B`: its outer face is bounded by a cycle
  obtain ⟨u, c, hc, hbd⟩ := (D.restrict B).exists_isCycle_boundary_eq hB.1 (D.restrict B).outerFace_mem_faces
  rw [outerFace_restrict] at hbd
  have hle : (c.map B.hom).toSubgraph ≤ B := by
    rw [Walk.toSubgraph_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · rintro _ _ ⟨x, y, hxy, rfl, rfl⟩
      exact c.toSubgraph.adj_sub hxy
  have hed : ∀ e, e ∈ (c.map B.hom).edges ↔ e ∈ B.edgeSet ∧ e ∈ D.frontierEdges := by
    intro e
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ x y =>
        have hadj : ((D.restrict B).boundary (D.subgraphOuterFace B)).Adj x y := by
          rw [hbd]
          exact Walk.adj_toSubgraph_iff_mem_edges.2 he'
        obtain ⟨hB', hfr⟩ := hadj
        have heB : s((x : V), (y : V)) ∈ B.edgeSet := hB'
        exact ⟨heB, (h _ heB).2 hfr⟩
    · rintro ⟨heB, hef⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : B.Adj a b := heB
        refine ⟨s(⟨a, B.edge_vert hadj⟩, ⟨b, B.edge_vert hadj.symm⟩), ?_, rfl⟩
        rw [← Walk.adj_toSubgraph_iff_mem_edges, ← hbd]
        exact ⟨hadj, (h _ heB).1 hef⟩
  exact ⟨u, c.map B.hom, (Walk.isCycle_map_iff_of_injective Subgraph.hom_injective).2 hc, hle, hed⟩

end PlaneDrawing

end SimpleGraph
