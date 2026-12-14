module

public import Nanuq.SplitsGraphs.PlaneSplitsGraph
public import Nanuq.Basic.Planar.Bridge
public import Nanuq.Basic.Planar.Realization
public import Nanuq.SplitsGraphs.Contraction.Step

/-!
# Contracting splits in an outer-labelled planar splits graph

* `exists_contract`: contracting splits (Huson, Rupp, Scornavacca 2010, Section 5.10) in an outer-labelled planar splits
  graph, the step of the proof of Proposition 30 "frontier edges resulting from contraction must arise from frontier
  edges in the original splits graph" (lines 1398-1399), used again in the proofs of Lemma 33 and Theorem 34.
* `exists_contract_hom`: the same contraction with the map of the vertices, which identifies the ends of the contracted
  edges and keeps the other edges, their colours and their frontier, as Theorem 34 uses it (lines 1602-1604).

## The argument

Contraction is done on the combinatorial map of the drawing (`SimpleGraph.PlaneDrawing.exists_dartFace_eq_outerFace`),
one colour class at a time (`CombinatorialMap.contract`, `CombinatorialMap.setOf_sameFace_contract`): a colour class is
a matching, the parallel edges that contracting it makes have equal colours, bound digons
(`Nanuq.SGC.exists_square_face`) and are removed (`CombinatorialMap.sameFace_delete_of_digon`), and the result is drawn
again (`SimpleGraph.RotationSystem.exists_toMap_eq_comap`, `SimpleGraph.RotationSystem.exists_planeDrawing`). The result
is a splits graph by `External.HusonRuppScornavacca2010.isSplitNetwork_contractSplit`. One colour is contracted by
`Nanuq.SGC.exists_contract_one`, with the properties `Nanuq.SGC.Refines`, which compose (`Nanuq.SGC.Refines.trans`);
the splits of `T` in `S` are finitely many, and the others colour no edge.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
  {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}

namespace SGC

/-- **Contracting the splits `T`** of an outer-labelled planar splits graph on `S`, with the properties of
`Nanuq.SGC.Refines`: the splits of `T` in `S` one at a time (`Nanuq.SGC.exists_contract_one`); the other splits of `T`
colour no edge. -/
theorem exists_contract_refines (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) (T : Set (Split X)) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing)
      (π : W → Fin n) (ι : Sym2 (Fin n) → Sym2 W),
      IsOuterLabelledPlanarSplitsGraph (S \ T) G' σ' lab' D' ∧ Refines T G σ lab D G' σ' lab' D' π ι := by
  have hcol : ∀ e ∈ G.edgeSet, σ e ∈ S := fun e he => by
    obtain ⟨t, ht, hte⟩ := h.splitNetwork.colors e he
    rw [splitToHRS.injective hte] at ht
    exact ht
  -- the splits of `T` in `S`, one at a time
  have key : ∀ U : Finset (Split X), ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X)
      (lab' : X → Fin n) (D' : G'.PlaneDrawing) (π : W → Fin n) (ι : Sym2 (Fin n) → Sym2 W),
      IsOuterLabelledPlanarSplitsGraph (S \ ↑U) G' σ' lab' D' ∧ Refines ↑U G σ lab D G' σ' lab' D' π ι := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      obtain ⟨n, G', σ', lab', D', π, ι, hout, href⟩ := exists_fin h
      refine ⟨n, G', σ', lab', D', π, ι, ?_, ?_⟩
      · simpa using hout
      · simpa using href
    | @insert r U hrU ih =>
      obtain ⟨n, G₁, σ₁, lab₁, D₁, π₁, ι₁, hout₁, href₁⟩ := ih
      by_cases hr : r ∈ S \ ↑U
      · obtain ⟨m, G₂, σ₂, lab₂, D₂, π₂, ι₂, hout₂, href₂⟩ := exists_contract_one hout₁ (s := r)
        refine ⟨m, G₂, σ₂, lab₂, D₂, π₂ ∘ π₁, ι₁ ∘ ι₂, ?_, href₁.trans href₂ fun e _ => ?_⟩
        · have : S \ ((insert r U : Finset (Split X)) : Set (Split X)) = (S \ (U : Set (Split X))) \ {r} := by
            ext t
            simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            tauto
          rwa [this]
        · rw [Finset.coe_insert, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
      · refine ⟨n, G₁, σ₁, lab₁, D₁, π₁, ι₁, ?_, href₁.congr fun e he => ?_⟩
        · have : S \ ((insert r U : Finset (Split X)) : Set (Split X)) = S \ (U : Set (Split X)) := by
            ext t
            simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, not_or]
            constructor
            · exact fun h' => ⟨h'.1, h'.2.2⟩
            · rintro ⟨h1, h2⟩
              refine ⟨h1, fun h3 => hr ?_, h2⟩
              rw [← h3]
              exact ⟨h1, h2⟩
          rwa [this]
        · rw [Finset.coe_insert, Set.mem_insert_iff]
          constructor
          · exact Or.inr
          · rintro (h' | h')
            · by_contra h''
              exact hr ⟨h' ▸ hcol e he, h' ▸ h''⟩
            · exact h'
  obtain ⟨n, G', σ', lab', D', π, ι, hout, href⟩ := key (Set.toFinite (T ∩ S)).toFinset
  have hU : ((Set.toFinite (T ∩ S)).toFinset : Set (Split X)) = T ∩ S := Set.Finite.coe_toFinset _
  rw [hU] at hout href
  refine ⟨n, G', σ', lab', D', π, ι, ?_, href.congr fun e he => ?_⟩
  · rwa [Set.sdiff_inter_self_eq_sdiff] at hout
  · simp only [Set.mem_inter_iff, hcol e he, and_true]

end SGC

/-- **Contracting the splits `T`** of an outer-labelled planar splits graph on `S` (Huson, Rupp, Scornavacca 2010,
Section 5.10: "the operation of contraction of a split `s` in a splits graph for `𝒮`, which identifies the two endpoints
of each edge labelled by `s` and deletes the edge, yields a splits graph for `𝒮 ∖ {s}`", lines 1394-1397) gives an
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
  obtain ⟨n, G', σ', lab', D', π, ι, hout, href⟩ := SGC.exists_contract_refines h T
  exact ⟨n, G', σ', lab', D', ι, hout, fun e he => ⟨(href.edge e he).1, (href.edge e he).2.1⟩, href.frontier,
    href.injOn, href.blob⟩

/-- **Contracting the splits `T`, with the map of the vertices** (Huson, Rupp, Scornavacca 2010, Section 5.10, lines
1394-1397, as in `exists_contract`): the contraction of the splits `T` of an outer-labelled planar splits graph on `S`
is an outer-labelled planar splits graph on `S ∖ T` with a map `π` of the vertices onto its vertices, the quotient map
of the contracted classes. It identifies the ends of each edge coloured by `T`, sends each other edge to an edge of the
same colour, and sends the frontier edges of the other colours to frontier edges, as Theorem 34 uses it: "contracting
all edges of `G` not labeled by splits associated to `C` preserves the frontier of the blob" (lines 1602-1604). Every
edge of the contraction comes from an edge. -/
theorem exists_contract_hom (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) (T : Set (Split X)) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing)
      (π : W → Fin n),
      IsOuterLabelledPlanarSplitsGraph (S \ T) G' σ' lab' D' ∧ Function.Surjective π ∧ (∀ x, lab' x = π (lab x)) ∧
      (∀ u v, G.Adj u v → σ s(u, v) ∈ T → π u = π v) ∧
      (∀ u v, G.Adj u v → σ s(u, v) ∉ T → G'.Adj (π u) (π v) ∧ σ' s(π u, π v) = σ s(u, v)) ∧
      (∀ u v, G.Adj u v → σ s(u, v) ∉ T → s(u, v) ∈ D.frontierEdges → s(π u, π v) ∈ D'.frontierEdges) ∧
      ∀ u' v', G'.Adj u' v' → ∃ u v, G.Adj u v ∧ π u = u' ∧ π v = v' := by
  obtain ⟨n, G', σ', lab', D', π, ι, hout, href⟩ := SGC.exists_contract_refines h T
  exact ⟨n, G', σ', lab', D', π, hout, href.surj, href.lab_eq, href.map_eq_of_mem, href.adj_of_notMem,
    href.frontier_of_notMem, fun _ _ huv => href.exists_adj huv⟩

end Nanuq
