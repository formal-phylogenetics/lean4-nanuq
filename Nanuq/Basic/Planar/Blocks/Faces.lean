module

public import Nanuq.Basic.Planar.Blocks.Arcs
public import Nanuq.Basic.Planar.Blocks.Graph

/-!
# Faces of plane graphs built from a cycle by adding ears

Diestel's proof of Proposition 4.2.6, by induction along an ear decomposition (Proposition 3.1.1): for a subgraph `H`
of a plane graph built from a cycle by adding ears, the frontier of every region of the complement of the point set of
`H` is the point set of a cycle of `H`.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace SimpleGraph.PlaneDrawing.Blocks

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing)

/-- Two arcs with the same ends that meet only in their ends have disjoint interiors. -/
theorem disjoint_inner_of_inter_subset {δ ε : PolygonalArc} (h : δ.carrier ∩ ε.carrier ⊆ {δ.start, δ.finish}) :
    Disjoint δ.inner ε.inner :=
  Set.disjoint_left.2 fun _ hz hz' => hz.2 (h ⟨hz.1, hz'.1⟩)

variable [Finite V]

/-- **Proposition 4.2.6** (Diestel), for the subgraphs built from a cycle by adding ears: the frontier of each region
of the complement of the point set of such a subgraph `H` is the point set of a cycle of `H`.

Diestel's proof, by induction along the ear decomposition. If `H` is a cycle, this is the Jordan curve theorem. Let
`H ∪ P` arise from `H` by adding an ear `P`, and `f` be a face of `H ∪ P`. The interior of `P` lies in a face `f'` of
`H`, which by the induction hypothesis is bounded by a cycle `C`. If `f` is also a face of `H`, the induction
hypothesis applies. If not, then the frontier of `f` meets `P̊`, so `f ⊆ f'` and the frontier of `f` lies in `C ∪ P`;
then `f` is a face of `C ∪ P`, and the ends of `P` lie on `C`, so `C ∪ P` consists of three arcs between the ends of
`P`. By Lemma 4.1.2, its faces are bounded by `C` and by the two cycles formed by `P` with either arc of `C`. -/
theorem frontier_eq_of_earBuilt {H : G.Subgraph} (hH : SimpleGraph.Blocks.EarBuilt H) {F : Set ℂ}
    (hF : F ∈ (D.subgraphPoints H)ᶜ.regions) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.toSubgraph ≤ H ∧ frontier F = D.subgraphPoints c.toSubgraph := by
  induction hH generalizing F with
  | cycle c hc =>
    obtain ⟨I, O, hreg, -, -, hI, hO⟩ := regions_cycle D hc
    rw [hreg] at hF
    rcases hF with rfl | rfl
    · exact ⟨_, c, hc, le_rfl, hI⟩
    · exact ⟨_, c, hc, le_rfl, hO⟩
  | @ear H x y P hH hP hxy hx hy hs he ih =>
    have hAc : IsClosed (D.subgraphPoints H) := isClosed_subgraphPoints D H
    have hQc : IsClosed (D.subgraphPoints P.toSubgraph) := isClosed_subgraphPoints D _
    rw [subgraphPoints_sup] at hF
    have hFo : IsOpen F := Set.Blocks.isOpen_of_mem_regions (hAc.union hQc) hF
    have hFc : IsConnected F := Set.Blocks.isConnected_of_mem_regions hF
    have hFY : F ⊆ (D.subgraphPoints H ∪ D.subgraphPoints P.toSubgraph)ᶜ :=
      Set.Blocks.subset_compl_of_mem_regions hF
    have hfrY := Set.Blocks.frontier_subset_of_mem_regions (hAc.union hQc) hF
    -- the arc of the ear
    obtain ⟨γ, hγs, hγf, hγc⟩ := exists_polygonalArc_of_isPath D P hP hxy
    have hxA : D.pos x ∈ D.subgraphPoints H := (pos_mem_subgraphPoints_iff D H).2 hx
    have hyA : D.pos y ∈ D.subgraphPoints H := (pos_mem_subgraphPoints_iff D H).2 hy
    have hPH : ∀ e ∈ P.toSubgraph.edgeSet, e ∉ H.edgeSet := fun e heP =>
      he e ((Walk.mem_edges_toSubgraph P).1 heP)
    have hinter : D.subgraphPoints H ∩ D.subgraphPoints P.toSubgraph ⊆ {D.pos x, D.pos y} :=
      subgraphPoints_inter_subset_pair D (fun w hw hwP => hs w ((Walk.mem_verts_toSubgraph P).1 hwP) hw)
        (fun e heH heP => hPH e heP heH)
    -- the interior of the ear misses `H`, so it lies in a face `f'` of `H`, bounded by a cycle `C`
    have hinA : γ.inner ⊆ (D.subgraphPoints H)ᶜ := by
      intro z hz hzA
      have := hinter ⟨hzA, hγc ▸ hz.1⟩
      rw [← hγs, ← hγf] at this
      exact hz.2 this
    obtain ⟨f', hf', hγf'⟩ := Set.Blocks.exists_mem_regions_superset (PolygonalArc.Blocks.isPreconnected_inner γ)
      (PolygonalArc.Blocks.inner_nonempty γ) hinA
    obtain ⟨u₀, C, hC, hCH, hCf'⟩ := ih hf'
    by_cases hFA : F ∈ (D.subgraphPoints H)ᶜ.regions
    · obtain ⟨u, c, hc, hcH, hcF⟩ := ih hFA
      exact ⟨u, c, hc, hcH.trans le_sup_left, hcF⟩
    -- otherwise the frontier of `F` meets the interior of the ear
    obtain ⟨z, hzF, hzi⟩ : (frontier F ∩ γ.inner).Nonempty := by
      by_contra hno
      refine hFA (Set.Blocks.mem_regions_of_frontier_subset hFo hFc
        (hFY.trans (compl_subset_compl.2 subset_union_left)) ?_)
      intro w hw
      rcases hfrY hw with h | h
      · exact h
      · by_contra hwA
        refine hno ⟨w, hw, hγc ▸ h, ?_⟩
        rintro (h' | h')
        · exact hwA (h' ▸ hγs ▸ hxA)
        · exact hwA (h' ▸ hγf ▸ hyA)
    -- so `F ⊆ f'`
    obtain ⟨F'', hF'', hFF''⟩ := Set.Blocks.exists_mem_regions_superset_of_subset subset_union_left hF
    have hf'o := Set.Blocks.isOpen_of_mem_regions hAc hf'
    have hFf' : F ⊆ f' := by
      obtain ⟨w, hwf', hwF⟩ := mem_closure_iff.1 (frontier_subset_closure hzF) f' hf'o (hγf' hzi)
      rw [Set.Blocks.eq_of_mem_regions hf' hF'' hwf' (hFF'' hwF)]
      exact hFF''
    -- and the frontier of `F` lies in `C ∪ P`
    have hCA := subgraphPoints_mono D hCH
    have hfrF : frontier F ⊆ D.subgraphPoints C.toSubgraph ∪ D.subgraphPoints P.toSubgraph := by
      intro w hw
      rcases hfrY hw with h | h
      · left
        rw [← hCf']
        have hwcl : w ∈ closure f' := closure_mono hFf' (frontier_subset_closure hw)
        rw [closure_eq_self_union_frontier] at hwcl
        exact hwcl.resolve_left fun h' => Set.Blocks.subset_compl_of_mem_regions hf' h' h
      · exact Or.inr h
    -- so `F` is a face of `C ∪ P`
    have hFCP : F ∈ (D.subgraphPoints C.toSubgraph ∪ D.subgraphPoints P.toSubgraph)ᶜ.regions :=
      Set.Blocks.mem_regions_of_frontier_subset hFo hFc
        (hFY.trans (compl_subset_compl.2 (union_subset_union_left _ hCA))) hfrF
    -- the ends of the ear lie on `C`
    have hendC : ∀ w, D.pos w ∈ γ.carrier → w ∈ H.verts → w ∈ C.support := by
      intro w hw hwH
      have hcl : D.pos w ∈ closure f' :=
        closure_mono hγf' (PolygonalArc.Blocks.carrier_subset_closure_inner γ hw)
      rw [closure_eq_self_union_frontier] at hcl
      have : D.pos w ∈ frontier f' := hcl.resolve_left fun h' =>
        Set.Blocks.subset_compl_of_mem_regions hf' h' ((pos_mem_subgraphPoints_iff D H).2 hwH)
      rw [hCf', pos_mem_subgraphPoints_iff, Walk.mem_verts_toSubgraph] at this
      exact this
    have hxC := hendC x (hγs ▸ γ.start_mem_carrier) hx
    have hyC := hendC y (hγf ▸ γ.finish_mem_carrier) hy
    -- `C ∪ P` is three arcs between `x` and `y`
    obtain ⟨C₁, C₂, hC₁, hC₂, hC₁₂, hv₁₂, he₁₂⟩ := SimpleGraph.Blocks.exists_split_cycle hC hxC hyC hxy
    obtain ⟨γ₁, h₁s, h₁f, h₁c⟩ := exists_polygonalArc_of_isPath D C₁ hC₁ hxy
    obtain ⟨γ₂, h₂s, h₂f, h₂c⟩ := exists_polygonalArc_of_isPath D C₂ hC₂ hxy
    have hle₁ : C₁.toSubgraph ≤ H := (le_sup_left.trans hC₁₂.le).trans hCH
    have hle₂ : C₂.toSubgraph ≤ H := (le_sup_right.trans hC₁₂.le).trans hCH
    have hinterP : ∀ K : G.Subgraph, K ≤ H →
        D.subgraphPoints K ∩ D.subgraphPoints P.toSubgraph ⊆ {D.pos x, D.pos y} := fun K hK =>
      subgraphPoints_inter_subset_pair D
        (fun w hw hwP => hs w ((Walk.mem_verts_toSubgraph P).1 hwP) (hK.1 hw))
        (fun e heK heP => hPH e heP (Subgraph.edgeSet_mono hK heK))
    have h₁₂ : Disjoint γ₁.inner γ₂.inner := by
      refine disjoint_inner_of_inter_subset ?_
      rw [h₁c, h₂c, h₁s, h₁f]
      exact subgraphPoints_inter_subset_pair D
        (fun w hw₁ hw₂ => hv₁₂ w ((Walk.mem_verts_toSubgraph _).1 hw₁) ((Walk.mem_verts_toSubgraph _).1 hw₂))
        (fun e he₁ he₂ => he₁₂ e ((Walk.mem_edges_toSubgraph _).1 he₁) ((Walk.mem_edges_toSubgraph _).1 he₂))
    have h₁₃ : Disjoint γ₁.inner γ.inner := by
      refine disjoint_inner_of_inter_subset ?_
      rw [h₁c, hγc, h₁s, h₁f]
      exact hinterP _ hle₁
    have h₂₃ : Disjoint γ₂.inner γ.inner := by
      refine disjoint_inner_of_inter_subset ?_
      rw [h₂c, hγc, h₂s, h₂f]
      exact hinterP _ hle₂
    obtain ⟨R₁₂, R₂₃, R₁₃, hreg, -, -, -, hfr₁₂, hfr₂₃, hfr₁₃⟩ := PolygonalArc.regions_compl_theta
      (h₂s.trans h₁s.symm) (h₂f.trans h₁f.symm) (hγs.trans h₁s.symm) (hγf.trans h₁f.symm) h₁₂ h₁₃ h₂₃
    have hunion : γ₁.carrier ∪ γ₂.carrier ∪ γ.carrier =
        D.subgraphPoints C.toSubgraph ∪ D.subgraphPoints P.toSubgraph := by
      rw [h₁c, h₂c, hγc, ← subgraphPoints_sup, hC₁₂]
    rw [← hunion, hreg] at hFCP
    -- each face of `C ∪ P` is bounded by a cycle
    have hPe : ∀ K : G.Subgraph, K ≤ H → ∀ {a b : V} (Q : G.Walk a b), Q.toSubgraph ≤ K →
        ∃ e ∈ P.edges, e ∉ Q.edges := by
      intro K hK a b Q hQ
      cases P with
      | nil => exact absurd rfl hxy
      | @cons _ w _ h P' =>
        refine ⟨s(x, w), by simp, fun hQe => he s(x, w) (by simp) ?_⟩
        exact Subgraph.edgeSet_mono (hQ.trans hK) ((Walk.mem_edges_toSubgraph Q).2 hQe)
    have hcyc : ∀ Q : G.Walk x y, Q.IsPath → Q.toSubgraph ≤ H →
        ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.toSubgraph ≤ H ⊔ P.toSubgraph ∧
          D.subgraphPoints c.toSubgraph = D.subgraphPoints Q.toSubgraph ∪ D.subgraphPoints P.toSubgraph := by
      intro Q hQ hQH
      refine ⟨x, Q.append P.reverse, SimpleGraph.Blocks.isCycle_append_reverse Q P hQ hP
        (fun w hw hwP => hs w hwP (hQH.1 ((Walk.mem_verts_toSubgraph Q).2 hw))) (hPe H le_rfl Q hQH), ?_, ?_⟩
      · rw [Walk.toSubgraph_append, Walk.toSubgraph_reverse]
        exact sup_le_sup_right hQH _
      · rw [Walk.toSubgraph_append, Walk.toSubgraph_reverse, subgraphPoints_sup]
    rcases hFCP with rfl | rfl | rfl
    · refine ⟨_, C, hC, hCH.trans le_sup_left, ?_⟩
      rw [hfr₁₂, h₁c, h₂c, ← subgraphPoints_sup, hC₁₂]
    · obtain ⟨u, c, hc, hcle, hcp⟩ := hcyc C₂ hC₂ hle₂
      exact ⟨u, c, hc, hcle, by rw [hfr₂₃, hcp, h₂c, hγc]⟩
    · obtain ⟨u, c, hc, hcle, hcp⟩ := hcyc C₁ hC₁ hle₁
      exact ⟨u, c, hc, hcle, by rw [hfr₁₃, hcp, h₁c, hγc]⟩

end SimpleGraph.PlaneDrawing.Blocks
