module

public import Nanuq.Basic.Planar.Blocks.Arcs
public import Nanuq.Basic.Planar.Blocks.Graph

/-!
# Bounded faces and the frontier of a block

A bounded face of a plane graph lies in the bounded region of one of its cycles
(`exists_cycle_superset_of_isBounded`). With the maximality of a 2-connected block `B`, this gives the enclosure
dichotomy (`arc_subset_frontier_outerFace_of_block`): if an edge of `B` lies on the frontier of the outer face of `G`,
then so does every edge on the frontier of the outer face of `B`. Otherwise the face of `G` beside such an edge, on the
outer side of `B`, would be bounded, so enclosed by a cycle of `G`; the cycle is not in `B`, so it meets `B` in one
vertex at most, and all of `B` but that vertex lies inside it, away from the outer face of `G`.
-/

@[expose] public noncomputable section

open Set Bornology Topology
open scoped Classical

namespace SimpleGraph.PlaneDrawing.Blocks

variable {V : Type*}

/-- The points of a drawing lie in the points of the drawing of the spanning subgraph without the edge `e`, or in the
interior of the arc of `e`. -/
theorem points_subset_mono_union {G H : SimpleGraph V} (D : G.PlaneDrawing) (h : H ≤ G) {e : Sym2 V}
    (hHe : ∀ e' ∈ G.edgeSet, e' ≠ e → e' ∈ H.edgeSet) : D.points ⊆ (D.mono h).points ∪ (D.arc e).inner := by
  rintro z (hz | hz)
  · exact Or.inl (Or.inl hz)
  · simp only [mem_iUnion] at hz
    obtain ⟨e', he', hz⟩ := hz
    by_cases hee : e' = e
    · subst hee
      by_cases hzi : z ∈ (D.arc e').inner
      · exact Or.inr hzi
      · obtain ⟨v, -, rfl⟩ := exists_pos_eq_of_notMem_inner D he' hz hzi
        exact Or.inl (Or.inl ⟨v, rfl⟩)
    · exact Or.inl (Or.inr (mem_biUnion (hHe e' he' hee) hz))

/-- The points of a walk of a spanning subgraph are those of the walk in `G`. -/
theorem subgraphPoints_mapLe {G H : SimpleGraph V} (D : G.PlaneDrawing) (h : H ≤ G) {u v : V} (p : H.Walk u v) :
    (D.mono h).subgraphPoints p.toSubgraph = D.subgraphPoints (p.mapLe h).toSubgraph := by
  simp only [PlaneDrawing.subgraphPoints, Walk.verts_toSubgraph, Walk.support_mapLe_eq_support,
    Walk.edgeSet_toSubgraph, Walk.edgeSet_mapLe_eq_edgeSet]
  rfl

variable [Finite V]

/-- A face of `G` whose frontier does not contain the arc of `e` is a face of `G` without `e`. -/
theorem mem_faces_mono_of_not_subset {G H : SimpleGraph V} (D : G.PlaneDrawing) (h : H ≤ G) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hHe : ∀ e' ∈ G.edgeSet, e' ≠ e → e' ∈ H.edgeSet) {X : Set ℂ} (hX : X ∈ D.faces)
    (hXe : ¬ (D.arc e).carrier ⊆ frontier X) : X ∈ (D.mono h).faces := by
  rcases D.arc_subset_frontier_or_disjoint hX he with h1 | h1
  · exact absurd h1 hXe
  refine D.mem_faces_mono h hX fun z hz => ?_
  rcases points_subset_mono_union D h hHe (D.frontier_subset_points hX hz) with h2 | h2
  · exact h2
  · exact absurd hz (Set.disjoint_left.1 h1 h2)

/-- `exists_cycle_superset_of_isBounded`, for graphs with `n` edges. -/
private theorem exists_cycle_superset_of_isBounded_aux : ∀ (n : ℕ) (G : SimpleGraph V) (D : G.PlaneDrawing),
    G.edgeSet.ncard = n → ∀ F ∈ D.faces, IsBounded F →
      ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ ∃ I ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions, IsBounded I ∧ F ⊆ I := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G D hn F hF hb
  have hne : ∀ X ∈ D.faces, X.Nonempty := fun X hX => (D.isConnected_of_mem_faces hX).nonempty
  have hFO : F ≠ D.outerFace := fun h => D.not_isBounded_outerFace (h ▸ hb)
  by_cases hac : G.IsAcyclic
  · rw [D.faces_eq_of_isAcyclic hac] at hF
    exact absurd hF hFO
  obtain ⟨u, c, hc⟩ : ∃ u, ∃ c : G.Walk u u, c.IsCycle := by
    by_contra h
    push Not at h
    exact hac fun v c hc => h v c hc
  obtain ⟨e, hec⟩ : ∃ e, e ∈ c.edges := by
    cases c with
    | nil => exact absurd hc Walk.not_isCycle_nil
    | cons h p => exact ⟨_, List.mem_cons_self ..⟩
  have heG : e ∈ G.edgeSet := c.edges_subset_edgeSet hec
  set H := G.deleteEdges {e}
  have hHG : H ≤ G := G.deleteEdges_le _
  have hHe : ∀ e' ∈ G.edgeSet, e' ≠ e → e' ∈ H.edgeSet := fun e' h1 h2 => by
    rw [edgeSet_deleteEdges]
    exact ⟨h1, h2⟩
  have hlt : H.edgeSet.ncard < n := by
    rw [← hn, edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_lt_of_mem heG (Set.toFinite _)
  set D' := D.mono hHG
  obtain ⟨F', hF', hFF'⟩ := D.exists_face_mono_superset hHG hF
  by_cases hb' : IsBounded F'
  · obtain ⟨u', c', hc', I, hI, hIb, hF'I⟩ := ih _ hlt H D' rfl F' hF' hb'
    refine ⟨u', c'.mapLe hHG, (Walk.isCycle_mapLe hHG).2 hc', I, ?_, hIb, hFF'.trans hF'I⟩
    rwa [← subgraphPoints_mapLe]
  have hF'o : F' = D'.outerFace := D'.eq_outerFace_of_not_isBounded hF' hb'
  -- a face of `G` in `F'` other than `F'` has `e` on its frontier
  have key : ∀ X ∈ D.faces, X ⊆ F' → (D.arc e).carrier ⊆ frontier X ∨ X = F' := by
    intro X hX hXF'
    by_cases h : (D.arc e).carrier ⊆ frontier X
    · exact Or.inl h
    · right
      obtain ⟨x, hx⟩ := hne X hX
      exact Set.Blocks.eq_of_mem_regions (mem_faces_mono_of_not_subset D hHG heG hHe hX h) hF' hx (hXF' hx)
  have hFe : (D.arc e).carrier ⊆ frontier F := (key F hF hFF').resolve_right fun h => hb' (h ▸ hb)
  -- the outer face of `G` lies in `F'`, and has `e` on its frontier
  have hOF' : D.outerFace ⊆ F' := by
    obtain ⟨F'', hF'', hOF''⟩ := D.exists_face_mono_superset hHG D.outerFace_mem_faces
    have : F'' = D'.outerFace :=
      D'.eq_outerFace_of_not_isBounded hF'' fun h => D.not_isBounded_outerFace (h.subset hOF'')
    rw [hF'o, ← this]
    exact hOF''
  have hOe : (D.arc e).carrier ⊆ frontier D.outerFace := by
    rcases key _ D.outerFace_mem_faces hOF' with h | h
    · exact h
    · exfalso
      obtain ⟨x, hx⟩ := hne F hF
      exact hFO (Set.Blocks.eq_of_mem_regions hF D.outerFace_mem_faces hx (h ▸ hFF' hx))
  -- the two faces at `e` lie in distinct regions of `C`
  obtain ⟨F₁, hF₁, F₂, hF₂, -, hiff, R₁, hR₁, R₂, hR₂, hR₁₂, hF₁R₁, hF₂R₂⟩ := D.exists_two_faces_of_mem_cycle hc hec
  obtain ⟨I, O, hreg, hIb, -, -, -⟩ := regions_cycle D hc
  have hFF : F = F₁ ∨ F = F₂ := (hiff F hF).1 hFe
  have hOO : D.outerFace = F₁ ∨ D.outerFace = F₂ := (hiff _ D.outerFace_mem_faces).1 hOe
  rw [hreg] at hR₁ hR₂
  have hRO : ∀ R, R ∈ ({I, O} : Set (Set ℂ)) → D.outerFace ⊆ R → R = O := by
    intro R hR hOR
    rcases hR with rfl | rfl
    · exact absurd (hIb.subset hOR) D.not_isBounded_outerFace
    · rfl
  have hRI : ∀ R R', R ∈ ({I, O} : Set (Set ℂ)) → R' ∈ ({I, O} : Set (Set ℂ)) → R ≠ R' → R' = O → R = I := by
    intro R R' hR _ hne' hR'
    rcases hR with rfl | rfl
    · rfl
    · exact absurd hR'.symm hne'
  refine ⟨u, c, hc, I, hreg ▸ Or.inl rfl, hIb, ?_⟩
  rcases hFF with rfl | rfl <;> rcases hOO with hO | hO
  · exact absurd hO.symm hFO
  · rw [← hRI R₁ R₂ hR₁ hR₂ hR₁₂ (hRO R₂ hR₂ (hO ▸ hF₂R₂))]
    exact hF₁R₁
  · rw [← hRI R₂ R₁ hR₂ hR₁ (Ne.symm hR₁₂) (hRO R₁ hR₁ (hO ▸ hF₁R₁))]
    exact hF₂R₂
  · exact absurd hO.symm hFO

/-- A bounded face of a plane graph lies in a bounded region of the complement of one of its cycles.

By induction on the number of edges. A forest has no bounded face (Lemma 4.2.4). Otherwise delete an edge `e` on a
cycle `C`; the face `F` lies in a face `F'` of `G - e` (Lemma 4.2.1). If `F'` is bounded, a cycle of `G - e` encloses
it. If not, `F'` is the outer face of `G - e`; every face of `G` in `F'` other than `F'` has `e` on its frontier
(Lemma 4.2.1 (ii) and Lemma 4.2.2 (i)), so `F` and the outer face of `G` are the two faces at `e` (Lemma 4.2.2 (ii)),
which lie in distinct regions of `C`; the outer face is in the unbounded one, so `F` is in the bounded one. -/
theorem exists_cycle_superset_of_isBounded {G : SimpleGraph V} (D : G.PlaneDrawing) {F : Set ℂ}
    (hF : F ∈ D.faces) (hb : IsBounded F) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ ∃ I ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions, IsBounded I ∧ F ⊆ I :=
  exists_cycle_superset_of_isBounded_aux _ G D rfl F hF hb

/-- **The enclosure dichotomy.** Let `B` be a maximal 2-connected subgraph of a plane graph. If an edge `e₀` of `B`
lies on the frontier of the outer face of `G`, then so does every edge `e` of `B` on the frontier of the outer face
of `B`.

Near a point `z` of the interior of `e`, the drawing of `G` is the arc of `e`, so some face `F` of `G` in the outer
face of `B` has `e` on its frontier (Lemma 4.2.2 (i)). If `F` is not the outer face of `G`, it is bounded, so it lies
in the bounded region `I` of a cycle `C` of `G` (`exists_cycle_superset_of_isBounded`). The cycle is not in `B`, since
the outer face of `B` misses the bounded region of a cycle of `B`; so `C` meets `B` in one vertex `v` at most
(`SimpleGraph.Blocks.toSubgraph_le_of_isMaximalTwoConnected`). Then `z` lies in `I`, and so does every edge of `B`,
along the connected graph `B - v`. The outer face of `G` misses `I`, so `e₀` is not on its frontier. -/
theorem arc_subset_frontier_outerFace_of_block {G : SimpleGraph V} (D : G.PlaneDrawing) {B : G.Subgraph}
    (hB : B.IsMaximalTwoConnected) {e₀ e : Sym2 V} (he₀B : e₀ ∈ B.edgeSet)
    (he₀ : (D.arc e₀).carrier ⊆ frontier D.outerFace) (heB : e ∈ B.edgeSet)
    (he : (D.arc e).carrier ⊆ frontier (D.subgraphOuterFace B)) : (D.arc e).carrier ⊆ frontier D.outerFace := by
  set X := D.subgraphPoints B
  set OB := D.subgraphOuterFace B
  have hXc : IsClosed X := isClosed_subgraphPoints D B
  have heG := B.edgeSet_subset heB
  have hXY : X ⊆ D.points := subgraphPoints_subset_points D B
  have hOB : OB ∈ Xᶜ.regions := by
    have := (D.restrict B).outerFace_mem_faces
    rwa [outerFace_restrict, PlaneDrawing.faces, points_restrict] at this
  have hOBb : ¬ IsBounded OB := by
    have := (D.restrict B).not_isBounded_outerFace
    rwa [outerFace_restrict] at this
  have hfY : ∀ X' ∈ D.faces, X' ⊆ D.pointsᶜ := fun X' hX' => Set.Blocks.subset_compl_of_mem_regions hX'
  -- a point of the interior of `e`
  obtain ⟨z, hz⟩ := PolygonalArc.Blocks.inner_nonempty (D.arc e)
  have hzOB : z ∈ closure OB := frontier_subset_closure (he hz.1)
  -- near `z`, the drawing is the arc of `e`
  set Y' := D.pos '' univ ∪ ⋃ e' ∈ G.edgeSet \ {e}, (D.arc e').carrier
  have hY'c : IsClosed Y' := by
    refine ((Set.toFinite _).isCompact.union ?_).isClosed
    exact (Set.toFinite _).isCompact_biUnion fun e' _ => (D.arc e').isCompact_carrier
  have hzY' : z ∉ Y' := by
    rintro (⟨w, -, hw⟩ | hz')
    · exact D.pos_notMem_inner e heG w (hw ▸ hz)
    · simp only [mem_iUnion] at hz'
      obtain ⟨e', ⟨he'G, he'e⟩, hz'⟩ := hz'
      exact Set.disjoint_left.1 (D.disjoint_inner e heG e' he'G (Ne.symm he'e)) hz hz'
  have hYsub : D.points ⊆ Y' ∪ (D.arc e).carrier := by
    rintro w (⟨v, rfl⟩ | hw)
    · exact Or.inl (Or.inl ⟨v, mem_univ _, rfl⟩)
    · simp only [mem_iUnion] at hw
      obtain ⟨e', he', hw⟩ := hw
      by_cases h : e' = e
      · exact Or.inr (h ▸ hw)
      · exact Or.inl (Or.inr (mem_biUnion ⟨he', h⟩ hw))
  -- a face `F` of `G` in the outer face of `B` with `z` in its closure
  obtain ⟨F, hF, hFOB, hzF⟩ : ∃ F ∈ D.faces, F ⊆ OB ∧ z ∈ closure F := by
    have h1 : z ∈ closure (OB ∩ Y'ᶜ) := by
      rw [mem_closure_iff] at hzOB ⊢
      intro U hU hzU
      obtain ⟨w, hwU, hwOB⟩ := hzOB (U ∩ Y'ᶜ) (hU.inter hY'c.isOpen_compl) ⟨hzU, hzY'⟩
      exact ⟨w, hwU.1, hwOB, hwU.2⟩
    have h2 : OB ∩ Y'ᶜ ⊆ ⋃ F ∈ D.faces, (F ∩ OB) := by
      rintro w ⟨hwOB, hwY'⟩
      have hwY : w ∉ D.points := fun hw => (hYsub hw).elim hwY'
        fun h => Set.Blocks.subset_compl_of_mem_regions hOB hwOB (Or.inr (mem_biUnion heB h))
      exact mem_biUnion (⟨w, hwY, rfl⟩ : connectedComponentIn D.pointsᶜ w ∈ D.faces)
        ⟨mem_connectedComponentIn hwY, hwOB⟩
    have h3 := closure_mono h2 h1
    rw [D.faces_finite.closure_biUnion] at h3
    simp only [mem_iUnion] at h3
    obtain ⟨F, hF, hzF⟩ := h3
    obtain ⟨w, hwF, hwOB⟩ : (F ∩ OB).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, closure_empty] at hzF
      exact hzF
    refine ⟨F, hF, ?_, closure_mono inter_subset_left hzF⟩
    exact Set.Blocks.subset_of_mem_regions hOB (D.isConnected_of_mem_faces hF).isPreconnected
      ((hfY F hF).trans (compl_subset_compl.2 hXY)) hwF hwOB
  -- `e` lies on the frontier of `F`
  have hzFr : z ∈ frontier F := by
    rw [(D.isOpen_of_mem_faces hF).frontier_eq]
    exact ⟨hzF, fun h => hfY F hF h (Or.inr (mem_biUnion heG hz.1))⟩
  have heF : (D.arc e).carrier ⊆ frontier F :=
    (D.arc_subset_frontier_or_disjoint hF heG).resolve_right fun h => Set.disjoint_left.1 h hz hzFr
  by_cases hFO : F = D.outerFace
  · rw [← hFO]
    exact heF
  exfalso
  have hFb : IsBounded F := by
    by_contra h
    exact hFO (D.eq_outerFace_of_not_isBounded hF h)
  -- `F` lies in the bounded region `I` of a cycle `C`
  obtain ⟨u, C, hC, I, hI, hIb, hFI⟩ := exists_cycle_superset_of_isBounded D hF hFb
  set Cp := D.subgraphPoints C.toSubgraph
  have hCc : IsClosed Cp := isClosed_subgraphPoints D _
  have hCY : Cp ⊆ D.points := subgraphPoints_subset_points D _
  have hIo : IsOpen I := Set.Blocks.isOpen_of_mem_regions hCc hI
  obtain ⟨w₁, hw₁⟩ := (D.isConnected_of_mem_faces hF).nonempty
  -- the outer face of `G` misses `I`
  have hOI : Disjoint (closure D.outerFace) I := by
    have hO := D.isConnected_of_mem_faces D.outerFace_mem_faces
    obtain ⟨R, hR, hOR⟩ := Set.Blocks.exists_mem_regions_superset hO.isPreconnected hO.nonempty
      ((hfY _ D.outerFace_mem_faces).trans (compl_subset_compl.2 hCY))
    have hRI : R ≠ I := fun h => D.not_isBounded_outerFace (hIb.subset (h ▸ hOR))
    have hOI' : Disjoint D.outerFace I := Set.disjoint_left.2 fun w hwO hwI =>
      hRI (Set.Blocks.eq_of_mem_regions hR hI (hOR hwO) hwI)
    exact hOI'.closure_left hIo
  -- the cycle is not in `B`
  by_cases hCB : C.toSubgraph ≤ B
  · have hOBC : OB ⊆ Cpᶜ := (Set.Blocks.subset_compl_of_mem_regions hOB).trans
      (compl_subset_compl.2 (subgraphPoints_mono D hCB))
    have hOBc := Set.Blocks.isConnected_of_mem_regions hOB
    obtain ⟨R, hR, hOBR⟩ := Set.Blocks.exists_mem_regions_superset hOBc.isPreconnected hOBc.nonempty hOBC
    have : R = I := Set.Blocks.eq_of_mem_regions hR hI (hOBR (hFOB hw₁)) (hFI hw₁)
    exact hOBb (hIb.subset (this ▸ hOBR))
  -- so it meets `B` in one vertex `v` at most
  have hone : ∀ a b, a ∈ C.support → b ∈ C.support → a ∈ B.verts → b ∈ B.verts → a = b := by
    intro a b ha hb haB hbB
    by_contra hab
    exact hCB (SimpleGraph.Blocks.toSubgraph_le_of_isMaximalTwoConnected hB hC ha hb haB hbB hab)
  obtain ⟨v, hv⟩ : ∃ v, ∀ a, a ∈ C.support → a ∈ B.verts → a = v := by
    by_cases h : ∃ a, a ∈ C.support ∧ a ∈ B.verts
    · obtain ⟨a, ha, haB⟩ := h
      exact ⟨a, fun b hb hbB => hone b a hb ha hbB haB⟩
    · push Not at h
      exact ⟨u, fun a ha haB => absurd haB (h a ha)⟩
  have hBC : ∀ e' ∈ B.edgeSet, e' ∉ C.toSubgraph.edgeSet := by
    intro e' he'B he'C
    induction e' using Sym2.ind with
    | _ a b =>
      have ha := (Walk.mem_verts_toSubgraph C).1 (C.toSubgraph.edge_vert he'C)
      have hb := (Walk.mem_verts_toSubgraph C).1 (C.toSubgraph.edge_vert (C.toSubgraph.adj_symm he'C))
      exact (B.adj_sub he'B).ne (hone a b ha hb (B.edge_vert he'B) (B.edge_vert (B.adj_symm he'B)))
  have hend : ∀ e' ∈ B.edgeSet, ∃ w ∈ e', w ≠ v := by
    intro e' he'B
    induction e' using Sym2.ind with
    | _ a b =>
      by_cases hav : a = v
      · exact ⟨b, Sym2.mem_mk_right _ _, fun h => (B.adj_sub he'B).ne (hav.trans h.symm)⟩
      · exact ⟨a, Sym2.mem_mk_left _ _, hav⟩
  -- the interior of an edge of `B` with an end `w ≠ v` lies, with the point of `w`, in one region of `C`
  have hpiece : ∀ e' ∈ B.edgeSet, ∀ w ∈ e', w ≠ v → ∀ x ∈ (D.arc e').inner ∪ {D.pos w}, x ∈ I →
      (D.arc e').inner ∪ {D.pos w} ⊆ I := by
    intro e' he'B w hwe hwv x hx hxI
    have he'G := B.edgeSet_subset he'B
    have hconn : IsPreconnected ((D.arc e').inner ∪ {D.pos w}) := by
      refine (PolygonalArc.Blocks.isPreconnected_inner (D.arc e')).subset_closure subset_union_left ?_
      refine union_subset subset_closure ?_
      rw [singleton_subset_iff]
      exact PolygonalArc.Blocks.carrier_subset_closure_inner _ (D.pos_mem_carrier he'G hwe)
    refine Set.Blocks.subset_of_mem_regions hI hconn ?_ hx hxI
    rintro y (hy | hy) hyC
    · obtain ⟨w', -, rfl⟩ := carrier_inter_subgraphPoints_subset D _ he'G (hBC e' he'B) ⟨hy.1, hyC⟩
      exact D.pos_notMem_inner e' he'G w' hy
    · rw [mem_singleton_iff] at hy
      rw [hy, pos_mem_subgraphPoints_iff, Walk.mem_verts_toSubgraph] at hyC
      exact hwv (hv w hyC (B.mem_verts_of_mem_edge he'B hwe))
  -- `z` lies in `I`
  obtain ⟨we, hwe, hwev⟩ := hend e heB
  have hzI : z ∈ I := by
    have hzcl : z ∈ closure I := closure_mono hFI hzF
    rw [closure_eq_self_union_frontier] at hzcl
    refine hzcl.resolve_right fun hzC => ?_
    obtain ⟨w', -, rfl⟩ := carrier_inter_subgraphPoints_subset D _ heG (hBC e heB)
      ⟨hz.1, Set.Blocks.frontier_subset_of_mem_regions hCc hI hzC⟩
    exact D.pos_notMem_inner e heG w' hz
  -- so every vertex of `B - v` lies in `I`
  have hstep : ∀ a b, B.Adj a b → a ≠ v → b ≠ v → D.pos a ∈ I → D.pos b ∈ I := by
    intro a b hab hav hbv haI
    have hs := B.mem_edgeSet.2 hab
    have h1 := hpiece _ hs a (Sym2.mem_mk_left _ _) hav _ (Or.inr rfl) haI
    obtain ⟨y, hy⟩ := PolygonalArc.Blocks.inner_nonempty (D.arc s(a, b))
    exact hpiece _ hs b (Sym2.mem_mk_right _ _) hbv y (Or.inl hy) (h1 (Or.inl hy)) (Or.inr rfl)
  have hwalk : ∀ {a b : V} (p : G.Walk a b), p.toSubgraph ≤ B.deleteVerts {v} → D.pos a ∈ I → D.pos b ∈ I := by
    intro a b p
    induction p with
    | nil => exact fun _ h => h
    | @cons a a' b h q ih =>
      intro hp haI
      have hadj : (B.deleteVerts {v}).Adj a a' := hp.2 (by simp)
      rw [Subgraph.deleteVerts_adj] at hadj
      exact ih (le_trans le_sup_right hp) (hstep a a' hadj.2.2.2.2 hadj.2.1 hadj.2.2.2.1 haI)
  have hBv := SimpleGraph.Blocks.connected_deleteVerts_of_isTwoConnected hB.1 v
  rw [Subgraph.connected_iff_forall_exists_walk_subgraph] at hBv
  have hall : ∀ w ∈ B.verts, w ≠ v → D.pos w ∈ I := by
    intro w hwB hwv
    obtain ⟨p, hp⟩ := hBv.2 (u := we) (v := w) ⟨B.mem_verts_of_mem_edge heB hwe, hwev⟩ ⟨hwB, hwv⟩
    exact hwalk p hp (hpiece e heB we hwe hwev z (Or.inl hz) hzI (Or.inr rfl))
  -- the interior of `e₀` lies in `I`, away from the outer face
  obtain ⟨w₀, hw₀, hw₀v⟩ := hend e₀ he₀B
  obtain ⟨y, hy⟩ := PolygonalArc.Blocks.inner_nonempty (D.arc e₀)
  have hyI := hpiece e₀ he₀B w₀ hw₀ hw₀v _ (Or.inr rfl) (hall w₀ (B.mem_verts_of_mem_edge he₀B hw₀) hw₀v)
    (Or.inl hy)
  exact Set.disjoint_left.1 hOI (frontier_subset_closure (he₀ hy.1)) hyI

end SimpleGraph.PlaneDrawing.Blocks
