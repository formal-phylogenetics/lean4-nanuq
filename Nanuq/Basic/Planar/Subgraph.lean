module

public import Nanuq.Basic.Planar.PlaneGraph

/-!
# Point sets of subgraphs of a plane graph

The point set `D.subgraphPoints K` of a subgraph `K` of a plane graph: the points of its vertices and the arcs of its
edges. A vertex or an edge lies in it iff it belongs to `K`, so that the boundary of a set whose frontier is the point
set of a subgraph is that subgraph; two subgraphs meet only in the points of their common vertices and edges; an edge
off `K` meets the point set of `K` only in its ends. In a region of the complement of the point set of `K`, an edge from
a vertex in the region to a vertex off `K` is drawn in the region, so a walk leaves the region only along an edge to a
vertex of `K`; a bounded region misses the frontier of the drawing; a region holding no vertex, when `K` has no chord,
is a face.

## Main results

* `SimpleGraph.PlaneDrawing.pos_mem_subgraphPoints_iff`, `SimpleGraph.PlaneDrawing.carrier_subset_subgraphPoints_iff`,
  `SimpleGraph.PlaneDrawing.boundary_eq_of_frontier_eq`: vertices and edges in the point set of a subgraph.
* `SimpleGraph.PlaneDrawing.isClosed_subgraphPoints`, `SimpleGraph.PlaneDrawing.regions_cycle`: the point set is
  closed, and that of a cycle is a polygon, with two regions (Diestel, Theorem 4.1.1).
* `SimpleGraph.PlaneDrawing.disjoint_inner_subgraphPoints`,
  `SimpleGraph.PlaneDrawing.disjoint_carrier_subgraphPoints`: edges off a subgraph.
* `SimpleGraph.PlaneDrawing.pos_mem_or_exists_adj_of_walk`: a walk from a vertex in a region of the complement of the
  point set of `K` ends in the region or leaves it along an edge to a vertex of `K`.
* `SimpleGraph.PlaneDrawing.mem_faces_of_mem_regions`: a region of the complement of the point set of a subgraph
  without chords, holding no vertex, is a face.
-/

@[expose] public noncomputable section

open Set Bornology Topology

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing)

/-- A point of an arc of an edge outside its interior is the point of an end of the edge. -/
theorem exists_pos_eq_of_notMem_inner {e : Sym2 V} (he : e ∈ G.edgeSet) {z : ℂ} (hz : z ∈ (D.arc e).carrier)
    (hzi : z ∉ (D.arc e).inner) : ∃ v ∈ e, D.pos v = z := by
  have h1 : z ∈ ({(D.arc e).start, (D.arc e).finish} : Set ℂ) := by
    by_contra h2
    exact hzi ⟨hz, h2⟩
  have h2 : z ∈ e.map D.pos := by
    rw [D.map_eq e he, Sym2.mem_iff]
    simpa using h1
  exact Sym2.mem_map.1 h2

/-- The point of a vertex lies on the arc of an edge iff the vertex is an end of the edge. -/
theorem pos_mem_carrier_iff {e : Sym2 V} (he : e ∈ G.edgeSet) {v : V} :
    D.pos v ∈ (D.arc e).carrier ↔ v ∈ e := by
  refine ⟨fun h => ?_, D.pos_mem_carrier he⟩
  obtain ⟨w, hw, hwv⟩ := exists_pos_eq_of_notMem_inner D he h (D.pos_notMem_inner e he v)
  rwa [← D.pos_injective hwv]

/-- Two subgraphs meet only in the points of their common vertices and the arcs of their common edges. -/
theorem subgraphPoints_inter_subset (K₁ K₂ : G.Subgraph) :
    D.subgraphPoints K₁ ∩ D.subgraphPoints K₂ ⊆
      D.pos '' (K₁.verts ∩ K₂.verts) ∪ ⋃ e ∈ K₁.edgeSet ∩ K₂.edgeSet, (D.arc e).carrier := by
  have hpos : ∀ (K : G.Subgraph) (v : V) (e : Sym2 V), e ∈ K.edgeSet → D.pos v ∈ (D.arc e).carrier →
      v ∈ K.verts := fun K v e he h =>
    K.mem_verts_of_mem_edge he ((pos_mem_carrier_iff D (K.edgeSet_subset he)).1 h)
  rintro z ⟨h₁ | h₁, h₂ | h₂⟩
  · obtain ⟨v, hv, rfl⟩ := h₁
    obtain ⟨w, hw, hwv⟩ := h₂
    rw [D.pos_injective hwv] at hw
    exact Or.inl ⟨v, ⟨hv, hw⟩, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := h₁
    simp only [mem_iUnion] at h₂
    obtain ⟨e, he, hz⟩ := h₂
    exact Or.inl ⟨v, ⟨hv, hpos K₂ v e he hz⟩, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := h₂
    simp only [mem_iUnion] at h₁
    obtain ⟨e, he, hz⟩ := h₁
    exact Or.inl ⟨w, ⟨hpos K₁ w e he hz, hw⟩, rfl⟩
  · simp only [mem_iUnion] at h₁ h₂
    obtain ⟨e, he, hz⟩ := h₁
    obtain ⟨e', he', hz'⟩ := h₂
    by_cases hee : e = e'
    · subst hee
      exact Or.inr (mem_biUnion ⟨he, he'⟩ hz)
    have hzi : z ∉ (D.arc e).inner := fun hi =>
      Set.disjoint_left.1 (D.disjoint_inner e (K₁.edgeSet_subset he) e' (K₂.edgeSet_subset he') hee) hi hz'
    obtain ⟨v, hv, rfl⟩ := exists_pos_eq_of_notMem_inner D (K₁.edgeSet_subset he) hz hzi
    exact Or.inl ⟨v, ⟨K₁.mem_verts_of_mem_edge he hv, hpos K₂ v e' he' hz'⟩, rfl⟩

/-- The point of a vertex lies in the point set of a subgraph iff the vertex belongs to it. -/
theorem pos_mem_subgraphPoints_iff (K : G.Subgraph) {v : V} : D.pos v ∈ D.subgraphPoints K ↔ v ∈ K.verts := by
  refine ⟨fun h => ?_, fun h => Or.inl ⟨v, h, rfl⟩⟩
  rcases h with ⟨w, hw, hwv⟩ | h
  · rwa [← D.pos_injective hwv]
  · simp only [mem_iUnion] at h
    obtain ⟨e, he, hz⟩ := h
    exact K.mem_verts_of_mem_edge he ((pos_mem_carrier_iff D (K.edgeSet_subset he)).1 hz)

/-- The arc of an edge lies in the point set of a subgraph iff the edge belongs to it. -/
theorem carrier_subset_subgraphPoints_iff (K : G.Subgraph) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (D.arc e).carrier ⊆ D.subgraphPoints K ↔ e ∈ K.edgeSet := by
  refine ⟨fun h => ?_, fun h => fun z hz => Or.inr (mem_biUnion h hz)⟩
  obtain ⟨z, hz⟩ := (D.arc e).inner_nonempty
  rcases h hz.1 with ⟨w, -, rfl⟩ | h'
  · exact absurd hz (D.pos_notMem_inner e he w)
  · simp only [mem_iUnion] at h'
    obtain ⟨e', he', hz'⟩ := h'
    by_contra hne
    have hee : e ≠ e' := fun h => hne (h ▸ he')
    exact Set.disjoint_left.1 (D.disjoint_inner e he e' (K.edgeSet_subset he') hee) hz hz'

/-- The boundary of a set whose frontier is the point set of a subgraph is that subgraph. -/
theorem boundary_eq_of_frontier_eq {S : Set ℂ} {K : G.Subgraph} (h : frontier S = D.subgraphPoints K) :
    D.boundary S = K := by
  ext u v
  · show D.pos u ∈ frontier S ↔ u ∈ K.verts
    rw [h, pos_mem_subgraphPoints_iff]
  · show G.Adj u v ∧ (D.arc s(u, v)).carrier ⊆ frontier S ↔ K.Adj u v
    rw [h]
    constructor
    · rintro ⟨hadj, hsub⟩
      exact (carrier_subset_subgraphPoints_iff D K (G.mem_edgeSet.2 hadj)).1 hsub
    · intro hK
      exact ⟨K.adj_sub hK, (carrier_subset_subgraphPoints_iff D K (G.mem_edgeSet.2 (K.adj_sub hK))).2 hK⟩

/-- The point set of a union of subgraphs is the union of their point sets. -/
theorem subgraphPoints_sup (K₁ K₂ : G.Subgraph) :
    D.subgraphPoints (K₁ ⊔ K₂) = D.subgraphPoints K₁ ∪ D.subgraphPoints K₂ := by
  simp only [PlaneDrawing.subgraphPoints, Subgraph.verts_sup, image_union, Subgraph.edgeSet_sup, biUnion_union]
  ext z
  simp only [mem_union]
  tauto

/-- A larger subgraph has a larger point set. -/
theorem subgraphPoints_mono {K₁ K₂ : G.Subgraph} (h : K₁ ≤ K₂) : D.subgraphPoints K₁ ⊆ D.subgraphPoints K₂ := by
  rintro z (⟨v, hv, rfl⟩ | hz)
  · exact Or.inl ⟨v, h.1 hv, rfl⟩
  · simp only [mem_iUnion] at hz
    obtain ⟨e, he, hz⟩ := hz
    exact Or.inr (mem_biUnion (Subgraph.edgeSet_mono h he) hz)

/-- The point set of the whole graph is the point set of the drawing. -/
theorem subgraphPoints_top : D.subgraphPoints ⊤ = D.points := by
  simp [PlaneDrawing.subgraphPoints, PlaneDrawing.points, Subgraph.edgeSet_top]

/-- The point set of a subgraph lies in the point set of the drawing. -/
theorem subgraphPoints_subset_points (K : G.Subgraph) : D.subgraphPoints K ⊆ D.points :=
  subgraphPoints_top D ▸ subgraphPoints_mono D le_top

/-- The arc of an edge not in `K` meets the point set of `K` only in the points of its ends in `K`. -/
theorem carrier_inter_subgraphPoints_subset (K : G.Subgraph) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (heK : e ∉ K.edgeSet) : (D.arc e).carrier ∩ D.subgraphPoints K ⊆ D.pos '' {w | w ∈ e ∧ w ∈ K.verts} := by
  rintro z ⟨hz, hzK⟩
  rcases hzK with ⟨w, hw, rfl⟩ | hzK
  · exact ⟨w, ⟨(pos_mem_carrier_iff D he).1 hz, hw⟩, rfl⟩
  · simp only [mem_iUnion] at hzK
    obtain ⟨e', he', hz'⟩ := hzK
    have hne : e ≠ e' := fun h => heK (h ▸ he')
    have hzi : z ∉ (D.arc e).inner := fun hi =>
      Set.disjoint_left.1 (D.disjoint_inner e he e' (K.edgeSet_subset he') hne) hi hz'
    obtain ⟨w, hw, rfl⟩ := exists_pos_eq_of_notMem_inner D he hz hzi
    exact ⟨w, ⟨hw, K.mem_verts_of_mem_edge he' ((pos_mem_carrier_iff D (K.edgeSet_subset he')).1 hz')⟩, rfl⟩

/-- A vertex of a walk with an edge lies on one of its edges
(`SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil`). -/
theorem Blocks.exists_mem_edges_of_mem_support {u v w : V} (p : G.Walk u v) (hp : ¬ p.Nil)
    (hw : w ∈ p.support) : ∃ e ∈ p.edges, w ∈ e :=
  (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp).1 hw

/-- The point set of a walk with an edge is the union of the arcs of its edges. -/
theorem subgraphPoints_toSubgraph_eq {u v : V} (p : G.Walk u v) (hp : ¬ p.Nil) :
    D.subgraphPoints p.toSubgraph = ⋃ e ∈ p.edgeSet, (D.arc e).carrier := by
  refine Subset.antisymm ?_ ?_
  · rintro z (⟨w, hw, rfl⟩ | hz)
    · rw [Walk.mem_verts_toSubgraph] at hw
      obtain ⟨e, he, hwe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp).1 hw
      exact mem_biUnion (by exact he) (D.pos_mem_carrier (p.edges_subset_edgeSet he) hwe)
    · simp only [mem_iUnion] at hz
      obtain ⟨e, he, hz⟩ := hz
      exact mem_biUnion (by rwa [Walk.edgeSet_toSubgraph] at he) hz
  · intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨e, he, hz⟩ := hz
    exact Or.inr (mem_biUnion (by rwa [Walk.edgeSet_toSubgraph]) hz)

/-- **Theorem 4.1.1** (Diestel), for a cycle of a plane graph: the complement of its point set has two regions, one
bounded and one unbounded, each with the whole cycle as its frontier. -/
theorem regions_cycle [Finite V] {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ I O : Set ℂ, (D.subgraphPoints c.toSubgraph)ᶜ.regions = {I, O} ∧ IsBounded I ∧ ¬ IsBounded O ∧
      frontier I = D.subgraphPoints c.toSubgraph ∧ frontier O = D.subgraphPoints c.toSubgraph := by
  obtain ⟨n, P, hP, hPc⟩ := D.exists_isSimple_cycle hc
  rw [← hPc]
  exact hP.regions_compl

/-! ### Edges off a subgraph and regions of its complement -/

variable {D}

/-- The interior of an edge off a subgraph misses the point set of the subgraph. -/
theorem disjoint_inner_subgraphPoints (K : G.Subgraph) {e : Sym2 V} (he : e ∈ G.edgeSet) (heK : e ∉ K.edgeSet) :
    Disjoint (D.arc e).inner (D.subgraphPoints K) := by
  rw [Set.disjoint_left]
  rintro y hy (⟨v, -, rfl⟩ | hy')
  · exact D.pos_notMem_inner e he v hy
  · obtain ⟨e', he', hy'⟩ := mem_iUnion₂.1 hy'
    exact (D.disjoint_inner e he e' (K.edgeSet_subset he') (fun h => heK (h ▸ he'))).le_bot ⟨hy, hy'⟩

/-- The arc of an edge with no end in a subgraph misses the point set of the subgraph. -/
theorem disjoint_carrier_subgraphPoints (K : G.Subgraph) {u v : V} (huv : G.Adj u v) (hu : u ∉ K.verts)
    (hv : v ∉ K.verts) : Disjoint (D.arc s(u, v)).carrier (D.subgraphPoints K) := by
  rw [Set.disjoint_left]
  intro y hy hyK
  by_cases hi : y ∈ (D.arc s(u, v)).inner
  · exact (disjoint_inner_subgraphPoints K huv fun h => hu (K.mem_verts_of_mem_edge h (Sym2.mem_mk_left u v))).le_bot
      ⟨hi, hyK⟩
  · obtain ⟨w, hw, rfl⟩ := D.exists_pos_eq_of_notMem_inner huv hy hi
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact hu ((D.pos_mem_subgraphPoints_iff K).1 hyK)
    · exact hv ((D.pos_mem_subgraphPoints_iff K).1 hyK)

variable {K : G.Subgraph} {R : Set ℂ}

/-- An edge from a vertex in a region of the complement of the point set of a subgraph to a vertex off the subgraph is
drawn in the region. -/
theorem pos_mem_of_adj_of_mem_regions (hR : R ∈ (D.subgraphPoints K)ᶜ.regions) {u v : V} (huv : G.Adj u v)
    (hu : D.pos u ∈ R) (hv : v ∉ K.verts) : D.pos v ∈ R := by
  have hu' : u ∉ K.verts := fun h => Set.subset_of_mem_regions hR hu ((D.pos_mem_subgraphPoints_iff K).2 h)
  have hsub := (D.arc s(u, v)).isPathConnected_carrier.isConnected.isPreconnected.subset_of_mem_regions hR
    (Set.disjoint_left.1 (disjoint_carrier_subgraphPoints K huv hu' hv))
    ⟨D.pos u, D.pos_mem_carrier (G.mem_edgeSet.2 huv) (Sym2.mem_mk_left u v), hu⟩
  exact hsub (D.pos_mem_carrier (G.mem_edgeSet.2 huv) (Sym2.mem_mk_right u v))

/-- A walk of a subgraph `H` of `G` from a vertex in a region of the complement of the point set of a subgraph `K`
either ends in the region or leaves it along an edge of `H` to a vertex of `K`. -/
theorem pos_mem_or_exists_adj_of_walk (hR : R ∈ (D.subgraphPoints K)ᶜ.regions) {H : SimpleGraph V} (hH : H ≤ G)
    {u v : V} (p : H.Walk u v) (hu : D.pos u ∈ R) :
    D.pos v ∈ R ∨ ∃ z q, D.pos z ∈ R ∧ q ∈ K.verts ∧ H.Adj z q ∧ H.Reachable u z := by
  induction p with
  | nil => exact Or.inl hu
  | @cons u w v hadj p ih =>
    by_cases hw : w ∈ K.verts
    · exact Or.inr ⟨u, w, hu, hw, hadj, Reachable.refl _⟩
    · rcases ih (pos_mem_of_adj_of_mem_regions hR (hH hadj) hu hw) with h | ⟨z, q, hz, hq, hzq, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, q, hz, hq, hzq, hadj.reachable.trans hr⟩

variable [Finite V]

variable (D) in
/-- The point set of a subgraph is compact: finitely many points and arcs. -/
private theorem isCompact_subgraphPoints (K : G.Subgraph) : IsCompact (D.subgraphPoints K) := by
  refine (Set.toFinite _).isCompact.union ?_
  exact (Set.toFinite K.edgeSet).isCompact_biUnion fun e _ => (D.arc e).isCompact_carrier

variable (D) in
/-- The point set of a subgraph is closed. -/
theorem isClosed_subgraphPoints (K : G.Subgraph) : IsClosed (D.subgraphPoints K) :=
  (isCompact_subgraphPoints D K).isClosed

/-- A bounded region of the complement of the point set of a subgraph misses the frontier vertices. -/
theorem pos_notMem_of_mem_frontierVerts (hR : R ∈ (D.subgraphPoints K)ᶜ.regions) (hRb : IsBounded R) {v : V}
    (hv : v ∈ D.frontierVerts) : D.pos v ∉ R := by
  have hO := D.outerFace_mem_faces
  have hOC : D.outerFace ⊆ (D.subgraphPoints K)ᶜ := fun y hy hyC =>
    Set.subset_of_mem_regions hO hy (D.subgraphPoints_subset_points K hyC)
  have hdis : Disjoint D.outerFace R := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    exact D.not_isBounded_outerFace (hRb.subset ((Set.isPreconnected_of_mem_regions hO).subset_of_mem_regions hR
      hOC hne))
  have hcl := hdis.closure_left (Set.isOpen_of_mem_regions (D.isClosed_subgraphPoints K).isOpen_compl hR)
  exact fun h => Set.disjoint_left.1 hcl (frontier_subset_closure hv) h

/-- A region of the complement of the point set of a subgraph without chords (an edge of `G` between two vertices of
`K` is an edge of `K`), holding no vertex, is a face: no edge enters it, since an edge off `K` drawn in it would have
its ends in its closure, so on `K`, and be a chord. -/
theorem mem_faces_of_mem_regions (hR : R ∈ (D.subgraphPoints K)ᶜ.regions) (hv : ∀ v, D.pos v ∉ R)
    (hchord : ∀ u v, u ∈ K.verts → v ∈ K.verts → G.Adj u v → s(u, v) ∈ K.edgeSet) : R ∈ D.faces := by
  set C := D.subgraphPoints K
  have hCc := D.isClosed_subgraphPoints K
  have hRC : R ⊆ Cᶜ := Set.subset_of_mem_regions hR
  -- no point of the drawing lies in `R`
  have hRP : R ⊆ D.pointsᶜ := by
    rintro y hyR (⟨v, rfl⟩ | hy)
    · exact hv v hyR
    obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
    induction e using Sym2.ind with
    | h u w =>
    by_cases hec : s(u, w) ∈ K.edgeSet
    · exact hRC hyR ((D.carrier_subset_subgraphPoints_iff K he).2 hec hy)
    by_cases hi : y ∈ (D.arc s(u, w)).inner
    · have hsub := (D.arc s(u, w)).isPreconnected_inner.subset_of_mem_regions hR
        (Set.disjoint_left.1 (disjoint_inner_subgraphPoints K he hec)) ⟨y, hi, hyR⟩
      have hcl : (D.arc s(u, w)).carrier ⊆ closure R :=
        (D.arc s(u, w)).carrier_subset_closure_inner.trans (closure_mono hsub)
      have hend : ∀ x ∈ s(u, w), x ∈ K.verts := by
        intro x hx
        have hxc := hcl (D.pos_mem_carrier he hx)
        by_contra hxs
        have hxC : D.pos x ∉ C := fun h => hxs ((D.pos_mem_subgraphPoints_iff K).1 h)
        exact hv x (Set.closure_inter_subset_of_mem_regions hCc.isOpen_compl hR ⟨hxc, hxC⟩)
      exact hec (hchord u w (hend u (Sym2.mem_mk_left u w)) (hend w (Sym2.mem_mk_right u w)) he)
    · obtain ⟨x, -, rfl⟩ := D.exists_pos_eq_of_notMem_inner he hy hi
      exact hv x hyR
  obtain ⟨y, hy⟩ := Set.nonempty_of_mem_regions hR
  have hF : connectedComponentIn D.pointsᶜ y ∈ D.faces := Set.connectedComponentIn_mem_regions (hRP hy)
  have h1 : R ⊆ connectedComponentIn D.pointsᶜ y :=
    (Set.isPreconnected_of_mem_regions hR).subset_connectedComponentIn hy hRP
  have h2 : connectedComponentIn D.pointsᶜ y ⊆ R := by
    refine isPreconnected_connectedComponentIn.subset_of_mem_regions hR ?_
      ⟨y, mem_connectedComponentIn (hRP hy), hy⟩
    intro z hz hzC
    exact connectedComponentIn_subset _ _ hz (D.subgraphPoints_subset_points K hzC)
  rw [h1.antisymm h2]
  exact hF

end SimpleGraph.PlaneDrawing
