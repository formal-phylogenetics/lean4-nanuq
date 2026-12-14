module

public import Nanuq.Basic.Planar.PlaneGraph

/-!
# Point sets of subgraphs of a plane graph

Facts on the point sets of subgraphs of a plane graph that the proofs of `Nanuq/Basic/Planar/Blocks.lean` use: the
interior of an arc is connected and has the whole arc in its closure; two subgraphs meet only in the points of their
common vertices and edges; a vertex or an edge lies in the point set of a subgraph iff it belongs to the subgraph, so
that the boundary of a set whose frontier is the point set of a subgraph is that subgraph; regions of complements of
closed sets; and the two regions of a cycle, by the Jordan curve theorem.
-/

@[expose] public noncomputable section

open Set Bornology Topology
open scoped Classical

namespace PolygonalArc.Blocks

/-- A polygonal arc is the image of `[0, 1]` under a continuous map from `ℝ` that takes `0` to its start and `1` to
its finish, and its interior is the image of `(0, 1)`. -/
theorem exists_param (γ : PolygonalArc) :
    ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = γ.start ∧ g 1 = γ.finish ∧ γ.carrier = g '' Icc 0 1 ∧
      γ.inner = g '' Ioo 0 1 := by
  obtain ⟨-, h, h0, h1⟩ := γ.isPolygonalArc
  set g : ℝ → ℂ := fun t => (h (projIcc 0 1 zero_le_one t) : ℂ)
  have hg : Continuous g := continuous_subtypeVal.comp (h.continuous.comp continuous_projIcc)
  have hg0 : g 0 = γ.start := by
    simp only [g, projIcc_left]
    exact h0
  have hg1 : g 1 = γ.finish := by
    simp only [g, projIcc_right]
    exact h1
  have hcar : γ.carrier = g '' Icc 0 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht⟩ := h.surjective ⟨z, hz⟩
      refine ⟨t, t.2, ?_⟩
      simp only [g, projIcc_val, ht]
    · rintro ⟨t, -, rfl⟩
      exact (h _).2
  refine ⟨g, hg, hg0, hg1, hcar, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨t, ht⟩ := h.surjective ⟨z, hz⟩
    have hz0 : (t : ℝ) ≠ 0 := by
      intro h'
      apply hz'
      left
      have : t = 0 := Subtype.ext h'
      rw [← h0, ← this, ht]
    have hz1 : (t : ℝ) ≠ 1 := by
      intro h'
      apply hz'
      right
      have : t = 1 := Subtype.ext h'
      rw [← h1, ← this, ht]
      rfl
    refine ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm hz0), lt_of_le_of_ne t.2.2 hz1⟩, ?_⟩
    simp only [g, projIcc_val, ht]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(h _).2, ?_⟩
    have hp : ∀ s : unitInterval, (h (projIcc 0 1 zero_le_one t) : ℂ) = h s → (t : ℝ) = s := by
      intro s hs
      have := h.injective (Subtype.ext hs)
      rw [← this, projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    rintro (hs | hs)
    · rw [← h0] at hs
      exact ht.1.ne' (hp 0 hs)
    · rw [← h1] at hs
      exact ht.2.ne (hp 1 hs)

/-- The interior of an arc is not empty. -/
theorem inner_nonempty (γ : PolygonalArc) : γ.inner.Nonempty := by
  obtain ⟨g, -, -, -, -, hi⟩ := exists_param γ
  rw [hi]
  exact ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The interior of an arc is connected. -/
theorem isPreconnected_inner (γ : PolygonalArc) : IsPreconnected γ.inner := by
  obtain ⟨g, hg, -, -, -, hi⟩ := exists_param γ
  rw [hi]
  exact isPreconnected_Ioo.image g hg.continuousOn

/-- The interior of an arc is dense in it. -/
theorem carrier_subset_closure_inner (γ : PolygonalArc) : γ.carrier ⊆ closure γ.inner := by
  obtain ⟨g, hg, -, -, hc, hi⟩ := exists_param γ
  rw [hc, hi, ← closure_Ioo zero_ne_one]
  exact image_closure_subset_closure_image hg

end PolygonalArc.Blocks

namespace SimpleGraph.PlaneDrawing.Blocks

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
  obtain ⟨z, hz⟩ := PolygonalArc.Blocks.inner_nonempty (D.arc e)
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

/-- A vertex of a walk with an edge lies on one of its edges. -/
theorem exists_mem_edges_of_mem_support {u v w : V} (p : G.Walk u v) (hp : ¬ p.Nil) (hw : w ∈ p.support) :
    ∃ e ∈ p.edges, w ∈ e := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hp
  | @cons a b c h q ih =>
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨s(w, b), by simp, Sym2.mem_mk_left _ _⟩
    · by_cases hq : q.Nil
      · have hwb : w = b := by
          cases q with
          | nil => simpa using hw
          | cons _ _ => exact absurd hq (by simp)
        exact ⟨s(a, b), by simp, hwb ▸ Sym2.mem_mk_right _ _⟩
      · obtain ⟨e, he, hwe⟩ := ih hq hw
        exact ⟨e, by simp [he], hwe⟩

/-- The point set of a walk with an edge is the union of the arcs of its edges. -/
theorem subgraphPoints_toSubgraph_eq {u v : V} (p : G.Walk u v) (hp : ¬ p.Nil) :
    D.subgraphPoints p.toSubgraph = ⋃ e ∈ p.edgeSet, (D.arc e).carrier := by
  refine Subset.antisymm ?_ ?_
  · rintro z (⟨w, hw, rfl⟩ | hz)
    · rw [Walk.mem_verts_toSubgraph] at hw
      obtain ⟨e, he, hwe⟩ := exists_mem_edges_of_mem_support p hp hw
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

variable [Finite V]

/-- The point set of a subgraph is compact: finitely many points and arcs. -/
theorem isCompact_subgraphPoints (K : G.Subgraph) : IsCompact (D.subgraphPoints K) := by
  refine (Set.toFinite _).isCompact.union ?_
  exact (Set.toFinite K.edgeSet).isCompact_biUnion fun e _ => (D.arc e).isCompact_carrier

/-- The point set of a subgraph is closed. -/
theorem isClosed_subgraphPoints (K : G.Subgraph) : IsClosed (D.subgraphPoints K) :=
  (isCompact_subgraphPoints D K).isClosed

end SimpleGraph.PlaneDrawing.Blocks

namespace Set.Blocks

/-- A region of the complement of a closed set is open. -/
theorem isOpen_of_mem_regions {Y R : Set ℂ} (hY : IsClosed Y) (hR : R ∈ Yᶜ.regions) : IsOpen R := by
  obtain ⟨x, -, rfl⟩ := hR
  exact hY.isOpen_compl.connectedComponentIn

/-- A region is connected. -/
theorem isConnected_of_mem_regions {Y R : Set ℂ} (hR : R ∈ Yᶜ.regions) : IsConnected R := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact isConnected_connectedComponentIn_iff.2 hx

/-- A region of the complement of `Y` misses `Y`. -/
theorem subset_compl_of_mem_regions {Y R : Set ℂ} (hR : R ∈ Yᶜ.regions) : R ⊆ Yᶜ := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_subset _ _

/-- The frontier of a region of the complement of a closed set `Y` lies in `Y`. -/
theorem frontier_subset_of_mem_regions {Y R : Set ℂ} (hY : IsClosed Y) (hR : R ∈ Yᶜ.regions) :
    frontier R ⊆ Y := by
  obtain ⟨x, -, rfl⟩ := hR
  intro z hz
  by_contra hzY
  have hU := hY.isOpen_compl
  have hRo : IsOpen (connectedComponentIn Yᶜ x) := hU.connectedComponentIn
  have hnhds : connectedComponentIn Yᶜ z ∈ 𝓝 z := hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzY)
  obtain ⟨w, hwz, hwx⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hz) _ hnhds
  have : connectedComponentIn Yᶜ x = connectedComponentIn Yᶜ z :=
    (connectedComponentIn_eq hwx).trans (connectedComponentIn_eq hwz).symm
  rw [hRo.frontier_eq] at hz
  exact hz.2 (this ▸ mem_connectedComponentIn hzY)

/-- Two regions with a common point are equal. -/
theorem eq_of_mem_regions {Y R R' : Set ℂ} (hR : R ∈ Yᶜ.regions) (hR' : R' ∈ Yᶜ.regions) {z : ℂ} (hz : z ∈ R)
    (hz' : z ∈ R') : R = R' := by
  obtain ⟨x, -, rfl⟩ := hR
  obtain ⟨x', -, rfl⟩ := hR'
  exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

/-- A nonempty preconnected set missing `Y` lies in a region of the complement of `Y`. -/
theorem exists_mem_regions_superset {Y S : Set ℂ} (hS : IsPreconnected S) (hne : S.Nonempty) (hSY : S ⊆ Yᶜ) :
    ∃ R ∈ Yᶜ.regions, S ⊆ R := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨_, ⟨x, hSY hx, rfl⟩, hS.subset_connectedComponentIn hx hSY⟩

/-- A nonempty connected open set that misses a closed set `Y` and has its frontier in `Y` is a region of the
complement of `Y`. -/
theorem mem_regions_of_frontier_subset {Y F : Set ℂ} (hFo : IsOpen F) (hFc : IsConnected F) (hFY : F ⊆ Yᶜ)
    (hfr : frontier F ⊆ Y) : F ∈ Yᶜ.regions := by
  obtain ⟨x, hx⟩ := hFc.nonempty
  refine ⟨x, hFY hx, Subset.antisymm ?_ (hFc.isPreconnected.subset_connectedComponentIn hx hFY)⟩
  refine (isPreconnected_connectedComponentIn).subset_of_closure_inter_subset hFo
    ⟨x, mem_connectedComponentIn (hFY hx), hx⟩ ?_
  rintro z ⟨hz, hzR⟩
  rw [closure_eq_self_union_frontier] at hz
  rcases hz with hz | hz
  · exact hz
  · exact absurd (hfr hz) (connectedComponentIn_subset _ _ hzR)

/-- A preconnected set missing `Y` that meets a region of the complement of `Y` lies in it. -/
theorem subset_of_mem_regions {Y R S : Set ℂ} (hR : R ∈ Yᶜ.regions) (hS : IsPreconnected S) (hSY : S ⊆ Yᶜ)
    {x : ℂ} (hxS : x ∈ S) (hxR : x ∈ R) : S ⊆ R := by
  obtain ⟨y, -, rfl⟩ := hR
  rw [connectedComponentIn_eq hxR]
  exact hS.subset_connectedComponentIn hxS hSY

/-- A region of the complement of `Y` lies in a region of the complement of any `X ⊆ Y`. -/
theorem exists_mem_regions_superset_of_subset {X Y R : Set ℂ} (hXY : X ⊆ Y) (hR : R ∈ Yᶜ.regions) :
    ∃ R' ∈ Xᶜ.regions, R ⊆ R' :=
  exists_mem_regions_superset (isConnected_of_mem_regions hR).isPreconnected
    (isConnected_of_mem_regions hR).nonempty ((subset_compl_of_mem_regions hR).trans (compl_subset_compl.2 hXY))

end Set.Blocks
