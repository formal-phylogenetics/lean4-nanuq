module

public import Nanuq.Basic.Planar.Connectivity
public import Nanuq.Basic.Planar.Theta
public import Nanuq.Basic.Planar.PlaneGraph.Local
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Plane graphs

Diestel, *Graph Theory* (GTM 173), Section 4.2. A plane graph has finitely many vertices, which are points of the
plane, and finitely many edges, each an arc between two vertices, different edges having different sets of ends; the
interior of an edge contains no vertex and no point of another edge. The faces are the regions of the complement of
the point set of the graph; exactly one face is unbounded, the outer face. The frontier of a face is the point set of a
subgraph, its boundary.

Here a plane graph is a finite `SimpleGraph V` with a polygonal drawing.

## Main definitions

* `SimpleGraph.PlaneDrawing`: a polygonal drawing; `points`, the point set of the drawing, `subgraphPoints`, that of a
  subgraph; `faces`; `outerFace`, the unbounded face; `boundary F`, the subgraph `G[F]` of the vertices and edges on
  the frontier of `F`.
* `frontierEdges`, `frontierVerts`: the edges and vertices on the frontier of the outer face, NANUQ's frontier.
* `comap`, `restrict`, `mono`, `map`: the drawings of a subgraph given by an injective homomorphism, of a subgraph, of
  a spanning subgraph, and the drawing transported along an isomorphism; `subgraphOuterFace H`, the outer face of the
  drawing of `H`.

## Main results

* `outerFace_mem_faces`, `not_isBounded_outerFace`, `eq_outerFace_of_not_isBounded`: exactly one face is unbounded.
* `faces_finite`: a plane graph has finitely many faces.
* `exists_face_mono_superset`, `mem_faces_mono`, `exists_face_comap_superset`, `mem_faces_comap`: **Lemma 4.2.1**,
  faces of a subgraph.
* `arc_subset_frontier_or_disjoint`, `exists_two_faces_of_mem_cycle`, `existsUnique_face_of_isBridge`:
  **Lemma 4.2.2**. The frontier of a face contains an edge or misses its interior; an edge on a cycle lies on the
  frontier of exactly two faces, which lie in distinct faces of the cycle; a bridge lies on the frontier of exactly one
  face.
* `subgraphPoints_boundary`: **Corollary 4.2.3**, the frontier of a face is the point set of its boundary.
* `faces_eq_of_isAcyclic`: **Lemma 4.2.4**, a plane forest has exactly one face.
* `euler`: **Theorem 4.2.9**, Euler's formula `n - m + ℓ = 2` for a connected plane graph.
* `exists_isSimple_cycle`: the point set of a cycle is a polygon.
* `points_map`, `faces_map`, `outerFace_map`, `frontierEdges_map`, `frontierVerts_map`: transport along an
  isomorphism keeps the faces and moves the frontier.

That the boundary of every face of a connected plane graph is connected is
`SimpleGraph.PlaneDrawing.boundary_connected`, in `Nanuq/Basic/Planar/Bridge.lean`.

## Implementation notes

At a point `x` of the interior of an edge, a small disc minus the edge falls into two connected sides, each having the
points of the edge in the disc in its closure (`Nanuq/Basic/Planar/PlaneGraph/Local.lean`). A face with `x` on its
frontier contains a side. This gives Lemma 4.2.2: the faces with the edge on their frontier are the faces of the two
sides; for an edge on a cycle these lie in distinct faces of the cycle, by the Jordan curve theorem, and for a bridge
in one face, by Lemma 4.1.3.
-/

@[expose] public noncomputable section

open Set Bornology Metric

/-! ### Regions of the complement of a closed set -/

namespace PlaneGraphAux

variable {X Y R R' : Set ℂ}

/-- A region of the complement of a closed set of the plane is open. -/
theorem isOpen_of_mem_regions (hX : IsClosed X) (hR : R ∈ Xᶜ.regions) : IsOpen R := by
  obtain ⟨x, -, rfl⟩ := hR
  exact hX.isOpen_compl.connectedComponentIn

/-- A region of the complement of `X` misses `X`. -/
theorem subset_compl_of_mem_regions (hR : R ∈ Xᶜ.regions) : R ⊆ Xᶜ := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_subset _ _

/-- A region is nonempty. -/
theorem nonempty_of_mem_regions (hR : R ∈ Xᶜ.regions) : R.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact ⟨x, mem_connectedComponentIn hx⟩

/-- A region is connected. -/
theorem isPreconnected_of_mem_regions (hR : R ∈ Xᶜ.regions) : IsPreconnected R := by
  obtain ⟨x, -, rfl⟩ := hR
  exact isPreconnected_connectedComponentIn

/-- A region is the connected component of each of its points. -/
theorem eq_connectedComponentIn_of_mem_regions (hR : R ∈ Xᶜ.regions) {y : ℂ} (hy : y ∈ R) :
    R = connectedComponentIn Xᶜ y := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_eq hy

/-- The connected component of a point off `X` in the complement of `X` is a region. -/
theorem connectedComponentIn_mem_regions {y : ℂ} (hy : y ∉ X) : connectedComponentIn Xᶜ y ∈ Xᶜ.regions :=
  ⟨y, hy, rfl⟩

/-- Two regions that meet are equal. -/
theorem eq_of_mem_regions (hR : R ∈ Xᶜ.regions) (hR' : R' ∈ Xᶜ.regions) (h : (R ∩ R').Nonempty) : R = R' := by
  obtain ⟨y, hy, hy'⟩ := h
  rw [eq_connectedComponentIn_of_mem_regions hR hy, eq_connectedComponentIn_of_mem_regions hR' hy']

/-- A preconnected set off `X` that meets a region lies in it. -/
theorem subset_of_mem_regions {S : Set ℂ} (hR : R ∈ Xᶜ.regions) (hS : IsPreconnected S) (hSX : S ⊆ Xᶜ)
    (h : (S ∩ R).Nonempty) : S ⊆ R := by
  obtain ⟨y, hyS, hyR⟩ := h
  rw [eq_connectedComponentIn_of_mem_regions hR hyR]
  exact hS.subset_connectedComponentIn hyS hSX

/-- The frontier of a region of the complement of a closed set `X` lies in `X`. -/
theorem frontier_subset_of_mem_regions (hX : IsClosed X) (hR : R ∈ Xᶜ.regions) : frontier R ⊆ X := by
  intro y hy
  by_contra hyX
  have hU : IsOpen (connectedComponentIn Xᶜ y) := hX.isOpen_compl.connectedComponentIn
  have hyU : y ∈ connectedComponentIn Xᶜ y := mem_connectedComponentIn hyX
  obtain ⟨z, hzU, hzR⟩ := mem_closure_iff.1 (frontier_subset_closure hy) _ hU hyU
  have := eq_of_mem_regions hR (connectedComponentIn_mem_regions hyX) ⟨z, hzR, hzU⟩
  rw [this] at hy
  exact (hU.inter_frontier_eq).subset ⟨hyU, hy⟩

/-- The points off a closed set `X` in the closure of a region of its complement lie in the region. -/
theorem closure_inter_compl_subset (hX : IsClosed X) (hR : R ∈ Xᶜ.regions) : closure R ∩ Xᶜ ⊆ R := by
  rintro y ⟨hy, hyX⟩
  by_contra hyR
  exact hyX (frontier_subset_of_mem_regions hX hR ⟨hy, by rwa [(isOpen_of_mem_regions hX hR).interior_eq]⟩)

/-- A point of the frontier of a region `R` lies in the closure of `R` and not in `R`. -/
theorem mem_frontier_of_mem_regions (hX : IsClosed X) (hR : R ∈ Xᶜ.regions) {y : ℂ} (hy : y ∈ closure R)
    (hyR : y ∉ R) : y ∈ frontier R :=
  ⟨hy, by rwa [(isOpen_of_mem_regions hX hR).interior_eq]⟩

/-- **Lemma 4.2.1 (i)**, for point sets: for `X ⊆ Y`, a region of `ℂ \ Y` lies in a region of `ℂ \ X`. -/
theorem exists_mem_regions_superset (hXY : X ⊆ Y) (hR : R ∈ Yᶜ.regions) : ∃ R' ∈ Xᶜ.regions, R ⊆ R' := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact ⟨_, ⟨x, fun h => hx (hXY h), rfl⟩, connectedComponentIn_mono x (compl_subset_compl.2 hXY)⟩

/-- **Lemma 4.2.1 (ii)**, for point sets: for closed `X ⊆ Y`, a region of `ℂ \ Y` whose frontier lies in `X` is a
region of `ℂ \ X`. Diestel's argument: the region `R'` of `ℂ \ X` containing it is connected and misses its
frontier, so it lies in it. -/
theorem mem_regions_of_frontier_subset (hY : IsClosed Y) (hXY : X ⊆ Y) (hR : R ∈ Yᶜ.regions)
    (hfr : frontier R ⊆ X) : R ∈ Xᶜ.regions := by
  obtain ⟨R', hR', hRR'⟩ := exists_mem_regions_superset hXY hR
  suffices R' ⊆ R by rwa [hRR'.antisymm this]
  have hRo := isOpen_of_mem_regions hY hR
  have hsub : R' ⊆ R ∪ (closure R)ᶜ := by
    intro y hy
    by_cases hyR : y ∈ closure R
    · left
      by_contra h
      exact subset_compl_of_mem_regions hR' hy (hfr ⟨hyR, by rwa [hRo.interior_eq]⟩)
    · exact Or.inr hyR
  rcases (isPreconnected_of_mem_regions hR').subset_or_subset hRo isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.2 subset_closure) hsub with h | h
  · exact h
  · obtain ⟨z, hz⟩ := nonempty_of_mem_regions hR
    exact absurd (subset_closure hz) (h (hRR' hz))

end PlaneGraphAux

open PlaneGraphAux

namespace SimpleGraph

variable {V : Type*}

/-- A polygonal drawing of `G` in the plane, which makes `G` a plane graph of Diestel's Section 4.2: the vertices are
distinct points, the arc of an edge `uv` runs between the points of `u` and `v`, and the interior of an edge contains
no vertex and no point of another edge. Different edges have different ends since `G` is simple. The arcs of pairs that
are not edges play no role. -/
structure PlaneDrawing (G : SimpleGraph V) where
  /-- The point of each vertex. -/
  pos : V → ℂ
  pos_injective : Function.Injective pos
  /-- The arc of each edge. -/
  arc : Sym2 V → PolygonalArc
  /-- The arc of an edge runs between the points of its ends. -/
  map_eq : ∀ e ∈ G.edgeSet, e.map pos = s((arc e).start, (arc e).finish)
  /-- The interior of an edge contains no vertex. -/
  pos_notMem_inner : ∀ e ∈ G.edgeSet, ∀ v, pos v ∉ (arc e).inner
  /-- The interior of an edge contains no point of another edge. -/
  disjoint_inner : ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' → Disjoint (arc e).inner (arc e').carrier

namespace PlaneDrawing

variable {G : SimpleGraph V} (D : G.PlaneDrawing)

/-- The point set of the drawing: the points of the vertices and the arcs of the edges. -/
def points : Set ℂ := range D.pos ∪ ⋃ e ∈ G.edgeSet, (D.arc e).carrier

/-- The point set of a subgraph: the points of its vertices and the arcs of its edges. -/
def subgraphPoints (H : G.Subgraph) : Set ℂ := D.pos '' H.verts ∪ ⋃ e ∈ H.edgeSet, (D.arc e).carrier

/-- The faces: the regions of the complement of the drawing. -/
def faces : Set (Set ℂ) := D.pointsᶜ.regions

/-- The outer face: the unbounded face (`outerFace_mem_faces`, `eq_outerFace_of_not_isBounded`). -/
def outerFace : Set ℂ := {x | x ∉ D.points ∧ ¬ IsBounded (connectedComponentIn D.pointsᶜ x)}

/-- The point of an end of an edge lies on its arc. -/
theorem pos_mem_carrier {e : Sym2 V} (he : e ∈ G.edgeSet) {v : V} (hv : v ∈ e) : D.pos v ∈ (D.arc e).carrier := by
  have hm : D.pos v ∈ e.map D.pos := Sym2.mem_map.2 ⟨v, hv, rfl⟩
  rw [D.map_eq e he, Sym2.mem_iff] at hm
  rcases hm with h | h
  · rw [h]; exact (D.arc e).start_mem_carrier
  · rw [h]; exact (D.arc e).finish_mem_carrier

/-- The boundary `G[F]` of a set `F` (Diestel's, for a face `F`): the subgraph of the vertices whose points lie on
the frontier of `F` and the edges whose arcs lie in it. By Corollary 4.2.3 (`subgraphPoints_boundary`) its point set
is the frontier of `F`. -/
def boundary (F : Set ℂ) : G.Subgraph where
  verts := {v | D.pos v ∈ frontier F}
  Adj u v := G.Adj u v ∧ (D.arc s(u, v)).carrier ⊆ frontier F
  adj_sub h := h.1
  edge_vert {u v} h := h.2 (D.pos_mem_carrier (G.mem_edgeSet.2 h.1) (Sym2.mem_mk_left u v))
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩

/-- The drawing of a spanning subgraph `H ≤ G`: the same points and arcs. -/
def mono {H : SimpleGraph V} (h : H ≤ G) : H.PlaneDrawing where
  pos := D.pos
  pos_injective := D.pos_injective
  arc := D.arc
  map_eq e he := D.map_eq e (edgeSet_mono h he)
  pos_notMem_inner e he := D.pos_notMem_inner e (edgeSet_mono h he)
  disjoint_inner e he e' he' := D.disjoint_inner e (edgeSet_mono h he) e' (edgeSet_mono h he')

/-- The drawing of `H` given by an injective homomorphism `f : H →g G`: the points of the images of the vertices, and
the arcs of the images of the edges. -/
def comap {W : Type*} {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) : H.PlaneDrawing where
  pos := D.pos ∘ f
  pos_injective := D.pos_injective.comp hf
  arc e := D.arc (e.map f)
  map_eq e he := by
    rw [← Sym2.map_map]
    exact D.map_eq _ (f.map_mem_edgeSet he)
  pos_notMem_inner e he v := D.pos_notMem_inner _ (f.map_mem_edgeSet he) (f v)
  disjoint_inner e he e' he' hne :=
    D.disjoint_inner _ (f.map_mem_edgeSet he) _ (f.map_mem_edgeSet he') fun h => hne (Sym2.map.injective hf h)

/-- The drawing of a subgraph. -/
def restrict (H : G.Subgraph) : H.coe.PlaneDrawing := D.comap H.hom Subgraph.hom_injective

/-- The drawing transported along an isomorphism of graphs. -/
def map {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') : G'.PlaneDrawing :=
  D.comap e.symm.toHom e.symm.injective

/-- The frontier edges: the edges whose arcs lie in the frontier of the outer face, that is, the edges of the boundary
of the outer face in Diestel's sense (by Lemma 4.2.2 (i), an edge whose interior meets the frontier of a face lies in
it). This is the reading of NANUQ's frontier, "the subset of edges adjacent to the unbounded component of its
complement in the plane", and of the frontier of Dress and Huson, "the set of vertices and edges of G that are
incident to the unbounded face". -/
def frontierEdges : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ (D.arc e).carrier ⊆ frontier D.outerFace}

/-- The frontier vertices: the vertices whose points lie in the frontier of the outer face. -/
def frontierVerts : Set V := {v | D.pos v ∈ frontier D.outerFace}

/-- The outer face of the drawing of a subgraph, the unbounded region of the complement of its point set. -/
def subgraphOuterFace (H : G.Subgraph) : Set ℂ :=
  {x | x ∉ D.subgraphPoints H ∧ ¬ IsBounded (connectedComponentIn (D.subgraphPoints H)ᶜ x)}

/-! ### Edges and vertices of the drawing -/

/-- The arc of an edge lies in the drawing. -/
private theorem carrier_subset_points {e : Sym2 V} (he : e ∈ G.edgeSet) : (D.arc e).carrier ⊆ D.points :=
  fun _ hy => Or.inr (mem_biUnion he hy)

/-- The ends of the arc of an edge are the points of the ends of the edge. -/
private theorem mem_ends_iff {e : Sym2 V} (he : e ∈ G.edgeSet) {y : ℂ} :
    y ∈ ({(D.arc e).start, (D.arc e).finish} : Set ℂ) ↔ ∃ v ∈ e, D.pos v = y := by
  rw [← Sym2.mem_map, D.map_eq e he, Sym2.mem_iff]
  simp

/-- A vertex whose point lies on the arc of an edge is an end of the edge. -/
private theorem mem_of_pos_mem_carrier {e : Sym2 V} (he : e ∈ G.edgeSet) {v : V} (hv : D.pos v ∈ (D.arc e).carrier) :
    v ∈ e := by
  have hse : D.pos v ∈ ({(D.arc e).start, (D.arc e).finish} : Set ℂ) := by
    by_contra h
    exact D.pos_notMem_inner e he v ⟨hv, h⟩
  obtain ⟨w, hw, hwv⟩ := (D.mem_ends_iff he).1 hse
  rwa [← D.pos_injective hwv]

/-- Two distinct edges meet only in the points of their common ends. -/
private theorem exists_of_mem_carrier_inter {e e' : Sym2 V} (he : e ∈ G.edgeSet) (he' : e' ∈ G.edgeSet) (hne : e ≠ e')
    {y : ℂ} (hy : y ∈ (D.arc e).carrier) (hy' : y ∈ (D.arc e').carrier) : ∃ v, v ∈ e ∧ v ∈ e' ∧ D.pos v = y := by
  have hse : y ∈ ({(D.arc e).start, (D.arc e).finish} : Set ℂ) := by
    by_contra h
    exact (D.disjoint_inner e he e' he' hne).le_bot ⟨⟨hy, h⟩, hy'⟩
  obtain ⟨v, hv, rfl⟩ := (D.mem_ends_iff he).1 hse
  exact ⟨v, hv, D.mem_of_pos_mem_carrier he' hy', rfl⟩

/-- The ends of the arc of an edge are vertices. -/
private theorem ends_subset_range {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ({(D.arc e).start, (D.arc e).finish} : Set ℂ) ⊆ range D.pos := by
  intro y hy
  obtain ⟨v, -, rfl⟩ := (D.mem_ends_iff he).1 hy
  exact mem_range_self v

/-- The interior of an edge misses the vertices and the other edges. -/
private theorem inner_disjoint {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Disjoint (D.arc e).inner (range D.pos ∪ ⋃ e' ∈ G.edgeSet \ {e}, (D.arc e').carrier) := by
  rw [Set.disjoint_left]
  rintro x hx (⟨v, rfl⟩ | hx')
  · exact D.pos_notMem_inner e he v hx
  · obtain ⟨e', ⟨he', hne⟩, hx'⟩ := mem_iUnion₂.1 hx'
    exact (D.disjoint_inner e he e' he' (Ne.symm hne)).le_bot ⟨hx, hx'⟩

/-- The points of the drawing of `G - e`: the vertices and the arcs of the edges other than `e`. -/
private theorem points_mono_deleteEdges (e : Sym2 V) :
    (D.mono (G.deleteEdges_le {e})).points = range D.pos ∪ ⋃ e' ∈ G.edgeSet \ {e}, (D.arc e').carrier := by
  rw [points, edgeSet_deleteEdges]
  rfl

/-- The drawing of `G` is that of `G - e` together with the arc of `e`. -/
private theorem points_eq_union_deleteEdges {e : Sym2 V} (he : e ∈ G.edgeSet) :
    D.points = (D.mono (G.deleteEdges_le {e})).points ∪ (D.arc e).carrier := by
  rw [points_mono_deleteEdges, points, union_assoc]
  congr 1
  conv_rhs => rw [union_comm]
  rw [← biUnion_insert (t := fun e' => (D.arc e').carrier) e, insert_sdiff_singleton,
    insert_eq_of_mem he]

/-- The interior of `e` misses the drawing of `G - e`. -/
private theorem inner_disjoint_points_deleteEdges {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Disjoint (D.arc e).inner (D.mono (G.deleteEdges_le {e})).points := by
  rw [points_mono_deleteEdges]; exact D.inner_disjoint he

/-- Off the interior of `e`, the drawings of `G` and `G - e` have the same points. -/
private theorem points_diff_inner_subset {e : Sym2 V} (he : e ∈ G.edgeSet) :
    D.points \ (D.arc e).inner ⊆ (D.mono (G.deleteEdges_le {e})).points := by
  rintro y ⟨hy, hyi⟩
  rw [D.points_eq_union_deleteEdges he] at hy
  rcases hy with hy | hy
  · exact hy
  · rw [points_mono_deleteEdges]
    exact Or.inl (D.ends_subset_range he (by by_contra h; exact hyi ⟨hy, h⟩))

/-- The complement of the drawing of `G` is that of `G - e` minus the interior of `e`. -/
private theorem compl_points_eq_deleteEdges {e : Sym2 V} (he : e ∈ G.edgeSet) :
    D.pointsᶜ = (D.mono (G.deleteEdges_le {e})).pointsᶜ \ (D.arc e).inner := by
  ext y
  simp only [mem_compl_iff, mem_sdiff]
  constructor
  · intro hy
    rw [D.points_eq_union_deleteEdges he, mem_union, not_or] at hy
    exact ⟨hy.1, fun h => hy.2 (PlaneGraphAux.inner_subset_carrier _ h)⟩
  · rintro ⟨hy, hyi⟩ hyP
    exact hy (D.points_diff_inner_subset he ⟨hyP, hyi⟩)

variable [Finite V]

/-- The drawing is compact, a finite union of points and arcs. -/
theorem isCompact_points : IsCompact D.points :=
  (finite_range D.pos).isCompact.union
    ((toFinite _).isCompact_biUnion fun e _ => (D.arc e).isCompact_carrier)

/-- The drawing is closed. -/
private theorem isClosed_points : IsClosed D.points := D.isCompact_points.isClosed

/-- A face is open. -/
theorem isOpen_of_mem_faces {F : Set ℂ} (hF : F ∈ D.faces) : IsOpen F :=
  isOpen_of_mem_regions D.isClosed_points hF

omit [Finite V] in
/-- A face is connected. -/
theorem isConnected_of_mem_faces {F : Set ℂ} (hF : F ∈ D.faces) : IsConnected F := by
  obtain ⟨x, hx, rfl⟩ := hF
  exact isConnected_connectedComponentIn_iff.2 hx

/-- The frontier of a face lies in the drawing. -/
theorem frontier_subset_points {F : Set ℂ} (hF : F ∈ D.faces) : frontier F ⊆ D.points :=
  frontier_subset_of_mem_regions D.isClosed_points hF

/-- Some open disc about a point of the interior of an edge meets the drawing only in the interior of the edge. -/
private theorem exists_ball_inter_points {e : Sym2 V} (he : e ∈ G.edgeSet) {x : ℂ} (hx : x ∈ (D.arc e).inner) :
    ∃ ε > 0, Metric.ball x ε ∩ D.points ⊆ (D.arc e).inner := by
  set K := range D.pos ∪ ⋃ e' ∈ G.edgeSet \ {e}, (D.arc e').carrier
  have hK : IsClosed K := ((finite_range D.pos).isCompact.union
    ((toFinite _).isCompact_biUnion fun e' _ => (D.arc e').isCompact_carrier)).isClosed
  have hxK : x ∉ K := fun h => (D.inner_disjoint he).le_bot ⟨hx, h⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hxK
  refine ⟨ε, hε, ?_⟩
  rintro y ⟨hy, hyP⟩
  have hyK : y ∉ K := hball hy
  rcases hyP with hyv | hye
  · exact absurd (Or.inl hyv) hyK
  · obtain ⟨e', he', hy'⟩ := mem_iUnion₂.1 hye
    by_cases hee : e' = e
    · subst hee
      exact ⟨hy', fun hend => hyK (Or.inl (D.ends_subset_range he hend))⟩
    · exact absurd (Or.inr (mem_iUnion₂.2 ⟨e', ⟨he', hee⟩, hy'⟩)) hyK

/-- The two sides of an edge at a point `x` of its interior: an open disc about `x` meets the drawing only in the
interior of the edge, and minus the edge it is the union of two preconnected sets, each having all the points of the
edge in the disc in its closure. -/
private theorem exists_sides {e : Sym2 V} (he : e ∈ G.edgeSet) {x : ℂ} (hx : x ∈ (D.arc e).inner) :
    ∃ ε > 0, Metric.ball x ε ∩ D.points ⊆ (D.arc e).inner ∧ ∃ S₁ S₂ : Set ℂ,
      Metric.ball x ε \ (D.arc e).carrier = S₁ ∪ S₂ ∧ IsPreconnected S₁ ∧ IsPreconnected S₂ ∧
      Metric.ball x ε ∩ (D.arc e).carrier ⊆ closure S₁ ∩ closure S₂ := by
  obtain ⟨ε₁, hε₁, h₁⟩ := D.exists_ball_inter_points he hx
  obtain ⟨ε₂, hε₂, d₁, d₂, hd₁, hd, h₂⟩ := PlaneGraphAux.exists_ball_inter_carrier_eq_rays _ hx
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hb : Metric.ball x (min ε₁ ε₂) ∩ (D.arc e).carrier =
      Metric.ball x (min ε₁ ε₂) ∩ (ray x d₁ ∪ ray x d₂) := by
    have hsub : Metric.ball x (min ε₁ ε₂) ⊆ Metric.ball x ε₂ := Metric.ball_subset_ball (min_le_right _ _)
    rw [← inter_eq_left.2 hsub, inter_assoc, h₂, ← inter_assoc]
  obtain ⟨S₁, S₂, hS, hS₁, hS₂, hcl⟩ := PlaneGraphAux.exists_sides hd₁ hd hε
  refine ⟨min ε₁ ε₂, hε, fun y hy => h₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩, S₁, S₂, ?_, hS₁,
    hS₂, by rw [hb]; exact hcl⟩
  rw [← hS]
  ext y
  simp only [mem_sdiff]
  constructor
  · rintro ⟨hy, hyc⟩
    exact ⟨hy, fun h => hyc (hb.symm.subset ⟨hy, h⟩).2⟩
  · rintro ⟨hy, hyr⟩
    exact ⟨hy, fun h => hyr (hb.subset ⟨hy, h⟩).2⟩

omit [Finite V] in
/-- The sides of an edge are off the drawing. -/
private theorem sides_subset_compl {e : Sym2 V} {x : ℂ} {ε : ℝ} {S₁ S₂ : Set ℂ}
    (hpts : Metric.ball x ε ∩ D.points ⊆ (D.arc e).inner) (hS : Metric.ball x ε \ (D.arc e).carrier = S₁ ∪ S₂) :
    S₁ ∪ S₂ ⊆ D.pointsᶜ := by
  rw [← hS]
  rintro y ⟨hy, hyc⟩ hyP
  exact hyc (PlaneGraphAux.inner_subset_carrier _ (hpts ⟨hy, hyP⟩))

omit [Finite V] in
/-- A face with a point `x` of the interior of an edge in its closure contains one of the two sides at `x`. -/
private theorem side_subset_face {F : Set ℂ} (hF : F ∈ D.faces) {e : Sym2 V} (he : e ∈ G.edgeSet) {x : ℂ} {ε : ℝ}
    (hε : 0 < ε) {S₁ S₂ : Set ℂ} (hpts : Metric.ball x ε ∩ D.points ⊆ (D.arc e).inner)
    (hS : Metric.ball x ε \ (D.arc e).carrier = S₁ ∪ S₂) (hS₁ : IsPreconnected S₁) (hS₂ : IsPreconnected S₂)
    (hxF : x ∈ closure F) : S₁ ⊆ F ∨ S₂ ⊆ F := by
  obtain ⟨z, hzB, hzF⟩ := mem_closure_iff.1 hxF _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hzP : z ∉ D.points := subset_compl_of_mem_regions hF hzF
  have hz : z ∈ S₁ ∪ S₂ := hS ▸ ⟨hzB, fun h => hzP (D.carrier_subset_points he h)⟩
  have hsub := D.sides_subset_compl hpts hS
  rcases hz with hz | hz
  · exact Or.inl (subset_of_mem_regions hF hS₁ (subset_union_left.trans hsub) ⟨z, hz, hzF⟩)
  · exact Or.inr (subset_of_mem_regions hF hS₂ (subset_union_right.trans hsub) ⟨z, hz, hzF⟩)

/-- The outer face is the unbounded region of the complement of the drawing, which is unique since the drawing is
compact (`IsCompact.existsUnique_not_isBounded`). -/
private theorem outerFace_spec : ∃ R ∈ D.faces, ¬ IsBounded R ∧ (∀ F ∈ D.faces, ¬ IsBounded F → F = R) ∧
    D.outerFace = R := by
  obtain ⟨R, ⟨hR, hRb⟩, huniq⟩ := D.isCompact_points.existsUnique_not_isBounded
  refine ⟨R, hR, hRb, fun F hF hFb => huniq F ⟨hF, hFb⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyb⟩
    have := huniq _ ⟨connectedComponentIn_mem_regions hy, hyb⟩
    exact this ▸ mem_connectedComponentIn hy
  · intro hy
    refine ⟨subset_compl_of_mem_regions hR hy, ?_⟩
    rw [← eq_connectedComponentIn_of_mem_regions hR hy]
    exact hRb

/-- The outer face is a face. -/
theorem outerFace_mem_faces : D.outerFace ∈ D.faces := by
  obtain ⟨R, hR, -, -, h⟩ := D.outerFace_spec
  rw [h]; exact hR

/-- The outer face is unbounded. -/
theorem not_isBounded_outerFace : ¬ IsBounded D.outerFace := by
  obtain ⟨R, -, hRb, -, h⟩ := D.outerFace_spec
  rw [h]; exact hRb

/-- The outer face is the only unbounded face. -/
theorem eq_outerFace_of_not_isBounded {F : Set ℂ} (hF : F ∈ D.faces) (h : ¬ IsBounded F) : F = D.outerFace := by
  obtain ⟨R, -, -, huniq, h'⟩ := D.outerFace_spec
  rw [h']; exact huniq F hF h

omit [Finite V] in
/-- The drawing of a spanning subgraph lies in that of `G`. -/
private theorem points_mono_subset {H : SimpleGraph V} (h : H ≤ G) : (D.mono h).points ⊆ D.points :=
  union_subset_union_right _ (biUnion_subset_biUnion_left (edgeSet_mono h))

omit [Finite V] in
/-- **Lemma 4.2.1 (i)** (Diestel). A face of `G` lies in a face of any spanning subgraph `H`. -/
theorem exists_face_mono_superset {H : SimpleGraph V} (h : H ≤ G) {F : Set ℂ} (hF : F ∈ D.faces) :
    ∃ F' ∈ (D.mono h).faces, F ⊆ F' :=
  exists_mem_regions_superset (D.points_mono_subset h) hF

/-- **Lemma 4.2.1 (ii)** (Diestel). A face of `G` whose frontier lies in the spanning subgraph `H` is a face of `H`. -/
theorem mem_faces_mono {H : SimpleGraph V} (h : H ≤ G) {F : Set ℂ} (hF : F ∈ D.faces)
    (hH : frontier F ⊆ (D.mono h).points) : F ∈ (D.mono h).faces :=
  mem_regions_of_frontier_subset D.isClosed_points (D.points_mono_subset h) hF hH

/-- **Lemma 4.2.2 (i)** (Diestel). The frontier of a face contains an edge or misses its interior. At a point `x` of
the interior of the edge on the frontier of `F`, the face contains one of the two sides of the edge at `x`
(`exists_sides`), so the frontier of `F` contains the points of the interior near `x`: the points of the interior on
the frontier form an open and closed subset of the interior, which is connected, and the arc is the closure of its
interior. -/
theorem arc_subset_frontier_or_disjoint {F : Set ℂ} (hF : F ∈ D.faces) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (D.arc e).carrier ⊆ frontier F ∨ Disjoint (D.arc e).inner (frontier F) := by
  rw [or_iff_not_imp_right, not_disjoint_iff]
  rintro ⟨x₀, hx₀, hx₀F⟩
  -- near a point of the interior on the frontier, the interior lies on the frontier
  have hloc : ∀ x ∈ (D.arc e).inner, x ∈ frontier F →
      ∃ ε > 0, Metric.ball x ε ∩ (D.arc e).inner ⊆ frontier F := by
    intro x hx hxF
    obtain ⟨ε, hε, hpts, S₁, S₂, hS, hS₁, hS₂, hcl⟩ := D.exists_sides he hx
    refine ⟨ε, hε, ?_⟩
    have hSF := D.side_subset_face hF he hε hpts hS hS₁ hS₂ (frontier_subset_closure hxF)
    rintro y ⟨hyB, hyi⟩
    have hyc := hcl ⟨hyB, PlaneGraphAux.inner_subset_carrier _ hyi⟩
    refine mem_frontier_of_mem_regions D.isClosed_points hF ?_ fun hyF =>
      subset_compl_of_mem_regions hF hyF (D.carrier_subset_points he (PlaneGraphAux.inner_subset_carrier _ hyi))
    rcases hSF with h | h
    · exact closure_mono h hyc.1
    · exact closure_mono h hyc.2
  choose! ε hε hball using hloc
  have hinner : (D.arc e).inner ⊆ frontier F := by
    by_contra hns
    obtain ⟨y, hy, hyF⟩ := not_subset.1 hns
    obtain ⟨z, hz, hzu, hzv⟩ := PlaneGraphAux.isPreconnected_inner (D.arc e)
      (⋃ x ∈ (D.arc e).inner ∩ frontier F, Metric.ball x (ε x)) (frontier F)ᶜ
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball) isClosed_frontier.isOpen_compl
      (fun z hz => by
        by_cases hzF : z ∈ frontier F
        · exact Or.inl (mem_biUnion ⟨hz, hzF⟩ (Metric.mem_ball_self (hε z hz hzF)))
        · exact Or.inr hzF)
      ⟨x₀, hx₀, mem_biUnion ⟨hx₀, hx₀F⟩ (Metric.mem_ball_self (hε x₀ hx₀ hx₀F))⟩ ⟨y, hy, hyF⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzu
    exact hzv (hball x hx.1 hx.2 ⟨hzx, hz⟩)
  exact (PlaneGraphAux.carrier_subset_closure_inner _).trans (closure_minimal hinner isClosed_frontier)

/-- At a point `x` of the interior of an edge, the faces with the edge on their frontier are the faces of the two
sides at `x`. -/
private theorem faces_at_edge {e : Sym2 V} (he : e ∈ G.edgeSet) {x : ℂ} (hx : x ∈ (D.arc e).inner) {ε : ℝ}
    (hε : 0 < ε) {S₁ S₂ : Set ℂ} (hpts : Metric.ball x ε ∩ D.points ⊆ (D.arc e).inner)
    (hS : Metric.ball x ε \ (D.arc e).carrier = S₁ ∪ S₂) (hS₁ : IsPreconnected S₁) (hS₂ : IsPreconnected S₂)
    (hcl : Metric.ball x ε ∩ (D.arc e).carrier ⊆ closure S₁ ∩ closure S₂) {y₁ y₂ : ℂ} (hy₁ : y₁ ∈ S₁)
    (hy₂ : y₂ ∈ S₂) (F : Set ℂ) (hF : F ∈ D.faces) :
    (D.arc e).carrier ⊆ frontier F ↔
      F = connectedComponentIn D.pointsᶜ y₁ ∨ F = connectedComponentIn D.pointsᶜ y₂ := by
  have hsub := D.sides_subset_compl hpts hS
  have hxc : x ∈ Metric.ball x ε ∩ (D.arc e).carrier :=
    ⟨Metric.mem_ball_self hε, PlaneGraphAux.inner_subset_carrier _ hx⟩
  have hxP : x ∈ D.points := D.carrier_subset_points he hxc.2
  constructor
  · intro h
    rcases D.side_subset_face hF he hε hpts hS hS₁ hS₂ (frontier_subset_closure (h hxc.2)) with h' | h'
    · exact Or.inl (eq_connectedComponentIn_of_mem_regions hF (h' hy₁))
    · exact Or.inr (eq_connectedComponentIn_of_mem_regions hF (h' hy₂))
  · have key : ∀ S y, IsPreconnected S → S ⊆ D.pointsᶜ → y ∈ S → x ∈ closure S →
        F = connectedComponentIn D.pointsᶜ y → (D.arc e).carrier ⊆ frontier F := by
      intro S y hS hSc hy hxS hF'
      have hSF : S ⊆ F := hF' ▸ hS.subset_connectedComponentIn hy hSc
      have hxF : x ∈ frontier F :=
        mem_frontier_of_mem_regions D.isClosed_points hF (closure_mono hSF hxS)
          fun h => subset_compl_of_mem_regions hF h hxP
      rcases D.arc_subset_frontier_or_disjoint hF he with h | h
      · exact h
      · exact absurd hxF (Set.disjoint_left.1 h hx)
    rintro (h | h)
    · exact key S₁ y₁ hS₁ (subset_union_left.trans hsub) hy₁ (hcl hxc).1 h
    · exact key S₂ y₂ hS₂ (subset_union_right.trans hsub) hy₂ (hcl hxc).2 h

omit [Finite V] in
/-- The point set of a subgraph lies in the drawing. -/
private theorem subgraphPoints_subset (H : G.Subgraph) : D.subgraphPoints H ⊆ D.points :=
  union_subset_union (image_subset_range _ _) (biUnion_subset_biUnion_left H.edgeSet_subset)

omit [Finite V] in
/-- The arc of an edge `uv`, run from `u` to `v`. -/
private theorem exists_arc_from {u v : V} (h : G.Adj u v) :
    ∃ γ : PolygonalArc, γ.start = D.pos u ∧ γ.finish = D.pos v ∧ γ.carrier = (D.arc s(u, v)).carrier ∧
      γ.inner = (D.arc s(u, v)).inner := by
  have hm := D.map_eq s(u, v) h
  rw [Sym2.map_mk, Sym2.eq_iff] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨D.arc s(u, v), h1.symm, h2.symm, rfl, rfl⟩
  · exact ⟨(D.arc s(u, v)).reverse, by rw [PolygonalArc.start_reverse, h1],
      by rw [PolygonalArc.finish_reverse, h2], PolygonalArc.carrier_reverse _, PolygonalArc.inner_reverse _⟩

omit [Finite V] in
/-- The arcs of the edges of a path form an arc between the points of its ends. -/
private theorem exists_arc_path {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hne : u ≠ v) :
    ∃ γ : PolygonalArc, γ.start = D.pos u ∧ γ.finish = D.pos v ∧
      γ.carrier = ⋃ e ∈ {e | e ∈ p.edges}, (D.arc e).carrier := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons a w b h q ih =>
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨γ₁, h1s, h1f, h1c, -⟩ := D.exists_arc_from h
    have hedges : ⋃ e ∈ {e | e ∈ (Walk.cons h q).edges}, (D.arc e).carrier =
        (D.arc s(a, w)).carrier ∪ ⋃ e ∈ {e | e ∈ q.edges}, (D.arc e).carrier := by
      rw [Walk.edges_cons]
      ext y; simp
    by_cases hwb : w = b
    · subst hwb
      have hq : q = Walk.nil := Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hp.1)
      subst hq
      refine ⟨γ₁, h1s, h1f, ?_⟩
      rw [hedges, h1c]; simp
    · obtain ⟨γ₂, h2s, h2f, h2c⟩ := ih hp.1 hwb
      obtain ⟨γ, hs, hf, hc⟩ := PlaneGraphAux.exists_append (γ₁ := γ₁) (γ₂ := γ₂) (h1f.trans h2s.symm) (by
        rintro y ⟨hy1, hy2⟩
        rw [h1c] at hy1
        rw [h2c] at hy2
        obtain ⟨e', he', hy2⟩ := mem_iUnion₂.1 hy2
        have hne' : s(a, w) ≠ e' := fun h' => hp.2 (Walk.mem_support_of_mem_edges he'
          (h' ▸ Sym2.mem_mk_left a w))
        obtain ⟨z, hz1, hz2, rfl⟩ := D.exists_of_mem_carrier_inter h (q.edges_subset_edgeSet he') hne' hy1 hy2
        rw [h1f, mem_singleton_iff]
        rcases Sym2.mem_iff.1 hz1 with rfl | rfl
        · exact absurd (Walk.mem_support_of_mem_edges he' hz2) hp.2
        · rfl)
      exact ⟨γ, hs.trans h1s, hf.trans h2f, by rw [hc, h1c, h2c, hedges]⟩

omit [Finite V] in
/-- The point set of a cycle of a plane graph is a polygon. Its first edge and the path formed by the others are two
arcs between the same ends, otherwise disjoint (`PolygonalArc.exists_isSimple_union`). -/
theorem exists_isSimple_cycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ n, ∃ P : Polygon ℂ n, P.IsSimple ∧ P.boundary ℝ = D.subgraphPoints c.toSubgraph := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | @cons _ w _ h p =>
    have hc' := (Walk.cons_isCycle_iff p h).1 hc
    have hwu : w ≠ u := h.ne.symm
    obtain ⟨γ, hs, hf, hcar, hinn⟩ := D.exists_arc_from h
    obtain ⟨δ, hds, hdf, hdc⟩ := D.exists_arc_path p hc'.1 hwu
    obtain ⟨n, P, hP, hPb⟩ := PolygonalArc.exists_isSimple_union (γ := γ) (δ := δ.reverse)
      (by rw [PolygonalArc.start_reverse, hdf, hs]) (by rw [PolygonalArc.finish_reverse, hds, hf]) (by
        rw [PolygonalArc.inner_reverse, hinn, Set.disjoint_left]
        intro y hy hy'
        have hy'' := PlaneGraphAux.inner_subset_carrier _ hy'
        rw [hdc] at hy''
        obtain ⟨e', he', hy''⟩ := mem_iUnion₂.1 hy''
        exact (D.disjoint_inner _ h _ (p.edges_subset_edgeSet he') (fun h' => hc'.2 (by rw [h']; exact he'))).le_bot
          ⟨hy, hy''⟩)
    refine ⟨n, P, hP, ?_⟩
    rw [hPb, PolygonalArc.carrier_reverse, hcar, hdc, subgraphPoints]
    apply Subset.antisymm
    · rintro y (hy | hy)
      · exact Or.inr (mem_iUnion₂.2 ⟨s(u, w), (Walk.mem_edges_toSubgraph _).2 (by simp), hy⟩)
      · obtain ⟨e', he', hy⟩ := mem_iUnion₂.1 hy
        exact Or.inr (mem_iUnion₂.2 ⟨e', (Walk.mem_edges_toSubgraph _).2 (by simp only [Walk.edges_cons, List.mem_cons]; exact Or.inr he'), hy⟩)
    · rintro y (⟨v, hv, rfl⟩ | hy)
      · rw [Walk.verts_toSubgraph, mem_ofPred_eq, Walk.support_cons, List.mem_cons] at hv
        have hvu : v = u → D.pos v ∈ (D.arc s(u, w)).carrier := by
          rintro rfl; exact D.pos_mem_carrier h (Sym2.mem_mk_left _ _)
        rcases hv with hv | hv
        · exact Or.inl (hvu hv)
        · rcases Walk.mem_support_iff_exists_mem_edges.1 hv with hv | ⟨e', he', hve⟩
          · exact Or.inl (hvu hv)
          · exact Or.inr (mem_iUnion₂.2 ⟨e', he', D.pos_mem_carrier (p.edges_subset_edgeSet he') hve⟩)
      · obtain ⟨e', he', hy⟩ := mem_iUnion₂.1 hy
        rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he'
        rcases he' with rfl | he'
        · exact Or.inl hy
        · exact Or.inr (mem_iUnion₂.2 ⟨e', he', hy⟩)

/-- **Lemma 4.2.2 (ii)** (Diestel). An edge `e` on a cycle `C` lies on the frontier of exactly two faces of `G`, and
these lie in distinct faces of `C`. -/
theorem exists_two_faces_of_mem_cycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges) :
    ∃ F₁ ∈ D.faces, ∃ F₂ ∈ D.faces, F₁ ≠ F₂ ∧
      (∀ F ∈ D.faces, (D.arc e).carrier ⊆ frontier F ↔ F = F₁ ∨ F = F₂) ∧
      ∃ R₁ ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions, ∃ R₂ ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions,
        R₁ ≠ R₂ ∧ F₁ ⊆ R₁ ∧ F₂ ⊆ R₂ := by
  -- Diestel's argument: the faces with `e` on their frontier are those of the two sides of `e` at a point `x` of
  -- its interior; by the Jordan curve theorem both faces of `C` have `x` on their frontier, so they meet the two
  -- sides, which therefore lie in distinct faces of `C`.
  have he' : e ∈ G.edgeSet := c.edges_subset_edgeSet he
  set C := D.subgraphPoints c.toSubgraph with hC_def
  obtain ⟨n, P, hP, hPC⟩ := D.exists_isSimple_cycle hc
  obtain ⟨I, O, hIO, hI, hO, hIf, hOf⟩ := hP.regions_compl
  rw [hPC] at hIO hIf hOf
  have hCP : C ⊆ D.points := D.subgraphPoints_subset _
  have heC : (D.arc e).carrier ⊆ C := fun y hy =>
    Or.inr (mem_iUnion₂.2 ⟨e, (Walk.mem_edges_toSubgraph c).2 he, hy⟩)
  obtain ⟨x, hx⟩ := PlaneGraphAux.inner_nonempty (D.arc e)
  obtain ⟨ε, hε, hpts, S₁, S₂, hS, hS₁, hS₂, hcl⟩ := D.exists_sides he' hx
  have hxc : x ∈ Metric.ball x ε ∩ (D.arc e).carrier :=
    ⟨Metric.mem_ball_self hε, PlaneGraphAux.inner_subset_carrier _ hx⟩
  obtain ⟨y₁, hy₁⟩ := closure_nonempty_iff.1 ⟨x, (hcl hxc).1⟩
  obtain ⟨y₂, hy₂⟩ := closure_nonempty_iff.1 ⟨x, (hcl hxc).2⟩
  have hsub := D.sides_subset_compl hpts hS
  have hsubC : S₁ ∪ S₂ ⊆ Cᶜ := hsub.trans (compl_subset_compl.2 hCP)
  have hR₁ := connectedComponentIn_mem_regions (hsubC (Or.inl hy₁))
  have hR₂ := connectedComponentIn_mem_regions (hsubC (Or.inr hy₂))
  have hSR₁ : S₁ ⊆ connectedComponentIn Cᶜ y₁ :=
    hS₁.subset_connectedComponentIn hy₁ (subset_union_left.trans hsubC)
  have hSR₂ : S₂ ⊆ connectedComponentIn Cᶜ y₂ :=
    hS₂.subset_connectedComponentIn hy₂ (subset_union_right.trans hsubC)
  have hF₁ := connectedComponentIn_mem_regions (hsub (Or.inl hy₁))
  have hF₂ := connectedComponentIn_mem_regions (hsub (Or.inr hy₂))
  have hFR₁ : connectedComponentIn D.pointsᶜ y₁ ⊆ connectedComponentIn Cᶜ y₁ :=
    connectedComponentIn_mono _ (compl_subset_compl.2 hCP)
  have hFR₂ : connectedComponentIn D.pointsᶜ y₂ ⊆ connectedComponentIn Cᶜ y₂ :=
    connectedComponentIn_mono _ (compl_subset_compl.2 hCP)
  have hne : connectedComponentIn Cᶜ y₁ ≠ connectedComponentIn Cᶜ y₂ := by
    intro hR
    -- each face of `C` has `x` on its frontier, so it meets a side, which lies in the face of `y₁`
    have key : ∀ R ∈ Cᶜ.regions, frontier R = C → R = connectedComponentIn Cᶜ y₁ := by
      intro R hR' hRf
      have hxR : x ∈ closure R := frontier_subset_closure (hRf ▸ heC hxc.2)
      obtain ⟨z, hzB, hzR⟩ := mem_closure_iff.1 hxR _ Metric.isOpen_ball (Metric.mem_ball_self hε)
      have hzC : z ∉ C := subset_compl_of_mem_regions hR' hzR
      have hz : z ∈ S₁ ∪ S₂ := hS ▸ ⟨hzB, fun h => hzC (heC h)⟩
      have hzR₁ : z ∈ connectedComponentIn Cᶜ y₁ := by
        rcases hz with h | h
        · exact hSR₁ h
        · rw [hR]; exact hSR₂ h
      exact eq_of_mem_regions hR' hR₁ ⟨z, hzR, hzR₁⟩
    have hIm : I ∈ Cᶜ.regions := by rw [hIO]; exact Or.inl rfl
    have hOm : O ∈ Cᶜ.regions := by rw [hIO]; exact Or.inr rfl
    have := (key I hIm hIf).trans (key O hOm hOf).symm
    exact hO (this ▸ hI)
  refine ⟨_, hF₁, _, hF₂, fun h => hne (eq_of_mem_regions hR₁ hR₂ ⟨y₁, ?_, ?_⟩),
    D.faces_at_edge he' hx hε hpts hS hS₁ hS₂ hcl hy₁ hy₂, _, hR₁, _, hR₂, hne, hFR₁, hFR₂⟩
  · exact mem_connectedComponentIn (hsubC (Or.inl hy₁))
  · exact hFR₂ (h ▸ mem_connectedComponentIn (hsub (Or.inl hy₁)))

omit [Finite V] in
/-- The point set of a set of vertices and edges is a finite union of segments. -/
private theorem isSegmentUnion_image_union [Finite V] (U : Set V) (E : Set (Sym2 V)) :
    (D.pos '' U ∪ ⋃ e ∈ E, (D.arc e).carrier).IsSegmentUnion := by
  refine isSegmentUnion_union ?_ (isSegmentUnion_biUnion (toFinite E) fun e _ => isSegmentUnion_carrier _)
  rw [image_eq_iUnion]
  exact isSegmentUnion_biUnion (toFinite U) fun v _ => isSegmentUnion_singleton _

/-- **Lemma 4.1.3** (Diestel) for a bridge `e = ab` of `G`: if a face `O` of `G - e` contains the interior of `e`, then
`O \ e̊` is a face of `G`. Here `X₁` is the point set of the component of `a` in `G - e`, and `X₂` that of the rest of
`G - e`, which contains `b`: disjoint finite unions of segments with union the point set of `G - e`. -/
private theorem diff_inner_mem_faces_of_isBridge {e : Sym2 V} (he : e ∈ G.edgeSet) (hb : G.IsBridge e)
    {O : Set ℂ} (hO : O ∈ (D.mono (G.deleteEdges_le {e})).faces) (hinO : (D.arc e).inner ⊆ O) :
    O \ (D.arc e).inner ∈ D.faces := by
  induction e using Sym2.ind with
  | h a b =>
  set G' := G.deleteEdges {s(a, b)} with hG'
  set R : Set V := {v | G'.Reachable a v} with hR
  set E₁ : Set (Sym2 V) := {e' | e' ∈ G'.edgeSet ∧ ∀ v ∈ e', v ∈ R} with hE₁
  set E₂ : Set (Sym2 V) := {e' | e' ∈ G'.edgeSet ∧ ∀ v ∈ e', v ∉ R} with hE₂
  set X₁ := D.pos '' R ∪ ⋃ e' ∈ E₁, (D.arc e').carrier with hX₁
  set X₂ := D.pos '' Rᶜ ∪ ⋃ e' ∈ E₂, (D.arc e').carrier with hX₂
  have hG'G : ∀ e' ∈ G'.edgeSet, e' ∈ G.edgeSet := fun e' he' => edgeSet_mono (G.deleteEdges_le _) he'
  have hE : ∀ e' ∈ G'.edgeSet, e' ∈ E₁ ∨ e' ∈ E₂ := by
    intro e' he'
    induction e' using Sym2.ind with
    | h v w =>
    have hvw : G'.Adj v w := he'
    by_cases hv : v ∈ R
    · refine Or.inl ⟨he', fun z hz => ?_⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hv
      · exact Reachable.trans hv hvw.reachable
    · refine Or.inr ⟨he', fun z hz => ?_⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hv
      · exact fun hw => hv (Reachable.trans hw hvw.symm.reachable)
  have hunion : X₁ ∪ X₂ = (D.mono (G.deleteEdges_le {s(a, b)})).points := by
    apply Subset.antisymm
    · rintro y ((⟨v, -, rfl⟩ | hy) | (⟨v, -, rfl⟩ | hy))
      · exact Or.inl (mem_range_self v)
      · obtain ⟨e', he', hy⟩ := mem_iUnion₂.1 hy
        exact Or.inr (mem_iUnion₂.2 ⟨e', he'.1, hy⟩)
      · exact Or.inl (mem_range_self v)
      · obtain ⟨e', he', hy⟩ := mem_iUnion₂.1 hy
        exact Or.inr (mem_iUnion₂.2 ⟨e', he'.1, hy⟩)
    · rintro y (⟨v, rfl⟩ | hy)
      · by_cases hv : v ∈ R
        · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
        · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
      · obtain ⟨e', he', hy⟩ := mem_iUnion₂.1 hy
        rcases hE e' he' with h | h
        · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨e', h, hy⟩))
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨e', h, hy⟩))
  have hdisj : Disjoint X₁ X₂ := by
    rw [Set.disjoint_left]
    rintro y (⟨v, hv, rfl⟩ | hy₁) hy₂
    · rcases hy₂ with ⟨w, hw, hvw⟩ | hy₂
      · exact hw (D.pos_injective hvw ▸ hv)
      · obtain ⟨e₂, he₂, hy₂⟩ := mem_iUnion₂.1 hy₂
        exact he₂.2 v (D.mem_of_pos_mem_carrier (hG'G _ he₂.1) hy₂) hv
    · obtain ⟨e₁, he₁, hy₁⟩ := mem_iUnion₂.1 hy₁
      rcases hy₂ with ⟨w, hw, rfl⟩ | hy₂
      · exact hw (he₁.2 w (D.mem_of_pos_mem_carrier (hG'G _ he₁.1) hy₁))
      · obtain ⟨e₂, he₂, hy₂⟩ := mem_iUnion₂.1 hy₂
        have hne : e₁ ≠ e₂ := by
          rintro rfl
          exact he₂.2 _ (Sym2.out_fst_mem e₁) (he₁.2 _ (Sym2.out_fst_mem e₁))
        obtain ⟨v, hv₁, hv₂, -⟩ :=
          D.exists_of_mem_carrier_inter (hG'G _ he₁.1) (hG'G _ he₂.1) hne hy₁ hy₂
        exact he₂.2 v hv₂ (he₁.2 v hv₁)
  obtain ⟨P, hPs, hPf, hPc, hPi⟩ := D.exists_arc_from he
  have haR : a ∈ R := Reachable.refl a
  have hbR : b ∉ R := hb
  have hO' : O ∈ (X₁ ∪ X₂)ᶜ.regions := by rw [hunion]; exact hO
  have := PolygonalArc.diff_inner_mem_regions (D.isSegmentUnion_image_union R E₁)
    (D.isSegmentUnion_image_union Rᶜ E₂) hdisj P (by rw [hPs]; exact Or.inl ⟨a, haR, rfl⟩)
    (by rw [hPf]; exact Or.inl ⟨b, hbR, rfl⟩) hO' (by rw [hPi]; exact hinO)
  rw [hPi, union_right_comm, hunion, hPc, ← D.points_eq_union_deleteEdges he] at this
  exact this

/-- **Lemma 4.2.2 (iii)** (Diestel). An edge on no cycle, that is a bridge (`SimpleGraph.isBridge_iff_forall_cycle_notMem`),
lies on the frontier of exactly one face. -/
theorem existsUnique_face_of_isBridge {e : Sym2 V} (he : e ∈ G.edgeSet) (hb : G.IsBridge e) :
    ∃! F, F ∈ D.faces ∧ (D.arc e).carrier ⊆ frontier F := by
  -- the face `O` of `G - e` containing `e̊` gives the face `O \ e̊` of `G` (Lemma 4.1.3), which contains both sides
  -- of `e` at a point of its interior
  set D' := D.mono (G.deleteEdges_le {e})
  obtain ⟨x, hx⟩ := PlaneGraphAux.inner_nonempty (D.arc e)
  have hdis := D.inner_disjoint_points_deleteEdges he
  have hxP' : x ∉ D'.points := fun h => hdis.le_bot ⟨hx, h⟩
  have hO : connectedComponentIn D'.pointsᶜ x ∈ D'.faces := connectedComponentIn_mem_regions hxP'
  have hinO : (D.arc e).inner ⊆ connectedComponentIn D'.pointsᶜ x :=
    (PlaneGraphAux.isPreconnected_inner _).subset_connectedComponentIn hx
      fun y hy h => hdis.le_bot ⟨hy, h⟩
  have hface := D.diff_inner_mem_faces_of_isBridge he hb hO hinO
  obtain ⟨ε, hε, hpts, S₁, S₂, hS, hS₁, hS₂, hcl⟩ := D.exists_sides he hx
  have hBO : Metric.ball x ε ⊆ connectedComponentIn D'.pointsᶜ x := by
    refine Metric.isPreconnected_ball.subset_connectedComponentIn (Metric.mem_ball_self hε) ?_
    intro y hy hyP'
    exact hdis.le_bot ⟨hpts ⟨hy, D.points_mono_subset _ hyP'⟩, hyP'⟩
  have hSO : S₁ ∪ S₂ ⊆ connectedComponentIn D'.pointsᶜ x \ (D.arc e).inner := by
    rw [← hS]
    rintro y ⟨hy, hyc⟩
    exact ⟨hBO hy, fun h => hyc (PlaneGraphAux.inner_subset_carrier _ h)⟩
  have hxc : x ∈ Metric.ball x ε ∩ (D.arc e).carrier :=
    ⟨Metric.mem_ball_self hε, PlaneGraphAux.inner_subset_carrier _ hx⟩
  obtain ⟨y₁, hy₁⟩ := closure_nonempty_iff.1 ⟨x, (hcl hxc).1⟩
  obtain ⟨y₂, hy₂⟩ := closure_nonempty_iff.1 ⟨x, (hcl hxc).2⟩
  have h₁ := eq_connectedComponentIn_of_mem_regions hface (hSO (Or.inl hy₁))
  have h₂ := eq_connectedComponentIn_of_mem_regions hface (hSO (Or.inr hy₂))
  have hiff := D.faces_at_edge he hx hε hpts hS hS₁ hS₂ hcl hy₁ hy₂
  refine ⟨_, ⟨hface, (hiff _ hface).2 (Or.inl h₁)⟩, ?_⟩
  rintro F ⟨hF, hFe⟩
  rcases (hiff F hF).1 hFe with h | h
  · rw [h, ← h₁]
  · rw [h, ← h₂]

/-- **Corollary 4.2.3** (Diestel). The frontier of a face is the point set of a subgraph, its boundary. -/
theorem subgraphPoints_boundary {F : Set ℂ} (hF : F ∈ D.faces) : D.subgraphPoints (D.boundary F) = frontier F := by
  apply Subset.antisymm
  · rintro y (⟨v, hv, rfl⟩ | hy)
    · exact hv
    · obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
      induction e using Sym2.ind with
      | h u v => exact (Subgraph.mem_edgeSet.1 he).2 hy
  · intro y hy
    rcases D.frontier_subset_points hF hy with ⟨v, rfl⟩ | hy'
    · exact Or.inl ⟨v, hy, rfl⟩
    · obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy'
      by_cases hyi : y ∈ (D.arc e).inner
      · rcases D.arc_subset_frontier_or_disjoint hF he with h | h
        · refine Or.inr (mem_iUnion₂.2 ⟨e, ?_, hye⟩)
          induction e using Sym2.ind with
          | h u v => exact Subgraph.mem_edgeSet.2 ⟨he, h⟩
        · exact absurd hy (Set.disjoint_left.1 h hyi)
      · obtain ⟨v, -, rfl⟩ := (D.mem_ends_iff he).1 (by by_contra h; exact hyi ⟨hye, h⟩)
        exact Or.inl ⟨v, hy, rfl⟩

omit [Finite V] in
/-- Deleting an edge leaves fewer edges. -/
private theorem ncard_deleteEdges_lt [Finite V] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).edgeSet.ncard < G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact ncard_lt_ncard (sdiff_singleton_ssubset.2 he) (toFinite _)

/-- The complement of the drawing of a forest is connected: by induction on the number of edges, deleting an edge,
a bridge, and adding it back by Lemma 4.1.3 (`diff_inner_mem_faces_of_isBridge`); a graph without edges is a finite
set of points, whose complement is connected. -/
private theorem isPreconnected_compl_points_of_isAcyclic :
    ∀ (n : ℕ) (G : SimpleGraph V) (D : G.PlaneDrawing), G.edgeSet.ncard = n → G.IsAcyclic →
      IsPreconnected D.pointsᶜ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G D hn hG
  rcases G.edgeSet.eq_empty_or_nonempty with h | ⟨e, he⟩
  · have : D.points = range D.pos := by rw [points, h]; simp
    rw [this]
    exact ((countable_range D.pos).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  · have hb : G.IsBridge e := isAcyclic_iff_forall_isBridge.1 hG he
    set D' := D.mono (G.deleteEdges_le {e})
    have hpre := ih _ (hn ▸ ncard_deleteEdges_lt he) (G.deleteEdges {e}) D' rfl
      (hG.anti (G.deleteEdges_le _))
    obtain ⟨x, hx⟩ := PlaneGraphAux.inner_nonempty (D.arc e)
    have hdis := D.inner_disjoint_points_deleteEdges he
    have hxP' : x ∉ D'.points := fun h => hdis.le_bot ⟨hx, h⟩
    have hO : D'.pointsᶜ ∈ D'.faces := ⟨x, hxP', hpre.connectedComponentIn hxP'⟩
    have hface := D.diff_inner_mem_faces_of_isBridge he hb hO fun y hy h => hdis.le_bot ⟨hy, h⟩
    rw [← D.compl_points_eq_deleteEdges he] at hface
    exact isPreconnected_of_mem_regions hface

/-- **Lemma 4.2.4** (Diestel). A plane forest has exactly one face. Diestel's proof, by induction on the number of
edges with Lemma 4.1.3 (`isPreconnected_compl_points_of_isAcyclic`). -/
theorem faces_eq_of_isAcyclic (hG : G.IsAcyclic) : D.faces = {D.outerFace} := by
  have hpre := isPreconnected_compl_points_of_isAcyclic _ G D rfl hG
  have hall : ∀ F ∈ D.faces, F = D.pointsᶜ := by
    rintro F ⟨x, hx, rfl⟩
    exact hpre.connectedComponentIn hx
  ext F
  constructor
  · intro hF
    rw [mem_singleton_iff, hall F hF, hall _ D.outerFace_mem_faces]
  · rintro rfl
    exact D.outerFace_mem_faces

/-- Diestel's claim `(∗)` in the proof of Theorem 4.2.9: for an edge `e` on a cycle, on the frontier of exactly the
two faces `F₁ ≠ F₂` of `G` (Lemma 4.2.2 (ii)), and the face `F_e` of `G - e` containing `e̊`, the faces of `G` other
than `F₁, F₂` are the faces of `G - e` other than `F_e`. -/
private theorem faces_deleteEdges_of_mem_cycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) {e : Sym2 V}
    (he : e ∈ c.edges) :
    ∃ Fe ∈ (D.mono (G.deleteEdges_le {e})).faces, ∃ F₁ ∈ D.faces, ∃ F₂ ∈ D.faces, F₁ ≠ F₂ ∧
      D.faces \ {F₁, F₂} = (D.mono (G.deleteEdges_le {e})).faces \ {Fe} := by
  have he' : e ∈ G.edgeSet := c.edges_subset_edgeSet he
  set D' := D.mono (G.deleteEdges_le {e})
  obtain ⟨F₁, hF₁, F₂, hF₂, hne, hiff, -⟩ := D.exists_two_faces_of_mem_cycle hc he
  obtain ⟨x, hx⟩ := PlaneGraphAux.inner_nonempty (D.arc e)
  have hdis := D.inner_disjoint_points_deleteEdges he'
  have hxP' : x ∉ D'.points := fun h => hdis.le_bot ⟨hx, h⟩
  have hxP : x ∈ D.points := D.carrier_subset_points he' (PlaneGraphAux.inner_subset_carrier _ hx)
  have hFe : connectedComponentIn D'.pointsᶜ x ∈ D'.faces := connectedComponentIn_mem_regions hxP'
  have hinFe : (D.arc e).inner ⊆ connectedComponentIn D'.pointsᶜ x :=
    (PlaneGraphAux.isPreconnected_inner _).subset_connectedComponentIn hx fun y hy h => hdis.le_bot ⟨hy, h⟩
  -- a face of `G` with `e` on its frontier lies in `F_e`
  have hsubFe : ∀ F ∈ D.faces, (D.arc e).carrier ⊆ frontier F → F ⊆ connectedComponentIn D'.pointsᶜ x := by
    intro F hF hFe'
    obtain ⟨F'', hF'', hFF''⟩ := D.exists_face_mono_superset (G.deleteEdges_le {e}) hF
    have hxF'' : x ∈ F'' := closure_inter_compl_subset D'.isClosed_points hF''
      ⟨closure_mono hFF'' (frontier_subset_closure (hFe' (PlaneGraphAux.inner_subset_carrier _ hx))), hxP'⟩
    rwa [eq_of_mem_regions hF'' hFe ⟨x, hxF'', mem_connectedComponentIn hxP'⟩] at hFF''
  refine ⟨_, hFe, F₁, hF₁, F₂, hF₂, hne, ?_⟩
  ext F
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨hF, hF1, hF2⟩
    have hdisj : Disjoint (D.arc e).inner (frontier F) := by
      rcases D.arc_subset_frontier_or_disjoint hF he' with h | h
      · rcases (hiff F hF).1 h with h' | h'
        · exact absurd h' hF1
        · exact absurd h' hF2
      · exact h
    have hfr : frontier F ⊆ D'.points := fun y hy =>
      D.points_diff_inner_subset he' ⟨D.frontier_subset_points hF hy, fun h => hdisj.le_bot ⟨h, hy⟩⟩
    refine ⟨D.mem_faces_mono _ hF hfr, fun h => ?_⟩
    rw [← h] at hinFe
    exact subset_compl_of_mem_regions hF (hinFe hx) hxP
  · rintro ⟨hF', hFne⟩
    have hdF : Disjoint F (connectedComponentIn D'.pointsᶜ x) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra h
      exact hFne (eq_of_mem_regions hF' hFe (ne_empty_iff_nonempty.1 h))
    have hFc : F ⊆ D.pointsᶜ := by
      rw [D.compl_points_eq_deleteEdges he']
      intro y hy
      exact ⟨subset_compl_of_mem_regions hF' hy, fun h => hdF.le_bot ⟨hy, hinFe h⟩⟩
    obtain ⟨y, hy⟩ := nonempty_of_mem_regions hF'
    have hG : connectedComponentIn D.pointsᶜ y ∈ D.faces := connectedComponentIn_mem_regions (hFc hy)
    have hFG : F ⊆ connectedComponentIn D.pointsᶜ y :=
      (isPreconnected_of_mem_regions hF').subset_connectedComponentIn hy hFc
    obtain ⟨F'', hF'', hGF''⟩ := D.exists_face_mono_superset (G.deleteEdges_le {e}) hG
    have hFF'' : F = F'' := eq_of_mem_regions hF' hF'' ⟨y, hy, hGF'' (hFG hy)⟩
    have hFeq : F = connectedComponentIn D.pointsᶜ y := hFG.antisymm (hFF'' ▸ hGF'')
    have hne' : ∀ F' ∈ D.faces, (D.arc e).carrier ⊆ frontier F' → F ≠ F' := by
      intro F' hF'D hF'e h
      obtain ⟨z, hz⟩ := nonempty_of_mem_regions hF'D
      exact hdF.le_bot ⟨by rw [h]; exact hz, hsubFe F' hF'D hF'e hz⟩
    exact ⟨hFeq ▸ hG, hne' F₁ hF₁ ((hiff F₁ hF₁).2 (Or.inl rfl)),
      hne' F₂ hF₂ ((hiff F₂ hF₂).2 (Or.inr rfl))⟩

/-- Deleting an edge on a cycle removes exactly one face, by `(∗)`. -/
private theorem faces_ncard_of_mem_cycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) {e : Sym2 V}
    (he : e ∈ c.edges) (hfin : (D.mono (G.deleteEdges_le {e})).faces.Finite) :
    D.faces.Finite ∧ D.faces.ncard = (D.mono (G.deleteEdges_le {e})).faces.ncard + 1 := by
  obtain ⟨Fe, hFe, F₁, hF₁, F₂, hF₂, hne, heq⟩ := D.faces_deleteEdges_of_mem_cycle hc he
  have hsub : D.faces ⊆ ((D.mono (G.deleteEdges_le {e})).faces \ {Fe}) ∪ {F₁, F₂} := by
    intro F hF
    by_cases h : F ∈ ({F₁, F₂} : Set (Set ℂ))
    · exact Or.inr h
    · exact Or.inl (heq ▸ ⟨hF, h⟩)
  have hfin' : D.faces.Finite := ((hfin.sdiff).union (toFinite _)).subset hsub
  refine ⟨hfin', ?_⟩
  have h12 : ({F₁, F₂} : Set (Set ℂ)) ⊆ D.faces := by
    rintro _ (rfl | rfl)
    · exact hF₁
    · exact hF₂
  have h1 := ncard_sdiff_add_ncard_of_subset h12 hfin'
  rw [heq, ncard_pair hne] at h1
  have h2 := ncard_sdiff_singleton_add_one hFe hfin
  omega

omit [Finite V] in
/-- Some edge of a graph with a cycle lies on a cycle. -/
private theorem exists_mem_cycle_of_not_isAcyclic {G : SimpleGraph V} (hG : ¬ G.IsAcyclic) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ ∃ e, e ∈ c.edges := by
  simp only [IsAcyclic, not_forall, not_not] at hG
  obtain ⟨u, c, hc⟩ := hG
  exact ⟨u, c, hc, c.edges.exists_mem_of_ne_nil (by simp [hc.not_nil])⟩

/-- Finitely many faces, by induction on the number of edges: a forest has one face (Lemma 4.2.4), and deleting an
edge on a cycle removes one face (`faces_ncard_of_mem_cycle`). -/
private theorem faces_finite_aux :
    ∀ (n : ℕ) (G : SimpleGraph V) (D : G.PlaneDrawing), G.edgeSet.ncard = n → D.faces.Finite := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G D hn
  by_cases hG : G.IsAcyclic
  · rw [D.faces_eq_of_isAcyclic hG]
    exact finite_singleton _
  · obtain ⟨u, c, hc, e, he⟩ := exists_mem_cycle_of_not_isAcyclic hG
    exact (D.faces_ncard_of_mem_cycle hc he (ih _ (hn ▸ ncard_deleteEdges_lt (c.edges_subset_edgeSet he))
      _ _ rfl)).1

/-- A plane graph has finitely many faces. By induction on the number of edges along the proof of Euler's formula
(Diestel, Theorem 4.2.9): a forest has one face (Lemma 4.2.4), and deleting an edge on a cycle merges exactly two
faces. -/
theorem faces_finite : D.faces.Finite := faces_finite_aux _ G D rfl

/-- Euler's formula for every connected plane graph on `V` with `m` edges, by induction on `m`. -/
private theorem euler_aux : ∀ (m : ℕ) (G : SimpleGraph V) (D : G.PlaneDrawing), G.Connected →
    G.edgeSet.ncard = m → (Nat.card V : ℤ) - m + D.faces.ncard = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G D hG hm
  have hle : Nat.card V ≤ m + 1 := by
    rw [← hm, ← Nat.card_coe_set_eq]; exact hG.card_vert_le_card_edgeSet_add_one
  by_cases hmn : m + 1 ≤ Nat.card V
  · -- `m ≤ n - 1`: `G` is a tree, with one face
    have htree : G.IsTree := isTree_iff_connected_and_card.2 ⟨hG, by rw [Nat.card_coe_set_eq, hm]; omega⟩
    rw [D.faces_eq_of_isAcyclic htree.2, ncard_singleton]
    push_cast
    omega
  · -- `m ≥ n`: `G` is not a tree, so an edge `e` lies on a cycle, and `G - e` is connected with one face less
    have hnt : ¬ G.IsAcyclic := fun hac => by
      have h := (⟨hG, hac⟩ : G.IsTree).ncard_edgeSet_add_one
      omega
    obtain ⟨u, c, hc, e, he⟩ := exists_mem_cycle_of_not_isAcyclic hnt
    have he' : e ∈ G.edgeSet := c.edges_subset_edgeSet he
    have hnb : ¬ G.IsBridge e := fun hb => hb.notMem_edges_of_isCycle hc he
    have hG' : (G.deleteEdges {e}).Connected := hG.preconnected.connected_deleteEdges_of_not_isBridge hnb
    have hm1 : 1 ≤ m := by
      rw [← hm]; exact (ncard_pos (toFinite _)).2 ⟨e, he'⟩
    have hm' : (G.deleteEdges {e}).edgeSet.ncard = m - 1 := by
      rw [edgeSet_deleteEdges, ncard_sdiff_singleton_of_mem he', hm]
    have hfin := faces_finite_aux _ (G.deleteEdges {e}) (D.mono (G.deleteEdges_le {e})) rfl
    obtain ⟨-, hncard⟩ := D.faces_ncard_of_mem_cycle hc he hfin
    have := ih (m - 1) (by omega) _ (D.mono (G.deleteEdges_le {e})) hG' hm'
    rw [hncard]
    have hcast : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
    rw [hcast] at this
    push_cast
    linarith

/-- **Theorem 4.2.9** (Diestel, Euler's formula). A connected plane graph with `n` vertices, `m` edges and `ℓ` faces
has `n - m + ℓ = 2`. Diestel's proof: induction on `m`; for `m ≤ n - 1`, `G` is a tree with one face (Lemma 4.2.4);
otherwise an edge `e` lies on a cycle, `G - e` is connected, and it has one face less (`(∗)`). -/
theorem euler (hG : G.Connected) : (Nat.card V : ℤ) - G.edgeSet.ncard + D.faces.ncard = 2 :=
  euler_aux _ G D hG rfl

/-! ### Subgraphs, isomorphisms and the frontier -/

omit [Finite V] in
/-- The frontier edges are the edges of the boundary of the outer face. -/
theorem frontierEdges_eq_edgeSet_boundary : D.frontierEdges = (D.boundary D.outerFace).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | h u v => rw [Subgraph.mem_edgeSet]; rfl

omit [Finite V] in
/-- The drawing of a subgraph is its point set. -/
theorem points_restrict (H : G.Subgraph) : (D.restrict H).points = D.subgraphPoints H := by
  simp only [points, subgraphPoints, restrict, comap]
  congr 1
  · ext y
    simp
  · ext y
    simp only [mem_iUnion₂, exists_prop]
    constructor
    · rintro ⟨e, he, hy⟩
      exact ⟨e.map H.hom, by rw [Subgraph.edgeSet_coe] at he; exact he, hy⟩
    · rintro ⟨e, he, hy⟩
      induction e using Sym2.ind with
      | h a b =>
      have hab := Subgraph.mem_edgeSet.1 he
      exact ⟨s(⟨a, H.edge_vert hab⟩, ⟨b, H.edge_vert hab.symm⟩), hab, by simpa using hy⟩

omit [Finite V] in
/-- The outer face of the drawing of a subgraph is `subgraphOuterFace`. -/
theorem outerFace_restrict (H : G.Subgraph) : (D.restrict H).outerFace = D.subgraphOuterFace H := by
  rw [outerFace, points_restrict]
  rfl

omit [Finite V] in
/-- The drawing of a subgraph given by an injective homomorphism lies in that of `G`. -/
private theorem points_comap_subset {W : Type*} {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) :
    (D.comap f hf).points ⊆ D.points := by
  rintro y (⟨v, rfl⟩ | hy)
  · exact Or.inl (mem_range_self _)
  · obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
    exact Or.inr (mem_iUnion₂.2 ⟨e.map f, f.map_mem_edgeSet he, hy⟩)

omit [Finite V] in
/-- **Lemma 4.2.1 (i)** (Diestel), for any subgraph, given by an injective homomorphism: a face of `G` lies in a face
of the subgraph. -/
theorem exists_face_comap_superset {W : Type*} {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f)
    {F : Set ℂ} (hF : F ∈ D.faces) : ∃ F' ∈ (D.comap f hf).faces, F ⊆ F' :=
  exists_mem_regions_superset (D.points_comap_subset f hf) hF

/-- **Lemma 4.2.1 (ii)** (Diestel), for any subgraph, given by an injective homomorphism: a face of `G` whose frontier
lies in the subgraph is a face of the subgraph. -/
theorem mem_faces_comap {W : Type*} {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) {F : Set ℂ}
    (hF : F ∈ D.faces) (hH : frontier F ⊆ (D.comap f hf).points) : F ∈ (D.comap f hf).faces :=
  mem_regions_of_frontier_subset D.isClosed_points (D.points_comap_subset f hf) hF hH

omit [Finite V] in
/-- Mapping an edge along an isomorphism and back gives the edge. -/
private theorem map_symm_map {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') (x : Sym2 V) :
    (x.map e).map e.symm = x := by
  rw [Sym2.map_map, show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply, Sym2.map_id, id]

omit [Finite V] in
/-- Mapping an edge along the inverse of an isomorphism and back gives the edge. -/
private theorem map_map_symm {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') (x : Sym2 W) :
    (x.map e.symm).map e = x := by
  rw [Sym2.map_map, show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, Sym2.map_id, id]

omit [Finite V] in
/-- Transport along an isomorphism keeps the points of the drawing. -/
theorem points_map {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') : (D.map e).points = D.points := by
  apply Subset.antisymm (D.points_comap_subset _ _)
  rintro y (⟨v, rfl⟩ | hy)
  · exact Or.inl ⟨e v, by simp [comap]⟩
  · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    refine Or.inr (mem_iUnion₂.2 ⟨x.map e, e.toHom.map_mem_edgeSet hx, ?_⟩)
    change y ∈ (D.arc ((x.map e).map e.symm)).carrier
    rwa [map_symm_map]

omit [Finite V] in
/-- Transport along an isomorphism keeps the faces. -/
theorem faces_map {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') : (D.map e).faces = D.faces := by
  rw [faces, faces, points_map]

omit [Finite V] in
/-- Transport along an isomorphism keeps the outer face. -/
theorem outerFace_map {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') : (D.map e).outerFace = D.outerFace := by
  rw [outerFace, outerFace, points_map]

omit [Finite V] in
/-- Transport along an isomorphism moves the frontier edges along it. -/
theorem frontierEdges_map {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') :
    (D.map e).frontierEdges = Sym2.map e '' D.frontierEdges := by
  ext x
  simp only [frontierEdges, outerFace_map, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hsub⟩
    exact ⟨x.map e.symm, ⟨e.symm.toHom.map_mem_edgeSet hx, hsub⟩, map_map_symm e x⟩
  · rintro ⟨x, ⟨hx, hsub⟩, rfl⟩
    refine ⟨e.toHom.map_mem_edgeSet hx, ?_⟩
    change (D.arc ((x.map e).map e.symm)).carrier ⊆ _
    rwa [map_symm_map]

omit [Finite V] in
/-- Transport along an isomorphism moves the frontier vertices along it. -/
theorem frontierVerts_map {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') :
    (D.map e).frontierVerts = e '' D.frontierVerts := by
  ext v
  simp only [frontierVerts, outerFace_map, mem_image, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨e.symm v, h, e.apply_symm_apply v⟩
  · rintro ⟨w, hw, rfl⟩
    change D.pos (e.symm (e w)) ∈ _
    rwa [e.symm_apply_apply]

/-- An edge of a subgraph on the frontier of `G` is on the frontier of the drawing of the subgraph: the outer face of
`G` lies in a face of the subgraph (Lemma 4.2.1 (i)), unbounded, so in its outer face, and the edge, a part of the
subgraph, misses that face. -/
theorem arc_subset_frontier_subgraphOuterFace (H : G.Subgraph) {e : Sym2 V} (he : e ∈ H.edgeSet)
    (hf : e ∈ D.frontierEdges) : (D.arc e).carrier ⊆ frontier (D.subgraphOuterFace H) := by
  rw [← outerFace_restrict]
  obtain ⟨F', hF', hsub⟩ :=
    D.exists_face_comap_superset H.hom Subgraph.hom_injective D.outerFace_mem_faces
  have hF'o : F' = (D.restrict H).outerFace :=
    (D.restrict H).eq_outerFace_of_not_isBounded hF' fun hb => D.not_isBounded_outerFace (hb.subset hsub)
  have hcP : (D.arc e).carrier ⊆ (D.restrict H).points := by
    rw [points_restrict]
    exact fun y hy => Or.inr (mem_iUnion₂.2 ⟨e, he, hy⟩)
  intro y hy
  refine mem_frontier_of_mem_regions (D.restrict H).isClosed_points (D.restrict H).outerFace_mem_faces ?_
    fun h => subset_compl_of_mem_regions (D.restrict H).outerFace_mem_faces h (hcP hy)
  rw [← hF'o]
  exact closure_mono hsub (frontier_subset_closure (hf.2 hy))

end PlaneDrawing

end SimpleGraph
