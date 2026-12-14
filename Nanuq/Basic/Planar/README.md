# Plane graphs

The splits graphs of NANUQ are drawn in the plane, and its results on them reason about the frontier of the drawing:
the edges on the boundary of the unbounded face. Mathlib has neither plane graphs nor the Jordan curve theorem. These
modules build them, following Diestel, *Graph Theory*, Chapter 4, where arcs are polygonal, and do the combinatorial
work with rotation systems (Mohar and Thomassen, *Graphs on Surfaces*, Chapter 3), with a bridge between the two. They
import Mathlib and [`../Analysis/`](../Analysis). Their declarations sit in Mathlib's namespaces, under the objects they
are about (`Set`, `Complex`, `PolygonalArc`, `Polygon`, `SimpleGraph`, `SimpleGraph.PlaneDrawing`,
`SimpleGraph.RotationSystem`, `CombinatorialMap`, `Equiv.Perm`), with `PolygonalChain` for the chains of corners of
[`Arc/`](Arc) and `SimpleGraph.Blocks` for the ear decompositions; the steps used in one file only are private.

| Module | Contents | Source |
| --- | --- | --- |
| [`Arc.lean`](Arc.lean) | `PolygonalArc`, an arc given by its corners: `carrier`, `start`, `finish`, `inner` (the interior `P̊`), `startDir`, `reverse`, `ofSegment`; the interior is connected and dense in the arc (`PolygonalArc.isPreconnected_inner`, `PolygonalArc.carrier_subset_closure_inner`). `Polygon.IsSimple`, a simple polygon of Mathlib's `Polygon ℂ n`. Diestel's arcs and polygons as point sets, `Set.IsPolygonalArc`, `Set.IsPolygon`, `Set.IsSegmentUnion`, and the theorems that the presentations give exactly these sets (`PolygonalArc.isPolygonalArc`, `Set.IsPolygonalArc.exists_polygonalArc`, `Polygon.IsSimple.isPolygon`, `Set.IsPolygon.exists_isSimple`). `Set.regions`, the connected components, and their API (`Set.isOpen_of_mem_regions`, `Set.eq_of_mem_regions`, `IsPreconnected.subset_of_mem_regions`, `Set.frontier_subset_of_mem_regions`, `Set.mem_regions_of_frontier_subset`, ...); two points of an open set are in one component iff a polygonal arc in the set links them (`IsOpen.mem_connectedComponentIn_iff_polygonalArc`). A chain of segments contains an arc (`PolygonalArc.exists_of_chain`); two arcs with common ends form a polygon (`PolygonalArc.exists_isSimple_union`); the complement of a compact set has exactly one unbounded region (`IsCompact.existsUnique_not_isBounded`) | Diestel, Section 4.1; Lemma 4.2.1 for point sets |
| [`Jordan.lean`](Jordan.lean) | The Jordan curve theorem for polygons (`Polygon.IsSimple.regions_compl`, `Set.IsPolygon.regions_compl`) | Diestel, Theorem 4.1.1 |
| [`Theta.lean`](Theta.lean) | Three arcs with common ends (`PolygonalArc.regions_compl_theta`, `PolygonalArc.inner_inter_nonempty_theta`); an arc between two disjoint unions of segments (`PolygonalArc.diff_inner_mem_regions`) | Diestel, Lemmas 4.1.2 and 4.1.3 |
| [`Connectivity.lean`](Connectivity.lean) | `SimpleGraph.IsTwoConnected`; `SimpleGraph.Subgraph.IsMaximalTwoConnected`, a 2-connected block | Diestel, Section 1.4 |
| [`PlaneGraph.lean`](PlaneGraph.lean) | `SimpleGraph.PlaneDrawing`, a polygonal drawing of a simple graph: `points`, `subgraphPoints`, `faces`, `outerFace`, `boundary` (the subgraph `G[f]`); the frontier, `frontierEdges` and `frontierVerts`; drawings of subgraphs and transport along isomorphisms, `comap`, `restrict`, `mono`, `map`, `subgraphOuterFace`. The outer face is the only unbounded face; faces of subgraphs (`exists_face_mono_superset`, `mem_faces_mono`, `exists_face_comap_superset`, `mem_faces_comap`); edges and the frontiers of faces (`arc_subset_frontier_or_disjoint`, `exists_two_faces_of_mem_cycle`, `existsUnique_face_of_isBridge`); `subgraphPoints_boundary`; `faces_eq_of_isAcyclic`; `euler` | Diestel, Lemma 4.2.1, Lemma 4.2.2, Corollary 4.2.3, Proposition 4.2.4, Theorem 4.2.9 |
| [`Subgraph.lean`](Subgraph.lean) | Point sets of subgraphs: vertices and edges in the point set of a subgraph (`pos_mem_subgraphPoints_iff`, `carrier_subset_subgraphPoints_iff`, `boundary_eq_of_frontier_eq`), `isClosed_subgraphPoints`; the two regions of a cycle (`regions_cycle`); edges off a subgraph (`disjoint_inner_subgraphPoints`, `disjoint_carrier_subgraphPoints`); a walk from a region of the complement leaves it only along an edge to a vertex of the subgraph (`pos_mem_or_exists_adj_of_walk`); a bounded region misses the frontier (`pos_notMem_of_mem_frontierVerts`); a region of a chordless subgraph holding no vertex is a face (`mem_faces_of_mem_regions`) | Diestel, Theorem 4.1.1 |
| [`Blocks.lean`](Blocks.lean) | `exists_isCycle_boundary_eq`: in a 2-connected plane graph every face is bounded by a cycle; the frontier edges of `G` in a 2-connected block are none, or those of the block's own frontier, a cycle (`frontierEdges_block`, `exists_isCycle_frontierEdges_block`) | Diestel, Proposition 4.2.6 |
| [`CombinatorialMap.lean`](CombinatorialMap.lean) | `Equiv.Perm.firstReturn`, the permutation induced on a subset, and `Equiv.Perm.between`. `CombinatorialMap`: `rot`, `rev`, `face`, `dual`, `vertices`, `edges`, `faces`, `components`, `eulerChar`, `eulerGenus`, `IsPlanar`, `IsBridge`, `delete`, `contract`, `insertEdge`, `splitVertex`, `comap`. The genus is nonnegative (`eulerChar_le`); in a planar map an edge is a bridge iff its two darts lie on one face (`isBridge_iff_sameFace`); deletion and contraction do not increase the genus and compose (`eulerGenus_delete_le`, `eulerGenus_contract_le`, `delete_delete`, `contract_contract`, `contract_delete_comm`); their effect on vertices and faces (`sameVertex_delete_iff`, `sameFace_delete_iff`, `sameFace_delete_of_sameFace_iff`, `sameFace_delete_of_digon`, `sameFace_contract_iff`, `setOf_sameFace_contract`, `sameVertex_contract_iff`); inserting an edge in a face and splitting a vertex, the inverse operations, which the Circular Network Algorithm uses (`delete_insertEdge`, `contract_splitVertex`, `sameFace_insertEdge_iff`, `sameVertex_splitVertex_iff`, `eulerGenus_insertEdge`, `eulerGenus_splitVertex`) | Mohar and Thomassen, Chapter 3 (rotation systems, face traversal); the encoding as a pair of permutations and the operations are the formalization's own; Dress and Huson, Algorithm 3 |
| [`RotationSystem.lean`](RotationSystem.lean) | `SimpleGraph.RotationSystem`, `toMap`, `IsPlanar`, `map`; the vertices, edges and components of the map are those of the graph, isolated vertices aside (`vertices_ncard_toMap_eq`, `edges_ncard_toMap`, `components_ncard_toMap_add`); for a connected graph with at least two vertices, planar means `V - E + F = 2` (`isPlanar_iff`); bridges and faces (`isBridge_iff_sameFace`); a map with darts matching those of `G` comes from a rotation system of `G` (`exists_toMap_eq_comap`) | Mohar and Thomassen, Chapter 3 |
| [`FaceWalk.lean`](FaceWalk.lean) | `SimpleGraph.RotationSystem.faceWalk`, the closed walk around a face (`darts_faceWalk`, `mem_darts_faceWalk_iff`); in a planar rotation system of a 2-connected graph it is a cycle (`isCycle_faceWalk`); a closed walk leaves a set of vertices as often as it enters it (`SimpleGraph.Walk.countP_darts_out_eq_in`), so a face meets an edge cut separating two of its vertices, in pairs of darts (`exists_sameFace_fst_mem_snd_notMem`, `ncard_sameFace_out_eq_in`) | Mohar and Thomassen, Chapter 3 |
| [`Bridge.lean`](Bridge.lean) | The rotation system of a drawing (`dir`, `rotationSystem`), planar (`isPlanar_rotationSystem`); `dartFace d`, the face on the right of a dart; faces of the drawing and of the rotation system correspond (`dartFace_face`, `dartFace_eq_dartFace_iff`, `exists_dartFace_eq`), and so do the edges and vertices on their frontiers (`arc_subset_frontier_iff`, `boundary_adj_iff`, `pos_mem_frontier_iff`); the frontier is the outer face of the rotation system (`exists_dartFace_eq_outerFace`); the boundary of a face of a connected plane graph is connected (`boundary_connected`); the darts on a face bounded by the point set of a subgraph are those of its edges (`mem_edgeSet_of_dartFace_eq`, `exists_dartFace_eq_of_mem_edgeSet`), and the two darts of an edge of a cycle lie on different faces (`dartFace_ne_symm`); spanning subgraphs and isomorphisms (`mapDart_rot_rotationSystem_mono`, `rot_rotationSystem_map`) | |
| [`Realization.lean`](Realization.lean) | A planar rotation system of a connected graph is induced by a drawing, with any chosen face outer (`SimpleGraph.RotationSystem.exists_planeDrawing`) | |

## Representations

- **The plane is `ℂ`.** Its metric is the Euclidean one, and the anticlockwise order of directions at a point is the
  order of their arguments (`Complex.arg`), which defines the rotation system of a drawing.
- **Arcs and polygons are given by their corners.** A `PolygonalArc` lists its corners, distinct, with any two of its
  segments meeting only in common corners; a simple polygon is a `Polygon ℂ n` of Mathlib with the same condition on
  its sides. Proofs work with the corners: ray crossings, the first segment at an end. Diestel's definitions on point
  sets (a finite union of segments homeomorphic to `[0, 1]`, or to the circle) are stated too, and theorems say that
  the corner presentations give exactly these sets.
- **Regions are connected components.** For an open set of the plane they are Diestel's classes of points linked by
  arcs, by `IsOpen.mem_connectedComponentIn_iff_polygonalArc`.
- **A plane graph is a `SimpleGraph V` with a `PlaneDrawing`.** The fields are Diestel's conditions: injective vertex
  points, an arc per edge between the points of its ends, the interior of an arc missing the vertex points and the
  other arcs. Arcs are indexed by `Sym2 V`, so that the drawing of a spanning subgraph uses the same function.
- **Faces of a rotation system are orbits.** A `CombinatorialMap` is a pair of permutations of darts, a rotation
  `rot` and an involution `rev`, with faces the cycles of `rot * rev`. Loops and parallel edges are allowed, which
  contraction creates: contracting a colour class of a splits graph makes parallel edges. The points fixed by `rev`
  are not darts, so that deletion and contraction keep the type of darts, and insertion takes its new darts among
  them. The rotation system of a simple graph is a map on `G.Dart`; a map whose darts match those of a simple graph
  comes back to a rotation system of it (`exists_toMap_eq_comap`).

## Helper modules

Each main module keeps the steps of its proofs in a directory of the same name:
[`Arc/`](Arc) (chains of segments, their parametrization, cutting a curve at its nodes),
[`Jordan/`](Jordan) (the parity of ray crossings, the sectors at a point of a polygon),
[`Theta/`](Theta) (the local picture at an inner point of an arc; a grid in general position and the parity of
crossings for Lemma 4.1.3), [`PlaneGraph/`](PlaneGraph) (rays and sectors at an inner point of an edge, joining arcs),
[`Blocks/`](Blocks) (ear decompositions, Diestel's Proposition 3.1.1, in the direction used; arcs along paths; faces
of ear-built graphs; the enclosure of a block), [`CombinatorialMap/`](CombinatorialMap) (orbits of permutations and
their counts), [`Bridge/`](Bridge) (anticlockwise angles, the fans at a vertex and along an arc; the rotation as a
sorted cyclic order), [`Realization/`](Realization) (directions fixed in advance, corners in a face, routing around a
ray, the induction).

[`CombinatorialMap/Local.lean`](CombinatorialMap/Local.lean), which imports `CombinatorialMap.lean`, says at which
darts splitting a vertex and inserting an edge change the map: what the count of the Circular Network Algorithm
charges for them (`External.DressHuson2004.stepM`).

Where Diestel states a fact without proof (Section 4.1: "All these facts have (by now) easy and well-known proofs; see
the notes for sources"), the argument is the formalization's, or a classical one named as such (the parity of ray
crossings for the Jordan curve theorem); each docstring names its argument.

## References

- R. Diestel, *Graph Theory*, 5th edition, Graduate Texts in Mathematics 173, Springer, 2017. Section 1.4
  (connectivity), Sections 4.1 (topological prerequisites) and 4.2 (plane graphs).
- B. Mohar, C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001. Chapter 3 (rotation systems, the
  face traversal procedure, Euler's formula and genus).
- A. W. M. Dress, D. H. Huson, Constructing splits graphs, *IEEE/ACM Transactions on Computational Biology and
  Bioinformatics* 1(3), 2004, 109-115. Algorithm 3, which splits the vertices of a path of the frontier.
