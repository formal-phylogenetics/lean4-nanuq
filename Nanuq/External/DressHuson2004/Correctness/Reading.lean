module

public import Nanuq.External.DressHuson2004.Correctness.Walks
public import Nanuq.External.DressHuson2004.Correctness.Finite
public import Nanuq.Basic.Planar.Bridge

/-!
# Reading a map on `ℕ` as a simple graph

`MapReading M G R f`: the map `M` on `ℕ` is the rotation system `R` of the simple graph `G` on `Fin n`, through the
bijection `f` of the darts of `G` with those of `M` (the part of `IsReading` of `Correctness.lean` that concerns the
map). A map without loops and parallel edges, with finitely many darts, has such a reading, every vertex of `G` having
a dart (`exists_mapReading`); and the vertices, faces, walks, cycles, degrees, edges and planarity of `M` are those of
`G` and `R`. With a drawing of `G` inducing `R`, the frontier edges are the edges with a dart on the face of the map
that is the outer face (`SimpleGraph.PlaneDrawing.exists_dartFace_eq_outerFace`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

/-- The map `M` on `ℕ` is the rotation system `R` of the simple graph `G`, through the bijection `f` of the darts of
`G` with the darts of `M`: `f` sends the next dart at a vertex to the next dart, and the reverse dart to the reverse
dart. -/
structure MapReading (M : CombinatorialMap ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (R : G.RotationSystem)
    (f : G.Dart → ℕ) : Prop where
  injective : Function.Injective f
  range_eq : Set.range f = M.darts
  rot : ∀ d, f (R.rot d) = M.rot (f d)
  rev : ∀ d, f d.symm = M.rev (f d)

variable {M : CombinatorialMap ℕ}

/-- **A map without loops and parallel edges is the rotation system of a simple graph**: its vertices are the orbits
of the rotation, numbered by `Fin n`, two of them adjacent when an edge joins them, and every vertex has a dart. -/
theorem exists_mapReading {N : ℕ} (hN : ∀ k ∈ M.darts, k < N)
    (hloop : ∀ k ∈ M.darts, ¬ M.SameVertex k (M.rev k))
    (hmulti : ∀ k ∈ M.darts, ∀ k' ∈ M.darts, M.SameVertex k k' → M.SameVertex (M.rev k) (M.rev k') → k = k') :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (R : G.RotationSystem) (f : G.Dart → ℕ),
      MapReading M G R f ∧ ∀ v, ∃ d : G.Dart, d.fst = v := by
  sorry

namespace MapReading

variable {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem} {f : G.Dart → ℕ}

/-- The image of a dart is a dart. -/
theorem mem_darts (h : MapReading M G R f) (d : G.Dart) : f d ∈ M.darts := by
  sorry

/-- Every dart of the map is the image of a dart. -/
theorem exists_eq (h : MapReading M G R f) {k : ℕ} (hk : k ∈ M.darts) : ∃ d, f d = k := by
  sorry

/-- The face permutation of the map is that of the rotation system. -/
theorem face_apply (h : MapReading M G R f) (d : G.Dart) : f (R.toMap.face d) = M.face (f d) := by
  sorry

/-- Two darts are at one vertex of the map iff they leave one vertex of the graph. -/
theorem sameVertex_iff (h : MapReading M G R f) (d d' : G.Dart) : M.SameVertex (f d) (f d') ↔ d.fst = d'.fst := by
  sorry

/-- The faces of the map are those of the rotation system. -/
theorem sameFace_iff (h : MapReading M G R f) (d d' : G.Dart) : M.SameFace (f d) (f d') ↔ R.toMap.SameFace d d' := by
  sorry

/-- The rotation system is planar when the map read on `Fin N` is (`CombinatorialMap.isPlanar_comap_iff`). -/
theorem isPlanar (h : MapReading M G R f) {N : ℕ} (hN : ∀ k, N ≤ k → M.rev k = k) (hM : (toFin M N).IsPlanar) :
    R.IsPlanar := by
  sorry

/-- The graph has half as many edges as the map has darts. -/
theorem two_mul_ncard_edgeSet (h : MapReading M G R f) : 2 * G.edgeSet.ncard = M.darts.ncard := by
  sorry

/-- A dart alone at its vertex leaves a vertex of degree one. -/
theorem ncard_neighborSet (h : MapReading M G R f) (d : G.Dart) (hrot : M.rot (f d) = f d) :
    (G.neighborSet d.fst).ncard = 1 := by
  sorry

/-- A walk of the map is the image of a walk of the graph. -/
theorem exists_walk (h : MapReading M G R f) (d₀ d₁ : G.Dart) {w : List ℕ} (hw : DartWalk M (f d₀) w (f d₁)) :
    ∃ p : G.Walk d₀.fst d₁.fst, p.darts.map f = w := by
  sorry

/-- A cycle of the map is the image of a cycle of the graph. -/
theorem exists_isCycle (h : MapReading M G R f) {w : List ℕ} (hw : DartCycle M w) :
    ∃ (u : Fin n) (c : G.Walk u u), c.IsCycle ∧ c.darts.map f = w := by
  sorry

/-- In a planar rotation system, an edge whose two darts lie on one face is a bridge
(`SimpleGraph.RotationSystem.isBridge_iff_sameFace`). -/
theorem isBridge (h : MapReading M G R f) (hR : R.IsPlanar) (d : G.Dart) (hd : M.SameFace (f d) (M.rev (f d))) :
    G.IsBridge d.edge := by
  sorry

/-! ### Drawings -/

variable {D : G.PlaneDrawing}

/-- The frontier edges of a drawing inducing the map are the edges with a dart on the face of the map of a dart `d₀`
whose face on the right is the outer face (`SimpleGraph.PlaneDrawing.exists_dartFace_eq_outerFace`). -/
theorem frontierEdges_eq (h : MapReading M G D.rotationSystem f) (hG : G.Connected) {d₀ : G.Dart}
    (hd₀ : D.dartFace d₀ = D.outerFace) :
    D.frontierEdges = {e | ∃ d : G.Dart, d.edge = e ∧ M.SameFace (f d₀) (f d)} := by
  sorry

/-- The frontier vertices of a drawing inducing the map are the tails of the darts on the face of the map of a dart
`d₀` whose face on the right is the outer face. -/
theorem frontierVerts_eq (h : MapReading M G D.rotationSystem f) (hG : G.Connected) {d₀ : G.Dart}
    (hd₀ : D.dartFace d₀ = D.outerFace) :
    D.frontierVerts = {v | ∃ d : G.Dart, d.fst = v ∧ M.SameFace (f d₀) (f d)} := by
  sorry

/-- The edges of the boundary of the face on the right of a dart `d` are those with a dart on the face of the map of
`f d` (`SimpleGraph.PlaneDrawing.boundary_adj_iff`). -/
theorem boundary_adj_iff (h : MapReading M G D.rotationSystem f) (hG : G.Connected) (d : G.Dart) (u v : Fin n) :
    (D.boundary (D.dartFace d)).Adj u v ↔ ∃ d' : G.Dart, d'.edge = s(u, v) ∧ M.SameFace (f d) (f d') := by
  sorry

end MapReading

end External.DressHuson2004.CNA
