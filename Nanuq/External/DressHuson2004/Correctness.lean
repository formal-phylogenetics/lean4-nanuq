module

public import Nanuq.External.DressHuson2004.Algorithm
public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork
public import Nanuq.Basic.Planar.Realization

/-!
# Dress, Huson 2004: the output of the Circular Network Algorithm

The graph that Algorithm 4 (`run`) returns, read as a simple graph with a rotation system (`IsReading`) and drawn in the
plane (`IsDrawing`).

## Definitions

* `IsReading`: the map of a state is the rotation system `R` of a simple graph `G` on `Fin n`, through a bijection of
  the darts, with the colours and labels of the state; every vertex of `G` has a dart.
* `IsDrawing`: a polygonal drawing `D` of `G` whose rotation system is read so, with the leaves on the outer face.
* `IsOuterLabeledPlaneSplitsGraph`: "We say that `G` is outer-labeled if all labeled vertices of `G` are of degree one
  and contained in the frontier of `G`", for a plane splits graph representing a set of splits (Section 4).
* `HasParallelogramFaces`: every bounded face is a parallelogram, "quadrilaterals with opposite sides sharing colors"
  (NANUQ's reading, lines 1434-1437).
* `outputSplits`: the splits `Σ = Σ^O ∪ Σ^I` that the output represents.

## Results

The hypotheses are those of Algorithm 4: an ordering `σ` of the `n ≥ 3` taxa for which the splits are
interval-realizable, and an order of processing (`IsProcessingOrder`).

* `exists_isReading`, `exists_isDrawing`: the output is a simple graph with a rotation system, and has a drawing.
* `theorem3`: **Theorem 3** ("Algorithm 4 is correct"): the output is a split network representing `Σ^O ∪ Σ^I`.
* `isPlanar_of_isReading`, `sameFace_of_isReading`, `degree_of_isReading`: its rotation system is planar, the leaves
  have degree one and their darts lie on one face.
* `isOuterLabeledPlaneSplitsGraph_of_isDrawing`: "Output: Outer-labeled plane splits graph `G` representing
  `Σ^I ∪ Σ^O`".
* `ncard_frontierEdges_of_isDrawing`: the frontier has `|Σ_c| + 2|Σ_i|` edges, `Σ_c` the splits compatible with all
  others and `Σ_i` the others.
* `hasParallelogramFaces_of_isDrawing`: "By construction, all bounded faces of the plane graph computed by Algorithm 4
  are parallelograms."
* `lemma3`: **Lemma 3**: "Any splits graph produced by Algorithm 4 has the minimum number of edges among all splits
  graphs whose bounded faces are parallelograms."
* `exists_isProcessingOrder`: an order of processing exists.

## What the source proves

The proof of Theorem 3 covers the isometric colouring only ("Claim: `G_t` is a splits graph with isometric coloring");
that every vertex is reached, the two components of each colour and the labels are left to the reader. Planarity, the
leaves on the outer face and the parallelograms are asserted "by construction", and the source proves Lemma 1 (the path
of Algorithm 2 is shortest and runs along the frontier) for them. The number of frontier edges is not in the source:
NANUQ uses it in the proof of Proposition 30 ("this minimal count is achieved by the splits graph output from the CNA",
lines 1411-1413). The proof of Lemma 3 counts the edges of the output (one rung of the ladder for each split
incompatible with the new one), and gives no argument for the other splits graphs.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004

open External.HusonRuppScornavacca2010 (IsSplitNetwork Split)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Reading the output -/

/-- The map of the state `st` is the rotation system `R` of the simple graph `G`, through the bijection `f` of the darts
of `G` with the darts of the map: `f` sends the next dart at a vertex to the next dart, and the reverse dart to the
reverse dart. Every vertex of `G` is the tail of a dart, so that `G` has no vertex besides those of the map. The colour
of each edge is that of its darts, and `λ(x) = lab x` is the tail of the dart of `f_x`. -/
structure IsReading (st : State X) {n : ℕ} (G : SimpleGraph (Fin n)) (R : G.RotationSystem)
    (col : Sym2 (Fin n) → Split X) (lab : X → Fin n) (f : G.Dart → ℕ) : Prop where
  injective : Function.Injective f
  range_eq : Set.range f = st.map.darts
  rot : ∀ d, f (R.rot d) = st.map.rot (f d)
  rev : ∀ d, f d.symm = st.map.rev (f d)
  support : ∀ v, ∃ d : G.Dart, d.fst = v
  color : ∀ d, st.color (f d) = some (col d.edge)
  leaf : ∀ x, ∃ d, f d = st.leaf x ∧ d.fst = lab x

/-- The polygonal drawing `D` of `G` draws the state `st`: its rotation system reads the map of `st`, and the face on
the right of the dart of each edge `f_x` leaving `λ(x)` is the outer face. -/
def IsDrawing (st : State X) {n : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Split X) (lab : X → Fin n)
    (D : G.PlaneDrawing) : Prop :=
  ∃ f : G.Dart → ℕ, IsReading st G D.rotationSystem col lab f ∧
    ∀ x, ∃ d, f d = st.leaf x ∧ D.dartFace d = D.outerFace

/-- The splits `Σ = Σ^O ∪ Σ^I` represented by the output, for the nontrivial splits `S`: those of `S` and the trivial
ones. -/
def outputSplits (S : Set (Split X)) : Set (Split X) := S ∪ {s | IsTrivialSplit s}

/-- **An outer-labeled plane splits graph representing `Σ`** (Section 4): a split network representing `Σ` (Section
3), drawn in the plane, whose labelled vertices "are of degree one and contained in the frontier of `G`". -/
structure IsOuterLabeledPlaneSplitsGraph {W : Type*} [Finite W] (S : Set (Split X)) (G : SimpleGraph W)
    (col : Sym2 W → Split X) (lab : X → W) (D : G.PlaneDrawing) : Prop where
  splitNetwork : IsSplitNetwork G col lab S
  degree : ∀ x, (G.neighborSet (lab x)).ncard = 1
  frontier : ∀ x, lab x ∈ D.frontierVerts

/-- Every bounded face is a parallelogram: its boundary is a cycle `a b c d` of four edges, the opposite edges of the
same colour. -/
def HasParallelogramFaces {W : Type*} [Finite W] (G : SimpleGraph W) (col : Sym2 W → Split X)
    (D : G.PlaneDrawing) : Prop :=
  ∀ F ∈ D.faces, F ≠ D.outerFace → ∃ a b c d : W, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d ∧
    (∀ u v, (D.boundary F).Adj u v ↔ s(u, v) = s(a, b) ∨ s(u, v) = s(b, c) ∨ s(u, v) = s(c, d) ∨ s(u, v) = s(d, a)) ∧
    col s(a, b) = col s(c, d) ∧ col s(b, c) = col s(d, a)

/-! ### The output -/

section Output

variable {σ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)} {L : List (Split X)}

/-- The nontrivial splits of a set can be ordered as Algorithm 4 orders them. -/
theorem exists_isProcessingOrder (σ : Fin (Fintype.card X) ≃ X) (S : Set (Split X)) :
    ∃ L, IsProcessingOrder σ S L := by
  sorry

variable (h3 : 3 ≤ Fintype.card X) (hσ : IsCircularFor σ S) (hL : IsProcessingOrder σ S L)
include h3 hσ hL

/-- The map that Algorithm 4 returns is the rotation system of a simple graph: no edge is a loop, no two edges join the
same two vertices. -/
theorem exists_isReading : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (R : G.RotationSystem)
    (col : Sym2 (Fin n) → Split X) (lab : X → Fin n) (f : G.Dart → ℕ), IsReading (run σ L) G R col lab f := by
  sorry

/-- **Theorem 3** (Algorithm 4 is correct): "Output: Outer-labeled plane splits graph `G` representing `Σ^I ∪ Σ^O`",
the split network part. The source's proof is by induction on the splits added: "the algorithm replaces the path `P` by
a 'ladder' of edges representing the new split `S_t`, pushing apart the two parts of the graph `G_{t-1}` that result
from cutting `G_{t-1}` along `P`", and it proves that the colouring stays isometric. -/
theorem theorem3 {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem} {col : Sym2 (Fin n) → Split X}
    {lab : X → Fin n} {f : G.Dart → ℕ} (hR : IsReading (run σ L) G R col lab f) :
    IsSplitNetwork G col lab (outputSplits S) := by
  sorry

/-- The rotation system of the output is planar: "a topological embedding of `G`", maintained by the algorithm. The
source gives no proof. Splitting a vertex and inserting an edge in two corners of one face keep the Euler genus
(`CombinatorialMap.eulerGenus_splitVertex`, `CombinatorialMap.eulerGenus_insertEdge`), and the star is planar. -/
theorem isPlanar_of_isReading {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {f : G.Dart → ℕ} (hR : IsReading (run σ L) G R col lab f) :
    R.IsPlanar := by
  sorry

/-- The darts of the edges `f_x` leaving the labelled vertices lie on one face of the output, its outer face. The
source gives no proof ("By construction, the path `P` runs anticlockwise along the frontier of `G`, skipping
intermediate leaf edges", proof of Lemma 1). -/
theorem sameFace_of_isReading {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {f : G.Dart → ℕ} (hR : IsReading (run σ L) G R col lab f)
    (x y : X) {d d' : G.Dart} (hd : f d = (run σ L).leaf x) (hd' : f d' = (run σ L).leaf y) :
    R.toMap.SameFace d d' := by
  sorry

/-- The labelled vertices of the output have degree one: Algorithm 3 changes only the inner vertices of the path. -/
theorem degree_of_isReading {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {f : G.Dart → ℕ} (hR : IsReading (run σ L) G R col lab f)
    (x : X) : (G.neighborSet (lab x)).ncard = 1 := by
  sorry

/-- The output has a drawing: its rotation system is planar and its graph connected, so a polygonal drawing induces it
with the face of the leaves outer (`SimpleGraph.RotationSystem.exists_planeDrawing`). -/
theorem exists_isDrawing : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Split X)
    (lab : X → Fin n) (D : G.PlaneDrawing), IsDrawing (run σ L) G col lab D := by
  sorry

/-- **The output is an outer-labeled plane splits graph representing `Σ^O ∪ Σ^I`** (Algorithm 4, Theorem 3). -/
theorem isOuterLabeledPlaneSplitsGraph_of_isDrawing {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing} (hD : IsDrawing (run σ L) G col lab D) :
    IsOuterLabeledPlaneSplitsGraph (outputSplits S) G col lab D := by
  sorry

/-- **The frontier of the output has `|Σ_c| + 2|Σ_i|` edges**, `Σ_c` the splits of `Σ = Σ^O ∪ Σ^I` compatible with all
the others and `Σ_i` the rest: a split compatible with all others colours one edge, a bridge, and each other split two
edges of the frontier. Not in the source; NANUQ uses it in the proof of Proposition 30 (lines 1411-1413). Algorithm 3
adds two frontier edges `f₁`, `f_g` of the new colour, one if `g = 1`, and the copy `e'_i` of each bridge `e_i` of the
path is a frontier edge. -/
theorem ncard_frontierEdges_of_isDrawing {n : ℕ} {G : SimpleGraph (Fin n)} {col : Sym2 (Fin n) → Split X}
    {lab : X → Fin n} {D : G.PlaneDrawing} (hD : IsDrawing (run σ L) G col lab D) :
    D.frontierEdges.ncard =
      {s | s ∈ outputSplits S ∧ ∀ t ∈ outputSplits S, s.Compatible t}.ncard +
        2 * {s | s ∈ outputSplits S ∧ ∃ t ∈ outputSplits S, ¬ s.Compatible t}.ncard := by
  sorry

/-- "By construction, all bounded faces of the plane graph computed by Algorithm 4 are parallelograms." The source gives
no further argument: each bounded face is a face `u_i, u_{i+1}, u'_{i+1}, u'_i` of a ladder, with the rungs `f_i`,
`f_{i+1}` of the same colour and `e'_i` of the colour of `e_i`, and later steps split it into faces of the same kind. -/
theorem hasParallelogramFaces_of_isDrawing {n : ℕ} {G : SimpleGraph (Fin n)} {col : Sym2 (Fin n) → Split X}
    {lab : X → Fin n} {D : G.PlaneDrawing} (hD : IsDrawing (run σ L) G col lab D) : HasParallelogramFaces G col D := by
  sorry

/-- **Lemma 3**: "Any splits graph produced by Algorithm 4 has the minimum number of edges among all splits graphs whose
bounded faces are parallelograms", among the plane splits graphs representing the same splits. The source's proof
counts the edges of the output ("the path `P` computed in Algorithm 4 contains precisely one edge for each processed
split `S_i` that is incompatible with the current split `S_t`"): `n + k + 2p` edges for `k` nontrivial splits with `p`
incompatible pairs. It gives no argument for the lower bound on the other graphs: in a plane splits graph whose bounded
faces are parallelograms, the edges of one colour and the faces between them form a chain from the outer face back to
it, a dual cycle of the bond (`External.HusonRuppScornavacca2010.theorem5_5_2`), two such chains of incompatible colours
cross in a face, and each face is the crossing of two chains. -/
theorem lemma3 {n : ℕ} {G : SimpleGraph (Fin n)} {col : Sym2 (Fin n) → Split X} {lab : X → Fin n}
    {D : G.PlaneDrawing} (hD : IsDrawing (run σ L) G col lab D) {m : ℕ} {G' : SimpleGraph (Fin m)}
    {col' : Sym2 (Fin m) → Split X} {lab' : X → Fin m} {D' : G'.PlaneDrawing}
    (hS' : IsSplitNetwork G' col' lab' (outputSplits S)) (hP' : HasParallelogramFaces G' col' D') :
    G.edgeSet.ncard ≤ G'.edgeSet.ncard := by
  sorry

end Output

end External.DressHuson2004
