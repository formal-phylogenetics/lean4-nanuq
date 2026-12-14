module

public import Nanuq.External.DressHuson2004.Algorithm
public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork
public import Nanuq.Basic.Planar.Realization
public import Nanuq.External.DressHuson2004.Correctness.Run
public import Nanuq.External.DressHuson2004.Correctness.Reading
public import Nanuq.External.DressHuson2004.Correctness.Order
public import Nanuq.External.DressHuson2004.Correctness.SplitNetwork
public import Nanuq.External.DressHuson2004.Correctness.EdgeBound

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

The hypotheses are those of Algorithm 4, an ordering `σ` of the taxa for which the splits are interval-realizable and
an order of processing (`IsProcessingOrder`), and `3 ≤ n` for the number `n` of taxa. Departure from the source:
Algorithm 4 puts no bound on `n`, but on two taxa the star of Algorithm 1 is not a splits graph: its two edges have the
same colour `{x₁} | {x₂}`, and the shortest path `λ(x₁), v₀, λ(x₂)` repeats it.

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

## The proofs

They follow the source's induction on the splits added: the invariant `CNA.Inv` holds for the star of Algorithm 1 and is
kept by each step (`CNA.inv_run`, `Nanuq/External/DressHuson2004/Correctness/Run.lean`). For the isometric colouring
the invariant carries the sides of the splits at each vertex (`CNA.Sides`), in place of the source's "clearly" and "by
induction" (the departure of `theorem3`). The output is then read as a simple graph (`CNA.exists_mapReading`), a split
network by the sides of its splits (`CNA.isSplitNetwork_of_sides`), and drawn by the realization theorem. The lower
bound of Lemma 3 is `CNA.ncard_add_ncard_incPairs_le`.

## What the source proves

The proof of Theorem 3 covers the isometric colouring only ("Claim: `G_t` is a splits graph with isometric coloring"),
and gives no argument for two of its steps, which it settles by "clearly" and "by induction"; that every vertex is
reached, the two components of each colour and the labels are left to the reader. Planarity, the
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

/-- The part of a reading that concerns the map. -/
theorem IsReading.toMapReading {st : State X} {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {f : G.Dart → ℕ} (h : IsReading st G R col lab f) :
    CNA.MapReading st.map G R f :=
  ⟨h.injective, h.range_eq, h.rot, h.rev⟩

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
    ∃ L, IsProcessingOrder σ S L :=
  CNA.exists_isProcessingOrder σ S

/-- The splits represented by the output are those of the invariant. -/
theorem outputSplits_eq_withTrivial (hL : IsProcessingOrder σ S L) :
    outputSplits S = CNA.withTrivial {s | s ∈ L} := by
  ext s
  simp only [outputSplits, CNA.withTrivial, Set.mem_union, Set.mem_ofPred_eq, hL.2.1 s]
  tauto

/-- No number from the counter on is a dart. -/
theorem rev_run_of_le {T : Set (Split X)} {st : State X} (hI : CNA.Inv σ T st) {k : ℕ} (hk : st.next ≤ k) :
    st.map.rev k = k := by
  by_contra h
  exact absurd (hI.lt_next k h) (not_lt.2 hk)

variable (h3 : 3 ≤ Fintype.card X) (hσ : IsCircularFor σ S) (hL : IsProcessingOrder σ S L)
include h3 hσ hL

/-- The map that Algorithm 4 returns is the rotation system of a simple graph: no edge is a loop, no two edges join the
same two vertices. -/
theorem exists_isReading : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (R : G.RotationSystem)
    (col : Sym2 (Fin n) → Split X) (lab : X → Fin n) (f : G.Dart → ℕ), IsReading (run σ L) G R col lab f := by
  have hI := CNA.inv_run h3 hσ hL
  obtain ⟨n, G, R, f, hM, hsupp⟩ := CNA.exists_mapReading hI.lt_next hI.no_loop hI.no_multi
  obtain ⟨c₀, -, -⟩ := hI.color_mem _ (hI.leaf_mem (σ ⟨0, by omega⟩))
  -- the colour of an edge is that of its darts, the label of `x` the tail of the dart `leaf x`
  let col : Sym2 (Fin n) → Split X := fun e =>
    if h : ∃ d : G.Dart, d.edge = e then ((run σ L).color (f h.choose)).getD c₀ else c₀
  let lab : X → Fin n := fun x => (hM.exists_eq (hI.leaf_mem x)).choose.fst
  refine ⟨n, G, R, col, lab, f, ⟨hM.injective, hM.range_eq, hM.rot, hM.rev, hsupp, fun d => ?_, fun x =>
    ⟨_, (hM.exists_eq (hI.leaf_mem x)).choose_spec, rfl⟩⟩⟩
  have hex : ∃ d' : G.Dart, d'.edge = d.edge := ⟨d, rfl⟩
  obtain ⟨c, hc, -⟩ := hI.color_mem _ (hM.mem_darts d)
  have hch : (run σ L).color (f hex.choose) = (run σ L).color (f d) := by
    rcases (SimpleGraph.dart_edge_eq_iff _ _).1 hex.choose_spec with h | h
    · rw [h]
    · rw [h, hM.rev, hI.color_rev _ (hM.mem_darts d)]
  simp only [col, dite_eq_left hex, hch, hc, Option.getD_some]

/-- **Theorem 3** (`ext:dresshuson_cna`, Algorithm 4 is correct): "Output: Outer-labeled plane splits graph `G`
representing `Σ^I ∪ Σ^O`", the split network part. The source's proof is by induction on the splits added: "the
algorithm replaces the path `P` by a 'ladder' of edges representing the new split `S_t`, pushing apart the two parts of
the graph `G_{t-1}` that result from cutting `G_{t-1}` along `P`", and the colouring stays isometric ("Claim: `G_t` is
a splits graph with isometric coloring"). For two vertices `v, w` "in the same connected component of `G_t`" (on one
side of `S_t`), "clearly `d_{G_t}(v, w) = |C_t(v, w)|`"; for `v, w` on the two sides, a shortest path of `G_{t-1}`
rerouted along `P`, with an edge of colour `S_t` inserted, is a shortest path of `G_t` of length `|C_t(v, w)|`; and
"by induction, no shortest path from `v` to `w` in `G_t` can use other colors".

Departure from the source: the source gives no argument for "clearly" and for "by induction". The induction here
carries the sides of the splits at each vertex (`CNA.Sides`, kept by `CNA.sides_step`). Every walk changes the sides by
the colours of its edges, so it has at least as many edges as splits separate its ends, and a walk with exactly that
many uses each of them once and no other colour: this takes the place of "by induction". Each step builds such a walk
between any two vertices: for two vertices on one side of `S_t`, a shortest walk of `G_{t-1}` moved to the copy, or a
walk along the path `P`, in place of "clearly"; for two vertices on the two sides, the source's construction. The split
network then follows from the sides (`CNA.isSplitNetwork_of_sides`). -/
theorem theorem3 {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem} {col : Sym2 (Fin n) → Split X}
    {lab : X → Fin n} {f : G.Dart → ℕ} (hR : IsReading (run σ L) G R col lab f) :
    IsSplitNetwork G col lab (outputSplits S) := by
  have hI := CNA.inv_run h3 hσ hL
  have hM := hR.toMapReading
  obtain ⟨Φ, hΦ⟩ := hI.sides
  choose dv hdv using hR.support
  obtain ⟨d₀, -, -⟩ := hR.leaf (σ ⟨0, by omega⟩)
  have : Nonempty (Fin n) := ⟨d₀.fst⟩
  -- the sides at a vertex are those at any of its darts
  have hΦv : ∀ d : G.Dart, Φ (f (dv d.fst)) = Φ (f d) := fun d =>
    CNA.phi_eq_of_sameVertex hΦ.rot (hM.mem_darts d) ((hM.sameVertex_iff _ _).2 (hdv _).symm)
  -- the colour of an edge is that of its darts
  have hcolor : ∀ d : G.Dart, (run σ L).color (f d) = some (col d.edge) := hR.color
  rw [outputSplits_eq_withTrivial hL]
  refine CNA.isSplitNetwork_of_sides (fun v => Φ (f (dv v))) (fun u v huv => ?_) (fun u v => ?_) (fun e he => ?_)
    (fun c hc => ?_) (fun c hc => ?_)
  · set d : G.Dart := ⟨(u, v), huv⟩
    have h1 : Φ (f (dv u)) = Φ (f d) := hΦv d
    have h2 : Φ (f (dv v)) = Φ (f d.symm) := hΦv d.symm
    show symmDiff (Φ (f (dv u))) (Φ (f (dv v))) = _
    rw [h1, h2, hR.rev, hΦ.rev _ (hM.mem_darts _), hcolor]
    simp [d]
  · obtain ⟨w, hw, hlen⟩ := hΦ.walk _ (hM.mem_darts (dv u)) _ (hM.mem_darts (dv v))
    obtain ⟨p, hp⟩ := hM.exists_walk (dv u) (dv v) hw
    refine ⟨p.copy (hdv u) (hdv v), ?_⟩
    rw [SimpleGraph.Walk.length_copy, ← hlen, ← hp, List.length_map, SimpleGraph.Walk.length_darts]
  · induction e using Sym2.ind with
    | h u v =>
      obtain ⟨c, hc, hcT⟩ := hI.color_mem _ (hM.mem_darts ⟨(u, v), he⟩)
      rw [hcolor] at hc
      exact Option.some_injective _ hc ▸ hcT
  · obtain ⟨k, hk, hkc⟩ := hI.exists_color hc
    obtain ⟨d, rfl⟩ := hM.exists_eq hk
    rw [hcolor] at hkc
    exact ⟨d.edge, d.edge_mem, Option.some_injective _ hkc⟩
  · refine ⟨awaySide σ c, CNA.awaySide_mem (by omega) σ c, fun x => ?_⟩
    obtain ⟨d, hd, hdl⟩ := hR.leaf x
    rw [← hdl, hΦv, hd, hΦ.leaf]
    exact and_iff_right hc

/-- The rotation system of the output is planar: "a topological embedding of `G`", maintained by the algorithm. The
source gives no proof. Splitting a vertex and inserting an edge in two corners of one face keep the Euler genus
(`CombinatorialMap.eulerGenus_splitVertex`, `CombinatorialMap.eulerGenus_insertEdge`), and the star is planar. -/
theorem isPlanar_of_isReading {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {f : G.Dart → ℕ} (hR : IsReading (run σ L) G R col lab f) :
    R.IsPlanar :=
  hR.toMapReading.isPlanar (fun _ hk => rev_run_of_le (CNA.inv_run h3 hσ hL) hk) (CNA.inv_run h3 hσ hL).planar

/-- The darts of the edges `f_x` leaving the labelled vertices lie on one face of the output, its outer face. The
source gives no proof ("By construction, the path `P` runs anticlockwise along the frontier of `G`, skipping
intermediate leaf edges", proof of Lemma 1). -/
theorem sameFace_of_isReading {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {f : G.Dart → ℕ} (hR : IsReading (run σ L) G R col lab f)
    (x y : X) {d d' : G.Dart} (hd : f d = (run σ L).leaf x) (hd' : f d' = (run σ L).leaf y) :
    R.toMap.SameFace d d' := by
  rw [← hR.toMapReading.sameFace_iff, hd, hd']
  exact (CNA.inv_run h3 hσ hL).sameFace_leaf x y

/-- The labelled vertices of the output have degree one ("all labeled vertices of `G` are of degree one", part of
"outer-labeled"). The source gives no proof. Algorithm 1 gives each labelled vertex one edge, and Algorithm 3 changes
only the inner vertices of the path, which are not labelled. -/
theorem degree_of_isReading {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {f : G.Dart → ℕ} (hR : IsReading (run σ L) G R col lab f)
    (x : X) : (G.neighborSet (lab x)).ncard = 1 := by
  obtain ⟨d, hd, hdl⟩ := hR.leaf x
  rw [← hdl]
  exact hR.toMapReading.ncard_neighborSet d (by rw [hd]; exact (CNA.inv_run h3 hσ hL).leaf_rot x)

/-- The output has a drawing: its rotation system is planar and its graph connected, so a polygonal drawing induces it
with the face of the leaves outer (`SimpleGraph.RotationSystem.exists_planeDrawing`). -/
theorem exists_isDrawing : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Split X)
    (lab : X → Fin n) (D : G.PlaneDrawing), IsDrawing (run σ L) G col lab D := by
  obtain ⟨n, G, R, col, lab, f, hR⟩ := exists_isReading h3 hσ hL
  have hG := (theorem3 h3 hσ hL hR).connected
  obtain ⟨d₀, hd₀, -⟩ := hR.leaf (σ ⟨0, by omega⟩)
  have : Nontrivial (Fin n) := ⟨⟨d₀.fst, d₀.snd, d₀.adj.ne⟩⟩
  obtain ⟨D, hDrot, hDout⟩ := R.exists_planeDrawing hG (isPlanar_of_isReading h3 hσ hL hR) d₀
  have hext : ∀ R₁ R₂ : G.RotationSystem, R₁.rot = R₂.rot → R₁ = R₂ := by
    rintro ⟨⟩ ⟨⟩ h
    cases h
    rfl
  have hDR := hext _ _ hDrot
  refine ⟨n, G, col, lab, D, f, hDR ▸ hR, fun x => ?_⟩
  obtain ⟨d, hd, -⟩ := hR.leaf x
  refine ⟨d, hd, ?_⟩
  rw [← hDout, D.dartFace_eq_dartFace_iff hG, hDR]
  exact sameFace_of_isReading h3 hσ hL hR x _ hd hd₀

/-- **The output is an outer-labeled plane splits graph representing `Σ^O ∪ Σ^I`** (Algorithm 4, Theorem 3). -/
theorem isOuterLabeledPlaneSplitsGraph_of_isDrawing {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing} (hD : IsDrawing (run σ L) G col lab D) :
    IsOuterLabeledPlaneSplitsGraph (outputSplits S) G col lab D := by
  obtain ⟨f, hR, hout⟩ := hD
  refine ⟨theorem3 h3 hσ hL hR, degree_of_isReading h3 hσ hL hR, fun x => ?_⟩
  obtain ⟨d, hd, hdl⟩ := hR.leaf x
  obtain ⟨d', hd', hout'⟩ := hout x
  obtain rfl : d' = d := hR.injective (hd'.trans hd.symm)
  rw [← hdl]
  exact (D.pos_mem_frontier_iff D.outerFace_mem_faces ⟨d'.snd, d'.adj⟩).2 ⟨d', rfl, hout'⟩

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
  obtain ⟨f, hR, hout⟩ := hD
  have hI := CNA.inv_run h3 hσ hL
  have hM := hR.toMapReading
  set M := (run σ L).map
  -- the frontier edges are those with a dart on the face of the map of `leaf x₁`
  obtain ⟨d₀, hd₀, hd₀out⟩ := hout (σ ⟨0, by omega⟩)
  have h0 : leafAt σ (run σ L) 0 = f d₀ := by rw [leafAt, dite_eq_left (by omega : 0 < Fintype.card X), hd₀]
  rw [hM.frontierEdges_eq (theorem3 h3 hσ hL hR).connected hd₀out, outputSplits_eq_withTrivial hL,
    ← hI.ncard_outerEdges, h0]
  -- an edge `d.edge` goes to the pair `{f d, rev (f d)}` of its darts in the map
  let φ : Sym2 (Fin n) → Set ℕ := fun e => {k | ∃ d : G.Dart, d.edge = e ∧ f d = k}
  have hφ : ∀ d : G.Dart, φ d.edge = {f d, M.rev (f d)} := by
    intro d
    ext k
    simp only [φ, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d', hd', rfl⟩
      rcases (SimpleGraph.dart_edge_eq_iff _ _).1 hd' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hM.rev _)
    · rintro (rfl | rfl)
      · exact ⟨d, rfl, rfl⟩
      · exact ⟨d.symm, d.edge_symm, hM.rev d⟩
  have hinj : Set.InjOn φ {e | ∃ d : G.Dart, d.edge = e ∧ M.SameFace (f d₀) (f d)} := by
    rintro _ ⟨d, rfl, -⟩ _ ⟨d', rfl, -⟩ h
    rw [hφ, hφ] at h
    have hd : f d ∈ ({f d', M.rev (f d')} : Set ℕ) := h ▸ Set.mem_insert _ _
    rcases hd with hd | hd
    · rw [hR.injective hd]
    · rw [← hM.rev] at hd
      rw [hR.injective hd, SimpleGraph.Dart.edge_symm]
  rw [← hinj.ncard_image]
  congr 1
  ext E
  constructor
  · rintro ⟨_, ⟨d, rfl, hd⟩, rfl⟩
    exact ⟨f d, hM.mem_darts d, hd, hφ d⟩
  · rintro ⟨k, hk, hsf, rfl⟩
    obtain ⟨d, rfl⟩ := hM.exists_eq hk
    exact ⟨d.edge, ⟨d, rfl, hsf⟩, hφ d⟩

/-- "By construction, all bounded faces of the plane graph computed by Algorithm 4 are parallelograms." The source gives
no further argument. The argument is the formalization's, by induction on the splits added
(`Nanuq/External/DressHuson2004/Correctness/StepFaces.lean`): each step carries the bounded faces of the map before it
over to the map after it unchanged, and adds the faces `u_i, u_{i+1}, u'_{i+1}, u'_i` of its ladder, with the rungs
`f_i`, `f_{i+1}` of the new colour and `e_i`, `e'_i` of one colour. -/
theorem hasParallelogramFaces_of_isDrawing {n : ℕ} {G : SimpleGraph (Fin n)} {col : Sym2 (Fin n) → Split X}
    {lab : X → Fin n} {D : G.PlaneDrawing} (hD : IsDrawing (run σ L) G col lab D) : HasParallelogramFaces G col D := by
  obtain ⟨f, hR, hout⟩ := hD
  have hI := CNA.inv_run h3 hσ hL
  have hM := hR.toMapReading
  have hG := (theorem3 h3 hσ hL hR).connected
  obtain ⟨d₀, hd₀, hd₀out⟩ := hout (σ ⟨0, by omega⟩)
  have h0 : leafAt σ (run σ L) 0 = f d₀ := by rw [leafAt, dite_eq_left (by omega : 0 < Fintype.card X), hd₀]
  have : Nontrivial (Fin n) := ⟨⟨d₀.fst, d₀.snd, d₀.adj.ne⟩⟩
  intro F hF hFo
  -- a bounded face is on the right of a dart `d`, off the outer face of the map
  obtain ⟨d, rfl⟩ := D.exists_dartFace_eq hG hF
  set τ := D.rotationSystem.toMap.face
  have hτ : ∀ i : ℕ, f ((τ ^ i) d) = ((run σ L).map.face ^ i) (f d) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hM.face_apply, ih, pow_succ', Equiv.Perm.mul_apply]
  have hq : CNA.IsQuad (run σ L) (f d) := by
    refine hI.bounded _ (hM.mem_darts d) fun h => hFo ?_
    rw [h0, hM.sameFace_iff, ← D.dartFace_eq_dartFace_iff hG] at h
    rw [← h, hd₀out]
  -- `CNA.Inv.bounded`: the parallelogram of `d` and its successors on the face
  obtain ⟨h4, hc2, hc3, -, hv2, hv3⟩ := hq
  rw [← hτ 4] at h4
  rw [← hτ 2] at hc2 hv2
  have hτ1 : f (τ d) = (run σ L).map.face (f d) := by simpa using hτ 1
  rw [← hτ 3, ← hτ1] at hc3 hv3
  have e2 : (τ ^ 2) d = τ (τ d) := by rw [pow_two, Equiv.Perm.mul_apply]
  have e3 : (τ ^ 3) d = τ (τ (τ d)) := by rw [pow_succ', Equiv.Perm.mul_apply, e2]
  have h4' : τ (τ (τ (τ d))) = d := by
    rw [← e3, ← Equiv.Perm.mul_apply, ← pow_succ']
    exact hR.injective h4
  rw [e2] at hc2 hv2
  rw [e3] at hc3 hv3
  -- the darts of the face are `d, τ d, τ² d, τ³ d`, each leaving the head of the previous one
  have hedge : ∀ x : G.Dart, x.edge = s(x.fst, (τ x).fst) := fun x => by
    rw [SimpleGraph.RotationSystem.fst_face_toMap]
    rfl
  have hadj : ∀ x : G.Dart, G.Adj x.fst (τ x).fst := fun x => by
    rw [SimpleGraph.RotationSystem.fst_face_toMap]
    exact x.adj
  have hface : ∀ d' : G.Dart, D.rotationSystem.toMap.SameFace d d' ↔ ∃ i < 4, (τ ^ i) d = d' := by
    intro d'
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k = k % 4 + 4 * (k / 4) := by omega
      have hm : (τ ^ (4 * (k / 4))) d = d := by
        rw [zpow_mul]
        exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by exact_mod_cast hR.injective h4) _
      refine ⟨(k % 4).toNat, by omega, ?_⟩
      rw [hk, zpow_add, Equiv.Perm.mul_apply, hm, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      congr 2
      omega
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, by rw [zpow_natCast]⟩
  have hlast : s((τ (τ (τ d))).fst, d.fst) = (τ (τ (τ d))).edge := by rw [hedge, h4']
  refine ⟨d.fst, (τ d).fst, (τ (τ d)).fst, (τ (τ (τ d))).fst, hadj _, hadj _, hadj _,
    by simpa only [h4'] using hadj (τ (τ (τ d))),
    fun h => hv2 ((hM.sameVertex_iff _ _).2 h), fun h => hv3 ((hM.sameVertex_iff _ _).2 h), fun u v => ?_, ?_, ?_⟩
  · rw [hM.boundary_adj_iff hG]
    simp only [hM.sameFace_iff, hface]
    constructor
    · rintro ⟨_, he, i, hi, rfl⟩
      rw [← he, hlast, ← hedge, ← hedge, ← hedge]
      interval_cases i
      · exact Or.inl (by rw [pow_zero, Equiv.Perm.one_apply])
      · exact Or.inr (Or.inl (by rw [pow_one]))
      · exact Or.inr (Or.inr (Or.inl (by rw [e2])))
      · exact Or.inr (Or.inr (Or.inr (by rw [e3])))
    · rw [hlast, ← hedge, ← hedge, ← hedge]
      rintro (h | h | h | h)
      · exact ⟨d, h.symm, 0, by norm_num, by rw [pow_zero, Equiv.Perm.one_apply]⟩
      · exact ⟨τ d, h.symm, 1, by norm_num, by rw [pow_one]⟩
      · exact ⟨τ (τ d), h.symm, 2, by norm_num, e2⟩
      · exact ⟨τ (τ (τ d)), h.symm, 3, by norm_num, e3⟩
  · rw [hR.color, hR.color] at hc2
    rw [← hedge, ← hedge]
    exact (Option.some_injective _ hc2).symm
  · rw [hR.color, hR.color] at hc3
    rw [hlast, ← hedge]
    exact (Option.some_injective _ hc3).symm

/-- **Lemma 3**: "Any splits graph produced by Algorithm 4 has the minimum number of edges among all splits graphs whose
bounded faces are parallelograms", among the plane splits graphs representing the same splits. The source's proof
counts the edges of the output ("the path `P` computed in Algorithm 4 contains precisely one edge for each processed
split `S_i` that is incompatible with the current split `S_t`"): `n + k + 2p` edges for `k` nontrivial splits with `p`
incompatible pairs. It gives no argument for the lower bound on the other graphs; the argument is the formalization's
(`CNA.ncard_add_ncard_incPairs_le`): in a plane splits graph whose bounded faces are parallelograms, the ends on one
side of the edges of one colour are joined through such ends by the faces between these edges
(`CNA.reachable_colorEnds`), and lie on both sides of each split incompatible with that colour, so a spanning tree of
them has an edge for each such split, and the colour colours one edge more than the splits incompatible with it
(`CNA.card_colorClass_ge`). -/
theorem lemma3 {n : ℕ} {G : SimpleGraph (Fin n)} {col : Sym2 (Fin n) → Split X} {lab : X → Fin n}
    {D : G.PlaneDrawing} (hD : IsDrawing (run σ L) G col lab D) {m : ℕ} {G' : SimpleGraph (Fin m)}
    {col' : Sym2 (Fin m) → Split X} {lab' : X → Fin m} {D' : G'.PlaneDrawing}
    (hS' : IsSplitNetwork G' col' lab' (outputSplits S)) (hP' : HasParallelogramFaces G' col' D') :
    G.edgeSet.ncard ≤ G'.edgeSet.ncard := by
  obtain ⟨f, hR, -⟩ := hD
  have hI := CNA.inv_run h3 hσ hL
  have h2 := hR.toMapReading.two_mul_ncard_edgeSet
  rw [hI.ncard_darts, ← CNA.incPairs_withTrivial, ← outputSplits_eq_withTrivial hL] at h2
  have := CNA.ncard_add_ncard_incPairs_le hS' hP'
  omega

end Output

end External.DressHuson2004
