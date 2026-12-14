module

public import Nanuq.SplitsGraphs.Corollary31
public import Nanuq.SplitsGraphs.Lemma33

/-!
# Reading `N⁻` off the frontier: Theorem 34

* `subdivide`: the subdivision of a graph, each edge `e` replaced by a path of `len e` edges.
* `ContractedVertex`, `DartGapAt`, `dartLength`, `dartGraph`: **the graph of Theorem 34**, obtained from `N⁻` by
  contracting its 2- and 3-cycles (and suppressing the vertices of degree two, as `N_c⁻` of Lemma 25), undirecting the
  hybrid edges of its 4-cycles, and replacing each `m`-cycle, `m ≥ 5`, by the frontier of an `m`-dart with the point at
  the hybrid node: `N_c^u` (`contractedUnderlying`) with the edge from the `i`-th to the next attachment of a cycle of
  size `m ≥ 4` subdivided into `dartGap m i` edges.
* `hybridMarks`, `ReducedIso`: the network "obtained from `N⁻` by suppressing 2- and 3-cycles and undirecting 4-cycles"
  (Corollary 35) up to isomorphism: `N_c^u` with the hybrid nodes of its cycles of size at least 5.
* `dartLength_eq`: the length of a subdivided edge does not depend on the order chosen around the cycle.
* `theorem34_blobs`: the step of the proof of Theorem 34 matching the blobs of a frontier-minimal splits graph with the
  cycles of `N⁻` of size at least 4 (lines 1583-1597).
* `theorem34`: **Theorem 34** (`thm:splitsgraphinterp`).
* `reverse_interp`: the remark `cl:reverse-interp` (lines 1639-1650), Theorem 34 "in reverse".

## Representations

* **The graph of Theorem 34 is built from `N_c^u`.** Step 1 of the theorem, "contract any 2- and 3-cycles", must
  suppress the vertices of degree two that the contraction of a 2-cycle leaves, as Lemma 25's `N_c⁻` does: the two edges
  at such a vertex have the same split, which a frontier-minimal splits graph colours on a single edge. The proof starts
  from this reading ("By Lemma 25, we may assume `N⁻` has no 2- or 3-cycles", line 1579). Step 2 is the undirected
  graph; the gaps of a 4-cycle are `1, 1, 1, 1`.
* **"Replace any `m`-cycle with the frontier of an `m`-dart"** is a subdivision: the corners of the dart are the
  attachments of the cycle, in their order around it, the point at the hybrid node, and the `m` cut edges at the cycle
  stay at the same attachments. The gaps are symmetric, `dartGap m i = dartGap m (m - 1 - i)`, so the direction around
  the cycle does not matter (`dartLength_eq`).
* **The frontier of a splits graph is the boundary of the outer face**, `D.boundary D.outerFace`: its vertices are the
  frontier vertices and its edges the frontier edges (`SimpleGraph.PlaneDrawing.frontierEdges_eq_edgeSet_boundary`).
  Theorem 34 is a label-preserving isomorphism of this graph with `dartGraph`.

## Figure 6

Figure 6 (`cl:fig-nanuq`, lines 1615-1628) draws a network with a 4-cycle, a 5-cycle and a 6-cycle, and its
frontier-minimal splits graph with "a 4-cycle, a 5-dart, and a 6-dart, arising from the 4-, 5-, and 6-cycles of `N⁻`".
The network is given only as a picture; the claim is Theorem 34 on it, and its general form is `theorem34_blobs` with
`theorem34`. It is not formalized on the pictured network.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Subdivisions -/

/-- **The subdivision** of `G` in which each edge `e` becomes a path of `len e` edges, one when `len e ≤ 1`: the new
vertices on `e` are the pairs `(e, j)`, `0 < j < len e`, the vertex `(e, j)` at `j` edges from the end
`(Quot.out e).1` of `e`. -/
def subdivide {W : Type*} (G : SimpleGraph W) (len : Sym2 W → ℕ) :
    SimpleGraph (W ⊕ {p : Sym2 W × ℕ // p.1 ∈ G.edgeSet ∧ 0 < p.2 ∧ p.2 < len p.1}) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl u, .inl v => G.Adj u v ∧ len s(u, v) ≤ 1
    | .inl u, .inr p => (p.1.2 = 1 ∧ u = (Quot.out p.1.1).1) ∨ (p.1.2 + 1 = len p.1.1 ∧ u = (Quot.out p.1.1).2)
    | .inr p, .inr p' => p.1.1 = p'.1.1 ∧ p'.1.2 = p.1.2 + 1
    | .inr _, .inl _ => False

/-! ### The graph of Theorem 34 -/

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The vertices of `N_c^u` (`contractedUnderlying`): the classes of the vertices of `N⁻` under the contraction of its
2- and 3-cycles, but those of degree two. -/
abbrev ContractedVertex (N : RootedNetwork V E X) :=
  {w : Quartet.TildeV N univ // Allman2023.nodeDegree (Quartet.tildeGraph N univ) w ≠ 2}

/-- The edge `e` of `N_c^u` joins the attachments `b i` and `b (i + 1)` of a cycle of `N⁻` of size `m ≥ 4`, ordered
around it from its hybrid node `b 0` (`CycleOrder`), and `g = dartGap m i` is the number of edges of the `m`-dart
between the corners `X_i` and `X_{i+1}`. -/
def DartGapAt (N : RootedNetwork V E X) (e : Sym2 (ContractedVertex N)) (g : ℕ) : Prop :=
  ∃ h ∈ bigCycles N, ∃ (m : ℕ) (_ : NeZero m) (b : Fin m → V) (P : Fin m → List (E × V)) (t : Fin m → E),
    minusCycleSize N h = m ∧ CycleOrder N h m b P t ∧
      ∃ (i : Fin m) (u w : ContractedVertex N), u.1.1 = Quot.mk _ (b i) ∧ w.1.1 = Quot.mk _ (b (i + 1)) ∧
        e = s(u, w) ∧ g = dartGap m i

/-- The number of edges replacing the edge `e` of `N_c^u`: its dart gap on a cycle of size at least `4`
(`dartLength_eq`), and `1` off these cycles. -/
def dartLength (N : RootedNetwork V E X) (e : Sym2 (ContractedVertex N)) : ℕ := max 1 (sInf {g | DartGapAt N e g})

/-- The vertices of the graph of Theorem 34: those of `N_c^u`, and the new vertices of the darts. -/
abbrev DartVertex {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) :=
  ContractedVertex N ⊕
    {p : Sym2 (ContractedVertex N) × ℕ // p.1 ∈ (contractedUnderlying hN hX).graph.edgeSet ∧ 0 < p.2 ∧
      p.2 < dartLength N p.1}

/-- **The graph of Theorem 34** (`thm:splitsgraphinterp`, lines 1566-1574), "obtained from `N⁻` by the following steps:
1. Contract any 2- and 3-cycles, 2. Undirect the hybrid edges in any 4-cycles, 3. Replace any `m`-cycle, `m ≥ 5`, with
the frontier of an `m`-dart so that the point is at the hybrid node and with the `m` cut edges incident to the cycle
connected to the corners of the dart in the same circular ordering as in the cycle": `N_c^u` with each edge of a cycle
of size `m ≥ 4` subdivided into the gap of the dart between its ends. -/
def dartGraph {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) :
    SimpleGraph (DartVertex hN hX) :=
  subdivide (contractedUnderlying hN hX).graph (dartLength N)

/-- The vertex of the taxon `x` in the graph of Theorem 34: its leaf in `N_c^u`. -/
def dartLeaf {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) (x : X) :
    DartVertex hN hX :=
  Sum.inl ((contractedUnderlying hN hX).leaf x)

/-- The hybrid nodes of the cycles of `N⁻` of size at least `5`, as vertices of `N_c^u`. -/
def hybridMarks (N : RootedNetwork V E X) : Set (ContractedVertex N) :=
  {w | ∃ h, IsMinusCycle N h ∧ 5 ≤ minusCycleSize N h ∧ w.1.1 = Quot.mk _ h}

/-- **The networks obtained from `N⁻` and `N'⁻` "by suppressing 2- and 3-cycles and undirecting 4-cycles" are
isomorphic** (Corollary 35): an isomorphism of `N_c^u` and `N'_c^u` that keeps the taxa and sends the hybrid nodes of
the cycles of size at least `5` to those of `N'`. In `N⁻` the edges of a cycle at its hybrid node are its two hybrid
edges, directed to it, and the other edges are undirected, so the marks carry the directions that remain. -/
def ReducedIso {V' E' : Type*} [Fintype V'] [Fintype E'] {N : RootedNetwork V E X} {N' : RootedNetwork V' E' X}
    (hN : N.IsPhylogenetic) (hN' : N'.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) : Prop :=
  ∃ φ : (contractedUnderlying hN hX).graph ≃g (contractedUnderlying hN' hX).graph,
    (∀ x, φ ((contractedUnderlying hN hX).leaf x) = (contractedUnderlying hN' hX).leaf x) ∧
      ∀ w, φ w ∈ hybridMarks N' ↔ w ∈ hybridMarks N

/-! ### Theorem 34 -/

variable {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)

include hN hBin hLevel in
/-- The edge of `N_c^u` between the attachments `b i` and `b (i + 1)` of a cycle of size `m ≥ 4` is replaced by
`dartGap m i` edges, whatever the order chosen around the cycle: the two orders from the hybrid node are reverse to each
other, and the gaps are symmetric. -/
theorem dartLength_eq {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m)
    {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t) (i : Fin m)
    {u w : ContractedVertex N} (hu : u.1.1 = Quot.mk _ (b i)) (hw : w.1.1 = Quot.mk _ (b (i + 1))) :
    dartLength N s(u, w) = dartGap m i := by
  sorry

include hN hBin hLevel in
/-- **The blobs of a frontier-minimal splits graph for `𝒮(N⁻)`**, the step of the proof of Theorem 34 (lines
1583-1597): a frontier edge is in a blob exactly when its colour is a cycle split of a cycle of size at least `4`, and
two such frontier edges are in the same blob exactly when their colours are cycle splits of the same cycle: "This
establishes a one-to-one correspondence between cycles in `N⁻` and blobs in `G`, according to the coloring of frontier
edges".

The paper's argument: by Lemma 26 the cut splits are `S_c` and the cycle splits `S_i`, so Proposition 30 puts the
frontier edges of cut splits in no blob; two cycle splits of one cycle have their frontier edges in one blob, "since
Lemma 32 shows two such cycle splits are either incompatible, or both incompatible with a third", which is false as
printed and holds through the connectedness of the incompatibility graph on the splits of one cycle (see `lemma33`); and
the tree of blobs, the same for `N⁻` and `G` (Corollary 31), separates the cycles: a cut split between two cycles
colours a bridge of `G`, and the colour class of a cycle split, a bond, lies on the side of the taxa it separates. -/
theorem theorem34_blobs {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    {D : G.PlaneDrawing} (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) :
    ∀ e ∈ D.frontierEdges, (InBlob G e ↔ ∃ h ∈ bigCycles N, IsCycleSplitAt N h (σ e)) ∧
      ∀ f ∈ D.frontierEdges, InBlob G e → InBlob G f →
        (InSameBlob G e f ↔ ∃ h ∈ bigCycles N, IsCycleSplitAt N h (σ e) ∧ IsCycleSplitAt N h (σ f)) := by
  sorry

include hBin hLevel in
/-- **Theorem 34** (`thm:splitsgraphinterp`): "Given a level-1 unrooted network `N⁻`, the frontier of any
frontier-minimal splits graph for `𝒮(N⁻)` is the graph obtained from `N⁻` by the following steps: 1. Contract any 2- and
3-cycles, 2. Undirect the hybrid edges in any 4-cycles, 3. Replace any `m`-cycle, `m ≥ 5`, with the frontier of an
`m`-dart so that the point is at the hybrid node and with the `m` cut edges incident to the cycle connected to the
corners of the dart in the same circular ordering as in the cycle" (lines 1566-1574): the boundary of the outer face is
isomorphic to `dartGraph`, by an isomorphism sending the vertex labelled by each taxon to its leaf.

The paper's proof (lines 1577-1613): by Lemma 25, `𝒮(N⁻) = 𝒮(N_c⁻)`; the tree of blobs of `G` is that of `N⁻`
(Corollary 31), its bridges the cut edges; its blobs with frontier edges match the cycles of size at least `4`
(`theorem34_blobs`); "contracting all edges of `G` not labeled by splits associated to `C` preserves the frontier of the
blob of `G` corresponding to `C`" (`exists_contract`), a frontier-minimal splits graph for `𝒮(C)`, whose frontier is
that of an `m`-dart with the corners `X_0, …, X_{m-1}` in the order of the cycle, the point at the hybrid node
(`lemma33_isDartFrontier`). -/
theorem theorem34 (hX : 2 ≤ Fintype.card X) {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X}
    {lab : X → W} {D : G.PlaneDrawing} (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) :
    ∃ φ : (D.boundary D.outerFace).coe ≃g dartGraph hN hX,
      ∀ x (hx : lab x ∈ (D.boundary D.outerFace).verts), φ ⟨lab x, hx⟩ = dartLeaf hN hX x := by
  sorry

include hBin hLevel in
/-- **Theorem 34 "in reverse"** (`cl:reverse-interp`): "although the correspondence between level-1 networks `N⁻` and
frontier-minimal splits graphs as described in Theorem 34 is not one-to-one, the only information lost from `N⁻` is that
of the existence of 2- and 3-cycles and the determination of the hybrid node in a 4-cycle. The specific geometry of the
frontier of an `m`-dart in `G` for `m ≥ 5` allows one to identify such `m`-cycles and hybrid nodes in `N⁻`" (lines
1639-1648): the graphs of Theorem 34 of two networks are isomorphic, keeping the taxa, exactly when the networks with
their 2- and 3-cycles contracted and their 4-cycles undirected are (`ReducedIso`).

The paper gives no proof. The vertices of degree two of `dartGraph` are the new vertices of the darts, those of `N_c^u`
having degree one or three; suppressing them gives back `N_c^u`, its cycles of size `m ≥ 4` being the cycles of the
graph with `m` vertices of degree three, and on a cycle of size `m ≥ 5` the point is the unique corner at `m - 3` edges
from both neighbouring corners (`dartGap_point_iff`). -/
theorem reverse_interp (hX : 2 ≤ Fintype.card X) {V' E' : Type*} [Fintype V'] [Fintype E'] {N' : RootedNetwork V' E' X}
    (hN' : N'.IsPhylogenetic) (hBin' : N'.IsBinary) (hLevel' : N'.IsLevelOne) :
    (∃ ψ : dartGraph hN hX ≃g dartGraph hN' hX, ∀ x, ψ (dartLeaf hN hX x) = dartLeaf hN' hX x) ↔
      ReducedIso hN hN' hX := by
  sorry

end Nanuq
