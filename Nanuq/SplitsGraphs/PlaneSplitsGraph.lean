module

public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork
public import Nanuq.Basic.Planar.PlaneGraph
public import Nanuq.SplitSystems.Splits

/-!
# Outer-labelled planar splits graphs, blobs, and frontier-minimality

The definitions of the second half of the section "Splits graphs from the network quartet distance" (lines 1313-1446).

* `splitToHRS`: the splits of `X` (lines 899-900) are the splits of Huson, Rupp, Scornavacca 2010 (their Definition
  5.2.1), both being the unordered pairs `{A, Aᶜ}` of two nonempty complementary sets, and compatible for both in the
  same cases (`compatible_splitToHRS`). An edge of a split network joins the two parts of its colour class
  (`not_reachable_colour`), which hold every vertex (`reachable_colour_or`).
* `IsOuterLabelledPlanarSplitsGraph`: a splits graph (lines 1319-1322, the split networks of Huson, Rupp, Scornavacca
  2010, `External.HusonRuppScornavacca2010.IsSplitNetwork`, read through `splitToHRS`) drawn in the plane, with its
  labelled vertices in the frontier (lines 1332-1336).
* `compatibleSplits`, `incompatibleSplits`: `S_c` and `S_i` of Lemma 28.
* `OnCommonCycle`, `InSameBlob`, `InBlob`: the blobs of a graph, "a maximal set of edges in undirected
  edge-intersecting cycles" (lines 1336-1338).
* `graphTreeOfBlobs`: the tree of blobs of a graph (lines 1445-1446), given by the sides of its splits.
* `HasFrontierProperties`: properties (1)-(3) of Lemma 28.
* `IsFrontierMinimal`: **Definition 29**.

## Representations

* **A planar graph is a graph with a polygonal drawing.** The paper's frontier, "the subset of edges adjacent to the
  unbounded component of its complement in the plane", is a property of the drawing: `D.frontierEdges`, the edges whose
  arcs lie in the frontier of the unbounded face (`SimpleGraph.PlaneDrawing.frontierEdges`). "Outer-labelled" and
  "frontier-minimal" are read on the drawing.
* **The splits graphs compared in Definition 29 have the vertices `Fin n`**, for all `n`: every finite graph is
  isomorphic to one of them, and a drawing moves along the isomorphism with its frontier
  (`SimpleGraph.PlaneDrawing.frontierEdges_map`), so the minimum is the same, and the definition stays in the universe
  of `X`.
* **A blob is a class of edges.** Two edges on a common cycle are in the same blob, and a blob is a class of the
  transitive closure of this relation; an edge on no cycle, a bridge, is in no blob ("this edge is not in any blob",
  Lemma 28 (1)). Two cycles sharing only a vertex are different blobs ("if two blobs in `G` shared a vertex they would
  be collapsed to a single node in the tree of blobs", line 1588).
* **The tree of blobs is given by the sides of its splits**, as the library's trees and `Phylogenetics.treeOfBlobs`:
  contracting the blobs leaves the bridges as edges, and a bridge splits the taxa by the two components it leaves. The
  tree of blobs of a splits graph is a phylogenetic `X`-tree (no unlabelled vertex of degree at most two: such a vertex
  would leave two bridges with the same split, while the colour of a bridge is the only colour of its edge class), and
  an `X`-tree is determined by its splits (the splits-equivalence theorem of Buneman), so Corollary 31 compares the
  sides. This reading is argued in prose only.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq

open External.HusonRuppScornavacca2010 (IsSplitNetwork)

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*}

/-! ### The splits of Huson, Rupp and Scornavacca -/

/-- The splits of `X` (lines 899-900) are the splits of Huson, Rupp and Scornavacca (Definition 5.2.1): both are the
root library's `Phylogenetics.Split`, the unordered pairs `{A, Aᶜ}` of two nonempty complementary sets of taxa. -/
def splitToHRS : Split X ≃ External.HusonRuppScornavacca2010.Split X where
  toFun s := ⟨s.1, s.2⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A split and the source's split it is have the same sides. -/
@[simp]
theorem splitToHRS_val (s : Split X) : (splitToHRS s).val = s.val := rfl

/-- Two splits are compatible exactly when their images under `splitToHRS` are compatible in the sense of Huson, Rupp
and Scornavacca (Definition 5.3.1). -/
@[simp]
theorem compatible_splitToHRS {s t : Split X} : (splitToHRS s).Compatible (splitToHRS t) ↔ s.Compatible t :=
  Iff.rfl

/-- An edge `uv` of a split network coloured by splits of `X` joins the two parts left by deleting its colour class
(`External.HusonRuppScornavacca2010.not_reachable_of_adj`). -/
theorem not_reachable_colour [Finite W] {S : Set (Split X)} {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {u v : W} (huv : G.Adj u v) :
    ¬ (G.deleteEdges {e | σ e = σ s(u, v)}).Reachable u v := by
  have := External.HusonRuppScornavacca2010.not_reachable_of_adj hG.bipartite hG.isometric huv
  simpa only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] using this

/-- In a split network coloured by splits of `X`, every vertex is joined to an end of an edge `uv` after deleting the
colour class of `uv` (`External.HusonRuppScornavacca2010.reachable_or_reachable`). -/
theorem reachable_colour_or [Finite W] {S : Set (Split X)} {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {u v : W} (huv : G.Adj u v) (z : W) :
    (G.deleteEdges {e | σ e = σ s(u, v)}).Reachable z u ∨ (G.deleteEdges {e | σ e = σ s(u, v)}).Reachable z v := by
  have := External.HusonRuppScornavacca2010.reachable_or_reachable hG.connected hG.bipartite hG.isometric huv z
  simpa only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] using this

/-! ### Outer-labelled planar splits graphs -/

/-- **An outer-labelled planar splits graph on `S`** (`def:outer-labelled`): a splits graph for `S`, "each edge [...]
colored by exactly one of the splits, with each split possibly coloring multiple edges. Deleting all edges with a common
color leaves two connected components, with taxon labels on the components giving the split sets" (lines 1319-1322), the
split network `(G, σ, lab)` of Huson, Rupp, Scornavacca 2010 representing `S`, its splits read as theirs (`splitToHRS`);
drawn in the plane by `D`; and outer-labelled: "the labelled vertices are in the frontier" (lines 1335-1336).

The definition is that of the source the paper cites for the term (lines 1313-1314), Huson, Rupp and Scornavacca's
Definition 5.5.3 through Definition 5.5.1, which is stronger than the paper's paraphrase: the graph is connected and
bipartite, and the colouring isometric (the shortest walks between two vertices use distinct colours, the same set for
all of them). Proposition 30 uses the source's contraction lemma, Lemma 5.10.1 (line 1397), which is stated for this
class, and the minimum of Definition 29 is taken over it. -/
structure IsOuterLabelledPlanarSplitsGraph [Finite W] (S : Set (Split X)) (G : SimpleGraph W) (σ : Sym2 W → Split X)
    (lab : X → W) (D : G.PlaneDrawing) : Prop where
  splitNetwork : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)
  outerLabelled : ∀ x, lab x ∈ D.frontierVerts

/-- `S_c`: "the subset of splits compatible with all others in `S`" (Lemma 28). -/
def compatibleSplits (S : Set (Split X)) : Set (Split X) := {s | s ∈ S ∧ ∀ t ∈ S, s.Compatible t}

/-- `S_i`: the splits of `S` "incompatible with at least one other" (Lemma 28). -/
def incompatibleSplits (S : Set (Split X)) : Set (Split X) := {s | s ∈ S ∧ ∃ t ∈ S, ¬ s.Compatible t}

/-! ### Blobs and the tree of blobs of a graph -/

/-- The edges `e` and `f` lie on a common cycle of `G`. -/
def OnCommonCycle (G : SimpleGraph W) (e f : Sym2 W) : Prop :=
  ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ e ∈ c.edges ∧ f ∈ c.edges

/-- **The blobs of a graph** (`def:blob`): "a blob on a network is a maximal set of edges in undirected
edge-intersecting cycles" (lines 1336-1338). Two edges are in the same blob when a chain of cycles, each sharing an edge
with the next, joins them. -/
def InSameBlob (G : SimpleGraph W) : Sym2 W → Sym2 W → Prop := Relation.TransGen (OnCommonCycle G)

/-- The edge `e` is in a blob: it lies on a cycle. -/
def InBlob (G : SimpleGraph W) (e : Sym2 W) : Prop := OnCommonCycle G e e

/-- **The tree of blobs of a graph** (`def:tree-of-blobs-graph`, lines 1445-1446): "the graph obtained by contracting
edges and vertices in each blob to a single vertex", given by the sides of its splits. Its edges are the bridges of `G`;
the side of the bridge `uv` at `u` holds the taxa whose labelled vertices `u` reaches without the bridge. -/
def graphTreeOfBlobs (G : SimpleGraph W) (lab : X → W) : Finset (Finset X) :=
  univ.filter fun A => A.Nonempty ∧ Aᶜ.Nonempty ∧ ∃ u v, G.Adj u v ∧ G.IsBridge s(u, v) ∧
    ∀ x, x ∈ A ↔ (G.deleteEdges {s(u, v)}).Reachable u (lab x)

/-! ### Lemma 28's properties and Definition 29 -/

/-- **Properties (1)-(3) of Lemma 28** (`lem:goodsplitgraph`) of a planar splits graph on `S`:
1. "If `s ∈ S_c`, then `s` colors exactly one edge in the frontier of `N_S`, and this edge is not in any blob."
2. "If `s ∈ S_i`, then `s` colors precisely 2 edges in the frontier (and possibly additional edges not in the frontier)
   which lie in the same blob."
3. "If `s, s' ∈ S_i` are incompatible, then they color frontier edges in the same blob": every frontier edge of the
   colour `s` and every frontier edge of the colour `s'` are in one blob. -/
structure HasFrontierProperties (S : Set (Split X)) (G : SimpleGraph W) (σ : Sym2 W → Split X) (D : G.PlaneDrawing) :
    Prop where
  compatible : ∀ s ∈ compatibleSplits S, ∃ e, {f | f ∈ D.frontierEdges ∧ σ f = s} = {e} ∧ ¬ InBlob G e
  incompatible : ∀ s ∈ incompatibleSplits S, {f | f ∈ D.frontierEdges ∧ σ f = s}.ncard = 2 ∧
    ∀ e ∈ D.frontierEdges, σ e = s → ∀ f ∈ D.frontierEdges, σ f = s → InSameBlob G e f
  pair : ∀ s ∈ incompatibleSplits S, ∀ s' ∈ incompatibleSplits S, ¬ s.Compatible s' →
    ∀ e ∈ D.frontierEdges, σ e = s → ∀ f ∈ D.frontierEdges, σ f = s' → InSameBlob G e f

/-- **Definition 29** (`def:frontier-minimal`): "If `S` is a circular split system on `X`, then an outer-labelled planar
splits graph `N_S` on `S` is frontier-minimal, if `N_S` contains the minimal number of frontier edges among all
outer-labelled planar splits graphs on `S`" (lines 1380-1383). The definition does not need `S` circular; the paper's
results on it assume it. -/
def IsFrontierMinimal [Finite W] (S : Set (Split X)) (G : SimpleGraph W) (σ : Sym2 W → Split X) (lab : X → W)
    (D : G.PlaneDrawing) : Prop :=
  IsOuterLabelledPlanarSplitsGraph S G σ lab D ∧
    ∀ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing),
      IsOuterLabelledPlanarSplitsGraph S G' σ' lab' D' → D.frontierEdges.ncard ≤ D'.frontierEdges.ncard

end Nanuq
