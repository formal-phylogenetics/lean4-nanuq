module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Huson, Rupp, Scornavacca 2010: split graphs and split networks

D. H. Huson, R. Rupp, C. Scornavacca, *Phylogenetic Networks: Concepts, Algorithms and Applications*, Cambridge
University Press, 2010, Sections 5.2, 5.3, 5.5 and 5.10. NANUQ cites the book for splits graphs ("Split networks
[HusonRuppScorn], also known as splits graphs", lines 1313-1322) and for the contraction of a split (line 1397). The
definitions are also those of Dress and Huson 2004, Sections 2 and 3, which NANUQ cites for the Circular Network
Algorithm.

* `IsSplit`, `Split` (Definition 5.2.1): "A split `S = A | B` is a bipartition of a set of taxa `X` into two non-empty
  subsets `A, B` with `A ∩ B = ∅` and `A ∪ B = X`", and "there is no ordering in a split and so `A | B` equals `B | A`":
  the unordered pair `{A, Aᶜ}` of its sides.
* `Split.Compatible` (Definition 5.3.1): "Two splits `S₁ = A₁ | B₁` and `S₂ = A₂ | B₂` on `X` are called compatible, if
  one of the following four possible intersections of their split parts is empty: `A₁ ∩ A₂`, `A₁ ∩ B₂`, `B₁ ∩ A₂` or
  `B₁ ∩ B₂`."
* `IsIsometricColoring` and `IsSplitGraph` (Definition 5.5.1): "A split graph consists of a finite, simple, connected,
  bipartite graph `G = (V, E)`, together with an edge coloring `σ : E → K` that is surjective and isometric", an
  isometric coloring being one for which, "for any two nodes, all shortest paths between them are properly colored and
  use exactly the same set of colors".
* `IsSplitNetwork` (Definition 5.5.3): a split graph coloured by a set of splits `𝒮`, with a labelling of the vertices
  by the taxa such that, for every split `A|B` of `𝒮`, "deletion of all edges of color `S` produces a graph consisting
  of precisely two connected components, one containing all nodes labeled with elements of `A` and the other containing
  all nodes labeled with elements of `B`".
* `theorem5_5_2` (Theorem 5.5.2; Dress-Huson 2004, Theorem 1): in a split graph, deleting the edges of one colour leaves
  exactly two connected components.
* `contractSplit`, `isSplitNetwork_contractSplit` (Section 5.10): "For each edge `e = (v, w)` in `E_S` merge the source
  node `v` and the target node `w` and then delete `e`. We refer to this operation as the contraction of the split `S`.
  It follows from the definition of a split network that `N'` is a split network representing `𝒮 - {S}`."
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.HusonRuppScornavacca2010

variable {W X : Type*} [Fintype X] [DecidableEq X]

/-! ### Splits -/

/-- **Definition 5.2.1**, a split `A | B` of the taxa `X`, the unordered pair of its sides: a bipartition of `X` into
two non-empty subsets. -/
def IsSplit (s : Finset (Finset X)) : Prop :=
  ∃ A : Finset X, A.Nonempty ∧ Aᶜ.Nonempty ∧ s = {A, Aᶜ}

/-- The splits of `X`. -/
abbrev Split (X : Type*) [Fintype X] [DecidableEq X] := {s : Finset (Finset X) // IsSplit s}

/-- **Definition 5.3.1**, compatible splits: one of the four intersections of their sides is empty. -/
def Split.Compatible (s t : Split X) : Prop := ∃ A ∈ s.val, ∃ B ∈ t.val, Disjoint A B

/-! ### Split graphs and split networks -/

/-- The colours used by a walk, in order. -/
def walkColors {K : Type*} {G : SimpleGraph W} (σ : Sym2 W → K) {u v : W} (p : G.Walk u v) : List K :=
  p.edges.map σ

/-- An isometric colouring of the edges: every shortest walk between two vertices is properly coloured (its colours are
distinct), and all shortest walks between them use the same set of colours. -/
def IsIsometricColoring {K : Type*} (G : SimpleGraph W) (σ : Sym2 W → K) : Prop :=
  ∀ u v (p q : G.Walk u v), p.length = G.dist u v → q.length = G.dist u v →
    (walkColors σ p).Nodup ∧ (walkColors σ p).toFinset = (walkColors σ q).toFinset

/-- **Definition 5.5.1**, a split graph with its colouring: a finite, simple, connected, bipartite graph, with an edge
colouring by `K` that is surjective and isometric. -/
structure IsSplitGraph [Finite W] {K : Type*} (G : SimpleGraph W) (σ : Sym2 W → K) : Prop where
  connected : G.Connected
  bipartite : G.IsBipartite
  surjective : ∀ k, ∃ e ∈ G.edgeSet, σ e = k
  isometric : IsIsometricColoring G σ

/-- **Definition 5.5.3**, a split network representing the set of splits `𝒮`: a split graph (Definition 5.5.1) whose
colours are the splits of `𝒮`, with a labelling `λ : X → V` such that deleting the edges of each colour `A|B` leaves the
vertices labelled by `A` in one component and those labelled by `B` in another. -/
structure IsSplitNetwork [Finite W] (G : SimpleGraph W) (σ : Sym2 W → Split X) (lab : X → W)
    (S : Set (Split X)) : Prop where
  connected : G.Connected
  bipartite : G.IsBipartite
  isometric : IsIsometricColoring G σ
  colors : ∀ e ∈ G.edgeSet, σ e ∈ S
  onto : ∀ s ∈ S, ∃ e ∈ G.edgeSet, σ e = s
  separates : ∀ s ∈ S, ∃ A ∈ s.val, ∀ x y,
    (G.deleteEdges {e | σ e = s}).Reachable (lab x) (lab y) ↔ (x ∈ A ↔ y ∈ A)

/-- **Theorem 5.5.2** (Deletion of split produces two components; Dress-Huson 2004, Theorem 1): in a split graph,
deleting all edges of one colour leaves exactly two connected components. -/
theorem theorem5_5_2 [Fintype W] {K : Type*} {G : SimpleGraph W} {σ : Sym2 W → K} (hG : IsSplitGraph G σ) (k : K) :
    ∃ v w, ¬ (G.deleteEdges {e | σ e = k}).Reachable v w ∧
      ∀ u, (G.deleteEdges {e | σ e = k}).Reachable u v ∨ (G.deleteEdges {e | σ e = k}).Reachable u w := by
  sorry

/-- The vertices joined by edges of colour `s` are identified by the contraction of `s`. -/
def contractRel (G : SimpleGraph W) (σ : Sym2 W → Split X) (s : Split X) : W → W → Prop :=
  Relation.EqvGen fun v w => G.Adj v w ∧ σ s(v, w) = s

/-- The setoid of the contraction of the split `s`. -/
def contractSetoid (G : SimpleGraph W) (σ : Sym2 W → Split X) (s : Split X) : Setoid W :=
  Relation.EqvGen.setoid fun v w => G.Adj v w ∧ σ s(v, w) = s

/-- **The contraction of the split `s`** (Section 5.10): the vertices are the classes of the ends of the edges of colour
`s`; two classes are adjacent when an edge of another colour joins them, and that edge gives the colour. -/
def contractSplit (G : SimpleGraph W) (σ : Sym2 W → Split X) (lab : X → W) (s : Split X) :
    SimpleGraph (Quotient (contractSetoid G σ s)) × (Sym2 (Quotient (contractSetoid G σ s)) → Split X) ×
      (X → Quotient (contractSetoid G σ s)) :=
  (SimpleGraph.fromRel fun a b => ∃ v w, G.Adj v w ∧ σ s(v, w) ≠ s ∧ Quotient.mk _ v = a ∧ Quotient.mk _ w = b,
   fun e => if h : ∃ v w, G.Adj v w ∧ σ s(v, w) ≠ s ∧ Sym2.map (Quotient.mk (contractSetoid G σ s)) s(v, w) = e
     then σ s(h.choose, h.choose_spec.choose) else s,
   fun x => Quotient.mk _ (lab x))

/-- **The contraction of a split in a split network** (Section 5.10): "It follows from the definition of a split network
that `N'` is a split network representing `𝒮 - {S}`". NANUQ cites it as Lemma 5.10.1 of the book (line 1397); the book
states it in the text before that lemma. -/
theorem isSplitNetwork_contractSplit [Fintype W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    {S : Set (Split X)} (hN : IsSplitNetwork G σ lab S) {s : Split X} (hs : s ∈ S) :
    IsSplitNetwork (contractSplit G σ lab s).1 (contractSplit G σ lab s).2.1 (contractSplit G σ lab s).2.2
      (S \ {s}) := by
  sorry

end External.HusonRuppScornavacca2010
