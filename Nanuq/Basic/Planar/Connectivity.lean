module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# 2-connectedness

Diestel, *Graph Theory* (GTM 173), Section 1.4: a graph is `k`-connected if it has more than `k` vertices and stays
connected when fewer than `k` vertices are removed. The blobs of NANUQ that are not single edges are the maximal
2-connected subgraphs.

* `SimpleGraph.IsTwoConnected`: `G` is 2-connected.
* `SimpleGraph.Subgraph.IsMaximalTwoConnected`: a maximal 2-connected subgraph.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- `G` is 2-connected (Diestel, Section 1.4): it has more than two vertices, and `G - X` is connected for every set
`X` of fewer than two vertices. -/
def IsTwoConnected (G : SimpleGraph V) : Prop :=
  (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧ G.Connected ∧ ∀ v : V, (G.induce {v}ᶜ).Connected

/-- `B` is a maximal 2-connected subgraph of `G`: a 2-connected block. -/
def Subgraph.IsMaximalTwoConnected {G : SimpleGraph V} (B : G.Subgraph) : Prop :=
  B.coe.IsTwoConnected ∧ ∀ B' : G.Subgraph, B ≤ B' → B'.coe.IsTwoConnected → B' = B

end SimpleGraph
