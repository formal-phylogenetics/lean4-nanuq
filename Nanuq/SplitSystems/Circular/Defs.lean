module

public import Nanuq.SplitSystems.Grove
public import Nanuq.External.Gambette2012.Theorem2
public import Nanuq.QuartetDistance.Contract

/-!
# The undirected networks of `N⁻`: `N^u`, `N_c^u`, and the trees they contain

* `minusUnderlying`: `N^u`, the simple graph underlying `N⁻`, with the taxa at its leaves (lines 997-998).
* `contractedUnderlying`: `N_c^u`, `N⁻` with its 2- and 3-cycles contracted, undirected, its vertices of degree two
  suppressed.
* `containedTrees`: the trees contained in a network (Gambette et al. 2012, Definition 5), given by the sides of their
  splits.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open External.Gambette2012
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

instance (N : RootedNetwork V E X) (q : Finset X) : Fintype (Quartet.TildeV N q) := Fintype.ofFinite _

/-- `N^u`: the undirected simple graph underlying `N⁻`, with the taxa at its leaves. Parallel edges of a 2-cycle become one
edge. -/
def minusUnderlying {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hX : Nontrivial X) :
    UnrootedNetwork (SemidirectedVertex hN hX) X where
  graph := (N.semidirected hN hBin hX).graph.toSimpleGraph
  leaf := (N.semidirected hN hBin hX).leaf

/-- The trees contained in a network, given by the sides of their splits. -/
def containedTrees {W : Type*} (G : UnrootedNetwork W X) : Set (Finset (Finset X)) :=
  {T | ∃ (n : ℕ) (T' : UnrootedNetwork (Fin n) X), T'.IsPhylogeneticTree ∧ G.IsContained T' ∧
    ∀ A, A ∈ T ↔ A.Nonempty ∧ Aᶜ.Nonempty ∧ UnrootedNetwork.IsSplitOfTree T' A}


/-- `N_c^u`: the network `N⁻` with its 2- and 3-cycles contracted, undirected, with its vertices of degree two suppressed:
`Quartet.qTilde` at the set of all taxa, labelled by `X`. -/
def contractedUnderlying {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) :
    UnrootedNetwork {w // Allman2023.nodeDegree (Quartet.tildeGraph N univ) w ≠ 2} X where
  graph := Allman2023.suppressDegreeTwo (Quartet.tildeGraph N univ)
  leaf x := ⟨Quartet.toV (Quartet.isKept_leaf' hN (by rwa [card_univ]) (mem_univ x)), by
    rw [Quartet.nodeDegree_toV_leaf hN]
    omega⟩

end Nanuq
