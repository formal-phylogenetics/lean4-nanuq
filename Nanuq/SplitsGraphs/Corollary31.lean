module

public import Nanuq.SplitsGraphs.Proposition30
public import Nanuq.SplitsGraphs.NetworkSplits
public import Nanuq.SplitSystems.Circular

/-!
# The tree of blobs: Corollary 31

* `graphTreeOfBlobs_eq_of_isFrontierMinimal`: the tree of blobs of a frontier-minimal splits graph for a circular system
  `S` has the splits `S_c`.
* `treeOfBlobs_eq_compatibleSplits`: the tree of blobs of `N⁻` has the splits of `𝒮(N⁻)` compatible with all others.
* `corollary31`: **Corollary 31** (`lem:treeofblobs`).

The trees are compared by the sides of their splits (`Nanuq/SplitsGraphs/PlaneSplitsGraph.lean`, "Representations"), as
the paper's proof does: "The tree of blobs of `N⁻` displays precisely those splits associated to cut edges of `N⁻`. By
Lemma 26, these are precisely the splits compatible with all others in `𝒮(N⁻)`, and by Proposition 30, the tree of blobs
of a frontier-minimal splits graph displays the same set" (lines 1452-1457).
-/

@[expose] public noncomputable section

open Phylogenetics Finset
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The bridges of a frontier-minimal splits graph for a circular system `S` carry the splits of `S_c`: each colours one
frontier edge, a bridge (Proposition 30 (1)), and the colour of a bridge is in `S_c`
(`mem_compatibleSplits_of_isBridge`), its two sides being the components it leaves
(`isBridge_of_frontier_eq_singleton`). -/
theorem graphTreeOfBlobs_eq_of_isFrontierMinimal {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing} (hS : IsCircular S)
    (hmin : IsFrontierMinimal S G σ lab D) :
    graphTreeOfBlobs G lab = univ.filter fun A => ∃ s ∈ compatibleSplits S, A ∈ s.val := by
  sorry

/-- The tree of blobs of `N⁻` has the splits of the cut edges of `N⁻`, which are the splits of `𝒮(N⁻)` compatible with
all others (Lemma 26, `lemma26`, `isCutSplit_iff`). -/
theorem treeOfBlobs_eq_compatibleSplits {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) :
    treeOfBlobs N = univ.filter fun A => ∃ s ∈ compatibleSplits (minusSplits N : Set (Split X)), A ∈ s.val := by
  sorry

/-- **Corollary 31** (`lem:treeofblobs`): "The tree of blobs of a level-1 network `N⁻` is isomorphic to the tree of
blobs of a frontier-minimal splits graph for `𝒮(N⁻)`" (lines 1448-1450): they have the same splits. `𝒮(N⁻)` is circular
(Corollary 16, `corollary16`). -/
theorem corollary31 {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X} (hN : N.IsPhylogenetic)
    (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X}
    {lab : X → W} {D : G.PlaneDrawing} (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) :
    graphTreeOfBlobs G lab = treeOfBlobs N := by
  rw [graphTreeOfBlobs_eq_of_isFrontierMinimal (corollary16 hN hBin hLevel) hmin,
    treeOfBlobs_eq_compatibleSplits hN hBin hLevel]

end Nanuq
