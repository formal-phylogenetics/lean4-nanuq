module

public import Nanuq.SplitSystems.Circular.Defs
public import Nanuq.SplitSystems.GroveStructure
public import Nanuq.SplitSystems.GroveBridge
public import Nanuq.SplitSystems.Circular.Contained
public import Nanuq.SplitSystems.Circular.Minus
public import Nanuq.SplitSystems.Circular.GroveTrees.Subset
public import Nanuq.SplitSystems.Circular.GroveTrees.Exchange
public import Nanuq.SplitSystems.Circular.GroveTrees.NotGrove
public import Nanuq.SplitSystems.Circular.GroveTrees.Proper
public import Nanuq.SplitSystems.Circular.GroveTrees.Converse

/-!
# The grove and the trees contained in `N^u` (`cl:grove-proper`)

"If `N⁻` has an `m`-cycle with `m ≥ 4`, then the grove `𝒢(N⁻)` is a proper subset of the displayed trees on the
undirected network `N^u` underlying `N⁻` as defined in [Gambette2012]. This is because `N^u` is obtained by undirecting
the hybrid edges in `N⁻`, and there is additional freedom in the choice of edges to delete in `N^u` to obtain its
displayed trees" (lines 960-967).

* `grove_ssubset_containedTrees`: with a cycle of size at least `5`, the grove is a proper part of the trees contained
  in `N^u`.
* `grove_eq_containedTrees`: with cycles of size at most `4`, it is all of them, against the paper's "`m ≥ 4`".

Every tree of the grove is contained in `N^u` (`GT.grove_subset_containedTrees`,
`Nanuq/SplitSystems/Circular/GroveTrees/Subset.lean`). On a cycle of size `m ≥ 5` with blocks `X_0, …, X_{m-1}`,
keeping both hybrid edges into its reticulation and deleting the edge between `X_2` and `X_3` gives a tree with the
splits `X_0 ∪ X_1 ∪ X_2 | …` and `X_1 ∪ X_2 | …`, which no tree of the grove has together
(`GT.notMem_grove`, `Nanuq/SplitSystems/Circular/GroveTrees/NotGrove.lean`); the edges it keeps are those of a parent
choice with one edge exchanged (`GT.exchange`, `Nanuq/SplitSystems/Circular/GroveTrees/Exchange.lean`;
`GT.exists_deletion`, `Nanuq/SplitSystems/Circular/GroveTrees/Proper.lean`).

With cycles of size at most `4`, a tree contained in `N^u` is a tree of the grove
(`GT.containedTrees_subset_grove`, `Nanuq/SplitSystems/Circular/GroveTrees/Converse.lean`). Its splits are connected
bipartitions of `N^u` (Gambette et al., Proposition 2), and these are cut splits, or cycle splits of the cycles of size
`4` (`GT.cut_or_cycle_of_isConnSet`, `Nanuq/SplitSystems/Circular/GroveTrees/Bipartition.lean`). A binary tree has
every split compatible with all of its splits (`GT.isSplitOfTree_of_forall_compatible`,
`Nanuq/SplitSystems/Circular/GroveTrees/Binary.lean`), so it has all the cut splits and, at each cycle of size `4`, one
of its two crossing cycle splits, which is the split of the parent choice keeping the corresponding arc.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open External.Gambette2012
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

/-- **The grove is a proper part of the trees of `N^u`** (`cl:grove-proper`): "If `N⁻` has an `m`-cycle with `m ≥ 4`,
then the grove `𝒢(N⁻)` is a proper subset of the displayed trees on the undirected network `N^u` underlying `N⁻`"
(lines 960-962), for `m ≥ 5`: deleting an undirected edge of the cycle instead of a hybrid edge gives a tree that no
parent choice gives. The trees of the grove are contained in `N^u` (`GT.grove_subset_containedTrees`); the tree that
keeps both hybrid edges into `h` and deletes an edge of the cycle between `b 2` and `b 3` (`GT.exists_deletion`) is
contained in `N^u` (`GT.minusTreeSides_mem_containedTrees`) and has the splits `X_0 ∪ X_1 ∪ X_2 | …` and
`X_1 ∪ X_2 | …`, which no tree of the grove has together (`GT.notMem_grove`). -/
theorem grove_ssubset_containedTrees {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : Nontrivial X) {h : V} (hC : IsMinusCycle N h) (h5 : 5 ≤ minusCycleSize N h) :
    (grove N : Set (Finset (Finset X))) ⊂ containedTrees (minusUnderlying hN hBin hX) := by
  refine Set.ssubset_iff_subset_ne.2 ⟨GT.grove_subset_containedTrees hN hBin hLevel hX, fun heq => ?_⟩
  obtain ⟨m, _, b, P, t, hsize, hO⟩ := GS.exists_cycleOrder hN hBin hLevel hC
  have hm : minusCycleSize N h = m := hsize
  -- the tree that keeps both hybrid edges into `h` and deletes the edge of the cycle between `b 2` and `b 3`
  obtain ⟨D, hG, hL, hU⟩ := GT.exists_deletion hN hBin hLevel hX hC (by omega) hO
  have hmem := GT.minusTreeSides_mem_containedTrees hN hBin hX hG
  rw [← heq] at hmem
  exact GT.notMem_grove hN hBin hLevel hC (by omega) hO hL hU hmem

/-- **The grove is all the trees of `N^u` when the cycles have size at most `4`**: the claim of `cl:grove-proper` fails
for `m = 4`, a 4-cycle on the blocks `a, b, c, d` giving `ab|cd` and `ad|bc` whichever of its edges is deleted. The
source gives no argument for this case. The trees of the grove are contained in `N^u`
(`GT.grove_subset_containedTrees`). Conversely, the splits of a tree contained in `N^u` are minimal cuts of `N^u`
(Gambette et al., Proposition 2): cut splits of `N⁻`, or the two crossing splits of a 4-cycle. A binary tree has every
split compatible with all of its splits. The cut splits are, and at each 4-cycle one of the two splits is when the tree
has not the other, each being with any split of the tree a split of one tree of the grove. So the tree has all the cut
splits and one split of each 4-cycle, and it is the tree of the parent choice keeping the arc of that split at each
4-cycle (`GT.containedTrees_subset_grove`). -/
theorem grove_eq_containedTrees {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : Nontrivial X) (h4 : ∀ h, IsMinusCycle N h → minusCycleSize N h ≤ 4) :
    (grove N : Set (Finset (Finset X))) = containedTrees (minusUnderlying hN hBin hX) :=
  (GT.grove_subset_containedTrees hN hBin hLevel hX).antisymm (GT.containedTrees_subset_grove hN hBin hLevel hX h4)

end Nanuq
