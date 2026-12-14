module

public import Nanuq.SplitSystems.Splits
public import Nanuq.Networks.Semidirected
public import Nanuq.SplitSystems.GroveStructure.Splits

/-!
# The grove of `N⁻` and its split system

The subsection "Splits from unrooted networks" (lines 942-1003): the trees displayed on `N⁻` (Definition 13), their number,
and the split system `𝒮(N⁻)` (Definition 14).

* `grove N`: **Definition 13**, the grove `𝒢(N⁻)`, read on `N⁺`: the trees of the parent choices of `N⁺`
  (`Phylogenetics.RootedNetwork.displayedSides`), given by the sides of their splits.
* `IsDisplayedTree`, `groveOf`: **Definition 13** as printed, on a semidirected network: delete edges, at least one hybrid
  edge of each pair, and read the tree left on the taxa. `Nanuq/SplitSystems/GroveBridge.lean` proves that on `N⁻`, the
  library's `Phylogenetics.RootedNetwork.semidirected`, these are the trees of `grove N`.
* `IsMinusCycle`, `minusCycleSize`, `bigCycles`: the cycles of `N⁻`, each given by its hybrid node, their sizes, and the
  `k` cycles of size at least `4`. They are read with `Quartet.IsQuartetCycle` and `Quartet.cycleSize` of
  `Nanuq/Networks/QuartetNetwork.lean` at the set of all taxa, whose kept edges are those of `N⁻`.
* `displayedSides_eq_of_small_cycle` (`cl:small-cycles`): the two hybrid edges of a 2- or 3-cycle give the same tree.
* `card_grove` (`cl:grove-card`): `|𝒢(N⁻)| = 2^k`.

Both rest on the splits of the trees of the grove, computed in `Nanuq/SplitSystems/GroveStructure/Splits.lean`
(`Nanuq.GS.displayedSides_eq_iff`): two parent choices give the same tree exactly when they keep the same arcs at the
cycles of size at least `4`.
* `minusSplits N`: **Definition 14**, the split system `𝒮(N⁻)`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open scoped Classical

namespace Nanuq

variable {V E X : Type*}

/-! ### Definition 13 as printed -/

section Printed

variable {W F : Type*} [Fintype X] [DecidableEq X]

/-- The tree left on the taxa when the edges `D` are deleted from the semidirected network `S`, given by the sides of its
splits: an edge `e` kept defines the taxa joined to either of its ends by the edges kept other than `e`, when both sides
have taxa. "Undirecting remaining hybrid edges" is reading the walks without direction; "suppressing degree 2 nodes", and
removing the parts with no taxa, change no such side. -/
def minusTreeSides (S : SemidirectedNetwork W F X) (D : Set F) : Finset (Finset X) :=
  univ.filter fun A => A.Nonempty ∧ Aᶜ.Nonempty ∧
    ∃ e, e ∉ D ∧ ((∀ x, x ∈ A ↔ S.graph.Walks (Dᶜ \ {e}) (S.graph.target e) (S.leaf x)) ∨
      ∀ x, x ∈ A ↔ S.graph.Walks (Dᶜ \ {e}) (S.graph.source e) (S.leaf x))

/-- **Definition 13** (`def:grove`), as printed: "An unrooted tree `T` on `X` is displayed on `N⁻` if it can be obtained
from `N⁻` by deleting some edges, including at least one hybrid edge from each pair, undirecting remaining hybrid edges,
and suppressing degree 2 nodes" (lines 951-958). Read: the edges `D` deleted contain a hybrid edge into each hybrid node;
what is left joins the taxa; the part of it that holds the taxa is a tree, every edge of it being the only connection
between its ends; and `T` is the family of the sides of its splits. -/
def IsDisplayedTree (S : SemidirectedNetwork W F X) (T : Finset (Finset X)) : Prop :=
  ∃ D : Set F,
    (∀ e, S.IsDirected e → ∃ f ∈ D, S.IsDirected f ∧ S.graph.target f = S.graph.target e) ∧
    (∀ x y, S.graph.Walks Dᶜ (S.leaf x) (S.leaf y)) ∧
    (∀ e, e ∉ D → (∃ x, S.graph.Walks Dᶜ (S.graph.source e) (S.leaf x)) →
      ¬ S.graph.Walks (Dᶜ \ {e}) (S.graph.source e) (S.graph.target e)) ∧
    T = minusTreeSides S D

/-- The grove of a semidirected network, by Definition 13 as printed. -/
def groveOf (S : SemidirectedNetwork W F X) : Finset (Finset (Finset X)) :=
  univ.filter fun T => IsDisplayedTree S T

end Printed

/-! ### The grove, read on `N⁺` -/

section Grove

variable [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

/-- **Definition 13** (`def:grove`): "The set of all unrooted topological trees on `X` displayed on `N⁻` is called the
grove of `N⁻`, denoted `𝒢(N⁻)`" (lines 956-957). Read on `N⁺`: a parent choice keeps one hybrid edge of each pair, and
its tree is the library's `displayedSides`. `Nanuq.isDisplayedTree_semidirected_iff` proves that these are the trees of
the definition as printed. -/
def grove (N : RootedNetwork V E X) : Finset (Finset (Finset X)) :=
  univ.image N.displayedSides

/-! ### The cycles of `N⁻` -/

/-- The cycle of `N⁻` with hybrid node `h`: its edges are edges of `N⁻`, the edges in simple treks between taxa
(`Quartet.IsQuartetCycle` at the set of all taxa). On a level-1 network a cycle has a unique hybrid node. -/
def IsMinusCycle (N : RootedNetwork V E X) (h : V) : Prop := Quartet.IsQuartetCycle N univ h

/-- The size of the cycle of `N⁻` with hybrid node `h`: its number of edges in `N⁻`, after `LSA(X)` is suppressed
(`Quartet.cycleSize` at the set of all taxa). -/
def minusCycleSize (N : RootedNetwork V E X) (h : V) : ℕ := Quartet.cycleSize N univ h

/-- The hybrid nodes of the cycles of `N⁻` of size at least `4`; there are `k` of them (line 975). -/
def bigCycles (N : RootedNetwork V E X) : Finset V :=
  univ.filter fun h => IsMinusCycle N h ∧ 4 ≤ minusCycleSize N h

/-- **The 2- and 3-cycles** (`cl:small-cycles`): "If `N⁻` has 2- or 3-cycles, then deleting either hybrid edge in those
cycles yields trees with the same topology, and hence gives the same elements of `𝒢(N⁻)`" (lines 971-972). Two parent
choices that differ only at the hybrid node of a cycle of size at most `3` give the same tree; so do two that differ
only at a reticulation whose cycle is not a cycle of `N⁻`. The source gives no proof. The trees of the two choices have
the same cut splits, and the same splits from the arcs of the cycles of size at least `4`, whose clusters depend only on
the arc deleted at their reticulation; and these are all their splits (`Nanuq.GS.displayedSides_eq_of_forall`). -/
theorem displayedSides_eq_of_small_cycle {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {h : V} (hh : ¬ (IsMinusCycle N h ∧ 4 ≤ minusCycleSize N h)) {c c' : N.ParentChoice}
    (hcc' : ∀ v : {v : V // v ≠ N.root}, v.val ≠ h → c v = c' v) :
    N.displayedSides c = N.displayedSides c' :=
  GS.displayedSides_eq_of_forall hN hBin hLevel fun v hv => hcc' v fun hvh => hh (by rw [← hvh]; exact hv)

/-- **The size of the grove** (`cl:grove-card`): "Since we assume that `N⁻` is level-1 with `k` cycles of size `≥ 4`,
then `|𝒢(N⁻)| = 2^k`" (lines 974-975). The source gives no proof. Two parent choices give the same tree exactly when
they keep the same arcs at the cycles of size at least `4` (`Nanuq.GS.displayedSides_eq_iff`), and each of these cycles
has two arcs into its reticulation, so the trees are as many as the choices of one of them at each
(`Nanuq.GS.card_image_univ`). -/
theorem card_grove {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) :
    (grove N).card = 2 ^ (bigCycles N).card := by
  have hb : bigCycles N = univ.filter (GS.IsBig N) := by
    ext h
    simp only [bigCycles, mem_filter, mem_univ, true_and]
    rfl
  rw [hb]
  exact GS.card_image_univ hN hBin hLevel

/-! ### Definition 14 -/

/-- **Definition 14** (`def:split arrangement`): "For an unrooted network `N⁻`, the set of splits
`𝒮(N⁻) = ⋃_{T ∈ 𝒢(N⁻)} 𝒮(T)` is called the (unweighted) split system for `N⁻`" (lines 977-983). -/
def minusSplits (N : RootedNetwork V E X) : Finset (Split X) := (grove N).biUnion splitsOf

/-- **Definition 14** (`def:split arrangement`): "A weighted split system for `N⁻` is any weighted split system with
support `𝒮(N⁻)`." -/
def IsMinusWeighting (N : RootedNetwork V E X) (ω : Split X → ℝ) : Prop :=
  IsWeightedSplitSystem ω ∧ splitSupport ω = minusSplits N

end Grove

end Nanuq
