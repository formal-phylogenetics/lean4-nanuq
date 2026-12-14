module

public import Nanuq.SplitsGraphs.Proposition30
public import Nanuq.SplitsGraphs.CycleSplits
public import Nanuq.Basic.Planar.Blocks

/-!
# The splits graph of one cycle: m-darts and Lemma 33

* `dartGap`, `dartPos`, `IsDartFrontier`: **the frontier of an `m`-dart** (`def:m-dart`, lines 1552-1560), a cycle with
  `m` corners at the gaps `m - 3, 1, 2, …, 2, 1, m - 3` from its point.
* `sum_dartGap`: it has `4(m - 3)` edges; `dartGap_point_iff`: for `m ≥ 5` the point is "the unique corner that is
  `m - 3` frontier edges away from its two closest corners".
* `cycleSepCount`, `cycleSepCount_eq_dartGap`: the number of cycle splits separating `X_i` from `X_{i+1}`, the gaps of
  the dart (Lemma 32, `lemma32_count`).
* `isCircular_setOf_isCycleSplitAt`: the cycle splits of one cycle form a circular split system.
* `lemma33`, `lemma33_isDartFrontier`: **Lemma 33** (`lem:4cyclemdart`).

## The proof of Lemma 33

"Consider two splits associated to the cycle. By Lemma 32, they are either incompatible, or they are both incompatible
with a third split from the same cycle" (lines 1526-1528) is false for `m ≥ 5`: the splits (eq:s1) with index `i` and
(eq:s2) with index `j ≤ i` are compatible (`lemma32_printed_false`), and no split of the cycle is incompatible with
both, since the splits (eq:s1) are pairwise compatible and so are the splits (eq:s2). The conclusion holds since the
incompatibility graph on the splits of one cycle is connected: (eq:s1) with index `i` is incompatible with (eq:s2) with
index `m - 2`, (eq:s2) with index `j` with (eq:s1) with index `1`, and these two with each other (`lemma32_compatible`,
incompatible exactly when `i < j`). Proposition 30 (3) then puts all frontier edges in one blob, and every colour class,
a bond, lies in the block of its frontier edges. The rest is the paper's argument: the frontier of a 2-connected plane
graph is a cycle (`SimpleGraph.PlaneDrawing.exists_isCycle_boundary_eq`), with `|S_c| + 2|S_i| = 4(m - 3)` edges
(`ncard_frontierEdges_of_isFrontierMinimal`); a split separating `X_i` from `X_{i+1}` colours an edge of each frontier
path between them, and the separations sum to the length of the cycle, so the blocks are in a circular order of the
splits along the frontier, which is the order `X_0, …, X_{m-1}` up to rotation and reflection (`lemma32_order`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### m-darts -/

/-- The number of frontier edges of an `m`-dart from its `i`-th corner to the next: "in a closed walk around the
frontier of the dart starting at the point, the number of edges between consecutive corners is
`m - 3, 1, 2, 2, …, 2, 2, 1, m - 3`" (lines 1558-1560). For `m = 4` the gaps are `1, 1, 1, 1`. -/
def dartGap (m i : ℕ) : ℕ := if i = 0 ∨ i = m - 1 then m - 3 else if i = 1 ∨ i = m - 2 then 1 else 2

/-- The position of the `i`-th corner of an `m`-dart along its frontier from the point: `∑_{j < i} dartGap m j`. -/
def dartPos (m i : ℕ) : ℕ := ∑ j ∈ range i, dartGap m j

/-- **The frontier of an `m`-dart** (`def:m-dart`, lines 1552-1560), with the corners `κ 0, …, κ (m - 1)` and the point
`κ 0`: the closed walk `c` from the point is a cycle on which the corners lie in order, with `dartGap m i` edges from
`κ i` to the next corner, the last back to the point. "The corners of the `m`-dart are the vertices on the frontier of
the dart that are labeled by sets of taxa `X_i`. The point of the `m`-dart, labelled by `X_0`, is the unique corner that
is `m - 3` frontier edges away from its two closest corners." The interior of an `m`-dart, which the paper describes
only by Figure 4 (a staircase of parallelograms, not a grid), plays no role. -/
def IsDartFrontier {W : Type*} {G : SimpleGraph W} {u : W} (c : G.Walk u u) (m : ℕ) (κ : Fin m → W) : Prop :=
  c.IsCycle ∧ c.length = dartPos m m ∧ ∀ i : Fin m, c.getVert (dartPos m i) = κ i

/-- An `m`-dart has `4(m - 3)` frontier edges. -/
theorem sum_dartGap {m : ℕ} (h4 : 4 ≤ m) : dartPos m m = 4 * (m - 3) := by
  sorry

/-- For `m ≥ 5`, the point is the unique corner that is `m - 3` frontier edges away from both neighbouring corners. -/
theorem dartGap_point_iff {m : ℕ} [NeZero m] (h5 : 5 ≤ m) (i : Fin m) :
    dartGap m (i - 1 : Fin m) = m - 3 ∧ dartGap m i = m - 3 ↔ i = 0 := by
  sorry

/-! ### Lemma 33 -/

variable {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}

/-- The number of cycle splits of the cycle of `h` that separate `X_i = cycleBlock N h (b i)` from `X_{i+1}`, the
quantity of Lemma 32 (`lemma32_count`). -/
def cycleSepCount (N : RootedNetwork V E X) (h : V) {m : ℕ} [NeZero m] (b : Fin m → V) (i : Fin m) : ℕ :=
  (univ.filter fun s : Split X => IsCycleSplitAt N h s ∧
    ∃ A ∈ s.val, cycleBlock N h (b i) ⊆ A ∧ Disjoint (cycleBlock N h (b (i + 1))) A).card

section Lemma33

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V} (hC : IsMinusCycle N h)
  {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m) {b : Fin m → V} {P : Fin m → List (E × V)}
  {t : Fin m → E} (hO : CycleOrder N h m b P t)
include hN hBin hLevel hC hm h4 hO

/-- The separation counts of Lemma 32 are the gaps of an `m`-dart. -/
theorem cycleSepCount_eq_dartGap (i : Fin m) : cycleSepCount N h b i = dartGap m i :=
  lemma32_count hN hBin hLevel hC hm h4 hO i

/-- The cycle splits of one cycle form a circular split system: the taxa listed block by block, `X_0, X_1, …, X_{m-1}`,
are a circular ordering for them (`lemma32_order`). -/
theorem isCircular_setOf_isCycleSplitAt : IsCircular {s | IsCycleSplitAt N h s} := by
  sorry

/-- **Lemma 33** (`lem:4cyclemdart`): "With notation as in Lemma 32, a frontier-minimal splits graph for the cycle
splits `𝒮(C)` arising from a single cycle `C` of size `m ≥ 4` in `N⁻` forms a single blob whose frontier is a cycle of
size `4(m - 3)`. Moreover, there are distinct vertices labelled in circular order by `X_0, X_1, …, X_{m-1}` along the
frontier, with the number of edges between labels `X_i, X_{i+1}` equal to the number of splits in `𝒮(C)` that separate
`X_i, X_{i+1}`" (lines 1516-1523): all edges are in one blob, and the frontier edges are those of a cycle `c` of length
`4(m - 3)`, on which the taxa of `X_i` label the vertex at `∑_{j < i}` of the counts from the start.

Departure from the paper: the first step of its proof is false as printed and is replaced by the connectedness of the
incompatibility graph on `𝒮(C)` (see the module docstring). -/
theorem lemma33 {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}
    (hmin : IsFrontierMinimal {s | IsCycleSplitAt N h s} G σ lab D) :
    (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, InSameBlob G e f) ∧
      ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ (∀ e, e ∈ c.edges ↔ e ∈ D.frontierEdges) ∧ c.length = 4 * (m - 3) ∧
        ∀ i : Fin m, ∀ x ∈ cycleBlock N h (b i),
          c.getVert (∑ j ∈ univ.filter (· < i), cycleSepCount N h b j) = lab x := by
  sorry

/-- **Lemma 33 as an `m`-dart**: the frontier of a frontier-minimal splits graph for `𝒮(C)` is the frontier of an
`m`-dart whose corners are labelled by `X_0, …, X_{m-1}`, the point by the taxa below the hybrid node. For `m = 4` it is
a 4-cycle ("if `m = 4`, this lemma indicates that a frontier-minimal splits graph for the splits associated to `C` is
also a 4-cycle, that is, the undirected version of the cycle", lines 1545-1547). From `lemma33` and
`cycleSepCount_eq_dartGap`. -/
theorem lemma33_isDartFrontier {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    {D : G.PlaneDrawing} (hmin : IsFrontierMinimal {s | IsCycleSplitAt N h s} G σ lab D) :
    ∃ u, ∃ c : G.Walk u u, ∃ κ : Fin m → W, IsDartFrontier c m κ ∧ (∀ e, e ∈ c.edges ↔ e ∈ D.frontierEdges) ∧
      ∀ i : Fin m, ∀ x ∈ cycleBlock N h (b i), κ i = lab x := by
  sorry

end Lemma33

end Nanuq
