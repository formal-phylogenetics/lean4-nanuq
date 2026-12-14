module

public import Nanuq.SplitSystems.Grove
public import Nanuq.SplitSystems.GroveStructure.Splits

/-!
# The structure of the grove: the trees of the parent choices of a binary level-1 network

The facts on the trees of the grove that the paper uses throughout the sections "Quartet distance for level-1 networks" and
"Splits graphs from the network quartet distance", in one place.

## Definitions

* `cycleBlock N h u`: the taxa attached to the cycle of `h` at its vertex `u`, the part `X_i` of the partition at a cycle.
* `CycleOrder N h m b P t`: the vertices `b 0 = h, b 1, …, b (m - 1)` of the cycle at which taxa attach, in their order
  around it, with the paths `P i ++ [(t i, b (i + 1))]` of the cycle between them. The last arc `t (m - 1)` enters `h`
  from the side of `b (m - 1)`.
* `lowerUnion B i = X_0 ∪ ⋯ ∪ X_i` and `upperUnion B j = X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}`: the sides of the cycle splits
  (eq:s1) and (eq:s2).
* `IsCutEdgeOf N c s`, `InducesCycleEdge N c e s`: the edge of the tree `T_c` with the split `s` is a cut edge of `T_c`,
  or is the cycle edge of `N⁻` given by the arc `e`. An edge of `T_c` is a maximal chain of arcs kept by `c` below
  `LSA(X)`, whose clusters under `c` are a side of its split.
* `IsCutSplit`, `IsCycleSplit`, `IsCycleSplitAt N h`: cut splits, cycle splits, and the cycle splits of the cycle of `h`.
* `SameBigChoices N c c'`: `c` and `c'` keep the same arc at the hybrid node of every cycle of `N⁻` of size at least `4`.

## Results

* `exists_cycleOrder`: every cycle of `N⁻` has its attachments in a cyclic order.
* `displayedSides_eq_iff`: **two parent choices give the same tree exactly when they keep the same arcs at the cycles of
  size at least `4`**.
* `card_grove_keep`: for a cycle of size at least `4` and one of its hybrid arcs, the trees of the grove whose parent
  choices keep that arc are `2^{k-1}`.
* `mem_splitsOf_displayedSides_iff`: the splits of `T_c` are the cut splits of `N⁻` and the splits of the cycle edges that
  `c` induces on its cycles of size at least `4`.
* `exists_inducesCycleEdge_iff`: on a cycle of size `m ≥ 4`, the cycle edges induced by `c` give the splits (eq:s1),
  `1 ≤ i ≤ m - 3`, when `c` deletes `t (m - 1)`, and the splits (eq:s2), `2 ≤ j ≤ m - 2`, otherwise.

The source omits the proofs: these facts "follow straightforwardly from definitions" and Figure 7 (lines 1460-1478).
They are proved in `Nanuq/SplitSystems/GroveStructure/`: `Clusters.lean` computes the clusters of a tree of the grove by
the cuts of the network, `Order.lean` orders the attachments of a cycle and computes the clusters of its arcs, and
`Splits.lean` reads off the splits and the trees.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

/-! ### Definitions -/

section Defs

variable (N : RootedNetwork V E X)

/-- The taxa attached to the cycle of `h` at its vertex `u`: the part `X_i` at `u` of "the partition of `X` obtained from
the connected components of the graph resulting from removing all edges of `C` from `N⁻`" (lines 1482-1484). -/
def cycleBlock (h u : V) : Finset X :=
  univ.filter fun x => IsAttachment N h x u

/-- **The vertices of a cycle of `N⁻` in their order around it**: `b 0 = h`, `b 1`, …, `b (m - 1)` are the vertices of the
cycle at which taxa attach, and the cycle is the union of the `m` paths from `b i` to `b (i + 1)` through its other
vertices ("the ordering of these sets reflects the ordering around the cycle, so that `X_0` is the descendants of the
hybrid node, and `X_1, X_{m-1}` are its neighbors, etc.", lines 1484-1488). -/
structure CycleOrder (h : V) (m : ℕ) [NeZero m] (b : Fin m → V) (P : Fin m → List (E × V)) (t : Fin m → E) :
    Prop where
  base : b 0 = h
  walk : ∀ i, N.IsWalk (b i) (P i ++ [(t i, b (i + 1))]) (b (i + 1))
  cover : ∀ f ∈ N.graph.blobArcs h, ∃ i, f = t i ∨ f ∈ (P i).map Prod.fst
  arc_last : ∀ i, t i ∈ N.graph.blobArcs h
  arc_mem : ∀ i, ∀ f ∈ (P i).map Prod.fst, f ∈ N.graph.blobArcs h
  ne_of_mem : ∀ i j, ∀ c ∈ (P i).map Prod.snd, c ≠ b j
  eq_of_mem : ∀ i j, ∀ c ∈ (P i).map Prod.snd, c ∈ (P j).map Prod.snd → i = j
  inj : Function.Injective b
  attach : ∀ u, (∃ x, IsAttachment N h x u) ↔ ∃ i, b i = u

variable {N} in
/-- `X_0 ∪ X_1 ∪ ⋯ ∪ X_i`, the side of the splits (eq:s1). -/
def lowerUnion {m : ℕ} (B : Fin m → Finset X) (i : ℕ) : Finset X :=
  univ.filter fun x => ∃ l : Fin m, l.val ≤ i ∧ x ∈ B l

variable {N} in
/-- `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}`, the side of the splits (eq:s2). -/
def upperUnion {m : ℕ} (B : Fin m → Finset X) (j : ℕ) : Finset X :=
  univ.filter fun x => ∃ l : Fin m, (l.val = 0 ∨ j < l.val) ∧ x ∈ B l

/-- The edge of the tree `T_c` with the split `s` is a cut edge of `T_c`: one of the arcs of `N⁻` that it conjoins is a cut
edge of `N⁻`. -/
def IsCutEdgeOf (c : N.ParentChoice) (s : Split X) : Prop :=
  ∃ e, e ∉ N.deletedArcs c ∧ Quartet.IsMinusArc N e ∧ N.graph.underlying.IsBridge e ∧
    N.displayedCluster c (N.graph.target e) ∈ s.val

/-- The cycle edge `e` of `N⁻` induces a cycle edge `ē` of `T_c`, with split `s`: `e` is an undirected edge of `N⁻` in a
cycle, kept by `c`, its cluster is a side of `s`, and the edge of `T_c` with the split `s` conjoins no cut edge. -/
def InducesCycleEdge (c : N.ParentChoice) (e : E) (s : Split X) : Prop :=
  e ∉ N.deletedArcs c ∧ Quartet.IsMinusArc N e ∧ N.IsTreeArc e ∧ ¬ N.graph.underlying.IsBridge e ∧
    N.displayedCluster c (N.graph.target e) ∈ s.val ∧ ¬ IsCutEdgeOf N c s

/-- A cut split (`def:cycle-cut-split`): "`s = s_ē` for a cut edge `ē` on some `T ∈ 𝒢`" (lines 1231-1233). -/
def IsCutSplit (s : Split X) : Prop := ∃ c, IsCutEdgeOf N c s

/-- A cycle split (`def:cycle-cut-split`): "`s = s_ē` for a cycle edge `ē` on some `T ∈ 𝒢`" (lines 1231-1233). -/
def IsCycleSplit (s : Split X) : Prop := ∃ c e, InducesCycleEdge N c e s

/-- The cycle splits that arise from the edges of the cycle of `h`. -/
def IsCycleSplitAt (h : V) (s : Split X) : Prop :=
  ∃ c, ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c e s

/-- `c` and `c'` keep the same arc at the hybrid node of every cycle of `N⁻` of size at least `4`. -/
def SameBigChoices (c c' : N.ParentChoice) : Prop :=
  ∀ v : {v : V // v ≠ N.root}, v.val ∈ bigCycles N → c v = c' v

end Defs

/-! ### The structures of `Nanuq/SplitSystems/GroveStructure/Order.lean` -/

section Bridge

variable {N : RootedNetwork V E X} {h : V} {m : ℕ} [NeZero m] {b : Fin m → V} {P : Fin m → List (E × V)}
  {t : Fin m → E}

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The order of the attachments, read on `Nanuq.GS.CycleOrder`. -/
private theorem cycleOrder_of_gs (hO : GS.CycleOrder N h m b P t) : CycleOrder N h m b P t :=
  ⟨hO.base, hO.walk, hO.cover, hO.arc_last, hO.arc_mem, hO.ne_of_mem, hO.eq_of_mem, hO.inj, hO.attach⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The order of the attachments, as `Nanuq.GS.CycleOrder`. -/
private theorem CycleOrder.toGS (hO : CycleOrder N h m b P t) : GS.CycleOrder N h m b P t :=
  ⟨hO.base, hO.walk, hO.cover, hO.arc_last, hO.arc_mem, hO.ne_of_mem, hO.eq_of_mem, hO.inj, hO.attach⟩

omit [Fintype E] [DecidableEq X] in
/-- The cycles of size at least `4`. -/
private theorem mem_bigCycles_iff {h : V} : h ∈ bigCycles N ↔ GS.IsBig N h := by
  simp only [bigCycles, mem_filter, mem_univ, true_and]
  rfl

omit [Fintype V] [Fintype E] in
/-- The edge of `T_c` with the split `s` is a cut edge exactly when `s` is a cut split of `N⁻`. -/
private theorem isCutEdgeOf_iff (hN : N.IsPhylogenetic) (c : N.ParentChoice) (s : Split X) :
    IsCutEdgeOf N c s ↔ s ∈ splitsOf (treeOfBlobs N) :=
  (GS.mem_splitsOf_treeOfBlobs_iff hN c s).symm

omit [Fintype V] [Fintype E] in
/-- A cycle edge, read on `Nanuq.GS.CycleEdge`. -/
private theorem inducesCycleEdge_iff (hN : N.IsPhylogenetic) (c : N.ParentChoice) (e : E) (s : Split X) :
    InducesCycleEdge N c e s ↔ GS.CycleEdge N c e s := by
  unfold InducesCycleEdge GS.CycleEdge
  rw [isCutEdgeOf_iff hN]

omit [Fintype V] [Fintype E] [NeZero m] in
/-- The side (eq:s1), read on `Nanuq.GS.lowerSide`. -/
private theorem lowerUnion_eq (j : ℕ) : lowerUnion (fun l => cycleBlock N h (b l)) j = GS.lowerSide N h b j := by
  ext x
  simp [lowerUnion, cycleBlock, GS.lowerSide]

omit [Fintype V] [Fintype E] [NeZero m] in
/-- The side (eq:s2), read on `Nanuq.GS.upperSide`. -/
private theorem upperUnion_eq (j : ℕ) : upperUnion (fun l => cycleBlock N h (b l)) j = GS.upperSide N h b j := by
  ext x
  simp [upperUnion, cycleBlock, GS.upperSide]

end Bridge

/-! ### Results -/

variable {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
include hN hBin hLevel

set_option linter.unusedSectionVars false in
/-- **Every cycle of `N⁻` has its attachments in a cyclic order**, as many as its size. The cycle is walked from `h`
against one arc into it, up one side to the top, down the other side, and back to `h` along the other arc; the walk is
cut at the vertices where taxa attach (`Nanuq.GS.exists_cycleOrder`). -/
theorem exists_cycleOrder {h : V} (hC : IsMinusCycle N h) :
    ∃ (m : ℕ) (_ : NeZero m) (b : Fin m → V) (P : Fin m → List (E × V)) (t : Fin m → E),
      minusCycleSize N h = m ∧ CycleOrder N h m b P t := by
  obtain ⟨m, hm, b, P, t, hsize, hO⟩ := GS.exists_cycleOrder hN hBin hLevel hC
  exact ⟨m, hm, b, P, t, hsize, cycleOrder_of_gs hO⟩

/-- **Two parent choices give the same tree exactly when they keep the same arcs at the cycles of size at least `4`.**
The splits of a tree of the grove are the cut splits and the splits of the cycle edges (`mem_splitsOf_displayedSides_iff`),
and the cluster of an arc of a cycle depends only on the arc deleted at its reticulation; so equal choices at the big
cycles give equal trees. When the choices differ at a big cycle, a split (eq:s1) of one tree is not a split of the
other: it is no cut split, no split (eq:s2) of the cycle, and no split of another cycle, whose sides each lie in one
block (`Nanuq.GS.displayedSides_eq_iff`). -/
theorem displayedSides_eq_iff (c c' : N.ParentChoice) :
    N.displayedSides c = N.displayedSides c' ↔ SameBigChoices N c c' := by
  rw [GS.displayedSides_eq_iff hN hBin hLevel]
  exact forall_congr' fun v => imp_congr_left mem_bigCycles_iff.symm

/-- **Half of the grove keeps a given hybrid arc of a cycle of size at least `4`.** The trees are determined by the arcs
kept at the big cycles (`displayedSides_eq_iff`), and those keeping `k` are those of the choices with `k` at `h` and
any of the two arcs at each of the other big cycles (`Nanuq.GS.card_image_keep`). -/
theorem card_grove_keep {h : V} (hh : h ∈ bigCycles N) {k : E} (hk : N.graph.target k = h) :
    ((grove N).filter fun T => ∃ c : N.ParentChoice, T = N.displayedSides c ∧ k ∉ N.deletedArcs c).card =
      2 ^ ((bigCycles N).card - 1) := by
  have hbig := mem_bigCycles_iff.1 hh
  have hr := GS.ne_root_of_isBig hN hbig
  have hkd : ∀ c : N.ParentChoice, k ∉ N.deletedArcs c ↔ (c ⟨h, hr⟩).val = k := fun c => by
    rw [GS.mem_deletedArcs_iff (v := ⟨h, hr⟩) hk, not_not]
  have hfilter : ((grove N).filter fun T => ∃ c : N.ParentChoice, T = N.displayedSides c ∧ k ∉ N.deletedArcs c) =
      (univ.filter fun c : N.ParentChoice => (c ⟨h, GS.ne_root_of_isBig hN hbig⟩).val = k).image
        N.displayedSides := by
    ext T
    simp only [grove, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨-, c, rfl, hc⟩
      exact ⟨c, (hkd c).1 hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, rfl⟩, c, rfl, (hkd c).2 hc⟩
  have hb : bigCycles N = univ.filter (GS.IsBig N) := by
    ext v
    exact (mem_bigCycles_iff).trans (by simp)
  rw [hfilter, hb]
  exact GS.card_image_keep hN hBin hLevel hbig hk

/-- **The splits of a tree of the grove**: the cut splits of `N⁻`, and the splits of the cycle edges that `c` induces on the
cycles of size at least `4`. A split of `T_c` is the split of the cluster of the target of a kept arc. A bridge has a cut
split, or no split when it is above `LSA(X)`; an arc into a reticulation has the cluster of the bridge below it; an arc
of a cycle with all taxa below its reticulation has no split; and on a cycle of size at most `3` every cluster is a
single block or the complement of one, a cut split (`Nanuq.GS.mem_splitsOf_displayedSides_iff`). -/
theorem mem_splitsOf_displayedSides_iff (c : N.ParentChoice) (s : Split X) :
    s ∈ splitsOf (N.displayedSides c) ↔
      s ∈ splitsOf (treeOfBlobs N) ∨ ∃ h ∈ bigCycles N, ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c e s := by
  rw [GS.mem_splitsOf_displayedSides_iff hN hBin hLevel]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨h, hh, e, he, hce⟩
    exact ⟨h, mem_bigCycles_iff.2 hh, e, he, (inducesCycleEdge_iff hN c e s).2 hce⟩
  · rintro ⟨h, hh, e, he, hce⟩
    exact ⟨h, mem_bigCycles_iff.1 hh, e, he, (inducesCycleEdge_iff hN c e s).1 hce⟩

set_option linter.unusedVariables false in
/-- **The cycle edges induced on a cycle of size `m ≥ 4`**: the splits (eq:s1), `1 ≤ i ≤ m - 3`, when `c` deletes the arc
`t (m - 1)` into the hybrid node from the side of `b (m - 1)`, and the splits (eq:s2), `2 ≤ j ≤ m - 2`, when it deletes
the other. With one arc into `h` deleted the cycle is a path, and the arc between `b i` and `b (i + 1)` cuts it in
two: every other arc crossing the cut is deleted, so its cluster is the set of taxa attached on one side, a run of
blocks around the cycle. At the ends of the range a side is a single block, a cut split, or there is no split; inside
it each side has two blocks, which no cut edge separates (`Nanuq.GS.exists_cycleEdge_iff`). -/
theorem exists_inducesCycleEdge_iff {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m]
    (hm : minusCycleSize N h = m) (h4 : 4 ≤ m) {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E}
    (hO : CycleOrder N h m b P t) (c : N.ParentChoice) (s : Split X) :
    (∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c e s) ↔
      (t (-1) ∈ N.deletedArcs c ∧
          ∃ i, 1 ≤ i ∧ i ≤ m - 3 ∧ lowerUnion (fun l => cycleBlock N h (b l)) i ∈ s.val) ∨
        (t (-1) ∉ N.deletedArcs c ∧
          ∃ j, 2 ≤ j ∧ j ≤ m - 2 ∧ upperUnion (fun l => cycleBlock N h (b l)) j ∈ s.val) := by
  simp only [lowerUnion_eq, upperUnion_eq]
  rw [← GS.exists_cycleEdge_iff hN hBin hLevel hC h4 hO.toGS c s]
  exact exists_congr fun e => and_congr_right fun _ => inducesCycleEdge_iff hN c e s

end Nanuq
