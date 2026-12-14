module

public import Nanuq.SplitsGraphs.Theorem34.Bridges
public import Nanuq.SplitsGraphs.Theorem34.Classes
public import Nanuq.SplitsGraphs.Lemma33
public import Nanuq.SplitSystems.Circular

/-!
# Theorem 34: the frontier of a frontier-minimal splits graph for `𝒮(N⁻)`

The steps of the proof of Theorem 34 (lines 1577-1613) that describe the frontier of a frontier-minimal splits graph
`G` for `𝒮(N⁻)`, the boundary of its outer face (`SimpleGraph.PlaneDrawing.frontierEdges_eq_edgeSet_boundary`).

* `Nanuq.T34.isTwoConnected_toSubgraph`, `Nanuq.T34.exists_isMaximalTwoConnected`,
  `Nanuq.T34.exists_isCycle_of_mem_edgeSet`: a cycle is 2-connected and lies in a maximal 2-connected subgraph, a
  block, each of whose edges lies on a cycle of the block.
* `Nanuq.T34.inSameBlob_iff_mem_edgeSet`: **the blobs are the blocks**: the edges in the blob of an edge of a block are
  the edges of the block. A cycle sharing an edge with a block lies in it
  (`SimpleGraph.Blocks.toSubgraph_le_of_isMaximalTwoConnected`), and a block is built from a cycle by adding ears
  (`SimpleGraph.Blocks.earBuilt_top`), each on a cycle with an edge built before.
* `Nanuq.T34.eq_of_isCycleSplitAt`: **a cycle split is a split of one cycle only**: two cycles sharing a split would
  have, on the tree of a parent choice keeping the arcs that give the shared split at the first cycle and a split of the
  second incompatible with it, two incompatible splits.
* `Nanuq.T34.ncard_setOf_isCycleSplitAt`: a cycle of size `m ≥ 4` has `2(m - 3)` splits, as Lemma 33 counts them on the
  frontier of a frontier-minimal splits graph for them.
* `Nanuq.T34.exists_isBridge_sep`: **a bridge separates the edges of two cycles**: an edge coloured by a split of a
  cycle `C` and an edge coloured by a split of another cycle lie on the two sides of the bridge of the cut split
  `X_k | X ∖ X_k` of a block of `C` (the argument of `Nanuq.theorem34_blobs`).
* `Nanuq.T34.exists_isCycle_frontier`: **the frontier of the blob of a cycle**: for a cycle `C` of `N⁻` of size
  `m ≥ 4`, the frontier edges coloured by the splits of `C` are the edges of a cycle `Z_C` of `G` with `4(m - 3)` edges.
  The block holding a frontier edge coloured by a split of `C` has its frontier edges on a cycle
  (`SimpleGraph.PlaneDrawing.exists_isCycle_frontierEdges_block`); these are the frontier edges coloured by the splits
  of `C`: those are in the blob of the first (Proposition 30 (3) and the connectedness of the incompatibility graph on
  the splits of `C`), and a frontier edge of the block coloured by the split of another cycle would be separated from
  the first by a bridge, which the block, 2-connected, does not contain.
* `Nanuq.T34.mem_frontierEdges_cases`, `Nanuq.T34.exists_frontier_of_isCutSplit`, `Nanuq.T34.ne_of_isCycleSplitAt`:
  **the frontier is made of bridges and the cycles `Z_C`**: a frontier edge is the bridge of a cut split, the only
  edge of its colour, or an edge of some `Z_C`; each cut split colours a single frontier edge; and the cycles `Z_C` of
  different cycles have no common vertex.
-/

public section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.T34

/-! ### Blocks -/

section Blocks

variable {W : Type*} {G : SimpleGraph W}

/-- **A cycle is 2-connected**: it has three distinct vertices, it is connected, and it stays connected when a vertex is
removed (`SimpleGraph.Blocks.connected_deleteVerts_toSubgraph`). -/
theorem isTwoConnected_toSubgraph {u : W} {c : G.Walk u u} (hc : c.IsCycle) : c.toSubgraph.coe.IsTwoConnected := by
  have h3 := hc.three_le_length
  have hinj := hc.getVert_injOn
  have hmem : ∀ i, c.getVert i ∈ c.toSubgraph.verts := fun i =>
    (SimpleGraph.Walk.mem_verts_toSubgraph c).2 (c.getVert_mem_support i)
  have hne : ∀ i j, 0 < i → i ≤ c.length → 0 < j → j ≤ c.length → i ≠ j → c.getVert i ≠ c.getVert j :=
    fun i j hi hi' hj hj' hij he => hij (hinj ⟨hi, hi'⟩ ⟨hj, hj'⟩ he)
  refine ⟨⟨⟨_, hmem 1⟩, ⟨_, hmem 2⟩, ⟨_, hmem 3⟩, ?_, ?_, ?_⟩,
    SimpleGraph.Subgraph.connected_iff'.1 c.toSubgraph_connected, fun v => ?_⟩
  · exact fun h => hne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (congrArg Subtype.val h)
  · exact fun h => hne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (congrArg Subtype.val h)
  · exact fun h => hne 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (congrArg Subtype.val h)
  · rw [SimpleGraph.Blocks.connected_induce_compl_iff]
    exact SimpleGraph.Blocks.connected_deleteVerts_toSubgraph hc v

/-- **A cycle lies in a block**, a maximal 2-connected subgraph: among the finitely many 2-connected subgraphs containing
it, take a maximal one. -/
theorem exists_isMaximalTwoConnected [Finite W] {u : W} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ B : G.Subgraph, B.IsMaximalTwoConnected ∧ c.toSubgraph ≤ B := by
  obtain ⟨B, hcB, hmax⟩ := (Set.toFinite {B : G.Subgraph | c.toSubgraph ≤ B ∧ B.coe.IsTwoConnected}).exists_le_maximal
    (a := c.toSubgraph) ⟨le_rfl, isTwoConnected_toSubgraph hc⟩
  exact ⟨B, ⟨hmax.1.2, fun B' hBB' hB' => le_antisymm (hmax.2 ⟨hcB.trans hBB', hB'⟩ hBB') hBB'⟩, hcB⟩

/-- **A block holds the blob of each of its edges**: a cycle sharing an edge with a block meets it in the two ends of
that edge, so it lies in the block (`SimpleGraph.Blocks.toSubgraph_le_of_isMaximalTwoConnected`). -/
theorem mem_edgeSet_of_inSameBlob {B : G.Subgraph} (hB : B.IsMaximalTwoConnected) {e f : Sym2 W}
    (he : e ∈ B.edgeSet) (hef : InSameBlob G e f) : f ∈ B.edgeSet := by
  have step : ∀ {g f : Sym2 W}, g ∈ B.edgeSet → OnCommonCycle G g f → f ∈ B.edgeSet := by
    rintro g f hg ⟨w, c, hc, hgc, hfc⟩
    induction g using Sym2.ind with
    | _ a a' =>
      have hadj : B.Adj a a' := hg
      have hle := SimpleGraph.Blocks.toSubgraph_le_of_isMaximalTwoConnected hB hc
        (c.fst_mem_support_of_mem_edges hgc) (c.snd_mem_support_of_mem_edges hgc) (B.edge_vert hadj)
        (B.edge_vert hadj.symm) (B.adj_sub hadj).ne
      exact SimpleGraph.Subgraph.edgeSet_mono hle ((SimpleGraph.Walk.mem_edges_toSubgraph c).2 hfc)
  induction hef with
  | single h => exact step he h
  | tail _ h ih => exact step ih h

/-- **An edge of a 2-connected subgraph lies on a cycle of it**: it is no bridge of the subgraph
(`SimpleGraph.Blocks.not_isBridge_of_isTwoConnected`), and a cycle of the subgraph is a cycle of `G`. -/
theorem exists_isCycle_of_mem_edgeSet {B : G.Subgraph} (hB : B.coe.IsTwoConnected) {e : Sym2 W}
    (he : e ∈ B.edgeSet) : ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ e ∈ c.edges ∧ ∀ f ∈ c.edges, f ∈ B.edgeSet := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : B.Adj x y := he
    set x' : B.verts := ⟨x, B.edge_vert hxy⟩
    set y' : B.verts := ⟨y, B.edge_vert hxy.symm⟩
    have hadj : B.coe.Adj x' y' := hxy
    have hnb := SimpleGraph.Blocks.not_isBridge_of_isTwoConnected hB x' y'
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem hadj] at hnb
    push Not at hnb
    obtain ⟨u, p, hp, hpe⟩ := hnb
    refine ⟨B.hom u, p.map B.hom,
      (SimpleGraph.Walk.isCycle_map_iff_of_injective SimpleGraph.Subgraph.hom_injective).2 hp,
      ?_, fun f hf => ?_⟩
    · rw [SimpleGraph.Walk.edges_map]
      exact List.mem_map.2 ⟨_, hpe, rfl⟩
    · rw [SimpleGraph.Walk.edges_map] at hf
      obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
      induction f' using Sym2.ind with
      | _ a b => exact p.adj_of_mem_edges hf'

/-- An edge of a 2-connected subgraph is in a blob. -/
theorem inBlob_of_mem_edgeSet {B : G.Subgraph} (hB : B.coe.IsTwoConnected) {e : Sym2 W} (he : e ∈ B.edgeSet) :
    InBlob G e := by
  obtain ⟨u, c, hc, hec, -⟩ := exists_isCycle_of_mem_edgeSet hB he
  exact ⟨u, c, hc, hec, hec⟩

/-- **A 2-connected subgraph lies on one side of a bridge**: it contains no bridge of `G`, its edges being on cycles, so
a walk inside it avoids the bridge. -/
theorem reachable_deleteEdges_of_mem_verts {B : G.Subgraph} (hB : B.coe.IsTwoConnected) {b : Sym2 W}
    (hb : G.IsBridge b) {u v : W} (hu : u ∈ B.verts) (hv : v ∈ B.verts) : (G.deleteEdges {b}).Reachable u v := by
  have hbB : b ∉ B.edgeSet := fun hbB => by
    obtain ⟨w, c, hc, hbc, -⟩ := exists_isCycle_of_mem_edgeSet hB hbB
    exact hb.notMem_edges_of_isCycle hc hbc
  obtain ⟨p⟩ := hB.2.1.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨(p.map B.hom).toDeleteEdges {b} fun f hf hfb => hbB ?_⟩
  rw [Set.mem_singleton_iff] at hfb
  subst hfb
  rw [SimpleGraph.Walk.edges_map] at hf
  obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
  induction f' using Sym2.ind with
  | _ a b => exact p.adj_of_mem_edges hf'

/-- An ear-built subgraph is connected: a cycle is, and an ear meets the subgraph it is added to. -/
theorem connected_of_earBuilt {H : G.Subgraph} (hH : SimpleGraph.Blocks.EarBuilt H) : H.Connected := by
  induction hH with
  | cycle c _ => exact c.toSubgraph_connected
  | @ear H x y P _ _ _ hx _ _ _ ih =>
    exact SimpleGraph.Subgraph.connected_sup ih.preconnected P.toSubgraph_connected.preconnected
      ⟨x, hx, P.start_mem_verts_toSubgraph⟩

/-- Two vertices of a connected subgraph are joined by a path of `G` through its vertices and along its edges. -/
theorem exists_isPath_of_connected {H : G.Subgraph} (hH : H.Connected) {x y : W} (hx : x ∈ H.verts)
    (hy : y ∈ H.verts) :
    ∃ q : G.Walk x y, q.IsPath ∧ (∀ v ∈ q.support, v ∈ H.verts) ∧ ∀ e ∈ q.edges, e ∈ H.edgeSet := by
  obtain ⟨p, hp⟩ := (H.connected_iff_forall_exists_walk_subgraph.1 hH).2 hx hy
  refine ⟨p.bypass, p.bypass_isPath, fun v hv => hp.1 ((SimpleGraph.Walk.mem_verts_toSubgraph p).2
    (p.support_bypass_subset_support hv)), fun e he => SimpleGraph.Subgraph.edgeSet_mono hp
    ((SimpleGraph.Walk.mem_edges_toSubgraph p).2 (p.edges_bypass_subset_edges he))⟩

/-- **Any two edges of an ear-built subgraph are in one blob**: the edges of the first cycle lie on it; an ear `P` from
`x` to `y ≠ x` and a path of the subgraph from `x` to `y` make a cycle (`SimpleGraph.Blocks.isCycle_append_reverse`)
through the edges of `P` and an edge of the subgraph. -/
theorem inSameBlob_of_earBuilt {H : G.Subgraph} (hH : SimpleGraph.Blocks.EarBuilt H) :
    ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, InSameBlob G e f := by
  induction hH with
  | cycle c hc =>
    intro e he f hf
    rw [SimpleGraph.Walk.mem_edges_toSubgraph] at he hf
    exact .single ⟨_, c, hc, he, hf⟩
  | @ear H x y P hHe hP hxy hx hy hint hnot ih =>
    obtain ⟨q, hq, hqs, hqe⟩ := exists_isPath_of_connected (connected_of_earBuilt hHe) hx hy
    -- an edge of the path, in `H`
    obtain ⟨g, hg⟩ : ∃ g, g ∈ q.edges := by
      cases q with
      | nil => exact absurd rfl hxy
      | @cons _ v _ h q' => exact ⟨s(x, v), by simp⟩
    have hgH := hqe g hg
    have hC := SimpleGraph.Blocks.isCycle_append_reverse P q hP hq (fun w hwP hwq => hint w hwP (hqs w hwq))
      ⟨g, hg, fun hgP => hnot g hgP hgH⟩
    have hPC : ∀ e ∈ P.edges, e ∈ (P.append q.reverse).edges := fun e he => by
      rw [SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ he
    have hgC : g ∈ (P.append q.reverse).edges := by
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse]
      exact List.mem_append_right _ (List.mem_reverse.2 hg)
    intro e he f hf
    rw [SimpleGraph.Subgraph.edgeSet_sup, Set.mem_union, SimpleGraph.Walk.mem_edges_toSubgraph] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact ih e he f hf
    · exact (ih e he g hgH).tail ⟨_, _, hC, hgC, hPC f hf⟩
    · exact Relation.TransGen.head ⟨_, _, hC, hPC e he, hgC⟩ (ih g hgH f hf)
    · exact .single ⟨_, _, hC, hPC e he, hPC f hf⟩

/-- **The blobs in a block are its edges**: an edge of a block `B` and another edge are in one blob exactly when the
other is an edge of `B`. A block is built from a cycle by adding ears (Diestel, Proposition 3.1.1,
`SimpleGraph.Blocks.earBuilt_top`), so its edges are in one blob (`inSameBlob_of_earBuilt`); conversely it holds the blob
of each of its edges (`mem_edgeSet_of_inSameBlob`). -/
theorem inSameBlob_iff_mem_edgeSet [Finite W] {B : G.Subgraph} (hB : B.IsMaximalTwoConnected) {e f : Sym2 W}
    (he : e ∈ B.edgeSet) : InSameBlob G e f ↔ f ∈ B.edgeSet := by
  refine ⟨mem_edgeSet_of_inSameBlob hB he, fun hf => ?_⟩
  -- the blobs of `B` map to blobs of `G`
  have hmap : ∀ {e₁ f₁ : Sym2 B.verts}, InSameBlob B.coe e₁ f₁ →
      InSameBlob G (Sym2.map B.hom e₁) (Sym2.map B.hom f₁) := by
    have step : ∀ {e₁ f₁ : Sym2 B.verts}, OnCommonCycle B.coe e₁ f₁ →
        OnCommonCycle G (Sym2.map B.hom e₁) (Sym2.map B.hom f₁) := by
      rintro e₁ f₁ ⟨u, c, hc, he₁, hf₁⟩
      refine ⟨B.hom u, c.map B.hom,
        (SimpleGraph.Walk.isCycle_map_iff_of_injective SimpleGraph.Subgraph.hom_injective).2 hc, ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_map]
        exact List.mem_map_of_mem he₁
      · rw [SimpleGraph.Walk.edges_map]
        exact List.mem_map_of_mem hf₁
    intro e₁ f₁ h₁
    induction h₁ with
    | single h => exact .single (step h)
    | tail _ h ih => exact ih.tail (step h)
  -- the edges of `B` as edges of its own graph
  have hlift : ∀ g ∈ B.edgeSet, ∃ g₁ : Sym2 B.verts, g₁ ∈ (⊤ : B.coe.Subgraph).edgeSet ∧ Sym2.map B.hom g₁ = g := by
    intro g hg
    induction g using Sym2.ind with
    | _ a a' =>
      have hadj : B.Adj a a' := hg
      exact ⟨s(⟨a, B.edge_vert hadj⟩, ⟨a', B.edge_vert hadj.symm⟩), hadj, rfl⟩
  obtain ⟨e₁, he₁, rfl⟩ := hlift e he
  obtain ⟨f₁, hf₁, rfl⟩ := hlift f hf
  exact hmap (inSameBlob_of_earBuilt (SimpleGraph.Blocks.earBuilt_top hB.1) e₁ he₁ f₁ hf₁)

/-- An edge in a blob with another edge is in a blob. -/
theorem inBlob_of_inSameBlob {e f : Sym2 W} (hef : InSameBlob G e f) : InBlob G e := by
  obtain ⟨g, ⟨u, c, hc, he, -⟩, -⟩ := Relation.TransGen.head'_iff.1 hef
  exact ⟨u, c, hc, he, he⟩

end Blocks

/-! ### Splits -/

section Splits

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Compatibility of splits is symmetric. -/
theorem compatible_comm {s t : Split X} : s.Compatible t ↔ t.Compatible s :=
  ⟨fun ⟨A, hA, B, hB, hAB⟩ => ⟨B, hB, A, hA, hAB.symm⟩, fun ⟨A, hA, B, hB, hAB⟩ => ⟨B, hB, A, hA, hAB.symm⟩⟩

/-- Two splits of one unrooted tree are compatible. -/
theorem compatible_of_mem_splitsOf {T : Finset (Finset X)} (hT : IsUnrootedTree T) {s s' : Split X}
    (hs : s ∈ splitsOf T) (hs' : s' ∈ splitsOf T) : s.Compatible s' := by
  obtain ⟨A, hA, hAT⟩ := (mem_filter.1 hs).2
  obtain ⟨B, hB, hBT⟩ := (mem_filter.1 hs').2
  rcases hT.compatible hAT hBT with h | h | h | h
  · exact ⟨A, hA, Bᶜ, compl_mem_val hB, disjoint_compl_right_iff.2 h⟩
  · exact ⟨Aᶜ, compl_mem_val hA, B, hB, disjoint_compl_left_iff.2 h⟩
  · exact ⟨A, hA, B, hB, h⟩
  · refine ⟨Aᶜ, compl_mem_val hA, Bᶜ, compl_mem_val hB, disjoint_compl_left_iff.2 fun x hx => ?_⟩
    have := h ▸ mem_univ x
    rw [mem_union] at this
    rw [mem_compl] at hx
    tauto

end Splits

/-! ### The splits of the cycles -/

section Cycles

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
include hN hBin hLevel

/-- **Every split of a cycle is incompatible with another split of the cycle**: the incompatibility graph on the splits
of the cycle is connected (`Nanuq.T34.rel_of_isCycleSplitAt`) and has an edge. -/
theorem exists_not_compatible_of_isCycleSplitAt {h : V} (hh : h ∈ bigCycles N) {s : Split X}
    (hs : IsCycleSplitAt N h s) : ∃ s', IsCycleSplitAt N h s' ∧ ¬ s.Compatible s' := by
  obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  exact (rel_of_isCycleSplitAt hN hBin hLevel hC hm (hm ▸ h4) hO
    (fun s₁ s₂ => (∃ s', IsCycleSplitAt N h s' ∧ ¬ s₁.Compatible s') ∧
      ∃ s', IsCycleSplitAt N h s' ∧ ¬ s₂.Compatible s')
    (fun _ _ hR => ⟨hR.2, hR.1⟩) (fun _ _ _ _ hR hR' => ⟨hR.1, hR'.2⟩)
    (fun s₁ s₂ hs₁ hs₂ hnc => ⟨⟨s₂, hs₂, hnc⟩, ⟨s₁, hs₁, fun hc => hnc (compatible_comm.1 hc)⟩⟩) hs hs).1

/-- The splits of a cycle of size at least `4` are incompatible with others: `S_c` of `𝒮(C)` is empty. -/
theorem compatibleSplits_setOf_isCycleSplitAt {h : V} (hh : h ∈ bigCycles N) :
    compatibleSplits {s | IsCycleSplitAt N h s} = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hs, hall⟩
  obtain ⟨s', hs', hnc⟩ := exists_not_compatible_of_isCycleSplitAt hN hBin hLevel hh hs
  exact hnc (hall s' hs')

/-- `S_i` of `𝒮(C)` is `𝒮(C)`. -/
theorem incompatibleSplits_setOf_isCycleSplitAt {h : V} (hh : h ∈ bigCycles N) :
    incompatibleSplits {s | IsCycleSplitAt N h s} = {s | IsCycleSplitAt N h s} := by
  ext s
  refine ⟨fun hs => hs.1, fun hs => ?_⟩
  obtain ⟨s', hs', hnc⟩ := exists_not_compatible_of_isCycleSplitAt hN hBin hLevel hh hs
  exact ⟨hs, s', hs', hnc⟩

/-- A cycle of size `m ≥ 4` has `2(m - 3)` splits: a frontier-minimal splits graph for them exists
(`Nanuq.exists_isFrontierMinimal`, the splits being circular), with `2|𝒮(C)|` frontier edges
(`Nanuq.ncard_frontierEdges_of_isFrontierMinimal`), the edges of a cycle of length `4(m - 3)` (Lemma 33). -/
theorem ncard_setOf_isCycleSplitAt {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m]
    (hm : minusCycleSize N h = m) (h4 : 4 ≤ m) {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E}
    (hO : CycleOrder N h m b P t) : ({s | IsCycleSplitAt N h s} : Set (Split X)).ncard = 2 * (m - 3) := by
  have hh : h ∈ bigCycles N := mem_filter.2 ⟨mem_univ _, hC, hm ▸ h4⟩
  have hcirc := isCircular_setOf_isCycleSplitAt hN hBin hLevel hC hm h4 hO
  -- two taxa, in the blocks `X_0` and `X_1`
  have hX : 2 ≤ Fintype.card X := by
    obtain ⟨hne, hdisj, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
    obtain ⟨x, hx⟩ := hne 0
    obtain ⟨y, hy⟩ := hne 1
    have h01 : (0 : Fin m) ≠ 1 := fun h01 => by
      have := congrArg Fin.val h01
      rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)] at this
      omega
    exact Fintype.one_lt_card_iff.2 ⟨x, y, fun hxy => disjoint_left.1 (hdisj 0 1 h01) hx (hxy ▸ hy)⟩
  obtain ⟨n, G', σ', lab', D', hmin'⟩ := exists_isFrontierMinimal hX hcirc
  have hcount := ncard_frontierEdges_of_isFrontierMinimal hcirc hmin'
  rw [compatibleSplits_setOf_isCycleSplitAt hN hBin hLevel hh,
    incompatibleSplits_setOf_isCycleSplitAt hN hBin hLevel hh, Set.ncard_empty, zero_add] at hcount
  obtain ⟨-, u, c, hc, hce, hlen, -⟩ := lemma33 hN hBin hLevel hC hm h4 hO hmin'
  have hset : D'.frontierEdges = ↑c.edges.toFinset := by
    ext e
    rw [← hce, List.coe_toFinset, Set.mem_ofPred_eq]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges,
    hlen] at hcount
  omega

/-- Two parent choices that agree at the hybrid node of a cycle of size at least `4` induce the same splits on it: the
splits induced on the cycle depend only on the arc deleted at its hybrid node (`Nanuq.exists_inducesCycleEdge_iff`). -/
theorem exists_inducesCycleEdge_congr {h : V} (hh : h ∈ bigCycles N) {c c' : N.ParentChoice}
    (hcc : ∀ v : {v : V // v ≠ N.root}, v.val = h → c v = c' v) {s : Split X}
    (hs : ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c e s) :
    ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c' e s := by
  obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have hO' : GS.CycleOrder N h m b P t :=
    ⟨hO.base, hO.walk, hO.cover, hO.arc_last, hO.arc_mem, hO.ne_of_mem, hO.eq_of_mem, hO.inj, hO.attach⟩
  have htl : N.graph.target (t (-1)) = h := hO'.target_last hN hBin hLevel hC.1
  have hne : h ≠ N.root := htl ▸ target_ne_root hN (t (-1))
  have hdel : t (-1) ∈ N.deletedArcs c ↔ t (-1) ∈ N.deletedArcs c' :=
    GS.mem_deletedArcs_congr (v := ⟨h, hne⟩) (hcc _ rfl) htl
  have hiff := exists_inducesCycleEdge_iff hN hBin hLevel hC hm (hm ▸ h4) hO
  rcases (hiff c s).1 hs with ⟨hd, hL⟩ | ⟨hd, hU⟩
  · exact (hiff c' s).2 (Or.inl ⟨hdel.1 hd, hL⟩)
  · exact (hiff c' s).2 (Or.inr ⟨fun hd' => hd (hdel.2 hd'), hU⟩)

/-- **A cycle split is a split of one cycle only.** If the split `s` came from the cycles of `h` and `h' ≠ h`, take a
split `s'` of the cycle of `h'` incompatible with `s` (`exists_not_compatible_of_isCycleSplitAt`), and the parent
choice that agrees at `h` with one giving `s` on the cycle of `h`, and elsewhere with one giving `s'` on the cycle of
`h'`: its tree has the splits `s` and `s'` (`Nanuq.mem_splitsOf_displayedSides_iff`), which are compatible, being
splits of one tree. -/
theorem eq_of_isCycleSplitAt {h h' : V} (hh : h ∈ bigCycles N) (hh' : h' ∈ bigCycles N) {s : Split X}
    (hs : IsCycleSplitAt N h s) (hs' : IsCycleSplitAt N h' s) : h = h' := by
  by_contra hne
  obtain ⟨s', hs'', hnc⟩ := exists_not_compatible_of_isCycleSplitAt hN hBin hLevel hh' hs'
  obtain ⟨c, hc⟩ := hs
  obtain ⟨c', hc'⟩ := hs''
  let c'' : N.ParentChoice := fun v => if v.val = h then c v else c' v
  have h₁ := exists_inducesCycleEdge_congr hN hBin hLevel hh (c' := c'') (fun v hv => by simp [c'', hv]) hc
  have h₂ := exists_inducesCycleEdge_congr hN hBin hLevel hh' (c' := c'')
    (fun v hv => by simp [c'', hv, Ne.symm hne]) hc'
  have hT₁ := (mem_splitsOf_displayedSides_iff hN hBin hLevel c'' s).2 (Or.inr ⟨h, hh, h₁⟩)
  have hT₂ := (mem_splitsOf_displayedSides_iff hN hBin hLevel c'' s').2 (Or.inr ⟨h', hh', h₂⟩)
  obtain ⟨A, -, hA, -⟩ := s.property
  obtain ⟨x, -⟩ := hA
  have : Nonempty X := ⟨x⟩
  exact hnc (compatible_of_mem_splitsOf (isUnrootedTree_displayedSides hN c'') hT₁ hT₂)

end Cycles

/-! ### The frontier of a frontier-minimal splits graph for `𝒮(N⁻)` -/

section Frontier

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
  {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}
include hN hBin hLevel

/-- **The splits of `𝒮(N⁻)` on the frontier**: a frontier edge in a blob is coloured by a split of a cycle of size at
least `4`; a frontier edge coloured by a split compatible with every split is its only frontier edge, in no blob
(Proposition 30 (1)), and the incompatible splits are the splits of these cycles (`mem_incompatibleSplits_iff`). -/
theorem exists_isCycleSplitAt_of_inBlob (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D)
    {e : Sym2 W} (he : e ∈ D.frontierEdges) (heb : InBlob G e) : ∃ h ∈ bigCycles N, IsCycleSplitAt N h (σ e) := by
  have hP := proposition30 (corollary16 hN hBin hLevel) hmin
  refine (mem_incompatibleSplits_iff hN hBin hLevel _).1 ⟨color_mem hmin.1.splitNetwork he.1, ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨e₁, he₁, hnb⟩ := hP.compatible _ ⟨color_mem hmin.1.splitNetwork he.1, hall⟩
  have : e ∈ ({e₁} : Set (Sym2 W)) := he₁ ▸ ⟨he, rfl⟩
  exact hnb (Set.mem_singleton_iff.1 this ▸ heb)

/-- **Frontier edges coloured by splits of one cycle are in one blob**: Proposition 30 (3) puts frontier edges of
incompatible colours in one blob, and the incompatibility graph on the splits of the cycle is connected
(`Nanuq.T34.rel_of_isCycleSplitAt`; the step of `Nanuq.theorem34_blobs`). -/
theorem inSameBlob_of_isCycleSplitAt (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) {h : V}
    (hh : h ∈ bigCycles N) {e f : Sym2 W} (he : e ∈ D.frontierEdges) (hf : f ∈ D.frontierEdges)
    (hse : IsCycleSplitAt N h (σ e)) (hsf : IsCycleSplitAt N h (σ f)) : InSameBlob G e f := by
  have hP := proposition30 (corollary16 hN hBin hLevel) hmin
  obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have hmem : ∀ s, IsCycleSplitAt N h s → s ∈ incompatibleSplits (minusSplits N : Set (Split X)) :=
    fun s hs => (mem_incompatibleSplits_iff hN hBin hLevel s).2 ⟨h, hh, hs⟩
  refine rel_of_isCycleSplitAt hN hBin hLevel hC hm (hm ▸ h4) hO
    (fun s s' => ∀ e ∈ D.frontierEdges, σ e = s → ∀ f ∈ D.frontierEdges, σ f = s' → InSameBlob G e f)
    (fun s s' hR e he hes f hf hfs => ?_)
    (fun s s' s'' hs' hR hR' e he hes f hf hfs => ?_)
    (fun s s' hs hs' hnc => hP.pair s (hmem s hs) s' (hmem s' hs') hnc) hse hsf e he rfl f hf rfl
  · -- symmetry
    have hs := fun {e f : Sym2 W} (h : OnCommonCycle G e f) => (⟨_, _, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.2, h.choose_spec.choose_spec.2.1⟩ : OnCommonCycle G f e)
    have key : ∀ {e f : Sym2 W}, InSameBlob G e f → InSameBlob G f e := by
      intro e f hef
      induction hef with
      | single h => exact .single (hs h)
      | tail _ h ih => exact Relation.TransGen.head (hs h) ih
    exact key (hR f hf hfs e he hes)
  · -- transitivity through a frontier edge of the middle colour
    obtain ⟨g, hg, hgs⟩ : ∃ g ∈ D.frontierEdges, σ g = s' := by
      have h2 := (hP.incompatible _ (hmem s' hs')).1
      obtain ⟨g, hg⟩ := Set.nonempty_of_ncard_ne_zero (s := {f | f ∈ D.frontierEdges ∧ σ f = s'}) (by omega)
      exact ⟨g, hg.1, hg.2⟩
    exact (hR e he hes g hg hgs).trans (hR' g hg hgs f hf hfs)

/-- **A bridge separates the edges of two cycles**: an edge `e` coloured by a split of the cycle `C` of `h`, and an edge
`f` coloured by an incompatible split that is no split of `C`, have their ends on the two sides of a bridge. The split
of `f` is compatible with the splits of `C` (Lemma 32), so it has a side inside a block `X_k` of `C`
(`Nanuq.T34.exists_subset_block`); `X_k | X ∖ X_k` is a cut split (`Nanuq.T34.exists_isCutSplit_block`), the colour
of a single frontier edge, a bridge and the only edge of its colour (Proposition 30 (1),
`Nanuq.isBridge_of_frontier_eq_singleton`); the split of `e` has a side outside `X_k`; and the edges of a colour with a
side inside a side of the bridge lie on that side (`Nanuq.T34.exists_reachable_of_subset`). -/
theorem exists_isBridge_sep (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) {h : V}
    (hh : h ∈ bigCycles N) {e f : Sym2 W} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hse : IsCycleSplitAt N h (σ e))
    (hsf : σ f ∈ incompatibleSplits (minusSplits N : Set (Split X))) (hnf : ¬ IsCycleSplitAt N h (σ f)) :
    ∃ eb, G.IsBridge eb ∧ eb ∈ G.edgeSet ∧ ∀ z ∈ e, ∀ z' ∈ f, ¬ (G.deleteEdges {eb}).Reachable z z' := by
  have hP := proposition30 (corollary16 hN hBin hLevel) hmin
  have hnet := hmin.1.splitNetwork
  set S := (minusSplits N : Set (Split X))
  have hdisj : ∀ s, s ∈ compatibleSplits S → s ∉ incompatibleSplits S :=
    fun s ⟨_, hall⟩ ⟨_, t, ht, hnc⟩ => hnc (hall t ht)
  obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have h4' : 4 ≤ m := hm ▸ h4
  -- the colour of `f` has a side inside a block `X_k` of the cycle
  obtain ⟨k, D₁, hD₁, hD₁k⟩ := exists_subset_block hN hBin hLevel hC hm h4' hO (s' := σ f)
    fun s hs => (lemma32_compatible hN hBin hLevel hC hm h4' hO).2.2.2 s (σ f) hs (color_mem hnet hf) hnf
  -- `X_k | X ∖ X_k` is a cut split, the colour of a bridge
  obtain ⟨sc, hkc, hsc, hside⟩ := exists_isCutSplit_block hN hBin hLevel hC hm h4' hO k
  obtain ⟨D₂, hD₂, hD₂k⟩ := hside _ hse
  have hscc := (mem_compatibleSplits_iff hN hBin hLevel sc).2 hsc
  obtain ⟨eb, heb₀, -⟩ := hP.compatible _ hscc
  obtain ⟨hbr, hcls⟩ := isBridge_of_frontier_eq_singleton hmin.1 hscc.1 heb₀
  have hebm : eb ∈ G.edgeSet ∧ σ eb = sc := by
    have : eb ∈ ({eb} : Set (Sym2 W)) := rfl
    rw [← hcls] at this
    exact this
  have hbS : ∀ e' ∈ G.edgeSet, σ e' = σ eb → e' = eb := fun e' he' hσ => by
    have : e' ∈ {f | f ∈ G.edgeSet ∧ σ f = sc} := ⟨he', hσ.trans hebm.2⟩
    rwa [hcls] at this
  have hσb : σ eb ∈ S := color_mem hnet hebm.1
  have hne : ∀ s ∈ incompatibleSplits S, s ≠ σ eb := fun s hs hseq =>
    hdisj _ hscc (hebm.2 ▸ hseq ▸ hs)
  have hse' : σ e ∈ incompatibleSplits S := (mem_incompatibleSplits_iff hN hBin hLevel _).2 ⟨h, hh, hse⟩
  -- the ends of an edge of a colour with a side inside a side of the bridge are on that side
  have side : ∀ {g : Sym2 W}, g ∈ G.edgeSet → σ g ∈ incompatibleSplits S → ∀ {A B : Finset X},
      A ∈ (σ eb).val → B ∈ (σ g).val → B ⊆ A → ∀ z ∈ g, ∃ a ∈ A, (G.deleteEdges {eb}).Reachable (lab a) z := by
    intro g hg hgS A B hA hB hBA z hz
    induction g using Sym2.ind with
    | _ u v =>
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact exists_reachable_of_subset hnet hebm.1 hbS hgS.1 (hne _ hgS) hA hB hBA hg rfl
      · have hg' : G.Adj z u := (G.mem_edgeSet.1 hg).symm
        exact exists_reachable_of_subset hnet hebm.1 hbS hgS.1 (hne _ hgS) hA hB hBA hg'
          (by rw [Sym2.eq_swap])
  refine ⟨eb, hbr, hebm.1, fun z hz z' hz' hzz => ?_⟩
  obtain ⟨a, ha, hra⟩ := side he hse' (hebm.2 ▸ compl_mem_val hkc) hD₂ hD₂k z hz
  obtain ⟨a', ha', hra'⟩ := side hf hsf (hebm.2 ▸ hkc) hD₁ hD₁k z' hz'
  have hj := (hra.trans hzz).trans hra'.symm
  rw [← deleteEdges_eq_of_unique hbS, reachable_iff hnet hσb (hebm.2 ▸ hkc)] at hj
  exact mem_compl.1 ha (hj.2 ha')

/-- **The frontier of the blob of a cycle** (lines 1583-1601): for a cycle `C` of `N⁻` of size `m ≥ 4`, the frontier
edges coloured by the splits of `C` are the edges of a cycle `Z_C` of `G`, of length `4(m - 3)`.

A frontier edge `e₀` coloured by a split of `C` is in a blob (Proposition 30 (2)), so on a cycle, which lies in a
block `B` (`exists_isMaximalTwoConnected`), whose frontier edges are the edges of a cycle
(`SimpleGraph.PlaneDrawing.exists_isCycle_frontierEdges_block`). A frontier edge coloured by a split of `C` is in the
blob of `e₀` (`inSameBlob_of_isCycleSplitAt`), so in `B` (`mem_edgeSet_of_inSameBlob`). A frontier edge of `B` is in a
blob, so it is coloured by a split of some cycle (`exists_isCycleSplitAt_of_inBlob`); were it not a split of `C`, a
bridge would separate it from `e₀` (`exists_isBridge_sep`), while `B` is 2-connected
(`reachable_deleteEdges_of_mem_verts`). Each split of `C` colours two frontier edges (Proposition 30 (2)), and `C` has
`2(m - 3)` splits (`ncard_setOf_isCycleSplitAt`). -/
theorem exists_isCycle_frontier (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) {h : V}
    (hh : h ∈ bigCycles N) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ (∀ e, e ∈ c.edges ↔ e ∈ D.frontierEdges ∧ IsCycleSplitAt N h (σ e)) ∧
      c.length = 4 * (minusCycleSize N h - 3) := by
  have hP := proposition30 (corollary16 hN hBin hLevel) hmin
  have hconn := hmin.1.splitNetwork.connected
  obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have hmem : ∀ s, IsCycleSplitAt N h s → s ∈ incompatibleSplits (minusSplits N : Set (Split X)) :=
    fun s hs => (mem_incompatibleSplits_iff hN hBin hLevel s).2 ⟨h, hh, hs⟩
  -- the number of frontier edges coloured by the splits of `C`
  have hcount : {e | e ∈ D.frontierEdges ∧ IsCycleSplitAt N h (σ e)}.ncard =
      2 * ({s | IsCycleSplitAt N h s} : Set (Split X)).ncard := by
    have := Fintype.ofFinite W
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
      Finset.card_eq_sum_card_fiberwise (f := σ) (t := Set.toFinset {s | IsCycleSplitAt N h s})
        (fun e he => by simp only [Set.coe_toFinset, Set.mem_ofPred_eq] at he ⊢; exact he.2),
      Finset.sum_congr rfl (g := fun _ => 2) ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    intro s hs
    have hs' : IsCycleSplitAt N h s := by simpa using hs
    have h2 := (hP.incompatible s (hmem s hs')).1
    rw [Set.ncard_eq_toFinset_card'] at h2
    rw [← h2]
    congr 1
    ext e
    simp only [mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hs'⟩, h.2⟩⟩
  have hcard := ncard_setOf_isCycleSplitAt hN hBin hLevel hC hm (hm ▸ h4) hO
  -- a frontier edge `e₀` coloured by a split of `C`
  obtain ⟨e₀, he₀, hse₀⟩ : ∃ e₀ ∈ D.frontierEdges, IsCycleSplitAt N h (σ e₀) := by
    obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero
      (s := {e | e ∈ D.frontierEdges ∧ IsCycleSplitAt N h (σ e)}) (by omega)
    exact ⟨e₀, he₀.1, he₀.2⟩
  -- the block of `e₀`
  obtain ⟨w₀, c₀, hc₀, he₀c, -⟩ := inBlob_of_inSameBlob
    ((hP.incompatible _ (hmem _ hse₀)).2 e₀ he₀ rfl e₀ he₀ rfl)
  obtain ⟨B, hB, hc₀B⟩ := exists_isMaximalTwoConnected hc₀
  have he₀B : e₀ ∈ B.edgeSet :=
    SimpleGraph.Subgraph.edgeSet_mono hc₀B ((SimpleGraph.Walk.mem_edges_toSubgraph c₀).2 he₀c)
  -- the frontier edges of `B` are those coloured by the splits of `C`
  have hB_iff : ∀ f, f ∈ B.edgeSet ∧ f ∈ D.frontierEdges ↔ f ∈ D.frontierEdges ∧ IsCycleSplitAt N h (σ f) := by
    intro f
    constructor
    · rintro ⟨hfB, hf⟩
      refine ⟨hf, ?_⟩
      by_contra hnf
      obtain ⟨h', hh', hsf⟩ := exists_isCycleSplitAt_of_inBlob hN hBin hLevel hmin hf (inBlob_of_mem_edgeSet hB.1 hfB)
      obtain ⟨eb, hbr, -, hsep⟩ := exists_isBridge_sep hN hBin hLevel hmin hh he₀.1 hf.1 hse₀
        ((mem_incompatibleSplits_iff hN hBin hLevel _).2 ⟨h', hh', hsf⟩) hnf
      induction e₀ using Sym2.ind with
      | _ x y =>
      induction f using Sym2.ind with
      | _ x' y' =>
      exact hsep x (Sym2.mem_mk_left _ _) x' (Sym2.mem_mk_left _ _)
        (reachable_deleteEdges_of_mem_verts hB.1 hbr (B.edge_vert he₀B) (B.edge_vert hfB))
    · rintro ⟨hf, hsf⟩
      exact ⟨mem_edgeSet_of_inSameBlob hB he₀B
        (inSameBlob_of_isCycleSplitAt hN hBin hLevel hmin hh he₀ hf hse₀ hsf), hf⟩
  rcases D.exists_isCycle_frontierEdges_block hconn hB with h0 | ⟨u, c, hc, -, hce⟩
  · exact absurd he₀ (h0 e₀ he₀B)
  refine ⟨u, c, hc, fun e => (hce e).trans (hB_iff e), ?_⟩
  have hset : {e | e ∈ D.frontierEdges ∧ IsCycleSplitAt N h (σ e)} = ↑c.edges.toFinset := by
    ext e
    rw [List.coe_toFinset]
    exact ((hce e).trans (hB_iff e)).symm
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges,
    hcard] at hcount
  rw [hcount, hm]
  omega

/-- **The frontier edges** (lines 1583-1597): a frontier edge is either coloured by a cut split, a bridge and the only
edge of its colour (Proposition 30 (1), `Nanuq.isBridge_of_frontier_eq_singleton`), or coloured by a split of a cycle
of size at least `4`, an edge of its cycle `Z_C` (`exists_isCycle_frontier`). By Lemma 26 the splits compatible with
every split are the cut splits (`Nanuq.T34.mem_compatibleSplits_iff`), the others the splits of these cycles
(`Nanuq.T34.mem_incompatibleSplits_iff`). -/
theorem mem_frontierEdges_cases (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) {e : Sym2 W}
    (he : e ∈ D.frontierEdges) :
    (IsCutSplit N (σ e) ∧ G.IsBridge e ∧ ∀ f ∈ G.edgeSet, σ f = σ e → f = e) ∨
      ∃ h ∈ bigCycles N, IsCycleSplitAt N h (σ e) := by
  have hP := proposition30 (corollary16 hN hBin hLevel) hmin
  have hσe := color_mem hmin.1.splitNetwork he.1
  by_cases hc : ∀ t ∈ (minusSplits N : Set (Split X)), (σ e).Compatible t
  · left
    have hcc : σ e ∈ compatibleSplits (minusSplits N : Set (Split X)) := ⟨hσe, hc⟩
    obtain ⟨e₁, he₁, -⟩ := hP.compatible _ hcc
    have hee : e = e₁ := by
      have : e ∈ ({e₁} : Set (Sym2 W)) := he₁ ▸ ⟨he, rfl⟩
      exact this
    subst hee
    obtain ⟨hbr, hcls⟩ := isBridge_of_frontier_eq_singleton hmin.1 hσe he₁
    refine ⟨(mem_compatibleSplits_iff hN hBin hLevel _).1 hcc, hbr, fun f hf hσ => ?_⟩
    have : f ∈ {f | f ∈ G.edgeSet ∧ σ f = σ e} := ⟨hf, hσ⟩
    rwa [hcls] at this
  · right
    push Not at hc
    obtain ⟨t, ht, hnc⟩ := hc
    exact (mem_incompatibleSplits_iff hN hBin hLevel _).1 ⟨hσe, t, ht, hnc⟩

/-- **A cut split colours a single frontier edge**, a bridge, and no other edge (Proposition 30 (1),
`Nanuq.isBridge_of_frontier_eq_singleton`): the bridges of `G` coloured by the cut splits, one each. -/
theorem exists_frontier_of_isCutSplit (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D)
    {s : Split X} (hs : IsCutSplit N s) :
    ∃ e, {f | f ∈ D.frontierEdges ∧ σ f = s} = {e} ∧ G.IsBridge e ∧ {f | f ∈ G.edgeSet ∧ σ f = s} = {e} := by
  have hP := proposition30 (corollary16 hN hBin hLevel) hmin
  have hcc := (mem_compatibleSplits_iff hN hBin hLevel s).2 hs
  obtain ⟨e, he, -⟩ := hP.compatible _ hcc
  obtain ⟨hbr, hcls⟩ := isBridge_of_frontier_eq_singleton hmin.1 hcc.1 he
  exact ⟨e, he, hbr, hcls⟩

/-- **The cycles `Z_C` of different cycles have no common vertex**: an edge coloured by a split of the cycle of `h` and
an edge coloured by a split of the cycle of `h' ≠ h`, a split of no other cycle (`eq_of_isCycleSplitAt`), are on the
two sides of a bridge (`exists_isBridge_sep`). -/
theorem ne_of_isCycleSplitAt (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) {h h' : V}
    (hh : h ∈ bigCycles N) (hh' : h' ∈ bigCycles N) (hne : h ≠ h') {e f : Sym2 W} (he : e ∈ G.edgeSet)
    (hf : f ∈ G.edgeSet) (hse : IsCycleSplitAt N h (σ e)) (hsf : IsCycleSplitAt N h' (σ f)) :
    ∀ z ∈ e, ∀ z' ∈ f, z ≠ z' := by
  obtain ⟨eb, -, -, hsep⟩ := exists_isBridge_sep hN hBin hLevel hmin hh he hf hse
    ((mem_incompatibleSplits_iff hN hBin hLevel _).2 ⟨h', hh', hsf⟩)
    (fun hsf' => hne (eq_of_isCycleSplitAt hN hBin hLevel hh hh' hsf' hsf))
  rintro z hz z' hz' rfl
  exact hsep z hz z hz' .rfl

end Frontier

end Nanuq.T34
