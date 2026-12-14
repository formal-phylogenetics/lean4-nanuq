module

public import Nanuq.SplitsGraphs.Theorem34
public import Nanuq.SplitsGraphs.Figure6.Network

/-!
# Figure 6

Figure 6 (`cl:fig-nanuq`, lines 1614-1628) and its caption: "(L) A rooted level-1 network `N⁻`, (C) the unrooted
network obtained from it by contracting 2- and 3-cycles and undirecting 4-cycles, and (R) a frontier-minimal splits graph
corresponding to it by Theorem 34. Note the splits graph has a 4-cycle, a 5-dart, and a 6-dart, arising from the 4-, 5-,
and 6-cycles of `N⁻`." The network is that of Table 1 (lines 2148-2166), `Nanuq.Figure6.network` of
`Nanuq/SplitsGraphs/Figure6/Network.lean`.

* `figure6_cycles`: (L), the cycles of `N⁻`: those of the hybrid nodes `h1, …, h7`, a 3-, 4-, 3-, 5-, 6-, 2- and
  2-cycle; those of size at least `4` are the cycles of `h2`, `h4`, `h5`.
* `figure6_darts`: (C) and (R), in the graph of Theorem 34 (`dartGraph`): around the cycles of `h2`, `h4`, `h5`, the
  edges of `N_c^u` between consecutive attachments, from the hybrid node, are replaced by paths of `1, 1, 1, 1` edges (a
  4-cycle), of `2, 1, 2, 1, 2` edges (the frontier of a 5-dart) and of `3, 1, 2, 2, 1, 3` edges (the frontier of a
  6-dart, `dartGap`).
* `figure6`: **the claim** for (R), with `figure6_darts`: a frontier-minimal splits graph for `𝒮(N⁻)` exists, and
  for every one its frontier is the graph of Theorem 34 (`theorem34`), and its frontier edges in blobs are those
  coloured by the cycle splits of the 4-, 5- and 6-cycles (`theorem34_blobs`); they lie in exactly three blobs, one for
  each of these cycles, since each cycle colours frontier edges (Proposition 30) and no split is a cycle split of two of
  them (their blocks, `mem_cycleBlock_iff`, join all the taxa).

The metric structure of the splits graph, which the caption says Theorem 34 does not describe, is not formalized.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.Figure6

/-! ### The cycles -/

/-- **(L): the cycles of `N⁻`.** The cycles are those of the hybrid nodes `h1, …, h7`, of sizes `3, 4, 3, 5, 6, 2, 2`
(`h6` and `h7` have both parent edges from one node), and the cycles of size at least `4` are those of `h2`, `h4` and
`h5`. -/
theorem figure6_cycles :
    (∀ h, IsMinusCycle network h ↔ h ∈ hybrids) ∧
      minusCycleSize network hyb1 = 3 ∧ minusCycleSize network hyb2 = 4 ∧ minusCycleSize network hyb3 = 3 ∧
      minusCycleSize network hyb4 = 5 ∧ minusCycleSize network hyb5 = 6 ∧ minusCycleSize network hyb6 = 2 ∧
      minusCycleSize network hyb7 = 2 ∧ bigCycles network = {hyb2, hyb4, hyb5} :=
  ⟨fun _ => isMinusCycle_iff, minusCycleSize_hyb1, minusCycleSize_hyb2, minusCycleSize_hyb3, minusCycleSize_hyb4,
    minusCycleSize_hyb5, minusCycleSize_hyb6, minusCycleSize_hyb7, bigCycles_eq⟩

/-! ### The darts -/

/-- The cycle of `h` has an order of its attachments, and around every such order the edge of `N_c^u` from the `i`-th
attachment to the next is replaced by `dartGap m i` edges in the graph of Theorem 34 (`dartLength_eq`). -/
private theorem dartLength_of_cycle {h : Fin 45} {m : ℕ} [NeZero m] (hC : IsMinusCycle network h)
    (hm : minusCycleSize network h = m) (h4 : 4 ≤ m) :
    (∃ (b : Fin m → Fin 45) (P : Fin m → List (Fin 51 × Fin 45)) (t : Fin m → Fin 51), CycleOrder network h m b P t) ∧
      ∀ (b : Fin m → Fin 45) (P : Fin m → List (Fin 51 × Fin 45)) (t : Fin m → Fin 51), CycleOrder network h m b P t →
        ∀ (i : Fin m) (u w : ContractedVertex network), u.1.1 = Quot.mk _ (b i) → w.1.1 = Quot.mk _ (b (i + 1)) →
          dartLength network s(u, w) = dartGap m i := by
  refine ⟨?_, fun b P t hO i u w hu hw => dartLength_eq isPhylogenetic isBinary isLevelOne hC hm h4 hO i hu hw⟩
  obtain ⟨m', hm', b, P, t, hsize, hO⟩ := exists_cycleOrder isPhylogenetic isBinary isLevelOne hC
  obtain rfl : m' = m := hsize.symm.trans hm
  exact ⟨b, P, t, hO⟩

/-- **(C) and (R): a 4-cycle, a 5-dart and a 6-dart.** In the graph of Theorem 34 (`dartGraph`), around the cycles of
`h2`, `h4` and `h5`, in any order of their attachments from the hybrid node (`CycleOrder`, one exists), the edges of
`N_c^u` between consecutive attachments are replaced by paths of `1, 1, 1, 1` edges: the 4-cycle, undirected; of
`2, 1, 2, 1, 2` edges: the frontier of a 5-dart; and of `3, 1, 2, 2, 1, 3` edges: the frontier of a 6-dart, the gaps
`dartGap` of an `m`-dart from its point, at the hybrid node. -/
theorem figure6_darts :
    ((∃ (b : Fin 4 → Fin 45) (P : Fin 4 → List (Fin 51 × Fin 45)) (t : Fin 4 → Fin 51),
        CycleOrder network hyb2 4 b P t) ∧
      ∀ (b : Fin 4 → Fin 45) (P : Fin 4 → List (Fin 51 × Fin 45)) (t : Fin 4 → Fin 51),
        CycleOrder network hyb2 4 b P t →
        ∀ (i : Fin 4) (u w : ContractedVertex network), u.1.1 = Quot.mk _ (b i) → w.1.1 = Quot.mk _ (b (i + 1)) →
          dartLength network s(u, w) = ![1, 1, 1, 1] i) ∧
    ((∃ (b : Fin 5 → Fin 45) (P : Fin 5 → List (Fin 51 × Fin 45)) (t : Fin 5 → Fin 51),
        CycleOrder network hyb4 5 b P t) ∧
      ∀ (b : Fin 5 → Fin 45) (P : Fin 5 → List (Fin 51 × Fin 45)) (t : Fin 5 → Fin 51),
        CycleOrder network hyb4 5 b P t →
        ∀ (i : Fin 5) (u w : ContractedVertex network), u.1.1 = Quot.mk _ (b i) → w.1.1 = Quot.mk _ (b (i + 1)) →
          dartLength network s(u, w) = ![2, 1, 2, 1, 2] i) ∧
    ((∃ (b : Fin 6 → Fin 45) (P : Fin 6 → List (Fin 51 × Fin 45)) (t : Fin 6 → Fin 51),
        CycleOrder network hyb5 6 b P t) ∧
      ∀ (b : Fin 6 → Fin 45) (P : Fin 6 → List (Fin 51 × Fin 45)) (t : Fin 6 → Fin 51),
        CycleOrder network hyb5 6 b P t →
        ∀ (i : Fin 6) (u w : ContractedVertex network), u.1.1 = Quot.mk _ (b i) → w.1.1 = Quot.mk _ (b (i + 1)) →
          dartLength network s(u, w) = ![3, 1, 2, 2, 1, 3] i) := by
  have hgap4 : ∀ i : Fin 4, dartGap 4 i = ![1, 1, 1, 1] i := by decide
  have hgap5 : ∀ i : Fin 5, dartGap 5 i = ![2, 1, 2, 1, 2] i := by decide
  have hgap6 : ∀ i : Fin 6, dartGap 6 i = ![3, 1, 2, 2, 1, 3] i := by decide
  obtain ⟨e2, d2⟩ := dartLength_of_cycle (isMinusCycle_iff.2 (by decide)) minusCycleSize_hyb2 le_rfl
  obtain ⟨e4, d4⟩ := dartLength_of_cycle (isMinusCycle_iff.2 (by decide)) minusCycleSize_hyb4 (by norm_num)
  obtain ⟨e5, d5⟩ := dartLength_of_cycle (isMinusCycle_iff.2 (by decide)) minusCycleSize_hyb5 (by norm_num)
  exact ⟨⟨e2, fun b P t hO i u w hu hw => (d2 b P t hO i u w hu hw).trans (hgap4 i)⟩,
    ⟨e4, fun b P t hO i u w hu hw => (d4 b P t hO i u w hu hw).trans (hgap5 i)⟩,
    ⟨e5, fun b P t hO i u w hu hw => (d5 b P t hO i u w hu hw).trans (hgap6 i)⟩⟩

/-! ### The blobs of a frontier-minimal splits graph -/

/-- **Each cycle of size at least `4` colours a frontier edge in a blob** of a frontier-minimal splits graph for
`𝒮(N⁻)`: the split `X_0 ∪ X_1 | X_2 ∪ ⋯ ∪ X_{m-1}` is a cycle split of the cycle (Lemma 32, `lemma32_splits`), which is
incompatible with another split of `𝒮(N⁻)` (`exists_incompatible_of_isCycleSplit`), so it colours two frontier edges
(Proposition 30, property (2)), which are in blobs (`theorem34_blobs`). -/
private theorem exists_frontier_of_mem_bigCycles {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
    {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V}
    (hh : h ∈ bigCycles N) {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    {D : G.PlaneDrawing} (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) :
    ∃ e ∈ D.frontierEdges, InBlob G e ∧ IsCycleSplitAt N h (σ e) := by
  obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have h4' : 4 ≤ m := hm ▸ h4
  obtain ⟨hne, hdisj, -, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4' hO
  set A := lowerUnion (fun l => cycleBlock N h (b l)) 1
  have hA : A.Nonempty := by
    obtain ⟨x, hx⟩ := hne ⟨0, by omega⟩
    exact ⟨x, mem_filter.2 ⟨mem_univ _, ⟨0, by omega⟩, Nat.zero_le _, hx⟩⟩
  have hAc : Aᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := hne ⟨m - 1, by omega⟩
    refine ⟨x, mem_compl.2 fun hx' => ?_⟩
    obtain ⟨-, l, hl, hxl⟩ := mem_filter.1 hx'
    have hne' : (⟨m - 1, by omega⟩ : Fin m) ≠ l := fun he => by
      rw [← he] at hl
      simp only at hl
      omega
    exact disjoint_left.1 (hdisj _ _ hne') hx hxl
  let s : Split X := ⟨{A, Aᶜ}, A, hA, hAc, rfl⟩
  have hs : IsCycleSplitAt N h s :=
    (lemma32_splits hN hBin hLevel hC hm h4' hO s).2 (Or.inl ⟨1, le_rfl, by omega, mem_insert_self _ _⟩)
  have hcyc : IsCycleSplit N s := by
    obtain ⟨c, e, -, hI⟩ := hs
    exact ⟨c, e, hI⟩
  obtain ⟨s', hs', hinc⟩ := exists_incompatible_of_isCycleSplit hN hBin hLevel hcyc
  have hsi : s ∈ incompatibleSplits (minusSplits N : Set (Split X)) :=
    ⟨mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inl hcyc), s',
      mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inl hs'), hinc⟩
  have h2 := ((proposition30 (corollary16 hN hBin hLevel) hmin).incompatible s hsi).1
  obtain ⟨e, he, hes⟩ := Set.nonempty_of_ncard_ne_zero (s := {f | f ∈ D.frontierEdges ∧ σ f = s}) (by omega)
  refine ⟨e, he, ((theorem34_blobs hN hBin hLevel hmin e he).1).2 ⟨h, hh, ?_⟩, ?_⟩ <;> rw [hes] <;> exact hs

/-! ### The cycle splits of the three cycles are different -/

/-- **A side of a cycle split of `h` is a union of blocks of `h`**: two taxa in the same blocks are on the same side. The
sides are `X_0 ∪ ⋯ ∪ X_i` or `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}` and their complements (Lemma 32, `lemma32_splits`). -/
private theorem mem_side_iff_of_isCycleSplitAt {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
    {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V}
    (hh : h ∈ bigCycles N) {s : Split X} (hs : IsCycleSplitAt N h s) {A : Finset X} (hA : A ∈ s.val) {x y : X}
    (hxy : ∀ u, x ∈ cycleBlock N h u ↔ y ∈ cycleBlock N h u) : x ∈ A ↔ y ∈ A := by
  obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have hL : ∃ L ∈ s.val, (x ∈ L ↔ y ∈ L) := by
    rcases (lemma32_splits hN hBin hLevel hC hm (hm ▸ h4) hO s).1 hs with ⟨i, -, -, hi⟩ | ⟨j, -, -, hj⟩
    · refine ⟨_, hi, ?_⟩
      simp only [lowerUnion, mem_filter, mem_univ, true_and, hxy]
    · refine ⟨_, hj, ?_⟩
      simp only [upperUnion, mem_filter, mem_univ, true_and, hxy]
  obtain ⟨L, hLs, hLxy⟩ := hL
  obtain ⟨B, -, -, hsB⟩ := s.property
  rw [hsB] at hA hLs
  have key : ∀ C ∈ ({B, Bᶜ} : Finset (Finset X)), (x ∈ C ↔ y ∈ C) ↔ (x ∈ B ↔ y ∈ B) := by
    intro C hC
    rcases mem_insert.1 hC with rfl | hC
    · rfl
    · rw [mem_singleton.1 hC, mem_compl, mem_compl, not_iff_not]
  exact (key A hA).2 ((key L hLs).1 hLxy)

/-- The blocks of two of the cycles of `h2`, `h4`, `h5` join every taxon to `a`: each taxon is attached at the node of
one cycle where a taxon attached with `a` to the other cycle is. -/
private theorem link_check : ∀ h ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)), ∀ h' ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)),
    h ≠ h' → ∀ x : Fin 16, ∃ z, (attachedAt h x = attachedAt h z ∧ attachedAt h' z = attachedAt h' 0) ∨
      (attachedAt h' x = attachedAt h' z ∧ attachedAt h z = attachedAt h 0) := by
  decide

/-- **No split is a cycle split of two of the cycles of `h2`, `h4`, `h5`**: a side of it would be a union of blocks of
both cycles, which join all the taxa (`link_check`), and a side of a split is not all the taxa. -/
private theorem not_isCycleSplitAt_two {h h' : Fin 45} (hh : h ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)))
    (hh' : h' ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45))) (hne : h ≠ h') {s : Split (Fin 16)}
    (hs : IsCycleSplitAt network h s) (hs' : IsCycleSplitAt network h' s) : False := by
  obtain ⟨A, hA₁, hA₂, hsA⟩ := s.property
  have hA : A ∈ s.val := hsA ▸ mem_insert_self _ _
  have hside : ∀ {g : Fin 45}, g ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)) → IsCycleSplitAt network g s →
      ∀ x y, attachedAt g x = attachedAt g y → (x ∈ A ↔ y ∈ A) := by
    intro g hg hsg x y hxy
    refine mem_side_iff_of_isCycleSplitAt isPhylogenetic isBinary isLevelOne (bigCycles_eq ▸ hg) hsg hA fun u => ?_
    rw [mem_cycleBlock_iff hg, mem_cycleBlock_iff hg, hxy]
  have hall : ∀ x, x ∈ A ↔ (0 : Fin 16) ∈ A := by
    intro x
    obtain ⟨z, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := link_check h hh h' hh' hne x
    · exact (hside hh hs x z h₁).trans (hside hh' hs' z 0 h₂)
    · exact (hside hh' hs' x z h₁).trans (hside hh hs z 0 h₂)
  obtain ⟨x, hx⟩ := hA₁
  obtain ⟨y, hy⟩ := hA₂
  exact (mem_compl.1 hy) ((hall y).2 ((hall x).1 hx))

/-! ### The claim -/

/-- **Figure 6** (`cl:fig-nanuq`): "(R) a frontier-minimal splits graph corresponding to it by Theorem 34. Note the
splits graph has a 4-cycle, a 5-dart, and a 6-dart, arising from the 4-, 5-, and 6-cycles of `N⁻`" (lines 1615-1623),
on the network of Table 1. The paper gives no proof: the claim is Theorem 34 on this network. A frontier-minimal splits
graph for `𝒮(N⁻)` exists (`exists_isFrontierMinimal`, with Corollary 16); for every one,
* its frontier is the graph of Theorem 34, keeping the taxa (`theorem34`), in which the cycles of `h2`, `h4` and `h5`
  are a 4-cycle and the frontiers of a 5-dart and of a 6-dart (`figure6_darts`);
* its frontier edges in blobs are those coloured by the cycle splits of the 4-, 5- and 6-cycles, two of them in one blob
  exactly when their colours are cycle splits of one cycle (`theorem34_blobs`, `bigCycles_eq`);
* so they lie in exactly three blobs, those of frontier edges `e₂`, `e₄`, `e₅` coloured by cycle splits of the cycles
  of `h2`, `h4`, `h5`: each cycle colours frontier edges (Proposition 30), and no split is a cycle split of two of these
  cycles. -/
theorem figure6 :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (σ : Sym2 (Fin n) → Split (Fin 16)) (lab : Fin 16 → Fin n)
      (D : G.PlaneDrawing), IsFrontierMinimal (minusSplits network : Set (Split (Fin 16))) G σ lab D) ∧
    ∀ {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split (Fin 16)} {lab : Fin 16 → W}
      {D : G.PlaneDrawing}, IsFrontierMinimal (minusSplits network : Set (Split (Fin 16))) G σ lab D →
      (∃ φ : (D.boundary D.outerFace).coe ≃g dartGraph isPhylogenetic two_le_card,
        ∀ x (hx : lab x ∈ (D.boundary D.outerFace).verts), φ ⟨lab x, hx⟩ = dartLeaf isPhylogenetic two_le_card x) ∧
      (∀ e ∈ D.frontierEdges,
        (InBlob G e ↔ ∃ h ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)), IsCycleSplitAt network h (σ e)) ∧
        ∀ f ∈ D.frontierEdges, InBlob G e → InBlob G f →
          (InSameBlob G e f ↔
            ∃ h ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)), IsCycleSplitAt network h (σ e) ∧
              IsCycleSplitAt network h (σ f))) ∧
      ∃ e₂ ∈ D.frontierEdges, ∃ e₄ ∈ D.frontierEdges, ∃ e₅ ∈ D.frontierEdges,
        (InBlob G e₂ ∧ IsCycleSplitAt network hyb2 (σ e₂)) ∧ (InBlob G e₄ ∧ IsCycleSplitAt network hyb4 (σ e₄)) ∧
        (InBlob G e₅ ∧ IsCycleSplitAt network hyb5 (σ e₅)) ∧
        ¬ InSameBlob G e₂ e₄ ∧ ¬ InSameBlob G e₂ e₅ ∧ ¬ InSameBlob G e₄ e₅ ∧
        ∀ e ∈ D.frontierEdges, InBlob G e → InSameBlob G e e₂ ∨ InSameBlob G e e₄ ∨ InSameBlob G e e₅ := by
  refine ⟨?_, fun {W} _ {G σ lab D} hmin => ?_⟩
  · exact exists_isFrontierMinimal two_le_card (corollary16 isPhylogenetic isBinary isLevelOne)
  have hB := theorem34_blobs isPhylogenetic isBinary isLevelOne hmin
  rw [bigCycles_eq] at hB
  have hmem : ∀ {g : Fin 45}, g ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)) →
      ∃ e ∈ D.frontierEdges, InBlob G e ∧ IsCycleSplitAt network g (σ e) := fun hg =>
    exists_frontier_of_mem_bigCycles isPhylogenetic isBinary isLevelOne (bigCycles_eq ▸ hg) hmin
  -- frontier edges coloured by cycle splits of two of the cycles are in different blobs
  have hdiff : ∀ {g g' : Fin 45}, g ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)) →
      g' ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)) → g ≠ g' → ∀ {e f : Sym2 W}, e ∈ D.frontierEdges →
      f ∈ D.frontierEdges → InBlob G e → InBlob G f → IsCycleSplitAt network g (σ e) →
      IsCycleSplitAt network g' (σ f) → ¬ InSameBlob G e f := by
    intro g g' hg hg' hne e f he hf hbe hbf hse hsf hef
    obtain ⟨k, hk, hke, hkf⟩ := ((hB e he).2 f hf hbe hbf).1 hef
    have hgk : g = k := by_contra fun hgk => not_isCycleSplitAt_two hg hk hgk hse hke
    have hg'k : g' = k := by_contra fun hgk => not_isCycleSplitAt_two hg' hk hgk hsf hkf
    exact hne (hgk.trans hg'k.symm)
  obtain ⟨e₂, he₂, hb₂, hs₂⟩ := hmem (g := hyb2) (by decide)
  obtain ⟨e₄, he₄, hb₄, hs₄⟩ := hmem (g := hyb4) (by decide)
  obtain ⟨e₅, he₅, hb₅, hs₅⟩ := hmem (g := hyb5) (by decide)
  refine ⟨theorem34 isPhylogenetic isBinary isLevelOne two_le_card hmin, hB, e₂, he₂, e₄, he₄, e₅, he₅,
    ⟨hb₂, hs₂⟩, ⟨hb₄, hs₄⟩, ⟨hb₅, hs₅⟩, hdiff (by decide) (by decide) (by decide) he₂ he₄ hb₂ hb₄ hs₂ hs₄,
    hdiff (by decide) (by decide) (by decide) he₂ he₅ hb₂ hb₅ hs₂ hs₅,
    hdiff (by decide) (by decide) (by decide) he₄ he₅ hb₄ hb₅ hs₄ hs₅, fun e he hbe => ?_⟩
  obtain ⟨k, hk, hke⟩ := (hB e he).1.1 hbe
  have hk' := hk
  simp only [mem_insert, mem_singleton] at hk'
  rcases hk' with rfl | rfl | rfl
  · exact Or.inl (((hB e he).2 e₂ he₂ hbe hb₂).2 ⟨_, hk, hke, hs₂⟩)
  · exact Or.inr (Or.inl (((hB e he).2 e₄ he₄ hbe hb₄).2 ⟨_, hk, hke, hs₄⟩))
  · exact Or.inr (Or.inr (((hB e he).2 e₅ he₅ hbe hb₅).2 ⟨_, hk, hke, hs₅⟩))

end Nanuq.Figure6
