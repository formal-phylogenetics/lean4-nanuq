module

public import Nanuq.SplitSystems.GroveStructure
public import Nanuq.QuartetDistance.Theorem23

/-!
# Cycle splits and cut splits of `N⁻`: Lemmas 26 and 27

The first part of the section "Splits graphs from the network quartet distance" (lines 1206-1311): the edges of the trees
of the grove, cycle edges and cut edges, and the splits they define. The definitions (`IsCutEdgeOf`, `InducesCycleEdge`,
`IsCutSplit`, `IsCycleSplit`) are in `Nanuq/SplitSystems/GroveStructure.lean`.

* `isCutEdgeOf_or_single` (`cl:tree-edge-kinds`); `mem_of_isCutSplit`, `exists_not_mem_of_isCycleSplit`
  (`cl:cut-on-all`); `not_inducesCycleEdge_of_small` (`cl:23-only-cut`); `card_inducesCycleEdge` (`cl:k-3`);
  `isCutSplit_iff`, `isCycleSplit_iff_not_isCutSplit` (`cl:split-classes`).
* `lemma26`: **Lemma 26**. `lemma27_imp`, `lemma27`: **Lemma 27**, its direction "only if", and the whole of it
  corrected: the direction "if" is false for cycles of size at least `5` (`not_lemma27_converse`).
* `exists_incompatible_of_isCycleSplit` (`cl:cycle-incompatible`, lines 1274-1276), from Lemma 26.

The proofs rest on the structure of the grove (`Nanuq/SplitSystems/GroveStructure.lean`) and on facts proved
here: the splits of a binary tree are maximal with respect to compatibility (Lemma 26), and an arc of `N⁻` kept by a parent
choice, whose cluster is a side of a split with no cut edge of `T_c`, has a larger cluster at its source, so that the cycle
edge of `T_c` with a given split comes from a single edge of `N⁻`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

variable {N : RootedNetwork V E X}

/-! ### Splits -/

/-- A side of a split and its complement are nonempty. -/
private theorem side_nonempty {s : Split X} {A : Finset X} (hA : A ∈ s.val) : A.Nonempty ∧ Aᶜ.Nonempty := by
  obtain ⟨B, hB, hBc, hs⟩ := s.property
  rw [hs, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl
  · exact ⟨hB, hBc⟩
  · rw [compl_compl]
    exact ⟨hBc, hB⟩

/-- The sides of a split are a side `A` and its complement. -/
private theorem mem_val_iff {s : Split X} {A B : Finset X} (hA : A ∈ s.val) : B ∈ s.val ↔ B = A ∨ B = Aᶜ := by
  obtain ⟨C, -, -, hs⟩ := s.property
  rw [hs, mem_insert, mem_singleton] at hA ⊢
  rcases hA with rfl | rfl
  · exact Iff.rfl
  · rw [compl_compl]
    exact or_comm

/-- The complement of a side is a side. -/
private theorem compl_mem_val {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val :=
  (mem_val_iff hA).2 (Or.inr rfl)

/-- Two splits with a common side are equal. -/
private theorem eq_of_mem_val {s t : Split X} {A : Finset X} (hs : A ∈ s.val) (ht : A ∈ t.val) : s = t :=
  Subtype.ext (Finset.ext fun B => by rw [mem_val_iff hs, mem_val_iff ht])

/-- The split with the side `A`. -/
private def mkSplit (A : Finset X) (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : Split X :=
  ⟨{A, Aᶜ}, A, h₁, h₂, rfl⟩

/-- `A` is a side of the split with the side `A`. -/
private theorem mem_mkSplit {A : Finset X} (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : A ∈ (mkSplit A h₁ h₂).val :=
  mem_insert_self _ _

/-- Compatibility is symmetric. -/
private theorem compatible_symm {s t : Split X} (h : s.Compatible t) : t.Compatible s := by
  obtain ⟨A, hA, B, hB, hAB⟩ := h
  exact ⟨B, hB, A, hA, hAB.symm⟩

/-- Two splits of an unrooted tree are compatible. -/
private theorem compatible_of_isUnrootedTree {T : Finset (Finset X)} (hT : IsUnrootedTree T) {s t : Split X}
    (hs : s ∈ splitsOf T) (ht : t ∈ splitsOf T) : s.Compatible t := by
  obtain ⟨A, hA, hAT⟩ := (mem_filter.1 hs).2
  obtain ⟨B, hB, hBT⟩ := (mem_filter.1 ht).2
  rcases hT.compatible hAT hBT with h | h | h | h
  · exact ⟨A, hA, Bᶜ, compl_mem_val hB, h.disjoint_compl_right⟩
  · exact ⟨Aᶜ, compl_mem_val hA, B, hB, h.disjoint_compl_right.symm⟩
  · exact ⟨A, hA, B, hB, h⟩
  · refine ⟨Aᶜ, compl_mem_val hA, Bᶜ, compl_mem_val hB, disjoint_left.2 fun x hx hx' => ?_⟩
    have : x ∈ A ∪ B := h ▸ mem_univ x
    rcases mem_union.1 this with h' | h'
    · exact mem_compl.1 hx h'
    · exact mem_compl.1 hx' h'

/-- **The splits of a binary tree are maximal with respect to compatibility**: a split compatible with every split of a
binary tree is one of its splits. A binary tree displays a quartet tree on every four taxa; on two taxa from each side
of the split, compatibility leaves only the quartet tree of the split. -/
private theorem mem_splitsOf_of_forall_compatible {T : Finset (Finset X)} (hT : IsBinaryTree T) {s : Split X}
    (h : ∀ t ∈ splitsOf T, s.Compatible t) : s ∈ splitsOf T := by
  obtain ⟨A, hA1, hA2, hsA⟩ := s.property
  have hA : A ∈ s.val := by rw [hsA]; exact mem_insert_self _ _
  have hTu : IsUnrootedTree T := by
    obtain ⟨H, hH, hHT, -⟩ := hT
    exact ⟨H, hH, hHT⟩
  have hX : 2 ≤ Fintype.card X := by
    have h1 := card_pos.2 hA1
    have h2 := card_pos.2 hA2
    rw [card_compl] at h2
    omega
  have hSF := hTu.isSplitFamily hX
  suffices hAT : A ∈ T from mem_filter.2 ⟨mem_univ _, A, hA, hAT⟩
  by_cases h1 : A.card ≤ 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm h1 (card_pos.2 hA1))
    exact hSF.singleton_mem x
  by_cases h2 : Aᶜ.card ≤ 1
  · obtain ⟨x, hx⟩ := card_eq_one.1 (le_antisymm h2 (card_pos.2 hA2))
    have : A = {x}ᶜ := by rw [← hx, compl_compl]
    rw [this]
    exact hSF.compl_mem _ (hSF.singleton_mem x)
  refine mem_of_forall_displays hTu (by omega) (by omega) fun r hr => ?_
  have hAr : A ∩ r.taxa ∈ r.val := (mem_filter.1 hr).2
  have hBr := r.sdiff_mem hAr
  have hq := r.card_taxa
  obtain ⟨r', hr', B, hBT, hBr'⟩ := hT.exists_displays hq
  rw [mem_treesOn] at hr'
  rw [hr'] at hBr'
  have hB2 := r'.card_of_mem hBr'
  have hA2' := r.card_of_mem hAr
  have hC2' := r.card_of_mem hBr
  have hBs : mkSplit B (hSF.nonempty B hBT) (hSF.compl_nonempty B hBT) ∈ splitsOf T :=
    mem_filter.2 ⟨mem_univ _, B, mem_mkSplit _ _, hBT⟩
  obtain ⟨A', hA', B', hB', hdis⟩ := h _ hBs
  have hB' : B' = B ∨ B' = Bᶜ := (mem_val_iff (mem_mkSplit _ _)).1 hB'
  refine ⟨B, hBT, ?_⟩
  rcases (mem_val_iff hA).1 hA' with rfl | rfl <;> rcases hB' with rfl | rfl
  · -- `A ∩ B = ∅`: the side of `B` is the other cherry
    have hsub : B' ∩ r.taxa ⊆ r.taxa \ (A' ∩ r.taxa) := fun x hx =>
      mem_sdiff.2 ⟨(mem_inter.1 hx).2, fun hx' => disjoint_left.1 hdis (mem_inter.1 hx').1 (mem_inter.1 hx).1⟩
    rw [eq_of_subset_of_card_le hsub (by omega)]
    exact hBr
  · -- `A ⊆ B`
    have hsub : A' ∩ r.taxa ⊆ B ∩ r.taxa := fun x hx => mem_inter.2
      ⟨by_contra fun hxB => disjoint_left.1 hdis (mem_inter.1 hx).1 (mem_compl.2 hxB), (mem_inter.1 hx).2⟩
    rw [← eq_of_subset_of_card_le hsub (by omega)]
    exact hAr
  · -- `B ⊆ A`
    have hsub : B' ∩ r.taxa ⊆ A ∩ r.taxa := fun x hx => mem_inter.2
      ⟨by_contra fun hxA => disjoint_left.1 hdis (mem_compl.2 hxA) (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩
    rw [eq_of_subset_of_card_le hsub (by omega)]
    exact hAr
  · -- `A ∪ B = univ`
    have hsub : r.taxa \ (A ∩ r.taxa) ⊆ B ∩ r.taxa := by
      intro x hx
      obtain ⟨hxq, hxA⟩ := mem_sdiff.1 hx
      refine mem_inter.2 ⟨by_contra fun hxB => disjoint_left.1 hdis (mem_compl.2 fun h => hxA ?_)
        (mem_compl.2 hxB), hxq⟩
      exact mem_inter.2 ⟨h, hxq⟩
    rw [← eq_of_subset_of_card_le hsub (by omega)]
    exact hBr

/-! ### The trees of the grove and their clusters -/

/-- The tree of a parent choice is in the grove. -/
private theorem mem_grove (c : N.ParentChoice) : N.displayedSides c ∈ grove N :=
  mem_image_of_mem _ (mem_univ c)

omit [Fintype E] in
/-- A split one of whose sides is a cluster of a parent choice is a split of its tree. -/
private theorem mem_splitsOf_of_cluster {c : N.ParentChoice} {s : Split X} {v : V}
    (h : N.displayedCluster c v ∈ s.val) : s ∈ splitsOf (N.displayedSides c) := by
  obtain ⟨h₁, h₂⟩ := side_nonempty h
  refine mem_filter.2 ⟨mem_univ _, _, h, mem_unroot.2 (Or.inl ⟨mem_displayedClusters.2 ⟨h₁.ne_empty, v, rfl⟩,
    fun hu => ?_⟩)⟩
  rw [hu, compl_univ] at h₂
  exact not_nonempty_empty h₂

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- An arc is left out by a parent choice exactly when it is not the parent chosen at its target. -/
private theorem mem_deletedArcs_iff (hN : N.IsPhylogenetic) {c : N.ParentChoice} {f : E} :
    f ∈ N.deletedArcs c ↔ (c ⟨N.graph.target f, target_ne_root_of_isPhylogenetic hN f⟩).val ≠ f :=
  ⟨fun h => h _, fun h _ => h⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Two parent choices that agree at the target of an arc keep it or leave it out alike. -/
private theorem mem_deletedArcs_congr (hN : N.IsPhylogenetic) {c c' : N.ParentChoice} {f : E}
    (h : ∀ v : {v : V // v ≠ N.root}, v.val = N.graph.target f → c v = c' v) :
    f ∈ N.deletedArcs c ↔ f ∈ N.deletedArcs c' := by
  rw [mem_deletedArcs_iff hN, mem_deletedArcs_iff hN, h _ rfl]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The only arc into a vertex with at most one incoming arc is kept by every parent choice. -/
private theorem notMem_deletedArcs_of_indegree (hN : N.IsPhylogenetic) (c : N.ParentChoice) {f : E}
    (h : N.graph.indegree (N.graph.target f) ≤ 1) : f ∉ N.deletedArcs c := by
  rw [mem_deletedArcs_iff hN, not_not]
  exact eq_of_indegree_le_one hN h (c _).property

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The target of a bridge has one incoming arc. -/
private theorem indegree_le_one_of_isBridge (hN : N.IsPhylogenetic) {g : E} (hg : N.graph.underlying.IsBridge g) :
    N.graph.indegree (N.graph.target g) ≤ 1 := by
  by_contra h
  exact not_isBridge_of_two_le_indegree hN (by omega) hg

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- A path along kept arcs gives a larger cluster at its start. -/
private theorem displayedCluster_subset {c : N.ParentChoice} {u v : V} (h : N.ReachesOff (N.deletedArcs c) u v) :
    N.displayedCluster c v ⊆ N.displayedCluster c u :=
  fun _ hx => mem_displayedCluster.2 (h.trans (mem_displayedCluster.1 hx))

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A kept arc is a path along kept arcs. -/
private theorem reachesOff_arc {c : N.ParentChoice} {f : E} (hf : f ∉ N.deletedArcs c) :
    N.ReachesOff (N.deletedArcs c) (N.graph.source f) (N.graph.target f) :=
  Relation.ReflTransGen.single ⟨f, hf, rfl, rfl⟩

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- The cluster of the root is all the taxa. -/
private theorem displayedCluster_root (hN : N.IsPhylogenetic) (c : N.ParentChoice) :
    N.displayedCluster c N.root = univ :=
  eq_univ_of_forall fun _ => mem_displayedCluster.2 ((isDeletion_deletedArcs hN c).root_reachesOff hN _)

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- The cluster of a stable ancestor of all the taxa is all the taxa: the path of a parent choice from the root to a
taxon passes through it. -/
private theorem displayedCluster_of_isStableAncestor (hN : N.IsPhylogenetic) (c : N.ParentChoice) {l : V}
    (hl : N.IsStableAncestor Set.univ l) : N.displayedCluster c l = univ := by
  refine eq_univ_of_forall fun x => mem_displayedCluster.2 ?_
  have key : ∀ a, N.ReachesOff (N.deletedArcs c) a (N.leaf x) → ¬ N.HasPathAvoiding a (N.leaf x) l →
      N.ReachesOff (N.deletedArcs c) l (N.leaf x) := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro h
      by_cases hxl : N.leaf x = l
      · rw [hxl]
        exact .refl
      · exact absurd ⟨hxl, hxl, .refl⟩ h
    | @head a b hab hb ih =>
      intro h
      by_cases hal : a = l
      · rw [← hal]
        exact Relation.ReflTransGen.head hab hb
      · obtain ⟨f, -, hfs, hft⟩ := hab
        exact ih fun hp => h (hasPathAvoiding_head ⟨f, hfs, hft⟩ hal hp)
  exact key N.root ((isDeletion_deletedArcs hN c).root_reachesOff hN _) (hl x (Set.mem_univ x))

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- A taxon below a bridge is in the cluster of its target under every parent choice: the bridge dominates it. -/
private theorem mem_displayedCluster_of_isBridge (hN : N.IsPhylogenetic) (c : N.ParentChoice) {g : E}
    (hg : N.graph.underlying.IsBridge g) {y : X} (hy : N.graph.Reaches (N.graph.target g) (N.leaf y)) :
    y ∈ N.displayedCluster c (N.graph.target g) := by
  refine mem_displayedCluster_of_dominates hN c fun hav => ?_
  have hroot : ¬ N.graph.Reaches (N.graph.target g) N.root :=
    fun hr => target_ne_root hN g (eq_root_of_reaches_root hN hr)
  obtain ⟨f, hfg, hs, ht, -⟩ := exists_entering_arc hav hroot hy
  exact hs ((isBridge_iff_reaches hN g).1 hg f hfg ht)

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- Two kept arcs out of one vertex have disjoint clusters. -/
private theorem disjoint_of_siblings (hN : N.IsPhylogenetic) {c : N.ParentChoice} {g g' : E}
    (hg : g ∉ N.deletedArcs c) (hg' : g' ∉ N.deletedArcs c) (hne : g ≠ g')
    (hs : N.graph.source g = N.graph.source g') :
    Disjoint (N.displayedCluster c (N.graph.target g)) (N.displayedCluster c (N.graph.target g')) := by
  have key : ∀ {g g' : E}, g ∉ N.deletedArcs c → g' ∉ N.deletedArcs c → g ≠ g' →
      N.graph.source g = N.graph.source g' →
      ¬ N.ReachesOff (N.deletedArcs c) (N.graph.target g) (N.graph.target g') := by
    intro g g' hg hg' hne hs h
    have hte : N.graph.target g ≠ N.graph.target g' := fun he => hne (eq_of_notMem_deletedArcs hN hg hg' he)
    obtain ⟨f, hf, hft, hfr⟩ := h.exists_last hte
    obtain rfl := eq_of_notMem_deletedArcs hN hf hg' hft
    rw [← hs] at hfr
    exact not_reaches_source hN g hfr.reaches
  refine disjoint_left.2 fun y hy hy' => ?_
  rcases ReachesOff.comparable hN (mem_displayedCluster.1 hy) (mem_displayedCluster.1 hy') with h | h
  · exact key hg hg' hne hs h
  · exact key hg' hg hne.symm hs.symm h

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The arc into a vertex with one incoming arc ends every path to it from above. -/
private theorem reaches_source_of_indegree (hN : N.IsPhylogenetic) {a u : V} {f : E}
    (hu : N.graph.indegree u ≤ 1) (hf : N.graph.target f = u) (h : N.graph.Reaches a u) (hne : a ≠ u) :
    N.graph.Reaches a (N.graph.source f) := by
  rcases Relation.ReflTransGen.cases_tail h with heq | ⟨w, hw, g, hgs, hgt⟩
  · exact absurd heq.symm hne
  · obtain rfl := eq_of_indegree_le_one hN (hf ▸ hu) (hgt.trans hf.symm)
    rw [hgs]
    exact hw

/-! ### Cut edges of the trees of the grove -/

omit [Fintype V] [Fintype E] in
/-- **A split of the tree of blobs is the split of a cut edge on every tree of the grove**: the cut edge of `N⁻` that gives
it is kept by every parent choice, dominates the taxa of one side and has none of the other below it, so its cluster is
that side; it is below `LSA(X)`, since a taxon of the other side is not below it. -/
private theorem isCutEdgeOf_of_mem_treeOfBlobs (hN : N.IsPhylogenetic) (c : N.ParentChoice) {s : Split X}
    (hs : s ∈ splitsOf (treeOfBlobs N)) : IsCutEdgeOf N c s := by
  obtain ⟨A, hA, hAT⟩ := (mem_filter.1 hs).2
  obtain ⟨-, -, e, S, hS, hSA⟩ := (mem_filter.1 hAT).2
  have hSA' : ∀ x, N.leaf x ∈ S ↔ x ∈ A := fun x => by
    have := Set.ext_iff.1 hSA x
    simpa using this
  obtain ⟨T, hT, hTe, hTs, hTA⟩ : ∃ T : Set V, (∀ f, N.graph.Crosses f T ↔ f = e) ∧ N.graph.target e ∈ T ∧
      N.graph.source e ∉ T ∧ ((∀ x, N.leaf x ∈ T ↔ x ∈ A) ∨ ∀ x, N.leaf x ∈ T ↔ x ∉ A) := by
    rcases (hS e).2 rfl with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact ⟨Sᶜ, fun f => (crosses_compl_iff f S).trans (hS f), ht, not_not.2 hs,
        Or.inr fun x => not_congr (hSA' x)⟩
    · exact ⟨S, hS, ht, hs, Or.inl hSA'⟩
  have hall : e ∈ N.ancestralArcs Set.univ := by
    obtain ⟨x, hx⟩ := exists_reaches_leaf hN (N.graph.target e)
    exact ⟨x, Set.mem_univ x, hx⟩
  obtain ⟨⟨x, -, hxT⟩, hdom, hnb⟩ :=
    separates_of_crossing hN hall (fun f _ hfe hc => hfe ((hT f).1 hc)) hTe hTs
  have hcl : ∀ y, y ∈ N.displayedCluster c (N.graph.target e) ↔ N.leaf y ∈ T := fun y =>
    ⟨fun hy => by_contra fun hyT => notMem_displayedCluster_of_not_isBelow (hnb y trivial hyT) hy,
      fun hy => mem_displayedCluster_of_dominates hN c (hdom y trivial hy)⟩
  have hclA : N.displayedCluster c (N.graph.target e) ∈ s.val := by
    rcases hTA with h | h
    · have : N.displayedCluster c (N.graph.target e) = A := Finset.ext fun y => (hcl y).trans (h y)
      rw [this]
      exact hA
    · have : N.displayedCluster c (N.graph.target e) = Aᶜ :=
        Finset.ext fun y => (hcl y).trans ((h y).trans mem_compl.symm)
      rw [this]
      exact compl_mem_val hA
  obtain ⟨y, hy⟩ : ∃ y, N.leaf y ∉ T := by
    rcases hTA with h | h
    · obtain ⟨y, hy⟩ := (side_nonempty hA).2
      exact ⟨y, fun h' => mem_compl.1 hy ((h y).1 h')⟩
    · obtain ⟨y, hy⟩ := (side_nonempty hA).1
      exact ⟨y, fun h' => (h y).1 h' hy⟩
  refine ⟨e, ((hdom x trivial hxT).dominatesOff.isBelowOff hN (isDeletion_deletedArcs hN c)).1, fun l hl => ?_,
    (N.graph.isBridge_iff e).2 ⟨T, hT⟩, hclA⟩
  refine hl.1.reaches_source hN (Set.mem_univ x) ((hdom x trivial hxT).isBelow hN) fun hr => hnb y trivial hy ?_
  exact hr.trans (hl.1.reaches_leaf hN (Set.mem_univ y))

/-- The split of a cut edge of a tree of the grove is a split of the tree of blobs. -/
private theorem mem_treeOfBlobs_of_isCutEdgeOf (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {c : N.ParentChoice} {s : Split X} (h : IsCutEdgeOf N c s) : s ∈ splitsOf (treeOfBlobs N) := by
  obtain ⟨e, -, -, -, he⟩ := id h
  rcases (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).1 (mem_splitsOf_of_cluster he) with h' | ⟨_, _, _, _, hI⟩
  · exact h'
  · exact absurd h hI.2.2.2.2.2

omit [Fintype X] [DecidableEq X] in
/-- **At most two arcs of `N⁻` at a vertex are not bridges**: they are arcs of its cycle. -/
private theorem not_three_not_isBridge (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {z : V}
    {f g k : E} (hf : ¬ N.graph.underlying.IsBridge f) (hg : ¬ N.graph.underlying.IsBridge g)
    (hk : ¬ N.graph.underlying.IsBridge k) (hfz : N.Incident f z) (hgz : N.Incident g z) (hkz : N.Incident k z)
    (hfg : f ≠ g) (hfk : f ≠ k) (hgk : g ≠ k) : False := by
  rcases exists_reticulation_or_forall_isBridge hN z with ⟨h, hzh, hh₂⟩ | hall
  · obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel hzh hh₂
    have hmem : ∀ {a : E}, ¬ N.graph.underlying.IsBridge a → N.Incident a z → a ∈ N.graph.blobArcs z := by
      intro a ha hi
      have hst := sameBlob_of_not_isBridge ha
      rcases hi with rfl | rfl
      · exact mem_blobArcs_iff.2 ⟨.refl, hst⟩
      · exact mem_blobArcs_iff.2 ⟨sameBlob_symm hst, .refl⟩
    exact C.degLeTwo hN hLevel hh₂ z f g k (hmem hf hfz) (hmem hg hgz) (hmem hk hkz) hfz hgz hkz hfg hfk hgk
  · exact hf (hall f hfz)

/-- **An edge of `T_c` is a chain of arcs**: when no cut edge of `T_c` has the split `s`, a kept arc of `N⁻` whose
cluster is a side of `s` has a larger cluster at its source. Its source is not the root, nor a reticulation, whose arc
out is a bridge; it is a tree vertex, with one more arc out. If that arc is a bridge, its taxa are in the cluster of the
source and not in that of the arc; if not, the arc into the source is a bridge, below `LSA(X)`, with the same cluster as
the arc. -/
private theorem displayedCluster_source_ne (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {c : N.ParentChoice} {s : Split X} (hnc : ¬ IsCutEdgeOf N c s) {g : E} (hg : g ∉ N.deletedArcs c)
    (hgm : Quartet.IsMinusArc N g) (hgs : N.displayedCluster c (N.graph.target g) ∈ s.val) :
    N.displayedCluster c (N.graph.source g) ≠ N.displayedCluster c (N.graph.target g) := by
  have hgb : ¬ N.graph.underlying.IsBridge g := fun hb => hnc ⟨g, hg, hgm, hb, hgs⟩
  have hB2 := (side_nonempty hgs).2
  intro heq
  have hne_univ : N.displayedCluster c (N.graph.source g) ≠ univ := by
    rw [heq]
    intro hu
    rw [hu, compl_univ] at hB2
    exact not_nonempty_empty hB2
  have hur : N.graph.source g ≠ N.root := fun hr => hne_univ (hr ▸ displayedCluster_root hN c)
  have hout : N.graph.outdegree (N.graph.source g) ≠ 0 := by
    rw [DirectedMultigraph.outdegree]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨g, rfl⟩ |>.ne'
  have hdeg := hBin.2 _ hur hout
  have hin := hN.nonroot_indegree _ hur
  by_cases h2 : 2 ≤ N.graph.indegree (N.graph.source g)
  · obtain ⟨eh, -, hehu, hehb⟩ := exists_child_arc hN hBin hLevel (v := N.graph.source g) .refl h2
    exact hgb (hehu g rfl ▸ hehb)
  have hin1 : N.graph.indegree (N.graph.source g) ≤ 1 := by omega
  have hout2 : 1 < N.graph.outdegree (N.graph.source g) := by omega
  rw [DirectedMultigraph.outdegree] at hout2
  obtain ⟨g', hg's, hg'g⟩ := Set.exists_ne_of_one_lt_ncard hout2 g
  have hg's' : N.graph.source g' = N.graph.source g := hg's
  set f := (c ⟨N.graph.source g, hur⟩).val with hf_def
  have hft : N.graph.target f = N.graph.source g := (c ⟨N.graph.source g, hur⟩).property
  have hfD : f ∉ N.deletedArcs c := notMem_deletedArcs_choice c _
  by_cases hb' : N.graph.underlying.IsBridge g'
  · -- the other arc out is a cut edge: its taxa are in the cluster of the source, not in that of `g`
    have hg'D := notMem_deletedArcs_of_indegree hN c (indegree_le_one_of_isBridge hN hb')
    obtain ⟨y, hy⟩ := exists_reaches_leaf hN (N.graph.target g')
    have hy' := mem_displayedCluster_of_isBridge hN c hb' hy
    have hys : y ∈ N.displayedCluster c (N.graph.source g) :=
      displayedCluster_subset (hg's' ▸ reachesOff_arc hg'D) hy'
    rw [heq] at hys
    exact disjoint_left.1 (disjoint_of_siblings hN hg'D hg hg'g hg's') hy' hys
  · -- the arc into the source is a cut edge with the same cluster
    have hfb : N.graph.underlying.IsBridge f := by
      by_contra hfb
      refine not_three_not_isBridge hN hBin hLevel (z := N.graph.source g) hfb hgb hb' (Or.inr hft) (Or.inl rfl)
        (Or.inl hg's') ?_ ?_ hg'g.symm
      · intro hfg
        rw [hfg] at hft
        exact target_ne_source hN g hft
      · intro hfg
        rw [hfg] at hft
        exact target_ne_source hN g' (hft.trans hg's'.symm)
    refine hnc ⟨f, hfD, fun l hl => ?_, hfb, by rw [hft, heq]; exact hgs⟩
    have hlg := hgm l hl
    by_cases hlu : l = N.graph.source g
    · exact absurd (hlu ▸ displayedCluster_of_isStableAncestor hN c hl.1) hne_univ
    · exact reaches_source_of_indegree hN hin1 hft hlg hlu

/-- **The cycle edge of `T_c` with a split comes from one arc of `N⁻`** (the uniqueness in `cl:tree-edge-kinds`): any other
kept arc of `N⁻` whose cluster is a side of the split leaves the same vertex, with the complementary cluster: these are
the two arcs at `LSA(X)` that `N⁻` merges. Two
arcs with the same cluster would lie on one path of kept arcs, whose cluster could not grow; two arcs with
complementary clusters leave one vertex, since the cluster at the source of each meets the other. -/
private theorem eq_or_sibling_of_inducesCycleEdge (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {c : N.ParentChoice} {e : E} {s : Split X} (he : InducesCycleEdge N c e s) {e' : E}
    (he'D : e' ∉ N.deletedArcs c) (hm' : Quartet.IsMinusArc N e')
    (hs' : N.displayedCluster c (N.graph.target e') ∈ s.val) :
    e' = e ∨ (N.graph.source e' = N.graph.source e ∧
      N.displayedCluster c (N.graph.target e') = (N.displayedCluster c (N.graph.target e))ᶜ) := by
  obtain ⟨heD, hem, -, -, hes, hnc⟩ := he
  have hPe := displayedCluster_source_ne hN hBin hLevel hnc heD hem hes
  have hPe' := displayedCluster_source_ne hN hBin hLevel hnc he'D hm' hs'
  rcases (mem_val_iff hes).1 hs' with hA | hA
  · -- the same cluster
    left
    by_contra hne
    have htne : N.graph.target e ≠ N.graph.target e' := fun h => hne (eq_of_notMem_deletedArcs hN he'D heD h.symm)
    obtain ⟨x, hx⟩ := (side_nonempty hes).1
    have hx' : x ∈ N.displayedCluster c (N.graph.target e') := hA ▸ hx
    rcases ReachesOff.comparable hN (mem_displayedCluster.1 hx) (mem_displayedCluster.1 hx') with h | h
    · obtain ⟨g, hg, hgs, hgr⟩ := h.exists_first htne
      have h1 := displayedCluster_subset hgr
      have h2 : N.displayedCluster c (N.graph.target g) ⊆ N.displayedCluster c (N.graph.target e) :=
        hgs ▸ displayedCluster_subset (reachesOff_arc hg)
      have hgA : N.displayedCluster c (N.graph.target g) = N.displayedCluster c (N.graph.target e) :=
        le_antisymm h2 (hA ▸ h1)
      have hgm : Quartet.IsMinusArc N g := fun l hl => (hem l hl).trans (hgs ▸ reaches_of_arc N e)
      exact displayedCluster_source_ne hN hBin hLevel hnc hg hgm (hgA ▸ hes) (by rw [hgs, hgA])
    · obtain ⟨f, hf, hft, hfr⟩ := h.exists_last htne.symm
      obtain rfl := eq_of_notMem_deletedArcs hN hf heD hft
      have h1 := displayedCluster_subset hfr
      have h2 := displayedCluster_subset (reachesOff_arc hf)
      exact hPe (le_antisymm (hA ▸ h1) h2)
  · -- complementary clusters: the sources reach each other
    right
    refine ⟨?_, hA⟩
    have key : ∀ {e e' : E} {A : Finset X}, e ∉ N.deletedArcs c → e' ∉ N.deletedArcs c → A.Nonempty →
        N.displayedCluster c (N.graph.target e) = A → N.displayedCluster c (N.graph.target e') = Aᶜ →
        N.displayedCluster c (N.graph.source e) ≠ A →
        N.ReachesOff (N.deletedArcs c) (N.graph.source e) (N.graph.source e') := by
      intro e e' A heD he'D hA1 hAe hAe' hne
      have hsub : A ⊆ N.displayedCluster c (N.graph.source e) := hAe ▸ displayedCluster_subset (reachesOff_arc heD)
      obtain ⟨y, hy, hyA⟩ : ∃ y ∈ N.displayedCluster c (N.graph.source e), y ∉ A := by
        by_contra hcon
        push Not at hcon
        exact hne (le_antisymm hcon hsub)
      have hy' : y ∈ N.displayedCluster c (N.graph.target e') := hAe' ▸ mem_compl.2 hyA
      obtain ⟨a, ha⟩ := hA1
      rcases ReachesOff.comparable hN (mem_displayedCluster.1 hy) (mem_displayedCluster.1 hy') with h | h
      · have hst : N.graph.source e ≠ N.graph.target e' := by
          intro hst
          have := hsub ha
          rw [hst, hAe'] at this
          exact mem_compl.1 this ha
        obtain ⟨f, hf, hft, hfr⟩ := h.exists_last hst
        obtain rfl := eq_of_notMem_deletedArcs hN hf he'D hft
        exact hfr
      · have := displayedCluster_subset h (hsub ha)
        rw [hAe'] at this
        exact absurd ha (mem_compl.1 this)
    have h1 := key heD he'D (side_nonempty hes).1 rfl hA hPe
    have h2 := key he'D heD (side_nonempty hs').1 rfl (by rw [hA, compl_compl]) hPe'
    exact eq_of_reaches_of_reaches hN.acyclic h2.reaches h1.reaches

/-! ### The cycles of `N⁻` -/

omit [Fintype X] [DecidableEq X] in
/-- Two reticulations whose blobs have arcs with a common source are equal. -/
private theorem eq_of_mem_blobArcs (hN : N.IsPhylogenetic) (hLevel : N.IsLevelOne) {h h' : V}
    (hh : 2 ≤ N.graph.indegree h) (hh' : 2 ≤ N.graph.indegree h') {f f' : E} (hf : f ∈ N.graph.blobArcs h)
    (hf' : f' ∈ N.graph.blobArcs h') (hs : N.graph.source f = N.graph.source f') : h = h' := by
  have h1 : N.graph.blobSetoid h (N.graph.source f) := hf.2
  have h2 : N.graph.blobSetoid h' (N.graph.source f') := hf'.2
  rw [← hs] at h2
  exact reticulation_unique hN hLevel (v := h) .refl hh (sameBlob_trans h1 (sameBlob_symm h2)) hh'

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The last step of a walk joins its last arc to the end. -/
private theorem joins_of_isWalk_append {u v : V} {l : List (E × V)} {f : E} (h : N.IsWalk u (l ++ [(f, v)]) v) :
    ∃ w, N.Joins f w v := by
  induction l generalizing u with
  | nil => exact ⟨u, h.1⟩
  | cons a l ih => exact ih h.2

omit [Fintype X] [DecidableEq X] in
/-- **The last arc of a cycle order enters the hybrid node**: it joins `b (m - 1)` to `b 0 = h`, and the arc out of `h` is
a bridge. -/
private theorem target_last (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V}
    (hh₂ : 2 ≤ N.graph.indegree h) {m : ℕ} [NeZero m] {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E}
    (hO : CycleOrder N h m b P t) : N.graph.target (t (-1)) = h := by
  have hw := hO.walk (-1)
  rw [neg_add_cancel, hO.base] at hw
  obtain ⟨w, hj⟩ := joins_of_isWalk_append hw
  rcases hj with ⟨-, ht⟩ | ⟨hs, -⟩
  · exact ht
  · obtain ⟨eh, -, hehu, hehb⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hh₂
    exact absurd (hehu _ hs ▸ hehb) (hO.arc_last (-1)).1

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- **The blocks of a cycle**: every taxon attaches at exactly one of the vertices `b l`, and at each of them some taxon
attaches; `blk x` is the index of the block of `x`. -/
private theorem exists_blockIndex (hN : N.IsPhylogenetic) {h : V} (hh₂ : 2 ≤ N.graph.indegree h) {m : ℕ} [NeZero m]
    {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t) :
    ∃ blk : X → Fin m, (∀ x l, x ∈ cycleBlock N h (b l) ↔ blk x = l) ∧ ∀ l, ∃ x, blk x = l := by
  have hx : ∀ x, ¬ N.graph.blobSetoid h (N.leaf x) := leaf_not_sameBlob hN .refl hh₂
  have hcov : ∀ x, ∃ l, IsAttachment N h x (b l) := fun x => by
    obtain ⟨u, hu⟩ := exists_isAttachment hN (hx x)
    obtain ⟨l, rfl⟩ := (hO.attach u).1 ⟨x, hu⟩
    exact ⟨l, hu⟩
  choose blk hblk using hcov
  refine ⟨blk, fun x l => ⟨fun hxl => ?_, fun he => ?_⟩, fun l => ?_⟩
  · exact hO.inj (Quartet.IsAttachment.eq_of_isAttachment (hx x) (hblk x) (mem_filter.1 hxl).2)
  · rw [← he]
    exact mem_filter.2 ⟨mem_univ _, hblk x⟩
  · obtain ⟨x, hxl⟩ := (hO.attach (b l)).2 ⟨l, rfl⟩
    exact ⟨x, hO.inj (Quartet.IsAttachment.eq_of_isAttachment (hx x) (hblk x) hxl)⟩

section Blocks

variable {m : ℕ} {blk : X → Fin m} {B : Fin m → Finset X}

/-- `x ∈ X_0 ∪ ⋯ ∪ X_i` when the index of its block is at most `i`. -/
private theorem mem_lowerUnion_iff (hB : ∀ x l, x ∈ B l ↔ blk x = l) (i : ℕ) (x : X) :
    x ∈ lowerUnion B i ↔ (blk x).val ≤ i := by
  simp only [lowerUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, hx⟩
    rw [(hB x l).1 hx]
    exact hl
  · exact fun h => ⟨blk x, h, (hB x _).2 rfl⟩

/-- `x ∈ X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}` when the index of its block is `0` or more than `j`. -/
private theorem mem_upperUnion_iff (hB : ∀ x l, x ∈ B l ↔ blk x = l) (j : ℕ) (x : X) :
    x ∈ upperUnion B j ↔ (blk x).val = 0 ∨ j < (blk x).val := by
  simp only [upperUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, hx⟩
    rw [(hB x l).1 hx]
    exact hl
  · exact fun h => ⟨blk x, h, (hB x _).2 rfl⟩

omit [Fintype X] [DecidableEq X] in
/-- A taxon in the block of a given index. -/
private theorem exists_blk (hsurj : ∀ l, ∃ x, blk x = l) {l : ℕ} (hl : l < m) : ∃ x, (blk x).val = l := by
  obtain ⟨x, hx⟩ := hsurj ⟨l, hl⟩
  exact ⟨x, by rw [hx]⟩

/-- The splits (eq:s1) are nested, so compatible. -/
private theorem compatible_lower_lower {s s' : Split X} {i i' : ℕ} (hs : lowerUnion B i ∈ s.val)
    (hs' : lowerUnion B i' ∈ s'.val) : s.Compatible s' := by
  have hmono : ∀ {a a' : ℕ}, a ≤ a' → lowerUnion B a ⊆ lowerUnion B a' := by
    intro a a' h x hx
    simp only [lowerUnion, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨l, hl, hx⟩ := hx
    exact ⟨l, hl.trans h, hx⟩
  rcases le_total i i' with h | h
  · exact ⟨_, hs, _, compl_mem_val hs', (hmono h).disjoint_compl_right⟩
  · exact ⟨_, compl_mem_val hs, _, hs', (hmono h).disjoint_compl_right.symm⟩

/-- The splits (eq:s2) are nested, so compatible. -/
private theorem compatible_upper_upper {s s' : Split X} {j j' : ℕ} (hs : upperUnion B j ∈ s.val)
    (hs' : upperUnion B j' ∈ s'.val) : s.Compatible s' := by
  have hmono : ∀ {a a' : ℕ}, a ≤ a' → upperUnion B a' ⊆ upperUnion B a := by
    intro a a' h x hx
    simp only [upperUnion, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨l, hl, hx⟩ := hx
    exact ⟨l, hl.imp_right (lt_of_le_of_lt h), hx⟩
  rcases le_total j j' with h | h
  · exact ⟨_, compl_mem_val hs, _, hs', (hmono h).disjoint_compl_right.symm⟩
  · exact ⟨_, hs, _, compl_mem_val hs', (hmono h).disjoint_compl_right⟩

/-- A split (eq:s1) and a split (eq:s2) with `j ≤ i` are compatible: `X_{i+1} ∪ ⋯ ∪ X_{m-1}` and `X_1 ∪ ⋯ ∪ X_j` are
disjoint. -/
private theorem compatible_lower_upper (hB : ∀ x l, x ∈ B l ↔ blk x = l) {s s' : Split X} {i j : ℕ} (hji : j ≤ i)
    (hs : lowerUnion B i ∈ s.val) (hs' : upperUnion B j ∈ s'.val) : s.Compatible s' := by
  refine ⟨_, compl_mem_val hs, _, compl_mem_val hs', disjoint_left.2 fun x hx hx' => ?_⟩
  rw [mem_compl, mem_lowerUnion_iff hB] at hx
  rw [mem_compl, mem_upperUnion_iff hB] at hx'
  omega

/-- **The computation of Lemma 27** (lines 1307-1310): the splits `X_0 ∪ ⋯ ∪ X_i | X_{i+1} ∪ ⋯ ∪ X_{m-1}` and
`X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1} | X_j ∪ ⋯ ∪ X_1` with `1 ≤ i < j ≤ m - 2` are incompatible: `X_0`, `X_1`, `X_{m-1}` and `X_j`
meet the four intersections of their sides. -/
private theorem not_compatible_lower_upper (hB : ∀ x l, x ∈ B l ↔ blk x = l) (hsurj : ∀ l, ∃ x, blk x = l)
    {s s' : Split X} {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m - 2) (hs : lowerUnion B i ∈ s.val)
    (hs' : upperUnion B j ∈ s'.val) : ¬ s.Compatible s' := by
  rintro ⟨A, hA, A', hA', hdis⟩
  obtain ⟨x₀, h₀⟩ := exists_blk hsurj (l := 0) (by omega)
  obtain ⟨x₁, h₁⟩ := exists_blk hsurj (l := 1) (by omega)
  obtain ⟨x₂, h₂⟩ := exists_blk hsurj (l := m - 1) (by omega)
  obtain ⟨x₃, h₃⟩ := exists_blk hsurj (l := j) (by omega)
  have hL := fun x => mem_lowerUnion_iff hB i x
  have hU := fun x => mem_upperUnion_iff hB j x
  rcases (mem_val_iff hs).1 hA with rfl | rfl <;> rcases (mem_val_iff hs').1 hA' with rfl | rfl
  · exact disjoint_left.1 hdis ((hL x₀).2 (by omega)) ((hU x₀).2 (by omega))
  · exact disjoint_left.1 hdis ((hL x₁).2 (by omega)) (mem_compl.2 fun h => by have := (hU x₁).1 h; omega)
  · exact disjoint_left.1 hdis (mem_compl.2 fun h => by have := (hL x₂).1 h; omega) ((hU x₂).2 (by omega))
  · exact disjoint_left.1 hdis (mem_compl.2 fun h => by have := (hL x₃).1 h; omega)
      (mem_compl.2 fun h => by have := (hU x₃).1 h; omega)

/-- A split (eq:s1) is not a split (eq:s2): `X_1` is on the side of `X_0` in the first and not in the second. -/
private theorem not_lower_upper (hB : ∀ x l, x ∈ B l ↔ blk x = l) (hsurj : ∀ l, ∃ x, blk x = l) (hm : 2 ≤ m)
    {s : Split X} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hs : lowerUnion B i ∈ s.val) (hs' : upperUnion B j ∈ s.val) :
    False := by
  obtain ⟨x₀, h₀⟩ := exists_blk hsurj (l := 0) (by omega)
  obtain ⟨x₁, h₁⟩ := exists_blk hsurj (l := 1) (by omega)
  rcases (mem_val_iff hs).1 hs' with h | h
  · have := (mem_upperUnion_iff hB j x₁).1 (h ▸ (mem_lowerUnion_iff hB i x₁).2 (by omega))
    omega
  · have := (mem_upperUnion_iff hB j x₀).2 (by omega)
    rw [h, mem_compl, mem_lowerUnion_iff hB] at this
    omega

end Blocks

/-! ### Changing the choice at one hybrid node -/

/-- The parent choice `c` with the arc `a` chosen at its target. -/
private def setChoice (c : N.ParentChoice) (a : E) : N.ParentChoice := fun v =>
  if hv : v.val = N.graph.target a then ⟨a, hv.symm⟩ else c v

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Off the target of `a`, the choice is that of `c`. -/
private theorem setChoice_of_ne (c : N.ParentChoice) (a : E) (v : {v : V // v ≠ N.root})
    (hv : v.val ≠ N.graph.target a) : setChoice c a v = c v := by
  simp [setChoice, hv]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The arc `a` is kept. -/
private theorem notMem_deletedArcs_setChoice (hN : N.IsPhylogenetic) (c : N.ParentChoice) (a : E) :
    a ∉ N.deletedArcs (setChoice c a) := by
  rw [mem_deletedArcs_iff hN, not_not]
  simp [setChoice]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The other arcs into the target of `a` are left out. -/
private theorem mem_deletedArcs_setChoice (hN : N.IsPhylogenetic) (c : N.ParentChoice) {a f : E}
    (hf : N.graph.target f = N.graph.target a) (hfa : f ≠ a) : f ∈ N.deletedArcs (setChoice c a) := by
  rw [mem_deletedArcs_iff hN]
  simp only [setChoice, hf, dite_true]
  exact hfa.symm

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **A choice changed at one hybrid node keeps the paths that do not pass through it.** -/
private theorem reachesOff_of_agree {c c' : N.ParentChoice} {h : V}
    (hagree : ∀ v : {v : V // v ≠ N.root}, v.val ≠ h → c v = c' v) {u w : V}
    (huw : N.ReachesOff (N.deletedArcs c) u w) (hw : ¬ N.ReachesOff (N.deletedArcs c) h w) :
    N.ReachesOff (N.deletedArcs c') u w := by
  induction huw with
  | refl => exact .refl
  | @tail a w' _ hstep ih =>
    obtain ⟨f, hf, hfs, hft⟩ := hstep
    have hw' : ¬ N.ReachesOff (N.deletedArcs c) h a := fun hr => hw (hr.tail ⟨f, hf, hfs, hft⟩)
    have hne : N.graph.target f ≠ h := fun he => hw (by rw [← hft, he]; exact .refl)
    refine (ih hw').tail ⟨f, fun hf' => hf fun hv => ?_, hfs, hft⟩
    rw [hagree ⟨_, hv⟩ hne]
    exact hf' hv

omit [DecidableEq X] in
/-- **The cluster of a hybrid node** is the set of taxa below it, under every parent choice: its arc out is a bridge. -/
private theorem mem_displayedCluster_reticulation_iff (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {h : V} (hh₂ : 2 ≤ N.graph.indegree h) (c : N.ParentChoice) (x : X) :
    x ∈ N.displayedCluster c h ↔ N.graph.Reaches h (N.leaf x) := by
  refine ⟨fun hx => (mem_displayedCluster.1 hx).reaches, fun hr => ?_⟩
  obtain ⟨eh, hehs, hehu, hehb⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hh₂
  have hleaf : N.leaf x ≠ h := by
    intro he
    have := hN.leaf_indegree x
    rw [he] at this
    omega
  have hD := notMem_deletedArcs_of_indegree hN c (indegree_le_one_of_isBridge hN hehb)
  have := mem_displayedCluster_of_isBridge hN c hehb (reaches_target_of_unique_out hehu hr hleaf)
  rw [← hehs]
  exact displayedCluster_subset (reachesOff_arc hD) this

/-- On a cycle of size at least `4`, the cycle edges induced by a parent choice depend only on its choice at the hybrid
node (`exists_inducesCycleEdge_iff`). -/
private theorem exists_inducesCycleEdge_congr (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {h : V} (hC : IsMinusCycle N h) (h4 : 4 ≤ minusCycleSize N h) {c c' : N.ParentChoice}
    (hagree : ∀ v : {v : V // v ≠ N.root}, v.val = h → c v = c' v) {s : Split X}
    (hs : ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c e s) :
    ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c' e s := by
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have htl := target_last hN hBin hLevel hC.1 hO
  have hst : t (-1) ∈ N.deletedArcs c ↔ t (-1) ∈ N.deletedArcs c' :=
    mem_deletedArcs_congr hN fun v hv => hagree v (hv.trans htl)
  have hiff := exists_inducesCycleEdge_iff hN hBin hLevel hC (hm ▸ h4) hO
  rw [hiff c s] at hs
  rw [hiff c' s, ← hst]
  exact hs

/-! ### Cycle edges and cut edges -/

/-- **An edge of a tree of the grove is a cycle edge or a cut edge** (`cl:tree-edge-kinds`, lines 1211-1221): it is a
single cycle edge of `N⁻`, or it conjoins a cut edge of `N⁻` ("Since `N⁻` is level-1, at least one of these conjoined
edges of `N⁻` is a cut edge"). A single edge of `N⁻` is one arc of `N⁺`, or the two arcs at `LSA(X)` that `N⁻` merges,
whose clusters are complementary. By `mem_splitsOf_displayedSides_iff`, the split is a split of the tree of blobs, whose
cut edge of `N⁻` is kept by `c` with a side of the split as cluster, or the split of a cycle edge induced by `c`. That cycle
edge is single: an arc of `N⁻` kept by `c`, with a side of the split as cluster, has a larger cluster at its source, so two
such arcs neither have the same cluster nor leave different vertices. -/
theorem isCutEdgeOf_or_single (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (c : N.ParentChoice)
    {s : Split X} (hs : s ∈ splitsOf (N.displayedSides c)) :
    IsCutEdgeOf N c s ∨ ∃ e, InducesCycleEdge N c e s ∧
      ∀ e', e' ∉ N.deletedArcs c → Quartet.IsMinusArc N e' → N.displayedCluster c (N.graph.target e') ∈ s.val →
        e' = e ∨ (N.graph.source e' = N.graph.source e ∧
          N.displayedCluster c (N.graph.target e') = (N.displayedCluster c (N.graph.target e))ᶜ) := by
  rcases (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).1 hs with htob | ⟨_, _, e, _, hI⟩
  · exact Or.inl (isCutEdgeOf_of_mem_treeOfBlobs hN c htob)
  · exact Or.inr ⟨e, hI, fun e' he' hm' hs' => eq_or_sibling_of_inducesCycleEdge hN hBin hLevel hI he' hm' hs'⟩

/-- **A cut split is on every tree of the grove** (`cl:cut-on-all`, lines 1223-1224): it is a split of the tree of blobs,
which every tree of the grove displays (`mem_splitsOf_displayedSides_iff`). -/
theorem mem_of_isCutSplit (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {s : Split X}
    (hs : IsCutSplit N s) {T : Finset (Finset X)} (hT : T ∈ grove N) : s ∈ splitsOf T := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨c', -, rfl⟩ := mem_image.1 hT
  exact (mem_splitsOf_displayedSides_iff hN hBin hLevel c' s).2
    (Or.inl (mem_treeOfBlobs_of_isCutEdgeOf hN hBin hLevel hc))

/-- **A cycle split is not on every tree of the grove** (`cl:cut-on-all`, lines 1224-1225): the cycle edge comes from a
cycle of size at least `4`, and the tree deleting the other hybrid edge of that cycle does not display the split. On that
tree the cycle gives splits of the other form, (eq:s1) or (eq:s2) (`exists_inducesCycleEdge_iff`), and another cycle gives
the cycle edges it gives on the first tree, none of which has the split, since the cycle edge of a split is single
(`isCutEdgeOf_or_single`). -/
theorem exists_not_mem_of_isCycleSplit (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {s : Split X} (hs : IsCycleSplit N s) : ∃ T ∈ grove N, s ∉ splitsOf T := by
  obtain ⟨c, e, hI⟩ := hs
  have hnc := hI.2.2.2.2.2
  rcases (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).1 (mem_splitsOf_of_cluster hI.2.2.2.2.1) with
    htob | ⟨h, hh, e', he', hI'⟩
  · exact absurd (isCutEdgeOf_of_mem_treeOfBlobs hN c htob) hnc
  obtain ⟨hC, h4⟩ := (mem_filter.1 hh).2
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have hm4 : 4 ≤ m := hm ▸ h4
  have htl := target_last hN hBin hLevel hC.1 hO
  have hiff := exists_inducesCycleEdge_iff hN hBin hLevel hC hm4 hO
  obtain ⟨blk, hblk, hsurj⟩ := exists_blockIndex hN hC.1 hO
  -- the tree deleting the other hybrid edge of the cycle
  obtain ⟨c', hagree, hflip⟩ : ∃ c' : N.ParentChoice, (∀ v : {v : V // v ≠ N.root}, v.val ≠ h → c v = c' v) ∧
      (t (-1) ∈ N.deletedArcs c ↔ t (-1) ∉ N.deletedArcs c') := by
    by_cases hd : t (-1) ∈ N.deletedArcs c
    · refine ⟨setChoice c (t (-1)), fun v hv => (setChoice_of_ne c _ v (by rw [htl]; exact hv)).symm, ?_⟩
      simp only [hd, notMem_deletedArcs_setChoice hN, not_false_eq_true]
    · obtain ⟨a, hat, hta⟩ := exists_ne_target_eq (e := t (-1)) (by rw [htl]; exact hC.1) hN
      refine ⟨setChoice c a, fun v hv => (setChoice_of_ne c a v (by rw [hta, htl]; exact hv)).symm, ?_⟩
      simp only [hd, mem_deletedArcs_setChoice hN c hta.symm hat.symm, not_true_eq_false]
  refine ⟨N.displayedSides c', mem_grove c', fun hs' => ?_⟩
  rcases (mem_splitsOf_displayedSides_iff hN hBin hLevel c' s).1 hs' with htob | ⟨h'', hh'', e'', he'', hI''⟩
  · exact absurd (isCutEdgeOf_of_mem_treeOfBlobs hN c htob) hnc
  by_cases hhh : h'' = h
  · -- on the cycle of `e`, the deletion of the other hybrid edge gives the splits of the other form
    rw [hhh] at he''
    have f1 := (hiff c s).1 ⟨e', he', hI'⟩
    have f2 := (hiff c' s).1 ⟨e'', he'', hI''⟩
    by_cases hd : t (-1) ∈ N.deletedArcs c
    · obtain ⟨-, i, hi1, -, hL⟩ := f1.resolve_right fun h => h.1 hd
      obtain ⟨-, j, hj1, -, hU⟩ := f2.resolve_left fun h => hflip.1 hd h.1
      exact not_lower_upper hblk hsurj (by omega) hi1 (by omega) hL hU
    · obtain ⟨-, j, hj1, -, hU⟩ := f1.resolve_left fun h => hd h.1
      obtain ⟨-, i, hi1, -, hL⟩ := f2.resolve_right fun h => h.1 (not_not.1 (mt hflip.2 hd))
      exact not_lower_upper hblk hsurj (by omega) hi1 (by omega) hL hU
  · -- on another cycle, the choice at its hybrid node is that of `c`, which would induce `s` twice
    obtain ⟨hC'', h4''⟩ := (mem_filter.1 hh'').2
    obtain ⟨e₃, he₃, hI₃⟩ := exists_inducesCycleEdge_congr hN hBin hLevel hC'' h4''
      (fun v hv => (hagree v (hv ▸ hhh)).symm) ⟨e'', he'', hI''⟩
    have hsrc : N.graph.source e₃ = N.graph.source e' := by
      rcases eq_or_sibling_of_inducesCycleEdge hN hBin hLevel hI' hI₃.1 hI₃.2.1 hI₃.2.2.2.2.1 with h' | ⟨h', -⟩
      · rw [h']
      · exact h'
    exact hhh (eq_of_mem_blobArcs hN hLevel hC''.1 hC.1 he₃ he' hsrc)

/-- **The edges of 2- and 3-cycles induce only cut edges** (`cl:23-only-cut`, lines 1226-1227): the split of a cycle edge
of `T_c` comes from a cycle of size at least `4` (`mem_splitsOf_displayedSides_iff`), and the arc of `N⁻` that gives it is
single, up to an arc out of the same vertex, in the same blob (`isCutEdgeOf_or_single`). -/
theorem not_inducesCycleEdge_of_small (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V}
    (hC : IsMinusCycle N h) (h3 : minusCycleSize N h ≤ 3) {e : E} (he : e ∈ N.graph.blobArcs h) (c : N.ParentChoice)
    (s : Split X) : ¬ InducesCycleEdge N c e s := by
  intro hI
  rcases (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).1 (mem_splitsOf_of_cluster hI.2.2.2.2.1) with
    htob | ⟨h', hh', e', he', hI'⟩
  · exact hI.2.2.2.2.2 (isCutEdgeOf_of_mem_treeOfBlobs hN c htob)
  obtain ⟨hC', h4'⟩ := (mem_filter.1 hh').2
  have hsrc : N.graph.source e' = N.graph.source e := by
    rcases eq_or_sibling_of_inducesCycleEdge hN hBin hLevel hI hI'.1 hI'.2.1 hI'.2.2.2.2.1 with h'' | ⟨h'', -⟩
    · rw [h'']
    · exact h''
  have := eq_of_mem_blobArcs hN hLevel hC'.1 hC.1 he' he hsrc
  rw [this] at h4'
  omega

/-- **A `k`-cycle, `k ≥ 4`, induces `k - 3` cycle edges on any tree of the grove** (`cl:k-3`, lines 1227-1229): "one
hybrid edge is deleted, one hybrid edge is conjoined with its descendent cut edge, and one cycle edge is conjoined with a
cut edge". The edges of `T_c` are counted by their splits: the splits (eq:s1), `1 ≤ i ≤ k - 3`, or (eq:s2),
`2 ≤ j ≤ k - 2` (`exists_inducesCycleEdge_iff`), which are distinct since the blocks of the cycle are nonempty and
disjoint. -/
theorem card_inducesCycleEdge (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V}
    (hC : IsMinusCycle N h) (h4 : 4 ≤ minusCycleSize N h) (c : N.ParentChoice) :
    (univ.filter fun s : Split X => ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c e s).card =
      minusCycleSize N h - 3 := by
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have hm4 : 4 ≤ m := hm ▸ h4
  rw [hm]
  have hiff := exists_inducesCycleEdge_iff hN hBin hLevel hC hm4 hO c
  obtain ⟨blk, hblk, hsurj⟩ := exists_blockIndex hN hC.1 hO
  have hL := mem_lowerUnion_iff hblk
  have hU := mem_upperUnion_iff hblk
  obtain ⟨x₀, h₀⟩ := exists_blk hsurj (l := 0) (by omega)
  obtain ⟨x₁, h₁⟩ := exists_blk hsurj (l := 1) (by omega)
  obtain ⟨x₂, h₂⟩ := exists_blk hsurj (l := m - 1) (by omega)
  by_cases hd : t (-1) ∈ N.deletedArcs c
  · -- the splits (eq:s1), `1 ≤ i ≤ m - 3`
    have hne : ∀ i ∈ Icc 1 (m - 3), (lowerUnion (fun l => cycleBlock N h (b l)) i).Nonempty ∧
        (lowerUnion (fun l => cycleBlock N h (b l)) i)ᶜ.Nonempty := fun i hi => by
      rw [mem_Icc] at hi
      exact ⟨⟨x₀, (hL i x₀).2 (by omega)⟩, ⟨x₂, mem_compl.2 fun h' => by have := (hL i x₂).1 h'; omega⟩⟩
    rw [← show (Icc 1 (m - 3)).card = m - 3 by simp]
    symm
    refine card_bij (fun i hi => mkSplit _ (hne i hi).1 (hne i hi).2) (fun i hi => ?_)
      (fun i hi i' hi' heq => ?_) (fun s hs => ?_)
    · exact mem_filter.2 ⟨mem_univ _, (hiff _).2 (Or.inl ⟨hd, i, (mem_Icc.1 hi).1, (mem_Icc.1 hi).2,
        mem_mkSplit _ _⟩)⟩
    · rw [mem_Icc] at hi hi'
      have hmem := mem_mkSplit (hne i (mem_Icc.2 hi)).1 (hne i (mem_Icc.2 hi)).2
      rw [heq, mem_val_iff (mem_mkSplit _ _)] at hmem
      rcases hmem with h' | h'
      · by_contra hii'
        obtain ⟨x, hx⟩ := exists_blk hsurj (l := max i i') (by omega)
        have h1 := hL i x
        have h2 := hL i' x
        rw [h'] at h1
        rw [h1] at h2
        omega
      · have := (hL i x₀).2 (by omega)
        rw [h', mem_compl, hL] at this
        omega
    · obtain ⟨-, hs⟩ := mem_filter.1 hs
      rcases (hiff s).1 hs with ⟨-, i, hi1, hi2, hLs⟩ | ⟨hnd, -⟩
      · exact ⟨i, mem_Icc.2 ⟨hi1, hi2⟩, eq_of_mem_val (mem_mkSplit _ _) hLs⟩
      · exact absurd hd hnd
  · -- the splits (eq:s2), `2 ≤ j ≤ m - 2`
    have hne : ∀ j ∈ Icc 2 (m - 2), (upperUnion (fun l => cycleBlock N h (b l)) j).Nonempty ∧
        (upperUnion (fun l => cycleBlock N h (b l)) j)ᶜ.Nonempty := fun j hj => by
      rw [mem_Icc] at hj
      exact ⟨⟨x₀, (hU j x₀).2 (by omega)⟩, ⟨x₁, mem_compl.2 fun h' => by have := (hU j x₁).1 h'; omega⟩⟩
    rw [← show (Icc 2 (m - 2)).card = m - 3 by simp; omega]
    symm
    refine card_bij (fun j hj => mkSplit _ (hne j hj).1 (hne j hj).2) (fun j hj => ?_)
      (fun j hj j' hj' heq => ?_) (fun s hs => ?_)
    · exact mem_filter.2 ⟨mem_univ _, (hiff _).2 (Or.inr ⟨hd, j, (mem_Icc.1 hj).1, (mem_Icc.1 hj).2,
        mem_mkSplit _ _⟩)⟩
    · rw [mem_Icc] at hj hj'
      have hmem := mem_mkSplit (hne j (mem_Icc.2 hj)).1 (hne j (mem_Icc.2 hj)).2
      rw [heq, mem_val_iff (mem_mkSplit _ _)] at hmem
      rcases hmem with h' | h'
      · by_contra hjj'
        obtain ⟨x, hx⟩ := exists_blk hsurj (l := max j j') (by omega)
        have h1 := hU j x
        have h2 := hU j' x
        rw [h'] at h1
        rw [h1] at h2
        omega
      · have := (hU j x₀).2 (by omega)
        rw [h', mem_compl, hU] at this
        omega
    · obtain ⟨-, hs⟩ := mem_filter.1 hs
      rcases (hiff s).1 hs with ⟨hd', -⟩ | ⟨-, j, hj1, hj2, hUs⟩
      · exact absurd hd' hd
      · exact ⟨j, mem_Icc.2 ⟨hj1, hj2⟩, eq_of_mem_val (mem_mkSplit _ _) hUs⟩

/-- **Cut splits are the splits of the cut edges of `N⁻`** (`cl:split-classes`): "the cut splits are precisely those splits
obtained from `N⁻` by deletion of a cut edge" (lines 1233-1234). The cut edge of `N⁻` with a split of the tree of blobs
is kept by every parent choice, with a side of the split as cluster, and is below `LSA(X)`; conversely, the split of a
cut edge of `T_c` is not the split of a cycle edge, so it is a split of the tree of blobs
(`mem_splitsOf_displayedSides_iff`). -/
theorem isCutSplit_iff (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (s : Split X) :
    IsCutSplit N s ↔ s ∈ splitsOf (treeOfBlobs N) := by
  refine ⟨fun ⟨c, hc⟩ => mem_treeOfBlobs_of_isCutEdgeOf hN hBin hLevel hc, fun h => ?_⟩
  obtain ⟨c⟩ := nonempty_parentChoice hN
  exact ⟨c, isCutEdgeOf_of_mem_treeOfBlobs hN c h⟩

/-- **Cycle splits and cut splits partition `𝒮(N⁻)`** (`cl:split-classes`): "these two classes of splits form a partition
of `𝒮(N⁻)`" (lines 1234-1235). A split of a tree of the grove is a split of the tree of blobs or the split of a cycle
edge (`mem_splitsOf_displayedSides_iff`), and a split of the tree of blobs is the split of a cut edge on every tree of the
grove (`isCutSplit_iff`), so on none the split of a cycle edge. -/
theorem isCycleSplit_iff_not_isCutSplit (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {s : Split X} (hs : s ∈ minusSplits N) : IsCycleSplit N s ↔ ¬ IsCutSplit N s := by
  constructor
  · rintro ⟨c, e, hI⟩ ⟨c', hc'⟩
    exact hI.2.2.2.2.2 (isCutEdgeOf_of_mem_treeOfBlobs hN c (mem_treeOfBlobs_of_isCutEdgeOf hN hBin hLevel hc'))
  · intro hnc
    obtain ⟨T, hT, hsT⟩ := mem_biUnion.1 hs
    obtain ⟨c, -, rfl⟩ := mem_image.1 hT
    rcases (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).1 hsT with htob | ⟨_, _, e, _, hI⟩
    · exact absurd ⟨c, isCutEdgeOf_of_mem_treeOfBlobs hN c htob⟩ hnc
    · exact ⟨c, e, hI⟩

/-- The cycle splits and the cut splits are splits of `N⁻`: the cluster of the arc of `N⁻` is a side of a split of
`T_c`. -/
theorem mem_minusSplits_of_isCycleSplit_or_isCutSplit {s : Split X} (hs : IsCycleSplit N s ∨ IsCutSplit N s) :
    s ∈ minusSplits N := by
  rcases hs with ⟨c, e, hI⟩ | ⟨c, e, -, -, -, he⟩
  · exact mem_biUnion.2 ⟨_, mem_grove c, mem_splitsOf_of_cluster hI.2.2.2.2.1⟩
  · exact mem_biUnion.2 ⟨_, mem_grove c, mem_splitsOf_of_cluster he⟩

/-! ### Lemmas 26 and 27 -/

/-- **Lemma 26** (`lem:treesplit`): "Let `s ∈ 𝒮(N⁻)` for a level-1 binary network `N⁻`. Then the following are equivalent:
(1) `s ∈ 𝒮(T)` for all `T ∈ 𝒢`, (2) On every `T ∈ 𝒢` there is a cut edge `ē` such that `s = s_ē`, (3) `s` is compatible
with every `s' ∈ 𝒮(N⁻)`" (lines 1254-1261). In (2) every tree is taken with every parent choice that gives it. The
statement holds for every split `s`: the paper's proof that (3) implies (1), by the maximality of the binary trees of
the grove, does not use `s ∈ 𝒮(N⁻)`, and (1) implies it. -/
theorem lemma26 (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {s : Split X}
    :
    [∀ T ∈ grove N, s ∈ splitsOf T, ∀ c : N.ParentChoice, IsCutEdgeOf N c s,
      ∀ s' ∈ minusSplits N, s.Compatible s'].TFAE := by
  tfae_have 2 → 1 := by
    intro h2 T hT
    obtain ⟨c, -, rfl⟩ := mem_image.1 hT
    obtain ⟨e, -, -, -, he⟩ := h2 c
    exact mem_splitsOf_of_cluster he
  tfae_have 1 → 2 := by
    intro h1 c
    rcases isCutEdgeOf_or_single hN hBin hLevel c (h1 _ (mem_grove c)) with h | ⟨e, hI, -⟩
    · exact h
    · obtain ⟨T, hT, hsT⟩ := exists_not_mem_of_isCycleSplit hN hBin hLevel ⟨c, e, hI⟩
      exact absurd (h1 T hT) hsT
  tfae_have 1 → 3 := by
    intro h1 s' hs'
    obtain ⟨T, hT, hs'T⟩ := mem_biUnion.1 hs'
    obtain ⟨c, -, rfl⟩ := mem_image.1 hT
    obtain ⟨A, hA, -, -⟩ := s.property
    obtain ⟨x, -⟩ := hA
    have : Nonempty X := ⟨x⟩
    exact compatible_of_isUnrootedTree (isUnrootedTree_displayedSides hN c) (h1 _ hT) hs'T
  tfae_have 3 → 1 := fun h3 T hT => mem_splitsOf_of_forall_compatible
    (isBinaryTree_of_mem_grove hN hBin hT) fun t ht => h3 t (mem_biUnion.2 ⟨T, hT, ht⟩)
  tfae_finish

/-- **Lemma 27** (`lem:cyclesplit`), the direction "only if": "Let `s, s' ∈ 𝒮(N⁻)` for a level-1 binary network `N⁻`.
Then `s, s'` are incompatible if, and only if, there are cycle edges `e, e'` (not necessarily distinct) on `N⁻` in the
same cycle `C`, and `T, T' ∈ 𝒢` such that `e, e'` induce cycle edges `ē, ē'` on `T, T'` with `s = s_ē`, `s' = s_ē'` and
`T, T'` were obtained by deleting different hybrid edges from `C`" (lines 1278-1283). -/
theorem lemma27_imp (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {s s' : Split X}
    (hs : s ∈ minusSplits N) (hs' : s' ∈ minusSplits N) (hinc : ¬ s.Compatible s') :
    ∃ h, IsMinusCycle N h ∧ ∃ (e e' : E) (c c' : N.ParentChoice),
      e ∈ N.graph.blobArcs h ∧ e' ∈ N.graph.blobArcs h ∧ InducesCycleEdge N c e s ∧ InducesCycleEdge N c' e' s' ∧
      ∃ k, N.graph.target k = h ∧ k ∈ N.deletedArcs c ∧ k ∉ N.deletedArcs c' := by
  -- by Lemma 26, `s` and `s'` are splits of cycle edges
  have key : ∀ {s s' : Split X}, s ∈ minusSplits N → s' ∈ minusSplits N → ¬ s.Compatible s' →
      ∃ c, ∃ h ∈ bigCycles N, ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c e s := by
    intro s s' hs hs' hinc
    obtain ⟨T, hT, hsT⟩ := mem_biUnion.1 hs
    obtain ⟨c, -, rfl⟩ := mem_image.1 hT
    rcases (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).1 hsT with htob | ⟨h, hh, e, he, hI⟩
    · have h23 := (lemma26 hN hBin hLevel (s := s)).out 2 3
      exact absurd (h23.1 (fun c' => isCutEdgeOf_of_mem_treeOfBlobs hN c' htob) s' hs') hinc
    · exact ⟨c, h, hh, e, he, hI⟩
  obtain ⟨c, h, hh, e, he, hI⟩ := key hs hs' hinc
  obtain ⟨c', h', hh', e', he', hI'⟩ := key hs' hs fun hc => hinc (compatible_symm hc)
  obtain ⟨hC, h4⟩ := (mem_filter.1 hh).2
  obtain ⟨hC', h4'⟩ := (mem_filter.1 hh').2
  -- splits displayed on a common tree are compatible
  have hcommon : ∀ c'' : N.ParentChoice, (∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c'' e s) →
      (∃ e ∈ N.graph.blobArcs h', InducesCycleEdge N c'' e s') → False := by
    rintro c'' ⟨f, -, hf⟩ ⟨f', -, hf'⟩
    obtain ⟨x, -⟩ := (side_nonempty hf.2.2.2.2.1).1
    have : Nonempty X := ⟨x⟩
    exact hinc (compatible_of_isUnrootedTree (isUnrootedTree_displayedSides hN c'')
      (mem_splitsOf_of_cluster hf.2.2.2.2.1) (mem_splitsOf_of_cluster hf'.2.2.2.2.1))
  -- the cycles are the same: otherwise a tree deleting the hybrid edges of `T` and `T'` displays both
  obtain rfl : h = h' := by
    by_contra hne
    let c'' : N.ParentChoice := fun v => if v.val = h then c v else c' v
    refine hcommon c'' (exists_inducesCycleEdge_congr hN hBin hLevel hC h4 (fun v hv => ?_) ⟨e, he, hI⟩)
      (exists_inducesCycleEdge_congr hN hBin hLevel hC' h4' (fun v hv => ?_) ⟨e', he', hI'⟩)
    · simp [c'', hv]
    · simp [c'', hv, Ne.symm hne]
  -- the deleted hybrid edges are different: otherwise `T` displays both
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have htl := target_last hN hBin hLevel hC.1 hO
  have hiff := exists_inducesCycleEdge_iff hN hBin hLevel hC (hm ▸ h4) hO
  have hdiff : ¬ (t (-1) ∈ N.deletedArcs c ↔ t (-1) ∈ N.deletedArcs c') := by
    intro hst
    refine hcommon c ⟨e, he, hI⟩ ?_
    have := (hiff c' s').1 ⟨e', he', hI'⟩
    rw [← hst] at this
    exact (hiff c s').2 this
  refine ⟨h, hC, e, e', c, c', he, he', hI, hI', ?_⟩
  by_cases hd : t (-1) ∈ N.deletedArcs c
  · exact ⟨t (-1), htl, hd, fun hd' => hdiff ⟨fun _ => hd', fun _ => hd⟩⟩
  · have hd' : t (-1) ∈ N.deletedArcs c' := by
      by_contra hd'
      exact hdiff ⟨fun h => absurd h hd, fun h => absurd h hd'⟩
    set v : {v : V // v ≠ N.root} := ⟨N.graph.target (t (-1)), target_ne_root_of_isPhylogenetic hN _⟩
    refine ⟨(c' v).val, (c' v).property.trans htl, mem_deletedArcs_of_ne (c' v).property ?_,
      notMem_deletedArcs_choice c' v⟩
    rw [eq_choice_of_notMem_deletedArcs hN hd]
    intro heq
    exact (heq ▸ notMem_deletedArcs_choice c' v) hd'

/-- **Lemma 27, the direction "if", is false for a cycle of size at least `5`**: the same cycle edge `e` (the paper allows
`e = e'`) induces on the trees deleting one or the other hybrid edge of its cycle two compatible splits, `X_0 ∪ ⋯ ∪ X_i |
⋯` and `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{i+1} | X_i ∪ ⋯ ∪ X_1`. Here `i = 2`: the arc of `N⁻` that induces
`X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_3 | X_2 ∪ X_1` on the tree keeping `t (m - 1)` has, on the tree deleting it, a cluster that
differs from the first one at most by `X_0`, the cluster of the hybrid node. That cluster is a side of
`X_0 ∪ X_1 ∪ X_2 | X_3 ∪ ⋯ ∪ X_{m-1}`, or a side of the first split, which would then be the split of a cycle edge on the
tree deleting `t (m - 1)` and not of the form (eq:s1). -/
theorem not_lemma27_converse (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V}
    (hC : IsMinusCycle N h) (h5 : 5 ≤ minusCycleSize N h) :
    ∃ (s s' : Split X) (e : E) (c c' : N.ParentChoice) (k : E), e ∈ N.graph.blobArcs h ∧
      InducesCycleEdge N c e s ∧ InducesCycleEdge N c' e s' ∧
      N.graph.target k = h ∧ k ∈ N.deletedArcs c ∧ k ∉ N.deletedArcs c' ∧ s.Compatible s' := by
  have hh₂ := hC.1
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  have hm5 : 5 ≤ m := hm ▸ h5
  have hiff := exists_inducesCycleEdge_iff hN hBin hLevel hC (by omega) hO
  have htl := target_last hN hBin hLevel hh₂ hO
  obtain ⟨blk, hblk, hsurj⟩ := exists_blockIndex hN hh₂ hO
  have hL := mem_lowerUnion_iff hblk
  have hU := mem_upperUnion_iff hblk
  obtain ⟨x₀, h₀⟩ := exists_blk hsurj (l := 0) (by omega)
  obtain ⟨x₁, h₁⟩ := exists_blk hsurj (l := 1) (by omega)
  obtain ⟨x₂, h₂⟩ := exists_blk hsurj (l := m - 1) (by omega)
  -- `c` deletes the hybrid edge `t (m - 1)`, and `c'` the other one
  obtain ⟨c₀⟩ := nonempty_parentChoice hN
  obtain ⟨a, hat, hta⟩ := exists_ne_target_eq (e := t (-1)) (by rw [htl]; exact hh₂) hN
  have hcd : t (-1) ∈ N.deletedArcs (setChoice c₀ a) := mem_deletedArcs_setChoice hN c₀ hta.symm hat.symm
  have hc'd : t (-1) ∉ N.deletedArcs (setChoice c₀ (t (-1))) := notMem_deletedArcs_setChoice hN c₀ _
  have hagree : ∀ v : {v : V // v ≠ N.root}, v.val ≠ h → setChoice c₀ a v = setChoice c₀ (t (-1)) v :=
    fun v hv => by
      rw [setChoice_of_ne c₀ a v (by rw [hta, htl]; exact hv), setChoice_of_ne c₀ _ v (by rw [htl]; exact hv)]
  -- the splits `X_0 ∪ X_1 ∪ X_2 | X_3 ∪ ⋯ ∪ X_{m-1}` and `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_3 | X_2 ∪ X_1`
  have hL1 : (lowerUnion (fun l => cycleBlock N h (b l)) 2).Nonempty := ⟨x₀, (hL 2 x₀).2 (by omega)⟩
  have hL2 : (lowerUnion (fun l => cycleBlock N h (b l)) 2)ᶜ.Nonempty :=
    ⟨x₂, mem_compl.2 fun h' => by have := (hL 2 x₂).1 h'; omega⟩
  have hU1 : (upperUnion (fun l => cycleBlock N h (b l)) 2).Nonempty := ⟨x₀, (hU 2 x₀).2 (by omega)⟩
  have hU2 : (upperUnion (fun l => cycleBlock N h (b l)) 2)ᶜ.Nonempty :=
    ⟨x₁, mem_compl.2 fun h' => by have := (hU 2 x₁).1 h'; omega⟩
  obtain ⟨e₀, -, hI₀⟩ := (hiff (setChoice c₀ a) (mkSplit _ hL1 hL2)).2
    (Or.inl ⟨hcd, 2, by omega, by omega, mem_mkSplit _ _⟩)
  obtain ⟨e, he, hI⟩ := (hiff (setChoice c₀ (t (-1))) (mkSplit _ hU1 hU2)).2
    (Or.inr ⟨hc'd, 2, le_rfl, by omega, mem_mkSplit _ _⟩)
  obtain ⟨-, hem, het, heb, hes, hnc⟩ := id hI
  have heD : e ∉ N.deletedArcs (setChoice c₀ a) := notMem_deletedArcs_of_indegree hN _ het.le
  refine ⟨mkSplit _ hL1 hL2, mkSplit _ hU1 hU2, e, setChoice c₀ a, setChoice c₀ (t (-1)), t (-1), he,
    ⟨heD, hem, het, heb, ?_, hI₀.2.2.2.2.2⟩, hI, htl, hcd, hc'd, ?_⟩
  · -- the cluster of `e` when `c` deletes `t (m - 1)`: it differs from the one under `c'` at most by `X_0`
    have hv : N.graph.blobSetoid h (N.graph.target e) := (mem_blobArcs_iff.1 he).2
    have hvh : N.graph.target e ≠ h := fun hvh => by
      have := het
      rw [IsTreeArc, hvh] at this
      omega
    have hnot : ∀ c'' : N.ParentChoice, ¬ N.ReachesOff (N.deletedArcs c'') h (N.graph.target e) := by
      intro c'' hr
      obtain ⟨eh, hehs, hehu, hehb⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hh₂
      exact not_sameBlob_of_reaches_exit hN (v := h) hehb (by rw [hehs])
        (reaches_target_of_unique_out hehu hr.reaches hvh) hv
    have hH : ∀ c'' : N.ParentChoice, ∀ x, x ∈ N.displayedCluster c'' h ↔ (blk x).val = 0 := by
      intro c'' x
      rw [mem_displayedCluster_reticulation_iff hN hBin hLevel hh₂]
      have hb0 : x ∈ cycleBlock N h (b 0) ↔ IsAttachment N h x h := by
        rw [hO.base]
        simp [cycleBlock]
      constructor
      · intro hr
        have := (hblk x 0).1 (hb0.2 (Quartet.isAttachment_of_below hN hBin hLevel hh₂ hr))
        rw [this]
        rfl
      · intro hx
        by_contra hr
        exact Quartet.IsAttachment.ne_of_not_below hN hBin hLevel hh₂
          (hb0.1 ((hblk x 0).2 (Fin.ext hx))) hr rfl
    have hoff : ∀ x, (blk x).val ≠ 0 → (x ∈ N.displayedCluster (setChoice c₀ a) (N.graph.target e) ↔
        x ∈ N.displayedCluster (setChoice c₀ (t (-1))) (N.graph.target e)) := by
      intro x hx
      constructor
      · intro hxv
        exact mem_displayedCluster.2 (reachesOff_of_agree hagree (mem_displayedCluster.1 hxv)
          fun hr => hx ((hH _ x).1 (mem_displayedCluster.2 hr)))
      · intro hxv
        exact mem_displayedCluster.2 (reachesOff_of_agree (fun w hw => (hagree w hw).symm)
          (mem_displayedCluster.1 hxv) fun hr => hx ((hH _ x).1 (mem_displayedCluster.2 hr)))
    have hall : ∀ c'' : N.ParentChoice, (∃ x ∈ N.displayedCluster c'' (N.graph.target e), (blk x).val = 0) →
        ∀ x, (blk x).val = 0 → x ∈ N.displayedCluster c'' (N.graph.target e) := by
      rintro c'' ⟨y, hy, hy0⟩ x hx0
      rcases ReachesOff.comparable hN (mem_displayedCluster.1 hy) (mem_displayedCluster.1 ((hH c'' y).2 hy0))
        with hr | hr
      · exact displayedCluster_subset hr ((hH c'' x).2 hx0)
      · exact absurd hr (hnot c'')
    -- the cluster is not a side of `s'`: the splits that `c` induces on the cycle are of the form (eq:s1)
    have hnots' : N.displayedCluster (setChoice c₀ a) (N.graph.target e) ∉ (mkSplit _ hU1 hU2).val := by
      intro hcs
      have hnc' : ¬ IsCutEdgeOf N (setChoice c₀ a) (mkSplit _ hU1 hU2) := fun hcut =>
        hnc (isCutEdgeOf_of_mem_treeOfBlobs hN _ (mem_treeOfBlobs_of_isCutEdgeOf hN hBin hLevel hcut))
      rcases (hiff _ _).1 ⟨e, he, heD, hem, het, heb, hcs, hnc'⟩ with ⟨-, i, hi1, -, hLs⟩ | ⟨hnd, -⟩
      · exact not_lower_upper hblk hsurj (by omega) hi1 (by omega) hLs (mem_mkSplit _ _)
      · exact hnd hcd
    rcases (mem_val_iff (mem_mkSplit hU1 hU2)).1 hes with h' | h'
    · by_cases hZ : ∃ x ∈ N.displayedCluster (setChoice c₀ a) (N.graph.target e), (blk x).val = 0
      · refine absurd ?_ hnots'
        have hcl : N.displayedCluster (setChoice c₀ a) (N.graph.target e) =
            upperUnion (fun l => cycleBlock N h (b l)) 2 := by
          ext x
          by_cases hx : (blk x).val = 0
          · exact ⟨fun _ => (hU 2 x).2 (Or.inl hx), fun _ => hall _ hZ x hx⟩
          · rw [hoff x hx, h']
        rw [hcl]
        exact mem_mkSplit _ _
      · push Not at hZ
        have hcl : N.displayedCluster (setChoice c₀ a) (N.graph.target e) =
            (lowerUnion (fun l => cycleBlock N h (b l)) 2)ᶜ := by
          ext x
          by_cases hx : (blk x).val = 0
          · exact ⟨fun hxv => absurd hx (hZ x hxv), fun hxL => absurd ((hL 2 x).2 (by omega)) (mem_compl.1 hxL)⟩
          · rw [hoff x hx, h', hU, mem_compl, hL]
            omega
        rw [hcl]
        exact compl_mem_val (mem_mkSplit _ _)
    · by_cases hZ : ∃ x ∈ N.displayedCluster (setChoice c₀ a) (N.graph.target e), (blk x).val = 0
      · have hcl : N.displayedCluster (setChoice c₀ a) (N.graph.target e) =
            lowerUnion (fun l => cycleBlock N h (b l)) 2 := by
          ext x
          by_cases hx : (blk x).val = 0
          · exact ⟨fun _ => (hL 2 x).2 (by omega), fun _ => hall _ hZ x hx⟩
          · rw [hoff x hx, h', mem_compl, hU, hL]
            omega
        rw [hcl]
        exact mem_mkSplit _ _
      · push Not at hZ
        refine absurd ?_ hnots'
        have hcl : N.displayedCluster (setChoice c₀ a) (N.graph.target e) =
            (upperUnion (fun l => cycleBlock N h (b l)) 2)ᶜ := by
          ext x
          by_cases hx : (blk x).val = 0
          · exact ⟨fun hxv => absurd hx (hZ x hxv),
              fun hxU => absurd ((hU 2 x).2 (Or.inl hx)) (mem_compl.1 hxU)⟩
          · rw [hoff x hx, h']
        rw [hcl]
        exact compl_mem_val (mem_mkSplit _ _)
  · -- `X_3 ∪ ⋯ ∪ X_{m-1}` and `X_1 ∪ X_2` are disjoint
    refine ⟨_, compl_mem_val (mem_mkSplit _ _), _, compl_mem_val (mem_mkSplit _ _), disjoint_left.2 fun x hx hx' => ?_⟩
    rw [mem_compl, hL] at hx
    rw [mem_compl, hU] at hx'
    omega

/-- **Lemma 27** (`lem:cyclesplit`), corrected: two splits of `𝒮(N⁻)` are incompatible exactly when, for a cycle of size
`m ≥ 4` with its blocks `X_0, …, X_{m-1}` in order, one is `X_0 ∪ ⋯ ∪ X_i | X_{i+1} ∪ ⋯ ∪ X_{m-1}` and the other
`X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1} | X_j ∪ ⋯ ∪ X_1`, with `1 ≤ i < j ≤ m - 2`: cycle splits of one cycle on trees deleting
different hybrid edges, as the paper says, with the further condition `i < j`, which is what its proof's computation
(lines 1307-1310) needs. -/
theorem lemma27 (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {s s' : Split X}
    (hs : s ∈ minusSplits N) (hs' : s' ∈ minusSplits N) :
    ¬ s.Compatible s' ↔ ∃ h ∈ bigCycles N, ∃ (m : ℕ) (_ : NeZero m) (b : Fin m → V) (P : Fin m → List (E × V))
      (t : Fin m → E), minusCycleSize N h = m ∧ CycleOrder N h m b P t ∧ ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ m - 2 ∧
        ((lowerUnion (fun l => cycleBlock N h (b l)) i ∈ s.val ∧
            upperUnion (fun l => cycleBlock N h (b l)) j ∈ s'.val) ∨
          (upperUnion (fun l => cycleBlock N h (b l)) j ∈ s.val ∧
            lowerUnion (fun l => cycleBlock N h (b l)) i ∈ s'.val)) := by
  constructor
  · intro hinc
    obtain ⟨h, hC, e, e', c, c', he, he', hI, hI', -⟩ := lemma27_imp hN hBin hLevel hs hs' hinc
    have h4 : 4 ≤ minusCycleSize N h := by
      by_contra hlt
      exact not_inducesCycleEdge_of_small hN hBin hLevel hC (by omega) he c s hI
    obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
    refine ⟨h, mem_filter.2 ⟨mem_univ _, hC, h4⟩, m, inferInstance, b, P, t, hm, hO, ?_⟩
    obtain ⟨blk, hblk, -⟩ := exists_blockIndex hN hC.1 hO
    have hiff := exists_inducesCycleEdge_iff hN hBin hLevel hC (hm ▸ h4) hO
    rcases (hiff c s).1 ⟨e, he, hI⟩ with ⟨-, i, hi1, -, hL⟩ | ⟨-, j, -, hj2, hU⟩ <;>
      rcases (hiff c' s').1 ⟨e', he', hI'⟩ with ⟨-, i', hi1', -, hL'⟩ | ⟨-, j', -, hj2', hU'⟩
    · exact absurd (compatible_lower_lower hL hL') hinc
    · refine ⟨i, j', hi1, ?_, hj2', Or.inl ⟨hL, hU'⟩⟩
      by_contra hle
      exact hinc (compatible_lower_upper hblk (by omega) hL hU')
    · refine ⟨i', j, hi1', ?_, hj2, Or.inr ⟨hU, hL'⟩⟩
      by_contra hle
      exact hinc (compatible_symm (compatible_lower_upper hblk (by omega) hL' hU))
    · exact absurd (compatible_upper_upper hU hU') hinc
  · rintro ⟨h, hh, m, _, b, P, t, -, hO, i, j, hi, hij, hj, hsides⟩
    obtain ⟨blk, hblk, hsurj⟩ := exists_blockIndex hN (mem_filter.1 hh).2.1.1 hO
    rcases hsides with ⟨hL, hU⟩ | ⟨hU, hL⟩
    · exact not_compatible_lower_upper hblk hsurj hi hij hj hL hU
    · exact fun hc => not_compatible_lower_upper hblk hsurj hi hij hj hL hU (compatible_symm hc)

/-- **A cycle split is incompatible with a cycle split of another tree** (`cl:cycle-incompatible`, lines 1274-1276):
"The equivalences in Lemma 26 imply that a split from a cycle edge in some `T ∈ 𝒢` is incompatible with some split from
a cycle edge on some other tree in `𝒢`". A cycle split is no cut split (`isCycleSplit_iff_not_isCutSplit`), so it fails
(2) of Lemma 26, hence (3): some `s' ∈ 𝒮(N⁻)` is incompatible with it. Then `s'` fails (3), hence (2), so it is no cut
split, and it is a cycle split. The statement leaves out "on some other tree", which follows since the splits of one
tree are compatible (`compatible_of_isUnrootedTree`). -/
theorem exists_incompatible_of_isCycleSplit (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {s : Split X} (hs : IsCycleSplit N s) : ∃ s', IsCycleSplit N s' ∧ ¬ s.Compatible s' := by
  have hsm := mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inl hs)
  have hnc := (isCycleSplit_iff_not_isCutSplit hN hBin hLevel hsm).1 hs
  -- `s` is no cut split, so (2) of Lemma 26 fails for it, and so does (3)
  obtain ⟨s', hs', hinc⟩ : ∃ s' ∈ minusSplits N, ¬ s.Compatible s' := by
    by_contra h3
    push Not at h3
    obtain ⟨c⟩ := nonempty_parentChoice hN
    have h32 := (lemma26 hN hBin hLevel (s := s)).out 3 2
    exact hnc ⟨c, h32.1 h3 c⟩
  -- (3) of Lemma 26 fails for `s'`, so (2) does, and `s'` is no cut split
  refine ⟨s', (isCycleSplit_iff_not_isCutSplit hN hBin hLevel hs').2 fun ⟨c, hc⟩ => hinc ?_, hinc⟩
  have h2 : ∀ c' : N.ParentChoice, IsCutEdgeOf N c' s' := fun c' =>
    isCutEdgeOf_of_mem_treeOfBlobs hN c' (mem_treeOfBlobs_of_isCutEdgeOf hN hBin hLevel hc)
  have h23 := (lemma26 hN hBin hLevel (s := s')).out 2 3
  exact compatible_symm (h23.1 h2 s hsm)

end Nanuq
