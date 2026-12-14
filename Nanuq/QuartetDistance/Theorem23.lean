module

public import Nanuq.SplitSystems.GroveStructure
public import Nanuq.QuartetDistance.SplitWeights

/-!
# The network analog of Theorem 17: Lemma 21 and Theorem 23

* `isBinaryTree_of_mem_grove`: the trees of the grove are binary.
* `splitSupport_omegaMinus` (`cl:supp-omega`): the support of `ω_{N⁻}` is `𝒮(N⁻)`; `isMinusWeighting_omegaMinus`.
* `lemma21`: **Lemma 21**, `ρ_xy(Q_xyzw) = 2^{-k} ∑_{T ∈ 𝒢(N⁻)} ρ_xy(T_xyzw)`.
* `theorem23`: **Theorem 23**, `d_{ω_{N⁻}} = 2^k d_{Q,N⁻}`.
* `sourceDistance_of_tree` (`cl:dQ-tree`): on a tree, `d_{Q,N⁻}` is the distance of Theorem 17.

The lemmas prefixed `T23.` are steps of these proofs: `T23.treeRho_eq` (`ρ_xy(T_xyzw)` is `ρ_xy` of the quartet tree
that `T` displays on `x, y, z, w`), `T23.sum_quartetRho_eq` (the quartet trees on `T` counted by their sets of four
taxa), `T23.quartetRho_add` (two of the three quartet trees on four taxa separate two of them),
`T23.displays_of_splitOffAt` (an arc splitting off a quartet tree when the arcs left out by a parent choice are deleted
gives a split of its tree), `T23.mem_bigCycles` (the cycle of a `4₁`-cycle of four taxa has size at least `4` in `N⁻`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

/-- The trees of the grove of a binary network are binary. The paper prints no proof: it applies Theorem 17, for binary
trees, to the trees of the grove. The argument: the clusters of a parent choice form a hierarchy; a cluster `A` with at
least two taxa is the cluster of a lowest vertex `v` with that cluster, each taxon of `A` is below a kept child of `v`,
whose cluster is a proper part of `A`, so `v` has two kept children, and no third arc since the network is binary; their
clusters are disjoint, and their union is `A`. -/
theorem isBinaryTree_of_mem_grove {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {T : Finset (Finset X)} (hT : T ∈ grove N) : IsBinaryTree T := by
  obtain ⟨c, -, rfl⟩ := mem_image.1 hT
  obtain ⟨x₀, -⟩ := exists_reaches_leaf hN N.root
  have : Nonempty X := ⟨x₀⟩
  have hH := isHierarchy_displayedClusters hN c
  refine isBinaryTree_iff.2 ⟨_, ⟨hH, fun A hA hA2 => ?_⟩, rfl⟩
  obtain ⟨-, v₀, hv₀⟩ := mem_displayedClusters.1 hA
  -- a lowest vertex with the cluster `A`
  obtain ⟨v, hv, hmin⟩ := exists_sink hN (S := {u | N.displayedCluster c u = A}) ⟨v₀, hv₀⟩
  have hv : N.displayedCluster c v = A := hv
  -- every taxon of `A` is below a kept child of `v`
  have hchild : ∀ x ∈ A, ∃ f, f ∉ N.deletedArcs c ∧ N.graph.source f = v ∧
      x ∈ N.displayedCluster c (N.graph.target f) := by
    intro x hx
    rw [← hv, mem_displayedCluster] at hx
    have hne : v ≠ N.leaf x := by
      rintro rfl
      have hs : N.displayedCluster c (N.leaf x) ⊆ {x} := fun y hy =>
        mem_singleton.2 (eq_of_leaf_reachesOff_leaf hN (mem_displayedCluster.1 hy))
      have := card_le_card hs
      rw [hv, card_singleton] at this
      omega
    obtain ⟨f, hf, hfs, hr⟩ := hx.exists_first hne
    exact ⟨f, hf, hfs, mem_displayedCluster.2 hr⟩
  -- the cluster of a kept child is a proper part of `A`
  have hsub : ∀ f, f ∉ N.deletedArcs c → N.graph.source f = v →
      N.displayedCluster c (N.graph.target f) ⊂ A := by
    intro f hf hfs
    refine ssubset_of_subset_of_ne (fun x hx => ?_) fun he => hmin _ he (.single ⟨f, hfs, rfl⟩)
    rw [← hv]
    exact mem_displayedCluster.2 (hfs ▸ (mem_displayedCluster.1 hx).head_arc hf)
  -- two kept children
  obtain ⟨x, hx⟩ : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨f, hf, hfs, hxf⟩ := hchild x hx
  obtain ⟨y, hyA, hyf⟩ := exists_of_ssubset (hsub f hf hfs)
  obtain ⟨g, hg, hgs, hyg⟩ := hchild y hyA
  have hfg : f ≠ g := by
    rintro rfl
    exact hyf hyg
  -- and no third arc
  have hout : ∀ e, N.graph.source e = v → e = f ∨ e = g := by
    intro e he
    by_contra hne
    push Not at hne
    exact false_of_three_out_arcs hN hBin hne.1 hne.2 hfg he hfs hgs
  have hB : N.displayedCluster c (N.graph.target f) ∈ N.displayedClusters c :=
    mem_displayedClusters.2 ⟨ne_empty_of_mem hxf, _, rfl⟩
  have hC : N.displayedCluster c (N.graph.target g) ∈ N.displayedClusters c :=
    mem_displayedClusters.2 ⟨ne_empty_of_mem hyg, _, rfl⟩
  have hunion : N.displayedCluster c (N.graph.target f) ∪ N.displayedCluster c (N.graph.target g) = A := by
    refine subset_antisymm (union_subset (hsub f hf hfs).subset (hsub g hg hgs).subset) fun z hz => ?_
    obtain ⟨e, -, hes, hze⟩ := hchild z hz
    rcases hout e hes with rfl | rfl
    · exact mem_union_left _ hze
    · exact mem_union_right _ hze
  refine ⟨_, hB, _, hC, ?_, hunion⟩
  rcases hH.2.2.2 _ hB _ hC with h | h | h
  · exact absurd (hunion.symm.trans (union_eq_right.2 h)) (hsub g hg hgs).ne.symm
  · exact absurd (hunion.symm.trans (union_eq_left.2 h)) (hsub f hf hfs).ne.symm
  · exact h

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The quartet weights `w_T` are nonnegative. -/
theorem T23.treeQuartetWeight_nonneg [Fintype X] [DecidableEq X] (T : Finset (Finset X)) (s : Split X) :
    0 ≤ treeQuartetWeight T s := by
  unfold treeQuartetWeight
  split_ifs
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _
  · exact le_rfl

/-- **The support of `ω_{N⁻}`** (`cl:supp-omega`): "since `supp(w_T) = 𝒮(T)` for each `T`, `supp(ω_{N⁻}) = 𝒮(N⁻)`"
(line 1062), except on two taxa: there the single edge of a tree has no blocks and weight `0`. The weights `w_T` are
nonnegative, so their sum over the grove is nonzero exactly where one of them is. On fewer than two taxa there is no
split. -/
theorem splitSupport_omegaMinus {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : Fintype.card X ≠ 2) :
    splitSupport (omegaMinus N) = minusSplits N := by
  rcases lt_or_gt_of_ne hX with h2 | h3
  · -- no split
    ext s
    exfalso
    obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := s.property
    have hab : a ≠ b := by
      rintro rfl
      exact (mem_compl.1 hb) ha
    have : Nontrivial X := ⟨⟨a, b, hab⟩⟩
    have := Fintype.one_lt_card (α := X)
    omega
  · ext s
    rw [minusSplits, mem_biUnion]
    constructor
    · intro hs
      have hs' : ∑ T ∈ grove N, treeQuartetWeight T s ≠ 0 := (mem_filter.1 hs).2
      obtain ⟨T, hT, hne⟩ := exists_ne_zero_of_sum_ne_zero hs'
      refine ⟨T, hT, ?_⟩
      rw [← splitSupport_treeQuartetWeight (isBinaryTree_of_mem_grove hN hBin hLevel hT) h3]
      exact mem_filter.2 ⟨mem_univ _, hne⟩
    · rintro ⟨T, hT, hsT⟩
      rw [← splitSupport_treeQuartetWeight (isBinaryTree_of_mem_grove hN hBin hLevel hT) h3] at hsT
      have hpos : 0 < treeQuartetWeight T s :=
        lt_of_le_of_ne (T23.treeQuartetWeight_nonneg T s) (Ne.symm (mem_filter.1 hsT).2)
      exact mem_filter.2 ⟨mem_univ _, (sum_pos' (fun T _ => T23.treeQuartetWeight_nonneg T s) ⟨T, hT, hpos⟩).ne'⟩

/-- `ω_{N⁻}` is a weighted split system for `N⁻` (Definition 14), except on two taxa. -/
theorem isMinusWeighting_omegaMinus {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : Fintype.card X ≠ 2) : IsMinusWeighting N (omegaMinus N) :=
  ⟨fun s => sum_nonneg fun T _ => T23.treeQuartetWeight_nonneg T s, splitSupport_omegaMinus hN hBin hLevel hX⟩

/-! ### Lemma 21 -/

/-- `ρ_xy(T_xyzw)` on a tree `T` displaying the quartet tree `s` on the four taxa is `ρ_xy(s)`: an unrooted tree displays
at most one quartet tree on four taxa. -/
theorem T23.treeRho_eq {T : Finset (Finset X)} (hT : IsUnrootedTree T) {s : QuartetTree X} (hs : Displays T s)
    {q : Finset X} (hsq : s.taxa = q) (x y : X) : treeRho T q x y = quartetRho s x y := by
  unfold treeRho quartetRho
  by_cases hsep : Separated s x y
  · rw [ite_eq_left ⟨s, hsq, hs, hsep⟩, ite_eq_left hsep]
  · rw [ite_eq_right hsep, ite_eq_right]
    rintro ⟨s', hs'q, hs', hsep'⟩
    exact hsep (hT.displays_unique hs hs' (hsq.trans hs'q.symm) ▸ hsep')

/-- Of three distinct quartet trees on four taxa, exactly one has `x, y` as a cherry, so the average of `ρ_xy` over two
of them is `1/2` when the third separates `x, y`, and `1` otherwise. -/
theorem T23.quartetRho_add {q : Finset X} (hq : q.card = 4) {s₀ s₁ s₂ : QuartetTree X} (h₀ : s₀.taxa = q)
    (h₁ : s₁.taxa = q) (h₂ : s₂.taxa = q) (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) {x y : X} (hx : x ∈ q)
    (hy : y ∈ q) (hxy : x ≠ y) :
    (quartetRho s₁ x y + quartetRho s₂ x y) / 2 = if Separated s₀ x y then 1 / 2 else 1 := by
  have hsub : ({x, y} : Finset X) ⊆ q := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  -- the quartet tree with the cherry `x, y`
  obtain ⟨t, ht, htm⟩ : ∃ t : QuartetTree X, t.taxa = q ∧ ({x, y} : Finset X) ∈ t.val :=
    ⟨quartetOfCherry q {x, y} hq hsub (card_pair hxy), quartetOfCherry_taxa _ _ _ _ _, by simp⟩
  have hsep : ∀ s : QuartetTree X, s.taxa = q → (Separated s x y ↔ s ≠ t) := by
    intro s hs
    constructor
    · rintro ⟨-, -, hB⟩ rfl
      exact hB _ htm ⟨by simp, by simp⟩
    · intro hne
      refine ⟨hs ▸ hx, hs ▸ hy, fun B hB hxyB => hne ?_⟩
      have hBe : B = {x, y} := by
        symm
        refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [s.card_of_mem hB, card_pair hxy])
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxyB.1
        · exact hxyB.2
      exact QuartetTree.eq_of_taxa_eq_of_mem (hs.trans ht.symm) (hBe ▸ hB) htm
  -- it is one of the three
  have hall : t = s₀ ∨ t = s₁ ∨ t = s₂ := by
    have hsub3 : ({s₀, s₁, s₂} : Finset (QuartetTree X)) ⊆ treesOn q := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact mem_treesOn.2 h₀
      · exact mem_treesOn.2 h₁
      · exact mem_treesOn.2 h₂
    have hcard : ({s₀, s₁, s₂} : Finset (QuartetTree X)).card = 3 := by
      rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
    have heq := eq_of_subset_of_card_le hsub3 (by rw [card_treesOn hq, hcard])
    have hmem : t ∈ treesOn q := mem_treesOn.2 ht
    rw [← heq] at hmem
    simpa using hmem
  unfold quartetRho
  rw [if_congr (hsep s₀ h₀) rfl rfl, if_congr (hsep s₁ h₁) rfl rfl, if_congr (hsep s₂ h₂) rfl rfl]
  rcases hall with rfl | rfl | rfl
  · rw [ite_eq_left (Ne.symm h01), ite_eq_left (Ne.symm h02), ite_eq_right (not_not.2 rfl)]
    norm_num
  · rw [ite_eq_left h01, ite_eq_right (not_not.2 rfl), ite_eq_left h12.symm]
    norm_num
  · rw [ite_eq_left h02, ite_eq_right (not_not.2 rfl), ite_eq_left h12]
    norm_num

omit [Fintype E] in
/-- The tree of a parent choice displays the quartet tree that an arc splits off when the arcs left out by the choice are
deleted: the cluster of the target of the arc is a side of a split of the tree. -/
theorem T23.displays_of_splitOffAt {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (c : N.ParentChoice) {e : E}
    {s : QuartetTree X} (h : N.SplitOffAt (N.deletedArcs c) e s) : Displays (N.displayedSides c) s := by
  obtain ⟨P, hP, hdom, hnot⟩ := h
  have hD := isDeletion_deletedArcs hN c
  set A := N.displayedCluster c (N.graph.target e) with hA
  obtain ⟨a, ha⟩ : P.Nonempty := card_pos.1 (by rw [s.card_of_mem hP]; omega)
  have he : e ∉ N.deletedArcs c := ((hdom a (mem_coe.2 ha)).isBelowOff hN hD).1
  have hAq : A ∩ s.taxa = P := by
    ext x
    rw [mem_inter]
    constructor
    · rintro ⟨hxA, hxq⟩
      by_contra hxP
      exact hnot x (mem_coe.2 (mem_sdiff.2 ⟨hxq, hxP⟩)) ⟨he, mem_displayedCluster.1 hxA⟩
    · exact fun hx => ⟨mem_displayedCluster.2 ((hdom x (mem_coe.2 hx)).isBelowOff hN hD).2, s.subset_taxa hP hx⟩
  obtain ⟨y, hy⟩ : (s.taxa \ P).Nonempty :=
    card_pos.1 (by rw [s.card_of_mem (s.sdiff_mem hP)]; omega)
  have hAne : A ≠ ∅ := ne_empty_iff_nonempty.symm.1
    ⟨a, mem_displayedCluster.2 ((hdom a (mem_coe.2 ha)).isBelowOff hN hD).2⟩
  have hAu : A ≠ univ := fun hu =>
    hnot y (mem_coe.2 hy) ⟨he, mem_displayedCluster.1 (by rw [← hA, hu]; exact mem_univ y)⟩
  refine ⟨A, mem_unroot.2 (Or.inl ⟨mem_displayedClusters.2 ⟨hAne, _, rfl⟩, hAu⟩), ?_⟩
  rw [hAq]
  exact hP

/-- **The cycle of a `4₁`-cycle has size at least `4` in `N⁻`**: the four taxa of `q` are in four distinct blocks at the
cycle of `h`, so they attach at four distinct vertices of it (`Quartet.cycleSize_eq`). -/
theorem T23.mem_bigCycles {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {q : Finset X} {a : X} {h T : V} {k₁ k₂ : E} {pL pR : List E}
    (F : CycleFrame N q a h h T k₁ k₂ pL pR) : h ∈ bigCycles N := by
  have hQ : IsMinusCycle N h := by
    refine (Quartet.isQuartetCycle_iff hN hBin hLevel F.two_le).2 ⟨⟨a, mem_univ _, F.below⟩, ?_⟩
    obtain ⟨c, hc, hne⟩ := exists_mem_ne (by rw [F.card]; norm_num : 1 < #q) a
    exact ⟨c, mem_univ _, F.only c hc hne⟩
  refine mem_filter.2 ⟨mem_univ _, hQ, ?_⟩
  have hx' : ∀ z, ¬ N.graph.blobSetoid h (N.leaf z) := leaf_not_sameBlob hN .refl F.two_le
  have hex : ∀ z, ∃ b, IsAttachment N h z b := fun z => exists_isAttachment hN (hx' z)
  choose att hatt using hex
  unfold minusCycleSize
  rw [Quartet.cycleSize_eq hN hBin hLevel hQ]
  have hinj : Set.InjOn att (q : Set X) := fun x hx y hy hxy =>
    Quartet.frame_eq_of_attachment hN hBin hLevel F (mem_coe.1 hx) (mem_coe.1 hy) (hatt x) (hxy ▸ hatt y)
  have hsub : att '' (q : Set X) ⊆ {u | ∃ z ∈ (univ : Finset X), IsAttachment N h z u} := by
    rintro u ⟨z, -, rfl⟩
    exact ⟨z, mem_univ _, hatt z⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hinj.ncard_image, Set.ncard_coe_finset, F.card] at this
  exact this

/-- **Lemma 21** (`lem:quartetweight`): "For a unrooted level-1 network `N⁻`, with `k` cycles of size `≥ 4`, and distinct
`x, y, z, w ∈ X`, let `Q_xyzw` be the induced unrooted 4-taxon network on `x, y, z, w`. Then
`ρ_xy(Q_xyzw) = (1/2^k) ∑_{T ∈ 𝒢(N⁻)} ρ_xy(T_xyzw)`" (lines 1117-1129). `ρ_xy(Q_xyzw)` is Definition 20 as printed,
`Quartet.rhoOn`.

The paper splits on the value of `ρ_xy(Q_xyzw)`: `0`, `1/2` and `1` (lines 1121-1129), the case `1` covering both a
quartet tree separating `x, y` and a 4-cycle with `x, y` opposite. The proof groups these cases differently: it splits on
the shape of `Q̃_xyzw`, read through `networkClass` (`Quartet.rho_networkClass_eq`), since the two halves of the case `1`
rest on different facts, each shared with another case.

* `Q̃_xyzw` is a quartet tree (`ρ_xy = 0`, or `ρ_xy = 1` with `x, y` separated): it is a cut-edge split of the induced
  network, which every tree of the grove displays, so every `ρ_xy(T_xyzw)` is `ρ_xy(Q_xyzw)`.
* `Q̃_xyzw` is a 4-cycle (`ρ_xy = 1/2` with `x, y` adjacent, or `ρ_xy = 1` with `x, y` opposite): its hybrid edges are
  induced from the two arcs `k₁`, `k₂` into the reticulation of a cycle of `N⁻` of size at least `4`, and each is kept by
  `2^{k-1}` trees of the grove (`card_grove_keep`). The trees keeping `k₁` display one quartet tree on `x, y, z, w`,
  those keeping `k₂` another (the two sides of the cycle, as in `exists_two_displayed`), which the paper leaves
  implicit. With `x, y` adjacent one of these two quartet trees separates `x, y`; with `x, y` opposite both do
  (`T23.quartetRho_add`). -/
theorem lemma21 {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {x y z w : X} (hq : ({x, y, z, w} : Finset X).card = 4) :
    Quartet.rhoOn hN {x, y, z, w} x y =
      (1 / 2 ^ (bigCycles N).card) * ∑ T ∈ grove N, treeRho T {x, y, z, w} x y := by
  have hx : x ∈ ({x, y, z, w} : Finset X) := by simp
  have hy : y ∈ ({x, y, z, w} : Finset X) := by simp
  have hxy : x ≠ y := by
    rintro rfl
    have h3 : ({x, x, z, w} : Finset X).card ≤ 3 := by
      rw [insert_eq_of_mem (mem_insert_self _ _)]
      exact card_le_three
    omega
  generalize ({x, y, z, w} : Finset X) = q at hq hx hy ⊢
  have : Nonempty X := ⟨x⟩
  have hrho : Quartet.rhoOn hN q x y = rho (networkClass N q) x y := by
    rw [Quartet.rho_networkClass_eq hN hBin hLevel hq hx hy hxy, Quartet.rhoOn, dite_eq_left ⟨by omega, hx, hy⟩]
  rw [hrho]
  by_cases ht : IsTreelike N q
  · -- `Q̃_xyzw` is a quartet tree: a cut-edge split, displayed by every tree of the grove
    obtain ⟨s, hs, hcut⟩ := ht
    have hsq := mem_treesOn.1 hs
    have hcl : networkClass N q = .tree s := by
      rw [← hsq]
      exact networkClass_eq_tree hN hcut
    have hT : ∀ T ∈ grove N, treeRho T q x y = quartetRho s x y := by
      intro T hT
      obtain ⟨c, -, rfl⟩ := mem_image.1 hT
      exact T23.treeRho_eq (isUnrootedTree_displayedSides hN c) (displays_displayedSides_of_inducedCutSplit hN c hcut)
        hsq x y
    rw [hcl, sum_congr rfl hT, sum_const, card_grove hN hBin hLevel, nsmul_eq_mul]
    change quartetRho s x y = _
    push_cast
    field_simp
  · -- `Q̃_xyzw` is a 4-cycle, on a cycle of `N⁻` of size at least `4`
    obtain ⟨a, h, T₀, k₁, k₂, pL, pR, _, _, _, _, D, -, -⟩ := Quartet.exists_cycleData hN hBin hLevel hq ht
    have F := D.frame
    have C := F.cycle
    have hbig : h ∈ bigCycles N := T23.mem_bigCycles hN hBin hLevel F
    have ht₁₂ : N.graph.target k₁ = N.graph.target k₂ := C.target₁.trans C.target₂.symm
    -- the two sides of the cycle, and their quartet trees `s₁`, `s₂`
    obtain ⟨f, x₁, y₁, S⟩ := F.exists_isCycleSide hN hBin
    obtain ⟨f', x₂, y₂, S'⟩ := F.swap.exists_isCycleSide hN hBin
    have hquartet : ∀ {u v : X}, u ∈ q → v ∈ q → u ≠ v →
        ∃ s : QuartetTree X, s.taxa = q ∧ ({u, v} : Finset X) ∈ s.val := by
      intro u v hu hv huv
      have hsub : ({u, v} : Finset X) ⊆ q := by
        intro t ht'
        simp only [mem_insert, mem_singleton] at ht'
        rcases ht' with rfl | rfl
        · exact hu
        · exact hv
      exact ⟨quartetOfCherry q {u, v} hq hsub (card_pair huv), quartetOfCherry_taxa _ _ _ _ _, by simp⟩
    obtain ⟨s₁, hs₁, hC₁⟩ := hquartet S.mem₁ S.mem₂ S.ne
    obtain ⟨s₂, hs₂, hC₂⟩ := hquartet S'.mem₁ S'.mem₂ S'.ne
    have h12 : s₁ ≠ s₂ := F.side_ne hN hLevel S S' hs₁ hC₁ hC₂
    -- the trees with `k₂` deleted display `s₁`, those with `k₁` deleted display `s₂`
    have hd₁ : ∀ c : N.ParentChoice, k₂ ∈ N.deletedArcs c → Displays (N.displayedSides c) s₁ := fun c hc =>
      T23.displays_of_splitOffAt hN c (F.splitOffAt hN hBin hLevel S hs₁ hC₁ hc)
    have hd₂ : ∀ c : N.ParentChoice, k₁ ∈ N.deletedArcs c → Displays (N.displayedSides c) s₂ := fun c hc =>
      T23.displays_of_splitOffAt hN c (F.swap.splitOffAt hN hBin hLevel S' hs₂ hC₂ hc)
    have hg₁ : GroveDisplays N s₁ := by
      obtain ⟨D', hD', hun, hk⟩ := exists_deletion_keeping hN ht₁₂.symm C.ne.symm
      exact ⟨D', hD', hun, f, F.splitOffAt hN hBin hLevel S hs₁ hC₁ hk⟩
    have hg₂ : GroveDisplays N s₂ := by
      obtain ⟨D', hD', hun, hk⟩ := exists_deletion_keeping hN ht₁₂ C.ne
      exact ⟨D', hD', hun, f', F.swap.splitOffAt hN hBin hLevel S' hs₂ hC₂ hk⟩
    -- the class of `q` is the third quartet tree, which the grove does not display
    obtain ⟨s₀, hs₀, hng, -⟩ := exists_not_groveDisplays hN hBin hLevel hq ht
    have hs₀q := mem_treesOn.1 hs₀
    have hcl : networkClass N q = .cycle s₀ := by
      rw [← hs₀q]
      exact networkClass_eq_cycle hN hBin hLevel (hs₀q ▸ ht) hng
    have h01 : s₀ ≠ s₁ := fun he => hng (he ▸ hg₁)
    have h02 : s₀ ≠ s₂ := fun he => hng (he ▸ hg₂)
    -- a parent choice keeps exactly one of `k₁`, `k₂`
    have hkeep : ∀ c : N.ParentChoice, k₁ ∉ N.deletedArcs c ∨ k₂ ∉ N.deletedArcs c := by
      intro c
      have hhr : h ≠ N.root := reticulation_ne_root hN F.two_le
      rcases C.arcs (c ⟨h, hhr⟩).val (c ⟨h, hhr⟩).property with hc | hc
      · exact Or.inl (hc ▸ notMem_deletedArcs_choice c _)
      · exact Or.inr (hc ▸ notMem_deletedArcs_choice c _)
    have hdel₂ : ∀ c : N.ParentChoice, k₁ ∉ N.deletedArcs c → k₂ ∈ N.deletedArcs c := fun c h₁ => by
      by_contra h₂
      exact C.ne (eq_of_notMem_deletedArcs hN h₁ h₂ ht₁₂)
    have hdel₁ : ∀ c : N.ParentChoice, k₂ ∉ N.deletedArcs c → k₁ ∈ N.deletedArcs c := fun c h₂ => by
      by_contra h₁
      exact C.ne (eq_of_notMem_deletedArcs hN h₁ h₂ ht₁₂)
    -- the grove splits into the trees keeping `k₁` and those keeping `k₂`
    have hsplit : (grove N).filter (fun T => ¬ ∃ c : N.ParentChoice, T = N.displayedSides c ∧ k₁ ∉ N.deletedArcs c) =
        (grove N).filter (fun T => ∃ c : N.ParentChoice, T = N.displayedSides c ∧ k₂ ∉ N.deletedArcs c) := by
      refine filter_congr fun T hT => ⟨fun hn => ?_, fun ⟨c, hTc, hc⟩ => ?_⟩
      · obtain ⟨c, -, rfl⟩ := mem_image.1 hT
        rcases hkeep c with h₁ | h₂
        · exact absurd ⟨c, rfl, h₁⟩ hn
        · exact ⟨c, rfl, h₂⟩
      · rintro ⟨c', hTc', hc'⟩
        subst hTc
        exact h12 ((isUnrootedTree_displayedSides hN c).displays_unique (hTc' ▸ hd₁ c' (hdel₂ c' hc'))
          (hd₂ c (hdel₁ c hc)) (hs₁.trans hs₂.symm))
    have hT₁ : ∀ T ∈ (grove N).filter (fun T => ∃ c : N.ParentChoice, T = N.displayedSides c ∧
        k₁ ∉ N.deletedArcs c), treeRho T q x y = quartetRho s₁ x y := by
      intro T hT
      obtain ⟨-, c, rfl, hc⟩ := mem_filter.1 hT
      exact T23.treeRho_eq (isUnrootedTree_displayedSides hN c) (hd₁ c (hdel₂ c hc)) hs₁ x y
    have hT₂ : ∀ T ∈ (grove N).filter (fun T => ∃ c : N.ParentChoice, T = N.displayedSides c ∧
        k₂ ∉ N.deletedArcs c), treeRho T q x y = quartetRho s₂ x y := by
      intro T hT
      obtain ⟨-, c, rfl, hc⟩ := mem_filter.1 hT
      exact T23.treeRho_eq (isUnrootedTree_displayedSides hN c) (hd₂ c (hdel₁ c hc)) hs₂ x y
    rw [← sum_filter_add_sum_filter_not (grove N)
        (fun T => ∃ c : N.ParentChoice, T = N.displayedSides c ∧ k₁ ∉ N.deletedArcs c), hsplit,
      sum_congr rfl hT₁, sum_congr rfl hT₂, sum_const, sum_const,
      card_grove_keep hN hBin hLevel hbig C.target₁, card_grove_keep hN hBin hLevel hbig C.target₂, hcl,
      nsmul_eq_mul, nsmul_eq_mul]
    change (if Separated s₀ x y then 1 / 2 else 1 : ℝ) = _
    rw [← T23.quartetRho_add hq hs₀q hs₁ hs₂ h01 h02 h12 hx hy hxy]
    obtain ⟨m, hm⟩ : ∃ m, (bigCycles N).card = m + 1 :=
      ⟨(bigCycles N).card - 1, by have := card_pos.2 ⟨h, hbig⟩; omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp

/-! ### Theorem 23 -/

/-- The quartet trees that a tree displays, counted by their sets of four taxa: `∑_{q on T} ρ_xy(q)` is
`∑_{z,w ≠ x,y} ρ_xy(T_xyzw)`, an unrooted tree displaying at most one quartet tree on four taxa. -/
theorem T23.sum_quartetRho_eq {T : Finset (Finset X)} (hT : IsUnrootedTree T) (x y : X) :
    ∑ s ∈ univ.filter (fun s : QuartetTree X => Displays T s), quartetRho s x y =
      ∑ q ∈ univ.filter (fun q : Finset X => q.card = 4 ∧ x ∈ q ∧ y ∈ q), treeRho T q x y := by
  have hq : ∀ q : Finset X, treeRho T q x y =
      ∑ s ∈ univ.filter (fun s : QuartetTree X => Displays T s), if s.taxa = q then quartetRho s x y else 0 := by
    intro q
    by_cases h : ∃ s, Displays T s ∧ s.taxa = q
    · obtain ⟨s, hs, hsq⟩ := h
      rw [T23.treeRho_eq hT hs hsq, sum_eq_single_of_mem s (mem_filter.2 ⟨mem_univ _, hs⟩), ite_eq_left hsq]
      intro s' hs' hne
      rw [ite_eq_right]
      intro hs'q
      exact hne (hT.displays_unique (mem_filter.1 hs').2 hs (hs'q.trans hsq.symm))
    · rw [sum_eq_zero fun s hs => ite_eq_right fun hsq => h ⟨s, (mem_filter.1 hs).2, hsq⟩]
      unfold treeRho
      rw [ite_eq_right]
      rintro ⟨s, hsq, hs, -⟩
      exact h ⟨s, hs, hsq⟩
  rw [sum_congr rfl fun q _ => hq q, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold quartetRho
    rw [ite_eq_right]
    rintro ⟨hx, hy, -⟩
    exact h (mem_filter.2 ⟨mem_univ _, s.card_taxa, hx, hy⟩)

omit [Fintype X] in
/-- A set of four taxa containing `x ≠ y` is `{x, y, z, w}`. -/
theorem T23.exists_eq_insert {q : Finset X} (hq : q.card = 4) {x y : X} (hx : x ∈ q) (hy : y ∈ q)
    (hxy : x ≠ y) : ∃ z w, q = {x, y, z, w} := by
  have hy' : y ∈ q.erase x := mem_erase.2 ⟨Ne.symm hxy, hy⟩
  have h2 : ((q.erase x).erase y).card = 2 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, hq]
  obtain ⟨z, w, -, hzw⟩ := card_eq_two.1 h2
  refine ⟨z, w, ?_⟩
  rw [← hzw, insert_erase hy', insert_erase hx]

/-- `∑_{T ∈ 𝒢(N⁻)} ρ_xy(T_xyzw) = 2^k ρ_xy(Q_xyzw)`, Lemma 21 on a set of four taxa containing `x ≠ y`. -/
theorem T23.sum_treeRho_eq {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {q : Finset X} (hq : q.card = 4) {x y : X} (hx : x ∈ q) (hy : y ∈ q) (hxy : x ≠ y) :
    ∑ T ∈ grove N, treeRho T q x y = 2 ^ (bigCycles N).card * Quartet.rhoOn hN q x y := by
  obtain ⟨z, w, rfl⟩ := T23.exists_eq_insert hq hx hy hxy
  rw [lemma21 hN hBin hLevel hq]
  field_simp

/-- **Theorem 23** (`prop:splitquartet`): "Let `N⁻` be an unrooted level-1 network on `X`, with `k` cycles of size
`≥ 4`. Then `d_{ω_{N⁻}} = 2^k d_{Q,N⁻}`" (lines 1139-1155), with `d_{Q,N⁻}` the distance of Definition 22 as printed,
`Quartet.sourceDistance`. The proof is the paper's chain of equalities: Lemma 19, Theorem 17 on each tree of the grove
(binary by `isBinaryTree_of_mem_grove`), `|𝒢(N⁻)| = 2^k`, the quartet trees on `T` counted by their sets of four taxa,
the exchange of the two sums, and Lemma 21. At `x = y` both sides are `0`. -/
theorem theorem23 {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (x y : X) :
    splitDist (omegaMinus N) x y = 2 ^ (bigCycles N).card * Quartet.sourceDistance hN x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [splitDist_self, Quartet.sourceDistance, ite_eq_left rfl, mul_zero]
  have : Nonempty X := ⟨x⟩
  set n := (Fintype.card X : ℝ)
  set k := (bigCycles N).card
  calc splitDist (omegaMinus N) x y
      = ∑ T ∈ grove N, splitDist (treeQuartetWeight T) x y := lemma19 N x y
    _ = ∑ T ∈ grove N, (2 * ∑ s ∈ univ.filter (fun s : QuartetTree X => Displays T s), quartetRho s x y +
          2 * n - 4) :=
        sum_congr rfl fun T hT => theorem17 (isBinaryTree_of_mem_grove hN hBin hLevel hT) hxy
    _ = 2 * ∑ T ∈ grove N, ∑ s ∈ univ.filter (fun s : QuartetTree X => Displays T s), quartetRho s x y +
          2 ^ k * (2 * n - 4) := by
        have hc : ((grove N).card : ℝ) = 2 ^ k := by
          rw [card_grove hN hBin hLevel]
          push_cast
          rfl
        rw [sum_congr rfl fun T _ => add_sub_assoc _ _ _, sum_add_distrib, sum_const, nsmul_eq_mul, hc, ← mul_sum]
    _ = 2 * ∑ T ∈ grove N, ∑ q ∈ univ.filter (fun q : Finset X => q.card = 4 ∧ x ∈ q ∧ y ∈ q), treeRho T q x y +
          2 ^ k * (2 * n - 4) := by
        refine congrArg (fun t => 2 * t + 2 ^ k * (2 * n - 4)) (sum_congr rfl fun T hT => ?_)
        obtain ⟨H, hH, hu, -⟩ := isBinaryTree_of_mem_grove hN hBin hLevel hT
        exact T23.sum_quartetRho_eq ⟨H, hH, hu⟩ x y
    _ = 2 * ∑ q ∈ univ.filter (fun q : Finset X => q.card = 4 ∧ x ∈ q ∧ y ∈ q), ∑ T ∈ grove N, treeRho T q x y +
          2 ^ k * (2 * n - 4) := by
        rw [sum_comm]
    _ = 2 * ∑ q ∈ univ.filter (fun q : Finset X => q.card = 4 ∧ x ∈ q ∧ y ∈ q), 2 ^ k * Quartet.rhoOn hN q x y +
          2 ^ k * (2 * n - 4) := by
        congr 2
        refine sum_congr rfl fun q hq => ?_
        obtain ⟨-, hq4, hx, hy⟩ := mem_filter.1 hq
        exact T23.sum_treeRho_eq hN hBin hLevel hq4 hx hy hxy
    _ = 2 ^ k * Quartet.sourceDistance hN x y := by
        rw [Quartet.sourceDistance, ite_eq_right hxy, ← mul_sum]
        ring

/-- **On a tree, `d_{Q,N⁻}` is the distance of Theorem 17** (`cl:dQ-tree`): "if `N⁻ = T` is a tree, the definition of
`d_{Q,N⁻}(x,y)` agrees with equation (eq:treedis)" (line 1136): when `N⁻` has no cycle, its grove is the one tree `T`,
and `d_{Q,N⁻}(x,y) = 2 ∑_{q on T} ρ_xy(q) + 2n - 4` for `x ≠ y`. With no cycle, all parent choices give the same tree
(`displayedSides_eq_iff`), and Lemma 21 with `k = 0` gives `ρ_xy(Q_xyzw) = ρ_xy(T_xyzw)`. -/
theorem sourceDistance_of_tree {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hT : ∀ h, ¬ IsMinusCycle N h) (c : N.ParentChoice) {x y : X} (hxy : x ≠ y) :
    grove N = {N.displayedSides c} ∧
      Quartet.sourceDistance hN x y =
        2 * ∑ s ∈ univ.filter (fun s : QuartetTree X => Displays (N.displayedSides c) s), quartetRho s x y +
          2 * (Fintype.card X : ℝ) - 4 := by
  have hk : bigCycles N = ∅ := filter_eq_empty_iff.2 fun h _ hh => hT h hh.1
  have hgrove : grove N = {N.displayedSides c} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_image_of_mem _ (mem_univ c), fun T hT' => ?_⟩
    obtain ⟨c', -, rfl⟩ := mem_image.1 hT'
    refine (displayedSides_eq_iff hN hBin hLevel c' c).2 fun v hv => ?_
    rw [hk] at hv
    exact absurd hv (notMem_empty _)
  refine ⟨hgrove, ?_⟩
  have : Nonempty X := ⟨x⟩
  have hsum : ∑ q ∈ univ.filter (fun q : Finset X => q.card = 4 ∧ x ∈ q ∧ y ∈ q), Quartet.rhoOn hN q x y =
      ∑ q ∈ univ.filter (fun q : Finset X => q.card = 4 ∧ x ∈ q ∧ y ∈ q), treeRho (N.displayedSides c) q x y := by
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨-, hq4, hx, hy⟩ := mem_filter.1 hq
    have := T23.sum_treeRho_eq hN hBin hLevel hq4 hx hy hxy
    rw [hgrove, hk, sum_singleton, card_empty, pow_zero, one_mul] at this
    exact this.symm
  rw [Quartet.sourceDistance, ite_eq_right hxy, T23.sum_quartetRho_eq (isUnrootedTree_displayedSides hN c), hsum]

end Nanuq
