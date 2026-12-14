module

public import Nanuq.SplitSystems.GroveStructure.Order

/-!
# The splits of the trees of the grove

The facts that the paper reads off Figure 7 (lines 1460-1478): "follows straightforwardly from definitions, so a formal
proof is omitted". On a binary level-1 network, with `CycleEdge c e s` the edge of `T_c` that the cycle arc `e` gives,
with the split `s` that no cut edge has:

* `mem_splitsOf_displayedSides_iff`: the splits of `T_c` are the cut splits of `N⁻` and the splits of the arcs of its
  cycles of size at least `4` that `c` keeps. An arc entering a reticulation has the cut split of the arc below it, a
  bridge has a cut split, an arc above `LSA(X)` or on a cycle with all taxa below its reticulation has no split, and
  on a cycle of size at most `3` the clusters are single blocks or their complements.
* `exists_cycleEdge_iff`: on a cycle of size `m ≥ 4`, these splits are (eq:s1), `1 ≤ i ≤ m - 3`, or (eq:s2),
  `2 ≤ j ≤ m - 2`, as `c` deletes `t (m - 1)` or keeps it (`CycleOrder.displayedCluster_eq_lower`,
  `CycleOrder.displayedCluster_eq_upper`). Each side of these has two blocks, so they are not cut splits
  (`exists_attachment_of_cluster`).
* `displayedSides_eq_iff`: two parent choices give the same tree exactly when they keep the same arcs at the cycles of
  size at least `4`. When they differ at such a cycle, a split (eq:s1) of one tree is not a split of the other: it is
  no cut split, no split (eq:s2) of the cycle, and no split of another cycle, whose sides each lie in one block.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.GS

variable {V E X : Type*} {N : RootedNetwork V E X}

/-- The cycle of `N⁻` with reticulation `h` has size at least `4`. -/
def IsBig (N : RootedNetwork V E X) [Fintype X] (h : V) : Prop :=
  Quartet.IsQuartetCycle N univ h ∧ 4 ≤ Quartet.cycleSize N univ h

/-- The edge of `T_c` given by the arc `e` of a cycle, with the split `s`: `e` is kept, an arc of `N⁻` other than the
arcs into the reticulation, its cluster is a side of `s`, and `s` is not a cut split. -/
def CycleEdge (N : RootedNetwork V E X) [Fintype X] [DecidableEq X] (c : N.ParentChoice) (e : E) (s : Split X) :
    Prop :=
  e ∉ N.deletedArcs c ∧ Quartet.IsMinusArc N e ∧ N.IsTreeArc e ∧ ¬ N.graph.underlying.IsBridge e ∧
    N.displayedCluster c (N.graph.target e) ∈ s.val ∧ s ∉ splitsOf (treeOfBlobs N)

/-! ### Splits of a tree of the grove -/

section Basic

variable [Fintype V] [Fintype X] [DecidableEq X]

/-- **`s` is a split of `T_c` exactly when the cluster of some vertex is a side of `s`.** -/
theorem mem_splitsOf_displayedSides_iff_exists (c : N.ParentChoice) (s : Split X) :
    s ∈ splitsOf (N.displayedSides c) ↔ ∃ v, N.displayedCluster c v ∈ s.val := by
  rw [mem_splitsOf_iff]
  constructor
  · rintro ⟨A, hA, hAT⟩
    rcases (mem_unroot (G := N.displayedClusters c)).1 hAT with ⟨hAG, -⟩ | ⟨hAG, -⟩
    · obtain ⟨-, v, hv⟩ := mem_displayedClusters.1 hAG
      exact ⟨v, hv ▸ hA⟩
    · obtain ⟨-, v, hv⟩ := mem_displayedClusters.1 hAG
      exact ⟨v, hv ▸ Split.compl_mem hA⟩
  · rintro ⟨v, hv⟩
    obtain ⟨hne, hcne⟩ := nonempty_of_mem_split hv
    refine ⟨_, hv, (mem_unroot (G := N.displayedClusters c)).2
      (Or.inl ⟨mem_displayedClusters.2 ⟨hne.ne_empty, v, rfl⟩, ?_⟩)⟩
    intro hu
    rw [hu] at hcne
    simp at hcne

omit [Fintype V] [DecidableEq X] in
/-- The cluster of the root is the set of all taxa. -/
theorem displayedCluster_root (hN : N.IsPhylogenetic) (c : N.ParentChoice) : N.displayedCluster c N.root = univ := by
  ext x
  simp only [mem_univ, iff_true]
  exact mem_displayedCluster.2 ((isDeletion_deletedArcs hN c).root_reachesOff hN _)

/-- Two trees of the grove with the same splits are equal. -/
theorem displayedSides_eq_of_splitsOf (c c' : N.ParentChoice)
    (h : ∀ s : Split X, s ∈ splitsOf (N.displayedSides c) ↔ s ∈ splitsOf (N.displayedSides c')) :
    N.displayedSides c = N.displayedSides c' := by
  have key : ∀ {c c' : N.ParentChoice},
      (∀ s : Split X, s ∈ splitsOf (N.displayedSides c) → s ∈ splitsOf (N.displayedSides c')) →
      ∀ A, A ∈ N.displayedSides c → A ∈ N.displayedSides c' := by
    intro c c' h A hA
    have hne : A.Nonempty ∧ Aᶜ.Nonempty := by
      rcases (mem_unroot (G := N.displayedClusters c)).1 hA with ⟨hAG, hAu⟩ | ⟨hAG, hAu⟩
      · refine ⟨ne_empty_iff_nonempty.1 (mem_displayedClusters.1 hAG).1, ?_⟩
        by_contra hc
        rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hc
        exact hAu hc
      · refine ⟨?_, ne_empty_iff_nonempty.1 (mem_displayedClusters.1 hAG).1⟩
        by_contra hc
        rw [not_nonempty_iff_eq_empty] at hc
        rw [hc] at hAu
        exact hAu (by simp)
    let s : Split X := ⟨{A, Aᶜ}, A, hne.1, hne.2, rfl⟩
    obtain ⟨B, hB, hBT⟩ := mem_splitsOf_iff.1 (h s (mem_splitsOf_iff.2 ⟨A, by simp [s], hA⟩))
    simp only [s, mem_insert, mem_singleton] at hB
    rcases hB with rfl | hB
    · exact hBT
    · rw [hB] at hBT
      rcases (mem_unroot (G := N.displayedClusters c')).1 hBT with h₁ | h₁
      · exact (mem_unroot (G := N.displayedClusters c')).2 (Or.inr h₁)
      · rw [compl_compl] at h₁
        exact (mem_unroot (G := N.displayedClusters c')).2 (Or.inl h₁)
  ext A
  exact ⟨key (fun s => (h s).1) A, key (fun s => (h s).2) A⟩

end Basic

/-! ### Sides made of blocks -/

section Blocks

variable [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {h : V} {m : ℕ} [NeZero m] {b : Fin m → V}
  {P : Fin m → List (E × V)} {t : Fin m → E}

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] [NeZero m] in
/-- In a set of at most three indices, a property or its negation holds of at most one. -/
theorem subsingleton_or_of_le_three (hm : m ≤ 3) (φ : Fin m → Prop) :
    (∀ l l', φ l → φ l' → l = l') ∨ ∀ l l', ¬ φ l → ¬ φ l' → l = l' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨l₁, l₂, h₁, h₂, h₁₂⟩, ⟨l₃, l₄, h₃, h₄, h₃₄⟩⟩ := hcon
  have hv : ∀ {a a' : Fin m}, a ≠ a' → a.val ≠ a'.val := fun h' h'' => h' (Fin.ext h'')
  have a := hv h₁₂
  have b' := hv h₃₄
  have c₁ := hv (fun h' : l₁ = l₃ => h₃ (h' ▸ h₁))
  have c₂ := hv (fun h' : l₁ = l₄ => h₄ (h' ▸ h₁))
  have c₃ := hv (fun h' : l₂ = l₃ => h₃ (h' ▸ h₂))
  have c₄ := hv (fun h' : l₂ = l₄ => h₄ (h' ▸ h₂))
  have := l₁.isLt
  have := l₂.isLt
  have := l₃.isLt
  have := l₄.isLt
  omega


omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Some taxon attaches at each `b l`. -/
theorem _root_.Nanuq.CycleOrder.exists_attachment (hO : CycleOrder N h m b P t)
    (l : Fin m) : ∃ x, IsAttachment N h x (b l) :=
  (hO.attach (b l)).2 ⟨l, rfl⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A taxon attaches at one `b l` only. -/
theorem _root_.Nanuq.CycleOrder.eq_of_attachment (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hh₂ : 2 ≤ N.graph.indegree h) {x : X} {l l' : Fin m} (h₁ : IsAttachment N h x (b l))
    (h₂ : IsAttachment N h x (b l')) : l = l' :=
  hO.inj (Quartet.IsAttachment.eq_of_isAttachment (leaf_not_sameBlob hN .refl hh₂ x) h₁ h₂)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A taxon attached at `b l` is on the side of the indices `φ` exactly when `φ l`. -/
theorem _root_.Nanuq.CycleOrder.exists_iff_of_attachment (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hh₂ : 2 ≤ N.graph.indegree h) (φ : Fin m → Prop) {x : X} {l : Fin m} (hx : IsAttachment N h x (b l)) :
    (∃ l', φ l' ∧ IsAttachment N h x (b l')) ↔ φ l := by
  constructor
  · rintro ⟨l', hl', hx'⟩
    rwa [hO.eq_of_attachment hN hh₂ hx hx']
  · exact fun hl => ⟨l, hl, hx⟩

/-- **A side made of the blocks at one `b l` is a cut split**, and so is a side whose complement is. -/
theorem _root_.Nanuq.CycleOrder.mem_splitsOf_treeOfBlobs_of_side (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hBin : N.IsBinary) (hLevel : IsLevelOne N) (hh₂ : 2 ≤ N.graph.indegree h) (φ : Fin m → Prop) {s : Split X}
    {A : Finset X} (hA : ∀ x, x ∈ A ↔ ∃ l, φ l ∧ IsAttachment N h x (b l)) (hAs : A ∈ s.val)
    (hφ : (∀ l l', φ l → φ l' → l = l') ∨ ∀ l l', ¬ φ l → ¬ φ l' → l = l') :
    s ∈ splitsOf (treeOfBlobs N) := by
  -- a side equal to the taxa attached at `b l`
  have hblock : ∀ {B : Finset X} {l : Fin m}, B ∈ s.val → (∀ x, x ∈ B ↔ IsAttachment N h x (b l)) →
      s ∈ splitsOf (treeOfBlobs N) := by
    intro B l hB hBl
    obtain ⟨x, hx⟩ := hO.exists_attachment l
    have heq : B = univ.filter fun y => IsAttachment N h y (b l) := by
      ext y
      simp [hBl]
    obtain ⟨hne, hcne⟩ := nonempty_of_mem_split hB
    refine mem_splitsOf_iff.2 ⟨B, hB, ?_⟩
    simp only [treeOfBlobs, mem_filter, mem_univ, true_and]
    refine ⟨hne, hcne, ?_⟩
    rw [heq]
    exact hasCutSplit_attachments hN hBin hLevel hh₂ hx
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_of_mem_split hAs
  obtain ⟨l, hl, hxl⟩ := (hA x).1 hx
  have hyA : y ∉ A := mem_compl.1 hy
  obtain ⟨w, hw⟩ := exists_isAttachment hN (leaf_not_sameBlob hN .refl hh₂ y)
  obtain ⟨l', rfl⟩ := (hO.attach w).1 ⟨y, hw⟩
  have hl' : ¬ φ l' := fun h' => hyA ((hA y).2 ⟨l', h', hw⟩)
  rcases hφ with hφ | hφ
  · refine hblock hAs (l := l) fun z => ?_
    rw [hA z]
    exact ⟨fun ⟨l₀, h₀, hz⟩ => hφ l₀ l h₀ hl ▸ hz, fun hz => ⟨l, hl, hz⟩⟩
  · refine hblock (Split.compl_mem hAs) (l := l') fun z => ?_
    rw [mem_compl, hA z, ← exists_attachment_not_iff hO hN hh₂]
    exact ⟨fun ⟨l₀, h₀, hz⟩ => hφ l₀ l' h₀ hl' ▸ hz, fun hz => ⟨l', hl', hz⟩⟩

omit [Fintype V] [Fintype E] in
/-- **A split whose two sides each have two blocks is no split of a cluster off the cycle**, nor of the top of the
cycle (`exists_attachment_of_cluster`). -/
theorem _root_.Nanuq.CycleOrder.false_of_two_two (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hh₂ : 2 ≤ N.graph.indegree h) {T : V} (hT : N.graph.blobSetoid h T)
    (hTall : ∀ u, N.graph.blobSetoid h u → N.graph.Reaches T u) (φ : Fin m → Prop) {A : Finset X}
    (hA : ∀ x, x ∈ A ↔ ∃ l, φ l ∧ IsAttachment N h x (b l)) (h₁ : ∃ l₁ l₂, l₁ ≠ l₂ ∧ φ l₁ ∧ φ l₂)
    (h₂ : ∃ l₃ l₄, l₃ ≠ l₄ ∧ ¬ φ l₃ ∧ ¬ φ l₄) (c : N.ParentChoice) {v : V} (hv : ¬ N.graph.blobSetoid h v ∨ v = T)
    {s : Split X} (hAs : A ∈ s.val) (hvs : N.displayedCluster c v ∈ s.val) : False := by
  obtain ⟨l₁, l₂, h12, hφ₁, hφ₂⟩ := h₁
  obtain ⟨l₃, l₄, h34, hφ₃, hφ₄⟩ := h₂
  -- neither side lies in one block
  have hin : ∀ w, ¬ ∀ x ∈ A, IsAttachment N h x w := by
    intro w hall
    obtain ⟨x₁, hx₁⟩ := hO.exists_attachment l₁
    obtain ⟨x₂, hx₂⟩ := hO.exists_attachment l₂
    have e₁ := Quartet.IsAttachment.eq_of_isAttachment (leaf_not_sameBlob hN .refl hh₂ x₁) hx₁
      (hall x₁ ((hA x₁).2 ⟨l₁, hφ₁, hx₁⟩))
    have e₂ := Quartet.IsAttachment.eq_of_isAttachment (leaf_not_sameBlob hN .refl hh₂ x₂) hx₂
      (hall x₂ ((hA x₂).2 ⟨l₂, hφ₂, hx₂⟩))
    exact h12 (hO.inj (e₁.trans e₂.symm))
  have hout : ∀ w, ¬ ∀ x ∉ A, IsAttachment N h x w := by
    intro w hall
    obtain ⟨x₃, hx₃⟩ := hO.exists_attachment l₃
    obtain ⟨x₄, hx₄⟩ := hO.exists_attachment l₄
    have n₃ : x₃ ∉ A := fun h' => hφ₃ ((hO.exists_iff_of_attachment hN hh₂ φ hx₃).1 ((hA x₃).1 h'))
    have n₄ : x₄ ∉ A := fun h' => hφ₄ ((hO.exists_iff_of_attachment hN hh₂ φ hx₄).1 ((hA x₄).1 h'))
    have e₃ := Quartet.IsAttachment.eq_of_isAttachment (leaf_not_sameBlob hN .refl hh₂ x₃) hx₃ (hall x₃ n₃)
    have e₄ := Quartet.IsAttachment.eq_of_isAttachment (leaf_not_sameBlob hN .refl hh₂ x₄) hx₄ (hall x₄ n₄)
    exact h34 (hO.inj (e₃.trans e₄.symm))
  obtain ⟨w, hw⟩ := exists_attachment_of_cluster hN hh₂ hT hTall c hv
  rcases (mem_split_iff hAs).1 hvs with hcl | hcl <;> rw [hcl] at hw
  · rcases hw with hw | hw
    · exact hin w hw
    · exact hout w hw
  · rcases hw with hw | hw
    · exact hout w fun x hx => hw x (mem_compl.2 hx)
    · exact hin w fun x hx => hw x (fun h' => mem_compl.1 h' hx)


end Blocks

/-! ### The splits of a tree of the grove -/

section Main

variable [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- The taxa of `X_0 ∪ ⋯ ∪ X_j`. -/
theorem mem_lowerSide {h : V} {m : ℕ} {b : Fin m → V} {j : ℕ} {x : X} :
    x ∈ lowerSide N h b j ↔ ∃ l : Fin m, l.val ≤ j ∧ IsAttachment N h x (b l) := by
  simp [lowerSide]

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- The taxa of `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}`. -/
theorem mem_upperSide {h : V} {m : ℕ} {b : Fin m → V} {j : ℕ} {x : X} :
    x ∈ upperSide N h b j ↔ ∃ l : Fin m, (l.val = 0 ∨ j < l.val) ∧ IsAttachment N h x (b l) := by
  simp [upperSide]

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- The cluster of a reticulation is the cluster of the arc below it. -/
theorem mem_displayedCluster_reticulation (hN : N.IsPhylogenetic) (c : N.ParentChoice) {h : V} {eh : E}
    (hehs : N.graph.source eh = h) (hehu : ∀ g, N.graph.source g = h → g = eh) (hehb : N.graph.underlying.IsBridge eh)
    (x : X) : x ∈ N.displayedCluster c h ↔ x ∈ N.displayedCluster c (N.graph.target eh) := by
  rw [mem_displayedCluster, mem_displayedCluster]
  have hk := notMem_deletedArcs_of_indegree hN c (indegree_target_le_one_of_isBridge hN hehb)
  constructor
  · intro hx
    have hne : h ≠ N.leaf x := by
      intro he
      have h0 : N.graph.outdegree h = 0 := (hN.leaves h).2 ⟨x, he.symm⟩
      have := hN.finite_arcs
      rw [DirectedMultigraph.outdegree, Set.ncard_eq_zero] at h0
      have hm : eh ∈ {e | N.graph.source e = h} := hehs
      rw [h0] at hm
      exact hm
    obtain ⟨f, -, hfs, hf⟩ := hx.exists_first hne
    rwa [← hehu f hfs]
  · intro hx
    rw [← hehs]
    exact hx.head_arc hk

omit [DecidableEq X] in
/-- On a cycle with every taxon below its reticulation, a vertex of the cycle has no taxon or all taxa in its
cluster: a kept path to a taxon goes through the arc below the reticulation. -/
theorem mem_displayedCluster_of_forall_below (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    {h u : V} (hh₂ : 2 ≤ N.graph.indegree h) (hu : N.graph.blobSetoid h u)
    (hall : ∀ x, N.graph.Reaches h (N.leaf x)) (c : N.ParentChoice) {x : X} (hx : x ∈ N.displayedCluster c u)
    (y : X) : y ∈ N.displayedCluster c u := by
  obtain ⟨eh, hehs, hehu, hehb⟩ := Nanuq.exists_child_arc hN hBin hLevel (v := h) .refl hh₂
  have hleaf : ∀ z : X, N.leaf z ≠ h := fun z he => by
    have := hN.leaf_indegree z
    rw [he] at this
    omega
  have hbelow : ∀ z : X, N.graph.Reaches (N.graph.target eh) (N.leaf z) := fun z =>
    Nanuq.reaches_target_of_unique_out hehu (hall z) (hleaf z)
  have hnot : ¬ N.graph.Reaches (N.graph.target eh) u := fun hr =>
    not_sameBlob_of_reaches_exit hN hehb (show N.graph.blobSetoid h (N.graph.source eh) by rw [hehs]) hr hu
  have hpath := Nanuq.CycleFrame.reachesOff_source_of_dominated hN
    (Nanuq.not_avoidingReach_of_isBridge hN hehb (hbelow x)) hnot (mem_displayedCluster.1 hx)
  have hk := notMem_deletedArcs_of_indegree hN c (indegree_target_le_one_of_isBridge hN hehb)
  have hy := (displayedCluster_target_of_isBridge hN c hehb).symm ▸ (mem_filter.2 ⟨mem_univ y, hbelow y⟩)
  exact mem_displayedCluster.2 (hpath.trans ((mem_displayedCluster.1 hy).head_arc hk))

/-- **The splits of a tree of the grove**: the cut splits of `N⁻`, and the splits of the cycle arcs of the cycles of
size at least `4` that `c` keeps. A split of `T_c` is the split of the cluster of the target of a kept arc `e`. If `e`
is a bridge, its split is a cut split, or it has no split, being above `LSA(X)`. If `e` enters a reticulation, its
cluster is that of the bridge below. Otherwise `e` is an arc of a cycle, which has a taxon not below its reticulation,
or else `e` has no split; and a cycle of size at most `3` has as clusters single blocks or their complements, which
are cut splits. -/
theorem mem_splitsOf_displayedSides_iff (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (c : N.ParentChoice) (s : Split X) :
    s ∈ splitsOf (N.displayedSides c) ↔
      s ∈ splitsOf (treeOfBlobs N) ∨ ∃ h, IsBig N h ∧ ∃ e ∈ N.graph.blobArcs h, CycleEdge N c e s := by
  constructor
  · intro hs
    obtain ⟨v, hv⟩ := (mem_splitsOf_displayedSides_iff_exists c s).1 hs
    by_cases hcut : s ∈ splitsOf (treeOfBlobs N)
    · exact Or.inl hcut
    right
    obtain ⟨x, y, hx, hy⟩ := exists_mem_notMem_of_mem_split hv
    have hvr : v ≠ N.root := by
      rintro rfl
      rw [displayedCluster_root hN c] at hy
      exact hy (mem_univ _)
    set e := (c ⟨v, hvr⟩).val with hedef
    have het : N.graph.target e = v := (c ⟨v, hvr⟩).property
    have he : e ∉ N.deletedArcs c := notMem_deletedArcs_choice c _
    rw [← het] at hx hy hv
    have hcutE : ∀ {f : E}, N.graph.underlying.IsBridge f → Quartet.IsMinusArc N f →
        N.displayedCluster c (N.graph.target f) ∈ s.val → False := fun hfb hfm hfs =>
      hcut ((mem_splitsOf_treeOfBlobs_iff hN c s).2
        ⟨_, notMem_deletedArcs_of_indegree hN c (indegree_target_le_one_of_isBridge hN hfb), hfm, hfb, hfs⟩)
    by_cases hb : N.graph.underlying.IsBridge e
    · exact (hcutE hb (isMinusArc_of_mem_of_notMem hN c (indegree_target_le_one_of_isBridge hN hb) hx hy)
        hv).elim
    rcases exists_reticulation_or_forall_isBridge hN (N.graph.source e) with ⟨h, hsh, hh₂⟩ | hall
    swap
    · exact (hb (hall e (Or.inl rfl))).elim
    have heb : e ∈ N.graph.blobArcs h := ⟨hb, sameBlob_symm hsh⟩
    obtain ⟨-, het'⟩ := mem_blobArcs_iff.1 heb
    obtain ⟨eh, hehs, hehu, hehb⟩ := Nanuq.exists_child_arc hN hBin hLevel (v := h) .refl hh₂
    by_cases hth : N.graph.target e = h
    · exfalso
      have hcl := mem_displayedCluster_reticulation hN c hehs hehu hehb
      rw [← hth] at hcl
      have hv' : N.displayedCluster c (N.graph.target eh) ∈ s.val := by
        convert hv using 1
        ext z
        exact (hcl z).symm
      exact hcutE hehb (isMinusArc_of_mem_of_notMem hN c (indegree_target_le_one_of_isBridge hN hehb)
        ((hcl x).1 hx) (fun h' => hy ((hcl y).2 h'))) hv'
    have hin : N.graph.indegree (N.graph.target e) ≤ 1 := by
      by_contra hc
      exact hth (reticulation_unique hN hLevel het' (by omega) .refl hh₂)
    have htree : N.IsTreeArc e :=
      le_antisymm hin (hN.nonroot_indegree _ (PhyloNetwork.Level1.target_ne_root hN e))
    have hminus := isMinusArc_of_mem_of_notMem hN c hin hx hy
    have hQC : Quartet.IsQuartetCycle N univ h := by
      rw [Quartet.isQuartetCycle_iff hN hBin hLevel hh₂]
      refine ⟨?_, ?_⟩
      · obtain ⟨a, ha⟩ := exists_leaf_below hN h
        exact ⟨a, mem_univ _, ha⟩
      · by_contra hno
        push Not at hno
        exact hy (mem_displayedCluster_of_forall_below hN hBin hLevel hh₂ het' (fun z => hno z (mem_univ _))
          c hx y)
    refine ⟨h, ⟨hQC, ?_⟩, e, heb, he, hminus, htree, hb, hv, hcut⟩
    by_contra h4
    obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hQC
    obtain ⟨i, hi⟩ := hO.cover e heb
    have hm3 : m ≤ 3 := by omega
    apply hcut
    by_cases hd : t (-1) ∈ N.deletedArcs c
    · have hA : lowerSide N h b i.val ∈ s.val := by
        rcases hO.displayedCluster_eq_lower hN hBin hLevel hh₂ c heb htree hi hd with h' | h' <;> rw [h'] at hv
        · exact hv
        · rw [← compl_compl (lowerSide N h b i.val)]
          exact Split.compl_mem hv
      exact hO.mem_splitsOf_treeOfBlobs_of_side hN hBin hLevel hh₂ (fun l => l.val ≤ i.val)
        (fun _ => mem_lowerSide) hA (subsingleton_or_of_le_three hm3 _)
    · have hA : upperSide N h b i.val ∈ s.val := by
        rcases hO.displayedCluster_eq_upper hN hBin hLevel hh₂ c heb htree hi hd with h' | h' <;> rw [h'] at hv
        · exact hv
        · rw [← compl_compl (upperSide N h b i.val)]
          exact Split.compl_mem hv
      exact hO.mem_splitsOf_treeOfBlobs_of_side hN hBin hLevel hh₂ (fun l => l.val = 0 ∨ i.val < l.val)
        (fun _ => mem_upperSide) hA (subsingleton_or_of_le_three hm3 _)
  · rintro (hs | ⟨h, -, e, -, hce⟩)
    · obtain ⟨A, hA, hAT⟩ := mem_splitsOf_iff.1 hs
      have : Nonempty X := by
        obtain ⟨⟨x, -⟩, -⟩ := nonempty_of_mem_split hA
        exact ⟨x⟩
      exact mem_splitsOf_iff.2 ⟨A, hA, treeOfBlobs_subset_displayedSides hN c hAT⟩
    · exact (mem_splitsOf_displayedSides_iff_exists c s).2 ⟨_, hce.2.2.2.2.1⟩

omit [Fintype V] [Fintype E] in
/-- **A split whose two sides each have two blocks of a cycle is not a cut split.** A cut edge off the cycle has its
cluster in one block or its complement in one block, and so has the cut edge entering the top of the cycle
(`CycleOrder.false_of_two_two`). -/
theorem _root_.Nanuq.CycleOrder.notMem_splitsOf_treeOfBlobs {h : V} {m : ℕ} [NeZero m] {b : Fin m → V}
    {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hh₂ : 2 ≤ N.graph.indegree h) (c : N.ParentChoice) (φ : Fin m → Prop) {A : Finset X}
    (hA : ∀ x, x ∈ A ↔ ∃ l, φ l ∧ IsAttachment N h x (b l)) (h₁ : ∃ l₁ l₂, l₁ ≠ l₂ ∧ φ l₁ ∧ φ l₂)
    (h₂ : ∃ l₃ l₄, l₃ ≠ l₄ ∧ ¬ φ l₃ ∧ ¬ φ l₄) {s : Split X} (hAs : A ∈ s.val) :
    s ∉ splitsOf (treeOfBlobs N) := by
  intro hs
  obtain ⟨e', -, -, he'b, he's⟩ := (mem_splitsOf_treeOfBlobs_iff hN c s).1 hs
  by_cases hin : N.graph.blobSetoid h (N.graph.target e')
  · exact hO.false_of_two_two hN hh₂ hin (fun u hu => reaches_of_sameBlob hN he'b (sameBlob_trans (sameBlob_symm hin) hu))
      φ hA h₁ h₂ c (Or.inr rfl) hAs he's
  · obtain ⟨T, hT, hTall⟩ := exists_top hN h
    exact hO.false_of_two_two hN hh₂ hT hTall φ hA h₁ h₂ c (Or.inl hin) hAs he's

omit [Fintype X] [DecidableEq X] in
/-- The arc `t i` of a segment from `b i`, `i ≠ 0`, to `b (i + 1)`, `i + 1 < m`, does not enter `h`. -/
theorem _root_.Nanuq.CycleOrder.isTreeArc_t {h : V} {m : ℕ} [NeZero m] {b : Fin m → V} {P : Fin m → List (E × V)}
    {t : Fin m → E} (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (hh₂ : 2 ≤ N.graph.indegree h) {i : Fin m} (hi0 : i.val ≠ 0) (hi1 : i.val + 1 < m) : N.IsTreeArc (t i) := by
  have hb : ∀ {j : Fin m}, b j = h → j.val = 0 := fun hj => by
    rw [← hO.base] at hj
    rw [hO.inj hj]
    simp
  have hsucc : (i + 1).val = i.val + 1 := by
    rcases Fin.add_one_cases i with ⟨-, h'⟩ | ⟨h', -⟩
    · exact h'
    · omega
  have hth : N.graph.target (t i) ≠ h := by
    intro hth
    have hend : ∀ {a a' : V}, N.Joins (t i) a a' → a = h ∨ a' = h := by
      rintro a a' (⟨-, h₂⟩ | ⟨-, h₂⟩)
      · exact Or.inr (h₂.symm.trans hth)
      · exact Or.inl (h₂.symm.trans hth)
    rcases hO.segment hN hBin hLevel hh₂ i with ⟨-, hj⟩ | ⟨g, z, hP, -, hj⟩
    · rcases hend hj with h' | h'
      · exact hi0 (hb h')
      · have := hb h'
        omega
    · rcases hend hj with h' | h'
      · exact hO.ne_of_mem i 0 z (by rw [hP]; simp) (h'.trans hO.base.symm)
      · have := hb h'
        omega
  have hbt := (mem_blobArcs_iff.1 (hO.arc_last i)).2
  have hin : N.graph.indegree (N.graph.target (t i)) ≤ 1 := by
    by_contra hc
    exact hth (reticulation_unique hN hLevel hbt (by omega) .refl hh₂)
  exact le_antisymm hin (hN.nonroot_indegree _ (PhyloNetwork.Level1.target_ne_root hN _))

/-- **The cycle edges induced on a cycle of size `m ≥ 4`**: the splits (eq:s1), `1 ≤ i ≤ m - 3`, when `c` deletes
`t (m - 1)`, and the splits (eq:s2), `2 ≤ j ≤ m - 2`, otherwise. The arc between `b i` and `b (i + 1)` has the split
of `X_0 ∪ ⋯ ∪ X_i`, or of `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{i+1}` (`CycleOrder.displayedCluster_eq_lower`,
`CycleOrder.displayedCluster_eq_upper`). At the ends of the range the split has a single block on one side, a cut
split, or none; inside it each side has two blocks, so it is no cut split. -/
theorem exists_cycleEdge_iff (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N) {h : V}
    (hC : Quartet.IsQuartetCycle N univ h) {m : ℕ} [NeZero m] (h4 : 4 ≤ m) {b : Fin m → V}
    {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t) (c : N.ParentChoice) (s : Split X) :
    (∃ e ∈ N.graph.blobArcs h, CycleEdge N c e s) ↔
      (t (-1) ∈ N.deletedArcs c ∧ ∃ i, 1 ≤ i ∧ i ≤ m - 3 ∧ lowerSide N h b i ∈ s.val) ∨
        (t (-1) ∉ N.deletedArcs c ∧ ∃ j, 2 ≤ j ∧ j ≤ m - 2 ∧ upperSide N h b j ∈ s.val) := by
  have hh₂ := hC.1
  have hval : ∀ {l l' : Fin m}, l.val = l'.val → l = l' := fun h' => Fin.ext h'
  constructor
  · rintro ⟨e, heb, he, -, htree, -, hcl, hcut⟩
    obtain ⟨i, hi⟩ := hO.cover e heb
    have hilt := i.isLt
    by_cases hd : t (-1) ∈ N.deletedArcs c
    · have hA : lowerSide N h b i.val ∈ s.val := by
        rcases hO.displayedCluster_eq_lower hN hBin hLevel hh₂ c heb htree hi hd with h' | h' <;> rw [h'] at hcl
        · exact hcl
        · rw [← compl_compl (lowerSide N h b i.val)]
          exact Split.compl_mem hcl
      have hside := fun hφ => hcut (hO.mem_splitsOf_treeOfBlobs_of_side hN hBin hLevel hh₂
        (fun l => l.val ≤ i.val) (fun _ => mem_lowerSide) hA hφ)
      refine Or.inl ⟨hd, i.val, ?_, ?_, hA⟩
      · by_contra hlt
        exact hside (Or.inl fun l l' hl hl' => hval (by omega))
      · by_contra hlt
        exact hside (Or.inr fun l l' hl hl' => hval (by
          simp only [not_le] at hl hl'
          have := l.isLt
          have := l'.isLt
          omega))
    · have hA : upperSide N h b i.val ∈ s.val := by
        rcases hO.displayedCluster_eq_upper hN hBin hLevel hh₂ c heb htree hi hd with h' | h' <;> rw [h'] at hcl
        · exact hcl
        · rw [← compl_compl (upperSide N h b i.val)]
          exact Split.compl_mem hcl
      have hside := fun hφ => hcut (hO.mem_splitsOf_treeOfBlobs_of_side hN hBin hLevel hh₂
        (fun l => l.val = 0 ∨ i.val < l.val) (fun _ => mem_upperSide) hA hφ)
      refine Or.inr ⟨hd, i.val, ?_, ?_, hA⟩
      · by_contra hlt
        exact hside (Or.inr fun l l' hl hl' => hval (by simp only [not_or, not_lt] at hl hl'; omega))
      · by_contra hlt
        exact hside (Or.inl fun l l' hl hl' => hval (by
          have := l.isLt
          have := l'.isLt
          omega))
  · have hcycle : ∀ (i : Fin m) (φ : Fin m → Prop) {A : Finset X}, i.val ≠ 0 → i.val + 1 < m →
        (∀ x, x ∈ A ↔ ∃ l, φ l ∧ IsAttachment N h x (b l)) → A ∈ s.val →
        (N.displayedCluster c (N.graph.target (t i)) = A ∨ N.displayedCluster c (N.graph.target (t i)) = Aᶜ) →
        (∃ l₁ l₂, l₁ ≠ l₂ ∧ φ l₁ ∧ φ l₂) → (∃ l₃ l₄, l₃ ≠ l₄ ∧ ¬ φ l₃ ∧ ¬ φ l₄) →
        ∃ e ∈ N.graph.blobArcs h, CycleEdge N c e s := by
      intro i φ A hi0 hi1 hA hAs hcl h₁ h₂
      have htree := hO.isTreeArc_t hN hBin hLevel hh₂ hi0 hi1
      have hcls : N.displayedCluster c (N.graph.target (t i)) ∈ s.val := by
        rcases hcl with h' | h' <;> rw [h']
        · exact hAs
        · exact Split.compl_mem hAs
      obtain ⟨x, y, hx, hy⟩ := exists_mem_notMem_of_mem_split hcls
      exact ⟨t i, hO.arc_last i, notMem_deletedArcs_of_indegree hN c htree.le,
        isMinusArc_of_mem_of_notMem hN c htree.le hx hy, htree, (hO.arc_last i).1, hcls,
        hO.notMem_splitsOf_treeOfBlobs hN hh₂ c φ hA h₁ h₂ hAs⟩
    rintro (⟨hd, i, hi1, hi3, hA⟩ | ⟨hd, j, hj2, hj2', hA⟩)
    · let ii : Fin m := ⟨i, by omega⟩
      refine hcycle ii (fun l => l.val ≤ i) (A := lowerSide N h b i) (by simp [ii]; omega) (by simp [ii]; omega)
        (fun _ => mem_lowerSide) hA (hO.displayedCluster_eq_lower hN hBin hLevel hh₂ c (hO.arc_last ii)
          (hO.isTreeArc_t hN hBin hLevel hh₂ (by simp [ii]; omega) (by simp [ii]; omega)) (Or.inl rfl) hd)
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], by simp, by simp; omega⟩
        ⟨⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩, by simp [Fin.ext_iff]; omega, by simp; omega, by simp; omega⟩
    · let jj : Fin m := ⟨j, by omega⟩
      refine hcycle jj (fun l => l.val = 0 ∨ j < l.val) (A := upperSide N h b j) (by simp [jj]; omega)
        (by simp [jj]; omega) (fun _ => mem_upperSide) hA
        (hO.displayedCluster_eq_upper hN hBin hLevel hh₂ c (hO.arc_last jj)
          (hO.isTreeArc_t hN hBin hLevel hh₂ (by simp [jj]; omega) (by simp [jj]; omega)) (Or.inl rfl) hd)
        ⟨⟨0, by omega⟩, ⟨m - 1, by omega⟩, by simp [Fin.ext_iff]; omega, by simp, by simp; omega⟩
        ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp; omega, by simp; omega⟩

end Main

/-! ### The trees of two parent choices -/

section Choices

variable [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- An arc into a vertex is deleted by `c` exactly when `c` keeps another arc there. -/
theorem mem_deletedArcs_iff {c : N.ParentChoice} {v : {v : V // v ≠ N.root}} {f : E}
    (hf : N.graph.target f = v.val) : f ∈ N.deletedArcs c ↔ (c v).val ≠ f := by
  constructor
  · intro hd
    have := hd (hf ▸ v.2)
    have hv : (⟨N.graph.target f, hf ▸ v.2⟩ : {v : V // v ≠ N.root}) = v := Subtype.ext hf
    rwa [hv] at this
  · intro hne h'
    have hv : (⟨N.graph.target f, h'⟩ : {v : V // v ≠ N.root}) = v := Subtype.ext hf
    rwa [hv]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Two parent choices that agree at a vertex delete the same arcs into it. -/
theorem mem_deletedArcs_congr {c c' : N.ParentChoice} {v : {v : V // v ≠ N.root}} (hcv : c v = c' v) {f : E}
    (hf : N.graph.target f = v.val) : f ∈ N.deletedArcs c ↔ f ∈ N.deletedArcs c' := by
  rw [mem_deletedArcs_iff hf, mem_deletedArcs_iff hf, hcv]

omit [Fintype V] [Fintype E] in
/-- The sides `A`, `B` of two splits that are each `L` or `Lᶜ`: one is a side of `s` when the other is. -/
theorem mem_split_of_eq_or {s : Split X} {A B L : Finset X} (hA : A = L ∨ A = Lᶜ) (hB : B = L ∨ B = Lᶜ)
    (hAs : A ∈ s.val) : B ∈ s.val := by
  have hL : L ∈ s.val := by
    rcases hA with hA | hA
    · rwa [← hA]
    · rw [hA] at hAs
      rw [← compl_compl L]
      exact Split.compl_mem hAs
  rcases hB with hB | hB
  · rwa [hB]
  · rw [hB]
    exact Split.compl_mem hL

/-- **A cycle edge of `T_c` is one of `T_{c'}`** when `c` and `c'` keep the same arc into the reticulation: the cluster
of the arc depends only on the arc deleted there (`CycleOrder.displayedCluster_eq_lower`,
`CycleOrder.displayedCluster_eq_upper`). -/
theorem CycleEdge.of_eq (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N) {h : V}
    (hC : Quartet.IsQuartetCycle N univ h) {c c' : N.ParentChoice} (hr : h ≠ N.root) (hcc : c ⟨h, hr⟩ = c' ⟨h, hr⟩)
    {e : E} (heb : e ∈ N.graph.blobArcs h) {s : Split X} (hce : CycleEdge N c e s) : CycleEdge N c' e s := by
  obtain ⟨-, hmin, htree, hnb, hcl, hcut⟩ := hce
  have hh₂ := hC.1
  refine ⟨notMem_deletedArcs_of_indegree hN c' htree.le, hmin, htree, hnb, ?_, hcut⟩
  obtain ⟨m, _, b, P, t, -, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  obtain ⟨i, hi⟩ := hO.cover e heb
  have hd := mem_deletedArcs_congr hcc (f := t (-1)) (hO.target_last hN hBin hLevel hh₂)
  by_cases hdc : t (-1) ∈ N.deletedArcs c
  · exact mem_split_of_eq_or (hO.displayedCluster_eq_lower hN hBin hLevel hh₂ c heb htree hi hdc)
      (hO.displayedCluster_eq_lower hN hBin hLevel hh₂ c' heb htree hi (hd.1 hdc)) hcl
  · exact mem_split_of_eq_or (hO.displayedCluster_eq_upper hN hBin hLevel hh₂ c heb htree hi hdc)
      (hO.displayedCluster_eq_upper hN hBin hLevel hh₂ c' heb htree hi (fun h' => hdc (hd.2 h'))) hcl

/-- **Parent choices that keep the same arcs at the cycles of size at least `4` give the same tree**: they have the
same cut splits, and the same cycle edges (`CycleEdge.of_eq`). -/
theorem displayedSides_eq_of_forall (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    {c c' : N.ParentChoice} (hcc : ∀ v : {v : V // v ≠ N.root}, IsBig N v.val → c v = c' v) :
    N.displayedSides c = N.displayedSides c' := by
  have key : ∀ {c c' : N.ParentChoice}, (∀ v : {v : V // v ≠ N.root}, IsBig N v.val → c v = c' v) →
      ∀ s : Split X, s ∈ splitsOf (N.displayedSides c) → s ∈ splitsOf (N.displayedSides c') := by
    intro c c' hcc s hs
    rw [mem_splitsOf_displayedSides_iff hN hBin hLevel] at hs ⊢
    rcases hs with hs | ⟨h, hbig, e, heb, hce⟩
    · exact Or.inl hs
    · have hr : h ≠ N.root := reticulation_ne_root hN hbig.1.1
      exact Or.inr ⟨h, hbig, e, heb, CycleEdge.of_eq hN hBin hLevel hbig.1 hr (hcc ⟨h, hr⟩ hbig) heb hce⟩
  exact displayedSides_eq_of_splitsOf c c' fun s =>
    ⟨key hcc s, key (fun v hv => (hcc v hv).symm) s⟩

/-- When `c` deletes `t (-1)` at a cycle of size at least `4` and `c'` keeps it, the split (eq:s1) with `i = 1` is a
split of `T_c` and not of `T_{c'}`: it is no cut split, no split (eq:s2) of the cycle, and no split of another cycle,
whose sides each lie in one block (`CycleOrder.false_of_two_two`). -/
theorem displayedSides_ne_of_lower (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N) {h : V}
    (hC : Quartet.IsQuartetCycle N univ h) {m : ℕ} [NeZero m] (hm : Quartet.cycleSize N univ h = m) (h4 : 4 ≤ m)
    {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t)
    {c c' : N.ParentChoice} (hd : t (-1) ∈ N.deletedArcs c) (hd' : t (-1) ∉ N.deletedArcs c') :
    N.displayedSides c ≠ N.displayedSides c' := by
  have hh₂ := hC.1
  set L := lowerSide N h b 1 with hL
  have hmemL : ∀ {x : X} {l : Fin m}, IsAttachment N h x (b l) → (x ∈ L ↔ l.val ≤ 1) := fun hx => by
    rw [hL, mem_lowerSide]
    exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val ≤ 1) hx
  obtain ⟨x₀, hx₀⟩ := hO.exists_attachment ⟨0, by omega⟩
  obtain ⟨x₁, hx₁⟩ := hO.exists_attachment ⟨1, by omega⟩
  obtain ⟨x₂, hx₂⟩ := hO.exists_attachment ⟨2, by omega⟩
  have hne : L.Nonempty := ⟨x₀, (hmemL hx₀).2 (by simp)⟩
  have hcne : Lᶜ.Nonempty := ⟨x₂, mem_compl.2 fun h' => by simpa using (hmemL hx₂).1 h'⟩
  let s : Split X := ⟨{L, Lᶜ}, L, hne, hcne, rfl⟩
  have hLs : L ∈ s.val := by simp [s]
  obtain ⟨e, heb, hce⟩ := (exists_cycleEdge_iff hN hBin hLevel hC h4 hO c s).2
    (Or.inl ⟨hd, 1, le_refl _, by omega, hLs⟩)
  have hcut := hce.2.2.2.2.2
  have hsc : s ∈ splitsOf (N.displayedSides c) :=
    (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).2 (Or.inr ⟨h, ⟨hC, by omega⟩, e, heb, hce⟩)
  intro heq
  rw [heq, mem_splitsOf_displayedSides_iff hN hBin hLevel c' s] at hsc
  rcases hsc with hs | ⟨h', hbig', e', he'b, hce'⟩
  · exact hcut hs
  by_cases hh' : h' = h
  · subst hh'
    rcases (exists_cycleEdge_iff hN hBin hLevel hC h4 hO c' s).1 ⟨e', he'b, hce'⟩ with ⟨hd'', -⟩ | ⟨-, j, hj2, -, hU⟩
    · exact hd' hd''
    have hmemU : ∀ {x : X} {l : Fin m}, IsAttachment N h' x (b l) →
        (x ∈ upperSide N h' b j ↔ l.val = 0 ∨ j < l.val) := fun hx => by
      rw [mem_upperSide]
      exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val = 0 ∨ j < l.val) hx
    rcases (mem_split_iff hLs).1 hU with hUL | hUL
    · have := (hmemU hx₁).1 (hUL ▸ (hmemL hx₁).2 (by simp))
      simp only at this
      omega
    · have h₁ := (hmemU hx₀).2 (Or.inl rfl)
      rw [hUL, mem_compl] at h₁
      exact h₁ ((hmemL hx₀).2 (by simp))
  · have hnot : ¬ N.graph.blobSetoid h (N.graph.target e') := by
      intro hb
      have hb' : N.graph.blobSetoid h' (N.graph.target e') := (mem_blobArcs_iff.1 he'b).2
      exact hh' (reticulation_unique hN hLevel (sameBlob_trans hb (sameBlob_symm hb')) hbig'.1.1 .refl hh₂)
    obtain ⟨T, hT, hTall⟩ := exists_top hN h
    exact hO.false_of_two_two hN hh₂ hT hTall (fun l => l.val ≤ 1) (fun _ => mem_lowerSide)
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], by simp, by simp⟩
      ⟨⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩, by simp [Fin.ext_iff]; omega, by simp; omega, by simp; omega⟩
      c' (Or.inl hnot) hLs hce'.2.2.2.2.1

/-- **Two parent choices give the same tree exactly when they keep the same arcs at the cycles of size at least
`4`.** -/
theorem displayedSides_eq_iff (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (c c' : N.ParentChoice) :
    N.displayedSides c = N.displayedSides c' ↔ ∀ v : {v : V // v ≠ N.root}, IsBig N v.val → c v = c' v := by
  refine ⟨fun heq v hv => ?_, displayedSides_eq_of_forall hN hBin hLevel⟩
  by_contra hne
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hv.1
  have h4 : 4 ≤ m := hm ▸ hv.2
  have hh₂ := hv.1.1
  have hlast := hO.target_last hN hBin hLevel hh₂
  -- the arc kept at the reticulation is `t (-1)` or the first arc of the walk
  have hkept : ∀ c : N.ParentChoice, (c v).val = t (-1) ∨
      ((P 0 = [] ∧ (c v).val = t 0) ∨ ∃ z, P 0 = [((c v).val, z)]) := by
    intro c
    have ht : N.graph.target (c v).val = v.val := (c v).property
    have hnb : ¬ N.graph.underlying.IsBridge (c v).val :=
      not_isBridge_of_two_le_indegree hN (by rw [ht]; exact hh₂)
    have hb : (c v).val ∈ N.graph.blobArcs v.val :=
      ⟨hnb, by have := sameBlob_of_not_isBridge hnb; rw [ht] at this; exact sameBlob_symm this⟩
    exact hO.eq_of_target_eq hN hBin hLevel hh₂ hb ht
  have hfirst : ∀ {f f' : E}, ((P 0 = [] ∧ f = t 0) ∨ ∃ z, P 0 = [(f, z)]) →
      ((P 0 = [] ∧ f' = t 0) ∨ ∃ z, P 0 = [(f', z)]) → f = f' := by
    intro f f' hf hf'
    rcases hf with ⟨h₀, rfl⟩ | ⟨z, hz⟩ <;> rcases hf' with ⟨h₀', rfl⟩ | ⟨z', hz'⟩
    · rfl
    · rw [h₀] at hz'
      simp at hz'
    · rw [hz] at h₀'
      simp at h₀'
    · rw [hz] at hz'
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hz'
      exact hz'.1
  have hmem : ∀ c : N.ParentChoice, t (-1) ∉ N.deletedArcs c ↔ (c v).val = t (-1) := by
    intro c
    rw [mem_deletedArcs_iff hlast, not_not]
  by_cases hdc : t (-1) ∈ N.deletedArcs c <;> by_cases hdc' : t (-1) ∈ N.deletedArcs c'
  · have h₁ := (hkept c).resolve_left fun h' => (hmem c).2 h' hdc
    have h₂ := (hkept c').resolve_left fun h' => (hmem c').2 h' hdc'
    exact hne (Subtype.ext (hfirst h₁ h₂))
  · exact displayedSides_ne_of_lower hN hBin hLevel hv.1 hm h4 hO hdc hdc' heq
  · exact displayedSides_ne_of_lower hN hBin hLevel hv.1 hm h4 hO hdc' hdc heq.symm
  · exact hne (Subtype.ext (((hmem c).1 hdc).trans ((hmem c').1 hdc').symm))

end Choices

/-! ### Counting the trees -/

section Count

/-- Two maps that identify the same elements of `S` have images of the same size. -/
theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {S : Finset α} {f : α → β}
    {g : α → γ} (hfg : ∀ a ∈ S, ∀ a' ∈ S, f a = f a' ↔ g a = g a') : (S.image f).card = (S.image g).card := by
  refine Finset.card_bij (fun y hy => g (Classical.choose (mem_image.1 hy))) (fun y hy => ?_) ?_ ?_
  · exact mem_image.2 ⟨_, (Classical.choose_spec (mem_image.1 hy)).1, rfl⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have h₁ := Classical.choose_spec (mem_image.1 hy₁)
    have h₂ := Classical.choose_spec (mem_image.1 hy₂)
    rw [← h₁.2, ← h₂.2]
    exact (hfg _ h₁.1 _ h₂.1).2 heq
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
    have hy : f a ∈ S.image f := mem_image.2 ⟨a, ha, rfl⟩
    refine ⟨f a, hy, ?_⟩
    have h₁ := Classical.choose_spec (mem_image.1 hy)
    exact (hfg _ h₁.1 _ ha).1 h₁.2

variable [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

/-- The reticulations of the cycles of `N⁻` of size at least `4`. -/
abbrev BigVertex (N : RootedNetwork V E X) : Type _ := {h : V // IsBig N h}

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- The reticulation of a cycle is not the root. -/
theorem ne_root_of_isBig (hN : N.IsPhylogenetic) {h : V} (hh : IsBig N h) : h ≠ N.root :=
  reticulation_ne_root hN hh.1.1

/-- The arcs that a parent choice keeps at the reticulations of the cycles of size at least `4`. -/
def bigChoice (hN : N.IsPhylogenetic) (c : N.ParentChoice) : BigVertex N → E :=
  fun j => (c ⟨j.val, ne_root_of_isBig hN j.2⟩).val

omit [Fintype X] [DecidableEq X] in
/-- A reticulation of a binary level-1 network has two arcs in. -/
theorem card_filter_target (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N) {h : V}
    (hh₂ : 2 ≤ N.graph.indegree h) : (univ.filter fun e : E => N.graph.target e = h).card = 2 := by
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  have : (univ.filter fun e : E => N.graph.target e = h) = {k₁, k₂} := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨C.arcs f, ?_⟩
    rintro (rfl | rfl)
    · exact C.target₁
    · exact C.target₂
  rw [this, card_pair C.ne]

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- A choice of arcs into the reticulations of the big cycles is kept by some parent choice. -/
theorem exists_bigChoice (hN : N.IsPhylogenetic) (r : BigVertex N → E) (hr : ∀ j, N.graph.target (r j) = j.val) :
    ∃ c, bigChoice hN c = r := by
  obtain ⟨c₀⟩ := Nanuq.nonempty_parentChoice hN
  refine ⟨fun v => if hv : IsBig N v.val then ⟨r ⟨v.val, hv⟩, hr _⟩ else c₀ v, ?_⟩
  funext j
  simp [bigChoice, j.2]

/-- Two parent choices give the same tree exactly when they keep the same arcs at the big cycles. -/
theorem displayedSides_eq_iff_bigChoice (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (c c' : N.ParentChoice) : N.displayedSides c = N.displayedSides c' ↔ bigChoice hN c = bigChoice hN c' := by
  rw [displayedSides_eq_iff hN hBin hLevel]
  constructor
  · intro h
    funext j
    exact congrArg Subtype.val (h ⟨j.val, ne_root_of_isBig hN j.2⟩ j.2)
  · intro h v hv
    exact Subtype.ext (congrFun h ⟨v.val, hv⟩)

/-- The number of trees of a set of parent choices is the number of their choices at the big cycles. -/
theorem card_image_displayedSides (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (S : Finset N.ParentChoice) : (S.image N.displayedSides).card = (S.image (bigChoice hN)).card := by
  classical
  exact card_image_eq_of_iff fun c _ c' _ => displayedSides_eq_iff_bigChoice hN hBin hLevel c c'

/-- **The size of the grove**, `2^k` for the `k` cycles of size at least `4`: the parent choices give the same tree
exactly when they keep the same arcs at these cycles (`displayedSides_eq_iff`), and each of them has two arcs into its
reticulation. -/
theorem card_image_univ (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N) :
    (univ.image N.displayedSides).card = 2 ^ (univ.filter (IsBig N)).card := by
  rw [card_image_displayedSides hN hBin hLevel]
  have himg : univ.image (bigChoice hN) =
      Fintype.piFinset fun j : BigVertex N => univ.filter fun e : E => N.graph.target e = j.val := by
    ext r
    simp only [mem_image, mem_univ, true_and, Fintype.mem_piFinset, mem_filter]
    constructor
    · rintro ⟨c, rfl⟩ j
      exact (c _).property
    · exact fun hr => exists_bigChoice hN r hr
  rw [himg, Fintype.card_piFinset]
  rw [Finset.prod_congr rfl fun j _ => card_filter_target hN hBin hLevel j.2.1.1, prod_const, card_univ,
    Fintype.card_subtype]

/-- **Half of the trees keep a given arc into the reticulation of a big cycle**: `2^{k-1}` of them. -/
theorem card_image_keep (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N) {h : V}
    (hh : IsBig N h) {k : E} (hk : N.graph.target k = h) :
    ((univ.filter fun c : N.ParentChoice => (c ⟨h, ne_root_of_isBig hN hh⟩).val = k).image
      N.displayedSides).card = 2 ^ ((univ.filter (IsBig N)).card - 1) := by
  rw [card_image_displayedSides hN hBin hLevel]
  set i : BigVertex N := ⟨h, hh⟩
  have himg : (univ.filter fun c : N.ParentChoice => (c ⟨h, ne_root_of_isBig hN hh⟩).val = k).image
      (bigChoice hN) = Fintype.piFinset fun j : BigVertex N =>
        if j = i then {k} else univ.filter fun e : E => N.graph.target e = j.val := by
    ext r
    simp only [mem_image, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨c, hc, rfl⟩ j
      by_cases hj : j = i
      · subst hj
        simpa [bigChoice] using hc
      · simp only [hj, ite_false, mem_filter, mem_univ, true_and]
        exact (c _).property
    · intro hr
      have hr' : ∀ j, N.graph.target (r j) = j.val := by
        intro j
        have := hr j
        by_cases hj : j = i
        · subst hj
          simp only [ite_true, mem_singleton] at this
          rw [this]
          exact hk
        · simpa [hj] using this
      obtain ⟨c, hc⟩ := exists_bigChoice hN r hr'
      refine ⟨c, ?_, hc⟩
      have := congrFun hc i
      have hri := hr i
      simp only [ite_true, mem_singleton] at hri
      rw [← hri, ← this]
      rfl
  rw [himg, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  rw [ite_eq_left rfl, card_singleton, one_mul]
  rw [Finset.prod_congr rfl fun j hj => by
    rw [ite_eq_right (ne_of_mem_erase hj), card_filter_target hN hBin hLevel j.2.1.1], prod_const, card_erase_of_mem
    (mem_univ i), card_univ, Fintype.card_subtype]

end Count

end Nanuq.GS
