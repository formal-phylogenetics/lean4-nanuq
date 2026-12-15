module

public import Nanuq.SplitSystems.Circular.GroveTrees.Binary
public import Nanuq.SplitSystems.Circular.GroveTrees.Bipartition
public import Nanuq.SplitSystems.Circular.Gambette

/-!
# The trees of `N^u` are trees of the grove when the cycles have size at most `4`

A tree `T'` contained in `N^u` is a phylogenetic tree whose splits are connected bipartitions of `N^u`; with cycles of
size at most `4`, each is a cut split or a cycle split of a cycle of size `4` (`GT.cut_or_cycle_of_isConnSet`), so a
split of some tree of the grove. The trees of the grove are pairwise compatible families
(`isUnrootedTree_displayedSides`), and the splits of a binary tree are maximal for compatibility
(`GT.isSplitOfTree_of_forall_compatible`). Hence:

* every cut split is a split of `T'`, being compatible with all of them (`GT.mem_of_cut`);
* at each cycle of size `4`, with blocks `X_0, X_1, X_2, X_3`, `T'` has the split `X_0 ∪ X_1 | X_2 ∪ X_3` or
  `X_0 ∪ X_3 | X_1 ∪ X_2`: if it has not the second, the first is compatible with all its splits (`GT.lower_or_upper`);
* it has not both, as they cross (`GT.isSplitOfTree_compatible`).

The parent choice that keeps, at each cycle of size `4`, the arc whose cycle split `T'` has, gives a tree of the grove
with the splits of `T'` (`GT.containedTrees_subset_grove`).

Helper declarations of `Nanuq/SplitSystems/Circular/GroveTrees.lean`, in the namespace `Nanuq.GT`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open External.Gambette2012
open scoped Classical

namespace Nanuq.GT

/-! ### Compatible sides -/

section Compat

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Two compatible sides: one of the four intersections of their sides is empty. -/
def Compat (A B : Finset X) : Prop := A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ

/-- Compatibility does not depend on the side chosen of the first split. -/
theorem compat_compl_left {A B : Finset X} (h : Compat A B) : Compat Aᶜ B := by
  rcases h with h | h | h | h
  · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x => ?_)))
    by_cases hx : x ∈ A
    · exact mem_union_right _ (h hx)
    · exact mem_union_left _ (mem_compl.2 hx)
  · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hx hx' => mem_compl.1 hx (h hx'))))
  · exact Or.inr (Or.inl fun x hx => mem_compl.2 fun hx' => disjoint_left.1 h hx' hx)
  · refine Or.inl fun x hx => ?_
    have : x ∈ A ∪ B := h ▸ mem_univ x
    rcases mem_union.1 this with h' | h'
    · exact absurd h' (mem_compl.1 hx)
    · exact h'

/-- Compatibility is symmetric. -/
theorem compat_symm {A B : Finset X} (h : Compat A B) : Compat B A := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (by rw [union_comm]; exact h)))

/-- Compatibility of sides equal to `L` or `Lᶜ`, and to `U` or `Uᶜ`, is that of `L` and `U`. -/
theorem compat_of_eq_or {A B L U : Finset X} (hA : A = L ∨ A = Lᶜ) (hB : B = U ∨ B = Uᶜ) (h : Compat A B) :
    Compat L U := by
  have key : ∀ {A L B : Finset X}, A = L ∨ A = Lᶜ → Compat A B → Compat L B := by
    rintro A L B (rfl | rfl) h
    · exact h
    · simpa using compat_compl_left h
  exact compat_symm (key hB (compat_symm (key hA h)))

/-- Compatibility does not depend on the sides chosen. -/
theorem compat_of_mem {s t : Split X} {A A' B B' : Finset X} (hA : A ∈ s.val) (hA' : A' ∈ s.val) (hB : B ∈ t.val)
    (hB' : B' ∈ t.val) (h : Compat A B) : Compat A' B' := by
  have key : ∀ {A A' B : Finset X}, A' = A ∨ A' = Aᶜ → Compat A B → Compat A' B := by
    rintro A A' B (rfl | rfl) h
    · exact h
    · exact compat_compl_left h
  exact compat_symm (key ((GS.mem_split_iff hB).1 hB') (compat_symm (key ((GS.mem_split_iff hA).1 hA') h)))

/-- Two sides crossing at four taxa are not compatible. -/
theorem not_compat_of_four {A B : Finset X} {a b c d : X} (ha : a ∈ A ∧ a ∈ B) (hb : b ∈ A ∧ b ∉ B)
    (hc : c ∉ A ∧ c ∈ B) (hd : d ∉ A ∧ d ∉ B) : ¬ Compat A B := by
  rintro (h | h | h | h)
  · exact hb.2 (h hb.1)
  · exact hc.1 (h hc.2)
  · exact disjoint_left.1 h ha.1 ha.2
  · have : d ∈ A ∪ B := h ▸ mem_univ d
    rcases mem_union.1 this with h' | h'
    · exact hd.1 h'
    · exact hd.2 h'

/-- Two sides of a split family are compatible, whichever sides are chosen. -/
theorem compat_of_isUnrootedTree {T₀ : Finset (Finset X)} (hT₀ : IsUnrootedTree T₀) {s t : Split X}
    (hs : s ∈ splitsOf T₀) (ht : t ∈ splitsOf T₀) {A B : Finset X} (hA : A ∈ s.val) (hB : B ∈ t.val) :
    Compat A B := by
  obtain ⟨A₀, hA₀, hA₀T⟩ := GS.mem_splitsOf_iff.1 hs
  obtain ⟨B₀, hB₀, hB₀T⟩ := GS.mem_splitsOf_iff.1 ht
  exact compat_of_mem hA₀ hA hB₀ hB (hT₀.compatible hA₀T hB₀T)

end Compat

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}

/-! ### A tree contained in `N^u` -/

section Tree

variable {n : ℕ} {T' : UnrootedNetwork (Fin n) X} {T : Finset (Finset X)}

omit [Fintype V] [Fintype E] in
/-- The split of a side. -/
theorem mem_splitsOf_of_mem {s : Split X} {A : Finset X} (hAs : A ∈ s.val) (hAT : A ∈ T) : s ∈ splitsOf T :=
  GS.mem_splitsOf_iff.2 ⟨A, hAs, hAT⟩

omit [Fintype V] [Fintype E] in
/-- A side of a split of the tree is a side of the family of its sides, when both are nonempty. -/
theorem mem_of_isSplitOfTree (hTA : ∀ A, A ∈ T ↔ A.Nonempty ∧ Aᶜ.Nonempty ∧ UnrootedNetwork.IsSplitOfTree T' A)
    {s : Split X} {A : Finset X} (hAs : A ∈ s.val) (hA : UnrootedNetwork.IsSplitOfTree T' A) : A ∈ T :=
  (hTA A).2 ⟨(GS.nonempty_of_mem_split hAs).1, (GS.nonempty_of_mem_split hAs).2, hA⟩

omit [Fintype V] [Fintype E] in
/-- Both sides of a split with a side in the family of the sides of a tree are in it. -/
theorem mem_of_mem_splitsOf (hT' : T'.IsPhylogeneticTree)
    (hTA : ∀ A, A ∈ T ↔ A.Nonempty ∧ Aᶜ.Nonempty ∧ UnrootedNetwork.IsSplitOfTree T' A) {s : Split X}
    (hs : s ∈ splitsOf T) {A : Finset X} (hAs : A ∈ s.val) : A ∈ T := by
  obtain ⟨A₀, hA₀, hA₀T⟩ := GS.mem_splitsOf_iff.1 hs
  have h₀ := ((hTA A₀).1 hA₀T).2.2
  rcases (GS.mem_split_iff hA₀).1 hAs with rfl | rfl
  · exact hA₀T
  · exact mem_of_isSplitOfTree hTA hAs (isSplitOfTree_compl hT' h₀)

omit [Fintype E] in
/-- Two sides of splits of a tree of the grove are compatible. -/
theorem compat_of_grove {c : N.ParentChoice} (hN : N.IsPhylogenetic) [Nonempty X] {s t : Split X}
    (hs : s ∈ splitsOf (N.displayedSides c)) (ht : t ∈ splitsOf (N.displayedSides c)) {A B : Finset X}
    (hA : A ∈ s.val) (hB : B ∈ t.val) : Compat A B :=
  compat_of_isUnrootedTree (isUnrootedTree_displayedSides hN c) hs ht hA hB

end Tree

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : Nontrivial X)
include hN hBin hLevel hX

/-- A cut split, or a split of a cycle edge, of a tree of the grove. -/
def CutOrCycle (N : RootedNetwork V E X) (s : Split X) : Prop :=
  s ∈ splitsOf (treeOfBlobs N) ∨
    ∃ h, GS.IsBig N h ∧ ∃ c : N.ParentChoice, ∃ e ∈ N.graph.blobArcs h, GS.CycleEdge N c e s

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hN hBin hLevel hX in
/-- A side of its own split. -/
theorem mem_split_self {X : Type*} [Fintype X] [DecidableEq X] {A : Finset X} (hA : A.Nonempty)
    (hAc : Aᶜ.Nonempty) : A ∈ (⟨{A, Aᶜ}, A, hA, hAc, rfl⟩ : Split X).val := by
  simp

omit hX in
/-- A cut split, or a split of a cycle edge, is a split of a tree of the grove. -/
theorem exists_grove_of_cutOrCycle {s : Split X} (hs : CutOrCycle N s) :
    ∃ c : N.ParentChoice, s ∈ splitsOf (N.displayedSides c) := by
  rcases hs with hs | ⟨h, hbig, c, e, he, hce⟩
  · obtain ⟨c⟩ := Nanuq.nonempty_parentChoice hN
    exact ⟨c, (GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c s).2 (Or.inl hs)⟩
  · exact ⟨c, (GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c s).2 (Or.inr ⟨h, hbig, e, he, hce⟩)⟩

/-- **A split of a tree contained in `N^u` is a cut split or a cycle split**: its sides are a connected bipartition of
`N^u` (`External.Gambette2012.exists_isConnSet_of_mem_networkSplits`), classified by
`cut_or_cycle_of_isConnSet`. -/
theorem cutOrCycle_of_isSplitOfTree (h4 : ∀ h, IsMinusCycle N h → minusCycleSize N h ≤ 4) {n : ℕ}
    {T' : UnrootedNetwork (Fin n) X} (hT' : T'.IsPhylogeneticTree) (hcont : (minusUnderlying hN hBin hX).IsContained T')
    {s : Split X} {A : Finset X} (hAs : A ∈ s.val) (hA : UnrootedNetwork.IsSplitOfTree T' A) : CutOrCycle N s := by
  have hs : splitToGambette s ∈ (minusUnderlying hN hBin hX).networkSplits := ⟨A, hAs, n, T', hT', hcont, hA⟩
  obtain ⟨A', hA's, Pv, hP, hP', hA'⟩ := exists_isConnSet_of_mem_networkSplits hs
  exact cut_or_cycle_of_isConnSet hN hBin hX hLevel h4 hP hP' hA's hA'

/-- **Every cut split is a split of a tree contained in `N^u`**: it is compatible with every split of the tree, both
being splits of one tree of the grove (`cutOrCycle_of_isSplitOfTree`), and a binary tree has every split compatible
with all of its splits (`isSplitOfTree_of_forall_compatible`). -/
theorem mem_of_cut (h4 : ∀ h, IsMinusCycle N h → minusCycleSize N h ≤ 4) {n : ℕ}
    {T' : UnrootedNetwork (Fin n) X} (hT' : T'.IsPhylogeneticTree) (hcont : (minusUnderlying hN hBin hX).IsContained T')
    {T : Finset (Finset X)} (hTA : ∀ A, A ∈ T ↔ A.Nonempty ∧ Aᶜ.Nonempty ∧ UnrootedNetwork.IsSplitOfTree T' A)
    {s : Split X} (hs : s ∈ splitsOf (treeOfBlobs N)) {A : Finset X} (hAs : A ∈ s.val) : A ∈ T := by
  have : Nonempty X := by have := hX; infer_instance
  obtain ⟨hA, hAc⟩ := GS.nonempty_of_mem_split hAs
  refine (hTA A).2 ⟨hA, hAc, isSplitOfTree_of_forall_compatible hT' hA hAc fun B hB => ?_⟩
  by_cases hBn : B.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hBn]
    exact Or.inr (Or.inr (Or.inl (disjoint_empty_right _)))
  by_cases hBc : Bᶜ.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hBc
    rw [hBc]
    exact Or.inl (subset_univ _)
  obtain ⟨c, hc⟩ := exists_grove_of_cutOrCycle hN hBin hLevel
    (cutOrCycle_of_isSplitOfTree hN hBin hLevel hX h4 hT' hcont (mem_split_self hBn hBc) hB)
  exact compat_of_grove hN ((GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c s).2 (Or.inl hs)) hc hAs
    (mem_split_self hBn hBc)

omit [Fintype X] [DecidableEq X] hX in
/-- The other arc into the hybrid node of a cycle. -/
theorem exists_other_arc {h : V} (hh₂ : 2 ≤ N.graph.indegree h) {f : E} (hf : N.graph.target f = h) :
    ∃ k, N.graph.target k = h ∧ k ≠ f := by
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  rcases C.arcs _ hf with h' | h'
  · exact ⟨k₂, C.target₂, fun h'' => C.ne (h'.symm.trans h''.symm)⟩
  · exact ⟨k₁, C.target₁, fun h'' => C.ne (h''.trans h')⟩

omit [Fintype V] [Fintype E] hN hBin hLevel hX in
/-- **The two cycle splits of a cycle of size `4` cross**: `X_0 ∪ X_1` and `X_0 ∪ X_3` meet at `X_0`, differ at `X_1`
and `X_3`, and miss `X_2`. -/
theorem not_compat_lower_upper (hN : N.IsPhylogenetic) {h : V} (hh₂ : 2 ≤ N.graph.indegree h) {b : Fin 4 → V}
    {P : Fin 4 → List (E × V)} {t : Fin 4 → E} (hO : CycleOrder N h 4 b P t) :
    ¬ Compat (GS.lowerSide N h b 1) (GS.upperSide N h b 2) := by
  have hL : ∀ {x : X} {l : Fin 4}, IsAttachment N h x (b l) → (x ∈ GS.lowerSide N h b 1 ↔ l.val ≤ 1) :=
    fun hx => by
      rw [GS.mem_lowerSide]
      exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val ≤ 1) hx
  have hU : ∀ {x : X} {l : Fin 4}, IsAttachment N h x (b l) →
      (x ∈ GS.upperSide N h b 2 ↔ (l.val = 0 ∨ 2 < l.val)) := fun hx => by
    rw [GS.mem_upperSide]
    exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val = 0 ∨ 2 < l.val) hx
  obtain ⟨x₀, hx₀⟩ := hO.exists_attachment 0
  obtain ⟨x₁, hx₁⟩ := hO.exists_attachment 1
  obtain ⟨x₂, hx₂⟩ := hO.exists_attachment 2
  obtain ⟨x₃, hx₃⟩ := hO.exists_attachment 3
  refine not_compat_of_four (a := x₀) (b := x₁) (c := x₃) (d := x₂) ⟨(hL hx₀).2 ?_, (hU hx₀).2 ?_⟩
    ⟨(hL hx₁).2 ?_, fun h' => ?_⟩ ⟨fun h' => ?_, (hU hx₃).2 ?_⟩ ⟨fun h' => ?_, fun h' => ?_⟩
  · simp
  · simp
  · simp
  · have := (hU hx₁).1 h'
    simp at this
  · have := (hL hx₃).1 h'
    simp at this
  · simp
  · have := (hL hx₂).1 h'
    simp at this
  · have := (hU hx₂).1 h'
    simp at this

/-- **At a cycle of size `4`, a tree contained in `N^u` has one of the two cycle splits.** If it has not
`X_0 ∪ X_3 | X_1 ∪ X_2`, then `X_0 ∪ X_1 | X_2 ∪ X_3` is compatible with each of its splits: a cut split, or a cycle
split of another cycle, is with it a split of the tree of the grove that keeps the arc other than `t (-1)` at this cycle
(`GS.CycleEdge.of_eq`), and a cycle split of this cycle is one of the two. So it is a split of the tree
(`isSplitOfTree_of_forall_compatible`). -/
theorem lower_or_upper (h4 : ∀ h, IsMinusCycle N h → minusCycleSize N h ≤ 4) {n : ℕ}
    {T' : UnrootedNetwork (Fin n) X} (hT' : T'.IsPhylogeneticTree) (hcont : (minusUnderlying hN hBin hX).IsContained T')
    {T : Finset (Finset X)} (hTA : ∀ A, A ∈ T ↔ A.Nonempty ∧ Aᶜ.Nonempty ∧ UnrootedNetwork.IsSplitOfTree T' A)
    {h : V} (hbig : GS.IsBig N h) {b : Fin 4 → V} {P : Fin 4 → List (E × V)} {t : Fin 4 → E}
    (hO : CycleOrder N h 4 b P t) :
    (GS.lowerSide N h b 1 ∈ T ∨ (GS.lowerSide N h b 1)ᶜ ∈ T) ∨
      (GS.upperSide N h b 2 ∈ T ∨ (GS.upperSide N h b 2)ᶜ ∈ T) := by
  have : Nonempty X := by have := hX; infer_instance
  by_contra hno
  push Not at hno
  have hh₂ := hbig.1.1
  have hr : h ≠ N.root := RootedNetwork.ne_root_of_two_le_indegree hN hh₂
  have hlast := hO.target_last hN hBin hLevel hh₂
  set L := GS.lowerSide N h b 1 with hLdef
  have hmemL : ∀ {x : X} {l : Fin 4}, IsAttachment N h x (b l) → (x ∈ L ↔ l.val ≤ 1) := fun hx => by
    rw [hLdef, GS.mem_lowerSide]
    exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val ≤ 1) hx
  obtain ⟨x₀, hx₀⟩ := hO.exists_attachment 0
  obtain ⟨x₂, hx₂⟩ := hO.exists_attachment 2
  have hLn : L.Nonempty := ⟨x₀, (hmemL hx₀).2 (by simp)⟩
  have hLc : Lᶜ.Nonempty := ⟨x₂, mem_compl.2 fun h' => by simpa using (hmemL hx₂).1 h'⟩
  have hLs := mem_split_self hLn hLc
  obtain ⟨k, hkh, hkt⟩ := exists_other_arc hN hBin hLevel hh₂ hlast
  -- the split of `L` is a split of the trees of the grove that keep `k`
  have hLgrove : ∀ c : N.ParentChoice, (c ⟨h, hr⟩).val = k →
      (⟨{L, Lᶜ}, L, hLn, hLc, rfl⟩ : Split X) ∈ splitsOf (N.displayedSides c) := by
    intro c hc
    have hd : t (-1) ∈ N.deletedArcs c := by
      rw [GS.mem_deletedArcs_iff (v := ⟨h, hr⟩) hlast, hc]
      exact hkt
    obtain ⟨e, he, hce⟩ := (GS.exists_cycleEdge_iff hN hBin hLevel hbig.1 (le_refl 4) hO c _).2
      (Or.inl ⟨hd, 1, le_refl _, by norm_num, hLs⟩)
    exact (GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c _).2 (Or.inr ⟨h, hbig, e, he, hce⟩)
  refine hno.1.1 ((hTA L).2 ⟨hLn, hLc, isSplitOfTree_of_forall_compatible hT' hLn hLc fun B hB => ?_⟩)
  by_cases hBn : B.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hBn]
    exact Or.inr (Or.inr (Or.inl (disjoint_empty_right _)))
  by_cases hBc : Bᶜ.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hBc
    rw [hBc]
    exact Or.inl (subset_univ _)
  have hBs := mem_split_self hBn hBc
  have hBT : B ∈ T := (hTA B).2 ⟨hBn, hBc, hB⟩
  rcases cutOrCycle_of_isSplitOfTree hN hBin hLevel hX h4 hT' hcont hBs hB with hcut | ⟨h', hbig', c', e', he', hce'⟩
  · obtain ⟨c, hc⟩ := exists_choice_eq hN hr hkh
    exact compat_of_grove hN (hLgrove c hc)
      ((GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c _).2 (Or.inl hcut)) hLs hBs
  · by_cases hh' : h' = h
    · subst hh'
      rcases (GS.exists_cycleEdge_iff hN hBin hLevel hbig.1 (le_refl 4) hO c' _).1 ⟨e', he', hce'⟩ with
        ⟨-, i, hi1, hi3, hLi⟩ | ⟨-, j, hj2, hj2', hUj⟩
      · have hi : i = 1 := by omega
        subst hi
        rcases (GS.mem_split_iff hBs).1 hLi with h'' | h''
        · rw [← hLdef] at h''
          rw [h'']
          exact Or.inl subset_rfl
        · rw [← hLdef] at h''
          rw [h'']
          exact Or.inr (Or.inr (Or.inl disjoint_compl_left))
      · have hj : j = 2 := by omega
        subst hj
        rcases (GS.mem_split_iff hBs).1 hUj with h'' | h''
        · exact absurd (h'' ▸ hBT) hno.2.1
        · exact absurd (by rw [h'', compl_compl]; exact hBT) hno.2.2
    · have hr' : h' ≠ N.root := RootedNetwork.ne_root_of_two_le_indegree hN hbig'.1.1
      let c'' : N.ParentChoice := fun v => if hv : v.val = h then ⟨k, hkh.trans hv.symm⟩ else c' v
      have hc'' : (c'' ⟨h, hr⟩).val = k := by simp [c'']
      have hagree : c' ⟨h', hr'⟩ = c'' ⟨h', hr'⟩ := by simp [c'', hh']
      have hce'' := GS.CycleEdge.of_eq hN hBin hLevel hbig'.1 hr' hagree he' hce'
      exact compat_of_grove hN (hLgrove c'' hc'')
        ((GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c'' _).2 (Or.inr ⟨h', hbig', e', he', hce''⟩)) hLs hBs

/-- **The trees contained in `N^u` are trees of the grove when the cycles of `N⁻` have size at most `4`.** Order each
cycle of size `4`, and let `c` keep at it the arc other than `t (-1)` when the tree `T'` has the split
`X_0 ∪ X_1 | X_2 ∪ X_3`, and `t (-1)` otherwise. The splits of `T_c` are the cut splits, which `T'` has (`mem_of_cut`),
and at each cycle of size `4` the cycle split for the arc kept (`GS.exists_cycleEdge_iff`), which `T'` has
(`lower_or_upper`). Conversely a split of `T'` is a cut split, or a cycle split of a cycle of size `4`
(`cutOrCycle_of_isSplitOfTree`); in the second case it is the one that `c` gives, since `T'` does not have both, which
cross (`not_compat_lower_upper`). The two trees have the same splits, and so the same sides. -/
theorem containedTrees_subset_grove (h4 : ∀ h, IsMinusCycle N h → minusCycleSize N h ≤ 4) :
    containedTrees (minusUnderlying hN hBin hX) ⊆ (grove N : Set (Finset (Finset X))) := by
  rintro T ⟨n, T', hT', hcont, hTA⟩
  have : Nonempty X := by have := hX; infer_instance
  -- the orders of the cycles of size `4`
  have hord : ∀ j : GS.BigVertex N, ∃ (b : Fin 4 → V) (P : Fin 4 → List (E × V)) (t : Fin 4 → E),
      CycleOrder N j.val 4 b P t := by
    intro j
    obtain ⟨m, _, b, P, t, hsize, hO⟩ := GS.exists_cycleOrder hN hBin hLevel j.2.1
    have hm : m = 4 := le_antisymm (hsize ▸ h4 j.val j.2.1) (hsize ▸ j.2.2)
    subst hm
    exact ⟨b, P, t, hO⟩
  choose bb PP tt hO using hord
  have hlast : ∀ j : GS.BigVertex N, N.graph.target (tt j (-1)) = j.val := fun j =>
    (hO j).target_last hN hBin hLevel j.2.1.1
  have hk : ∀ j : GS.BigVertex N, ∃ k, N.graph.target k = j.val ∧ k ≠ tt j (-1) := fun j =>
    exists_other_arc hN hBin hLevel j.2.1.1 (hlast j)
  choose kk hkk using hk
  let L : GS.BigVertex N → Finset X := fun j => GS.lowerSide N j.val (bb j) 1
  let U : GS.BigVertex N → Finset X := fun j => GS.upperSide N j.val (bb j) 2
  let r : GS.BigVertex N → E := fun j => if L j ∈ T ∨ (L j)ᶜ ∈ T then kk j else tt j (-1)
  have hr : ∀ j, N.graph.target (r j) = j.val := fun j => by
    by_cases hj : L j ∈ T ∨ (L j)ᶜ ∈ T
    · simp only [r, hj, ↓reduceIte]
      exact (hkk j).1
    · simp only [r, hj, ↓reduceIte]
      exact hlast j
  obtain ⟨c, hc⟩ := GS.exists_bigChoice hN r hr
  -- `c` deletes `t (-1)` at a cycle of size `4` exactly when `T'` has the split of `L`
  have hdel : ∀ j, tt j (-1) ∈ N.deletedArcs c ↔ (L j ∈ T ∨ (L j)ᶜ ∈ T) := by
    intro j
    have hr' := GS.ne_root_of_isBig hN j.2
    rw [GS.mem_deletedArcs_iff (v := ⟨j.val, hr'⟩) (hlast j)]
    have hcj : (c ⟨j.val, hr'⟩).val = r j := congrFun hc j
    rw [hcj]
    by_cases hj : L j ∈ T ∨ (L j)ᶜ ∈ T
    · simp only [r, hj, ↓reduceIte]
      exact iff_of_true (hkk j).2 trivial
    · simp only [r, hj, ↓reduceIte]
      exact iff_of_false (fun h' => h' rfl) not_false
  -- `T'` has not both cycle splits of a cycle of size `4`
  have hnot2 : ∀ j, (L j ∈ T ∨ (L j)ᶜ ∈ T) → (U j ∈ T ∨ (U j)ᶜ ∈ T) → False := by
    intro j hL hU
    obtain ⟨A, hAT, hA⟩ : ∃ A, A ∈ T ∧ (A = L j ∨ A = (L j)ᶜ) := by
      rcases hL with h' | h'
      · exact ⟨_, h', Or.inl rfl⟩
      · exact ⟨_, h', Or.inr rfl⟩
    obtain ⟨B, hBT, hB⟩ : ∃ B, B ∈ T ∧ (B = U j ∨ B = (U j)ᶜ) := by
      rcases hU with h' | h'
      · exact ⟨_, h', Or.inl rfl⟩
      · exact ⟨_, h', Or.inr rfl⟩
    exact not_compat_lower_upper hN j.2.1.1 (hO j) (compat_of_eq_or hA hB
      (isSplitOfTree_compatible hT' ((hTA A).1 hAT).2.2 ((hTA B).1 hBT).2.2))
  -- a side of a split in `T` gives the split in `T`
  have hside : ∀ {s : Split X} {A : Finset X}, A ∈ s.val → (A ∈ T ∨ Aᶜ ∈ T) → s ∈ splitsOf T := by
    intro s A hAs hA
    rcases hA with hA | hA
    · exact mem_splitsOf_of_mem hAs hA
    · exact mem_splitsOf_of_mem (Split.compl_mem hAs) hA
  have hsplits : ∀ s : Split X, s ∈ splitsOf (N.displayedSides c) ↔ s ∈ splitsOf T := by
    intro s
    constructor
    · intro hs
      rcases (GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c s).1 hs with hcut | ⟨h, hbig, e, he, hce⟩
      · obtain ⟨A, hAs, -⟩ := GS.mem_splitsOf_iff.1 hs
        exact mem_splitsOf_of_mem hAs (mem_of_cut hN hBin hLevel hX h4 hT' hcont hTA hcut hAs)
      · set j : GS.BigVertex N := ⟨h, hbig⟩
        rcases (GS.exists_cycleEdge_iff hN hBin hLevel hbig.1 (le_refl 4) (hO j) c s).1 ⟨e, he, hce⟩ with
          ⟨hd, i, hi1, hi3, hLi⟩ | ⟨hd, i, hi2, hi2', hUi⟩
        · have hi : i = 1 := by omega
          subst hi
          exact hside hLi ((hdel j).1 hd)
        · have hi : i = 2 := by omega
          subst hi
          have hnL : ¬ (L j ∈ T ∨ (L j)ᶜ ∈ T) := fun h' => hd ((hdel j).2 h')
          exact hside hUi ((lower_or_upper hN hBin hLevel hX h4 hT' hcont hTA hbig (hO j)).resolve_left hnL)
    · intro hs
      obtain ⟨A, hAs, hAT⟩ := GS.mem_splitsOf_iff.1 hs
      rcases cutOrCycle_of_isSplitOfTree hN hBin hLevel hX h4 hT' hcont hAs ((hTA A).1 hAT).2.2 with
        hcut | ⟨h, hbig, c', e, he, hce⟩
      · exact (GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c s).2 (Or.inl hcut)
      · set j : GS.BigVertex N := ⟨h, hbig⟩
        have hTs : ∀ {B : Finset X}, B ∈ s.val → (B ∈ T ∨ Bᶜ ∈ T) := by
          intro B hB
          rcases (GS.mem_split_iff hAs).1 hB with rfl | rfl
          · exact Or.inl hAT
          · exact Or.inr (by rw [compl_compl]; exact hAT)
        refine (GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c s).2 (Or.inr ⟨h, hbig, ?_⟩)
        rcases (GS.exists_cycleEdge_iff hN hBin hLevel hbig.1 (le_refl 4) (hO j) c' s).1 ⟨e, he, hce⟩ with
          ⟨-, i, hi1, hi3, hLi⟩ | ⟨-, i, hi2, hi2', hUi⟩
        · have hi : i = 1 := by omega
          subst hi
          exact (GS.exists_cycleEdge_iff hN hBin hLevel hbig.1 (le_refl 4) (hO j) c s).2
            (Or.inl ⟨(hdel j).2 (hTs hLi), 1, le_refl _, by norm_num, hLi⟩)
        · have hi : i = 2 := by omega
          subst hi
          have hkeep : tt j (-1) ∉ N.deletedArcs c := fun hd => hnot2 j ((hdel j).1 hd) (hTs hUi)
          exact (GS.exists_cycleEdge_iff hN hBin hLevel hbig.1 (le_refl 4) (hO j) c s).2
            (Or.inr ⟨hkeep, 2, le_refl _, by norm_num, hUi⟩)
  -- the same sides
  have hTc := isUnrootedTree_displayedSides hN c
  refine mem_image.2 ⟨c, mem_univ _, ?_⟩
  ext A
  constructor
  · intro hA
    have hAn := hTc.nonempty_of_mem hA
    have hAc := hTc.nonempty_of_mem (hTc.compl_mem hA)
    have hAs := mem_split_self hAn hAc
    exact mem_of_mem_splitsOf hT' hTA ((hsplits _).1 (mem_splitsOf_of_mem hAs hA)) hAs
  · intro hA
    obtain ⟨hAn, hAc, -⟩ := (hTA A).1 hA
    have hAs := mem_split_self hAn hAc
    obtain ⟨A₀, hA₀, hA₀T⟩ := GS.mem_splitsOf_iff.1 ((hsplits _).2 (mem_splitsOf_of_mem hAs hA))
    rcases (GS.mem_split_iff hA₀).1 hAs with rfl | rfl
    · exact hA₀T
    · exact hTc.compl_mem hA₀T

end Nanuq.GT
