module

public import Nanuq.External.Gambette2012.Theorem2
public import Phylogenetics.Tree.SplitsEquivalence

/-!
# The splits of an unrooted phylogenetic tree

An unrooted phylogenetic tree of Gambette et al. (`External.Gambette2012.UnrootedNetwork.IsPhylogeneticTree`) is an
`X`-tree of the Splits Equivalence Theorem (`Phylogenetics.SplitsEquivalence.IsXTree`), and the sides of its splits are
those of the `X`-tree (`GT.isSplitOfTree_iff_mem_splitSides`).

* `GT.isSplitOfTree_compatible`: two sides of splits of the tree are compatible.
* `GT.isSplitOfTree_of_forall_compatible`: **a split compatible with every split of the tree is one of its splits.** A
  split `A | Aᶜ` that is not orients each split of the tree towards its side containing `A` or `Aᶜ`; this orientation
  is consistent, so it is the orientation of a vertex `w` (`Phylogenetics.SplitsEquivalence.exists_orient_eq`). Every
  branch at `w` then has its taxa on one side of `A | Aᶜ`; as `w` is a leaf or has three branches, `A` or `Aᶜ` is a
  single branch, the side of a split of the tree.

Helper declarations of `Nanuq/SplitSystems/Circular/GroveTrees.lean`, in the namespace `Nanuq.GT`.
-/

@[expose] public noncomputable section

open Finset
open External.Gambette2012 Phylogenetics.SplitsEquivalence
open scoped Classical

namespace Nanuq.GT

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {T : UnrootedNetwork (Fin n) X}

/-- The two ends of an edge of a tree are the two sides of the edge: a vertex is joined without the edge to exactly
one of them. -/
theorem reachable_iff_not {W : Type*} {G : SimpleGraph W} (hG : G.IsTree) {u v : W} (huv : G.Adj u v) (w : W) :
    (G.deleteEdges {s(u, v)}).Reachable v w ↔ ¬ (G.deleteEdges {s(u, v)}).Reachable u w := by
  constructor
  · exact fun hv hu => not_reachable_deleteEdges hG.2 huv (hu.trans hv.symm)
  · intro hu
    exact (hG.1.reachable_or_reachable_deleteEdges u v w).resolve_left hu

/-- The side of an edge at one end is the complement of the side at the other. -/
theorem reachable_iff_not' {W : Type*} {G : SimpleGraph W} (hG : G.IsTree) {u v : W} (huv : G.Adj u v) (w : W) :
    (G.deleteEdges {s(u, v)}).Reachable u w ↔ ¬ (G.deleteEdges {s(u, v)}).Reachable v w := by
  rw [reachable_iff_not hG huv w, not_not]

/-- The side of an edge at its other end is the complement. -/
theorem isSplitOfTree_compl (hT : T.IsPhylogeneticTree) {A : Finset X} (hA : UnrootedNetwork.IsSplitOfTree T A) :
    UnrootedNetwork.IsSplitOfTree T Aᶜ := by
  obtain ⟨u, v, huv, hA⟩ := hA
  refine ⟨v, u, huv.symm, fun x => ?_⟩
  rw [Sym2.eq_swap, reachable_iff_not hT.tree huv, mem_compl, hA x]

/-- **Two sides of splits of a tree are compatible**: for the sides of two edges pointing away from each other, which
are disjoint (`Phylogenetics.SplitsEquivalence.exists_far_sides`). -/
theorem isSplitOfTree_compatible (hT : T.IsPhylogeneticTree) {A B : Finset X}
    (hA : UnrootedNetwork.IsSplitOfTree T A) (hB : UnrootedNetwork.IsSplitOfTree T B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ := by
  obtain ⟨a, b, hab, hA⟩ := hA
  obtain ⟨c, d, hcd, hB⟩ := hB
  obtain ⟨u, v, t, t', hee, huv, hff, htt, hfar⟩ := exists_far_sides hT.tree hab hcd
  have hA' : (∀ x, x ∈ A ↔ (T.graph.deleteEdges {s(a, b)}).Reachable u (T.leaf x)) ∨
      ∀ x, x ∈ A ↔ ¬ (T.graph.deleteEdges {s(a, b)}).Reachable u (T.leaf x) := by
    rcases Sym2.eq_iff.1 hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hA
    · refine Or.inr fun x => (hA x).trans ?_
      rw [hee]
      exact reachable_iff_not hT.tree huv _
  have hB' : (∀ x, x ∈ B ↔ (T.graph.deleteEdges {s(c, d)}).Reachable t (T.leaf x)) ∨
      ∀ x, x ∈ B ↔ ¬ (T.graph.deleteEdges {s(c, d)}).Reachable t (T.leaf x) := by
    rcases Sym2.eq_iff.1 hff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hB
    · refine Or.inr fun x => (hB x).trans ?_
      rw [hff]
      exact reachable_iff_not hT.tree htt _
  have hf := fun x => hfar (T.leaf x)
  rcases hA' with hA' | hA' <;> rcases hB' with hB' | hB'
  · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hx hx' => hf x ⟨(hA' x).1 hx, (hB' x).1 hx'⟩)))
  · exact Or.inl fun x hx => (hB' x).2 fun h => hf x ⟨(hA' x).1 hx, h⟩
  · exact Or.inr (Or.inl fun x hx => (hA' x).2 fun h => hf x ⟨h, (hB' x).1 hx⟩)
  · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x => ?_)))
    by_contra hx
    simp only [mem_union, not_or] at hx
    exact hf x ⟨not_not.1 fun h => hx.1 ((hA' x).2 h), not_not.1 fun h => hx.2 ((hB' x).2 h)⟩

omit [DecidableEq X] in
/-- An unrooted phylogenetic tree is an `X`-tree: its vertices of degree at most two are its leaves. -/
theorem isXTree (hT : T.IsPhylogeneticTree) : IsXTree T.graph T.leaf := by
  refine ⟨hT.tree, fun v hv => ?_⟩
  rw [← degree_eq_ncard] at hv
  rcases hT.phylogenetic.degree v with h | h
  · omega
  · obtain ⟨x, rfl⟩ := (hT.phylogenetic.leaves v).1 h
    exact ⟨x, rfl⟩

omit [DecidableEq X] in
/-- **The sides of splits of the tree are those of the `X`-tree.** -/
theorem isSplitOfTree_iff_mem_splitSides (hT : T.IsPhylogeneticTree) (A : Finset X) :
    UnrootedNetwork.IsSplitOfTree T A ↔ (A : Set X) ∈ splitSides T.graph T.leaf := by
  constructor
  · rintro ⟨u, v, huv, hA⟩
    obtain ⟨x, hx⟩ := exists_label_branch (isXTree hT) huv.symm
    rw [Sym2.eq_swap] at hx
    refine ⟨s(u, v), huv, x, ?_⟩
    rw [edgeSide_eq_sideOf, ← sideOf_eq_of_reachable hx]
    ext y
    exact hA y
  · rintro ⟨e, he, x, hAe⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : T.graph.Adj a b := he
      rw [edgeSide_eq_sideOf] at hAe
      rcases hT.tree.1.reachable_or_reachable_deleteEdges a b (T.leaf x) with h | h
      · rw [← sideOf_eq_of_reachable h] at hAe
        exact ⟨a, b, hab, fun y => by rw [← Finset.mem_coe, hAe]; rfl⟩
      · rw [← sideOf_eq_of_reachable h] at hAe
        refine ⟨b, a, hab.symm, fun y => ?_⟩
        rw [← Finset.mem_coe, hAe, Sym2.eq_swap]
        rfl

omit [Fintype X] [DecidableEq X] in
/-- The side of an edge at an end `w`, or at the other end `m`, is the side of a split. -/
theorem isSplitOfTree_of_iff {A : Finset X} {w m : Fin n} (hm : T.graph.Adj w m)
    (h : (∀ x, x ∈ A ↔ (T.graph.deleteEdges {s(w, m)}).Reachable w (T.leaf x)) ∨
      ∀ x, x ∈ A ↔ (T.graph.deleteEdges {s(w, m)}).Reachable m (T.leaf x)) :
    UnrootedNetwork.IsSplitOfTree T A := by
  rcases h with h | h
  · exact ⟨w, m, hm, h⟩
  · exact ⟨m, w, hm.symm, fun x => by rw [Sym2.eq_swap]; exact h x⟩

/-- **A split compatible with every split of an unrooted phylogenetic tree is one of its splits.** If `A | Aᶜ` is
not, orient every split of the tree towards its side containing `A` or `Aᶜ`: exactly one side does, and two chosen
sides meet, else one of them would be `A`. This is the orientation of a vertex `w`
(`Phylogenetics.SplitsEquivalence.exists_orient_eq`), and every branch at `w` has its taxa in `A` or in `Aᶜ`. If `w` is
the leaf of a taxon `y`, its branch holds all the other taxa, and `A` is `{y}` or its complement. Otherwise `w` has
three branches, which hold all the taxa; one holds a taxon of `A`, another one of `Aᶜ`, and according to the side of the
third, `A` is the first branch or `Aᶜ` the second. In each case `A` is the side of an edge at `w`. -/
theorem isSplitOfTree_of_forall_compatible (hT : T.IsPhylogeneticTree) {A : Finset X} (hA : A.Nonempty)
    (hAc : Aᶜ.Nonempty)
    (hcomp : ∀ B, UnrootedNetwork.IsSplitOfTree T B → A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) :
    UnrootedNetwork.IsSplitOfTree T A := by
  by_contra hnot
  have hX := isXTree hT
  have hG := hT.tree
  set R : Fin n → Fin n → Fin n → Fin n → Prop := fun w m z => (T.graph.deleteEdges {s(w, m)}).Reachable z
    with hR
  set O : Set (Set X) := {B | B ∈ splitSides T.graph T.leaf ∧ ((A : Set X) ⊆ B ∨ ((Aᶜ : Finset X) : Set X) ⊆ B)}
  have hF : ∀ B ∈ splitSides T.graph T.leaf, UnrootedNetwork.IsSplitOfTree T B.toFinset := fun B hB =>
    (isSplitOfTree_iff_mem_splitSides hT _).2 (by rwa [Set.coe_toFinset])
  have htotal : ∀ B ∈ splitSides T.graph T.leaf, B ∈ O ∨ Bᶜ ∈ O := by
    intro B hB
    have hBc : Bᶜ ∈ splitSides T.graph T.leaf := by
      have := (isSplitOfTree_iff_mem_splitSides hT _).1 (isSplitOfTree_compl hT (hF B hB))
      rwa [coe_compl, Set.coe_toFinset] at this
    rcases hcomp _ (hF B hB) with h | h | h | h
    · exact Or.inl ⟨hB, Or.inl fun x hx => by simpa using h hx⟩
    · refine Or.inr ⟨hBc, Or.inr fun x hx hxB => ?_⟩
      simp only [coe_compl, Set.mem_compl_iff, mem_coe] at hx
      exact hx (h (by simpa using hxB))
    · refine Or.inr ⟨hBc, Or.inl fun x hx hxB => ?_⟩
      exact disjoint_left.1 h hx (by simpa using hxB)
    · refine Or.inl ⟨hB, Or.inr fun x hx => ?_⟩
      simp only [coe_compl, Set.mem_compl_iff, mem_coe] at hx
      have : x ∈ A ∪ B.toFinset := h ▸ mem_univ x
      simpa [hx] using this
  have hinter : ∀ B ∈ O, ∀ B' ∈ O, (B ∩ B').Nonempty := by
    have key : ∀ B ∈ splitSides T.graph T.leaf, ∀ B', (A : Set X) ⊆ B → ((Aᶜ : Finset X) : Set X) ⊆ B' →
        (B ∩ B').Nonempty := by
      intro B hB B' h₁ h₂
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hBA : B = A := by
        refine (Set.Subset.antisymm (fun x hxB => ?_) h₁)
        by_contra hxA
        exact (Set.eq_empty_iff_forall_notMem.1 hne) x ⟨hxB, h₂ (by simpa using hxA)⟩
      exact hnot ((isSplitOfTree_iff_mem_splitSides hT A).2 (hBA ▸ hB))
    intro B hBO B' hB'O
    obtain ⟨hB, hB₁⟩ : B ∈ splitSides T.graph T.leaf ∧ _ := hBO
    obtain ⟨hB', hB'₁⟩ : B' ∈ splitSides T.graph T.leaf ∧ _ := hB'O
    rcases hB₁ with hB₁ | hB₁ <;> rcases hB'₁ with hB'₁ | hB'₁
    · obtain ⟨x, hx⟩ := hA
      exact ⟨x, hB₁ hx, hB'₁ hx⟩
    · exact key B hB B' hB₁ hB'₁
    · rw [Set.inter_comm]
      exact key B' hB' B hB'₁ hB₁
    · obtain ⟨x, hx⟩ := hAc
      exact ⟨x, hB₁ hx, hB'₁ hx⟩
  obtain ⟨w, hw⟩ := exists_orient_eq hX (fun B hB => (show B ∈ splitSides T.graph T.leaf ∧ _ from hB).1) hinter
    htotal
  -- every branch at `w` has its taxa on one side
  have hside : ∀ m, T.graph.Adj w m → (∀ y, R w m m (T.leaf y) → y ∉ A) ∨ ∀ y, R w m m (T.leaf y) → y ∈ A := by
    intro m hm
    have hmem : sideOf T.graph T.leaf s(w, m) w ∈ O := hw ▸ sideOf_mem_orient hm w
    rcases hmem.2 with h | h
    · refine Or.inl fun y hy hyA => ?_
      exact (reachable_iff_not hG hm _).1 hy (h (by simpa using hyA))
    · refine Or.inr fun y hy => ?_
      by_contra hyA
      exact (reachable_iff_not hG hm _).1 hy (h (by simpa using hyA))
  -- every taxon not at `w` is in a branch at `w`
  have hcover : ∀ y, T.leaf y ≠ w → ∃ m, T.graph.Adj w m ∧ R w m m (T.leaf y) := fun y hy =>
    hG.1.exists_adj_reachable_deleteEdges (Ne.symm hy)
  rcases hT.phylogenetic.degree w with h3 | h1
  · -- three branches
    have hnl : ∀ y, T.leaf y ≠ w := fun y hy => by
      have := (hT.phylogenetic.leaves w).2 ⟨y, hy⟩
      omega
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hAc
    rw [mem_compl] at hb
    obtain ⟨m₁, hm₁, ha₁⟩ := hcover a (hnl a)
    obtain ⟨m₂, hm₂, hb₂⟩ := hcover b (hnl b)
    have hA₁ : ∀ y, R w m₁ m₁ (T.leaf y) → y ∈ A := (hside m₁ hm₁).resolve_left fun h => h a ha₁ ha
    have hA₂ : ∀ y, R w m₂ m₂ (T.leaf y) → y ∉ A := (hside m₂ hm₂).resolve_right fun h => hb (h b hb₂)
    have h12 : m₁ ≠ m₂ := by
      rintro rfl
      exact hA₂ a ha₁ ha
    have hcard : (T.graph.neighborFinset w).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact h3
    have hlt : ({m₁, m₂} : Finset (Fin n)).card < (T.graph.neighborFinset w).card := by
      rw [hcard]
      exact lt_of_le_of_lt (card_insert_le _ _) (by simp)
    obtain ⟨m₃, hm₃, hm₃'⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hm₃'
    rw [SimpleGraph.mem_neighborFinset] at hm₃
    have hthree : ∀ m, T.graph.Adj w m → m = m₁ ∨ m = m₂ ∨ m = m₃ := by
      intro m hm
      by_contra hc
      simp only [not_or] at hc
      have hsub : ({m₁, m₂, m₃, m} : Finset (Fin n)) ⊆ T.graph.neighborFinset w := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl | rfl
        · exact hm₁
        · exact hm₂
        · exact hm₃
        · exact hm
      have := card_le_card hsub
      rw [hcard, card_insert_of_notMem (by simp [h12, Ne.symm hm₃'.1, Ne.symm hc.1]),
        card_insert_of_notMem (by simp [Ne.symm hm₃'.2, Ne.symm hc.2.1]),
        card_insert_of_notMem (by simp [Ne.symm hc.2.2]), card_singleton] at this
      omega
    have hin : ∀ y, ∃ m, (m = m₁ ∨ m = m₂ ∨ m = m₃) ∧ R w m m (T.leaf y) := fun y => by
      obtain ⟨m, hm, hy⟩ := hcover y (hnl y)
      exact ⟨m, hthree m hm, hy⟩
    rcases hside m₃ hm₃ with h₃ | h₃
    · -- `A` is the branch of `m₁`
      refine hnot (isSplitOfTree_of_iff hm₁ (Or.inr fun y => (show y ∈ A ↔ R w m₁ m₁ (T.leaf y) from
        ⟨fun hy => ?_, hA₁ y⟩)))
      obtain ⟨m, hm, hym⟩ := hin y
      rcases hm with rfl | rfl | rfl
      · exact hym
      · exact absurd hy (hA₂ y hym)
      · exact absurd hy (h₃ y hym)
    · -- `Aᶜ` is the branch of `m₂`
      refine hnot (isSplitOfTree_of_iff hm₂ (Or.inl fun y => ?_))
      change y ∈ A ↔ R w m₂ w (T.leaf y)
      rw [show R w m₂ w (T.leaf y) ↔ _ from reachable_iff_not' hG hm₂ _]
      refine ⟨fun hy hy₂ => hA₂ y hy₂ hy, fun hy => ?_⟩
      obtain ⟨m, hm, hym⟩ := hin y
      rcases hm with rfl | rfl | rfl
      · exact hA₁ y hym
      · exact absurd hym hy
      · exact h₃ y hym
  · -- the leaf of a taxon `y₀`
    obtain ⟨y₀, hy₀⟩ := (hT.phylogenetic.leaves w).1 h1
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at h1
    obtain ⟨m₀, hm₀, huniq⟩ := h1
    have hfar : ∀ y, R w m₀ m₀ (T.leaf y) ↔ y ≠ y₀ := by
      intro y
      constructor
      · rintro hy rfl
        rw [hy₀] at hy
        exact not_reachable_deleteEdges hG.2 hm₀ hy.symm
      · intro hy
        obtain ⟨m, hm, hym⟩ := hcover y (fun h' => hy (hT.phylogenetic.leaf_injective (h'.trans hy₀.symm)))
        rwa [← huniq m hm]
    rcases hside m₀ hm₀ with h | h
    · refine hnot (isSplitOfTree_of_iff hm₀ (Or.inl fun y => ?_))
      change y ∈ A ↔ R w m₀ w (T.leaf y)
      rw [show R w m₀ w (T.leaf y) ↔ ¬ R w m₀ m₀ (T.leaf y) from reachable_iff_not' hG hm₀ _, hfar, not_not]
      constructor
      · intro hy
        by_contra hne
        exact h y ((hfar y).2 hne) hy
      · rintro rfl
        obtain ⟨a, ha⟩ := hA
        by_contra hy
        exact h a ((hfar a).2 fun h' => hy (h' ▸ ha)) ha
    · refine hnot (isSplitOfTree_of_iff hm₀ (Or.inr fun y => ?_))
      change y ∈ A ↔ R w m₀ m₀ (T.leaf y)
      rw [hfar]
      constructor
      · intro hy hyy
        obtain ⟨b, hb⟩ := hAc
        rw [mem_compl] at hb
        by_cases hb0 : b = y₀
        · exact hb (by rw [hb0, ← hyy]; exact hy)
        · exact hb (h b ((hfar b).2 hb0))
      · exact fun hy => h y ((hfar y).2 hy)

end Nanuq.GT
