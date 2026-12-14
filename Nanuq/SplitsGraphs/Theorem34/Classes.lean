module

public import Nanuq.SplitsGraphs.CycleSplits
public import Nanuq.SplitsGraphs.NetworkSplits
public import Nanuq.SplitsGraphs.PlaneSplitsGraph

/-!
# Theorem 34: the cut splits, the cycle splits, and the cycles they come from

Facts on `𝒮(N⁻)` used by the proof of Theorem 34 (`Nanuq/SplitsGraphs/Theorem34.lean`).

* `Nanuq.T34.mem_compatibleSplits_iff`, `Nanuq.T34.mem_incompatibleSplits_iff`: by Lemma 26, `S_c` is the set of cut
  splits, and `S_i` the set of cycle splits of the cycles of size at least `4` (lines 1583-1585).
* `Nanuq.T34.rel_of_isCycleSplitAt`: **the incompatibility graph on the splits of one cycle is connected**: the split
  (eq:s1) with index `1` and the split (eq:s2) with index `m - 2` are incompatible, every split (eq:s1) is incompatible
  with the second, and every split (eq:s2) with the first (`lemma32_compatible`).
* `Nanuq.T34.exists_isCutSplit_sep`: **a cut split separates the splits of two cycles**: a split compatible with all the
  splits of a cycle `C` of size `m ≥ 4` has a side inside a block `X_k` of `C`, and `X_k | X ∖ X_k` is a cut split, with
  every split of `C` having a side in `X ∖ X_k`.
-/

public section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.T34

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Splits with a given side -/

/-- The split with the side `A`. -/
def mkSplit (A : Finset X) (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : Split X := ⟨{A, Aᶜ}, A, h₁, h₂, rfl⟩

/-- `A` is a side of the split with the side `A`. -/
theorem mem_mkSplit {A : Finset X} (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : A ∈ (mkSplit A h₁ h₂).val :=
  mem_insert_self _ _

/-- `Aᶜ` is a side of the split with the side `A`. -/
theorem compl_mem_mkSplit {A : Finset X} (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : Aᶜ ∈ (mkSplit A h₁ h₂).val :=
  mem_insert_of_mem (mem_singleton_self _)

/-- The complement of a side is a side. -/
theorem compl_mem_val {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val := by
  obtain ⟨C, -, -, hC⟩ := s.2
  rw [hC, mem_insert, mem_singleton] at hA ⊢
  rcases hA with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (compl_compl _)

/-- A side is one of two sets. -/
theorem mem_val_iff {s : Split X} {A D : Finset X} (hA : A ∈ s.val) : D ∈ s.val ↔ D = A ∨ D = Aᶜ := by
  obtain ⟨C, -, -, hC⟩ := s.2
  rw [hC, mem_insert, mem_singleton] at hA ⊢
  rcases hA with rfl | rfl
  · rfl
  · rw [compl_compl, or_comm]

/-! ### `S_c` and `S_i` -/

variable {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}

section Classes

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
include hN hBin hLevel

/-- **`S_c` is the set of cut splits**: a cut split is compatible with every split of `𝒮(N⁻)`, since an incompatible
pair consists of cycle splits (Lemma 27), and cut splits are no cycle splits; a split compatible with every split of
`𝒮(N⁻)` is the split of a cut edge on every tree of the grove (Lemma 26). -/
theorem mem_compatibleSplits_iff (s : Split X) :
    s ∈ compatibleSplits (minusSplits N : Set (Split X)) ↔ IsCutSplit N s := by
  constructor
  · rintro ⟨hs, hall⟩
    obtain ⟨c⟩ := nonempty_parentChoice hN
    have h32 := (lemma26 hN hBin hLevel hs).out 3 2
    exact ⟨c, h32.1 hall c⟩
  · intro hcut
    have hs := mem_minusSplits_of_isCycleSplit_or_isCutSplit (N := N) (Or.inr hcut)
    refine ⟨hs, fun t ht => ?_⟩
    by_contra hinc
    obtain ⟨-, -, e, -, c, -, -, -, hI, -⟩ := lemma27_imp hN hBin hLevel hs ht hinc
    exact (isCycleSplit_iff_not_isCutSplit hN hBin hLevel hs).1 ⟨c, e, hI⟩ hcut

/-- **`S_i` is the set of the cycle splits of the cycles of size at least `4`**: a split incompatible with another is
the split of a cycle edge of a cycle (Lemma 27), of size at least `4` since the cycle edges of smaller cycles give no
splits of cycle edges (`not_inducesCycleEdge_of_small`); a cycle split is incompatible with another
(`exists_incompatible_of_isCycleSplit`). -/
theorem mem_incompatibleSplits_iff (s : Split X) :
    s ∈ incompatibleSplits (minusSplits N : Set (Split X)) ↔ ∃ h ∈ bigCycles N, IsCycleSplitAt N h s := by
  constructor
  · rintro ⟨hs, t, ht, hinc⟩
    obtain ⟨h, hC, e, -, c, -, he, -, hI, -⟩ := lemma27_imp hN hBin hLevel hs ht hinc
    have h4 : 4 ≤ minusCycleSize N h := by
      by_contra hlt
      exact not_inducesCycleEdge_of_small hN hBin hLevel hC (by omega) he c s hI
    exact ⟨h, mem_filter.2 ⟨mem_univ _, hC, h4⟩, c, e, he, hI⟩
  · rintro ⟨h, -, c, e, -, hI⟩
    have hcyc : IsCycleSplit N s := ⟨c, e, hI⟩
    obtain ⟨t, ht, hinc⟩ := exists_incompatible_of_isCycleSplit hN hBin hLevel hcyc
    exact ⟨mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inl hcyc), t,
      mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inl ht), hinc⟩

end Classes

/-! ### The splits of one cycle -/

section Cycle

variable {h : V} {m : ℕ} [NeZero m] {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E}

omit [NeZero m] in
/-- A union of blocks of a partition: a block of the union lies in it, a block outside it is disjoint from it. -/
private theorem disjoint_block {B : Fin m → Finset X} (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (K : Fin m → Prop) {Y : Finset X} (hY : ∀ x, x ∈ Y ↔ ∃ l, K l ∧ x ∈ B l) {D : Finset X} :
    (Disjoint D Y → ∀ l, K l → Disjoint D (B l)) ∧ (Disjoint D Yᶜ → ∀ l, ¬ K l → Disjoint D (B l)) := by
  refine ⟨fun hD l hl => disjoint_left.2 fun x hxD hxB => disjoint_left.1 hD hxD ?_,
    fun hD l hl => disjoint_left.2 fun x hxD hxB => disjoint_left.1 hD hxD ?_⟩
  · exact (hY x).2 ⟨l, hl, hxB⟩
  · rw [mem_compl, hY]
    rintro ⟨l', hl', hxB'⟩
    by_cases hll : l = l'
    · exact hl (hll ▸ hl')
    · exact disjoint_left.1 (hdisj l l' hll) hxB hxB'

omit [NeZero m] in
/-- The combinatorics of the blocks: if each block meets one of the sets `C`, `Cᶜ` (the predicates `P` and `Q`), `C`
meets `X_0`, and the split `C | Cᶜ` is compatible with the splits (eq:s1) and (eq:s2) of the cycle, then `C` or `Cᶜ`
meets a single block. -/
private theorem comb (hm : 4 ≤ m) (P Q : Fin m → Prop) (hPQ : ∀ l, P l ∨ Q l) (hP0 : P ⟨0, by omega⟩)
    (hL : ∀ i, 1 ≤ i → i ≤ m - 3 → (∀ l, P l → l.val ≤ i) ∨ (∀ l, P l → ¬ l.val ≤ i) ∨
      (∀ l, Q l → l.val ≤ i) ∨ (∀ l, Q l → ¬ l.val ≤ i))
    (hU : ∀ j, 2 ≤ j → j ≤ m - 2 → (∀ l, P l → (l.val = 0 ∨ j < l.val)) ∨
      (∀ l, P l → ¬ (l.val = 0 ∨ j < l.val)) ∨ (∀ l, Q l → (l.val = 0 ∨ j < l.val)) ∨
      (∀ l, Q l → ¬ (l.val = 0 ∨ j < l.val))) :
    (∀ l l', P l → P l' → l = l') ∨ (∀ l l', Q l → Q l' → l = l') := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p₁, p₂, hp₁, hp₂, hp⟩, ⟨q₁, q₂, hq₁, hq₂, hq⟩⟩ := hcon
  have hpq : p₁.val ≠ p₂.val := fun h => hp (Fin.ext h)
  have hqq : q₁.val ≠ q₂.val := fun h => hq (Fin.ext h)
  have f1 := hPQ ⟨1, by omega⟩
  have f2 := hPQ ⟨2, by omega⟩
  have fl := hPQ ⟨m - 1, by omega⟩
  have hU' := hU (m - 2) (by omega) le_rfl
  rcases hL 1 le_rfl (by omega) with h | h | h | h
  · have hp₁' := h _ hp₁
    have hp₂' := h _ hp₂
    have h2 : Q ⟨2, by omega⟩ := f2.resolve_left fun h' => by have := h _ h'; simp at this
    have hl : Q ⟨m - 1, by omega⟩ := fl.resolve_left fun h' => by have := h _ h'; simp at this; omega
    rcases hU' with h' | h' | h' | h'
    · have := h' _ hp₁; have := h' _ hp₂; omega
    · exact h' _ hP0 (Or.inl rfl)
    · have := h' _ h2; simp at this; omega
    · exact h' _ hl (Or.inr (by simp; omega))
  · exact h _ hP0 (Nat.zero_le _)
  · have hq₁' := h _ hq₁
    have hq₂' := h _ hq₂
    have h2 : P ⟨2, by omega⟩ := f2.resolve_right fun h' => by have := h _ h'; simp at this
    rcases hU' with h' | h' | h' | h'
    · have := h' _ h2; simp at this; omega
    · exact h' _ hP0 (Or.inl rfl)
    · have := h' _ hq₁; have := h' _ hq₂; omega
    · have := h' _ hq₁; have := h' _ hq₂; omega
  · have hq₁' := h _ hq₁
    have hq₂' := h _ hq₂
    have h1 : P ⟨1, by omega⟩ := f1.resolve_right fun h' => by have := h _ h'; simp at this
    rcases hU' with h' | h' | h' | h'
    · have := h' _ h1; simp at this; omega
    · exact h' _ hP0 (Or.inl rfl)
    · have := h' _ hq₁; have := h' _ hq₂; omega
    · have hq₁'' := h' _ hq₁
      have hq₂'' := h' _ hq₂
      have hl : P ⟨m - 1, by omega⟩ := fl.resolve_right fun h'' => h' _ h'' (Or.inr (by simp; omega))
      rcases lt_or_gt_of_ne hqq with hlt | hlt
      · rcases hL q₁.val (by omega) (by omega) with k | k | k | k
        · have := k _ hl; simp at this; omega
        · exact k _ hP0 (by simp)
        · have := k _ hq₂; omega
        · exact k _ hq₁ le_rfl
      · rcases hL q₂.val (by omega) (by omega) with k | k | k | k
        · have := k _ hl; simp at this; omega
        · exact k _ hP0 (by simp)
        · have := k _ hq₁; omega
        · exact k _ hq₂ le_rfl

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hC : IsMinusCycle N h)
  (hm : minusCycleSize N h = m) (h4 : 4 ≤ m) (hO : CycleOrder N h m b P t)
include hN hBin hLevel hC hm h4 hO

/-- **The incompatibility graph on the splits of one cycle is connected**: a relation `R` on splits, symmetric,
transitive through the splits of the cycle, and holding between incompatible splits of the cycle, holds between any two
splits of the cycle. The split (eq:s1) with index `1` and the split (eq:s2) with index `m - 2` are incompatible; each
split (eq:s1) is incompatible with the second, each split (eq:s2) with the first (`lemma32_compatible`, incompatible
exactly when `i < j`). -/
theorem rel_of_isCycleSplitAt (R : Split X → Split X → Prop) (hsymm : ∀ s s', R s s' → R s' s)
    (htrans : ∀ s s' s'', IsCycleSplitAt N h s' → R s s' → R s' s'' → R s s'')
    (hinc : ∀ s s', IsCycleSplitAt N h s → IsCycleSplitAt N h s' → ¬ s.Compatible s' → R s s') {s s' : Split X}
    (hs : IsCycleSplitAt N h s) (hs' : IsCycleSplitAt N h s') : R s s' := by
  obtain ⟨hne, hdisj, hcov⟩ := (lemma32_blocks hN hBin hLevel hC hm h4 hO).imp_right fun h => h.imp_right And.left
  set B := fun l => cycleBlock N h (b l)
  have hsplits := lemma32_splits hN hBin hLevel hC hm h4 hO
  have hcomp := lemma32_compatible hN hBin hLevel hC hm h4 hO
  -- the split (eq:s1) with index `1`
  have hL₁ : (lowerUnion B 1).Nonempty := by
    obtain ⟨x, hx⟩ := hne ⟨0, by omega⟩
    exact ⟨x, mem_filter.2 ⟨mem_univ _, ⟨0, by omega⟩, Nat.zero_le _, hx⟩⟩
  have hL₂ : (lowerUnion B 1)ᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := hne ⟨m - 1, by omega⟩
    refine ⟨x, mem_compl.2 fun hx' => ?_⟩
    obtain ⟨-, l, hl, hxl⟩ := mem_filter.1 hx'
    have hne' : (⟨m - 1, by omega⟩ : Fin m) ≠ l := fun he => by rw [← he] at hl; simp at hl; omega
    exact disjoint_left.1 (hdisj _ _ hne') hx hxl
  set L := mkSplit (lowerUnion B 1) hL₁ hL₂
  have hLm : lowerUnion B 1 ∈ L.val := mem_mkSplit _ _
  have hLc : IsCycleSplitAt N h L := (hsplits L).2 (Or.inl ⟨1, le_rfl, by omega, hLm⟩)
  -- the split (eq:s2) with index `m - 2`
  have hU₁ : (upperUnion B (m - 2)).Nonempty := by
    obtain ⟨x, hx⟩ := hne ⟨0, by omega⟩
    exact ⟨x, mem_filter.2 ⟨mem_univ _, ⟨0, by omega⟩, Or.inl rfl, hx⟩⟩
  have hU₂ : (upperUnion B (m - 2))ᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := hne ⟨1, by omega⟩
    refine ⟨x, mem_compl.2 fun hx' => ?_⟩
    obtain ⟨-, l, hl, hxl⟩ := mem_filter.1 hx'
    have hne' : (⟨1, by omega⟩ : Fin m) ≠ l := fun he => by rw [← he] at hl; simp at hl; omega
    exact disjoint_left.1 (hdisj _ _ hne') hx hxl
  set U := mkSplit (upperUnion B (m - 2)) hU₁ hU₂
  have hUm : upperUnion B (m - 2) ∈ U.val := mem_mkSplit _ _
  have hUc : IsCycleSplitAt N h U := (hsplits U).2 (Or.inr ⟨m - 2, by omega, le_rfl, hUm⟩)
  have hLU : R L U := hinc L U hLc hUc
    ((hcomp.2.2.1 1 (m - 2) le_rfl (by omega) (by omega) le_rfl L U hLm hUm).2 (by omega))
  -- every split of the cycle is related to `L`
  have key : ∀ s, IsCycleSplitAt N h s → R s L := by
    intro s hs
    rcases (hsplits s).1 hs with ⟨i, hi, hi', hsi⟩ | ⟨j, hj, hj', hsj⟩
    · have hsU : R s U := hinc s U hs hUc
        ((hcomp.2.2.1 i (m - 2) hi hi' (by omega) le_rfl s U hsi hUm).2 (by omega))
      exact htrans s U L hUc hsU (hsymm _ _ hLU)
    · exact hsymm _ _ (hinc L s hLc hs ((hcomp.2.2.1 1 j le_rfl (by omega) hj hj' L s hLm hsj).2 (by omega)))
  exact htrans s L s' hLc (key s hs) (hsymm _ _ (key s' hs'))

/-- **A split compatible with the splits of a cycle has a side inside a block**: the blocks met by a side `C` and by
`Cᶜ`, read against the splits (eq:s1) and (eq:s2), cannot both be two or more (`comb`). -/
theorem exists_subset_block {s' : Split X} (hcomp : ∀ s, IsCycleSplitAt N h s → s.Compatible s') :
    ∃ k, ∃ D ∈ s'.val, D ⊆ cycleBlock N h (b k) := by
  obtain ⟨hne, hdisj, hcov⟩ := (lemma32_blocks hN hBin hLevel hC hm h4 hO).imp_right fun h => h.imp_right And.left
  set B := fun l => cycleBlock N h (b l)
  have hsplits := lemma32_splits hN hBin hLevel hC hm h4 hO
  obtain ⟨C, hCne, hCcne, hC'⟩ := s'.2
  have hCm : C ∈ s'.val := by rw [hC']; exact mem_insert_self _ _
  have hCcm : Cᶜ ∈ s'.val := compl_mem_val hCm
  -- the four disjunctions for a split of the cycle with side `⋃_{K l} X_l`
  have four : ∀ (K : Fin m → Prop) (s : Split X) (Y : Finset X), (∀ x, x ∈ Y ↔ ∃ l, K l ∧ x ∈ B l) →
      IsCycleSplitAt N h s → Y ∈ s.val →
      (∀ l, ¬ Disjoint C (B l) → K l) ∨ (∀ l, ¬ Disjoint C (B l) → ¬ K l) ∨
        (∀ l, ¬ Disjoint Cᶜ (B l) → K l) ∨ (∀ l, ¬ Disjoint Cᶜ (B l) → ¬ K l) := by
    intro K s Y hYK hs hY
    obtain ⟨A, hA, D, hD, hAD⟩ := hcomp s hs
    have hd := disjoint_block hdisj K hYK (D := D)
    rcases (mem_val_iff hY).1 hA with rfl | rfl <;> rcases (mem_val_iff hCm).1 hD with rfl | rfl
    · exact Or.inr (Or.inl fun l hl hK => hl ((hd.1 hAD.symm l hK)))
    · exact Or.inr (Or.inr (Or.inr fun l hl hK => hl ((hd.1 hAD.symm l hK))))
    · exact Or.inl fun l hl => by_contra fun hK => hl (hd.2 hAD.symm l hK)
    · exact Or.inr (Or.inr (Or.inl fun l hl => by_contra fun hK => hl (hd.2 hAD.symm l hK)))
  have hL : ∀ i, 1 ≤ i → i ≤ m - 3 → (∀ l, ¬ Disjoint C (B l) → l.val ≤ i) ∨
      (∀ l, ¬ Disjoint C (B l) → ¬ l.val ≤ i) ∨ (∀ l, ¬ Disjoint Cᶜ (B l) → l.val ≤ i) ∨
      (∀ l, ¬ Disjoint Cᶜ (B l) → ¬ l.val ≤ i) := by
    intro i hi hi'
    have h₁ : (lowerUnion B i).Nonempty := by
      obtain ⟨x, hx⟩ := hne ⟨0, by omega⟩
      exact ⟨x, mem_filter.2 ⟨mem_univ _, ⟨0, by omega⟩, Nat.zero_le _, hx⟩⟩
    have h₂ : (lowerUnion B i)ᶜ.Nonempty := by
      obtain ⟨x, hx⟩ := hne ⟨m - 1, by omega⟩
      refine ⟨x, mem_compl.2 fun hx' => ?_⟩
      obtain ⟨-, l, hl, hxl⟩ := mem_filter.1 hx'
      have hne' : (⟨m - 1, by omega⟩ : Fin m) ≠ l := fun he => by rw [← he] at hl; simp at hl; omega
      exact disjoint_left.1 (hdisj _ _ hne') hx hxl
    exact four (fun l => l.val ≤ i) _ _ (fun x => by simp [lowerUnion])
      ((hsplits _).2 (Or.inl ⟨i, hi, hi', mem_mkSplit h₁ h₂⟩)) (mem_mkSplit h₁ h₂)
  have hU : ∀ j, 2 ≤ j → j ≤ m - 2 → (∀ l, ¬ Disjoint C (B l) → (l.val = 0 ∨ j < l.val)) ∨
      (∀ l, ¬ Disjoint C (B l) → ¬ (l.val = 0 ∨ j < l.val)) ∨
      (∀ l, ¬ Disjoint Cᶜ (B l) → (l.val = 0 ∨ j < l.val)) ∨
      (∀ l, ¬ Disjoint Cᶜ (B l) → ¬ (l.val = 0 ∨ j < l.val)) := by
    intro j hj hj'
    have h₁ : (upperUnion B j).Nonempty := by
      obtain ⟨x, hx⟩ := hne ⟨0, by omega⟩
      exact ⟨x, mem_filter.2 ⟨mem_univ _, ⟨0, by omega⟩, Or.inl rfl, hx⟩⟩
    have h₂ : (upperUnion B j)ᶜ.Nonempty := by
      obtain ⟨x, hx⟩ := hne ⟨1, by omega⟩
      refine ⟨x, mem_compl.2 fun hx' => ?_⟩
      obtain ⟨-, l, hl, hxl⟩ := mem_filter.1 hx'
      have hne' : (⟨1, by omega⟩ : Fin m) ≠ l := fun he => by rw [← he] at hl; simp at hl; omega
      exact disjoint_left.1 (hdisj _ _ hne') hx hxl
    exact four (fun l => l.val = 0 ∨ j < l.val) _ _ (fun x => by simp [upperUnion])
      ((hsplits _).2 (Or.inr ⟨j, hj, hj', mem_mkSplit h₁ h₂⟩)) (mem_mkSplit h₁ h₂)
  -- every block meets `C` or `Cᶜ`
  have hPQ : ∀ l, ¬ Disjoint C (B l) ∨ ¬ Disjoint Cᶜ (B l) := by
    intro l
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := hne l
    by_cases hxC : x ∈ C
    · exact disjoint_left.1 hcon.1 hxC hx
    · exact disjoint_left.1 hcon.2 (mem_compl.2 hxC) hx
  -- a side meeting a single block lies in it
  have inside : ∀ D : Finset X, D.Nonempty → (∀ l l', ¬ Disjoint D (B l) → ¬ Disjoint D (B l') → l = l') →
      ∃ k, D ⊆ B k := by
    intro D ⟨x, hx⟩ hone
    obtain ⟨k, hk⟩ := hcov x
    refine ⟨k, fun y hy => ?_⟩
    obtain ⟨l, hl⟩ := hcov y
    rwa [hone k l (not_disjoint_iff.2 ⟨x, hx, hk⟩) (not_disjoint_iff.2 ⟨y, hy, hl⟩)]
  have finish : (∀ l l', ¬ Disjoint C (B l) → ¬ Disjoint C (B l') → l = l') ∨
      (∀ l l', ¬ Disjoint Cᶜ (B l) → ¬ Disjoint Cᶜ (B l') → l = l') → ∃ k, ∃ D ∈ s'.val, D ⊆ B k := by
    rintro (h | h)
    · obtain ⟨k, hk⟩ := inside C hCne h
      exact ⟨k, C, hCm, hk⟩
    · obtain ⟨k, hk⟩ := inside Cᶜ hCcne h
      exact ⟨k, Cᶜ, hCcm, hk⟩
  rcases hPQ ⟨0, by omega⟩ with h0 | h0
  · exact finish (comb h4 _ _ hPQ h0 hL hU)
  · refine finish (comb h4 _ _ (fun l => (hPQ l).symm) h0 (fun i hi hi' => ?_) (fun j hj hj' => ?_)).symm
    · rcases hL i hi hi' with k | k | k | k
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr k))
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
    · rcases hU j hj hj' with k | k | k | k
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr k))
      · exact Or.inl k
      · exact Or.inr (Or.inl k)

/-- **A block of a cycle is a side of a cut split**, and every split of the cycle has a side outside it: the taxa
attached at one vertex of the cycle are the side of the cut edge leaving the cycle there
(`Nanuq.GS.mem_splitsOf_treeOfBlobs_of_side`, `isCutSplit_iff`); a split of the cycle has the side of its blocks that
misses the block. -/
theorem exists_isCutSplit_block (k : Fin m) :
    ∃ sc : Split X, cycleBlock N h (b k) ∈ sc.val ∧ IsCutSplit N sc ∧
      ∀ s, IsCycleSplitAt N h s → ∃ D ∈ s.val, D ⊆ (cycleBlock N h (b k))ᶜ := by
  obtain ⟨hne, hdisj, hcov⟩ := (lemma32_blocks hN hBin hLevel hC hm h4 hO).imp_right fun h => h.imp_right And.left
  set B := fun l => cycleBlock N h (b l)
  have h₁ : (B k).Nonempty := hne k
  have h₂ : (B k)ᶜ.Nonempty := by
    obtain ⟨l, hl⟩ : ∃ l : Fin m, l ≠ k := by
      by_cases hk : k.val = 0
      · exact ⟨⟨1, by omega⟩, fun he => by rw [← he] at hk; simp at hk⟩
      · exact ⟨⟨0, by omega⟩, fun he => hk (by rw [← he])⟩
    obtain ⟨x, hx⟩ := hne l
    exact ⟨x, mem_compl.2 fun hx' => disjoint_left.1 (hdisj _ _ hl) hx hx'⟩
  refine ⟨mkSplit (B k) h₁ h₂, mem_mkSplit _ _, ?_, fun s hs => ?_⟩
  · rw [isCutSplit_iff hN hBin hLevel]
    have hO' : GS.CycleOrder N h m b P t :=
      ⟨hO.base, hO.walk, hO.cover, hO.arc_last, hO.arc_mem, hO.ne_of_mem, hO.eq_of_mem, hO.inj, hO.attach⟩
    refine hO'.mem_splitsOf_treeOfBlobs_of_side hN hBin hLevel hC.1 (fun l => l = k) (A := B k) (fun x => ?_)
      (mem_mkSplit _ _) (Or.inl fun l l' hl hl' => hl.trans hl'.symm)
    simp [B, cycleBlock]
  · rcases (lemma32_splits hN hBin hLevel hC hm h4 hO s).1 hs with ⟨i, -, -, hsi⟩ | ⟨j, -, -, hsj⟩
    · have hd := disjoint_block hdisj (fun l => l.val ≤ i) (Y := lowerUnion B i) (fun x => by simp [lowerUnion, B])
        (D := lowerUnion B i)
      by_cases hk : k.val ≤ i
      · refine ⟨_, compl_mem_val hsi, fun x hx => mem_compl.2 fun hxk => mem_compl.1 hx ?_⟩
        exact mem_filter.2 ⟨mem_univ _, k, hk, hxk⟩
      · refine ⟨_, hsi, fun x hx => mem_compl.2 fun hxk => ?_⟩
        exact disjoint_left.1 (hd.2 disjoint_compl_right k hk) hx hxk
    · have hd := disjoint_block hdisj (fun l => l.val = 0 ∨ j < l.val) (Y := upperUnion B j)
        (fun x => by simp [upperUnion, B]) (D := upperUnion B j)
      by_cases hk : k.val = 0 ∨ j < k.val
      · refine ⟨_, compl_mem_val hsj, fun x hx => mem_compl.2 fun hxk => mem_compl.1 hx ?_⟩
        exact mem_filter.2 ⟨mem_univ _, k, hk, hxk⟩
      · refine ⟨_, hsj, fun x hx => mem_compl.2 fun hxk => ?_⟩
        exact disjoint_left.1 (hd.2 disjoint_compl_right k hk) hx hxk

end Cycle

end Nanuq.T34
