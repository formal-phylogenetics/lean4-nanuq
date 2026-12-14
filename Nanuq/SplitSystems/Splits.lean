module

public import Phylogenetics.Tree.Splits
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Split systems, circular split systems and the distances of weighted split systems

The subsection "Split systems" of the section "Network split systems and distances" (lines 897-940): "A split
`A|B = B|A` of taxa `X` is a bipartition `X = A ⊔ B` with `A, B` non-empty. [...] The set of all splits of `X` is denoted
by `(X)`, and `𝒮 ⊆ (X)` is called a split system on `X`."

* `Split X`: the splits of `X`, each the unordered pair `{A, Aᶜ}` of its sides; `Split.Separates`, `Split.Compatible`.
* `splitsOf T`: the splits `𝒮(T)` displayed by a tree, given by the sides of its splits as in the library's
  `Phylogenetics.IsUnrootedTree`.
* `IsCircularOrdering`, `IsCircular`: **Definition 11**, with `p ≤ q` for the printed `p < q` (E84).
* `IsWeightedSplitSystem`, `splitDist`, `splitSupport`, `IsCircularWeighted`, `IsCircularDistance`: the weighted split
  systems, their distances `d_ω`, their supports, and **Definition 12**.
* `isCircularOrdering_rotate`, `isCircularOrdering_reverse`: a circular ordering stays one under a cyclic permutation
  and under inversion (lines 913-916).
* `isCircular_splitsOf`: the splits of a tree form a circular split system (line 920).
* `splitDist_nonneg`, `splitDist_self`, `splitDist_comm`: "`d_ω` is non-negative valued, with `d_ω(x,x) = 0`,
  `d_ω(x,y) = d_ω(y,x)`" (line 927).

Line numbers are those of the TeX source of arXiv v1, `nanuq_bmc.tex`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Splits -/

/-- A split `A|B = B|A` of the taxa: the unordered pair of its two sides, which are nonempty and complementary. -/
def IsSplit (s : Finset (Finset X)) : Prop :=
  ∃ A : Finset X, A.Nonempty ∧ Aᶜ.Nonempty ∧ s = {A, Aᶜ}

/-- The splits of `X`, the set `(X)` of the paper (line 901). -/
abbrev Split (X : Type*) [Fintype X] [DecidableEq X] := {s : Finset (Finset X) // IsSplit s}

instance : Fintype (Split X) := Fintype.ofFinite _

/-- The split `s` separates `x` and `y`: "splits `A|B`, with `x ∈ A` and `y ∈ B`" (line 927). -/
def Split.Separates (s : Split X) (x y : X) : Prop := ∃ A ∈ s.val, x ∈ A ∧ y ∉ A

/-- Two splits are compatible: one of the four intersections of their sides is empty (Bryant 2007, the paper's
"standard terminology concerning splits", line 899). -/
def Split.Compatible (s t : Split X) : Prop := ∃ A ∈ s.val, ∃ B ∈ t.val, Disjoint A B

/-- The splits `𝒮(T)` displayed by a tree `T` given by the sides of its splits: "deleting an edge defines a split according
to the connected components of the resulting graph. The set of all such displayed splits is denoted `𝒮(T)`" (line 920). -/
def splitsOf (T : Finset (Finset X)) : Finset (Split X) :=
  univ.filter fun s => ∃ A ∈ s.val, A ∈ T

/-! ### Circular split systems -/

/-- The set `{x_p, x_{p+1}, …, x_q}` for the linear ordering `x_1 < ⋯ < x_n` of `X` given by `σ`, counted from `0`:
`σ i` is `x_{i+1}`, and the set holds the `σ i` with `p ≤ i ≤ q`. -/
def orderInterval (σ : Fin (Fintype.card X) ≃ X) (p q : ℕ) : Finset X :=
  univ.filter fun x => p ≤ (σ.symm x : ℕ) ∧ (σ.symm x : ℕ) ≤ q

/-- **Definition 11** (`def:circular split`), for a given ordering: "each split in `𝒮` has the form `A|B` with
`A = {x_p, x_{p+1}, …, x_{q-1}, x_q}` for appropriately chosen `1 ≤ p < q < n`. The ordering of the `x_i` is a
circular ordering for `𝒮`" (lines 904-911). Counted from `0`, `0 ≤ p ≤ q < n - 1`. The printed `p < q` excludes the
splits with a single taxon `x_p`, `p < n`, on one side, which every tree displays; it must read `p ≤ q` (E84). -/
def IsCircularOrdering (σ : Fin (Fintype.card X) ≃ X) (S : Set (Split X)) : Prop :=
  ∀ s ∈ S, ∃ p q : ℕ, p ≤ q ∧ q + 1 < Fintype.card X ∧ orderInterval σ p q ∈ s.val

/-- **Definition 11** (`def:circular split`): "A split system `𝒮 ⊆ (X)` is circular if there exists a linear ordering
`x_1 < ⋯ < x_n` of the elements of `X`" that is a circular ordering for it. -/
def IsCircular (S : Set (Split X)) : Prop := ∃ σ : Fin (Fintype.card X) ≃ X, IsCircularOrdering σ S

/-! ### Weighted split systems and their distances -/

/-- A weighted split system on `X` (`def:weighted-split-system`), "a map `ω : (X) → ℝ^{≥0}`" (line 923), as a real map
with nonnegative values. -/
def IsWeightedSplitSystem (ω : Split X → ℝ) : Prop := ∀ s, 0 ≤ ω s

/-- The distance `d_ω(x, y) = ∑_{s ∈ S_xy} ω(s)` (`def:weighted-split-system`), "where `S_xy ⊆ (X)` is the set of splits
separating `x` and `y`" (lines 925-927). -/
def splitDist (ω : Split X → ℝ) (x y : X) : ℝ :=
  ∑ s ∈ univ.filter (fun s : Split X => s.Separates x y), ω s

/-- **The support** (`def:weighted-split-system`): "The support of a weighted split system, denoted `supp(ω)`, is the
set of splits on which `ω` is non-zero" (lines 929-930). -/
def splitSupport (ω : Split X → ℝ) : Finset (Split X) := univ.filter fun s => ω s ≠ 0

/-- **Definition 12** (`def:circular function`): "A weighted split system `ω` on `X` is said to be circular if
`supp(ω)` is circular." -/
def IsCircularWeighted (ω : Split X → ℝ) : Prop := IsCircular (splitSupport ω : Set (Split X))

/-- **Definition 12** (`def:circular function`): "A distance function `d` on `X` is said to be circular if `d = d_ω`
for some circular weighted split system `ω`." -/
def IsCircularDistance (d : X → X → ℝ) : Prop :=
  ∃ ω : Split X → ℝ, IsWeightedSplitSystem ω ∧ IsCircularWeighted ω ∧ d = splitDist ω

/-! ### Sides of splits and intervals -/

/-- The complement of a side of a split is a side of it. -/
theorem Split.compl_mem {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val := by
  obtain ⟨B, -, -, hs⟩ := s.property
  rw [hs] at hA ⊢
  rcases mem_insert.1 hA with rfl | h
  · simp
  · rw [mem_singleton.1 h, compl_compl]
    simp

/-- A split separating `x` from `y` separates `y` from `x`, by the other side. -/
private theorem Split.Separates.symm {s : Split X} {x y : X} (h : s.Separates x y) : s.Separates y x := by
  obtain ⟨A, hA, hx, hy⟩ := h
  exact ⟨Aᶜ, Split.compl_mem hA, mem_compl.2 hy, fun h => mem_compl.1 h hx⟩

/-- An interval avoiding the last position that is a side of `s`, or the complement of one, gives the condition of
Definition 11 for `s`. -/
private theorem exists_interval_mem {σ : Fin (Fintype.card X) ≃ X} {s : Split X} {p q : ℕ} (hpq : p ≤ q)
    (hq : q + 1 < Fintype.card X) {A : Finset X} (hA : A ∈ s.val)
    (h : orderInterval σ p q = A ∨ orderInterval σ p q = Aᶜ) :
    ∃ p q : ℕ, p ≤ q ∧ q + 1 < Fintype.card X ∧ orderInterval σ p q ∈ s.val := by
  refine ⟨p, q, hpq, hq, ?_⟩
  rcases h with h | h <;> rw [h]
  · exact hA
  · exact Split.compl_mem hA

/-- The cyclic shift `finRotate` sends a position `j` to `j + 1`, and the last position to `0`. -/
private theorem val_finRotate {n : ℕ} (j : Fin n) :
    ((finRotate n j : Fin n) : ℕ) = if (j : ℕ) + 1 = n then 0 else (j : ℕ) + 1 := by
  obtain _ | m := n
  · exact j.elim0
  · rw [coe_finRotate]
    split_ifs with h h' h'
    · rfl
    · exact absurd (by rw [h, Fin.val_last]) h'
    · exact absurd (Fin.ext (by rw [Fin.val_last]; omega)) h
    · rfl

/-! ### Listings of the taxa with nested or disjoint sets as blocks -/

/-- A family of sets of taxa, any two of them nested or disjoint, has a listing of the taxa in which each of its sets is a
block of consecutive entries `l₂` of the list `l₁ ++ l₂ ++ l₃`. The sets are taken by decreasing size, and each in turn
is moved as a block to the end of the list: the sets already placed lie inside it or outside it, and stay blocks. -/
private theorem exists_list_blocks (F : Finset (Finset X))
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    ∃ L : List X, L.Nodup ∧ (∀ x, x ∈ L) ∧
      ∀ A ∈ F, ∃ l₁ l₂ l₃ : List X, L = l₁ ++ l₂ ++ l₃ ∧ ∀ x, x ∈ l₂ ↔ x ∈ A := by
  revert hF
  refine Finset.induction_on_max_value Finset.card F ?_ ?_
  · exact fun _ => ⟨(univ : Finset X).toList, nodup_toList _, fun x => by simp, by simp⟩
  · intro M F _ hmax ih hF
    obtain ⟨L, hnd, hall, hint⟩ := ih fun A hA B hB =>
      hF A (mem_insert_of_mem hA) B (mem_insert_of_mem hB)
    have hperm := List.filter_append_perm (fun x => decide (x ∉ M)) L
    refine ⟨L.filter (fun x => decide (x ∉ M)) ++ L.filter (fun x => !decide (x ∉ M)),
      hperm.nodup_iff.2 hnd, fun x => hperm.mem_iff.2 (hall x), fun A hA => ?_⟩
    rcases mem_insert.1 hA with rfl | hA
    · exact ⟨L.filter (fun x => decide (x ∉ A)), L.filter (fun x => !decide (x ∉ A)), [], by simp,
        fun x => by simp [hall x]⟩
    obtain ⟨l₁, l₂, l₃, hL, hl₂⟩ := hint A hA
    have hAM : A ⊆ M ∨ Disjoint A M := by
      rcases hF M (mem_insert_self M F) A (mem_insert_of_mem hA) with h | h | h
      · rw [← eq_of_subset_of_card_le h (hmax A hA)]
        exact Or.inl Subset.rfl
      · exact Or.inl h
      · exact Or.inr h.symm
    rcases hAM with hAM | hAM
    · -- `A` inside `M`: a block of the part listing `M`
      have h₂ : l₂.filter (fun x => !decide (x ∉ M)) = l₂ :=
        List.filter_eq_self.2 fun x hx => by simpa using hAM ((hl₂ x).1 hx)
      have hM : L.filter (fun x => !decide (x ∉ M)) =
          l₁.filter (fun x => !decide (x ∉ M)) ++ l₂ ++ l₃.filter (fun x => !decide (x ∉ M)) := by
        rw [hL, List.filter_append, List.filter_append, h₂]
      refine ⟨L.filter (fun x => decide (x ∉ M)) ++ l₁.filter (fun x => !decide (x ∉ M)), l₂,
        l₃.filter (fun x => !decide (x ∉ M)), ?_, hl₂⟩
      rw [hM]
      simp only [List.append_assoc]
    · -- `A` outside `M`: a block of the part listing the rest
      have h₂ : l₂.filter (fun x => decide (x ∉ M)) = l₂ :=
        List.filter_eq_self.2 fun x hx => by simpa using disjoint_left.1 hAM ((hl₂ x).1 hx)
      have hM : L.filter (fun x => decide (x ∉ M)) =
          l₁.filter (fun x => decide (x ∉ M)) ++ l₂ ++ l₃.filter (fun x => decide (x ∉ M)) := by
        rw [hL, List.filter_append, List.filter_append, h₂]
      refine ⟨l₁.filter (fun x => decide (x ∉ M)), l₂,
        l₃.filter (fun x => decide (x ∉ M)) ++ L.filter (fun x => !decide (x ∉ M)), ?_, hl₂⟩
      rw [hM]
      simp only [List.append_assoc]

omit [Fintype X] [DecidableEq X] in
/-- In a list without repetition written `l₁ ++ l₂ ++ l₃`, the entry at position `i` is in `l₂` exactly when `i` is a
position of the block `l₂`. -/
private theorem getElem_mem_iff {L l₁ l₂ l₃ : List X} (hL : L = l₁ ++ l₂ ++ l₃) (hnd : L.Nodup) {i : ℕ}
    (hi : i < L.length) : L[i] ∈ l₂ ↔ l₁.length ≤ i ∧ i < l₁.length + l₂.length := by
  subst hL
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨-, -, h₁₂⟩, -, h₁₂₃⟩ := hnd
  by_cases h₁ : i < l₁.length
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h₁]
    refine iff_of_false (fun h => h₁₂ _ (List.getElem_mem h₁) _ h rfl) (by omega)
  · by_cases h₂ : i < l₁.length + l₂.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      exact iff_of_true (List.getElem_mem _) ⟨by omega, h₂⟩
    · rw [List.getElem_append_right (by simp; omega)]
      refine iff_of_false (fun h => h₁₂₃ _ (List.mem_append_right _ h) _ (List.getElem_mem _) rfl) (by omega)

/-! ### The claims of the subsection -/

/-- **A cyclic permutation of a circular ordering** (`cl:circular-variants`): "A circular ordering for `𝒮` is not
unique, since it can be modified by cyclically permuting the `x_i` (e.g., replaced with `x_2 < x_3 < ⋯ < x_n < x_1`)
[...] while remaining a circular ordering for `𝒮`" (lines 913-915).

The paper gives no proof. A side `x_p, …, x_q` with `p > 1` is the interval `p - 1, …, q - 1` of the new ordering; a
side starting at `x_1` wraps around, and the other side of the split, `x_{q+1}, …, x_n`, is the interval `q, …, n - 1`. -/
theorem isCircularOrdering_rotate {σ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)}
    (h : IsCircularOrdering σ S) : IsCircularOrdering ((finRotate _).trans σ) S := by
  intro s hs
  obtain ⟨p, q, hpq, hq, hA⟩ := h s hs
  have key : ∀ x : X, ((σ.symm x : Fin _) : ℕ) =
      if ((((finRotate _).trans σ).symm x : Fin _) : ℕ) + 1 = Fintype.card X then 0
      else ((((finRotate _).trans σ).symm x : Fin _) : ℕ) + 1 := by
    intro x
    rw [← val_finRotate, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- the interval `x_1, …, x_{q+1}` wraps around; its complement does not
    refine exists_interval_mem (p := q) (q := Fintype.card X - 2) (by omega) (by omega) hA (Or.inr ?_)
    ext x
    have hlt := ((((finRotate _).trans σ).symm x : Fin _)).isLt
    simp only [orderInterval, mem_filter, mem_univ, true_and, mem_compl, key x]
    split_ifs <;> omega
  · refine exists_interval_mem (p := p - 1) (q := q - 1) (by omega) (by omega) hA (Or.inl ?_)
    ext x
    have hlt := ((((finRotate _).trans σ).symm x : Fin _)).isLt
    simp only [orderInterval, mem_filter, mem_univ, true_and, key x]
    split_ifs <;> omega

/-- **The inversion of a circular ordering** (`cl:circular-variants`): "or by inversion (replaced with
`x_n < x_{n-1} < ⋯ < x_1`), while remaining a circular ordering for `𝒮`" (lines 914-915).

The paper gives no proof. A side `x_p, …, x_q` with `p > 1` is reversed to an interval ending before the last position;
for a side starting at `x_1`, the other side of the split, `x_{q+1}, …, x_n`, is reversed to an interval starting at
the first position, and ending before the last. -/
theorem isCircularOrdering_reverse {σ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)}
    (h : IsCircularOrdering σ S) : IsCircularOrdering (Fin.revPerm.trans σ) S := by
  intro s hs
  obtain ⟨p, q, hpq, hq, hA⟩ := h s hs
  have key : ∀ x : X, (((Fin.revPerm.trans σ).symm x : Fin _) : ℕ) =
      Fintype.card X - (((σ.symm x : Fin _) : ℕ) + 1) := by
    intro x
    simp [Fin.val_rev]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- the interval `x_1, …, x_{q+1}` is reversed onto the end; its complement avoids it
    refine exists_interval_mem (p := 0) (q := Fintype.card X - 2 - q) (by omega) (by omega) hA (Or.inr ?_)
    ext x
    have hlt := ((σ.symm x : Fin _)).isLt
    simp only [orderInterval, mem_filter, mem_univ, true_and, mem_compl, key x]
    omega
  · refine exists_interval_mem (p := Fintype.card X - 1 - q) (q := Fintype.card X - 1 - p) (by omega)
      (by omega) hA (Or.inl ?_)
    ext x
    have hlt := ((σ.symm x : Fin _)).isLt
    simp only [orderInterval, mem_filter, mem_univ, true_and, key x]
    omega

/-- **The splits of a tree are circular** (`cl:tree-circular`): "it is clear from a planar depiction of a tree that
`𝒮(T)` is circular" (line 920).

The paper gives no proof. This one roots the tree: `T` is `unroot H` for a hierarchy `H`, and the taxa are listed so
that every cluster of `H` is a block of consecutive taxa (`exists_list_blocks`), the order of the leaves in a planar
drawing of the rooted tree. A split of `T` has a cluster `C ≠ X` of `H` as a side; if the block of `C` ends at the last
taxon, the other side `Cᶜ` is the block before it, which does not. -/
theorem isCircular_splitsOf {T : Finset (Finset X)} (hT : Phylogenetics.IsUnrootedTree T) :
    IsCircular (splitsOf T : Set (Split X)) := by
  obtain ⟨H, hH, rfl⟩ := hT
  obtain ⟨L, hnd, hall, hint⟩ := exists_list_blocks H hH.2.2.2
  have hlen : L.length = Fintype.card X := by
    rw [← Fintype.card_fin L.length]
    exact Fintype.card_congr (List.Nodup.getEquivOfForallMemList L hnd hall)
  let σ : Fin (Fintype.card X) ≃ X :=
    (finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList L hnd hall)
  have hσlt : ∀ x : X, ((σ.symm x : Fin _) : ℕ) < L.length := fun x => hlen.symm ▸ (σ.symm x).isLt
  have hσ : ∀ x : X, L[((σ.symm x : Fin _) : ℕ)]'(hσlt x) = x := fun x => by
    conv_rhs => rw [← σ.apply_symm_apply x]
    rfl
  -- a cluster is the interval of the positions `p, …, p + m - 1`
  have hblock : ∀ C ∈ H, ∃ p m : ℕ, 1 ≤ m ∧ p + m ≤ Fintype.card X ∧
      ∀ x, x ∈ C ↔ p ≤ ((σ.symm x : Fin _) : ℕ) ∧ ((σ.symm x : Fin _) : ℕ) < p + m := by
    intro C hC
    obtain ⟨l₁, l₂, l₃, hL, hl₂⟩ := hint C hC
    obtain ⟨c, hc⟩ := hH.2.2.1 C hC
    refine ⟨l₁.length, l₂.length, List.length_pos_of_mem ((hl₂ c).2 hc), ?_, fun x => ?_⟩
    · rw [← hlen, hL]
      simp only [List.length_append]
      omega
    · rw [← hl₂, ← getElem_mem_iff hL hnd (hσlt x), hσ]
  refine ⟨σ, fun s hs => ?_⟩
  obtain ⟨A, hAs, hAT⟩ := (mem_filter.1 (mem_coe.1 hs)).2
  obtain ⟨C, hCH, hCu, hCs⟩ : ∃ C ∈ H, C ≠ univ ∧ C ∈ s.val := by
    rcases Phylogenetics.mem_unroot.1 hAT with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨A, h₁, h₂, hAs⟩
    · exact ⟨Aᶜ, h₁, h₂, Split.compl_mem hAs⟩
  obtain ⟨p, m, hm, hpm, hC⟩ := hblock C hCH
  by_cases hlast : p + m < Fintype.card X
  · refine exists_interval_mem (p := p) (q := p + m - 1) (by omega) (by omega) hCs (Or.inl ?_)
    ext x
    simp only [orderInterval, mem_filter, mem_univ, true_and, hC x]
    omega
  · -- the block of `C` ends at the last taxon, and `C ≠ X` starts after the first
    have hp : 1 ≤ p := by
      by_contra hp
      refine hCu (eq_univ_of_forall fun x => (hC x).2 ⟨by omega, ?_⟩)
      have := (σ.symm x).isLt
      omega
    refine exists_interval_mem (p := 0) (q := p - 1) (by omega) (by omega) hCs (Or.inr ?_)
    ext x
    have := (σ.symm x).isLt
    simp only [orderInterval, mem_filter, mem_univ, true_and, mem_compl, hC x]
    omega

/-- `d_ω` is nonnegative (`cl:d-omega`, line 927). -/
theorem splitDist_nonneg {ω : Split X → ℝ} (hω : IsWeightedSplitSystem ω) (x y : X) : 0 ≤ splitDist ω x y :=
  sum_nonneg fun s _ => hω s

/-- `d_ω(x, x) = 0` (`cl:d-omega`, line 927). -/
theorem splitDist_self (ω : Split X → ℝ) (x : X) : splitDist ω x x = 0 := by
  unfold splitDist
  rw [filter_false_of_mem fun s _ ⟨_, _, hx, hnx⟩ => hnx hx, sum_empty]

/-- `d_ω(x, y) = d_ω(y, x)` (`cl:d-omega`, line 927). -/
theorem splitDist_comm (ω : Split X → ℝ) (x y : X) : splitDist ω x y = splitDist ω y x := by
  unfold splitDist
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨Split.Separates.symm, Split.Separates.symm⟩

end Nanuq
