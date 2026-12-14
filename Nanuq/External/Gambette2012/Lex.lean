module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Infix

/-!
# Intervals of the lexicographic order on lists of naturals

The proof of the converse of Theorem 2 of Gambette, Berry, Paul 2012 orders the vertices of a rooted tree by the
lexicographic order of the lists of the ranks met on the way down from the root. A subtree is then an interval
(`prefix_of_lt_of_lt`): its lists are those with a given prefix. The lists that extend a prefix `k` by a run of the
largest rank come last among those that extend `k` (`lt_of_prefix_replicate_max`), those that extend it by a run of
`0` come first (`lt_of_prefix_replicate_zero`), and the union of a final run of one block and an initial run of the
next is an interval (`prefix_union_of_lt_of_lt`).
-/

@[expose] public section

namespace External.Gambette2012

/-- The lists with a given prefix form an interval. -/
theorem prefix_of_lt_of_lt {k s₁ s₂ s₃ : List ℕ} (h₁ : k <+: s₁) (h₃ : k <+: s₃) (h₁₂ : s₁ < s₂)
    (h₂₃ : s₂ < s₃) : k <+: s₂ := by
  induction k generalizing s₁ s₂ s₃ with
  | nil => exact List.nil_prefix
  | cons a k ih =>
    obtain ⟨t₁, rfl⟩ := h₁
    obtain ⟨t₃, rfl⟩ := h₃
    cases s₂ with
    | nil => exact absurd h₁₂ (List.not_lt_nil _)
    | cons b s₂ =>
      rcases List.cons_lt_cons_iff.1 h₁₂ with hab | ⟨rfl, h'⟩
      · rcases List.cons_lt_cons_iff.1 h₂₃ with hba | ⟨rfl, -⟩ <;> omega
      · rcases List.cons_lt_cons_iff.1 h₂₃ with hba | ⟨-, h''⟩
        · omega
        · exact List.cons_prefix_cons.2
            ⟨rfl, ih (List.prefix_append _ _) (List.prefix_append _ _) h' h''⟩

/-- A list of entries at most `c` that neither extends nor is a prefix of `m` copies of `c` is smaller than every
extension of them. -/
theorem lt_of_not_prefix_replicate_max {u u' : List ℕ} {c m : ℕ} (h₁ : ¬ List.replicate m c <+: u)
    (h₂ : ¬ u <+: List.replicate m c) (hc : ∀ a ∈ u, a ≤ c) : u < List.replicate m c ++ u' := by
  induction m generalizing u with
  | zero => exact absurd List.nil_prefix h₁
  | succ m ih =>
    cases u with
    | nil => exact absurd List.nil_prefix h₂
    | cons a u =>
      rw [List.replicate_succ, List.cons_append]
      have ha := hc a (by simp)
      rcases lt_or_eq_of_le ha with ha | rfl
      · exact List.cons_lt_cons_iff.2 (Or.inl ha)
      · refine List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih ?_ ?_ ?_⟩)
        · intro h
          apply h₁
          rw [List.replicate_succ]
          exact List.cons_prefix_cons.2 ⟨rfl, h⟩
        · intro h
          apply h₂
          rw [List.replicate_succ]
          exact List.cons_prefix_cons.2 ⟨rfl, h⟩
        · intro b hb
          exact hc b (by simp [hb])

/-- A list that neither extends nor is a prefix of `m` copies of `0` is larger than every extension of them. -/
theorem lt_of_not_prefix_replicate_zero {u u' : List ℕ} {m : ℕ} (h₁ : ¬ List.replicate m 0 <+: u)
    (h₂ : ¬ u <+: List.replicate m 0) : List.replicate m 0 ++ u' < u := by
  induction m generalizing u with
  | zero => exact absurd List.nil_prefix h₁
  | succ m ih =>
    cases u with
    | nil => exact absurd List.nil_prefix h₂
    | cons a u =>
      rw [List.replicate_succ, List.cons_append]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · refine List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih ?_ ?_⟩)
        · intro h
          apply h₁
          rw [List.replicate_succ]
          exact List.cons_prefix_cons.2 ⟨rfl, h⟩
        · intro h
          apply h₂
          rw [List.replicate_succ]
          exact List.cons_prefix_cons.2 ⟨rfl, h⟩
      · exact List.cons_lt_cons_iff.2 (Or.inl ha)

/-- Among the lists that extend `k`, those that extend `k` by `m` copies of the largest entry `c` come last. -/
theorem lt_of_prefix_replicate_max {k s s' : List ℕ} {c m : ℕ} (hs : k <+: s)
    (h₁ : ¬ (k ++ List.replicate m c) <+: s) (h₂ : ¬ s <+: (k ++ List.replicate m c))
    (hs' : (k ++ List.replicate m c) <+: s') (hc : ∀ a ∈ s, a ≤ c) : s < s' := by
  obtain ⟨u, rfl⟩ := hs
  obtain ⟨u', rfl⟩ := hs'
  rw [List.append_assoc, List.append_left_lt_iff]
  refine lt_of_not_prefix_replicate_max (fun h => h₁ ?_) (fun h => h₂ ?_) (fun a ha => hc a (by simp [ha]))
  · exact (List.prefix_append_right_inj k).2 h
  · exact (List.prefix_append_right_inj k).2 h

/-- Among the lists that extend `k`, those that extend `k` by `m` copies of `0` come first. -/
theorem lt_of_prefix_replicate_zero {k s s' : List ℕ} {m : ℕ} (hs : k <+: s)
    (h₁ : ¬ (k ++ List.replicate m 0) <+: s) (h₂ : ¬ s <+: (k ++ List.replicate m 0))
    (hs' : (k ++ List.replicate m 0) <+: s') : s' < s := by
  obtain ⟨u, rfl⟩ := hs
  obtain ⟨u', rfl⟩ := hs'
  rw [List.append_assoc, List.append_left_lt_iff]
  refine lt_of_not_prefix_replicate_zero (fun h => h₁ ?_) (fun h => h₂ ?_)
  · exact (List.prefix_append_right_inj k).2 h
  · exact (List.prefix_append_right_inj k).2 h

/-- The lists that extend `k ++ [0]` by `i` copies of the largest entry `c`, together with those that extend `k ++ [1]`
by `j` copies of `0`, form an interval, among the lists of entries at most `c` that are not proper prefixes of these
two. -/
theorem prefix_union_of_lt_of_lt {k s₁ s₂ s₃ : List ℕ} {c i j : ℕ}
    (h₁ : (k ++ 0 :: List.replicate i c) <+: s₁ ∨ (k ++ 1 :: List.replicate j 0) <+: s₁)
    (h₃ : (k ++ 0 :: List.replicate i c) <+: s₃ ∨ (k ++ 1 :: List.replicate j 0) <+: s₃)
    (h₁₂ : s₁ < s₂) (h₂₃ : s₂ < s₃) (hp₁ : ¬ s₂ <+: (k ++ 0 :: List.replicate i c))
    (hp₂ : ¬ s₂ <+: (k ++ 1 :: List.replicate j 0)) (hc : ∀ a ∈ s₂, a ≤ c) :
    (k ++ 0 :: List.replicate i c) <+: s₂ ∨ (k ++ 1 :: List.replicate j 0) <+: s₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₃ with h₃ | h₃
  · exact Or.inl (prefix_of_lt_of_lt h₁ h₃ h₁₂ h₂₃)
  · -- `s₁` in the first block, `s₃` in the second
    have hk : k <+: s₂ := prefix_of_lt_of_lt ((List.prefix_append _ _).trans h₁)
      ((List.prefix_append _ _).trans h₃) h₁₂ h₂₃
    obtain ⟨w, rfl⟩ := hk
    cases w with
    | nil => exact absurd (by rw [List.append_nil]; exact List.prefix_append _ _) hp₁
    | cons a w =>
      have e₁ : k ++ 0 :: List.replicate i c = (k ++ [0]) ++ List.replicate i c := by simp
      have e₂ : k ++ 1 :: List.replicate j 0 = (k ++ [1]) ++ List.replicate j 0 := by simp
      rcases Nat.lt_trichotomy a 1 with ha | rfl | ha
      · have ha0 : a = 0 := by omega
        subst ha0
        by_contra hn
        rw [e₁] at h₁ hp₁
        have := lt_of_prefix_replicate_max (k := k ++ [0]) (s := k ++ 0 :: w) (s' := s₁)
          (by simp) (fun h => hn (Or.inl (e₁ ▸ h))) hp₁ h₁ hc
        exact lt_asymm this h₁₂
      · by_contra hn
        rw [e₂] at h₃ hp₂
        have := lt_of_prefix_replicate_zero (k := k ++ [1]) (s := k ++ 1 :: w) (s' := s₃)
          (by simp) (fun h => hn (Or.inr (e₂ ▸ h))) hp₂ h₃
        exact lt_asymm this h₂₃
      · exfalso
        obtain ⟨t₃, rfl⟩ := h₃
        have : k ++ 1 :: (List.replicate j 0 ++ t₃) < k ++ a :: w := by
          rw [List.append_left_lt_iff]
          exact List.cons_lt_cons_iff.2 (Or.inl ha)
        simp only [List.append_assoc, List.cons_append] at h₂₃
        exact lt_asymm this h₂₃
  · -- `s₁` in the second block, `s₃` in the first: impossible
    exfalso
    obtain ⟨t₁, rfl⟩ := h₁
    obtain ⟨t₃, rfl⟩ := h₃
    have : k ++ 0 :: (List.replicate i c ++ t₃) < k ++ 1 :: (List.replicate j 0 ++ t₁) := by
      rw [List.append_left_lt_iff]
      exact List.cons_lt_cons_iff.2 (Or.inl Nat.zero_lt_one)
    simp only [List.append_assoc, List.cons_append] at h₁₂ h₂₃
    exact lt_asymm this (lt_trans h₁₂ h₂₃)
  · exact Or.inr (prefix_of_lt_of_lt h₁ h₃ h₁₂ h₂₃)

end External.Gambette2012
