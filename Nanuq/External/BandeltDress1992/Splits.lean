module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Phylogenetics.Tree.Defs

/-!
# Bandelt, Dress 1992: splits, split metrics, weak compatibility, circular collections

H.-J. Bandelt, A. W. M. Dress, *A canonical decomposition theory for metrics on a finite set*, Adv. Math. 92 (1992),
47-105, <https://doi.org/10.1016/0001-8708(92)90061-O>. NANUQ cites it as [Dress1992]: "As pointed out in
[Bryant2007], it follows from [Dress1992] that a circular distance function `d` uniquely determines the weighted split
system `ω` such that `d = d_ω`" (NANUQ, lines 939-940).

The source's terms, for a finite set `X`:

* `Split`: a split `A, B` of `X`, an unordered pair of nonempty subsets with `A ∪ B = X` and `A ∩ B = ∅` (Section 2),
  given by the set `{A, Aᶜ}` of its two sides.
* `Split.Extends`: "a partial `d`-split `A, B` extends another partial `d`-split `A', B'` if `A' ⊆ A` and `B' ⊆ B`"
  (Section 2), for a split and a pair of disjoint sets.
* `splitMetric`: the split metric `δ_{A,B}`, with `δ_{A,B}(u, v) = 0` "if either `u, v ∈ A` or `u, v ∈ B`" and `1`
  otherwise (Section 2).
* `splitDist`: the function `∑_S λ_S δ_S` of weights `λ_S` on the splits (Theorem 3).
* `IsWeaklyCompatible`: "a collection `𝒮` of splits of `X` [is] weakly compatible if there are no four points
  `t, u, v, w ∈ X` and three splits `S₁, S₂, S₃ ∈ 𝒮` such that `S₁` extends the partial split `{t, u}, {v, w}`, while
  `S₂` extends `{t, v}, {u, w}`, and `S₃` extends `{t, w}, {u, v}`" (Section 2).
* `polygonSplits`, `IsCircular`: the splits of a convex `n`-gon, and the circular collections, the subsets of such a
  collection (Section 3).
* `BD.exists_side_run`, `BD.not_extends_of_crossing`: a side of a split of the polygon is a run of consecutive
  vertices, and no such split extends `{p, q}, {r, s}` for `p, r, q, s` in cyclic order.
* `isWeaklyCompatible_of_isCircular`: a circular collection is weakly compatible (Section 3).

`Nanuq/External/BandeltDress1992/Theorem3.lean` has the isolation index and Theorem 3.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.BandeltDress1992

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Splits and split metrics -/

/-- A split `A, B` of `X`: an unordered pair of nonempty sets partitioning `X`, given by the set `{A, Aᶜ}` of its two
sides. It is the root library's `Phylogenetics.IsSplit`. -/
abbrev IsSplit (s : Finset (Finset X)) : Prop :=
  Phylogenetics.IsSplit s

/-- The splits of `X`: the root library's `Phylogenetics.Split`. -/
abbrev Split (X : Type*) [Fintype X] [DecidableEq X] := Phylogenetics.Split X

/-- The split `S = {A, B}` extends the pair `A', B'` of sets: "`A' ⊆ A` and `B' ⊆ B`" (Section 2), for one of the two
ways of naming the sides of `S`. -/
def Split.Extends (S : Split X) (A' B' : Finset X) : Prop :=
  ∃ A ∈ S.val, A' ⊆ A ∧ B' ⊆ Aᶜ

/-- The split metric `δ_S` of the split `S = {A, B}`: "`δ_{A,B}(u, v) := 0` if either `u, v ∈ A` or `u, v ∈ B`, `1`
otherwise" (Section 2). -/
def splitMetric (S : Split X) (u v : X) : ℝ :=
  if ∃ A ∈ S.val, u ∈ A ∧ v ∉ A then 1 else 0

/-- The function `∑_S λ_S · δ_S` of the weights `λ` on the splits of `X` (Theorem 3): the distance `d_λ` that the
weighted splits induce. -/
def splitDist (w : Split X → ℝ) (u v : X) : ℝ :=
  ∑ S, w S * splitMetric S u v

/-! ### Weak compatibility -/

/-- **Weak compatibility** (Section 2): "a collection `𝒮` of splits of `X` [is] weakly compatible if there are no four
points `t, u, v, w ∈ X` and three splits `S₁, S₂, S₃ ∈ 𝒮` such that `S₁` extends the partial split `{t, u}, {v, w}`,
while `S₂` extends `{t, v}, {u, w}`, and `S₃` extends `{t, w}, {u, v}`." The four points are distinct when such splits
exist: two equal points would be on both sides of one of the splits. -/
def IsWeaklyCompatible (𝒮 : Set (Split X)) : Prop :=
  ¬ ∃ t u v w : X, ∃ S₁ ∈ 𝒮, ∃ S₂ ∈ 𝒮, ∃ S₃ ∈ 𝒮,
    S₁.Extends {t, u} {v, w} ∧ S₂.Extends {t, v} {u, w} ∧ S₃.Extends {t, w} {u, v}

/-! ### Circular collections -/

/-- The splits of the convex `n`-gon with vertices `x₀, x₁, …, x_{n-1}` in this order, the list `Θ` (Section 3): "Any
pair of distinct edges `(x_i, x_{i+1})`, `(x_j, x_{j+1})`, where `i < j`, gives rise to a split
`{x_{i+1}, x_{i+2}, …, x_j}, {x_{j+1}, …, x_{i-1}, x_i}`". The side `{x_{i+1}, …, x_j}` is the set of a nonempty run of
consecutive vertices among `x₁, …, x_{n-1}`. -/
def polygonSplits (Θ : List X) : Set (Split X) :=
  {S | ∃ l : List X, l <:+: Θ.tail ∧ l ≠ [] ∧ l.toFinset ∈ S.val}

/-- **Circular collections of splits** (Section 3): the collection of the splits of a convex `n`-gon whose vertices are
the points of `X`, and "We call any subset of such a collection of splits circular." -/
def IsCircular (𝒮 : Set (Split X)) : Prop :=
  ∃ Θ : List X, Θ.Nodup ∧ (∀ x, x ∈ Θ) ∧ 𝒮 ⊆ polygonSplits Θ

/-! ### The sides of the splits of a polygon -/

/-- A split with the side `L` is `{L, Lᶜ}`. -/
theorem BD.val_eq_pair {S : Split X} {L : Finset X} (hL : L ∈ S.val) : S.val = {L, Lᶜ} := by
  obtain ⟨A, -, -, hA⟩ := S.property
  rw [hA] at hL ⊢
  rcases Finset.mem_insert.1 hL with rfl | h
  · rfl
  · rw [Finset.mem_singleton.1 h, compl_compl, Finset.pair_comm]

/-- A split with the side `L` extends `P, Q` when `L` holds `P` and avoids `Q`, or holds `Q` and avoids `P`. -/
theorem BD.extends_iff {S : Split X} {L : Finset X} (hL : L ∈ S.val) (P Q : Finset X) :
    S.Extends P Q ↔ (P ⊆ L ∧ Q ⊆ Lᶜ) ∨ (P ⊆ Lᶜ ∧ Q ⊆ L) := by
  rw [Split.Extends, BD.val_eq_pair hL]
  simp

/-- A split separates the points of the two sets that it extends. -/
private theorem ne_of_extends {S : Split X} {P Q : Finset X} (h : S.Extends P Q) {x y : X} (hx : x ∈ P)
    (hy : y ∈ Q) : x ≠ y := by
  obtain ⟨A, -, hP, hQ⟩ := h
  rintro rfl
  exact Finset.mem_compl.1 (hQ hy) (hP hx)

omit [Fintype X] in
/-- In a list `l₁ ++ l₂ ++ l₃` without repetition, the members of `l₂` are the points at the positions from
`l₁.length` to `l₁.length + l₂.length - 1`. -/
private theorem mem_middle_iff {l₁ l₂ l₃ : List X} (h : (l₁ ++ l₂ ++ l₃).Nodup) (y : X) :
    y ∈ l₂ ↔ l₁.length ≤ (l₁ ++ l₂ ++ l₃).idxOf y ∧ (l₁ ++ l₂ ++ l₃).idxOf y < l₁.length + l₂.length := by
  rw [List.nodup_append, List.nodup_append] at h
  obtain ⟨⟨-, -, h12⟩, -, -⟩ := h
  rw [List.idxOf_append, List.idxOf_append]
  by_cases h1 : y ∈ l₁
  · have h2 : y ∉ l₂ := fun h2 => h12 y h1 y h2 rfl
    have := List.idxOf_lt_length_of_mem h1
    simp only [List.mem_append, h1, true_or, ite_true, h2, false_iff, not_and, not_lt]
    omega
  · by_cases h2 : y ∈ l₂
    · have := List.idxOf_lt_length_of_mem h2
      simp only [List.mem_append, h1, h2, or_true, ite_true, ite_false, true_iff]
      omega
    · simp only [List.mem_append, h1, h2, or_self, ite_false, false_iff, not_and, not_lt, List.length_append]
      omega

/-- **A side of a split of the polygon is a run of consecutive vertices**: a split of the polygon with the vertices
`x₀, x₁, …, x_{n-1}` has a side `{x_i, x_{i+1}, …, x_j}` with `1 ≤ i ≤ j ≤ n - 1`, the points whose positions in `Θ`
are `i` to `j`. -/
theorem BD.exists_side_run {Θ : List X} (hΘ : Θ.Nodup) {S : Split X}
    (hS : S ∈ polygonSplits Θ) :
    ∃ L ∈ S.val, ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ j < Θ.length ∧ ∀ y, y ∈ L ↔ i ≤ Θ.idxOf y ∧ Θ.idxOf y ≤ j := by
  obtain ⟨l, ⟨s, t, hst⟩, hne, hl⟩ := hS
  cases Θ with
  | nil => simp only [List.tail_nil, List.append_eq_nil_iff] at hst; exact absurd hst.1.2 hne
  | cons h T =>
    have hΘ' : h :: T = (h :: s) ++ l ++ t := by rw [List.tail] at hst; rw [← hst]; rfl
    have hlen : 0 < l.length := List.length_pos_iff.2 hne
    refine ⟨l.toFinset, hl, s.length + 1, s.length + l.length, by omega, by omega, ?_, fun y => ?_⟩
    · rw [hΘ']; simp only [List.length_append, List.length_cons]; omega
    · rw [List.mem_toFinset, hΘ', mem_middle_iff (hΘ' ▸ hΘ) y, List.length_cons]
      omega

/-- **No split of the polygon extends a crossing pair of pairs**: if `r` lies between `p` and `q` in `Θ` and `s` does
not, so that `p, r, q, s` are in cyclic order, no run of consecutive vertices holds `p` and `q` and neither `r` nor
`s`, or holds `r` and `s` and neither `p` nor `q`. -/
theorem BD.not_extends_of_crossing {Θ : List X} (hΘ : Θ.Nodup) {S : Split X}
    (hS : S ∈ polygonSplits Θ) {p q r s : X} (h : S.Extends {p, q} {r, s})
    (hr : Θ.idxOf p < Θ.idxOf r ∧ Θ.idxOf r < Θ.idxOf q ∨ Θ.idxOf q < Θ.idxOf r ∧ Θ.idxOf r < Θ.idxOf p)
    (hs : ¬ (Θ.idxOf p < Θ.idxOf s ∧ Θ.idxOf s < Θ.idxOf q ∨ Θ.idxOf q < Θ.idxOf s ∧ Θ.idxOf s < Θ.idxOf p)) :
    False := by
  obtain ⟨L, hL, i, j, -, -, -, hmem⟩ := BD.exists_side_run hΘ hS
  rw [BD.extends_iff hL] at h
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl, hmem] at h
  omega

/-- Of four points at distinct positions `a, b, c, d`, one of the three pairings `{a, b}, {c, d}`, `{a, c}, {b, d}`,
`{a, d}, {b, c}` pairs the points opposite in their cyclic order: a point of the second pair lies between the points of
the first, and the other does not. -/
private theorem exists_crossing_pairing {a b c d : ℕ} (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : a ≠ d) (h₄ : b ≠ c)
    (h₅ : b ≠ d) (h₆ : c ≠ d) :
    ((a < c ∧ c < b ∨ b < c ∧ c < a) ∧ ¬ (a < d ∧ d < b ∨ b < d ∧ d < a)) ∨
    ((a < d ∧ d < b ∨ b < d ∧ d < a) ∧ ¬ (a < c ∧ c < b ∨ b < c ∧ c < a)) ∨
    ((a < b ∧ b < c ∨ c < b ∧ b < a) ∧ ¬ (a < d ∧ d < c ∨ c < d ∧ d < a)) ∨
    ((a < d ∧ d < c ∨ c < d ∧ d < a) ∧ ¬ (a < b ∧ b < c ∨ c < b ∧ b < a)) ∨
    ((a < b ∧ b < d ∨ d < b ∧ b < a) ∧ ¬ (a < c ∧ c < d ∨ d < c ∧ c < a)) ∨
    ((a < c ∧ c < d ∨ d < c ∧ c < a) ∧ ¬ (a < b ∧ b < d ∨ d < b ∧ b < a)) := by
  rcases Nat.lt_or_gt_of_ne h₁ with h₁ | h₁ <;> rcases Nat.lt_or_gt_of_ne h₂ with h₂ | h₂ <;>
    rcases Nat.lt_or_gt_of_ne h₃ with h₃ | h₃ <;> rcases Nat.lt_or_gt_of_ne h₄ with h₄ | h₄ <;>
    rcases Nat.lt_or_gt_of_ne h₅ with h₅ | h₅ <;> rcases Nat.lt_or_gt_of_ne h₆ with h₆ | h₆ <;>
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, and_true, not_lt_of_gt, not_true, and_false, or_false,
      not_false_eq_true, or_true]

/-- **A circular collection is weakly compatible** (Section 3): for the splits of a convex `n`-gon, "It is clear that
the forbidden configuration of partial splits on four points cannot occur here. Hence the collection of all these
`n(n-1)/2` splits is weakly compatible", and a subset of a weakly compatible collection is weakly compatible. It is
Huson, Rupp, Scornavacca 2010, Lemma 5.8.3, which argues by lines through a circle. The source gives no argument beyond
"It is clear"; the argument here is the formalization's. Of four points in the cyclic order `t, u, v, w`, no side of a
split of the polygon, a run of consecutive vertices, contains `t` and `v` and neither `u` nor `w`
(`BD.not_extends_of_crossing`); the three splits of the forbidden configuration separate the four points, and one of
them extends the pairing of the points opposite in their cyclic order (`exists_crossing_pairing`). -/
theorem isWeaklyCompatible_of_isCircular {𝒮 : Set (Split X)} (h : IsCircular 𝒮) : IsWeaklyCompatible 𝒮 := by
  obtain ⟨Θ, hΘ, hall, hsub⟩ := h
  rintro ⟨t, u, v, w, S₁, h₁, S₂, h₂, S₃, h₃, e₁, e₂, e₃⟩
  have hpos : ∀ {x y : X}, x ≠ y → Θ.idxOf x ≠ Θ.idxOf y := fun hxy h => hxy ((List.idxOf_inj (hall _)).1 h)
  have ne := fun {S : Split X} {P Q : Finset X} (h : S.Extends P Q) {x y : X} (hx : x ∈ P) (hy : y ∈ Q) =>
    hpos (ne_of_extends h hx hy)
  rcases exists_crossing_pairing (ne e₂ (x := t) (y := u) (by simp) (by simp))
    (ne e₁ (x := t) (y := v) (by simp) (by simp)) (ne e₁ (x := t) (y := w) (by simp) (by simp))
    (ne e₁ (x := u) (y := v) (by simp) (by simp)) (ne e₁ (x := u) (y := w) (by simp) (by simp))
    (ne e₂ (x := v) (y := w) (by simp) (by simp)) with
    hx | hx | hx | hx | hx | hx
  · exact BD.not_extends_of_crossing hΘ (hsub h₁) e₁ hx.1 hx.2
  · exact BD.not_extends_of_crossing hΘ (hsub h₁) (by rwa [Finset.pair_comm w v]) hx.1 hx.2
  · exact BD.not_extends_of_crossing hΘ (hsub h₂) e₂ hx.1 hx.2
  · exact BD.not_extends_of_crossing hΘ (hsub h₂) (by rwa [Finset.pair_comm w u]) hx.1 hx.2
  · exact BD.not_extends_of_crossing hΘ (hsub h₃) e₃ hx.1 hx.2
  · exact BD.not_extends_of_crossing hΘ (hsub h₃) (by rwa [Finset.pair_comm v u]) hx.1 hx.2

end External.BandeltDress1992
