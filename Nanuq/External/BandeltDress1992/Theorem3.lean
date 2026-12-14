module

public import Nanuq.External.BandeltDress1992.Splits
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Bandelt, Dress 1992: the isolation index and Theorem 3 on circular collections

What NANUQ takes from the source through [Bryant2007]: "it follows from [Dress1992] that a circular distance function
`d` uniquely determines the weighted split system `ω` such that `d = d_ω`" (NANUQ, lines 939-940). It follows from
Theorem 3: the weights are the isolation indices of `d`.

* `beta`, `isolationIndex`: the isolation index `α^d_{A,B}` of a split with respect to a symmetric function `d`, the
  least `β_{{a,a'},{b,b'}}` with `a, a' ∈ A` and `b, b' ∈ B` (Section 2).
* `beta_splitDist`: for weights with weakly compatible support, `β_{{a,a'},{b,b'}}` of their distance is the sum of the
  weights of the splits extending `{a, a'}, {b, b'}`, the first step of the proof of Theorem 3.
* `isolationIndex_splitDist`: **Theorem 3 on a circular collection**, the weights are the isolation indices of their
  distance.
* `eq_of_splitDist_eq_of_isCircular`: two weighted split systems with circular supports and the same distance are equal.

Theorem 3 holds for every weakly compatible collection; the source proves it through its Theorem 2, the canonical
decomposition. NANUQ uses it on circular collections, where the argument of `isolationIndex_splitDist` needs only the
first step of that proof and the splits of the polygon.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.BandeltDress1992

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `β_{{a,a'},{b,b'}} := ½ (max{ab + a'b', a'b + ab', aa' + bb'} - aa' - bb')` (Section 2), writing `uv` for
`d(u, v)`. -/
def beta (d : X → X → ℝ) (a a' b b' : X) : ℝ :=
  (max (max (d a b + d a' b') (d a' b + d a b')) (d a a' + d b b') - d a a' - d b b') / 2

/-- **The isolation index** `α^d_{A,B}` of the split `S = {A, B}` with respect to `d` (Section 2): "the minimum of all
`β_{{a,a'},{b,b'}}` with `a, a' ∈ A` and `b, b' ∈ B`", the points not required distinct. The minimum runs over the
pairs `{a, a'}, {b, b'}` that `S` extends, with either side of `S` holding `a, a'`; for a symmetric `d`, the case of the
source, `β_{{a,a'},{b,b'}} = β_{{b,b'},{a,a'}}`, so this is the source's `α^d_{A,B} = α^d_{B,A}`. -/
def isolationIndex (d : X → X → ℝ) (S : Split X) : ℝ :=
  ⨅ p : {p : X × X × X × X // S.Extends {p.1, p.2.1} {p.2.2.1, p.2.2.2}},
    beta d p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2

/-- `δ_S(u, v)` read on a side `L` of `S`: `0` if `u` and `v` are both in `L` or both outside it, `1` otherwise. -/
private theorem splitMetric_eq {S : Split X} {L : Finset X} (hL : L ∈ S.val) (u v : X) :
    splitMetric S u v = if (u ∈ L ↔ v ∈ L) then 0 else 1 := by
  unfold splitMetric
  rw [BD.val_eq_pair hL]
  by_cases hu : u ∈ L <;> by_cases hv : v ∈ L <;> simp [hu, hv]

/-- The contribution of one split `S` to the distance sums of `a, a', b, b'`: `δ_S(a, b) + δ_S(a', b')` exceeds
`δ_S(a, a') + δ_S(b, b')` by `2` if `S` extends `{a, a'}, {b, b'}`, falls short of it by `2` if `S` extends
`{a, b}, {a', b'}`, and equals it otherwise. -/
private theorem splitMetric_add_splitMetric (S : Split X) (a a' b b' : X) :
    splitMetric S a b + splitMetric S a' b' = splitMetric S a a' + splitMetric S b b'
      + 2 * ((if S.Extends {a, a'} {b, b'} then 1 else 0) - (if S.Extends {a, b} {a', b'} then 1 else 0)) := by
  obtain ⟨L, -, -, hS⟩ := S.property
  have hL : L ∈ S.val := by rw [hS]; exact Finset.mem_insert_self _ _
  simp only [splitMetric_eq hL, BD.extends_iff hL, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_compl]
  by_cases h₁ : a ∈ L <;> by_cases h₂ : a' ∈ L <;> by_cases h₃ : b ∈ L <;> by_cases h₄ : b' ∈ L <;>
    simp [h₁, h₂, h₃, h₄] <;> norm_num

/-- The contribution of one split `S` to the distance sums of `a, a', b, b'`: `δ_S(a', b) + δ_S(a, b')` exceeds
`δ_S(a, a') + δ_S(b, b')` by `2` if `S` extends `{a, a'}, {b, b'}`, falls short of it by `2` if `S` extends
`{a, b'}, {a', b}`, and equals it otherwise. -/
private theorem splitMetric_add_splitMetric' (S : Split X) (a a' b b' : X) :
    splitMetric S a' b + splitMetric S a b' = splitMetric S a a' + splitMetric S b b'
      + 2 * ((if S.Extends {a, a'} {b, b'} then 1 else 0) - (if S.Extends {a, b'} {a', b} then 1 else 0)) := by
  obtain ⟨L, -, -, hS⟩ := S.property
  have hL : L ∈ S.val := by rw [hS]; exact Finset.mem_insert_self _ _
  simp only [splitMetric_eq hL, BD.extends_iff hL, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_compl]
  by_cases h₁ : a ∈ L <;> by_cases h₂ : a' ∈ L <;> by_cases h₃ : b ∈ L <;> by_cases h₄ : b' ∈ L <;>
    simp [h₁, h₂, h₃, h₄] <;> norm_num

/-- **`β` of a weighted split system with weakly compatible support**, the first step of the proof of Theorem 3: "All
splits in `𝒮 - (𝒮₀ ∪ 𝒮₁)` equally contribute to each of the three distance sums involving `t, u, v, w`", so that
`β_{{t,u},{v,w}}` is the sum of the weights of the splits extending `{t, u}, {v, w}`. With `a`, `b`, `c` the sums of the
weights of the splits extending `{t, u}, {v, w}`, `{t, v}, {u, w}` and `{t, w}, {u, v}`, the three distance sums are
`2b + 2c + e`, `2a + 2c + e`, `2a + 2b + e`, so `β_{{t,u},{v,w}} = max(a - b, a - c, 0)`, which is `a` since one of
`a, b, c` is `0` by weak compatibility. The count is split by split (`splitMetric_add_splitMetric`,
`splitMetric_add_splitMetric'`), with `e` the sum of the common contributions, and it holds whether or not some of the
points coincide. -/
theorem beta_splitDist {w : Split X → ℝ} (hw : ∀ S, 0 ≤ w S) (hc : IsWeaklyCompatible {S | w S ≠ 0})
    (a a' b b' : X) :
    beta (splitDist w) a a' b b' = ∑ S ∈ univ.filter (fun S : Split X => S.Extends {a, a'} {b, b'}), w S := by
  set A := ∑ S ∈ univ.filter (fun S : Split X => S.Extends {a, a'} {b, b'}), w S
  set B := ∑ S ∈ univ.filter (fun S : Split X => S.Extends {a, b} {a', b'}), w S
  set C := ∑ S ∈ univ.filter (fun S : Split X => S.Extends {a, b'} {a', b}), w S
  have h₁ : splitDist w a b + splitDist w a' b' = splitDist w a a' + splitDist w b b' + 2 * (A - B) := by
    simp only [splitDist, A, B, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have := splitMetric_add_splitMetric S a a' b b'
    rw [← mul_add, ← mul_add, this]
    split_ifs <;> ring
  have h₂ : splitDist w a' b + splitDist w a b' = splitDist w a a' + splitDist w b b' + 2 * (A - C) := by
    simp only [splitDist, A, C, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have := splitMetric_add_splitMetric' S a a' b b'
    rw [← mul_add, ← mul_add, this]
    split_ifs <;> ring
  have hA : 0 ≤ A := Finset.sum_nonneg fun S _ => hw S
  have hB : 0 ≤ B := Finset.sum_nonneg fun S _ => hw S
  have hC : 0 ≤ C := Finset.sum_nonneg fun S _ => hw S
  have hzero : A = 0 ∨ B = 0 ∨ C = 0 := by
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨S₁, hS₁, hw₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne.1
    obtain ⟨S₂, hS₂, hw₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne.2.1
    obtain ⟨S₃, hS₃, hw₃⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne.2.2
    exact hc ⟨a, a', b, b', S₁, hw₁, S₂, hw₂, S₃, hw₃, (Finset.mem_filter.1 hS₁).2, (Finset.mem_filter.1 hS₂).2,
      (Finset.mem_filter.1 hS₃).2⟩
  unfold beta
  rw [h₁, h₂]
  rcases hzero with h | h | h <;> simp only [max_def] <;> split_ifs <;> linarith

/-- **Theorem 3 on a circular collection**: for weights `w ≥ 0` with circular support, the isolation index of every
split with respect to `d_w` is its weight. Theorem 3 says it of a weakly compatible collection `𝒮` with weights
`λ_S > 0`: "Then `𝒮` is the set of all `d`-splits, and moreover, the isolation index `α_S = α^d_S` equals `λ_S` for
each `S ∈ 𝒮`."

The argument, for a support among the splits of the polygon with vertices `x₀, …, x_{n-1}`, which is weakly compatible
(`isWeaklyCompatible_of_isCircular`): the isolation index of `S` is at least `w(S)`, each `β` of a pair that `S` extends
being a sum of weights that includes `w(S)` (`beta_splitDist`). It is at most `w(S)`, with `x_i` and `x_j` the first
and last vertices of the side of `S` that avoids `x₀`: if that side is the run `{x_i, …, x_j}`, so that `S` is a split
of the polygon, the pair `{x_i, x_j}, {x_{i-1}, x_{j+1}}` (indices modulo `n`) extends to no other split of the polygon
(Theorem 5, (i) implies (iv): "a partial split `{t, u}, {v, w}` [...] uniquely extends to a given split in `𝒮` if and
only if `(u, v)` and `(w, t)` are the corresponding edges of the `n`-gon"); otherwise a vertex `x_k` with `i < k < j`
is on the other side, with `x₀`, so that `x_i, x_k, x_j, x₀` are in cyclic order, and no split of the polygon extends
`{x_i, x_j}, {x_k, x₀}` (`BD.not_extends_of_crossing`). The source's proof of Theorem 3 goes through Theorem 2. -/
theorem isolationIndex_splitDist {w : Split X → ℝ} (hw : ∀ S, 0 ≤ w S) (hc : IsCircular {S | w S ≠ 0})
    (S : Split X) : isolationIndex (splitDist w) S = w S := by
  have hβ := beta_splitDist hw (isWeaklyCompatible_of_isCircular hc)
  obtain ⟨Θ, hΘ, hall, hsub⟩ := hc
  -- a pair that `S` extends, with `β` at most `w(S)`
  obtain ⟨p, hp⟩ : ∃ p : {p : X × X × X × X // S.Extends {p.1, p.2.1} {p.2.2.1, p.2.2.2}},
      beta (splitDist w) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ w S := by
    have hinj : ∀ {y z : X}, Θ.idxOf y = Θ.idxOf z → y = z := fun h => (List.idxOf_inj (hall _)).1 h
    have hlt : ∀ y : X, Θ.idxOf y < Θ.length := fun y => List.idxOf_lt_length_of_mem (hall y)
    have hat : ∀ m < Θ.length, ∃ z : X, Θ.idxOf z = m := fun m hm => ⟨Θ[m], hΘ.idxOf_getElem m hm⟩
    obtain ⟨A₀, hA₀, hA₀c, hS⟩ := S.property
    obtain ⟨x₀, hx₀⟩ := hat 0 (by obtain ⟨x, -⟩ := hA₀; exact List.length_pos_of_mem (hall x))
    -- the side `B` of `S` not holding `x₀`, and its first and last vertices `x_i`, `x_j`
    obtain ⟨B, hBS, hB0, hBne⟩ : ∃ B ∈ S.val, x₀ ∉ B ∧ B.Nonempty := by
      by_cases h0 : x₀ ∈ A₀
      · exact ⟨A₀ᶜ, by simp [hS], by simpa using h0, hA₀c⟩
      · exact ⟨A₀, by simp [hS], h0, hA₀⟩
    have hB : ∀ y ∈ B, 1 ≤ Θ.idxOf y := fun y hy =>
      Nat.pos_of_ne_zero fun h => hB0 (hinj (h.trans hx₀.symm) ▸ hy)
    obtain ⟨yi, hyiB, hyi⟩ := B.exists_min_image (fun y => Θ.idxOf y) hBne
    obtain ⟨yj, hyjB, hyj⟩ := B.exists_max_image (fun y => Θ.idxOf y) hBne
    have hyi : ∀ y ∈ B, Θ.idxOf yi ≤ Θ.idxOf y := hyi
    have hyj : ∀ y ∈ B, Θ.idxOf y ≤ Θ.idxOf yj := hyj
    have hij := hyi yj hyjB
    have hi := hB yi hyiB
    have hjn := hlt yj
    by_cases hrun : ∀ y : X, Θ.idxOf yi ≤ Θ.idxOf y → Θ.idxOf y ≤ Θ.idxOf yj → y ∈ B
    · -- `S` is the split of the polygon with the side `{x_i, …, x_j}`: the pair `{x_i, x_j}, {x_{i-1}, x_{j+1}}`
      obtain ⟨z₁, hz₁⟩ := hat (Θ.idxOf yi - 1) (by omega)
      obtain ⟨z₂, hz₂⟩ : ∃ z : X, (Θ.idxOf yj + 1 < Θ.length ∧ Θ.idxOf z = Θ.idxOf yj + 1) ∨
          (Θ.idxOf yj + 1 = Θ.length ∧ z = x₀) := by
        by_cases h : Θ.idxOf yj + 1 < Θ.length
        · obtain ⟨z, hz⟩ := hat _ h
          exact ⟨z, Or.inl ⟨h, hz⟩⟩
        · exact ⟨x₀, Or.inr ⟨by omega, rfl⟩⟩
      have hext : S.Extends {yi, yj} {z₁, z₂} := by
        rw [BD.extends_iff hBS]
        left
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
        refine ⟨⟨hyiB, hyjB⟩, fun hz => ?_, fun hz => ?_⟩
        · have := hyi _ hz
          omega
        · rcases hz₂ with ⟨-, h⟩ | ⟨-, rfl⟩
          · have := hyj _ hz
            omega
          · exact hB0 hz
      refine ⟨⟨(yi, yj, z₁, z₂), hext⟩, ?_⟩
      show beta (splitDist w) yi yj z₁ z₂ ≤ w S
      rw [hβ, Finset.sum_eq_single_of_mem S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hext⟩)]
      -- no other split of the polygon extends the pair (Theorem 5, (i) implies (iv))
      intro S' hS' hne
      by_contra hw'
      obtain ⟨L, hL, i, j, hi1, -, hjl, hmem⟩ := BD.exists_side_run hΘ (hsub hw')
      have h' := (Finset.mem_filter.1 hS').2
      rw [BD.extends_iff hL] at h'
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl, hmem] at h'
      have hL' : i = Θ.idxOf yi ∧ j = Θ.idxOf yj := by
        rcases hz₂ with ⟨-, h⟩ | ⟨h, rfl⟩ <;> omega
      apply hne
      apply Subtype.ext
      have hLB : L = B := by
        ext y
        rw [hmem, hL'.1, hL'.2]
        exact ⟨fun h => hrun y h.1 h.2, fun h => ⟨hyi y h, hyj y h⟩⟩
      rw [BD.val_eq_pair hL, BD.val_eq_pair hBS, hLB]
    · -- otherwise: a vertex `x_k` with `i < k < j` on the other side, and the crossing pair `{x_i, x_j}, {x_k, x₀}`
      push Not at hrun
      obtain ⟨y, hy1, hy2, hyB⟩ := hrun
      have hext : S.Extends {yi, yj} {y, x₀} := by
        rw [BD.extends_iff hBS]
        left
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
        exact ⟨⟨hyiB, hyjB⟩, hyB, hB0⟩
      refine ⟨⟨(yi, yj, y, x₀), hext⟩, ?_⟩
      show beta (splitDist w) yi yj y x₀ ≤ w S
      rw [hβ, Finset.sum_eq_zero]
      · exact hw S
      intro S' hS'
      by_contra hw'
      have hyi' : Θ.idxOf y ≠ Θ.idxOf yi := fun h => hyB (hinj h ▸ hyiB)
      have hyj' : Θ.idxOf y ≠ Θ.idxOf yj := fun h => hyB (hinj h ▸ hyjB)
      exact BD.not_extends_of_crossing hΘ (hsub hw') (Finset.mem_filter.1 hS').2 (by omega) (by omega)
  have : Nonempty {p : X × X × X × X // S.Extends {p.1, p.2.1} {p.2.2.1, p.2.2.2}} := ⟨p⟩
  unfold isolationIndex
  refine le_antisymm ((ciInf_le (Finite.bddBelow_range _) p).trans hp) (le_ciInf fun q => ?_)
  -- each `β` of a pair that `S` extends is a sum of weights that includes `w(S)`
  rw [hβ]
  exact Finset.single_le_sum (fun S' _ => hw S') (Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2⟩)

/-- **A circular distance determines its weighted split system**, the fact NANUQ takes from the source (lines 939-940):
the weights of either are the isolation indices of the distance (`isolationIndex_splitDist`). -/
theorem eq_of_splitDist_eq_of_isCircular {w₁ w₂ : Split X → ℝ} (h₁ : ∀ S, 0 ≤ w₁ S) (h₂ : ∀ S, 0 ≤ w₂ S)
    (hc₁ : IsCircular {S | w₁ S ≠ 0}) (hc₂ : IsCircular {S | w₂ S ≠ 0})
    (h : splitDist w₁ = splitDist w₂) : w₁ = w₂ := by
  funext S
  rw [← isolationIndex_splitDist h₁ hc₁ S, h, isolationIndex_splitDist h₂ hc₂ S]

end External.BandeltDress1992
