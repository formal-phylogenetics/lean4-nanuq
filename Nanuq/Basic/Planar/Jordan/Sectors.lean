module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Connected.Basic

/-!
# Two segments from a point

Two segments `[p, a]` and `[p, b]` of the plane `ℂ` that meet only in `p`, seen in a disc about `p` of radius at most
their lengths: the rest of the disc consists of two sectors, each connected and each with both segments (in the disc)
in its closure. If the segments make an angle other than a straight one, the sectors are the convex cone they span
and its complement; if they are opposite, the sectors are two half-discs.

This is the local picture of a polygon about each of its points, at a corner or inside a side, and of an arc about
each of its inner points. The proof of the Jordan curve theorem for polygons (`Polygon.IsSimple.regions_compl`) uses
it to show that the points of the polygon in the closure of a region form an open subset of the polygon.

## Main results

* `Complex.exists_two_sectors`: the two sectors.
-/

@[expose] public section

open Set Filter Topology Metric

namespace Complex

/-- The cross product of `x` and `y`: `x.re * y.im - x.im * y.re`. -/
def cross (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

/-- The points where an affine function is positive form a convex set. -/
theorem convex_setOf_pos {g : ℂ → ℝ}
    (hg : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → g (s • x + t • y) = s * g x + t * g y) :
    Convex ℝ {z | 0 < g z} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [hg x y s t hst]
  rcases hs.lt_or_eq with hs' | hs'
  · nlinarith [mul_pos hs' hx, mul_nonneg ht hy.le]
  · subst hs'
    rw [zero_add] at hst
    subst hst
    simpa using hy

/-- The points where an affine function is negative form a convex set. -/
theorem convex_setOf_neg {g : ℂ → ℝ}
    (hg : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → g (s • x + t • y) = s * g x + t * g y) :
    Convex ℝ {z | g z < 0} := by
  have := convex_setOf_pos (g := fun z => -g z) fun x y s t hst => by rw [hg x y s t hst]; ring
  simpa using this

/-- An affine function of the form `z ↦ cross u (z - p) / D` or `z ↦ cross (z - p) v / D` passes the convex
combinations through. -/
theorem cross_sub_affine (u p : ℂ) (D : ℝ) (x y : ℂ) (s t : ℝ) (hst : s + t = 1) :
    cross u (s • x + t • y - p) / D = s * (cross u (x - p) / D) + t * (cross u (y - p) / D) ∧
      cross (s • x + t • y - p) u / D = s * (cross (x - p) u / D) + t * (cross (y - p) u / D) := by
  obtain rfl : t = 1 - s := by linarith
  constructor <;>
  · simp only [cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring

/-- A point of the segment `[p, a]`, written from `p`. -/
theorem mem_segment_iff_eq_mul {p a z : ℂ} :
    z ∈ segment ℝ p a ↔ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ z - p = l * (a - p) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨l, ⟨h0, h1⟩, rfl⟩
    exact ⟨l, h0, h1, by dsimp only; rw [Complex.real_smul]; ring⟩
  · rintro ⟨l, h0, h1, h⟩
    exact ⟨l, ⟨h0, h1⟩, by dsimp only; rw [Complex.real_smul, ← h]; ring⟩

/-- In a disc about `p` of radius at most `‖a - p‖`, a point `p + l * (a - p)` with `l ≥ 0` has `l ≤ 1`. -/
private theorem le_one_of_mem_ball {p a z : ℂ} {r l : ℝ} (hz : z ∈ ball p r) (hr : r ≤ ‖a - p‖) (hl : 0 ≤ l)
    (h : z - p = l * (a - p)) : l ≤ 1 := by
  rw [mem_ball, dist_eq_norm, h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl] at hz
  by_contra h1
  push Not at h1
  nlinarith [norm_nonneg (a - p)]

/-- In a disc about `p` of radius at most `‖a - p‖`, a point `p + l * (a - p)` with `l ≥ 0` lies on `[p, a]`. -/
private theorem mem_segment_of_eq_mul {p a z : ℂ} {r l : ℝ} (hz : z ∈ ball p r) (hr : r ≤ ‖a - p‖) (hl : 0 ≤ l)
    (h : z - p = l * (a - p)) : z ∈ segment ℝ p a :=
  mem_segment_iff_eq_mul.mpr ⟨l, hl, le_one_of_mem_ball hz hr hl h, h⟩

/-- A point `z` of a disc about `p` is in the closure of the points of a set `S` in the disc if the points
`z + ε * d`, `ε > 0`, are in `S`. -/
private theorem mem_closure_ball_inter {S : Set ℂ} {p z d : ℂ} {r : ℝ} (hz : z ∈ ball p r)
    (h : ∀ ε : ℝ, 0 < ε → z + ε * d ∈ S) : z ∈ closure (ball p r ∩ S) := by
  have ht : Tendsto (fun ε : ℝ => z + ε * d) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous fun ε : ℝ => z + ε * d := by fun_prop
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (by
    filter_upwards [ht (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with ε h1 h2
    exact ⟨h1, h ε h2⟩)

/-- From a point of an open disc, a short step in any direction stays in the disc. -/
theorem exists_pos_add_mem_ball {p z : ℂ} {r : ℝ} (hz : z ∈ ball p r) (d : ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ z + ε * d ∈ ball p r := by
  have ht : Tendsto (fun ε : ℝ => z + ε * d) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous fun ε : ℝ => z + ε * d := by fun_prop
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h1, h2⟩ := ((ht.eventually (isOpen_ball.mem_nhds hz)).and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- Two vectors with vanishing cross product are parallel. -/
theorem eq_mul_of_cross_eq_zero {x y : ℂ} (hx : x ≠ 0) (h : cross x y = 0) :
    y = (((y.re * x.re + y.im * x.im) / (x.re * x.re + x.im * x.im) : ℝ) : ℂ) * x := by
  have hn : x.re * x.re + x.im * x.im ≠ 0 := by
    have := Complex.normSq_pos.mpr hx
    rw [Complex.normSq_apply] at this
    exact this.ne'
  unfold cross at h
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (-x.im) * h
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination x.re * h

/-- **The two sectors.** Let `[p, a]` and `[p, b]` be segments meeting only in `p`, and `0 < r` at most their
lengths. The points of the disc `ball p r` off the two segments form two connected sets, each with all the points of
the segments in the disc in its closure. -/
theorem exists_two_sectors {p a b : ℂ} (ha : a ≠ p) (hb : b ≠ p) (hab : segment ℝ p a ∩ segment ℝ p b ⊆ {p})
    {r : ℝ} (hr : 0 < r) (hra : r ≤ ‖a - p‖) (hrb : r ≤ ‖b - p‖) :
    ∃ S₁ S₂ : Set ℂ, IsPreconnected S₁ ∧ IsPreconnected S₂ ∧
      S₁ ∪ S₂ = ball p r \ (segment ℝ p a ∪ segment ℝ p b) ∧
      ball p r ∩ (segment ℝ p a ∪ segment ℝ p b) ⊆ closure S₁ ∩ closure S₂ := by
  set u := a - p with hu
  set v := b - p with hv
  have hu0 : u ≠ 0 := sub_ne_zero.mpr ha
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hb
  by_cases hD : cross u v = 0
  · -- The segments are opposite: two half-discs.
    set c : ℝ := (v.re * u.re + v.im * u.im) / (u.re * u.re + u.im * u.im)
    have hc : v = c * u := eq_mul_of_cross_eq_zero hu0 hD
    have hcneg : c < 0 := by
      by_contra hc0
      push Not at hc0
      rcases hc0.lt_or_eq with hc0 | hc0
      · rcases le_or_gt c 1 with hc1 | hc1
        · have hbm : b ∈ segment ℝ p a := mem_segment_iff_eq_mul.mpr ⟨c, hc0.le, hc1, hc⟩
          exact hb (hab ⟨hbm, right_mem_segment ℝ p b⟩)
        · have ham : a ∈ segment ℝ p b := by
            refine mem_segment_iff_eq_mul.mpr ⟨c⁻¹, inv_nonneg.mpr hc0.le, inv_le_one_of_one_le₀ hc1.le, ?_⟩
            rw [← hv, hc, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc0.ne', Complex.ofReal_one,
              one_mul]
          exact ha (hab ⟨right_mem_segment ℝ p a, ham⟩)
      · apply hv0
        rw [hc, ← hc0, Complex.ofReal_zero, zero_mul]
    set f : ℂ → ℝ := fun z => cross u (z - p) with hf
    have hf_add : ∀ z d : ℂ, ∀ ε : ℝ, f (z + ε * d) = f z + ε * cross u d := by
      intro z d ε
      simp only [hf, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have hfT : ∀ z ∈ segment ℝ p a ∪ segment ℝ p b, f z = 0 := by
      rintro z (hz | hz) <;> obtain ⟨l, -, -, hl⟩ := mem_segment_iff_eq_mul.mp hz
      · simp only [hf, hl, ← hu, cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]
        ring
      · simp only [hf, hl, ← hv, hc, cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
    have hTf : ∀ z ∈ ball p r, f z = 0 → z ∈ segment ℝ p a ∪ segment ℝ p b := by
      intro z hz hfz
      set μ : ℝ := ((z - p).re * u.re + (z - p).im * u.im) / (u.re * u.re + u.im * u.im)
      have hμ : z - p = μ * u := eq_mul_of_cross_eq_zero hu0 hfz
      rcases le_or_gt 0 μ with h0 | h0
      · exact Or.inl (mem_segment_of_eq_mul hz hra h0 hμ)
      · refine Or.inr (mem_segment_of_eq_mul hz hrb (div_nonneg_of_nonpos h0.le hcneg.le) ?_)
        rw [← hv, hc, hμ, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hcneg.ne]
    have hcross : 0 < cross u (Complex.I * u) := by
      have := Complex.normSq_pos.mpr hu0
      rw [Complex.normSq_apply] at this
      simp only [cross, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub]
      linarith
    have hfconv : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → f (s • x + t • y) = s * f x + t * f y := by
      intro x y s t hst
      simpa using (cross_sub_affine u p 1 x y s t hst).1
    refine ⟨ball p r ∩ {z | 0 < f z}, ball p r ∩ {z | f z < 0},
      ((convex_ball p r).inter (convex_setOf_pos hfconv)).isPreconnected,
      ((convex_ball p r).inter (convex_setOf_neg hfconv)).isPreconnected, ?_, ?_⟩
    · ext z
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
        · exact ⟨hz, fun hT => by linarith [hfT z hT]⟩
        · exact ⟨hz, fun hT => by linarith [hfT z hT]⟩
      · rintro ⟨hz, hT⟩
        rcases lt_trichotomy (f z) 0 with h | h | h
        · exact Or.inr ⟨hz, h⟩
        · exact absurd (hTf z hz h) hT
        · exact Or.inl ⟨hz, h⟩
    · rintro z ⟨hz, hT⟩
      have h0 := hfT z hT
      refine ⟨mem_closure_ball_inter (d := Complex.I * u) hz fun ε hε => ?_,
        mem_closure_ball_inter (d := -(Complex.I * u)) hz fun ε hε => ?_⟩
      · show 0 < f _
        rw [hf_add, h0]
        positivity
      · show f _ < 0
        rw [hf_add, h0]
        have : cross u (-(Complex.I * u)) = -cross u (Complex.I * u) := by
          simp only [cross, Complex.neg_re, Complex.neg_im]
          ring
        rw [this]
        nlinarith
  · -- The segments span a cone: the open cone and the rest of the disc.
    set D := cross u v
    set s : ℂ → ℝ := fun z => cross (z - p) v / D with hs
    set t : ℂ → ℝ := fun z => cross u (z - p) / D with ht
    have hcoord : ∀ z : ℂ, ∀ α β : ℝ, z - p = α * u + β * v → s z = α ∧ t z = β := by
      intro z α β h
      have e1 : cross (z - p) v = α * D := by
        simp only [h, D, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      have e2 : cross u (z - p) = β * D := by
        simp only [h, D, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      exact ⟨by simp only [hs, e1, mul_div_cancel_right₀ _ hD], by simp only [ht, e2, mul_div_cancel_right₀ _ hD]⟩
    have hdec : ∀ z, z - p = s z * u + t z * v := by
      intro z
      have key : (D : ℂ) * (z - p) = cross (z - p) v * u + cross u (z - p) * v := by
        apply Complex.ext <;>
        · simp only [D, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero]
          ring
      have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
      apply mul_left_cancel₀ hD'
      rw [key, hs, ht]
      push_cast
      field_simp
    have hTa : ∀ z ∈ segment ℝ p a, 0 ≤ s z ∧ t z = 0 := by
      intro z hz
      obtain ⟨l, hl0, -, hl⟩ := mem_segment_iff_eq_mul.mp hz
      obtain ⟨h1, h2⟩ := hcoord z l 0 (by rw [hl]; simp [u])
      exact ⟨h1 ▸ hl0, h2⟩
    have hTb : ∀ z ∈ segment ℝ p b, s z = 0 ∧ 0 ≤ t z := by
      intro z hz
      obtain ⟨l, hl0, -, hl⟩ := mem_segment_iff_eq_mul.mp hz
      obtain ⟨h1, h2⟩ := hcoord z 0 l (by rw [hl]; simp [v])
      exact ⟨h1, h2 ▸ hl0⟩
    have hsconv : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 → s (a • x + b • y) = a * s x + b * s y :=
      fun x y a b h => (cross_sub_affine v p D x y a b h).2
    have htconv : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 → t (a • x + b • y) = a * t x + b * t y :=
      fun x y a b h => (cross_sub_affine u p D x y a b h).1
    have hp : p ∈ ball p r := mem_ball_self hr
    obtain ⟨ε₀, hε₀, hx₀⟩ := exists_pos_add_mem_ball hp (-(u + v))
    have hx₀st := hcoord (p + ε₀ * -(u + v)) (-ε₀) (-ε₀) (by push_cast; ring)
    refine ⟨ball p r ∩ ({z | 0 < s z} ∩ {z | 0 < t z}), (ball p r ∩ {z | s z < 0}) ∪ (ball p r ∩ {z | t z < 0}),
      ((convex_ball p r).inter ((convex_setOf_pos hsconv).inter (convex_setOf_pos htconv))).isPreconnected,
      IsPreconnected.union (p + ε₀ * -(u + v))
        ⟨hx₀, show s _ < 0 by rw [hx₀st.1]; linarith⟩ ⟨hx₀, show t _ < 0 by rw [hx₀st.2]; linarith⟩
        ((convex_ball p r).inter (convex_setOf_neg hsconv)).isPreconnected
        ((convex_ball p r).inter (convex_setOf_neg htconv)).isPreconnected, ?_, ?_⟩
    · ext z
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro (⟨hz, h1, h2⟩ | ⟨hz, h⟩ | ⟨hz, h⟩)
        · refine ⟨hz, ?_⟩
          rintro (hT | hT)
          · linarith [(hTa z hT).2]
          · linarith [(hTb z hT).1]
        · refine ⟨hz, ?_⟩
          rintro (hT | hT)
          · linarith [(hTa z hT).1]
          · linarith [(hTb z hT).1]
        · refine ⟨hz, ?_⟩
          rintro (hT | hT)
          · linarith [(hTa z hT).2]
          · linarith [(hTb z hT).2]
      · rintro ⟨hz, hT⟩
        by_cases h1 : s z < 0
        · exact Or.inr (Or.inl ⟨hz, h1⟩)
        by_cases h2 : t z < 0
        · exact Or.inr (Or.inr ⟨hz, h2⟩)
        push Not at h1 h2
        rcases h1.lt_or_eq with h1 | h1
        · rcases h2.lt_or_eq with h2 | h2
          · exact Or.inl ⟨hz, h1, h2⟩
          · exfalso
            apply hT
            left
            refine mem_segment_of_eq_mul hz hra h1.le ?_
            rw [hdec z, ← h2]
            simp [u]
        · exfalso
          apply hT
          right
          refine mem_segment_of_eq_mul hz hrb h2 ?_
          rw [hdec z, ← h1]
          simp [v]
    · rintro z ⟨hz, hT⟩
      rcases hT with hT | hT
      · obtain ⟨-, ht0⟩ := hTa z hT
        refine ⟨mem_closure_ball_inter (d := u + v) hz fun ε hε => ?_,
          closure_mono subset_union_right (mem_closure_ball_inter (d := -v) hz fun ε hε => ?_)⟩
        · obtain ⟨h1, h2⟩ := hcoord (z + ε * (u + v)) (s z + ε) ε
            (by rw [add_sub_right_comm, hdec z, ht0]; push_cast; ring)
          exact ⟨show 0 < s _ by rw [h1]; linarith [(hTa z hT).1], show 0 < t _ by rw [h2]; exact hε⟩
        · obtain ⟨-, h2⟩ := hcoord (z + ε * -v) (s z) (-ε)
            (by rw [add_sub_right_comm, hdec z, ht0]; push_cast; ring)
          show t _ < 0
          rw [h2]
          linarith
      · obtain ⟨hs0, -⟩ := hTb z hT
        refine ⟨mem_closure_ball_inter (d := u + v) hz fun ε hε => ?_,
          closure_mono subset_union_left (mem_closure_ball_inter (d := -u) hz fun ε hε => ?_)⟩
        · obtain ⟨h1, h2⟩ := hcoord (z + ε * (u + v)) ε (t z + ε)
            (by rw [add_sub_right_comm, hdec z, hs0]; push_cast; ring)
          exact ⟨show 0 < s _ by rw [h1]; exact hε, show 0 < t _ by rw [h2]; linarith [(hTb z hT).2]⟩
        · obtain ⟨h1, -⟩ := hcoord (z + ε * -u) (-ε) (t z)
            (by rw [add_sub_right_comm, hdec z, hs0]; push_cast; ring)
          show s _ < 0
          rw [h1]
          linarith

end Complex
