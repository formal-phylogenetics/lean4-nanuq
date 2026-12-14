module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Nanuq.Basic.Analysis.Convex.Topology

/-!
# The parity of the crossings of a horizontal ray with a polygon

For a polygon `Q` of the plane `ℂ` none of whose sides is horizontal, `Polygon.crossingParity Q z` is the parity of
the number of sides that the horizontal ray `{z + t | t > 0}` crosses. A side crosses the ray if exactly one of its
ends lies at or below the height of `z`, and the point of the side at that height lies right of `z`. A corner on the
ray then counts, modulo `2`, exactly when its two sides leave it on different sides of the ray.

The parity of the crossings of a ray is the classical argument that the complement of a polygon has at least two
regions; Diestel, *Graph Theory* (GTM 173), states Theorem 4.1.1 without proof.

## Main results

* `Polygon.crossingParity_eventually_eq`: the parity is locally constant off the polygon.
* `Polygon.crossingParity_flip`: the parity differs at two points on either side of the midpoint of a side, close to
  it.
* `Polygon.exists_rotation`: a polygon with nondegenerate sides has a rotated copy with no horizontal side.
-/

public section

open Set Filter Topology

namespace Polygon

/-- `1` if `v` lies on or below the horizontal line through `z`, `0` otherwise. -/
private noncomputable def below (v z : ℂ) : ZMod 2 := if v.im ≤ z.im then 1 else 0

/-- The real part of the point at height `y` of the line through `a` and `b` (for `a.im ≠ b.im`). -/
private noncomputable def lineRe (a b : ℂ) (y : ℝ) : ℝ := a.re + (y - a.im) * (b.re - a.re) / (b.im - a.im)

/-- `1` if `z` lies strictly left of the line through `a` and `b`, at the height of `z`. -/
private noncomputable def leftOf (a b z : ℂ) : ZMod 2 := if z.re < lineRe a b z.im then 1 else 0

/-- The parity of the number of sides of `Q` that the horizontal ray from `z` to the right crosses: a side crosses
it if exactly one of its ends lies at or below the height of `z`, and its point at that height lies right of `z`. -/
noncomputable def crossingParity {n : ℕ} (Q : Polygon ℂ n) (z : ℂ) : ZMod 2 :=
  ∑ j, (below (Q j) z + below (Q (finRotate n j)) z) * leftOf (Q j) (Q (finRotate n j)) z

/-- In `ZMod 2`, `x + x = 0`. -/
private theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

/-- The line through `a` and `b` passes through `a`. -/
private theorem lineRe_left (a b : ℂ) : lineRe a b a.im = a.re := by
  simp [lineRe]

/-- The line through `a` and `b` passes through `b`, if `a.im ≠ b.im`. -/
private theorem lineRe_right {a b : ℂ} (h : a.im ≠ b.im) : lineRe a b b.im = b.re := by
  have : b.im - a.im ≠ 0 := sub_ne_zero.mpr h.symm
  unfold lineRe
  field_simp
  ring

/-- The real part of the point of the line at the height of `z` depends continuously on `z`. -/
private theorem continuous_lineRe (a b : ℂ) : Continuous fun z : ℂ => lineRe a b z.im := by
  unfold lineRe
  fun_prop

/-- On a side that is not horizontal, the real part of a point is given by its height. -/
private theorem lineRe_of_mem_segment {a b z : ℂ} (h : a.im ≠ b.im) (hz : z ∈ segment ℝ a b) :
    lineRe a b z.im = z.re := by
  have hne : b.im - a.im ≠ 0 := sub_ne_zero.mpr h.symm
  rw [segment_eq_image'] at hz
  obtain ⟨θ, -, rfl⟩ := hz
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero, lineRe]
  field_simp
  ring

/-- A point at a height between those of `a` and `b`, on the line through them, lies on the segment. -/
private theorem mem_segment_of_lineRe {a b z : ℂ} (h : a.im ≠ b.im) (hz : lineRe a b z.im = z.re)
    (hy : a.im ≤ z.im ∧ z.im ≤ b.im ∨ b.im ≤ z.im ∧ z.im ≤ a.im) : z ∈ segment ℝ a b := by
  have hne : b.im - a.im ≠ 0 := sub_ne_zero.mpr h.symm
  rw [segment_eq_image']
  refine ⟨(z.im - a.im) / (b.im - a.im), ⟨?_, ?_⟩, ?_⟩
  · rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 0 < b.im - a.im := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      rw [div_le_one this]
      linarith
    · have : b.im - a.im < 0 := lt_of_le_of_ne (by linarith) hne
      rw [div_le_one_of_neg this]
      linarith
  · apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
      rw [← hz, lineRe]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, add_zero]
      field_simp
      ring

/-- A corner off the horizontal line through `z₀` stays on its side of the horizontal line through `z` near `z₀`. -/
private theorem below_eventually_eq {v z₀ : ℂ} (h : v.im ≠ z₀.im) : ∀ᶠ z in 𝓝 z₀, below v z = below v z₀ := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [(Complex.continuous_im.tendsto z₀).eventually_const_lt h] with z hz
    simp [below, hz.le, h.le]
  · filter_upwards [(Complex.continuous_im.tendsto z₀).eventually_lt_const h] with z hz
    simp [below, not_le.mpr hz, not_le.mpr h]

/-- If `z₀` is not on the line through `a` and `b`, at its height, then near `z₀` the points stay on the same side of
the line. -/
private theorem leftOf_eventually_eq {a b z₀ : ℂ} (h : lineRe a b z₀.im ≠ z₀.re) :
    ∀ᶠ z in 𝓝 z₀, leftOf a b z = leftOf a b z₀ := by
  have hc := (continuous_lineRe a b).continuousAt (x := z₀)
  rcases h.lt_or_gt with h | h
  · filter_upwards [ContinuousAt.eventually_lt hc Complex.continuous_re.continuousAt h] with z hz
    simp [leftOf, not_lt.mpr hz.le, not_lt.mpr h.le]
  · filter_upwards [ContinuousAt.eventually_lt Complex.continuous_re.continuousAt hc h] with z hz
    simp [leftOf, hz, h]

/-- If the line through a side meets the horizontal line through `z₀` at `z₀`, but the side does not contain `z₀`,
then near `z₀` both ends of the side lie on the same side of the horizontal line. -/
private theorem below_eventually_eq_below {a b z₀ : ℂ} (hab : a.im ≠ b.im) (hz : lineRe a b z₀.im = z₀.re)
    (hz' : z₀ ∉ segment ℝ a b) : ∀ᶠ z in 𝓝 z₀, below a z = below b z := by
  have hc := Complex.continuous_im.tendsto z₀
  by_cases h1 : z₀.im < a.im ∧ z₀.im < b.im
  · filter_upwards [hc.eventually_lt_const h1.1, hc.eventually_lt_const h1.2] with z ha hb
    simp [below, not_le.mpr ha, not_le.mpr hb]
  by_cases h2 : a.im < z₀.im ∧ b.im < z₀.im
  · filter_upwards [hc.eventually_const_lt h2.1, hc.eventually_const_lt h2.2] with z ha hb
    simp [below, ha.le, hb.le]
  refine absurd (mem_segment_of_lineRe hab hz ?_) hz'
  by_contra hc'
  push Not at h1 h2 hc'
  rcases lt_or_ge z₀.im a.im with h | h
  · linarith [hc'.2 (h1 h)]
  · rcases le_or_gt z₀.im b.im with h' | h'
    · linarith [hc'.1 h]
    · linarith [h2 (lt_of_le_of_ne h (fun e => by linarith [hc'.2 h'.le]))]

/-- **Local constancy.** Off a polygon with no horizontal side, the crossing parity is locally constant. Near `z₀`,
the term of a side changes only if an end of the side has the height of `z₀`; a corner at that height lies on two
sides, whose terms change together. -/
theorem crossingParity_eventually_eq {n : ℕ} {Q : Polygon ℂ n} (hQ : ∀ j, (Q j).im ≠ (Q (finRotate n j)).im) {z₀ : ℂ}
    (hz : ∀ j, z₀ ∉ segment ℝ (Q j) (Q (finRotate n j))) : ∀ᶠ z in 𝓝 z₀, crossingParity Q z = crossingParity Q z₀ := by
  set σ := finRotate n
  set c : Fin n → ZMod 2 := fun j => leftOf (Q j) (Q (σ j)) z₀ with hc
  have key : ∀ z, ∑ j, (below (Q j) z + below (Q (σ j)) z) * c j =
      ∑ k, below (Q k) z * (c k + c (σ.symm k)) := by
    intro z
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [show ∑ j, below (Q (σ j)) z * c j = ∑ j, below (Q (σ j)) z * c (σ.symm (σ j)) by simp]
    exact Equiv.sum_comp σ (fun k => below (Q k) z * c (σ.symm k))
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ j, (below (Q j) z + below (Q (σ j)) z) * leftOf (Q j) (Q (σ j)) z =
      (below (Q j) z + below (Q (σ j)) z) * c j := by
    rw [eventually_all]
    intro j
    by_cases hj : lineRe (Q j) (Q (σ j)) z₀.im = z₀.re
    · filter_upwards [below_eventually_eq_below (hQ j) hj (hz j)] with z hz
      rw [hz, zmod_two_add_self, zero_mul, zero_mul]
    · filter_upwards [leftOf_eventually_eq hj] with z hz
      rw [hz]
  have h2 : ∀ᶠ z in 𝓝 z₀, ∀ k, below (Q k) z * (c k + c (σ.symm k)) =
      below (Q k) z₀ * (c k + c (σ.symm k)) := by
    rw [eventually_all]
    intro k
    by_cases hk : (Q k).im = z₀.im
    · have e1 : c k = if z₀.re < (Q k).re then 1 else 0 := by
        simp only [hc, leftOf, ← hk, lineRe_left]
      have e2 : c (σ.symm k) = if z₀.re < (Q k).re then 1 else 0 := by
        have := lineRe_right (hQ (σ.symm k))
        simp only [Equiv.apply_symm_apply] at this
        simp only [hc, leftOf, Equiv.apply_symm_apply, ← hk, this]
      have : c k + c (σ.symm k) = 0 := by rw [e1, e2, zmod_two_add_self]
      exact Eventually.of_forall fun z => by rw [this, mul_zero, mul_zero]
    · filter_upwards [below_eventually_eq hk] with z hz
      rw [hz]
  filter_upwards [h1, h2] with z hz1 hz2
  unfold crossingParity
  rw [Finset.sum_congr rfl fun j _ => hz1 j, key, Finset.sum_congr rfl fun k _ => hz2 k, ← key]

/-- **The flip across a side.** At two points `m - ε` and `m + ε` on either side of the midpoint `m` of a side, and
close to it, the crossing parities differ: the horizontal segment between them crosses that side and no other. -/
theorem crossingParity_flip {n : ℕ} {Q : Polygon ℂ n} (hQ : ∀ j, (Q j).im ≠ (Q (finRotate n j)).im) (j₀ : Fin n)
    (hm : ∀ j ≠ j₀, (Q j₀ + Q (finRotate n j₀)) / 2 ∉ segment ℝ (Q j) (Q (finRotate n j))) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ j, (Q j₀ + Q (finRotate n j₀)) / 2 - ε ∉ segment ℝ (Q j) (Q (finRotate n j))) ∧
      (∀ j, (Q j₀ + Q (finRotate n j₀)) / 2 + ε ∉ segment ℝ (Q j) (Q (finRotate n j))) ∧
      crossingParity Q ((Q j₀ + Q (finRotate n j₀)) / 2 - ε) =
        crossingParity Q ((Q j₀ + Q (finRotate n j₀)) / 2 + ε) + 1 := by
  set σ := finRotate n
  set a := Q j₀
  set b := Q (σ j₀)
  set m := (a + b) / 2 with hm_def
  have hab : a.im ≠ b.im := hQ j₀
  have hm_seg : m ∈ segment ℝ a b := by
    rw [segment_eq_image']
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    show a + (1 / 2 : ℝ) • (b - a) = (a + b) / 2
    rw [Complex.real_smul]
    push_cast
    ring
  have hm_re : lineRe a b m.im = m.re := lineRe_of_mem_segment hab hm_seg
  have hev : ∀ᶠ z in 𝓝 m, ∀ j, j ≠ j₀ → z ∉ segment ℝ (Q j) (Q (σ j)) := by
    rw [eventually_all]
    intro j
    by_cases hj : j = j₀
    · exact Eventually.of_forall fun _ h => absurd hj h
    · filter_upwards [(isCompact_segment ℝ (Q j) (Q (σ j))).isClosed.isOpen_compl.mem_nhds (hm j hj)] with z hz _
      exact hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have him : ∀ ε : ℝ, (m - ε).im = m.im ∧ (m + ε).im = m.im := fun ε => by simp
  -- the points `m ± ε` are not on the side `j₀`
  have hnot₀ : ∀ ε : ℝ, ε ≠ 0 → m - ε ∉ segment ℝ a b ∧ m + ε ∉ segment ℝ a b := by
    intro ε hε
    constructor
    · intro h
      have := lineRe_of_mem_segment hab h
      rw [(him ε).1, hm_re] at this
      exact hε (by simp at this; linarith)
    · intro h
      have := lineRe_of_mem_segment hab h
      rw [(him ε).2, hm_re] at this
      exact hε (by simp at this; linarith)
  refine ⟨δ / 2, by positivity, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = j₀
    · rw [hj]; exact (hnot₀ (δ / 2) (by positivity)).1
    · refine hball ?_ j hj
      rw [dist_eq_norm]
      simp [abs_of_pos hδ]
      linarith
  · intro j
    by_cases hj : j = j₀
    · rw [hj]; exact (hnot₀ (δ / 2) (by positivity)).2
    · refine hball ?_ j hj
      rw [dist_eq_norm]
      simp [abs_of_pos hδ]
      linarith
  · set ε := δ / 2 with hε
    have hεpos : 0 < ε := by positivity
    have hterm : ∀ j, (below (Q j) (m - ε) + below (Q (σ j)) (m - ε)) * leftOf (Q j) (Q (σ j)) (m - ε) =
        (below (Q j) (m + ε) + below (Q (σ j)) (m + ε)) * leftOf (Q j) (Q (σ j)) (m + ε) +
          if j = j₀ then 1 else 0 := by
      intro j
      have hb1 : ∀ v, below v (m - ε) = below v m := fun v => by simp [below]
      have hb2 : ∀ v, below v (m + ε) = below v m := fun v => by simp [below]
      rw [hb1, hb1, hb2, hb2]
      by_cases hj : j = j₀
      · subst hj
        simp only [ite_true]
        have hs : below a m + below b m = 1 := by
          have hmi : m.im = (a.im + b.im) / 2 := by rw [hm_def]; simp
          rcases hab.lt_or_gt with h | h
          · simp only [below, hmi]
            rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]
            rfl
          · simp only [below, hmi]
            rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
            rfl
        have hl1 : leftOf a b (m - ε) = 1 := by
          simp only [leftOf, (him ε).1, hm_re]
          rw [ite_eq_left (by simp; linarith)]
        have hl2 : leftOf a b (m + ε) = 0 := by
          simp only [leftOf, (him ε).2, hm_re]
          rw [ite_eq_right (by simp; linarith)]
        rw [hs, hl1, hl2]
        rfl
      · simp only [hj, ite_false, add_zero]
        by_cases hs : below (Q j) m = below (Q (σ j)) m
        · rw [hs, zmod_two_add_self, zero_mul, zero_mul]
        · congr 1
          simp only [leftOf, (him ε).1, (him ε).2]
          set L := lineRe (Q j) (Q (σ j)) m.im
          by_contra hne
          have hmid : (m - ε).re < L ∧ L ≤ (m + ε).re := by
            by_cases h1 : (m - ε).re < L
            · refine ⟨h1, ?_⟩
              by_contra h2
              push Not at h2
              rw [ite_eq_left h1, ite_eq_left h2] at hne
              exact hne rfl
            · rw [ite_eq_right h1] at hne
              by_cases h2 : (m + ε).re < L
              · rw [ite_eq_left h2] at hne
                simp at h1 h2
                linarith
              · rw [ite_eq_right h2] at hne
                exact absurd rfl hne
          have hX : (⟨L, m.im⟩ : ℂ) ∈ segment ℝ (Q j) (Q (σ j)) := by
            refine mem_segment_of_lineRe (hQ j) rfl ?_
            simp only [below] at hs
            by_cases h1 : (Q j).im ≤ m.im
            · by_cases h2 : (Q (σ j)).im ≤ m.im
              · rw [ite_eq_left h1, ite_eq_left h2] at hs; exact absurd rfl hs
              · exact Or.inl ⟨h1, (not_le.mp h2).le⟩
            · by_cases h2 : (Q (σ j)).im ≤ m.im
              · exact Or.inr ⟨h2, (not_le.mp h1).le⟩
              · rw [ite_eq_right h1, ite_eq_right h2] at hs; exact absurd rfl hs
          refine hball ?_ j hj hX
          rw [dist_eq_norm]
          have : (⟨L, m.im⟩ : ℂ) - m = ((L - m.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          simp at hmid
          constructor <;> linarith
    unfold crossingParity
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀,
      ite_eq_left (Finset.mem_univ _)]

/-- **The rotation.** A polygon whose consecutive corners are distinct has a rotated copy, by multiplication with
some `w ≠ 0`, with no horizontal side. -/
theorem exists_rotation {n : ℕ} (P : Polygon ℂ n) (hP : ∀ j, P j ≠ P (finRotate n j)) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ j, (P j * w).im ≠ (P (finRotate n j) * w).im := by
  set d : Fin n → ℂ := fun j => P (finRotate n j) - P j
  obtain ⟨t, -, ht⟩ := Set.infinite_univ (α := ℝ).exists_notMem_finset
    (Finset.univ.image fun j => -(d j).re / (d j).im)
  refine ⟨t + Complex.I, fun h => by simpa using congrArg Complex.im h, fun j hj => ?_⟩
  have hd : d j ≠ 0 := sub_ne_zero.mpr (hP j).symm
  have h0 : (d j).re + (d j).im * t = 0 := by
    simp only [d, Complex.sub_re, Complex.sub_im]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at hj
    linarith
  by_cases him : (d j).im = 0
  · apply hd
    apply Complex.ext
    · simpa [him] using h0
    · simpa using him
  · apply ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨j, by field_simp; linarith⟩

end Polygon

namespace Complex

/-- The segment between `x * w` and `y * w` is that between `x` and `y`, multiplied by `w ≠ 0`. -/
theorem mul_mem_segment_iff {x y z w : ℂ} (hw : w ≠ 0) :
    z * w ∈ segment ℝ (x * w) (y * w) ↔ z ∈ segment ℝ x y := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, h⟩
    refine ⟨s, t, hs, ht, hst, mul_right_cancel₀ hw ?_⟩
    rw [← h, add_mul, smul_mul_assoc, smul_mul_assoc]
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s, t, hs, ht, hst, by rw [add_mul, smul_mul_assoc, smul_mul_assoc]⟩

end Complex
