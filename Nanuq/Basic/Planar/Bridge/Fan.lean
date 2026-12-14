module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Connected.Basic
public import Nanuq.Basic.Analysis.Convex.Topology

/-!
# Fans and strips beside a polygonal arc

The local geometry behind the faces of a plane graph seen from its rotation system
(`Nanuq/Basic/Planar/Bridge.lean`). Near a point `c`, the directions are compared by their arguments: `gap a b` is the
anticlockwise angle from the direction of `a` to that of `b`. A fan at `c` is a set of points `c + t e^{iθ} w` with
`t` and `θ` in open intervals; it is connected. Along a polygonal arc, the fans on the right of the arc at its corners
and thin strips on the right of its segments link up, so the right side of an arc lies in one region of the
complement of any set that meets the arc only along it, away from its ends (`fan_subset_chain`).

## Main definitions

* `Complex.gap a b`: the anticlockwise angle from `a` to `b`, in `(0, 2π]`.
* `Complex.fan c w ρ α β`: the points `c + t e^{iθ} w` with `0 < t < ρ` and `α < θ < β`.

## Main results

* `Complex.eq_mul_exp_gap`, `Complex.eq_of_gap_eq`: `b` is `a` turned by `gap a b` and scaled.
* `Complex.gap_eq_sub`: gaps add up around a point.
* `Complex.gap_mul_mul`, `Complex.gap_mul_exp`: turning both directions keeps the gap; the gap from `x` to `x e^{iθ}`
  is `θ`.
* `Complex.fan_subset_chain`: the fans on the right of a polygonal arc at its two ends lie in one region. The fans on
  the right of a segment at its two ends, and the fan on the right of a corner of two segments, link up along it.
-/

@[expose] public noncomputable section

open Set Complex Filter Topology Metric

namespace Complex

/-! ### Angles -/

/-- The anticlockwise angle from the direction of `a` to that of `b`, in `(0, 2π]`; it is `2π` when `a` and `b` have
the same argument. -/
def gap (a b : ℂ) : ℝ := toIocMod Real.two_pi_pos 0 (arg b - arg a)

theorem gap_mem_Ioc (a b : ℂ) : gap a b ∈ Ioc 0 (2 * Real.pi) := by
  have := toIocMod_mem_Ioc Real.two_pi_pos 0 (arg b - arg a)
  simpa [gap] using this

theorem gap_pos (a b : ℂ) : 0 < gap a b := (gap_mem_Ioc a b).1

theorem gap_le (a b : ℂ) : gap a b ≤ 2 * Real.pi := (gap_mem_Ioc a b).2

/-- `gap a b` differs from `arg b - arg a` by a multiple of `2π`. -/
theorem exists_gap_eq (a b : ℂ) : ∃ k : ℤ, gap a b = arg b - arg a + k * (2 * Real.pi) := by
  refine ⟨-toIocDiv Real.two_pi_pos 0 (arg b - arg a), ?_⟩
  rw [gap, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
  push_cast
  ring

/-- Directions with the same argument are a full turn apart. -/
theorem gap_eq_of_arg_eq {a b : ℂ} (h : arg a = arg b) : gap a b = 2 * Real.pi := by
  rw [gap, h, sub_self, toIocMod_eq_iff]
  exact ⟨⟨Real.two_pi_pos, by simp⟩, -1, by simp⟩

theorem gap_self (a : ℂ) : gap a a = 2 * Real.pi := gap_eq_of_arg_eq rfl

end Complex

namespace Real

/-- An angle in `(0, 2π]` is its own representative modulo `2π` in `(0, 2π]`. -/
theorem toIocMod_two_pi_of_mem {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 2 * Real.pi) : toIocMod Real.two_pi_pos 0 x = x :=
  (toIocMod_eq_self _).2 ⟨h0, by simpa using h1⟩

/-- An angle in `(-2π, 0]` has the representative `x + 2π` modulo `2π` in `(0, 2π]`. -/
theorem toIocMod_two_pi_of_mem_neg {x : ℝ} (h0 : -(2 * Real.pi) < x) (h1 : x ≤ 0) :
    toIocMod Real.two_pi_pos 0 x = x + 2 * Real.pi := by
  rw [toIocMod_eq_iff]
  exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩

/-- An integer `k` with `k · 2π` strictly between `-2π` and `2π` is `0`. -/
theorem int_eq_zero_of_mul_two_pi {k : ℤ} {x : ℝ} (h : x = k * (2 * Real.pi)) (h1 : -(2 * Real.pi) < x)
    (h2 : x < 2 * Real.pi) : k = 0 := by
  have hp := Real.pi_pos
  have a : (k : ℝ) < 1 := by nlinarith
  have b : (-1 : ℝ) < k := by nlinarith
  have a' : k < 1 := by exact_mod_cast a
  have b' : -1 < k := by exact_mod_cast b
  omega

end Real

namespace Complex

/-- Two directions at the same gap from a third have the same argument. -/
theorem arg_eq_of_gap_eq {a b c : ℂ} (h : gap a b = gap a c) : arg b = arg c := by
  obtain ⟨k, hk⟩ := exists_gap_eq a b
  obtain ⟨m, hm⟩ := exists_gap_eq a c
  have h1 : arg b - arg c = ((m - k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
  have := Real.int_eq_zero_of_mul_two_pi h1 (by linarith [neg_pi_lt_arg b, arg_le_pi c, neg_pi_lt_arg c, arg_le_pi b])
    (by linarith [neg_pi_lt_arg b, arg_le_pi c, neg_pi_lt_arg c, arg_le_pi b])
  rw [this] at h1
  simp at h1
  linarith

/-- Gaps add up: if `b` comes before `c` anticlockwise from `a`, the gap from `b` to `c` is the difference. -/
theorem gap_eq_sub {a b c : ℂ} (h : gap a b < gap a c) : gap b c = gap a c - gap a b := by
  rw [gap, toIocMod_eq_iff]
  refine ⟨⟨by linarith, by linarith [gap_le a c, gap_pos a b]⟩, ?_⟩
  obtain ⟨k, hk⟩ := exists_gap_eq a b
  obtain ⟨m, hm⟩ := exists_gap_eq a c
  refine ⟨k - m, ?_⟩
  rw [zsmul_eq_mul, hk, hm]
  push_cast
  ring

/-- `b` is `a` turned anticlockwise by `gap a b`, and scaled. -/
theorem eq_mul_exp_gap {a : ℂ} (b : ℂ) (ha : a ≠ 0) :
    b = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * exp (gap a b * I) * a := by
  obtain ⟨k, hk⟩ := exists_gap_eq a b
  have e1 : exp (gap a b * I) = exp (arg b * I) * exp (-(arg a * I)) := by
    rw [hk, ← exp_add]
    have : ((arg b - arg a + k * (2 * Real.pi) : ℝ) : ℂ) * I =
        (arg b * I + -(arg a * I)) + k * (2 * Real.pi * I) := by push_cast; ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have e2 : exp (-(arg a * I)) * a = ‖a‖ := by
    calc exp (-(arg a * I)) * a = exp (-(arg a * I)) * (‖a‖ * exp (arg a * I)) := by
          rw [norm_mul_exp_arg_mul_I]
      _ = ‖a‖ * exp (-(arg a * I) + arg a * I) := by rw [exp_add]; ring
      _ = ‖a‖ := by simp
  have hna : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  rw [e1, mul_assoc, mul_assoc, e2]
  push_cast
  field_simp
  exact (norm_mul_exp_arg_mul_I b).symm

/-- Equal points `t e^{iθ} w = τ e^{iφ} w`, `t > 0`: the angles differ by a multiple of `2π`. -/
theorem exists_int_of_mul_exp_eq {t τ θ φ : ℝ} {w : ℂ} (ht : 0 < t) (hτ : 0 ≤ τ) (hw : w ≠ 0)
    (h : (t : ℂ) * exp (θ * I) * w = τ * exp (φ * I) * w) : ∃ k : ℤ, θ = φ + k * (2 * Real.pi) := by
  have h1 : (t : ℂ) * exp (θ * I) = τ * exp (φ * I) := mul_right_cancel₀ hw h
  have h2 : t = τ := by
    have := congrArg norm h1
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hτ] at this
    simpa using this
  subst h2
  have h3 : exp (θ * I) = exp (φ * I) := mul_left_cancel₀ (by exact_mod_cast ht.ne') h1
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
  refine ⟨n, ?_⟩
  have := congrArg im hn
  simpa using this

/-- The angle `θ ∈ (0, 2π]` is the anticlockwise angle from `x` to `y` iff it turns the argument of `x` into that of
`y`, as angles. -/
private theorem gap_eq_iff {x y : ℂ} {θ : ℝ} :
    gap x y = θ ↔ θ ∈ Ioc 0 (2 * Real.pi) ∧ (arg y : Real.Angle) = (arg x : Real.Angle) + θ := by
  unfold gap
  rw [toIocMod_eq_iff, zero_add]
  refine and_congr Iff.rfl ⟨fun ⟨k, hk⟩ => ?_, fun h => ?_⟩
  · rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨k, by rw [zsmul_eq_mul] at hk; linarith⟩
  · rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [zsmul_eq_mul]; linarith⟩

/-- The anticlockwise angle from `x` turns the argument of `x` into that of `y`, as angles. -/
private theorem coe_arg_eq_add_gap (x y : ℂ) : (arg y : Real.Angle) = (arg x : Real.Angle) + gap x y :=
  (gap_eq_iff.1 rfl).2

/-- The anticlockwise angle depends only on the difference of the arguments, as angles. -/
private theorem gap_congr {x y x' y' : ℂ}
    (h : (arg y' : Real.Angle) - arg x' = (arg y : Real.Angle) - arg x) : gap x' y' = gap x y := by
  rw [gap_eq_iff]
  refine ⟨gap_mem_Ioc x y, ?_⟩
  have := coe_arg_eq_add_gap x y
  rw [sub_eq_iff_eq_add] at h
  rw [h, this]
  abel

/-- A positive factor of the second direction does not change the angle. -/
theorem gap_ofReal_mul_right {r : ℝ} (hr : 0 < r) (x y : ℂ) : gap x (r * y) = gap x y := by
  unfold gap
  rw [arg_ofReal_mul hr]

/-- A positive factor of the first direction does not change the angle. -/
theorem gap_ofReal_mul_left {r : ℝ} (hr : 0 < r) (x y : ℂ) : gap (r * x) y = gap x y := by
  unfold gap
  rw [arg_ofReal_mul hr]

/-- Turning both directions by the same angle keeps the angle between them. -/
theorem gap_mul_mul {c x y : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) : gap (c * x) (c * y) = gap x y := by
  apply gap_congr
  rw [arg_mul_coe_angle hc hx, arg_mul_coe_angle hc hy]
  abel

/-- The argument of `e^{iθ}` is `θ`, as an angle. -/
private theorem coe_arg_exp_mul_I (θ : ℝ) : (arg (exp (θ * I)) : Real.Angle) = θ := by
  rw [arg_exp_mul_I]
  exact Real.Angle.coe_toIocMod _ _

/-- The anticlockwise angle from `1` to `e^{iθ}` is `θ`, for `θ ∈ (0, 2π]`. -/
private theorem gap_one_exp {θ : ℝ} (hθ : θ ∈ Ioc 0 (2 * Real.pi)) : gap 1 (exp (θ * I)) = θ := by
  rw [gap_eq_iff]
  refine ⟨hθ, ?_⟩
  rw [coe_arg_exp_mul_I, arg_one, Real.Angle.coe_zero, zero_add]

/-- The anticlockwise angle from `x` to `x e^{iθ}` is `θ`, for `θ ∈ (0, 2π]`. -/
theorem gap_mul_exp {x : ℂ} (hx : x ≠ 0) {θ : ℝ} (hθ : θ ∈ Ioc 0 (2 * Real.pi)) :
    gap x (x * exp (θ * I)) = θ := by
  have h := gap_mul_mul hx one_ne_zero (exp_ne_zero (θ * I))
  rw [mul_one] at h
  rw [h, gap_one_exp hθ]

/-- A direction at the angle `θ` from `x` is a positive multiple of `x e^{iθ}`. -/
theorem eq_of_gap_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {θ : ℝ} (h : gap x y = θ) :
    y = ((‖y‖ / ‖x‖ : ℝ) : ℂ) * (x * exp (θ * I)) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hr : 0 < ‖y‖ / ‖x‖ := div_pos hyn hxn
  apply ext_norm_arg
  · rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    field_simp
  · rw [arg_ofReal_mul hr, ← arg_coe_angle_eq_iff, arg_mul_coe_angle hx (exp_ne_zero _), coe_arg_exp_mul_I]
    rw [← h]
    exact coe_arg_eq_add_gap x y

/-- `exp (θ i) = cos θ + i sin θ`, with real cosine and sine. -/
private theorem exp_mul_I_eq (θ : ℝ) : exp (θ * I) = (Real.cos θ : ℂ) + Real.sin θ * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-! ### Fans -/

/-- The fan at `c` of base direction `w`: the points `c + t e^{iθ} w` with `0 < t < ρ` and `α < θ < β`. -/
def fan (c w : ℂ) (ρ α β : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => c + (p.1 : ℂ) * exp ((p.2 : ℂ) * I) * w) '' Ioo 0 ρ ×ˢ Ioo α β

theorem mem_fan {c w z : ℂ} {ρ α β : ℝ} :
    z ∈ fan c w ρ α β ↔ ∃ t ∈ Ioo 0 ρ, ∃ θ ∈ Ioo α β, z = c + t * exp (θ * I) * w := by
  simp only [fan, mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨t, θ, ⟨ht, hθ⟩, rfl⟩
    exact ⟨t, ht, θ, hθ, rfl⟩
  · rintro ⟨t, ht, θ, hθ, rfl⟩
    exact ⟨t, θ, ⟨ht, hθ⟩, rfl⟩

theorem isPreconnected_fan (c w : ℂ) (ρ α β : ℝ) : IsPreconnected (fan c w ρ α β) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop : Continuous _).continuousOn

private theorem fan_mono {c w : ℂ} {ρ ρ' α β : ℝ} (h : ρ ≤ ρ') : fan c w ρ α β ⊆ fan c w ρ' α β := by
  intro z hz
  obtain ⟨t, ht, θ, hθ, rfl⟩ := mem_fan.1 hz
  exact mem_fan.2 ⟨t, ⟨ht.1, ht.2.trans_le h⟩, θ, hθ, rfl⟩

/-- A fan of base `μ e^{iφ} w`, `μ > 0`, is a fan of base `w`, with the angles turned by `φ`. -/
private theorem fan_rebase (c w : ℂ) {μ : ℝ} (hμ : 0 < μ) (φ ρ α β : ℝ) :
    fan c ((μ : ℂ) * exp (φ * I) * w) ρ α β = fan c w (ρ * μ) (α + φ) (β + φ) := by
  ext z
  simp only [mem_fan]
  constructor
  · rintro ⟨t, ⟨ht0, htρ⟩, θ, ⟨hα, hβ⟩, rfl⟩
    refine ⟨t * μ, ⟨by positivity, by nlinarith⟩, θ + φ, ⟨by linarith, by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, exp_add]
    ring
  · rintro ⟨t, ⟨ht0, htρ⟩, θ, ⟨hα, hβ⟩, rfl⟩
    refine ⟨t / μ, ⟨by positivity, by rwa [div_lt_iff₀ hμ]⟩, θ - φ, ⟨by linarith, by linarith⟩, ?_⟩
    have : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    push_cast
    rw [sub_mul, exp_sub]
    field_simp

/-- `fan_rebase`, for a base given by an equation. -/
theorem fan_rebase' {c w w' : ℂ} {μ φ : ℝ} (hμ : 0 < μ) (h : w' = (μ : ℂ) * exp (φ * I) * w) (ρ α β : ℝ) :
    fan c w' ρ α β = fan c w (ρ * μ) (α + φ) (β + φ) := by
  rw [h]
  exact fan_rebase c w hμ φ ρ α β

/-- The points `c + r e^{-ir} w`, for small `r > 0`, lie in the fan just clockwise of `w`. -/
theorem mem_fan_of_lt {c w : ℂ} {ρ κ r : ℝ} (hr : 0 < r) (hρ : r < ρ) (hκ : r < κ) :
    c + (r : ℂ) * exp (-((r : ℂ) * I)) * w ∈ fan c w ρ (-κ) 0 :=
  mem_fan.2 ⟨r, ⟨hr, hρ⟩, -r, ⟨by linarith, by linarith⟩, by push_cast; ring_nf⟩

theorem eventually_mem_fan (c w : ℂ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, c + (r : ℂ) * exp (-((r : ℂ) * I)) * w ∈ fan c w ρ (-κ) 0 := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ hκ)] with r hr
  exact mem_fan_of_lt hr.1 (hr.2.trans_le (min_le_left _ _)) (hr.2.trans_le (min_le_right _ _))

/-- A preconnected set in `Xᶜ` that meets the component of `z` lies in it. -/
private theorem subset_cc {X S : Set ℂ} {q z : ℂ} (hS : IsPreconnected S) (hSX : S ⊆ Xᶜ) (hq : q ∈ S)
    (hqz : q ∈ connectedComponentIn Xᶜ z) : S ⊆ connectedComponentIn Xᶜ z := by
  rw [connectedComponentIn_eq hqz]
  exact hS.subset_connectedComponentIn hq hSX

/-! ### The right side of a segment and of a corner -/

/-- The right side of a segment from `a` to `b`, which `X` meets only along the segment away from its ends: the fan
just clockwise of the segment at `a` and the fan just anticlockwise of it at `b` lie in one region of `Xᶜ`, linked by a
thin strip along the segment. -/
private theorem fan_subset_of_segment {a b z : ℂ} (hab : a ≠ b) {X Z : Set ℂ} (hZ : IsClosed Z)
    (hX : X ⊆ segment ℝ a b ∪ Z) (hZs : Disjoint Z (openSegment ℝ a b))
    {ρa κa ρb κb : ℝ} (hρa : 0 < ρa) (hκa : 0 < κa) (hρb : 0 < ρb) (hκb : 0 < κb)
    (hB : fan b (a - b) ρb 0 κb ⊆ Xᶜ) (hz : fan a (b - a) ρa (-κa) 0 ⊆ connectedComponentIn Xᶜ z) :
    fan b (a - b) ρb 0 κb ⊆ connectedComponentIn Xᶜ z := by
  set δ := b - a with hδ
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 hab.symm
  have hnδ : 0 < ‖δ‖ := norm_pos_iff.2 hδ0
  have hma : 0 < min ρa 1 := lt_min hρa one_pos
  have hmb : 0 < min ρb 1 := lt_min hρb one_pos
  have hma1 := min_le_right ρa 1
  have hmb1 := min_le_right ρb 1
  have hma2 := min_le_left ρa 1
  have hmb2 := min_le_left ρb 1
  set t₁ := min ρa 1 / 3 with ht₁
  set t₂ := 1 - min ρb 1 / 3 with ht₂
  -- the compact middle piece of the segment, away from `Z`
  set K := (fun t : ℝ => a + (t : ℂ) * δ) '' Icc t₁ t₂
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKZ : K ⊆ Zᶜ := by
    rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩ hzZ
    refine hZs.ne_of_mem hzZ ?_ rfl
    rw [openSegment_eq_image']
    exact ⟨t, ⟨by linarith, by linarith⟩, by simp [δ, Complex.real_smul]⟩
  obtain ⟨ε, hε, hεK⟩ := hKc.exists_cthickening_subset_open hZ.isOpen_compl hKZ
  set σ := ε / (2 * ‖δ‖) with hσdef
  have hσ : 0 < σ := by positivity
  -- the strip on the right of the piece
  set S := (fun p : ℝ × ℝ => a + (p.1 : ℂ) * δ - I * p.2 * δ) '' Ioo t₁ t₂ ×ˢ Ioo 0 σ
  have hSc : IsPreconnected S :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop : Continuous _).continuousOn
  have hSX : S ⊆ Xᶜ := by
    rintro _ ⟨⟨t, s⟩, ⟨⟨ht1, ht2⟩, ⟨hs0, hsσ⟩⟩, rfl⟩ hx
    rcases hX hx with h | h
    · rw [segment_eq_image'] at h
      obtain ⟨τ, -, hτ⟩ := h
      simp only [Complex.real_smul] at hτ
      have h0 : ((τ : ℂ) - t + I * s) * δ = 0 := by
        linear_combination hτ
      rcases mul_eq_zero.1 h0 with h0 | h0
      · have := congrArg im h0
        simp at this
        linarith
      · exact hδ0 h0
    · have hK : a + (t : ℂ) * δ ∈ K := ⟨t, ⟨ht1.le, ht2.le⟩, rfl⟩
      have hd : dist (a + (t : ℂ) * δ - I * s * δ) (a + t * δ) ≤ ε := by
        rw [dist_eq_norm]
        have : a + (t : ℂ) * δ - I * s * δ - (a + t * δ) = -(I * s * δ) := by ring
        rw [this, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hs0.le,
          one_mul]
        have : s * ‖δ‖ ≤ σ * ‖δ‖ := by nlinarith
        rw [hσdef] at this
        field_simp at this
        linarith
      exact hεK (mem_cthickening_of_dist_le _ _ _ _ hK hd) h
  -- the strip meets the fan at `a`
  obtain ⟨q, hqA, hqS⟩ : (fan a δ ρa (-κa) 0 ∩ S).Nonempty := by
    set t₀ := (t₁ + min ρa t₂) / 2 with ht₀def
    have hm : t₁ < min ρa t₂ := lt_min (by linarith) (by linarith)
    have ht₀ : t₁ < t₀ := by linarith
    have ht₀' : t₀ < min ρa t₂ := by linarith
    have ht₀a : t₀ < ρa := ht₀'.trans_le (min_le_left _ _)
    have ht₀b : t₀ < t₂ := ht₀'.trans_le (min_le_right _ _)
    have e1 : ∀ᶠ θ in 𝓝[<] (0 : ℝ), t₁ < t₀ * Real.cos θ := by
      have : Tendsto (fun θ : ℝ => t₀ * Real.cos θ) (𝓝[<] 0) (𝓝 (t₀ * Real.cos 0)) :=
        ((Real.continuous_cos.const_mul t₀).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [Real.cos_zero, mul_one] at this
      exact this.eventually_const_lt ht₀
    have e2 : ∀ᶠ θ in 𝓝[<] (0 : ℝ), -(t₀ * Real.sin θ) < σ := by
      have : Tendsto (fun θ : ℝ => -(t₀ * Real.sin θ)) (𝓝[<] 0) (𝓝 (-(t₀ * Real.sin 0))) :=
        (((Real.continuous_sin.const_mul t₀).neg).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [Real.sin_zero, mul_zero, neg_zero] at this
      exact this.eventually_lt_const hσ
    have e3 : ∀ᶠ θ in 𝓝[<] (0 : ℝ), θ ∈ Ioo (max (-κa) (-Real.pi)) 0 :=
      Ioo_mem_nhdsLT (max_lt (by linarith) (by linarith [Real.pi_pos]))
    obtain ⟨θ, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
    have hsin : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h3.2 (lt_of_le_of_lt (le_max_right _ _) h3.1)
    refine ⟨a + (t₀ : ℂ) * exp (θ * I) * δ,
      mem_fan.2 ⟨t₀, ⟨by linarith, ht₀a⟩, θ, ⟨lt_of_le_of_lt (le_max_left _ _) h3.1, h3.2⟩, rfl⟩, ?_⟩
    refine ⟨(t₀ * Real.cos θ, -(t₀ * Real.sin θ)), ⟨⟨h1, ?_⟩, ⟨by nlinarith, h2⟩⟩, ?_⟩
    · nlinarith [Real.cos_le_one θ]
    · simp only [exp_mul_I_eq]
      push_cast
      ring
  -- the strip meets the fan at `b`
  obtain ⟨q', hqB, hqS'⟩ : (fan b (a - b) ρb 0 κb ∩ S).Nonempty := by
    set t₀ := (1 - t₂ + min ρb (1 - t₁)) / 2 with ht₀def
    have hm : 1 - t₂ < min ρb (1 - t₁) := lt_min (by linarith) (by linarith)
    have ht₀ : 1 - t₂ < t₀ := by linarith
    have ht₀' : t₀ < min ρb (1 - t₁) := by linarith
    have ht₀a : t₀ < ρb := ht₀'.trans_le (min_le_left _ _)
    have ht₀b : t₀ < 1 - t₁ := ht₀'.trans_le (min_le_right _ _)
    have ht₀0 : 0 < t₀ := by linarith
    have e1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 - t₂ < t₀ * Real.cos θ := by
      have : Tendsto (fun θ : ℝ => t₀ * Real.cos θ) (𝓝[>] 0) (𝓝 (t₀ * Real.cos 0)) :=
        ((Real.continuous_cos.const_mul t₀).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [Real.cos_zero, mul_one] at this
      exact this.eventually_const_lt ht₀
    have e2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), t₀ * Real.sin θ < σ := by
      have : Tendsto (fun θ : ℝ => t₀ * Real.sin θ) (𝓝[>] 0) (𝓝 (t₀ * Real.sin 0)) :=
        ((Real.continuous_sin.const_mul t₀).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [Real.sin_zero, mul_zero] at this
      exact this.eventually_lt_const hσ
    have e3 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 (min κb Real.pi) :=
      Ioo_mem_nhdsGT (lt_min hκb Real.pi_pos)
    obtain ⟨θ, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h3.1 (h3.2.trans_le (min_le_right _ _))
    refine ⟨b + (t₀ : ℂ) * exp (θ * I) * (a - b),
      mem_fan.2 ⟨t₀, ⟨ht₀0, ht₀a⟩, θ, ⟨h3.1, h3.2.trans_le (min_le_left _ _)⟩, rfl⟩, ?_⟩
    refine ⟨(1 - t₀ * Real.cos θ, t₀ * Real.sin θ), ⟨⟨?_, by linarith⟩, ⟨by positivity, h2⟩⟩, ?_⟩
    · nlinarith [Real.cos_le_one θ]
    · simp only [exp_mul_I_eq, δ]
      push_cast
      ring
  have hS' := subset_cc hSc hSX hqS (hz hqA)
  exact subset_cc (isPreconnected_fan _ _ _ _ _) hB hqB (hS' hqS')

/-- The fan on the right of a corner: two segments `[a, p]` and `[p, b]` meeting only in `p`, and `X` near `p` only
along them. The fan anticlockwise of `a - p` up to `b - p` misses `X`, and is the fan clockwise of `b - p`. -/
private theorem exists_corner_fan {p a b : ℂ} (ha : a ≠ p) (hb : b ≠ p) (hab : segment ℝ a p ∩ segment ℝ p b ⊆ {p})
    {X Z : Set ℂ} (hZ : IsClosed Z) (hpZ : p ∉ Z) (hX : X ⊆ segment ℝ a p ∪ segment ℝ p b ∪ Z) :
    ∃ ρ κ, 0 < ρ ∧ 0 < κ ∧ fan p (a - p) ρ 0 κ ⊆ Xᶜ ∧
      ∃ ρ', 0 < ρ' ∧ fan p (b - p) ρ' (-κ) 0 = fan p (a - p) ρ 0 κ := by
  have ha0 : a - p ≠ 0 := sub_ne_zero.2 ha
  have hb0 : b - p ≠ 0 := sub_ne_zero.2 hb
  have hna : 0 < ‖a - p‖ := norm_pos_iff.2 ha0
  have hnb : 0 < ‖b - p‖ := norm_pos_iff.2 hb0
  set g := gap (a - p) (b - p)
  set μ := ‖b - p‖ / ‖a - p‖ with hμdef
  have hμ : 0 < μ := by positivity
  have hbe : b - p = (μ : ℂ) * exp (g * I) * (a - p) := eq_mul_exp_gap _ ha0
  have hg2 : g < 2 * Real.pi := by
    rcases (gap_le (a - p) (b - p)).lt_or_eq with h | h
    · exact h
    exfalso
    have he : exp (g * I) = 1 := by
      rw [show g = 2 * Real.pi from h]
      push_cast
      exact exp_two_pi_mul_I
    rw [he, mul_one] at hbe
    set s := min 1 μ / 2 with hsdef
    have hs : 0 < s := by positivity
    have hs1 : s ≤ 1 := by have := min_le_left 1 μ; linarith
    have hsμ : s ≤ μ := by have := min_le_right 1 μ; linarith
    have hq1 : p + (s : ℂ) * (a - p) ∈ segment ℝ a p := by
      rw [segment_symm, segment_eq_image']
      exact ⟨s, ⟨hs.le, hs1⟩, by simp [Complex.real_smul]⟩
    have hq2 : p + (s : ℂ) * (a - p) ∈ segment ℝ p b := by
      rw [segment_eq_image']
      refine ⟨s / μ, ⟨by positivity, by rwa [div_le_one hμ]⟩, ?_⟩
      simp only [Complex.real_smul]
      rw [hbe]
      have : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
      push_cast
      field_simp
    have := hab ⟨hq1, hq2⟩
    rw [mem_singleton_iff, add_eq_left, mul_eq_zero] at this
    rcases this with h0 | h0
    · exact hs.ne' (by exact_mod_cast h0)
    · exact ha0 h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl p hpZ
  refine ⟨ε / ‖a - p‖, g, by positivity, gap_pos _ _, ?_, ε / ‖a - p‖ / μ, by positivity, ?_⟩
  · intro z hz hzX
    obtain ⟨t, ⟨ht0, htρ⟩, θ, ⟨hθ0, hθg⟩, rfl⟩ := mem_fan.1 hz
    rcases hX hzX with (h | h) | h
    · rw [segment_symm, segment_eq_image'] at h
      obtain ⟨τ, ⟨hτ0, -⟩, hτ⟩ := h
      simp only [Complex.real_smul] at hτ
      have : (t : ℂ) * exp (θ * I) * (a - p) = τ * exp (((0 : ℝ) : ℂ) * I) * (a - p) := by
        simp only [ofReal_zero, zero_mul, exp_zero, mul_one]
        linear_combination -hτ
      obtain ⟨k, hk⟩ := exists_int_of_mul_exp_eq ht0 hτ0 ha0 this
      have := Real.int_eq_zero_of_mul_two_pi (x := θ) (k := k) (by linarith) (by linarith) (by linarith)
      rw [this] at hk
      simp at hk
      linarith
    · rw [segment_eq_image'] at h
      obtain ⟨τ, ⟨hτ0, -⟩, hτ⟩ := h
      simp only [Complex.real_smul] at hτ
      rw [hbe] at hτ
      have : (t : ℂ) * exp (θ * I) * (a - p) = ((τ * μ : ℝ) : ℂ) * exp (g * I) * (a - p) := by
        push_cast
        linear_combination -hτ
      obtain ⟨k, hk⟩ := exists_int_of_mul_exp_eq ht0 (by positivity) ha0 this
      have := Real.int_eq_zero_of_mul_two_pi (x := θ - g) (k := k) (by linarith) (by linarith) (by linarith)
      rw [this] at hk
      simp at hk
      linarith
    · apply hball _ h
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_one]
      rwa [lt_div_iff₀ hna] at htρ
  · rw [hbe, fan_rebase _ _ hμ, neg_add_cancel, zero_add, div_mul_cancel₀ _ hμ.ne']

/-! ### The right side of a polygonal arc -/

/-- The right side of a polygonal arc with corners `c 0, …, c n`, which `X` meets only along the arc away from its
ends: the fan just clockwise of the first segment at `c 0` and the fan just anticlockwise of the last segment at
`c n` lie in one region of `Xᶜ`. The fans on the right of the inner corners and strips along the segments link them. -/
theorem fan_subset_chain {n : ℕ} (hn : 0 < n) (c : ℕ → ℂ) (hinj : ∀ j ≤ n, ∀ k ≤ n, c j = c k → j = k)
    (hint : ∀ j < n, ∀ k < n, j ≠ k →
      segment ℝ (c j) (c (j + 1)) ∩ segment ℝ (c k) (c (k + 1)) ⊆ {c j, c (j + 1)})
    {X Y : Set ℂ} (hY : IsClosed Y) (hX : X ⊆ (⋃ k ∈ Iio n, segment ℝ (c k) (c (k + 1))) ∪ Y)
    (hYd : ∀ k < n, ∀ x ∈ segment ℝ (c k) (c (k + 1)), x ≠ c 0 → x ≠ c n → x ∉ Y)
    {ρ κ ρ' κ' : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hρ' : 0 < ρ') (hκ' : 0 < κ')
    (hA : fan (c 0) (c 1 - c 0) ρ (-κ) 0 ⊆ Xᶜ) (hB : fan (c n) (c (n - 1) - c n) ρ' 0 κ' ⊆ Xᶜ)
    {z : ℂ} (hz : z ∈ fan (c 0) (c 1 - c 0) ρ (-κ) 0) :
    fan (c n) (c (n - 1) - c n) ρ' 0 κ' ⊆ connectedComponentIn Xᶜ z := by
  have hmem : ∀ {x : ℂ} {s t : Set ℂ}, x ∈ s → x ∈ t → x ∈ s ∩ t := fun h1 h2 => ⟨h1, h2⟩
  -- one segment
  have step : ∀ k, k < n → ∀ ρa κa ρb κb : ℝ, 0 < ρa → 0 < κa → 0 < ρb → 0 < κb →
      fan (c (k + 1)) (c k - c (k + 1)) ρb 0 κb ⊆ Xᶜ →
      fan (c k) (c (k + 1) - c k) ρa (-κa) 0 ⊆ connectedComponentIn Xᶜ z →
      fan (c (k + 1)) (c k - c (k + 1)) ρb 0 κb ⊆ connectedComponentIn Xᶜ z := by
    intro k hk ρa κa ρb κb h1 h2 h3 h4 hB' hz'
    have hne : c k ≠ c (k + 1) := fun h => by have := hinj k (by omega) (k + 1) (by omega) h; omega
    refine fan_subset_of_segment hne
      (Z := Y ∪ ⋃ j ∈ {j | j < n ∧ j ≠ k}, segment ℝ (c j) (c (j + 1))) ?_ ?_ ?_ h1 h2 h3 h4 hB' hz'
    · exact hY.union (((Set.finite_Iio n).subset (t := {j | j < n ∧ j ≠ k}) fun j hj => hj.1).isClosed_biUnion
        fun j _ => (isCompact_segment ℝ _ _).isClosed)
    · intro x hx
      rcases hX hx with h | h
      · simp only [mem_iUnion, mem_Iio] at h
        obtain ⟨j, hj, hxj⟩ := h
        by_cases hjk : j = k
        · subst hjk
          exact Or.inl hxj
        · exact Or.inr (Or.inr (mem_biUnion (x := j) ⟨hj, hjk⟩ hxj))
      · exact Or.inr (Or.inl h)
    · rw [Set.disjoint_left]
      rintro x hxZ hxo
      have hxs : x ∈ segment ℝ (c k) (c (k + 1)) := openSegment_subset_segment _ _ _ hxo
      have hxk : x ≠ c k := fun h => by
        rw [h, left_mem_openSegment_iff] at hxo
        exact hne hxo
      have hxk1 : x ≠ c (k + 1) := fun h => by
        rw [h, right_mem_openSegment_iff] at hxo
        exact hne hxo
      rcases hxZ with hxY | hxZ
      · refine hYd k hk x hxs ?_ ?_ hxY
        · rintro rfl
          have hk0 : k ≠ 0 := by
            rintro rfl
            exact hxk rfl
          have := hint k hk 0 (by omega) hk0 (hmem hxs (left_mem_segment _ _ _))
          simp only [mem_insert_iff, mem_singleton_iff] at this
          rcases this with h | h
          exacts [hxk h, hxk1 h]
        · rintro rfl
          have hkn : k ≠ n - 1 := by
            intro h
            apply hxk1
            rw [h, Nat.sub_add_cancel hn]
          have := hint k hk (n - 1) (by omega) hkn
            (hmem hxs (by rw [Nat.sub_add_cancel hn]; exact right_mem_segment _ _ _))
          simp only [mem_insert_iff, mem_singleton_iff] at this
          rcases this with h | h
          exacts [hxk h, hxk1 h]
      · simp only [mem_iUnion, mem_ofPred_eq] at hxZ
        obtain ⟨j, ⟨hj, hjk⟩, hxj⟩ := hxZ
        have := hint k hk j hj (Ne.symm hjk) (hmem hxs hxj)
        simp only [mem_insert_iff, mem_singleton_iff] at this
        rcases this with h | h
        exacts [hxk h, hxk1 h]
  -- along the segments, by induction
  have key : ∀ k, k < n → ∃ ρa κa : ℝ, 0 < ρa ∧ 0 < κa ∧
      fan (c k) (c (k + 1) - c k) ρa (-κa) 0 ⊆ connectedComponentIn Xᶜ z := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨ρ, κ, hρ, hκ, (isPreconnected_fan _ _ _ _ _).subset_connectedComponentIn hz hA⟩
    | succ k ih =>
      intro hk
      obtain ⟨ρa, κa, h1, h2, hz'⟩ := ih (by omega)
      have hne1 : c k ≠ c (k + 1) := fun h => by have := hinj k (by omega) (k + 1) (by omega) h; omega
      have hne2 : c (k + 1 + 1) ≠ c (k + 1) := fun h => by
        have := hinj (k + 1 + 1) (by omega) (k + 1) (by omega) h
        omega
      have hcorner : segment ℝ (c k) (c (k + 1)) ∩ segment ℝ (c (k + 1)) (c (k + 1 + 1)) ⊆ {c (k + 1)} := by
        rintro x ⟨hx1, hx2⟩
        have := hint k (by omega) (k + 1) hk (by omega) ⟨hx1, hx2⟩
        simp only [mem_insert_iff, mem_singleton_iff] at this ⊢
        rcases this with h | h
        · exfalso
          have := hint (k + 1) hk k (by omega) (by omega) ⟨hx2, hx1⟩
          simp only [mem_insert_iff, mem_singleton_iff] at this
          rcases this with h' | h'
          · exact hne1 (h.symm.trans h')
          · have := hinj k (by omega) (k + 1 + 1) (by omega) (h.symm.trans h')
            omega
        · exact h
      have hZc : IsClosed (Y ∪ ⋃ j ∈ {j | j < n ∧ j ≠ k ∧ j ≠ k + 1}, segment ℝ (c j) (c (j + 1))) :=
        hY.union (((Set.finite_Iio n).subset (t := {j | j < n ∧ j ≠ k ∧ j ≠ k + 1})
          fun j hj => hj.1).isClosed_biUnion
          fun j _ => (isCompact_segment ℝ _ _).isClosed)
      have hpZ : c (k + 1) ∉ Y ∪ ⋃ j ∈ {j | j < n ∧ j ≠ k ∧ j ≠ k + 1}, segment ℝ (c j) (c (j + 1)) := by
        rintro (h | h)
        · refine hYd k (by omega) _ (right_mem_segment _ _ _) ?_ ?_ h
          · intro h'
            have := hinj (k + 1) (by omega) 0 (by omega) h'
            omega
          · intro h'
            have := hinj (k + 1) (by omega) n le_rfl h'
            omega
        · simp only [mem_iUnion, mem_ofPred_eq] at h
          obtain ⟨j, ⟨hj, hjk, hjk1⟩, hxj⟩ := h
          have := hint j hj k (by omega) hjk (hmem hxj (right_mem_segment _ _ _))
          simp only [mem_insert_iff, mem_singleton_iff] at this
          rcases this with h' | h'
          · have := hinj (k + 1) (by omega) j (by omega) h'
            omega
          · have := hinj (k + 1) (by omega) (j + 1) (by omega) h'
            omega
      have hXc : X ⊆ segment ℝ (c k) (c (k + 1)) ∪ segment ℝ (c (k + 1)) (c (k + 1 + 1)) ∪
          (Y ∪ ⋃ j ∈ {j | j < n ∧ j ≠ k ∧ j ≠ k + 1}, segment ℝ (c j) (c (j + 1))) := by
        intro x hx
        rcases hX hx with h | h
        · simp only [mem_iUnion, mem_Iio] at h
          obtain ⟨j, hj, hxj⟩ := h
          by_cases hjk : j = k
          · subst hjk
            exact Or.inl (Or.inl hxj)
          by_cases hjk1 : j = k + 1
          · subst hjk1
            exact Or.inl (Or.inr hxj)
          exact Or.inr (Or.inr (mem_biUnion (x := j) ⟨hj, hjk, hjk1⟩ hxj))
        · exact Or.inr (Or.inl h)
      obtain ⟨ρb, κb, h3, h4, hB', ρ'', h5, heq⟩ := exists_corner_fan hne1 hne2 hcorner hZc hpZ hXc
      have := step k (by omega) ρa κa ρb κb h1 h2 h3 h4 hB' hz'
      exact ⟨ρ'', κb, h5, h4, heq ▸ this⟩
  obtain ⟨ρa, κa, h1, h2, hz'⟩ := key (n - 1) (by omega)
  have e : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have := step (n - 1) (by omega) ρa κa ρ' κ' h1 h2 hρ' hκ' (by rw [e]; exact hB) hz'
  rwa [e] at this

end Complex
