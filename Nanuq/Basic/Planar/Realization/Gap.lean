module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Anticlockwise angles between directions

`RealizationAux.gap x y` is the anticlockwise angle from the direction of `x` to that of `y`, in `(0, 2π]`, the full
turn `2π` when the directions agree; it is `PlanarBridge.gap`. The rotation system of a drawing turns each dart to the
dart at the least such angle (`SimpleGraph.PlaneDrawing.gap_rot_le`); the realization of a rotation system chooses
the directions of the arcs so that these angles give the prescribed rotation.
-/

@[expose] public noncomputable section

open Set Complex

namespace RealizationAux

/-- The anticlockwise angle from the direction of `x` to that of `y`, in `(0, 2π]`. -/
def gap (x y : ℂ) : ℝ := toIocMod Real.two_pi_pos 0 (arg y - arg x)

/-- The anticlockwise angle lies in `(0, 2π]`. -/
theorem gap_mem_Ioc (x y : ℂ) : gap x y ∈ Ioc 0 (2 * Real.pi) := by
  unfold gap
  simpa using toIocMod_mem_Ioc Real.two_pi_pos 0 (arg y - arg x)

/-- The anticlockwise angle is positive. -/
theorem gap_pos (x y : ℂ) : 0 < gap x y := (gap_mem_Ioc x y).1

/-- The anticlockwise angle is at most a full turn. -/
theorem gap_le (x y : ℂ) : gap x y ≤ 2 * Real.pi := (gap_mem_Ioc x y).2

/-- The angle `θ ∈ (0, 2π]` is the anticlockwise angle from `x` to `y` iff it turns the argument of `x` into that of
`y`, as angles. -/
theorem gap_eq_iff {x y : ℂ} {θ : ℝ} :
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
theorem coe_arg_eq_add_gap (x y : ℂ) : (arg y : Real.Angle) = (arg x : Real.Angle) + gap x y :=
  (gap_eq_iff.1 rfl).2

/-- The anticlockwise angle depends only on the difference of the arguments, as angles. -/
theorem gap_congr {x y x' y' : ℂ}
    (h : (arg y' : Real.Angle) - arg x' = (arg y : Real.Angle) - arg x) : gap x' y' = gap x y := by
  rw [gap_eq_iff]
  refine ⟨gap_mem_Ioc x y, ?_⟩
  have := coe_arg_eq_add_gap x y
  rw [sub_eq_iff_eq_add] at h
  rw [h, this]
  abel

/-- The angle from a direction to itself is the full turn. -/
theorem gap_self (x : ℂ) : gap x x = 2 * Real.pi := by
  rw [gap_eq_iff]
  refine ⟨⟨Real.two_pi_pos, le_rfl⟩, ?_⟩
  rw [Real.Angle.coe_two_pi, add_zero]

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
theorem coe_arg_exp_mul_I (θ : ℝ) : (arg (exp (θ * I)) : Real.Angle) = θ := by
  rw [arg_exp_mul_I]
  exact Real.Angle.coe_toIocMod _ _

/-- The anticlockwise angle from `1` to `e^{iθ}` is `θ`, for `θ ∈ (0, 2π]`. -/
theorem gap_one_exp {θ : ℝ} (hθ : θ ∈ Ioc 0 (2 * Real.pi)) : gap 1 (exp (θ * I)) = θ := by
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

/-- Two directions at the same angle from `x` agree up to a positive factor. -/
theorem eq_ofReal_mul_of_gap_eq {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : gap x y = gap x z) :
    ∃ r : ℝ, 0 < r ∧ z = r * y := by
  have hy' := eq_of_gap_eq hx hy rfl
  have hz' := eq_of_gap_eq hx hz h.symm
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set w := x * exp (↑(gap x y) * I)
  have ha : 0 < ‖y‖ / ‖x‖ := div_pos hyn hxn
  have hb : 0 < ‖z‖ / ‖x‖ := div_pos hzn hxn
  refine ⟨(‖z‖ / ‖x‖) / (‖y‖ / ‖x‖), div_pos hb ha, ?_⟩
  calc z = ((‖z‖ / ‖x‖ : ℝ) : ℂ) * w := hz'
    _ = (((‖z‖ / ‖x‖) / (‖y‖ / ‖x‖) : ℝ) : ℂ) * (((‖y‖ / ‖x‖ : ℝ) : ℂ) * w) := by
        conv_rhs => rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ ha.ne']
    _ = _ := by rw [← hy']

end RealizationAux
