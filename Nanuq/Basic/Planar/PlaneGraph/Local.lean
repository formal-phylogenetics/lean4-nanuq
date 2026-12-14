module

public import Nanuq.Basic.Planar.Arc
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The two sides of a polygonal arc near an interior point

Near a point `x` of its interior, a polygonal arc is the union of two rays from `x` in different directions: the two
segments at `x` if `x` is a corner, the two halves of the segment through `x` otherwise. A small disc about `x` minus
the two rays falls into two connected pieces, the two sides of the arc at `x`, and every point of the arc in the disc
lies in the closure of each side. This is the local picture behind Diestel, *Graph Theory* (GTM 173), Lemma 4.2.2.

The module also gathers facts on arcs that the proofs on plane graphs use: the interior of an arc is connected and
dense in it, two arcs meeting only at a common end form an arc, and finite unions of points and arcs are finite unions
of segments.

## Main results

* `PlaneGraphAux.exists_sides`: a disc minus two rays from its centre in different directions is the union of two
  preconnected sets, each with the rays in its closure.
* `PlaneGraphAux.exists_ball_inter_carrier_eq_rays`: near an interior point, an arc is two rays in different
  directions.
* `PlaneGraphAux.isPreconnected_inner`, `PlaneGraphAux.carrier_subset_closure_inner`: the interior of an arc is
  connected, and the arc is its closure.
* `PlaneGraphAux.exists_append`: two arcs, the first ending where the second starts and meeting only there, form an
  arc.
-/

@[expose] public section

open Set Metric

namespace PlaneGraphAux

/-- The ray from `x` in the direction `d`. -/
def ray (x d : ℂ) : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = x + t * d}

/-- A ray contains its origin. -/
theorem mem_ray_self (x d : ℂ) : x ∈ ray x d := ⟨0, le_rfl, by simp⟩

/-- The argument of `r e^{iθ}`, for `r > 0` and `θ ∈ (-π, π]`, is `θ`. -/
theorem arg_ofReal_mul_exp {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_ofReal_mul hr, Complex.arg_exp_mul_I, toIocMod_eq_self]
  convert hθ using 2
  ring

/-- The modulus of `r e^{iθ}`, for `r ≥ 0`, is `r`. -/
theorem norm_ofReal_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg hr, mul_one]

/-- A disc about `x` minus two rays from `x` in different directions is the union of two preconnected sets, the two
sectors between the rays, and every point of the rays in the disc lies in the closure of each sector. -/
theorem exists_sides {x d₁ d₂ : ℂ} (hd₁ : d₁ ≠ 0) (hd : ∀ t : ℝ, 0 ≤ t → d₂ ≠ t * d₁) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S₁ S₂ : Set ℂ, ball x ε \ (ray x d₁ ∪ ray x d₂) = S₁ ∪ S₂ ∧ IsPreconnected S₁ ∧
      IsPreconnected S₂ ∧ ball x ε ∩ (ray x d₁ ∪ ray x d₂) ⊆ closure S₁ ∩ closure S₂ := by
  have hn₁ : (‖d₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd₁
  have hn₁' : 0 < ‖d₁‖ := norm_pos_iff.2 hd₁
  set c : ℂ := -d₁ / (‖d₁‖ : ℂ) with hc_def
  have hc : ‖c‖ = 1 := by
    rw [hc_def, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn₁'.ne']
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  -- the first ray is the image of the negative real axis
  have hcd : ∀ s : ℝ, c * (-(s : ℂ)) = ((s / ‖d₁‖ : ℝ) : ℂ) * d₁ := by
    intro s; rw [hc_def]; push_cast; field_simp
  set w₂ : ℂ := d₂ / c with hw₂_def
  have hw₂ : d₂ = c * w₂ := by rw [hw₂_def, mul_div_cancel₀ _ hc0]
  have hw₂0 : w₂ ≠ 0 := by
    intro h; apply hd 0 le_rfl; rw [hw₂, h]; simp
  set β := Complex.arg w₂ with hβ_def
  have hβπ : β ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    apply hd (-w₂.re / ‖d₁‖) (div_nonneg (by linarith [h.1]) hn₁'.le)
    rw [hw₂, ← hcd, Complex.ext_iff]
    have hw : w₂ = (w₂.re : ℂ) := Complex.ext (by simp) (by simp [h.2])
    rw [hw]; push_cast; simp
  have hβ₁ : -Real.pi < β := Complex.neg_pi_lt_arg _
  have hβ₂ : β < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) hβπ
  let f : ℝ × ℝ → ℂ := fun p => x + c * ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I))
  have hf : Continuous f := by fun_prop
  have hfx : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ‖f p - x‖ = p.1 := by
    intro p hp
    simp only [f, add_sub_cancel_left]
    rw [norm_mul, hc, one_mul]
    exact norm_ofReal_mul_exp hp _
  -- the points of the rays in terms of `f`
  have hray₁ : ∀ s : ℝ, 0 ≤ s → x + c * (-(s : ℂ)) ∈ ray x d₁ := fun s hs =>
    ⟨s / ‖d₁‖, div_nonneg hs hn₁'.le, by rw [hcd]⟩
  have hf_pi : ∀ s : ℝ, f (s, Real.pi) = x + c * (-(s : ℂ)) := by
    intro s; simp [f, Complex.exp_pi_mul_I]
  have hf_negpi : ∀ s : ℝ, f (s, -Real.pi) = x + c * (-(s : ℂ)) := by
    intro s; simp only [f]; push_cast; rw [neg_mul, Complex.exp_neg_pi_mul_I]; ring
  have hf_β : ∀ t : ℝ, f (t * ‖w₂‖, β) = x + t * d₂ := by
    intro t
    simp only [f]
    rw [hw₂]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w₂]
    push_cast; ring
  -- a point `f (r, θ)` with `r > 0` off the rays
  have hoff : ∀ r θ : ℝ, 0 < r → θ ∈ Ioo (-Real.pi) Real.pi → θ ≠ β → f (r, θ) ∉ ray x d₁ ∪ ray x d₂ := by
    intro r θ hr hθ hθβ hmem
    have harg : Complex.arg ((r : ℂ) * Complex.exp (θ * Complex.I)) = θ :=
      arg_ofReal_mul_exp hr ⟨hθ.1, hθ.2.le⟩
    rcases hmem with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · have h' : (r : ℂ) * Complex.exp (θ * Complex.I) = -((t * ‖d₁‖ : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hc0
        rw [hcd]
        have : x + c * ((r : ℂ) * Complex.exp (θ * Complex.I)) = x + t * d₁ := h
        have h2 : ((t * ‖d₁‖ / ‖d₁‖ : ℝ) : ℂ) = t := by rw [mul_div_cancel_right₀ _ hn₁'.ne']
        rw [h2]; linear_combination this
      rcases ht.lt_or_eq with ht | rfl
      · rw [h', ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (by nlinarith)] at harg
        exact hθ.2.ne harg.symm
      · have := congrArg norm h'
        rw [norm_ofReal_mul_exp hr.le] at this
        simp at this; exact hr.ne' this
    · have h' : (r : ℂ) * Complex.exp (θ * Complex.I) = (t : ℂ) * w₂ := by
        apply mul_left_cancel₀ hc0
        have : x + c * ((r : ℂ) * Complex.exp (θ * Complex.I)) = x + t * d₂ := h
        rw [hw₂] at this; linear_combination this
      rcases ht.lt_or_eq with ht | rfl
      · rw [h', Complex.arg_ofReal_mul ht] at harg
        exact hθβ harg.symm
      · have := congrArg norm h'
        rw [norm_ofReal_mul_exp hr.le] at this
        simp at this; exact hr.ne' this
  refine ⟨f '' (Ioo 0 ε ×ˢ Ioo (-Real.pi) β), f '' (Ioo 0 ε ×ˢ Ioo β Real.pi), ?_, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_sdiff, mem_union, mem_image, mem_prod, mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨hz, hzr⟩
      set w := (z - x) / c with hw_def
      have hzw : z = f (‖w‖, Complex.arg w) := by
        simp only [f]
        rw [Complex.norm_mul_exp_arg_mul_I, hw_def, mul_div_cancel₀ _ hc0]; ring
      have hwz : ‖w‖ = ‖z - x‖ := by rw [hw_def, norm_div, hc, div_one]
      have hw0 : 0 < ‖w‖ := by
        rw [hwz]; refine norm_pos_iff.2 (sub_ne_zero.2 ?_)
        rintro rfl; exact hzr (Or.inl (mem_ray_self _ _))
      have hargπ : Complex.arg w ≠ Real.pi := by
        intro h
        apply hzr; left
        rw [hzw, h, hf_pi]; exact hray₁ _ (norm_nonneg _)
      have hargβ : Complex.arg w ≠ β := by
        intro h
        apply hzr; right
        refine ⟨‖w‖ / ‖w₂‖, div_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
        rw [← hf_β, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw₂0), hzw, h]
      have hlt : ‖w‖ < ε := by rw [hwz]; exact hz
      rcases lt_or_gt_of_ne hargβ with h | h
      · exact Or.inl ⟨(‖w‖, Complex.arg w), ⟨⟨hw0, hlt⟩, Complex.neg_pi_lt_arg _, h⟩, hzw.symm⟩
      · exact Or.inr ⟨(‖w‖, Complex.arg w),
          ⟨⟨hw0, hlt⟩, h, lt_of_le_of_ne (Complex.arg_le_pi _) hargπ⟩, hzw.symm⟩
    · rintro (⟨⟨r, θ⟩, ⟨⟨hr, hrε⟩, hθ⟩, rfl⟩ | ⟨⟨r, θ⟩, ⟨⟨hr, hrε⟩, hθ⟩, rfl⟩)
      · refine ⟨by rw [hfx _ hr.le]; exact hrε, hoff r θ hr ⟨hθ.1, hθ.2.trans hβ₂⟩ hθ.2.ne⟩
      · refine ⟨by rw [hfx _ hr.le]; exact hrε, hoff r θ hr ⟨hβ₁.trans hθ.1, hθ.2⟩ hθ.1.ne'⟩
  · exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image f hf.continuousOn
  · exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image f hf.continuousOn
  · -- the closures contain the images of the closed rectangles
    have hcl : ∀ a b : ℝ, a < b → f '' (Icc 0 ε ×ˢ Icc a b) ⊆ closure (f '' (Ioo 0 ε ×ˢ Ioo a b)) := by
      intro a b hab
      rw [← closure_Ioo hε.ne, ← closure_Ioo hab.ne, ← closure_prod_eq]
      exact image_closure_subset_closure_image hf
    rintro z ⟨hz, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
    · have hz' : ‖(t : ℂ) * d₁‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz
      have heq : x + t * d₁ = x + c * (-((t * ‖d₁‖ : ℝ) : ℂ)) := by
        rw [hcd, mul_div_cancel_right₀ _ hn₁'.ne']
      have hs : t * ‖d₁‖ ∈ Icc 0 ε := ⟨mul_nonneg ht (norm_nonneg _), by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht] at hz'; exact hz'.le⟩
      refine ⟨hcl _ _ hβ₁ ⟨(t * ‖d₁‖, -Real.pi), ⟨hs, le_rfl, hβ₁.le⟩, ?_⟩,
        hcl _ _ hβ₂ ⟨(t * ‖d₁‖, Real.pi), ⟨hs, hβ₂.le, le_rfl⟩, ?_⟩⟩
      · rw [hf_negpi, heq]
      · rw [hf_pi, heq]
    · have hz' : ‖(t : ℂ) * d₂‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz
      have hs : t * ‖w₂‖ ∈ Icc 0 ε := ⟨mul_nonneg ht (norm_nonneg _), by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, hw₂, norm_mul, hc, one_mul] at hz'
        exact hz'.le⟩
      exact ⟨hcl _ _ hβ₁ ⟨(t * ‖w₂‖, β), ⟨hs, hβ₁.le, le_rfl⟩, hf_β t⟩,
        hcl _ _ hβ₂ ⟨(t * ‖w₂‖, β), ⟨hs, le_rfl, hβ₂.le⟩, hf_β t⟩⟩

/-! ### Segments and rays -/

/-- A segment is compact. -/
theorem isCompact_segment (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

/-- The segment `[x, y]` lies on the ray from `x` towards `y`. -/
theorem segment_subset_ray (x y : ℂ) : segment ℝ x y ⊆ ray x (y - x) := by
  rw [segment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ht.1, by simp only [Complex.real_smul]⟩

/-- Near `x`, the segment `[x, y]` is the ray from `x` towards `y`. -/
theorem ball_inter_ray_subset_segment {x y : ℂ} {ε : ℝ} (hε : ε ≤ ‖y - x‖) :
    ball x ε ∩ ray x (y - x) ⊆ segment ℝ x y := by
  rintro _ ⟨hz, t, ht, rfl⟩
  rw [segment_eq_image']
  refine ⟨t, ⟨ht, ?_⟩, by simp only [Complex.real_smul]⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht] at hz
  by_contra h
  push Not at h
  nlinarith [norm_nonneg (y - x)]

/-! ### An arc near an interior point -/

/-- Near a point `x` of its interior, an arc is the union of two rays from `x` in different directions: some open
disc about `x` meets the arc exactly in the points of the two rays in the disc. -/
theorem exists_ball_inter_carrier_eq_rays (γ : PolygonalArc) {x : ℂ} (hx : x ∈ γ.inner) :
    ∃ ε > 0, ∃ d₁ d₂ : ℂ, d₁ ≠ 0 ∧ (∀ t : ℝ, 0 ≤ t → d₂ ≠ t * d₁) ∧
      ball x ε ∩ γ.carrier = ball x ε ∩ (ray x d₁ ∪ ray x d₂) := by
  classical
  obtain ⟨hxc, hxse⟩ := hx
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxse
  -- the segments that miss `x` stay away from it
  set K : Set ℂ := ⋃ i ∈ {i | x ∉ γ.seg i}, γ.seg i with hK_def
  have hK : IsClosed K :=
    ((Set.toFinite _).isCompact_biUnion fun i _ => isCompact_segment _ _).isClosed
  have hxK : x ∉ K := by
    simp only [hK_def, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
    exact fun i hi h => hi h
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hxK
  have hred : ∀ ε ≤ ε₀, ∀ I : Set (Fin γ.n), (∀ i, x ∈ γ.seg i → i ∈ I) → (∀ i ∈ I, x ∈ γ.seg i) →
      ball x ε ∩ γ.carrier = ball x ε ∩ ⋃ i ∈ I, γ.seg i := by
    intro ε hε I hI hI'
    ext z
    simp only [mem_inter_iff, PolygonalArc.carrier, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hz, i, hi⟩
      refine ⟨hz, i, hI i ?_, hi⟩
      by_contra h
      exact hball (ball_subset_ball hε hz) (mem_biUnion (x := i) h hi)
    · rintro ⟨hz, i, -, hi⟩
      exact ⟨hz, i, hi⟩
  by_cases hcorner : ∃ j, γ.corner j = x
  · obtain ⟨j, rfl⟩ := hcorner
    have hj0 : j ≠ 0 := fun h => hxse.1 (by rw [h]; rfl)
    have hjl : j ≠ Fin.last γ.n := fun h => hxse.2 (by rw [h]; rfl)
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj0
    obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.2 hjl
    have hkm : k ≠ m := by
      rintro rfl
      exact (Fin.castSucc_lt_succ (i := k)).ne hm
    set a := γ.corner k.castSucc
    set b := γ.corner m.succ
    have hsegk : γ.seg k = segment ℝ (γ.corner k.succ) a := segment_symm ℝ _ _
    have hsegm : γ.seg m = segment ℝ (γ.corner k.succ) b := by
      simp only [PolygonalArc.seg, hm, b]
    have ha : a ≠ γ.corner k.succ := γ.injective.ne (Fin.castSucc_lt_succ (i := k)).ne
    have hb : b ≠ γ.corner k.succ := by
      rw [← hm]; exact γ.injective.ne (Fin.castSucc_lt_succ (i := m)).ne'
    have hI : ∀ i, γ.corner k.succ ∈ γ.seg i → i ∈ ({k, m} : Set (Fin γ.n)) := by
      intro i hi
      by_cases him : i = m
      · exact Or.inr him
      have hxm : γ.corner k.succ ∈ γ.seg m := by rw [hsegm]; exact left_mem_segment ℝ _ _
      rcases γ.inter_subset i m him ⟨hi, hxm⟩ with h | h
      · exact absurd (by rw [hm]; exact γ.injective h) (fun h' : m.castSucc = i.castSucc =>
          him (Fin.castSucc_injective _ h').symm)
      · exact Or.inl (Fin.succ_injective _ (γ.injective h)).symm
    have hI' : ∀ i ∈ ({k, m} : Set (Fin γ.n)), γ.corner k.succ ∈ γ.seg i := by
      rintro i (rfl | rfl)
      · rw [hsegk]; exact left_mem_segment ℝ _ _
      · rw [hsegm]; exact left_mem_segment ℝ _ _
    set x := γ.corner k.succ
    refine ⟨min ε₀ (min ‖a - x‖ ‖b - x‖), lt_min hε₀ (lt_min (norm_pos_iff.2 (sub_ne_zero.2 ha))
      (norm_pos_iff.2 (sub_ne_zero.2 hb))), a - x, b - x, sub_ne_zero.2 ha, ?_, ?_⟩
    · -- the two segments at `x` do not overlap
      rintro t ht h
      have ht0 : t ≠ 0 := by rintro rfl; simp at h; exact hb (sub_eq_zero.1 h)
      have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨μ, hμ, hμ1, hμt⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ μ ≤ t :=
        ⟨min 1 t / 2, by positivity, by linarith [min_le_left 1 t], by linarith [min_le_right 1 t]⟩
      have hp₁ : x + μ • (a - x) ∈ γ.seg k := by
        rw [hsegk, segment_eq_image']; exact ⟨μ, ⟨hμ.le, hμ1.le⟩, rfl⟩
      have hp₂ : x + μ • (a - x) ∈ γ.seg m := by
        rw [hsegm, segment_eq_image']
        refine ⟨μ / t, ⟨div_nonneg hμ.le ht, (div_le_one htp).2 hμt⟩, ?_⟩
        have : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
        rw [h]; simp only [Complex.real_smul]; push_cast; field_simp
      rcases γ.inter_subset k m hkm ⟨hp₁, hp₂⟩ with h' | h'
      · have h'' : x + (μ : ℂ) * (a - x) = a := by rw [← Complex.real_smul]; exact h'
        have : ((1 - μ : ℝ) : ℂ) * (a - x) = 0 := by push_cast; linear_combination -h''
        rcases mul_eq_zero.1 this with h'' | h''
        · exact absurd (by exact_mod_cast h'' : (1 - μ : ℝ) = 0) (by linarith)
        · exact ha (sub_eq_zero.1 h'')
      · have h'' : x + (μ : ℂ) * (a - x) = x := by rw [← Complex.real_smul]; exact h'
        have : (μ : ℂ) * (a - x) = 0 := by linear_combination h''
        rcases mul_eq_zero.1 this with h'' | h''
        · exact hμ.ne' (by exact_mod_cast h'')
        · exact ha (sub_eq_zero.1 h'')
    · rw [hred _ (min_le_left _ _) _ hI hI']
      simp only [mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
        hsegk, hsegm]
      ext z
      simp only [mem_inter_iff, mem_union]
      constructor
      · rintro ⟨hz, h | h⟩
        · exact ⟨hz, Or.inl (segment_subset_ray _ _ h)⟩
        · exact ⟨hz, Or.inr (segment_subset_ray _ _ h)⟩
      · rintro ⟨hz, h | h⟩
        · exact ⟨hz, Or.inl (ball_inter_ray_subset_segment (min_le_right _ _ |>.trans (min_le_left _ _))
            ⟨hz, h⟩)⟩
        · exact ⟨hz, Or.inr (ball_inter_ray_subset_segment (min_le_right _ _ |>.trans (min_le_right _ _))
            ⟨hz, h⟩)⟩
  · push Not at hcorner
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxc
    have hI : ∀ i, x ∈ γ.seg i → i ∈ ({k} : Set (Fin γ.n)) := by
      intro i hi
      by_contra hik
      rcases γ.inter_subset k i (Ne.symm hik) ⟨hk, hi⟩ with h | h
      · exact hcorner _ h.symm
      · exact hcorner _ h.symm
    have hI' : ∀ i ∈ ({k} : Set (Fin γ.n)), x ∈ γ.seg i := by rintro i rfl; exact hk
    set a := γ.corner k.castSucc
    set b := γ.corner k.succ
    have ha : a ≠ x := hcorner _
    have hb : b ≠ x := hcorner _
    have hab : b - a ≠ 0 := sub_ne_zero.2 (γ.injective.ne (Fin.castSucc_lt_succ (i := k)).ne')
    have hk' : x ∈ segment ℝ a b := hk
    rw [segment_eq_image'] at hk'
    obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := hk'
    simp only [Complex.real_smul] at hxs
    have hs0' : s ≠ 0 := by rintro rfl; apply ha; rw [← hxs]; simp
    have hs1' : s ≠ 1 := by rintro rfl; apply hb; rw [← hxs]; push_cast; ring
    have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0')
    have hsq : s < 1 := lt_of_le_of_ne hs1 hs1'
    have hda : a - x = -(s : ℂ) * (b - a) := by rw [← hxs]; ring
    have hdb : b - x = ((1 - s : ℝ) : ℂ) * (b - a) := by rw [← hxs]; push_cast; ring
    refine ⟨min ε₀ (min ‖a - x‖ ‖b - x‖), lt_min hε₀ (lt_min (norm_pos_iff.2 (sub_ne_zero.2 ha))
      (norm_pos_iff.2 (sub_ne_zero.2 hb))), a - x, b - x, sub_ne_zero.2 ha, ?_, ?_⟩
    · rintro t ht h
      rw [hda, hdb] at h
      have : (((1 - s + t * s : ℝ)) : ℂ) * (b - a) = 0 := by push_cast at h ⊢; linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · have : (1 - s + t * s : ℝ) = 0 := by exact_mod_cast h'
        nlinarith
      · exact hab h'
    · rw [hred _ (min_le_left _ _) _ hI hI']
      simp only [mem_singleton_iff, iUnion_iUnion_eq_left]
      ext z
      simp only [mem_inter_iff, mem_union]
      have hxab : x ∈ segment ℝ a b := hk
      constructor
      · rintro ⟨hz, hzs⟩
        refine ⟨hz, ?_⟩
        have hzs' : z ∈ segment ℝ a b := hzs
        rw [segment_eq_image'] at hzs'
        obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hzs'
        simp only [Complex.real_smul]
        rcases le_total r s with hrs | hrs
        · refine Or.inl ⟨(s - r) / s, div_nonneg (by linarith) hsp.le, ?_⟩
          have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0'
          rw [hda, ← hxs]; push_cast; field_simp; ring
        · refine Or.inr ⟨(r - s) / (1 - s), div_nonneg (by linarith) (by linarith), ?_⟩
          rw [hdb, ← hxs]; push_cast
          have : (1 - (s : ℂ)) ≠ 0 := by
            rw [sub_ne_zero]; exact_mod_cast hs1'.symm
          field_simp; ring
      · rintro ⟨hz, h | h⟩
        · refine ⟨hz, (convex_segment a b).segment_subset hxab (left_mem_segment ℝ a b) ?_⟩
          exact ball_inter_ray_subset_segment (min_le_right _ _ |>.trans (min_le_left _ _)) ⟨hz, h⟩
        · exact ⟨hz, (convex_segment a b).segment_subset hxab (right_mem_segment ℝ a b)
            (ball_inter_ray_subset_segment (min_le_right _ _ |>.trans (min_le_right _ _)) ⟨hz, h⟩)⟩

/-! ### The interior of an arc -/

/-- An arc is the injective image of `[0, 1]` under a continuous map from its start to its finish, by the
homeomorphism of `PolygonalArc.isPolygonalArc`. -/
theorem exists_param (γ : PolygonalArc) :
    ∃ g : ℝ → ℂ, Continuous g ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = γ.carrier ∧ g 0 = γ.start ∧
      g 1 = γ.finish := by
  obtain ⟨-, h, h0, h1⟩ := γ.isPolygonalArc
  refine ⟨fun t => (h (projIcc 0 1 zero_le_one t) : ℂ),
    continuous_subtypeVal.comp (h.continuous.comp continuous_projIcc), ?_, ?_, ?_, ?_⟩
  · intro t ht s hs hts
    have := h.injective (Subtype.val_injective hts)
    rw [projIcc_of_mem _ ht, projIcc_of_mem _ hs] at this
    exact congrArg Subtype.val this
  · ext y
    constructor
    · rintro ⟨t, -, rfl⟩; exact (h _).2
    · intro hy
      refine ⟨(h.symm ⟨y, hy⟩ : ℝ), (h.symm ⟨y, hy⟩).2, ?_⟩
      simp only [projIcc_val, Homeomorph.apply_symm_apply]
  · show (h (projIcc 0 1 zero_le_one 0) : ℂ) = _
    rw [← h0, projIcc_left]; rfl
  · show (h (projIcc 0 1 zero_le_one 1) : ℂ) = _
    rw [← h1, projIcc_right]; rfl

/-- Under a parametrization of an arc by `[0, 1]`, the interior of the arc is the image of `(0, 1)`. -/
theorem image_Ioo_eq_inner (γ : PolygonalArc) {g : ℝ → ℂ} (hi : InjOn g (Icc 0 1))
    (hr : g '' Icc 0 1 = γ.carrier) (h0 : g 0 = γ.start) (h1 : g 1 = γ.finish) :
    g '' Ioo 0 1 = γ.inner := by
  have : Ioo (0 : ℝ) 1 = Icc 0 1 \ {0, 1} := by
    ext t; simp only [mem_Ioo, mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨⟨h0.le, h1.le⟩, by rintro (rfl | rfl) <;> linarith⟩
    · rintro ⟨⟨h0, h1⟩, h⟩
      exact ⟨lt_of_le_of_ne h0 (fun h' => h (Or.inl h'.symm)), lt_of_le_of_ne h1 (fun h' => h (Or.inr h'))⟩
  rw [this, hi.image_sdiff, hr, PolygonalArc.inner]
  congr 1
  rw [inter_eq_right.2 (by
    rintro t (rfl | rfl)
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one), image_pair, h0, h1]

/-- The interior of an arc is connected. -/
theorem isPreconnected_inner (γ : PolygonalArc) : IsPreconnected γ.inner := by
  obtain ⟨g, hg, hi, hr, h0, h1⟩ := exists_param γ
  rw [← image_Ioo_eq_inner γ hi hr h0 h1]
  exact isPreconnected_Ioo.image g hg.continuousOn

/-- An arc is the closure of its interior. -/
theorem carrier_subset_closure_inner (γ : PolygonalArc) : γ.carrier ⊆ closure γ.inner := by
  obtain ⟨g, hg, hi, hr, h0, h1⟩ := exists_param γ
  rw [← image_Ioo_eq_inner γ hi hr h0 h1, ← hr, ← closure_Ioo zero_ne_one]
  exact image_closure_subset_closure_image hg

/-- The interior of an arc is nonempty. -/
theorem inner_nonempty (γ : PolygonalArc) : γ.inner.Nonempty := by
  obtain ⟨g, hg, hi, hr, h0, h1⟩ := exists_param γ
  rw [← image_Ioo_eq_inner γ hi hr h0 h1]
  exact ⟨g (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The interior of an arc lies on the arc. -/
theorem inner_subset_carrier (γ : PolygonalArc) : γ.inner ⊆ γ.carrier := sdiff_subset

/-! ### Finite unions of segments -/

/-- The empty set is a finite union of segments. -/
theorem isSegmentUnion_empty : (∅ : Set ℂ).IsSegmentUnion := ⟨∅, by simp⟩

/-- The union of two finite unions of segments is one. -/
theorem isSegmentUnion_union {X Y : Set ℂ} (hX : X.IsSegmentUnion) (hY : Y.IsSegmentUnion) :
    (X ∪ Y).IsSegmentUnion := by
  classical
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨T, rfl⟩ := hY
  exact ⟨S ∪ T, by rw [Finset.set_biUnion_union]⟩

/-- A point is a segment. -/
theorem isSegmentUnion_singleton (a : ℂ) : ({a} : Set ℂ).IsSegmentUnion :=
  ⟨{(a, a)}, by simp [segment_same]⟩

/-- An arc is a finite union of segments, its sides. -/
theorem isSegmentUnion_carrier (γ : PolygonalArc) : γ.carrier.IsSegmentUnion := by
  classical
  refine ⟨Finset.univ.image fun i : Fin γ.n => (γ.corner i.castSucc, γ.corner i.succ), ?_⟩
  rw [Finset.set_biUnion_finset_image]
  simp [PolygonalArc.carrier, PolygonalArc.seg]

/-- A finite union of finite unions of segments is one. -/
theorem isSegmentUnion_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {f : ι → Set ℂ}
    (h : ∀ i ∈ s, (f i).IsSegmentUnion) : (⋃ i ∈ s, f i).IsSegmentUnion := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using isSegmentUnion_empty
  | @insert a s _ _ ih =>
    rw [biUnion_insert]
    exact isSegmentUnion_union (h a (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi))

/-! ### Joining two arcs -/

/-- Two arcs, the first ending where the second starts and meeting only there, form an arc. -/
theorem exists_append {γ₁ γ₂ : PolygonalArc} (h : γ₁.finish = γ₂.start)
    (hi : γ₁.carrier ∩ γ₂.carrier ⊆ {γ₁.finish}) :
    ∃ γ : PolygonalArc, γ.start = γ₁.start ∧ γ.finish = γ₂.finish ∧
      γ.carrier = γ₁.carrier ∪ γ₂.carrier := by
  obtain ⟨g₁, hg₁, hi₁, hr₁, h₁0, h₁1⟩ := exists_param γ₁
  obtain ⟨g₂, hg₂, hi₂, hr₂, h₂0, h₂1⟩ := exists_param γ₂
  have hm₁ : ∀ u ∈ Icc (0 : ℝ) 1, g₁ u ∈ γ₁.carrier := fun u hu => hr₁ ▸ mem_image_of_mem g₁ hu
  have hm₂ : ∀ u ∈ Icc (0 : ℝ) 1, g₂ u ∈ γ₂.carrier := fun u hu => hr₂ ▸ mem_image_of_mem g₂ hu
  let g : ℝ → ℂ := fun t => if t ≤ 1 / 2 then g₁ (2 * t) else g₂ (2 * t - 1)
  have hg : Continuous g := by
    refine Continuous.if_le (hg₁.comp (by fun_prop)) (hg₂.comp (by fun_prop)) continuous_id
      continuous_const fun t ht => ?_
    rw [ht]; norm_num; rw [h₁1, h, h₂0]
  let f : unitInterval → ℂ := fun t => g t
  have hf : Continuous f := hg.comp continuous_subtypeVal
  have h2 : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 :=
    fun t ht h => ⟨by linarith [ht.1], by linarith⟩
  have h2' : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ¬ t ≤ 1 / 2 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 :=
    fun t ht h => ⟨by linarith, by linarith [ht.2]⟩
  -- a point of both arcs is the finish of the first
  have hcross : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g₁ u = g₂ v → u = 1 ∧ v = 0 := by
    intro u hu v hv huv
    have hx : g₁ u = γ₁.finish := hi ⟨hm₁ u hu, huv ▸ hm₂ v hv⟩
    refine ⟨hi₁ hu (right_mem_Icc.2 zero_le_one) (hx.trans h₁1.symm),
      hi₂ hv (left_mem_Icc.2 zero_le_one) ?_⟩
    rw [← huv, hx, h, h₂0]
  have hfi : Function.Injective f := by
    rintro ⟨t, ht⟩ ⟨s, hs⟩ hts
    simp only [f, g] at hts
    apply Subtype.ext
    simp only
    split_ifs at hts with h₁ h₂ h₂
    · have := hi₁ (h2 t ht h₁) (h2 s hs h₂) hts; linarith
    · have := hcross _ (h2 t ht h₁) _ (h2' s hs h₂) hts; linarith [this.2]
    · have := hcross _ (h2 s hs h₂) _ (h2' t ht h₁) hts.symm; linarith [this.2]
    · have := hi₂ (h2' t ht h₁) (h2' s hs h₂) hts; linarith
  have hrange : range f = γ₁.carrier ∪ γ₂.carrier := by
    ext y
    constructor
    · rintro ⟨⟨t, ht⟩, rfl⟩
      simp only [f, g]
      split_ifs with h₁
      · exact Or.inl (hm₁ _ (h2 t ht h₁))
      · exact Or.inr (hm₂ _ (h2' t ht h₁))
    · rintro (hy | hy)
      · rw [← hr₁] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        refine ⟨⟨u / 2, by constructor <;> linarith [hu.1, hu.2]⟩, ?_⟩
        have hc : u / 2 ≤ 1 / 2 := by linarith [hu.2]
        simp only [f, g, hc, ↓reduceIte]
        congr 1; ring
      · rw [← hr₂] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        rcases hu.1.eq_or_lt with h0 | h0
        · refine ⟨⟨1 / 2, by constructor <;> norm_num⟩, ?_⟩
          simp only [f, g, le_refl, ↓reduceIte]
          rw [← h0]; norm_num; rw [h₁1, h, h₂0]
        · refine ⟨⟨(u + 1) / 2, by constructor <;> linarith [hu.1, hu.2]⟩, ?_⟩
          have hc : ¬ (u + 1) / 2 ≤ 1 / 2 := by linarith
          simp only [f, g, hc, ↓reduceIte]
          congr 1; ring
  let H : unitInterval ≃ₜ ↥(γ₁.carrier ∪ γ₂.carrier) :=
    ((hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)
  have hH0 : (H 0 : ℂ) = γ₁.start := by
    show g 0 = _; simp only [g]; norm_num; exact h₁0
  have hH1 : (H 1 : ℂ) = γ₂.finish := by
    show g 1 = _; simp only [g]; norm_num; exact h₂1
  obtain ⟨γ, hγ, hs, hf'⟩ := Set.IsPolygonalArc.exists_polygonalArc (A := γ₁.carrier ∪ γ₂.carrier)
    (a := γ₁.start) (b := γ₂.finish)
    ⟨isSegmentUnion_union (isSegmentUnion_carrier γ₁) (isSegmentUnion_carrier γ₂), H, hH0, hH1⟩
  exact ⟨γ, hs, hf', hγ⟩

end PlaneGraphAux
