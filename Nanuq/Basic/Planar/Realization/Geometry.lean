module

public import Nanuq.Basic.Planar.Theta

/-!
# Polygonal routes in a face

Two tools for drawing a new edge. An arc that near its start runs inside a segment `[a, b]` leaves `a` in the
direction of `b` (`startDir_eq_of_subset`). Two points of a region `F` of the complement of a finite union of segments
`X` are linked by a polygonal arc in `F` that misses a ray `L` from a point of `X`, when `L` meets `X` only at its
origin (`exists_arc_avoid_ray`): cut by a large square, the part of `L` inside it is an arc between the disjoint unions
of segments `X` and the square, and removing it from a region leaves a region (Diestel, Lemma 4.1.3).
-/

@[expose] public noncomputable section

open Set Complex Metric

namespace PolygonalArc

/-! ### Segments as arcs -/

section OfSegment

variable {a b : ℂ} (h : a ≠ b)

/-- The segment from `a` to `b` starts at `a`. -/
theorem start_ofSegment : (ofSegment a b h).start = a := rfl

/-- The segment from `a` to `b` finishes at `b`. -/
theorem finish_ofSegment : (ofSegment a b h).finish = b := rfl

/-- The segment from `a` to `b` leaves `a` in the direction `b - a`. -/
theorem startDir_ofSegment : (ofSegment a b h).startDir = b - a := rfl

/-- The segment from `a` to `b`, run backwards, leaves `b` in the direction `a - b`. -/
theorem startDir_reverse_ofSegment : (ofSegment a b h).reverse.startDir = a - b := rfl

/-- The point set of the segment from `a` to `b` is the segment `[a, b]`. -/
theorem carrier_ofSegment : (ofSegment a b h).carrier = segment ℝ a b := by
  simp only [PolygonalArc.carrier, PolygonalArc.seg]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    exact hi
  · intro hz
    exact ⟨⟨0, Nat.one_pos⟩, hz⟩

/-- The interior of the segment from `a` to `b` is the open segment. -/
theorem inner_ofSegment : (ofSegment a b h).inner = openSegment ℝ a b := by
  rw [PolygonalArc.inner, carrier_ofSegment, start_ofSegment, finish_ofSegment, ← insert_endpoints_openSegment]
  ext z
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨(rfl | rfl | hz), hne⟩
    · exact absurd (Or.inl rfl) hne
    · exact absurd (Or.inr rfl) hne
    · exact hz
  · intro hz
    refine ⟨Or.inr (Or.inr hz), ?_⟩
    rintro (rfl | rfl)
    · exact h ((left_mem_openSegment_iff).1 hz)
    · exact h ((right_mem_openSegment_iff).1 hz)

end OfSegment

end PolygonalArc

namespace Complex

/-- The point `a + θ (b - a)`, coordinate by coordinate. -/
private theorem eq_add_ofReal_mul_iff {a b z : ℂ} {θ : ℝ} :
    z = a + θ * (b - a) ↔ z.re = a.re + θ * (b.re - a.re) ∧ z.im = a.im + θ * (b.im - a.im) := by
  rw [Complex.ext_iff]
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]

/-- The points of `[a, b]` are the points `a + θ (b - a)`, `θ ∈ [0, 1]`. -/
theorem mem_segment_iff_add_mul {a b z : ℂ} : z ∈ segment ℝ a b ↔ ∃ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧ z = a + θ * (b - a) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, by simp [Complex.real_smul]⟩
  · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, by simp [Complex.real_smul]⟩

end Complex

namespace PolygonalArc

/-- An arc from `a` that runs in `[a, b] ∪ C`, with `C` closed and away from `a`, leaves `a` towards `b`. -/
theorem startDir_eq_of_subset {A : PolygonalArc} {a b : ℂ} {C : Set ℂ} (hA : A.start = a) (hC : IsClosed C)
    (haC : a ∉ C) (hsub : A.carrier ⊆ segment ℝ a b ∪ C) : ∃ l : ℝ, 0 < l ∧ A.startDir = l * (b - a) := by
  obtain ⟨ε₁, hε₁, hball⟩ := A.exists_ball_inter_carrier
  obtain ⟨ε₂, hε₂, hC'⟩ := Metric.mem_nhds_iff.1 (hC.isOpen_compl.mem_nhds haC)
  have hd := A.startDir_ne_zero
  have hdn : 0 < ‖A.startDir‖ := norm_pos_iff.2 hd
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set t : ℝ := ε / (2 * ‖A.startDir‖)
  have ht : 0 < t := div_pos hε (by positivity)
  set z := a + t * A.startDir
  have hzd : dist z a < ε := by
    rw [dist_eq_norm, show z - a = t * A.startDir by simp [z], norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
    simp only [t]
    field_simp
    linarith
  have hz : z ∈ ball A.start ε₁ ∩ A.carrier := by
    rw [hball, hA]
    exact ⟨mem_ball.2 (hzd.trans_le (min_le_left _ _)), t, ht.le, rfl⟩
  rcases hsub hz.2 with hzs | hzC
  · obtain ⟨θ, hθ, hzθ⟩ := mem_segment_iff_add_mul.1 hzs
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      simp only [z, ofReal_zero, zero_mul, add_zero, add_eq_left, mul_eq_zero, ofReal_eq_zero] at hzθ
      rcases hzθ with h | h
      · exact ht.ne' h
      · exact hd h
    refine ⟨θ / t, div_pos (lt_of_le_of_ne hθ.1 (Ne.symm hθ0)) ht, ?_⟩
    have : (t : ℂ) * A.startDir = θ * (b - a) := by
      have := hzθ
      simp only [z] at this
      linear_combination this
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    linear_combination this
  · exact absurd hzC (hC' (mem_ball.2 (hzd.trans_le (min_le_right _ _))))

end PolygonalArc

namespace Complex

/-! ### A large square -/

/-- The sup norm `max |re z| |im z|`, whose level sets are squares. -/
private def supNorm (z : ℂ) : ℝ := max |z.re| |z.im|

/-- The sup norm is continuous. -/
private theorem continuous_supNorm : Continuous supNorm := by
  unfold supNorm; fun_prop

/-- The sup norm is positively homogeneous. -/
private theorem supNorm_ofReal_mul {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : supNorm (t * z) = t * supNorm z := by
  simp only [supNorm, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_nonneg ht]
  exact (mul_max_of_nonneg _ _ ht).symm

/-- The sup norm of `0` is `0`. -/
private theorem supNorm_zero : supNorm 0 = 0 := by simp [supNorm]

/-- The sup norm of a nonzero number is positive. -/
private theorem supNorm_pos {z : ℂ} (hz : z ≠ 0) : 0 < supNorm z := by
  unfold supNorm
  by_contra h
  rw [not_lt] at h
  have h1 : |z.re| = 0 := le_antisymm ((le_max_left _ _).trans h) (abs_nonneg _)
  have h2 : |z.im| = 0 := le_antisymm ((le_max_right _ _).trans h) (abs_nonneg _)
  exact hz (Complex.ext (by simpa using h1) (by simpa using h2))

/-- The square `{z | max |re z| |im z| = M}` is the union of its four sides. -/
private theorem isSegmentUnion_square {M : ℝ} (hM : 0 < M) : {z : ℂ | supNorm z = M}.IsSegmentUnion := by
  set c₁ : ℂ := ⟨M, M⟩
  set c₂ : ℂ := ⟨-M, M⟩
  set c₃ : ℂ := ⟨-M, -M⟩
  set c₄ : ℂ := ⟨M, -M⟩
  refine ⟨{(c₁, c₂), (c₂, c₃), (c₃, c₄), (c₄, c₁)}, ?_⟩
  ext z
  simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
  constructor
  · intro hz
    unfold supNorm at hz
    have hre : |z.re| ≤ M := hz ▸ le_max_left _ _
    have him : |z.im| ≤ M := hz ▸ le_max_right _ _
    rw [abs_le] at hre him
    have h2M : (0 : ℝ) < 2 * M := by linarith
    rcases max_choice |z.re| |z.im| with h | h <;> rw [h] at hz
    · rcases abs_eq hM.le |>.1 hz with h' | h'
      · refine ⟨(c₄, c₁), by simp, mem_segment_iff_add_mul.2 ⟨(z.im + M) / (2 * M), ⟨?_, ?_⟩, ?_⟩⟩
        · exact div_nonneg (by linarith) h2M.le
        · rw [div_le_one h2M]; linarith
        · rw [eq_add_ofReal_mul_iff]
          simp only [c₁, c₄]
          constructor <;> field_simp <;> linarith
      · refine ⟨(c₂, c₃), by simp, mem_segment_iff_add_mul.2 ⟨(M - z.im) / (2 * M), ⟨?_, ?_⟩, ?_⟩⟩
        · exact div_nonneg (by linarith) h2M.le
        · rw [div_le_one h2M]; linarith
        · rw [eq_add_ofReal_mul_iff]
          simp only [c₂, c₃]
          constructor <;> field_simp <;> linarith
    · rcases abs_eq hM.le |>.1 hz with h' | h'
      · refine ⟨(c₁, c₂), by simp, mem_segment_iff_add_mul.2 ⟨(M - z.re) / (2 * M), ⟨?_, ?_⟩, ?_⟩⟩
        · exact div_nonneg (by linarith) h2M.le
        · rw [div_le_one h2M]; linarith
        · rw [eq_add_ofReal_mul_iff]
          simp only [c₁, c₂]
          constructor <;> field_simp <;> linarith
      · refine ⟨(c₃, c₄), by simp, mem_segment_iff_add_mul.2 ⟨(z.re + M) / (2 * M), ⟨?_, ?_⟩, ?_⟩⟩
        · exact div_nonneg (by linarith) h2M.le
        · rw [div_le_one h2M]; linarith
        · rw [eq_add_ofReal_mul_iff]
          simp only [c₃, c₄]
          constructor <;> field_simp <;> linarith
  · rintro ⟨p, hp, hz⟩
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := mem_segment_iff_add_mul.1 hz
    unfold supNorm
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [c₁, c₂, add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]
      rw [show M + θ * (M - M) = M by ring, abs_of_pos hM, max_eq_right]
      rw [abs_le]; constructor <;> nlinarith
    · simp only [c₂, c₃, add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]
      rw [show -M + θ * (-M - -M) = -M by ring, abs_neg, abs_of_pos hM, max_eq_left]
      rw [abs_le]; constructor <;> nlinarith
    · simp only [c₃, c₄, add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]
      rw [show -M + θ * (-M - -M) = -M by ring, abs_neg, abs_of_pos hM, max_eq_right]
      rw [abs_le]; constructor <;> nlinarith
    · simp only [c₄, c₁, add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]
      rw [show M + θ * (M - M) = M by ring, abs_of_pos hM, max_eq_left]
      rw [abs_le]; constructor <;> nlinarith

/-! ### Routes that miss a ray -/

/-- The ray from `0` in the direction `w`. -/
def ray0 (w : ℂ) : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = t * w}

/-- An arc in a set lies in the component of the set through any of its points. -/
private theorem subset_connectedComponentIn_of_carrier (γ : PolygonalArc) {O : Set ℂ} {x : ℂ} (hx : x ∈ γ.carrier)
    (hO : γ.carrier ⊆ O) : γ.carrier ⊆ connectedComponentIn O x :=
  γ.isPathConnected_carrier.isConnected.isPreconnected.subset_connectedComponentIn hx hO

/-- Two points of a region `F` of the complement of a compact finite union of segments `X`, off a ray `L` from the
origin that meets `X` only at the origin, a point of `X`, are linked by a polygonal arc in `F` that misses `L`. The
proof cuts `L` by a large square `S` around everything: the part `P` of `L` inside `S` is an arc between `X` and `S`
through the region `O` of `ℂ \ (X ∪ S)` of the two points, and `O \ P̊` is a region of `ℂ \ (X ∪ P ∪ S)` by Diestel's
Lemma 4.1.3 (`PolygonalArc.diff_inner_mem_regions`). -/
theorem exists_arc_avoid_ray {X : Set ℂ} (hX : X.IsSegmentUnion) (hXc : IsCompact X) {F : Set ℂ}
    (hF : F ∈ Xᶜ.regions) {w : ℂ} (hw : w ≠ 0) (h0 : (0 : ℂ) ∈ X) (hL : ∀ z ∈ X, z ∈ ray0 w → z = 0)
    {p q : ℂ} (hp : p ∈ F) (hq : q ∈ F) (hpL : p ∉ ray0 w) (hqL : q ∉ ray0 w) (hpq : p ≠ q) :
    ∃ γ : PolygonalArc, γ.start = p ∧ γ.finish = q ∧ γ.carrier ⊆ F ∧ Disjoint γ.carrier (ray0 w) := by
  have hXo : IsOpen Xᶜ := hXc.isClosed.isOpen_compl
  obtain ⟨y, -, rfl⟩ := hF
  have hpX : p ∈ Xᶜ := connectedComponentIn_subset _ _ hp
  rw [connectedComponentIn_eq hp] at hq ⊢
  obtain ⟨γ₀, hγ₀s, hγ₀f, hγ₀c⟩ := (hXo.mem_connectedComponentIn_iff_polygonalArc hpX hpq).1 hq
  have hp₀ : p ∈ γ₀.carrier := hγ₀s ▸ γ₀.start_mem_carrier
  have hq₀ : q ∈ γ₀.carrier := hγ₀f ▸ γ₀.finish_mem_carrier
  by_cases hray : ∃ ℓ ∈ ray0 w, ℓ ∈ connectedComponentIn Xᶜ p
  swap
  · exact ⟨γ₀, hγ₀s, hγ₀f, subset_connectedComponentIn_of_carrier γ₀ hp₀ hγ₀c,
      Set.disjoint_left.2 fun z hz hzL => hray ⟨z, hzL, subset_connectedComponentIn_of_carrier γ₀ hp₀ hγ₀c hz⟩⟩
  obtain ⟨ℓ, hℓL, hℓF⟩ := hray
  have hpℓ : p ≠ ℓ := fun h => hpL (h ▸ hℓL)
  obtain ⟨γ₁, hγ₁s, hγ₁f, hγ₁c⟩ := (hXo.mem_connectedComponentIn_iff_polygonalArc hpX hpℓ).1 hℓF
  have hp₁ : p ∈ γ₁.carrier := hγ₁s ▸ γ₁.start_mem_carrier
  have hℓ₁ : ℓ ∈ γ₁.carrier := hγ₁f ▸ γ₁.finish_mem_carrier
  -- a square around everything
  have hK : IsCompact (X ∪ γ₀.carrier ∪ γ₁.carrier) :=
    (hXc.union γ₀.isCompact_carrier).union γ₁.isCompact_carrier
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image continuous_supNorm.continuousOn
  set M := M₀ + 1
  have hlt : ∀ z ∈ X ∪ γ₀.carrier ∪ γ₁.carrier, supNorm z < M := fun z hz =>
    (hM₀ ⟨z, hz, rfl⟩).trans_lt (lt_add_one _)
  have hMpos : 0 < M := by
    have := hlt 0 (Or.inl (Or.inl h0))
    rwa [supNorm_zero] at this
  set S : Set ℂ := {z | supNorm z = M}
  have hwn := supNorm_pos hw
  set q₁ : ℂ := ((M / supNorm w : ℝ) : ℂ) * w
  have hq₁S : supNorm q₁ = M := by
    rw [supNorm_ofReal_mul (div_pos hMpos hwn).le]
    field_simp
  have hq₁0 : (0 : ℂ) ≠ q₁ := fun h => by
    rw [← h, supNorm_zero] at hq₁S
    linarith
  set P := PolygonalArc.ofSegment 0 q₁ hq₁0
  -- the inner points of `P` are the points of the ray inside the square, other than the origin
  have hPinner : ∀ z, z ∈ P.inner ↔ z ∈ ray0 w ∧ z ≠ 0 ∧ supNorm z < M := by
    intro z
    rw [PolygonalArc.inner_ofSegment, openSegment_eq_image']
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      simp only [sub_zero, zero_add, Complex.real_smul]
      have hc : 0 ≤ θ * (M / supNorm w) := mul_nonneg hθ0.le (div_pos hMpos hwn).le
      refine ⟨⟨θ * (M / supNorm w), hc, by simp [q₁, mul_assoc]⟩, ?_, ?_⟩
      · exact mul_ne_zero (by exact_mod_cast hθ0.ne') hq₁0.symm
      · rw [supNorm_ofReal_mul hθ0.le, hq₁S]
        nlinarith
    · rintro ⟨⟨t, ht, rfl⟩, hz0, hzM⟩
      have ht0 : 0 < t := lt_of_le_of_ne ht fun h => hz0 (by rw [← h]; simp)
      rw [supNorm_ofReal_mul ht] at hzM
      refine ⟨t * supNorm w / M, ⟨by positivity, by rw [div_lt_one hMpos]; exact hzM⟩, ?_⟩
      simp only [sub_zero, zero_add, Complex.real_smul, q₁]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      field_simp
  have hXS : Disjoint X S := Set.disjoint_left.2 fun z hz hzS => (hlt z (Or.inl (Or.inl hz))).ne hzS
  have hℓX : ℓ ∉ X := connectedComponentIn_subset _ _ hℓF
  have hℓin : ℓ ∈ P.inner := (hPinner ℓ).2 ⟨hℓL, fun h => hℓX (h ▸ h0), hlt ℓ (Or.inr hℓ₁)⟩
  have hPXS : P.inner ⊆ (X ∪ S)ᶜ := by
    intro z hz hzXS
    obtain ⟨hzL, hz0, hzM⟩ := (hPinner z).1 hz
    rcases hzXS with hzX | hzS
    · exact hz0 (hL z hzX hzL)
    · exact hzM.ne hzS
  have hPpre : IsPreconnected P.inner := by
    rw [PolygonalArc.inner_ofSegment]; exact (convex_openSegment _ _).isPreconnected
  set O := connectedComponentIn (X ∪ S)ᶜ ℓ
  have hPO : P.inner ⊆ O := hPpre.subset_connectedComponentIn hℓin hPXS
  have hO : O ∈ (X ∪ S)ᶜ.regions := ⟨ℓ, hPXS hℓin, rfl⟩
  have hreg := PolygonalArc.diff_inner_mem_regions hX (isSegmentUnion_square hMpos) hXS P
    (by rw [PolygonalArc.start_ofSegment]; exact h0) (by rw [PolygonalArc.finish_ofSegment]; exact hq₁S) hO hPO
  -- the two points lie in `O`, off `P`
  have hXS₀ : γ₀.carrier ⊆ (X ∪ S)ᶜ := fun z hz hzXS => by
    rcases hzXS with hzX | hzS
    · exact hγ₀c hz hzX
    · exact (hlt z (Or.inl (Or.inr hz))).ne hzS
  have hXS₁ : γ₁.carrier ⊆ (X ∪ S)ᶜ := fun z hz hzXS => by
    rcases hzXS with hzX | hzS
    · exact hγ₁c hz hzX
    · exact (hlt z (Or.inr hz)).ne hzS
  have hpO : p ∈ O := subset_connectedComponentIn_of_carrier γ₁ hℓ₁ hXS₁ hp₁
  have hqO : q ∈ O := by
    have hOp : O = connectedComponentIn (X ∪ S)ᶜ p := connectedComponentIn_eq hpO
    rw [hOp]
    exact subset_connectedComponentIn_of_carrier γ₀ hp₀ hXS₀ hq₀
  have hpP : p ∉ P.inner := fun h => hpL ((hPinner p).1 h).1
  have hqP : q ∉ P.inner := fun h => hqL ((hPinner q).1 h).1
  set U := (X ∪ P.carrier ∪ S)ᶜ
  obtain ⟨y', -, hy'⟩ := hreg
  have hpU' : p ∈ connectedComponentIn U y' := by rw [hy']; exact ⟨hpO, hpP⟩
  have hqU' : q ∈ connectedComponentIn U y' := by rw [hy']; exact ⟨hqO, hqP⟩
  rw [connectedComponentIn_eq hpU'] at hqU'
  have hUo : IsOpen U := ((hXc.isClosed.union P.isCompact_carrier.isClosed).union
    (isClosed_eq continuous_supNorm continuous_const)).isOpen_compl
  have hpU : p ∈ U := connectedComponentIn_subset _ _ hpU'
  obtain ⟨γ, hγs, hγf, hγc⟩ := (hUo.mem_connectedComponentIn_iff_polygonalArc hpU hpq).1 hqU'
  have hpγ : p ∈ γ.carrier := hγs ▸ γ.start_mem_carrier
  have hγX : γ.carrier ⊆ Xᶜ := fun z hz hzX => hγc hz (Or.inl (Or.inl hzX))
  refine ⟨γ, hγs, hγf, subset_connectedComponentIn_of_carrier γ hpγ hγX, ?_⟩
  -- the arc stays inside the square, where the ray is `P`
  have hin : γ.carrier ⊆ {z | supNorm z < M} := by
    refine γ.isPathConnected_carrier.isConnected.isPreconnected.subset_left_of_subset_union
      (isOpen_lt continuous_supNorm continuous_const) (isOpen_lt continuous_const continuous_supNorm)
      (Set.disjoint_left.2 fun z h1 h2 => lt_asymm h1 h2) (fun z hz => ?_)
      ⟨p, hpγ, hlt p (Or.inl (Or.inr hp₀))⟩
    exact lt_or_gt_of_ne fun h => hγc hz (Or.inr h)
  refine Set.disjoint_left.2 fun z hz hzL => ?_
  have hz0 : z ≠ 0 := fun h => hγX hz (h ▸ h0)
  have hzP : z ∈ P.inner := (hPinner z).2 ⟨hzL, hz0, hin hz⟩
  exact hγc hz (Or.inl (Or.inr (Set.sdiff_subset hzP)))

end Complex
