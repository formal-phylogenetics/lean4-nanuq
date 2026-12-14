module

public import Nanuq.Basic.Planar.Bridge
public import Nanuq.Basic.Planar.Realization.Gap

/-!
# A drawing near a vertex

Near the point of a vertex `u`, a polygonal drawing is the union of the rays of the darts at `u`, in their directions
`dir`. The rotation of the drawing turns each dart `x` to the dart `x'` at the least anticlockwise angle from it, so
the open sector of a small disc between the rays of `x` and `x'` misses the drawing, and lies in the face on the right
of `x'`, `dartFace x'`.
-/

@[expose] public noncomputable section

open Set Complex Metric Topology Filter
open scoped Classical

namespace RealizationAux

variable {V : Type*} {H : SimpleGraph V} (D : H.PlaneDrawing)

/-- A property of radii that passes to smaller radii, and holds for one positive radius, holds for all small positive
radii. -/
theorem eventually_of_exists {P : ℝ → Prop} (hmono : ∀ ε ε', ε' ≤ ε → P ε → P ε') (h : ∃ ε > 0, P ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε := by
  obtain ⟨ε₀, hε₀, hP⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact hmono ε₀ ε hε.2.le hP

/-- The rotation of a drawing turns a dart `x` to the dart at its tail at the least anticlockwise angle from `x`
(`SimpleGraph.PlaneDrawing.gap_rot_le`). -/
theorem gap_rot_le [Finite V] (x y : H.Dart) (hy : y.fst = x.fst) :
    gap (D.dir x) (D.dir (D.rotationSystem.rot x)) ≤ gap (D.dir x) (D.dir y) :=
  D.gap_rot_le x y hy

/-- A face contains every preconnected set that meets it and misses the drawing. -/
theorem subset_of_mem_faces {F : Set ℂ} (hF : F ∈ D.faces) {C : Set ℂ} (hC : IsPreconnected C) {z : ℂ}
    (hzC : z ∈ C) (hzF : z ∈ F) (hCp : C ⊆ D.pointsᶜ) : C ⊆ F := by
  obtain ⟨y, -, rfl⟩ := hF
  rw [connectedComponentIn_eq hzF]
  exact hC.subset_connectedComponentIn hzC hCp

/-- The face on the right of a dart misses the drawing. -/
theorem dartFace_subset_compl (d : H.Dart) : D.dartFace d ⊆ D.pointsᶜ := by
  intro z hz
  simp only [SimpleGraph.PlaneDrawing.dartFace, mem_ofPred_eq] at hz
  obtain ⟨r, hr⟩ := hz.exists
  exact connectedComponentIn_subset _ _ hr

/-- The arc of an edge at `u` is, near the point of `u`, the ray of the dart from `u`; an edge not at `u` stays away
from it. -/
theorem exists_ball_carrier (u : V) (e : Sym2 V) :
    ∃ ε > 0, e ∈ H.edgeSet → ∀ z, dist z (D.pos u) < ε → z ∈ (D.arc e).carrier →
      z = D.pos u ∨ ∃ x : H.Dart, x.fst = u ∧ ∃ t : ℝ, 0 < t ∧ z = D.pos u + t * D.dir x := by
  by_cases he : e ∈ H.edgeSet
  swap
  · exact ⟨1, one_pos, fun h => absurd h he⟩
  by_cases hu : u ∈ e
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hu
    set x : H.Dart := ⟨(u, w), he⟩
    have hmap := D.map_eq _ he
    simp only [Sym2.map_mk] at hmap
    -- the arc from `u`
    obtain ⟨γ, hγs, hγc, hγd⟩ : ∃ γ : PolygonalArc, γ.start = D.pos u ∧ γ.carrier = (D.arc s(u, w)).carrier ∧
        D.dir x = γ.startDir := by
      by_cases hs : (D.arc s(u, w)).start = D.pos u
      · exact ⟨D.arc s(u, w), hs, rfl, by
          show (if (D.arc s(u, w)).start = D.pos u then _ else _) = _; rw [ite_eq_left hs]; rfl⟩
      · refine ⟨(D.arc s(u, w)).reverse, ?_, by simp, by
          show (if (D.arc s(u, w)).start = D.pos u then _ else _) = _; rw [ite_eq_right hs]; rfl⟩
        rw [PolygonalArc.start_reverse]
        rcases Sym2.eq_iff.1 hmap with ⟨h1, -⟩ | ⟨h2, -⟩
        · exact absurd h1.symm hs
        · exact h2.symm
    obtain ⟨ε, hε, hball⟩ := γ.exists_ball_inter_carrier
    refine ⟨ε, hε, fun _ z hz hzc => ?_⟩
    rw [← hγc] at hzc
    have hz' : z ∈ ball γ.start ε ∩ γ.carrier := ⟨by rw [hγs]; exact hz, hzc⟩
    rw [hball] at hz'
    obtain ⟨t, ht, hzt⟩ := hz'.2
    rcases eq_or_lt_of_le ht with h0 | hpos
    · left; rw [hzt, ← h0, hγs]; simp
    · exact Or.inr ⟨x, rfl, t, hpos, by rw [hzt, hγs, hγd]⟩
  · have hnot : D.pos u ∉ (D.arc e).carrier := by
      intro hc
      have hmap := D.map_eq e he
      by_cases hse : D.pos u = (D.arc e).start ∨ D.pos u = (D.arc e).finish
      · have : D.pos u ∈ e.map D.pos := by rw [hmap]; rcases hse with h | h <;> simp [h]
        obtain ⟨w, hw, hwu⟩ := Sym2.mem_map.1 this
        exact hu (D.pos_injective hwu ▸ hw)
      · rw [not_or] at hse
        exact D.pos_notMem_inner e he u ⟨hc, by simp [hse.1, hse.2]⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
      ((D.arc e).isCompact_carrier.isClosed.isOpen_compl.mem_nhds hnot)
    exact ⟨ε, hε, fun _ z hz hzc => absurd hzc (hsub (mem_ball.2 hz))⟩

variable [Finite V]

/-- Near the point of a vertex `u`, the drawing is the union of the rays of the darts at `u`. -/
theorem exists_ball_points (u : V) : ∃ ε > 0, ∀ z, dist z (D.pos u) < ε → z ∈ D.points →
    z = D.pos u ∨ ∃ x : H.Dart, x.fst = u ∧ ∃ t : ℝ, 0 < t ∧ z = D.pos u + t * D.dir x := by
  have he : ∀ e : Sym2 V, ∀ᶠ ε in 𝓝[>] (0 : ℝ), e ∈ H.edgeSet → ∀ z, dist z (D.pos u) < ε →
      z ∈ (D.arc e).carrier →
      z = D.pos u ∨ ∃ x : H.Dart, x.fst = u ∧ ∃ t : ℝ, 0 < t ∧ z = D.pos u + t * D.dir x := fun e =>
    eventually_of_exists (fun ε ε' h hP he z hz => hP he z (hz.trans_le h)) (exists_ball_carrier D u e)
  have hv : ∀ w : V, ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ≠ u → ε ≤ dist (D.pos w) (D.pos u) := by
    intro w
    by_cases hw : w = u
    · exact Eventually.of_forall fun _ h => absurd hw h
    · exact eventually_of_exists (fun ε ε' h hP hne => h.trans (hP hne))
        ⟨_, dist_pos.2 (D.pos_injective.ne hw), fun _ => le_rfl⟩
  obtain ⟨ε, ⟨hE, hV⟩, hε⟩ := ((eventually_all.2 he).and (eventually_all.2 hv) |>.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun z hz hzp => ?_⟩
  rcases hzp with ⟨w, rfl⟩ | hzp
  · by_cases hw : w = u
    · exact Or.inl (by rw [hw])
    · exact absurd hz (not_lt.2 (hV w hw))
  · simp only [mem_iUnion] at hzp
    obtain ⟨e, he, hze⟩ := hzp
    exact hE e he z hz hze

/-- The open sector of a small disc about the point of `u = x.fst`, from the ray of `x` anticlockwise to the ray of the
next dart `x'` of the rotation, misses the drawing and lies in the face on the right of `x'`. -/
theorem exists_sector (x : H.Dart) :
    ∃ ε > 0, ∀ z, z ≠ D.pos x.fst → dist z (D.pos x.fst) < ε →
      gap (D.dir x) (z - D.pos x.fst) < gap (D.dir x) (D.dir (D.rotationSystem.rot x)) →
      z ∈ D.dartFace (D.rotationSystem.rot x) := by
  set p := D.pos x.fst
  set x' := D.rotationSystem.rot x
  set g := gap (D.dir x) (D.dir x')
  obtain ⟨ε, hε, hball⟩ := exists_ball_points D x.fst
  have hdx := D.dir_ne_zero x
  have hdx' := D.dir_ne_zero x'
  have hnx : 0 < ‖D.dir x‖ := norm_pos_iff.2 hdx
  have hnx' : 0 < ‖D.dir x'‖ := norm_pos_iff.2 hdx'
  have hg := gap_mem_Ioc (D.dir x) (D.dir x')
  set Sec : Set ℂ := {z | z ≠ p ∧ dist z p < ε ∧ gap (D.dir x) (z - p) < g}
  -- the sector misses the drawing
  have hSec : Sec ⊆ D.pointsᶜ := by
    rintro z ⟨hzp, hzd, hzg⟩ hz
    rcases hball z hzd hz with h | ⟨y, hy, t, ht, rfl⟩
    · exact hzp h
    · rw [add_sub_cancel_left, gap_ofReal_mul_right ht] at hzg
      exact absurd (gap_rot_le D x y hy) (not_le.2 hzg)
  -- the sector is preconnected, the image of a rectangle in polar coordinates
  set ux : ℂ := ((‖D.dir x‖⁻¹ : ℝ) : ℂ) * D.dir x
  have hux : ‖ux‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnx.ne']
  set φ : ℝ × ℝ → ℂ := fun q => p + q.1 * (ux * exp (q.2 * I))
  have hSec_eq : Sec = φ '' (Ioo 0 ε ×ˢ Ioo 0 g) := by
    ext z
    constructor
    · rintro ⟨hzp, hzd, hzg⟩
      have hz0 : z - p ≠ 0 := sub_ne_zero.2 hzp
      have hθ := gap_mem_Ioc (D.dir x) (z - p)
      refine ⟨(dist z p, gap (D.dir x) (z - p)), ⟨⟨dist_pos.2 hzp, hzd⟩, ⟨hθ.1, hzg⟩⟩, ?_⟩
      have h := eq_of_gap_eq hdx hz0 rfl
      simp only [φ, ux]
      rw [dist_eq_norm]
      have h' : z = p + (z - p) := by ring
      conv_rhs => rw [h', h]
      congr 1
      push_cast
      ring
    · rintro ⟨⟨s, θ⟩, ⟨⟨hs, hsε⟩, ⟨hθ, hθg⟩⟩, rfl⟩
      simp only [φ, ux]
      have hθ' : θ ∈ Ioc 0 (2 * Real.pi) := ⟨hθ, hθg.le.trans hg.2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have : (s : ℂ) * (((‖D.dir x‖⁻¹ : ℝ) : ℂ) * D.dir x * exp (θ * I)) = 0 := by
          rw [← add_eq_left (a := p)]; exact h
        simp only [mul_eq_zero, ofReal_eq_zero, inv_eq_zero, norm_eq_zero, exp_ne_zero, or_false] at this
        rcases this with h | h | h
        · exact hs.ne' h
        · exact hdx h
        · exact hdx h
      · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, hux, norm_exp_ofReal_mul_I,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        simpa using hsε
      · rw [add_sub_cancel_left, mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
          gap_ofReal_mul_right (mul_pos hs (inv_pos.2 hnx)), gap_mul_exp hdx hθ']
        exact hθg
  have hpre : IsPreconnected Sec := by
    rw [hSec_eq]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)
  -- the points defining the face on the right of `x'` lie in the sector
  have hdir' : D.dir x' = ((‖D.dir x'‖ / ‖D.dir x‖ : ℝ) : ℂ) * (D.dir x * exp (g * I)) :=
    eq_of_gap_eq hdx hdx' rfl
  have hq : ∀ r : ℝ, 0 < r → r < g → r * ‖D.dir x'‖ < ε →
      p + (r : ℂ) * exp (-((r : ℂ) * I)) * D.dir x' ∈ Sec := by
    intro r hr hrg hrε
    have hval : (r : ℂ) * exp (-((r : ℂ) * I)) * D.dir x' =
        ((r * (‖D.dir x'‖ / ‖D.dir x‖) : ℝ) : ℂ) * (D.dir x * exp (((g - r : ℝ) : ℂ) * I)) := by
      conv_lhs => rw [hdir']
      push_cast
      have : exp (-((r : ℂ) * I)) * exp ((g : ℂ) * I) = exp (((g : ℂ) - r) * I) := by
        rw [← exp_add]; ring_nf
      linear_combination ((r : ℂ) * (‖D.dir x'‖ / ‖D.dir x‖) * D.dir x) * this
    have hpos : 0 < r * (‖D.dir x'‖ / ‖D.dir x‖) := mul_pos hr (div_pos hnx' hnx)
    have hgr : g - r ∈ Ioc 0 (2 * Real.pi) := ⟨by linarith, by linarith [hg.2]⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have : (r : ℂ) * exp (-((r : ℂ) * I)) * D.dir x' = 0 := by
        rw [← add_eq_left (a := p)]; exact h
      simp only [mul_eq_zero, ofReal_eq_zero, exp_ne_zero, or_false] at this
      rcases this with h | h
      · exact hr.ne' h
      · exact hdx' h
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
      have : ‖exp (-((r : ℂ) * I))‖ = 1 := by
        rw [show -((r : ℂ) * I) = ((-r : ℝ) : ℂ) * I by push_cast; ring]
        exact norm_exp_ofReal_mul_I _
      rw [this, mul_one]
      exact hrε
    · rw [add_sub_cancel_left, hval, gap_ofReal_mul_right hpos, gap_mul_exp hdx hgr]
      linarith
  refine ⟨ε, hε, fun z hzp hzd hzg => ?_⟩
  have hzS : z ∈ Sec := ⟨hzp, hzd, hzg⟩
  unfold SimpleGraph.PlaneDrawing.dartFace
  rw [D.rotationSystem.fst_rot x]
  have hlim : (0 : ℝ) < min g (ε / ‖D.dir x'‖) := lt_min hg.1 (div_pos hε hnx')
  filter_upwards [Ioo_mem_nhdsGT hlim] with r hr
  have hrε : r * ‖D.dir x'‖ < ε := by
    have := hr.2.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hnx'] at this
  have hqS := hq r hr.1 (hr.2.trans_le (min_le_left _ _)) hrε
  exact hpre.subset_connectedComponentIn hqS hSec hzS

end RealizationAux
