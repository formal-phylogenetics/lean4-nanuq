module

public import Nanuq.Basic.Planar.Theta.Grid

/-!
# The parity argument for Lemma 4.1.3

Let `X₁, X₂` be disjoint finite unions of segments, `P` an arc from `X₁` to `X₂` whose interior lies in a region `O`
of `ℂ \ (X₁ ∪ X₂)`, and `G` a locally constant function on `O \ P` that changes across `P` near every inner point of
`P`. Then two counts of the crossings of `P` with a grid disagree in parity, which is absurd
(`PolygonalArc.Theta.false_of_jump`).

Take a grid of mesh `ε` with `2 ε` less than the distance from `X₁` to `X₂`, in general position with respect to `P`,
and the set `N` of its closed squares that meet `X₁`; let `χ` be the indicator of `N`. A side of the grid between a
square of `N` and a square not in `N` meets neither `X₁` nor `X₂`, so it lies in `O` or misses `P`.

* Along each segment of `P`, `χ` changes exactly where the segment crosses such a side; from `P.start ∈ X₁`, whose
  square is in `N`, to `P.finish ∈ X₂`, whose square is not, the crossings with these sides are odd in number.
* Along each such side, `G` changes exactly where the side crosses `P`; each vertex of the grid is an end of an even
  number of such sides (the boundary of a union of squares), so the crossings are even in number.

The counts are sums over the crossing points of `P` with the grid lines (`PolygonalArc.Theta.walk_segment`), grouped
by the segments of `P` in the first count and by the sides of the grid in the second.
-/

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace PolygonalArc.Theta

/-! ### Values in `ZMod 2` -/

/-- A Boolean as an element of `ZMod 2`. -/
def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem toZ_not (b : Bool) : toZ (!b) = toZ b + 1 := by cases b <;> decide

theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-! ### The two sides of an arc -/

section Sides

variable {O : Set ℂ} (P : PolygonalArc) {G : ℂ → Bool}

/-- The direction of the segment `seg k` of an arc. -/
def dir (k : Fin P.n) : ℂ := P.corner k.succ - P.corner k.castSucc

theorem dir_ne_zero (k : Fin P.n) : dir P k ≠ 0 :=
  sub_ne_zero.2 fun h => (Fin.castSucc_lt_succ (i := k)).ne' (P.injective h)

/-- `G` is locally constant off the arc in `O`, but near no inner point of the arc constant off the arc. -/
structure Jumps (O : Set ℂ) (G : ℂ → Bool) : Prop where
  isOpen : IsOpen O
  inner_subset : P.inner ⊆ O
  continuousOn : ContinuousOn G (O \ P.carrier)
  jump : ∀ q ∈ P.inner, ∀ c : Bool, ¬ ∀ᶠ z in 𝓝 q, z ∉ P.carrier → G z = c

/-- **The two sides of an arc.** If `G` jumps across the arc, then near a point `q` of the segment `seg k` that is not
a corner, `G` takes one value on one side of the segment and the other value on the other side. -/
theorem Jumps.exists_side_values (hJ : Jumps P O G) {k : Fin P.n} {q : ℂ} (hq : q ∈ P.seg k)
    (hc : ∀ m, q ≠ P.corner m) :
    ∃ r > 0, ball q r ⊆ O ∧ (∀ z ∈ ball q r, z ∈ P.carrier → Polygon.Jordan.cross (dir P k) (z - q) = 0) ∧
      ∃ b : Bool, ∀ z ∈ ball q r,
        (0 < Polygon.Jordan.cross (dir P k) (z - q) → G z = b) ∧
        (Polygon.Jordan.cross (dir P k) (z - q) < 0 → G z = !b) := by
  set c := P.corner k.castSucc with hcdef
  set c' := P.corner k.succ with hc'def
  set d := dir P k with hd
  have hd0 : d ≠ 0 := dir_ne_zero P k
  have hqc : q ∈ P.carrier := mem_iUnion.2 ⟨k, hq⟩
  have hqi : q ∈ P.inner := ⟨hqc, by rintro (h | h) <;> exact hc _ h⟩
  have hqO : q ∈ O := hJ.inner_subset hqi
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.isOpen_iff.1 hJ.isOpen q hqO
  obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.eventually_nhds_iff.1 (Theta.eventually_mem_seg P hq hc)
  obtain ⟨l, hl0, hl1, hql⟩ := Polygon.Jordan.mem_segment_iff_eq_mul.1 hq
  have hdd : d = c' - c := rfl
  have hl0' : 0 < l := by
    rcases eq_or_lt_of_le hl0 with h | h
    · subst h
      exact absurd (by simpa [sub_eq_zero] using hql) (hc k.castSucc)
    · exact h
  have hl1' : l < 1 := by
    rcases eq_or_lt_of_le hl1 with h | h
    · subst h
      exact absurd (by rw [Complex.ofReal_one, one_mul, sub_left_inj] at hql; exact hql) (hc k.succ)
    · exact h
  have hnd : 0 < ‖d‖ := norm_pos_iff.2 hd0
  set r := min (min r₁ r₂) (min l (1 - l) * ‖d‖) with hr
  have hr0 : 0 < r := lt_min (lt_min hr₁ hr₂) (mul_pos (lt_min hl0' (by linarith)) hnd)
  have hrO : ball q r ⊆ O := (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr₁O
  -- on the line of the segment, near `q`, the points are on the segment
  have hcross_seg : ∀ z ∈ P.seg k, Polygon.Jordan.cross d (z - q) = 0 := by
    intro z hz
    obtain ⟨m, -, -, hzm⟩ := Polygon.Jordan.mem_segment_iff_eq_mul.1 hz
    have : z - q = ((m - l : ℝ) : ℂ) * d := by
      rw [show z - q = (z - c) - (q - c) by ring, hzm, hql, hdd]
      push_cast
      ring
    rw [this]
    simp only [Polygon.Jordan.cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hseg_cross : ∀ z ∈ ball q r, Polygon.Jordan.cross d (z - q) = 0 → z ∈ P.seg k := by
    intro z hz h0
    set μ := ((z - q).re * d.re + (z - q).im * d.im) / (d.re * d.re + d.im * d.im)
    have hμ : z - q = (μ : ℂ) * d := Polygon.Jordan.eq_mul_of_cross_eq_zero hd0 h0
    have hnorm : |μ| * ‖d‖ < min l (1 - l) * ‖d‖ := by
      have := mem_ball.1 hz
      rw [dist_eq_norm, hμ, norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
      exact this.trans_le (min_le_right _ _)
    have hμ' := lt_of_mul_lt_mul_right hnorm hnd.le
    rw [lt_min_iff, abs_lt, abs_lt] at hμ'
    refine Polygon.Jordan.mem_segment_iff_eq_mul.2 ⟨l + μ, by linarith, by linarith, ?_⟩
    rw [show z - c = (z - q) + (q - c) by ring, hμ, hql, hdd]
    push_cast
    ring
  have hcarr : ∀ z ∈ ball q r, z ∈ P.carrier → Polygon.Jordan.cross d (z - q) = 0 := fun z hz hzc =>
    hcross_seg z (hr₂s (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz) hzc)
  -- the two open half-discs
  have haff : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 →
      Polygon.Jordan.cross d ((s • x + t • y) - q) =
        s * Polygon.Jordan.cross d (x - q) + t * Polygon.Jordan.cross d (y - q) := by
    intro x y s t hst
    simpa using (Polygon.Jordan.cross_sub_affine d q 1 x y s t hst).1
  set Hp := ball q r ∩ {z | 0 < Polygon.Jordan.cross d (z - q)} with hHp
  set Hm := ball q r ∩ {z | Polygon.Jordan.cross d (z - q) < 0} with hHm
  have hHp_c : IsPreconnected Hp := ((convex_ball q r).inter (Polygon.Jordan.convex_setOf_pos haff)).isPreconnected
  have hHm_c : IsPreconnected Hm := ((convex_ball q r).inter (Polygon.Jordan.convex_setOf_neg haff)).isPreconnected
  have hsub : ∀ z ∈ ball q r, Polygon.Jordan.cross d (z - q) ≠ 0 → z ∈ O \ P.carrier :=
    fun z hz hne => ⟨hrO hz, fun hzc => hne (hcarr z hz hzc)⟩
  have hHp_s : Hp ⊆ O \ P.carrier := fun z hz => hsub z hz.1 hz.2.ne'
  have hHm_s : Hm ⊆ O \ P.carrier := fun z hz => hsub z hz.1 hz.2.ne
  have hcrossI : 0 < Polygon.Jordan.cross d (Complex.I * d) := by
    have := Complex.normSq_pos.mpr hd0
    rw [Complex.normSq_apply] at this
    simp only [Polygon.Jordan.cross, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub]
    linarith
  obtain ⟨ηp, hηp, hzp⟩ := Polygon.Jordan.exists_pos_add_mem_ball (mem_ball_self hr0) (Complex.I * d)
  obtain ⟨ηm, hηm, hzm⟩ := Polygon.Jordan.exists_pos_add_mem_ball (mem_ball_self hr0) (-(Complex.I * d))
  have hcross_smul : ∀ (η : ℝ) (w : ℂ), Polygon.Jordan.cross d (η * w) = η * Polygon.Jordan.cross d w := by
    intro η w
    simp only [Polygon.Jordan.cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    ring
  have hp_mem : q + ηp * (Complex.I * d) ∈ Hp :=
    ⟨hzp, show 0 < _ by rw [add_sub_cancel_left, hcross_smul]; positivity⟩
  have hm_mem : q + ηm * -(Complex.I * d) ∈ Hm := by
    refine ⟨hzm, show _ < 0 from ?_⟩
    rw [add_sub_cancel_left, hcross_smul, show -(Complex.I * d) = ((-1 : ℝ) : ℂ) * (Complex.I * d) by push_cast; ring,
      hcross_smul]
    nlinarith
  set b := G (q + ηp * (Complex.I * d))
  have hGp : ∀ z ∈ Hp, G z = b := fun z hz => hHp_c.constant (hJ.continuousOn.mono hHp_s) hz hp_mem
  have hGm : ∀ z ∈ Hm, G z = G (q + ηm * -(Complex.I * d)) :=
    fun z hz => hHm_c.constant (hJ.continuousOn.mono hHm_s) hz hm_mem
  refine ⟨r, hr0, hrO, hcarr, b, fun z hz => ⟨fun h => hGp z ⟨hz, h⟩, fun h => ?_⟩⟩
  rw [hGm z ⟨hz, h⟩]
  -- the two values differ, or `G` would be constant off the arc near `q`
  by_contra hne
  have heq : G (q + ηm * -(Complex.I * d)) = b := by
    cases hb : b <;> cases hg : G (q + ηm * -(Complex.I * d)) <;> simp_all
  apply hJ.jump q hqi b
  filter_upwards [ball_mem_nhds q hr0] with w hw hwc
  rcases lt_trichotomy (Polygon.Jordan.cross d (w - q)) 0 with h | h | h
  · rw [hGm w ⟨hw, h⟩, heq]
  · exact absurd (mem_iUnion.2 ⟨k, hseg_cross w hw h⟩) hwc
  · exact hGp w ⟨hw, h⟩

end Sides

/-! ### Along a side of the grid -/

section Edge

variable {O : Set ℂ} (P : PolygonalArc) {G : ℂ → Bool}

/-- `G` with values in `ZMod 2` on `O \ P`, and `0` elsewhere. -/
def extZ (O : Set ℂ) (P : PolygonalArc) (G : ℂ → Bool) (z : ℂ) : ZMod 2 :=
  if z ∈ O \ P.carrier then toZ (G z) else 0

/-- **Along a side.** Let `G` jump across the arc `P`, and `O` be a region of `ℂ \ X`, with the ends of `P` in `X`.
Along a segment `[v, v + w]` off `X`, with ends off `P`, meeting `P` in finitely many points, none a corner of `P`
and each on a segment of `P` not parallel to `w`, the function `extZ O P G` changes by the number of these points. -/
theorem Jumps.edge_walk (hJ : Jumps P O G) {X : Set ℂ} (hO : O ∈ Xᶜ.regions) (hs : P.start ∈ X)
    (hf : P.finish ∈ X) {v w : ℂ} (hw : w ≠ 0) (he : segment ℝ v (v + w) ⊆ Xᶜ) (hv : v ∉ P.carrier)
    (hvw : v + w ∉ P.carrier) (hfin : (segment ℝ v (v + w) ∩ P.carrier).Finite)
    (hcor : ∀ q ∈ segment ℝ v (v + w) ∩ P.carrier, ∀ m, q ≠ P.corner m)
    (htr : ∀ q ∈ segment ℝ v (v + w) ∩ P.carrier, ∀ k, q ∈ P.seg k → Polygon.Jordan.cross (dir P k) w ≠ 0) :
    extZ O P G (v + w) = extZ O P G v + (hfin.toFinset.card : ZMod 2) := by
  by_cases hmeet : ∃ z ∈ segment ℝ v (v + w), z ∈ O
  · obtain ⟨z, hz, hzO⟩ := hmeet
    have heO : segment ℝ v (v + w) ⊆ O := by
      obtain ⟨x, -, rfl⟩ := hO
      rw [connectedComponentIn_eq hzO]
      exact (convex_segment _ _).isPreconnected.subset_connectedComponentIn hz he
    have hvv : v ≠ v + w := fun h => hw (by simpa using h.symm)
    have key := walk_segment hvv (F := extZ O P G) hfin.toFinset ?_ (fun _ => 1) ?_ ?_
    · rw [key, Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro q hq
      rw [Set.Finite.mem_toFinset] at hq
      exact mem_openSegment_of_ne_left_right (fun h => hv (h ▸ hq.2)) (fun h => hvw (h ▸ hq.2)) hq.1
    · intro z hz hzQ
      have hzc : z ∉ P.carrier := fun h => hzQ ((Set.Finite.mem_toFinset _).2 ⟨hz, h⟩)
      have hzU : z ∈ O \ P.carrier := ⟨heO hz, hzc⟩
      have hU : IsOpen (O \ P.carrier) := hJ.isOpen.sdiff (Theta.isClosed_carrier P)
      have hGz : ∀ᶠ y in 𝓝 z, G y = G z :=
        (hJ.continuousOn.continuousAt (hU.mem_nhds hzU)).eventually (isOpen_discrete {G z} |>.mem_nhds rfl)
      filter_upwards [hGz, hU.mem_nhds hzU] with y hy hyU _
      simp only [extZ, hyU, hzU, ite_true, hy]
    · intro q hq
      rw [Set.Finite.mem_toFinset] at hq
      obtain ⟨k, hk⟩ := mem_iUnion.1 hq.2
      obtain ⟨r, hr, hrO, hcarr, b, hb⟩ := Jumps.exists_side_values P hJ hk (hcor q hq)
      have hκ := htr q hq k hk
      have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hcross : ∀ t : ℝ, Polygon.Jordan.cross (dir P k) ((t : ℂ) * w) =
          t * Polygon.Jordan.cross (dir P k) w := by
        intro t
        simp only [Polygon.Jordan.cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]
        ring
      have hval : ∀ t : ℝ, 0 < t → t * ‖w‖ < r → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          q + ((σ * t : ℝ) : ℂ) * w ∈ ball q r ∧ q + ((σ * t : ℝ) : ℂ) * w ∈ O \ P.carrier ∧
            Polygon.Jordan.cross (dir P k) (q + ((σ * t : ℝ) : ℂ) * w - q) =
              σ * t * Polygon.Jordan.cross (dir P k) w := by
        intro t ht htr σ hσ
        have hball : q + ((σ * t : ℝ) : ℂ) * w ∈ ball q r := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rcases hσ with rfl | rfl <;> simp [abs_of_pos ht, htr]
        have hc' : Polygon.Jordan.cross (dir P k) (q + ((σ * t : ℝ) : ℂ) * w - q) =
            σ * t * Polygon.Jordan.cross (dir P k) w := by rw [add_sub_cancel_left, hcross]
        refine ⟨hball, ⟨hrO hball, fun h => ?_⟩, hc'⟩
        have := hcarr _ hball h
        rw [hc'] at this
        rcases hσ with rfl | rfl
        · exact hκ (by simpa [ht.ne'] using this)
        · exact hκ (by simpa [ht.ne'] using this)
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t * ‖w‖ < r := by
        filter_upwards [Ioo_mem_nhdsGT (div_pos hr hnw)] with t ht
        exact ⟨ht.1, (lt_div_iff₀ hnw).1 ht.2⟩
      have hm : ∀ t : ℝ, q - (t : ℂ) * (v + w - v) = q + (((-1) * t : ℝ) : ℂ) * w := fun t => by
        push_cast; ring
      have hp : ∀ t : ℝ, q + (t : ℂ) * (v + w - v) = q + ((1 * t : ℝ) : ℂ) * w := fun t => by
        push_cast; ring
      rcases lt_or_gt_of_ne hκ with hneg | hpos
      · refine ⟨toZ b, ?_⟩
        filter_upwards [hev] with t ⟨ht, htr⟩
        obtain ⟨hB1, hU1, hc1⟩ := hval t ht htr (-1) (Or.inr rfl)
        obtain ⟨hB2, hU2, hc2⟩ := hval t ht htr 1 (Or.inl rfl)
        rw [hm, hp]
        simp only [extZ, hU1, hU2, ite_true]
        rw [(hb _ hB1).1 (by rw [hc1]; nlinarith), (hb _ hB2).2 (by rw [hc2]; nlinarith), toZ_not]
        exact ⟨rfl, rfl⟩
      · refine ⟨toZ (!b), ?_⟩
        filter_upwards [hev] with t ⟨ht, htr⟩
        obtain ⟨hB1, hU1, hc1⟩ := hval t ht htr (-1) (Or.inr rfl)
        obtain ⟨hB2, hU2, hc2⟩ := hval t ht htr 1 (Or.inl rfl)
        rw [hm, hp]
        simp only [extZ, hU1, hU2, ite_true]
        rw [(hb _ hB1).2 (by rw [hc1]; nlinarith), (hb _ hB2).1 (by rw [hc2]; nlinarith), toZ_not, add_assoc,
          zmod_two_add_self, add_zero]
        exact ⟨rfl, rfl⟩
  · push Not at hmeet
    have hempty : segment ℝ v (v + w) ∩ P.carrier = ∅ := by
      ext q
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hq hqc
      rw [Theta.carrier_eq_inner_union] at hqc
      rcases hqc with h | h | h
      · exact hmeet q hq (hJ.inner_subset h)
      · exact he hq (h ▸ hs)
      · exact he hq ((mem_singleton_iff.1 h) ▸ hf)
    have hv0 : extZ O P G v = 0 := by
      simp only [extZ]
      exact ite_eq_right_iff.2 fun h => absurd h.1 (hmeet v (left_mem_segment ℝ _ _))
    have hvw0 : extZ O P G (v + w) = 0 := by
      simp only [extZ]
      exact ite_eq_right_iff.2 fun h => absurd h.1 (hmeet (v + w) (right_mem_segment ℝ _ _))
    rw [hv0, hvw0, zero_add]
    simp [hempty]

end Edge

/-! ### Along a segment of the arc -/

section Segment

variable (g : Grid) (P : PolygonalArc)

/-- The change of the indicator `χ` of a set of squares across the vertical side at the vertex `s`. -/
def cV (χ : ℤ × ℤ → ZMod 2) (s : ℤ × ℤ) : ZMod 2 := χ (s - (1, 0)) + χ s

/-- The change of the indicator `χ` of a set of squares across the horizontal side at the vertex `s`. -/
def cH (χ : ℤ × ℤ → ZMod 2) (s : ℤ × ℤ) : ZMod 2 := χ (s - (0, 1)) + χ s

/-- The change of `χ` across the side of the grid through a point `q` of a grid line other than a vertex. -/
def flipAmt (χ : ℤ × ℤ → ZMod 2) (q : ℂ) : ZMod 2 := if g.OnV q then cV χ (g.idx q) else cH χ (g.idx q)

/-- A segment of an arc in general position through a point of a vertical line is not vertical. -/
theorem Grid.Generic.re_dir_ne_zero {g : Grid} {P : PolygonalArc} (hgen : g.Generic P) {k : Fin P.n} {q : ℂ}
    (hq : q ∈ P.seg k) (hv : g.OnV q) : (dir P k).re ≠ 0 := by
  intro h0
  obtain ⟨l, -, -, hl⟩ := Polygon.Jordan.mem_segment_iff_eq_mul.1 hq
  have : q.re = (P.corner k.castSucc).re := by
    have := congrArg Complex.re hl
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
    have h0' : (P.corner k.succ).re - (P.corner k.castSucc).re = 0 := by simpa [dir] using h0
    rw [h0', mul_zero] at this
    linarith
  exact hgen.corner_v k.castSucc (by obtain ⟨i, hi⟩ := hv; exact ⟨i, this ▸ hi⟩)

/-- A segment of an arc in general position through a point of a horizontal line is not horizontal. -/
theorem Grid.Generic.im_dir_ne_zero {g : Grid} {P : PolygonalArc} (hgen : g.Generic P) {k : Fin P.n} {q : ℂ}
    (hq : q ∈ P.seg k) (hh : g.OnH q) : (dir P k).im ≠ 0 := by
  intro h0
  obtain ⟨l, -, -, hl⟩ := Polygon.Jordan.mem_segment_iff_eq_mul.1 hq
  have : q.im = (P.corner k.castSucc).im := by
    have := congrArg Complex.im hl
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
    have h0' : (P.corner k.succ).im - (P.corner k.castSucc).im = 0 := by simpa [dir] using h0
    rw [h0', mul_zero] at this
    linarith
  exact hgen.corner_h k.castSucc (by obtain ⟨i, hi⟩ := hh; exact ⟨i, this ▸ hi⟩)

/-- A point of an arc in general position that is on a grid line is not a corner of the arc. -/
theorem Grid.Generic.ne_corner {g : Grid} {P : PolygonalArc} (hgen : g.Generic P) {q : ℂ}
    (hq : g.OnV q ∨ g.OnH q) (m : Fin (P.n + 1)) : q ≠ P.corner m := by
  rintro rfl
  rcases hq with h | h
  exacts [hgen.corner_v m h, hgen.corner_h m h]

/-- A point of an arc in general position is not on both a vertical and a horizontal grid line. -/
theorem Grid.Generic.not_onV_and_onH {g : Grid} {P : PolygonalArc} (hgen : g.Generic P) {q : ℂ}
    (hq : q ∈ P.carrier) (hv : g.OnV q) (hh : g.OnH q) : False := by
  obtain ⟨s, rfl⟩ := g.eq_vtx_of_onV_of_onH hv hh
  exact hgen.vtx s hq

/-- The cells just before and after a crossing of a vertical line, along a direction `d` with `d.re ≠ 0`. -/
theorem Grid.eventually_idx_crossV {q d : ℂ} (hv : g.OnV q) (hh : ¬ g.OnH q) (hd : d.re ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (0 < d.re → g.idx (q - (t : ℂ) * d) = g.idx q - (1, 0) ∧ g.idx (q + (t : ℂ) * d) = g.idx q) ∧
      (d.re < 0 → g.idx (q - (t : ℂ) * d) = g.idx q ∧ g.idx (q + (t : ℂ) * d) = g.idx q - (1, 0)) := by
  have hε := g.ε_pos
  have hre : q.re = g.x₀ + (g.idx q).1 * g.ε := (onLine_iff hε).1 hv
  have hcont : ∀ σ : ℝ, Tendsto (fun t : ℝ => (q + ((σ * t : ℝ) : ℂ) * d).im) (𝓝[>] 0) (𝓝 q.im) := by
    intro σ
    have : Continuous fun t : ℝ => (q + ((σ * t : ℝ) : ℂ) * d).im := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcell := eventually_cell_eq hε hh
  have h1 := (hcont (-1)).eventually hcell
  have h2 := (hcont 1).eventually hcell
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t * |d.re| < g.ε := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hε (abs_pos.2 hd))] with t ht
    exact ⟨ht.1, (lt_div_iff₀ (abs_pos.2 hd)).1 ht.2⟩
  filter_upwards [h1, h2, hsmall] with t ht1 ht2 ⟨ht, htε⟩
  have em : q - (t : ℂ) * d = q + (((-1) * t : ℝ) : ℂ) * d := by push_cast; ring
  have ep : q + (t : ℂ) * d = q + ((1 * t : ℝ) : ℂ) * d := by push_cast; ring
  have rem : (q - (t : ℂ) * d).re = q.re - t * d.re := by simp
  have rep : (q + (t : ℂ) * d).re = q.re + t * d.re := by simp
  have him : cell g.y₀ g.ε (q - (t : ℂ) * d).im = (g.idx q).2 := by rw [em]; exact ht1
  have hip : cell g.y₀ g.ε (q + (t : ℂ) * d).im = (g.idx q).2 := by rw [ep]; exact ht2
  obtain ⟨i, hi⟩ : ∃ i, (g.idx q).1 = i := ⟨_, rfl⟩
  rw [hi] at hre
  have e1 : (g.idx q - (1, 0)).1 = i - 1 := by rw [Prod.fst_sub, hi]
  have e2 : (g.idx q - (1, 0)).2 = (g.idx q).2 := by rw [Prod.snd_sub]; simp
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · rw [abs_of_pos hpos] at htε
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · show cell g.x₀ g.ε (q - (t : ℂ) * d).re = _
      rw [rem, hre, e1]
      exact cell_sub hε (mul_pos ht hpos) htε.le
    · show cell g.y₀ g.ε (q - (t : ℂ) * d).im = _
      rw [him, e2]
    · show cell g.x₀ g.ε (q + (t : ℂ) * d).re = _
      rw [rep, hre, hi]
      exact cell_add hε (mul_pos ht hpos).le htε
    · exact hip
  · rw [abs_of_neg hneg] at htε
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · show cell g.x₀ g.ε (q - (t : ℂ) * d).re = _
      rw [rem, hre, hi, show g.x₀ + ↑i * g.ε - t * d.re = g.x₀ + ↑i * g.ε + t * -d.re by ring]
      exact cell_add hε (mul_pos ht (neg_pos.2 hneg)).le (by linarith)
    · exact him
    · show cell g.x₀ g.ε (q + (t : ℂ) * d).re = _
      rw [rep, hre, e1, show g.x₀ + ↑i * g.ε + t * d.re = g.x₀ + ↑i * g.ε - t * -d.re by ring]
      exact cell_sub hε (mul_pos ht (neg_pos.2 hneg)) (by linarith)
    · show cell g.y₀ g.ε (q + (t : ℂ) * d).im = _
      rw [hip, e2]

/-- The cells just before and after a crossing of a horizontal line, along a direction `d` with `d.im ≠ 0`. -/
theorem Grid.eventually_idx_crossH {q d : ℂ} (hh : g.OnH q) (hv : ¬ g.OnV q) (hd : d.im ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (0 < d.im → g.idx (q - (t : ℂ) * d) = g.idx q - (0, 1) ∧ g.idx (q + (t : ℂ) * d) = g.idx q) ∧
      (d.im < 0 → g.idx (q - (t : ℂ) * d) = g.idx q ∧ g.idx (q + (t : ℂ) * d) = g.idx q - (0, 1)) := by
  have hε := g.ε_pos
  have him : q.im = g.y₀ + (g.idx q).2 * g.ε := (onLine_iff hε).1 hh
  have hcont : ∀ σ : ℝ, Tendsto (fun t : ℝ => (q + ((σ * t : ℝ) : ℂ) * d).re) (𝓝[>] 0) (𝓝 q.re) := by
    intro σ
    have : Continuous fun t : ℝ => (q + ((σ * t : ℝ) : ℂ) * d).re := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcell := eventually_cell_eq hε hv
  have h1 := (hcont (-1)).eventually hcell
  have h2 := (hcont 1).eventually hcell
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t * |d.im| < g.ε := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hε (abs_pos.2 hd))] with t ht
    exact ⟨ht.1, (lt_div_iff₀ (abs_pos.2 hd)).1 ht.2⟩
  filter_upwards [h1, h2, hsmall] with t ht1 ht2 ⟨ht, htε⟩
  have em : q - (t : ℂ) * d = q + (((-1) * t : ℝ) : ℂ) * d := by push_cast; ring
  have ep : q + (t : ℂ) * d = q + ((1 * t : ℝ) : ℂ) * d := by push_cast; ring
  have imm : (q - (t : ℂ) * d).im = q.im - t * d.im := by simp
  have imp : (q + (t : ℂ) * d).im = q.im + t * d.im := by simp
  have hrm : cell g.x₀ g.ε (q - (t : ℂ) * d).re = (g.idx q).1 := by rw [em]; exact ht1
  have hrp : cell g.x₀ g.ε (q + (t : ℂ) * d).re = (g.idx q).1 := by rw [ep]; exact ht2
  obtain ⟨j, hj⟩ : ∃ j, (g.idx q).2 = j := ⟨_, rfl⟩
  rw [hj] at him
  have e1 : (g.idx q - (0, 1)).2 = j - 1 := by rw [Prod.snd_sub, hj]
  have e2 : (g.idx q - (0, 1)).1 = (g.idx q).1 := by rw [Prod.fst_sub]; simp
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · rw [abs_of_pos hpos] at htε
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · show cell g.x₀ g.ε (q - (t : ℂ) * d).re = _
      rw [hrm, e2]
    · show cell g.y₀ g.ε (q - (t : ℂ) * d).im = _
      rw [imm, him, e1]
      exact cell_sub hε (mul_pos ht hpos) htε.le
    · exact hrp
    · show cell g.y₀ g.ε (q + (t : ℂ) * d).im = _
      rw [imp, him, hj]
      exact cell_add hε (mul_pos ht hpos).le htε
  · rw [abs_of_neg hneg] at htε
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · exact hrm
    · show cell g.y₀ g.ε (q - (t : ℂ) * d).im = _
      rw [imm, him, hj, show g.y₀ + ↑j * g.ε - t * d.im = g.y₀ + ↑j * g.ε + t * -d.im by ring]
      exact cell_add hε (mul_pos ht (neg_pos.2 hneg)).le (by linarith)
    · show cell g.x₀ g.ε (q + (t : ℂ) * d).re = _
      rw [hrp, e2]
    · show cell g.y₀ g.ε (q + (t : ℂ) * d).im = _
      rw [imp, him, e1, show g.y₀ + ↑j * g.ε + t * d.im = g.y₀ + ↑j * g.ε - t * -d.im by ring]
      exact cell_sub hε (mul_pos ht (neg_pos.2 hneg)) (by linarith)

/-- **Along a segment of the arc.** For an arc in general position and any `χ`, along the segment `seg k` the value
of `χ` at the cell changes by `flipAmt g χ q` at each crossing point `q` with a grid line, and nowhere else. -/
theorem Grid.Generic.seg_walk {g : Grid} {P : PolygonalArc} (hgen : g.Generic P) (χ : ℤ × ℤ → ZMod 2)
    (k : Fin P.n) :
    χ (g.idx (P.corner k.succ)) = χ (g.idx (P.corner k.castSucc)) +
      ∑ q ∈ hgen.finite.toFinset.filter (· ∈ P.seg k), flipAmt g χ q := by
  have hcc : P.corner k.castSucc ≠ P.corner k.succ :=
    fun h => (Fin.castSucc_lt_succ (i := k)).ne (P.injective h)
  have hmemQ : ∀ q, q ∈ hgen.finite.toFinset.filter (· ∈ P.seg k) ↔
      (q ∈ P.carrier ∧ (g.OnV q ∨ g.OnH q)) ∧ q ∈ P.seg k := by
    intro q
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  refine walk_segment hcc (F := fun z => χ (g.idx z)) _ ?_ _ ?_ ?_
  · intro q hq
    rw [hmemQ] at hq
    exact mem_openSegment_of_ne_left_right (hgen.ne_corner hq.1.2 _).symm (hgen.ne_corner hq.1.2 _).symm hq.2
  · intro z hz hzQ
    rw [hmemQ] at hzQ
    have hzc : z ∈ P.carrier := mem_iUnion.2 ⟨k, hz⟩
    have hv : ¬ g.OnV z := fun h => hzQ ⟨⟨hzc, Or.inl h⟩, hz⟩
    have hh : ¬ g.OnH z := fun h => hzQ ⟨⟨hzc, Or.inr h⟩, hz⟩
    filter_upwards [g.eventually_idx_eq hv hh] with w hw _
    rw [hw]
  · intro q hq
    rw [hmemQ] at hq
    obtain ⟨⟨hqc, hl⟩, hqk⟩ := hq
    have hd : P.corner k.succ - P.corner k.castSucc = dir P k := rfl
    rw [hd]
    by_cases hv : g.OnV q
    · have hh : ¬ g.OnH q := fun hh => hgen.not_onV_and_onH hqc hv hh
      have hre := hgen.re_dir_ne_zero hqk hv
      have hfl : flipAmt g χ q = χ (g.idx q - (1, 0)) + χ (g.idx q) := by simp [flipAmt, hv, cV]
      rcases lt_or_gt_of_ne hre with hneg | hpos
      · refine ⟨χ (g.idx q), ?_⟩
        filter_upwards [g.eventually_idx_crossV hv hh hre] with t ht
        obtain ⟨h1, h2⟩ := ht.2 hneg
        simp only [h1, h2, hfl]
        generalize χ (g.idx q - (1, 0)) = a
        generalize χ (g.idx q) = b
        revert a b
        decide
      · refine ⟨χ (g.idx q - (1, 0)), ?_⟩
        filter_upwards [g.eventually_idx_crossV hv hh hre] with t ht
        obtain ⟨h1, h2⟩ := ht.1 hpos
        simp only [h1, h2, hfl]
        generalize χ (g.idx q - (1, 0)) = a
        generalize χ (g.idx q) = b
        revert a b
        decide
    · have hh : g.OnH q := hl.resolve_left hv
      have him := hgen.im_dir_ne_zero hqk hh
      have hfl : flipAmt g χ q = χ (g.idx q - (0, 1)) + χ (g.idx q) := by simp [flipAmt, hv, cH]
      rcases lt_or_gt_of_ne him with hneg | hpos
      · refine ⟨χ (g.idx q), ?_⟩
        filter_upwards [g.eventually_idx_crossH hh hv him] with t ht
        obtain ⟨h1, h2⟩ := ht.2 hneg
        simp only [h1, h2, hfl]
        generalize χ (g.idx q - (0, 1)) = a
        generalize χ (g.idx q) = b
        revert a b
        decide
      · refine ⟨χ (g.idx q - (0, 1)), ?_⟩
        filter_upwards [g.eventually_idx_crossH hh hv him] with t ht
        obtain ⟨h1, h2⟩ := ht.1 hpos
        simp only [h1, h2, hfl]
        generalize χ (g.idx q - (0, 1)) = a
        generalize χ (g.idx q) = b
        revert a b
        decide

end Segment

/-! ### The two counts -/

section Count

/-- **The boundary of a union of squares.** For the indicator `χ` of finitely many squares and any function `γ` on
the vertices, the changes of `γ` along the sides where `χ` changes sum to `0`: grouped by squares, each vertex of a
square is counted twice. -/
theorem finsum_boundary (χ γ : ℤ × ℤ → ZMod 2) (hχ : (Function.support χ).Finite) :
    ∑ᶠ s, (cV χ s * (γ (s + (0, 1)) + γ s) + cH χ s * (γ (s + (1, 0)) + γ s)) = 0 := by
  set e₁ : ℤ × ℤ := (1, 0)
  set e₂ : ℤ × ℤ := (0, 1)
  have hfs : ∀ (a : ℤ × ℤ) (f : ℤ × ℤ → ZMod 2), (Function.support fun s => χ (s - a) * f s).Finite := by
    intro a f
    refine ((hχ.image (· + a))).subset fun s hs => ?_
    refine ⟨s - a, Function.support_mul_subset_left (fun s => χ (s - a)) f hs, by simp⟩
  have hfs' : ∀ f : ℤ × ℤ → ZMod 2, (Function.support fun s => χ s * f s).Finite :=
    fun f => hχ.subset (Function.support_mul_subset_left _ _)
  have hshift : ∀ (a : ℤ × ℤ) (f : ℤ × ℤ → ZMod 2),
      ∑ᶠ s, χ (s - a) * f s = ∑ᶠ s, χ s * f (s + a) := by
    intro a f
    rw [← finsum_comp_equiv (Equiv.addRight a)]
    simp [Equiv.coe_addRight]
  have hsplit : ∀ s, cV χ s * (γ (s + e₂) + γ s) + cH χ s * (γ (s + e₁) + γ s) =
      ((χ (s - e₁) * (γ (s + e₂) + γ s) + χ s * (γ (s + e₂) + γ s)) +
        χ (s - e₂) * (γ (s + e₁) + γ s)) + χ s * (γ (s + e₁) + γ s) := by
    intro s
    simp only [cV, cH]
    ring
  rw [finsum_congr hsplit, finsum_add_distrib ((hfs _ _).union (hfs' _) |>.subset
      (Function.support_add _ _) |>.union (hfs _ _) |>.subset (Function.support_add _ _)) (hfs' _),
    finsum_add_distrib ((hfs _ _).union (hfs' _) |>.subset (Function.support_add _ _)) (hfs _ _),
    finsum_add_distrib (hfs _ _) (hfs' _), hshift, hshift,
    ← finsum_add_distrib (hfs' _) (hfs' _),
    ← finsum_add_distrib ((hfs' _).union (hfs' _) |>.subset (Function.support_add _ _)) (hfs' _),
    ← finsum_add_distrib ((hfs' _).union (hfs' _) |>.subset (Function.support_add _ _) |>.union (hfs' _)
      |>.subset (Function.support_add _ _)) (hfs' _)]
  rw [← finsum_zero (α := ℤ × ℤ)]
  refine finsum_congr fun s => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hc : s + e₁ + e₂ = s + e₂ + e₁ := add_right_comm _ _ _
  rw [hc]
  linear_combination (χ s * (γ (s + e₂ + e₁) + γ (s + e₁) + γ (s + e₂) + γ s)) * h2

end Count

/-- **The parity argument.** Let `X₁, X₂` be disjoint finite unions of segments, `P` an arc from `X₁` to `X₂` and `O` a
region of `ℂ \ (X₁ ∪ X₂)` containing `P̊`. No function jumps across `P` in `O`: counted along `P`, the crossings of
`P` with the sides of the grid between the squares meeting `X₁` and the others are odd in number; counted along these
sides, they are even in number. -/
theorem false_of_jump {X₁ X₂ O : Set ℂ} (h₁ : X₁.IsSegmentUnion) (h₂ : X₂.IsSegmentUnion) (hd : Disjoint X₁ X₂)
    (P : PolygonalArc) (hs : P.start ∈ X₁) (hf : P.finish ∈ X₂) (hO : O ∈ (X₁ ∪ X₂)ᶜ.regions) {G : ℂ → Bool}
    (hJ : Jumps P O G) : False := by
  have hcpt : ∀ {X : Set ℂ}, X.IsSegmentUnion → IsCompact X := by
    rintro X ⟨S, rfl⟩
    exact S.isCompact_biUnion fun p _ => Polygon.Jordan.isCompact_segment _ _
  obtain ⟨δ, hδ, hδX⟩ := (hcpt h₁).exists_cthickening_subset_open (hcpt h₂).isClosed.isOpen_compl
    hd.subset_compl_right
  obtain ⟨g, hgε, hgen⟩ := exists_generic_grid P (half_pos hδ)
  have hε := g.ε_pos
  set χ : ℤ × ℤ → ZMod 2 := fun s => if (g.square s ∩ X₁).Nonempty then 1 else 0 with hχ
  -- a square meeting `X₁` misses `X₂`
  have hnear : ∀ s, (g.square s ∩ X₁).Nonempty → ∀ z ∈ g.square s, z ∉ X₂ := by
    rintro s ⟨x, hxs, hx⟩ z hz hz₂
    have := g.norm_sub_le_of_mem_square hz hxs
    exact hδX (mem_cthickening_of_dist_le z x δ X₁ hx (by rw [dist_eq_norm]; linarith)) hz₂
  -- finitely many squares meet `X₁`
  have hχfin : (Function.support χ).Finite := by
    obtain ⟨R, hR⟩ := (hcpt h₁).isBounded.subset_closedBall 0
    have hb : ∀ x ∈ X₁, |x.re| ≤ R ∧ |x.im| ≤ R := fun x hx => by
      have := hR hx
      rw [mem_closedBall, dist_zero_right] at this
      exact ⟨(Complex.abs_re_le_norm x).trans this, (Complex.abs_im_le_norm x).trans this⟩
    refine ((Set.finite_Icc ⌊(-R - g.x₀) / g.ε - 1⌋ ⌈(R - g.x₀) / g.ε⌉).prod
      (Set.finite_Icc ⌊(-R - g.y₀) / g.ε - 1⌋ ⌈(R - g.y₀) / g.ε⌉)).subset ?_
    intro s hs
    have hne : (g.square s ∩ X₁).Nonempty := by
      by_contra h
      exact hs (by simp only [hχ, h, ite_false])
    obtain ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, hx⟩ := hne
    obtain ⟨hre, him⟩ := hb x hx
    rw [abs_le] at hre him
    refine ⟨⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩⟩
    · have : (-R - g.x₀) / g.ε ≤ s.1 + 1 := by rw [div_le_iff₀ hε]; linarith
      linarith
    · have : (s.1 : ℝ) ≤ (R - g.x₀) / g.ε := by rw [le_div_iff₀ hε]; linarith
      linarith
    · have : (-R - g.y₀) / g.ε ≤ s.2 + 1 := by rw [div_le_iff₀ hε]; linarith
      linarith
    · have : (s.2 : ℝ) ≤ (R - g.y₀) / g.ε := by rw [le_div_iff₀ hε]; linarith
      linarith
  have hχa : χ (g.idx P.start) = 1 := ite_eq_left ⟨P.start, g.mem_square_idx _, hs⟩
  have hχb : χ (g.idx P.finish) = 0 := ite_eq_right fun h => hnear _ h _ (g.mem_square_idx _) hf
  -- a side between a square meeting `X₁` and one missing it misses `X₁ ∪ X₂`
  have hside : ∀ {s s' : ℤ × ℤ} {E : Set ℂ}, E ⊆ g.square s' ∩ g.square s → χ s' + χ s = 1 → E ⊆ (X₁ ∪ X₂)ᶜ := by
    intro s s' E hE hc z hz hzX
    have h1 := (hE hz).1
    have h2 := (hE hz).2
    by_cases hs' : (g.square s' ∩ X₁).Nonempty <;> by_cases hs : (g.square s ∩ X₁).Nonempty
    · simp only [hχ, hs, hs', ite_true] at hc
      exact absurd hc (by decide)
    · rcases hzX with h | h
      · exact hs ⟨z, h2, h⟩
      · exact hnear s' hs' z h1 h
    · rcases hzX with h | h
      · exact hs' ⟨z, h1, h⟩
      · exact hnear s hs z h2 h
    · simp only [hχ, hs, hs', ite_false] at hc
      exact absurd hc (by decide)
  have hV : ∀ s, cV χ s = 1 → g.vEdge s ⊆ (X₁ ∪ X₂)ᶜ := fun s h =>
    hside (fun z hz => ⟨by rw [show s - (1, 0) = (s.1 - 1, s.2) by ext <;> simp]; exact (g.vEdge_subset hz).2,
      (g.vEdge_subset hz).1⟩) h
  have hH : ∀ s, cH χ s = 1 → g.hEdge s ⊆ (X₁ ∪ X₂)ᶜ := fun s h =>
    hside (fun z hz => ⟨by rw [show s - (0, 1) = (s.1, s.2 - 1) by ext <;> simp]; exact (g.hEdge_subset hz).2,
      (g.hEdge_subset hz).1⟩) h
  set Q := hgen.finite.toFinset with hQ
  have hmemQ : ∀ q, q ∈ Q ↔ q ∈ P.carrier ∧ (g.OnV q ∨ g.OnH q) := fun q => by
    rw [hQ, Set.Finite.mem_toFinset]
    rfl
  -- the count along the arc
  have hI : ∑ q ∈ Q, flipAmt g χ q = 1 := by
    have hk : ∀ k : Fin P.n, ∑ q ∈ Q.filter (· ∈ P.seg k), flipAmt g χ q =
        χ (g.idx (P.corner k.succ)) - χ (g.idx (P.corner k.castSucc)) := by
      intro k
      rw [hgen.seg_walk χ k]
      ring
    have hsum : ∑ q ∈ Q, flipAmt g χ q = ∑ k : Fin P.n, ∑ q ∈ Q.filter (· ∈ P.seg k), flipAmt g χ q := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hqc, hql⟩ := (hmemQ q).1 hq
      obtain ⟨k, hk⟩ := mem_iUnion.1 hqc
      rw [Fintype.sum_eq_single k fun l hl => ite_eq_right fun hql' => ?_, ite_eq_left hk]
      rcases P.inter_subset l k hl ⟨hql', hk⟩ with h | h
      · exact hgen.ne_corner hql _ h
      · exact hgen.ne_corner hql _ h
    set h : ℕ → ZMod 2 := fun j => χ (g.idx (P.corner ⟨min j P.n, by omega⟩)) with hh
    have htel : ∑ k : Fin P.n, (χ (g.idx (P.corner k.succ)) - χ (g.idx (P.corner k.castSucc))) =
        h P.n - h 0 := by
      rw [← Finset.sum_range_sub, ← Fin.sum_univ_eq_sum_range (fun k => h (k + 1) - h k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 : (⟨min (k + 1) P.n, by omega⟩ : Fin (P.n + 1)) = k.succ := Fin.ext (by simp)
      have e2 : (⟨min k P.n, by omega⟩ : Fin (P.n + 1)) = k.castSucc := Fin.ext (by simp)
      simp only [hh, e1, e2]
    have hn : h P.n = χ (g.idx P.finish) := by
      simp only [hh, min_self]
      rfl
    have h0 : h 0 = χ (g.idx P.start) := by
      simp only [hh, Nat.zero_min]
      rfl
    rw [hsum, Finset.sum_congr rfl fun k _ => hk k, htel, hn, h0, hχa, hχb]
    decide
  -- the count along the sides
  set γ : ℤ × ℤ → ZMod 2 := fun s => extZ O P G (g.vtx s) with hγ
  have hX : P.start ∈ X₁ ∪ X₂ := Or.inl hs
  have hX' : P.finish ∈ X₁ ∪ X₂ := Or.inr hf
  have hVcount : ∀ s, cV χ s * ((Q.filter (· ∈ g.vEdge s)).card : ZMod 2) = cV χ s * (γ (s + (0, 1)) + γ s) := by
    intro s
    rcases zmod_two_eq_zero_or_one (cV χ s) with h0 | h1
    · rw [h0, zero_mul, zero_mul]
    rw [h1, one_mul, one_mul]
    have hup : g.vtx s + (g.ε : ℂ) * Complex.I = g.vtx (s + (0, 1)) := by
      rw [← g.vtx_up]
      congr 1
      ext <;> simp
    have hseg : segment ℝ (g.vtx s) (g.vtx s + (g.ε : ℂ) * Complex.I) = g.vEdge s := by
      rw [Grid.vEdge, g.vtx_up]
    have hfin : (segment ℝ (g.vtx s) (g.vtx s + (g.ε : ℂ) * Complex.I) ∩ P.carrier).Finite :=
      hgen.finite.subset fun z hz => ⟨hz.2, Or.inl (g.onV_of_mem_vEdge (hseg ▸ hz.1))⟩
    have hw := Jumps.edge_walk P hJ hO hX hX' (v := g.vtx s) (w := (g.ε : ℂ) * Complex.I)
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') Complex.I_ne_zero) (hseg ▸ hV s h1) (hgen.vtx s)
      (by rw [← g.vtx_up s]; exact hgen.vtx _) hfin
      (fun q hq m => hgen.ne_corner (Or.inl (g.onV_of_mem_vEdge (hseg ▸ hq.1))) m)
      (fun q hq k hk => by
        have hre := hgen.re_dir_ne_zero hk (g.onV_of_mem_vEdge (hseg ▸ hq.1))
        simp only [Polygon.Jordan.cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]
        simpa using mul_ne_zero hre hε.ne')
    have hcard : (Q.filter (· ∈ g.vEdge s)) = hfin.toFinset := by
      ext q
      rw [Finset.mem_filter, hmemQ, Set.Finite.mem_toFinset, hseg]
      exact ⟨fun ⟨⟨hc, _⟩, he⟩ => ⟨he, hc⟩, fun ⟨he, hc⟩ => ⟨⟨hc, Or.inl (g.onV_of_mem_vEdge he)⟩, he⟩⟩
    rw [hcard]
    simp only [hγ]
    rw [← hup, hw]
    generalize extZ O P G (g.vtx s) = a
    generalize ((hfin.toFinset.card : ℕ) : ZMod 2) = b
    revert a b
    decide
  have hHcount : ∀ s, cH χ s * ((Q.filter (· ∈ g.hEdge s)).card : ZMod 2) = cH χ s * (γ (s + (1, 0)) + γ s) := by
    intro s
    rcases zmod_two_eq_zero_or_one (cH χ s) with h0 | h1
    · rw [h0, zero_mul, zero_mul]
    rw [h1, one_mul, one_mul]
    have hup : g.vtx s + (g.ε : ℂ) = g.vtx (s + (1, 0)) := by
      rw [← g.vtx_right]
      congr 1
      ext <;> simp
    have hseg : segment ℝ (g.vtx s) (g.vtx s + (g.ε : ℂ)) = g.hEdge s := by
      rw [Grid.hEdge, g.vtx_right]
    have hfin : (segment ℝ (g.vtx s) (g.vtx s + (g.ε : ℂ)) ∩ P.carrier).Finite :=
      hgen.finite.subset fun z hz => ⟨hz.2, Or.inr (g.onH_of_mem_hEdge (hseg ▸ hz.1))⟩
    have hw := Jumps.edge_walk P hJ hO hX hX' (v := g.vtx s) (w := (g.ε : ℂ))
      (Complex.ofReal_ne_zero.2 hε.ne') (hseg ▸ hH s h1) (hgen.vtx s)
      (by rw [← g.vtx_right s]; exact hgen.vtx _) hfin
      (fun q hq m => hgen.ne_corner (Or.inr (g.onH_of_mem_hEdge (hseg ▸ hq.1))) m)
      (fun q hq k hk => by
        have him := hgen.im_dir_ne_zero hk (g.onH_of_mem_hEdge (hseg ▸ hq.1))
        simp only [Polygon.Jordan.cross, Complex.ofReal_re, Complex.ofReal_im]
        simpa using mul_ne_zero him hε.ne')
    have hcard : (Q.filter (· ∈ g.hEdge s)) = hfin.toFinset := by
      ext q
      rw [Finset.mem_filter, hmemQ, Set.Finite.mem_toFinset, hseg]
      exact ⟨fun ⟨⟨hc, _⟩, he⟩ => ⟨he, hc⟩, fun ⟨he, hc⟩ => ⟨⟨hc, Or.inr (g.onH_of_mem_hEdge he)⟩, he⟩⟩
    rw [hcard]
    simp only [hγ]
    rw [← hup, hw]
    generalize extZ O P G (g.vtx s) = a
    generalize ((hfin.toFinset.card : ℕ) : ZMod 2) = b
    revert a b
    decide
  -- the crossings grouped by the sides of the grid
  have hII : ∑ q ∈ Q, flipAmt g χ q =
      ∑ᶠ s, (cV χ s * ((Q.filter (· ∈ g.vEdge s)).card : ZMod 2) +
        cH χ s * ((Q.filter (· ∈ g.hEdge s)).card : ZMod 2)) := by
    have hterm : ∀ s, cV χ s * ((Q.filter (· ∈ g.vEdge s)).card : ZMod 2) +
        cH χ s * ((Q.filter (· ∈ g.hEdge s)).card : ZMod 2) =
        ∑ q ∈ Q, ((if q ∈ g.vEdge s then cV χ s else 0) + (if q ∈ g.hEdge s then cH χ s else 0)) := by
      intro s
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_comm (cV χ s), mul_comm (cH χ s)]
    have hone : ∀ q ∈ Q, ∀ s, s ≠ g.idx q → q ∉ g.vEdge s ∧ q ∉ g.hEdge s := by
      intro q hq s hs
      obtain ⟨hqc, -⟩ := (hmemQ q).1 hq
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hv := g.onV_of_mem_vEdge h
        exact hs ((g.mem_vEdge_iff_of_onV hv fun hh => hgen.not_onV_and_onH hqc hv hh).1 h)
      · have hh := g.onH_of_mem_hEdge h
        exact hs ((g.mem_hEdge_iff_of_onH hh fun hv => hgen.not_onV_and_onH hqc hv hh).1 h)
    rw [finsum_congr hterm, ← sum_finsum_comm]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [finsum_eq_single _ (g.idx q) fun s hs => by
        rw [ite_eq_right (hone q hq s hs).1, ite_eq_right (hone q hq s hs).2, add_zero]]
      obtain ⟨hqc, hl⟩ := (hmemQ q).1 hq
      by_cases hv : g.OnV q
      · have hh : ¬ g.OnH q := fun hh => hgen.not_onV_and_onH hqc hv hh
        rw [ite_eq_left ((g.mem_vEdge_iff_of_onV hv hh).2 rfl), ite_eq_right fun h => hh (g.onH_of_mem_hEdge h), add_zero]
        simp [flipAmt, hv]
      · have hh : g.OnH q := hl.resolve_left hv
        rw [ite_eq_right fun h => hv (g.onV_of_mem_vEdge h), ite_eq_left ((g.mem_hEdge_iff_of_onH hh hv).2 rfl), zero_add]
        simp [flipAmt, hv]
    · intro q hq
      refine (Set.finite_singleton (g.idx q)).subset fun s hs => ?_
      by_contra hs'
      apply hs
      simp only
      rw [ite_eq_right (hone q hq s hs').1, ite_eq_right (hone q hq s hs').2, add_zero]
  rw [hII, finsum_congr fun s => by rw [hVcount s, hHcount s], finsum_boundary χ γ hχfin] at hI
  exact absurd hI (by decide)

end PolygonalArc.Theta
