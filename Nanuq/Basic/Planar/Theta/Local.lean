module

public import Nanuq.Basic.Planar.Jordan

/-!
# An arc about its inner points

Facts on a polygonal arc `γ` used for Diestel's Lemmas 4.1.2 and 4.1.3 (`Nanuq/Basic/Planar/Theta.lean`): its
interior `γ̊` is connected and is the image of `(0, 1)` under a parametrization of the arc, so both ends are in its
closure; about an inner point `q`, the arc is the union of two segments `[q, a]` and `[q, b]` meeting only in `q`
(the two segments at a corner, or the two halves of a segment), so that in a small disc about `q` the points off the
arc form two connected sectors, each with the arc in its closure (`Polygon.Jordan.exists_two_sectors`).

## Main results

* `PolygonalArc.Theta.isPreconnected_inner`, `PolygonalArc.Theta.inner_nonempty`: `γ̊` is connected and not empty.
* `PolygonalArc.Theta.start_mem_closure_inner`, `PolygonalArc.Theta.finish_mem_closure_inner`: the ends are in the
  closure of `γ̊`.
* `PolygonalArc.Theta.exists_local`: the local picture about an inner point.
* `PolygonalArc.Theta.exists_sectors`: the two sectors about an inner point.
* `PolygonalArc.Theta.eventually_mem_seg`: near a point of a segment of the arc that is not a corner, the arc is that
  segment.
-/

@[expose] public section

open Set Filter Topology Metric

namespace PolygonalArc.Theta

variable (γ : PolygonalArc)

/-- The carrier of an arc is its interior and its two ends. -/
theorem carrier_eq_inner_union : γ.carrier = γ.inner ∪ {γ.start, γ.finish} := by
  rw [inner, sdiff_union_self]
  refine (union_eq_left.2 ?_).symm
  rintro z (rfl | rfl)
  exacts [γ.start_mem_carrier, γ.finish_mem_carrier]

theorem inner_subset_carrier : γ.inner ⊆ γ.carrier := sdiff_subset

theorem isClosed_carrier : IsClosed γ.carrier := γ.isCompact_carrier.isClosed

/-- The interior of an arc is the image of `(0, 1)` under a continuous map sending `0` to the start and `1` to the
finish: a homeomorphism of `[0, 1]` onto the arc (`PolygonalArc.isPolygonalArc`), extended to `ℝ` by projection. -/
theorem exists_param : ∃ f : ℝ → ℂ, Continuous f ∧ f 0 = γ.start ∧ f 1 = γ.finish ∧ γ.inner = f '' Ioo 0 1 := by
  obtain ⟨-, h, h0, h1⟩ := γ.isPolygonalArc
  refine ⟨fun t => (h (projIcc 0 1 zero_le_one t) : ℂ), continuous_subtypeVal.comp
    (h.continuous.comp continuous_projIcc), ?_, ?_, ?_⟩
  · simpa [projIcc] using h0
  · simpa [projIcc] using h1
  ext z
  constructor
  · rintro ⟨hz, hne⟩
    obtain ⟨t, ht⟩ := h.surjective ⟨z, hz⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hne (Or.inl (by rw [← h0, ht]))
    have ht1 : t ≠ 1 := by
      rintro rfl
      exact hne (Or.inr (by rw [← h1, ht]; rfl))
    refine ⟨t, ⟨lt_of_le_of_ne t.2.1 fun e => ht0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => ht1 (Subtype.ext e)⟩, ?_⟩
    simp only [projIcc_val, ht]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(h _).2, ?_⟩
    have hp : projIcc 0 1 zero_le_one t = ⟨t, ht0.le, ht1.le⟩ := projIcc_of_mem _ ⟨ht0.le, ht1.le⟩
    rintro (e | e) <;> simp only [hp] at e
    · rw [← h0] at e
      have := congrArg Subtype.val (h.injective (Subtype.ext e))
      exact ht0.ne' this
    · rw [← h1] at e
      have := congrArg Subtype.val (h.injective (Subtype.ext e))
      exact ht1.ne this

/-- The interior of an arc is connected. -/
theorem isPreconnected_inner : IsPreconnected γ.inner := by
  obtain ⟨f, hf, -, -, he⟩ := exists_param γ
  rw [he]
  exact isPreconnected_Ioo.image f hf.continuousOn

/-- The interior of an arc is not empty. -/
theorem inner_nonempty : γ.inner.Nonempty := by
  obtain ⟨f, -, -, -, he⟩ := exists_param γ
  rw [he]
  exact (nonempty_Ioo.2 zero_lt_one).image f

/-- The start of an arc is in the closure of its interior. -/
theorem start_mem_closure_inner : γ.start ∈ closure γ.inner := by
  obtain ⟨f, hf, h0, -, he⟩ := exists_param γ
  rw [he, ← h0]
  have h : f 0 ∈ f '' closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact mem_image_of_mem f (left_mem_Icc.2 zero_le_one)
  exact hf.continuousOn.image_closure h

/-- The finish of an arc is in the closure of its interior. -/
theorem finish_mem_closure_inner : γ.finish ∈ closure γ.inner := by
  obtain ⟨f, hf, -, h1, he⟩ := exists_param γ
  rw [he, ← h1]
  have h : f 1 ∈ f '' closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact mem_image_of_mem f (right_mem_Icc.2 zero_le_one)
  exact hf.continuousOn.image_closure h

/-- Two segments of an arc that both contain the corner `corner m` are the two segments at it. -/
private theorem eq_of_corner_mem_seg {m : Fin (γ.n + 1)} {k l : Fin γ.n} (hkl : k ≠ l)
    (hk : γ.corner m ∈ γ.seg k) (hl : γ.corner m ∈ γ.seg l) : m = k.castSucc ∨ m = k.succ := by
  have := γ.inter_subset k l hkl ⟨hk, hl⟩
  rcases this with h | h
  · exact Or.inl (γ.injective h)
  · exact Or.inr (γ.injective h)

/-- Near a point of the segment `seg i` of an arc that is not a corner, the arc is that segment: the other segments
do not contain the point (two segments meet only in corners) and are closed. -/
theorem eventually_mem_seg {q : ℂ} {i : Fin γ.n} (hq : q ∈ γ.seg i) (hc : ∀ j, q ≠ γ.corner j) :
    ∀ᶠ z in 𝓝 q, z ∈ γ.carrier → z ∈ γ.seg i := by
  have hB : IsClosed (⋃ j ∈ ({i}ᶜ : Set (Fin γ.n)), γ.seg j) :=
    (Set.toFinite _).isCompact_biUnion (fun j _ => Polygon.Jordan.isCompact_segment _ _) |>.isClosed
  have hqB : q ∉ ⋃ j ∈ ({i}ᶜ : Set (Fin γ.n)), γ.seg j := by
    simp only [mem_iUnion, not_exists]
    intro j hj hqj
    rcases γ.inter_subset i j (Ne.symm hj) ⟨hq, hqj⟩ with h | h
    · exact hc _ h
    · exact hc _ h
  filter_upwards [hB.isOpen_compl.mem_nhds hqB] with z hz hzc
  obtain ⟨j, hj⟩ := mem_iUnion.1 hzc
  by_contra hzi
  have hji : j ≠ i := fun h => hzi (h ▸ hj)
  exact hz (mem_iUnion₂.2 ⟨j, hji, hj⟩)

/-- **The local picture.** About each of its inner points `q`, an arc is the union of two segments `[q, a]` and
`[q, b]` meeting only in `q`: the two segments at a corner, or the two halves of a segment. -/
theorem exists_local {q : ℂ} (hq : q ∈ γ.inner) :
    ∃ a b : ℂ, a ≠ q ∧ b ≠ q ∧ segment ℝ q a ∩ segment ℝ q b ⊆ {q} ∧
      segment ℝ q a ∪ segment ℝ q b ⊆ γ.carrier ∧
      ∀ᶠ z in 𝓝 q, z ∈ γ.carrier → z ∈ segment ℝ q a ∪ segment ℝ q b := by
  obtain ⟨hqc, hqe⟩ := hq
  have hqs : q ≠ γ.start := fun h => hqe (Or.inl h)
  have hqf : q ≠ γ.finish := fun h => hqe (Or.inr h)
  have hsub : ∀ k : Fin γ.n, γ.seg k ⊆ γ.carrier := fun k => subset_iUnion (fun k => γ.seg k) k
  by_cases hcor : ∃ m, q = γ.corner m
  · obtain ⟨m, rfl⟩ := hcor
    have hm0 : (m : ℕ) ≠ 0 := fun h => hqs (congrArg γ.corner (Fin.ext h))
    have hmn : (m : ℕ) ≠ γ.n := fun h => hqf (congrArg γ.corner (Fin.ext (by simp [h])))
    have hmlt : (m : ℕ) < γ.n := lt_of_le_of_ne (Nat.lt_succ_iff.1 m.2) hmn
    set i : Fin γ.n := ⟨m - 1, by omega⟩ with hi
    set j : Fin γ.n := ⟨m, hmlt⟩ with hj
    have hisucc : i.succ = m := Fin.ext (by simp [hi]; omega)
    have hjcs : j.castSucc = m := Fin.ext (by simp [hj])
    have hij : i ≠ j := fun h => by
      have := congrArg Fin.val h
      simp [hi, hj] at this
      omega
    have hsi : segment ℝ (γ.corner m) (γ.corner i.castSucc) = γ.seg i := by
      rw [seg, segment_symm, hisucc]
    have hsj : segment ℝ (γ.corner m) (γ.corner j.succ) = γ.seg j := by rw [seg, hjcs]
    refine ⟨γ.corner i.castSucc, γ.corner j.succ, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => (Fin.castSucc_lt_succ (i := i)).ne (γ.injective (h.trans (congrArg γ.corner hisucc.symm)))
    · exact fun h => (Fin.castSucc_lt_succ (i := j)).ne' (γ.injective ((congrArg γ.corner hjcs).trans h.symm)).symm
    · rw [hsi, hsj]
      rintro z ⟨hzi, hzj⟩
      rcases γ.inter_subset i j hij ⟨hzi, hzj⟩ with h | h
      · exfalso
        rw [h] at hzj
        rcases γ.inter_subset j i (Ne.symm hij) ⟨hzj, left_mem_segment ℝ _ _⟩ with h' | h'
        · have := congrArg Fin.val (γ.injective h')
          simp [hi, hj] at this
          omega
        · have := congrArg Fin.val (γ.injective h')
          simp [hi, hj] at this
      · rw [mem_singleton_iff.1 h, hisucc]
        exact mem_singleton _
    · rw [hsi, hsj]
      exact union_subset (hsub i) (hsub j)
    · rw [hsi, hsj]
      have hB : IsClosed (⋃ k ∈ ({i, j}ᶜ : Set (Fin γ.n)), γ.seg k) :=
        (Set.toFinite _).isCompact_biUnion (fun k _ => Polygon.Jordan.isCompact_segment _ _) |>.isClosed
      have hqB : γ.corner m ∉ ⋃ k ∈ ({i, j}ᶜ : Set (Fin γ.n)), γ.seg k := by
        simp only [mem_iUnion, not_exists]
        intro k hk hqk
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hk
        rcases eq_of_corner_mem_seg γ hk.2 hqk (by rw [← hjcs]; exact left_mem_segment ℝ _ _) with h | h
        · exact hk.2 (Fin.castSucc_injective _ (h.symm.trans hjcs.symm))
        · exact hk.1 (Fin.succ_injective _ (h.symm.trans hisucc.symm))
      filter_upwards [hB.isOpen_compl.mem_nhds hqB] with z hz hzc
      obtain ⟨k, hk⟩ := mem_iUnion.1 hzc
      by_contra hzk
      simp only [mem_union, not_or] at hzk
      have hki : k ≠ i := fun h => hzk.1 (h ▸ hk)
      have hkj : k ≠ j := fun h => hzk.2 (h ▸ hk)
      exact hz (mem_iUnion₂.2 ⟨k, by simp [hki, hkj], hk⟩)
  · push Not at hcor
    obtain ⟨i, hi⟩ := mem_iUnion.1 hqc
    refine ⟨γ.corner i.castSucc, γ.corner i.succ, (hcor _).symm, (hcor _).symm,
      Polygon.Jordan.segment_inter_segment_subset hi (hcor _).symm, ?_, ?_⟩
    · exact union_subset ((convex_segment _ _).segment_subset hi (left_mem_segment ℝ _ _) |>.trans (hsub i))
        ((convex_segment _ _).segment_subset hi (right_mem_segment ℝ _ _) |>.trans (hsub i))
    · filter_upwards [eventually_mem_seg γ hi hcor] with z hz hzc
      exact Polygon.Jordan.segment_subset_union hi (hcor _).symm (hcor _).symm (hz hzc)

/-- **The two sectors.** About an inner point `q` of an arc, every neighbourhood of `q` contains a disc in which the
points off the arc form two connected sets, each with all the points of the arc in the disc in its closure. -/
theorem exists_sectors {q : ℂ} (hq : q ∈ γ.inner) {U : Set ℂ} (hU : U ∈ 𝓝 q) :
    ∃ r > 0, ball q r ⊆ U ∧ ∃ S₁ S₂ : Set ℂ, IsPreconnected S₁ ∧ IsPreconnected S₂ ∧
      S₁ ∪ S₂ = ball q r \ γ.carrier ∧ ball q r ∩ γ.carrier ⊆ closure S₁ ∩ closure S₂ := by
  obtain ⟨a, b, ha, hb, hab, hsub, hev⟩ := exists_local γ hq
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hev)
  set r := min ρ (min ‖a - q‖ ‖b - q‖) with hr
  have hr0 : 0 < r := lt_min hρ (lt_min (norm_pos_iff.2 (sub_ne_zero.2 ha)) (norm_pos_iff.2 (sub_ne_zero.2 hb)))
  have hball : ball q r ⊆ ball q ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨S₁, S₂, h₁, h₂, hS, hcl⟩ := Polygon.Jordan.exists_two_sectors ha hb hab hr0
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  have heq : ball q r ∩ γ.carrier = ball q r ∩ (segment ℝ q a ∪ segment ℝ q b) := by
    ext z
    refine ⟨fun ⟨hz, hzc⟩ => ⟨hz, (hρU (hball hz)).2 hzc⟩, fun ⟨hz, hzs⟩ => ⟨hz, hsub hzs⟩⟩
  refine ⟨r, hr0, fun z hz => (hρU (hball hz)).1, S₁, S₂, h₁, h₂, ?_, heq ▸ hcl⟩
  rw [hS]
  ext z
  simp only [Set.mem_sdiff]
  constructor
  · rintro ⟨hz, hzs⟩
    refine ⟨hz, fun hzc => hzs ?_⟩
    have : z ∈ ball q r ∩ (segment ℝ q a ∪ segment ℝ q b) := heq ▸ (⟨hz, hzc⟩ : z ∈ ball q r ∩ γ.carrier)
    exact this.2
  · rintro ⟨hz, hzc⟩
    exact ⟨hz, fun hzs => hzc (hsub hzs)⟩

/-- Points off an arc come arbitrarily close to each inner point of it. -/
theorem frequently_notMem_carrier {q : ℂ} (hq : q ∈ γ.inner) : ∃ᶠ z in 𝓝 q, z ∉ γ.carrier := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨r, hr, hrU, S₁, S₂, -, -, hS, hcl⟩ := exists_sectors γ hq hU
  have hq1 : q ∈ closure S₁ := (hcl ⟨mem_ball_self hr, inner_subset_carrier γ hq⟩).1
  obtain ⟨z, hz⟩ := (_root_.mem_closure_iff.1 hq1) (ball q r) isOpen_ball (mem_ball_self hr)
  have hz' : z ∈ ball q r \ γ.carrier := hS ▸ (Or.inl hz.2 : z ∈ S₁ ∪ S₂)
  exact ⟨z, hrU hz'.1, hz'.2⟩

end PolygonalArc.Theta
