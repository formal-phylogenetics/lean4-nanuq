module

public import Nanuq.Basic.Planar.Arc.Chain
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The parametrization of a polygonal chain

The chain with corners `c 0, …, c k` is run at unit speed in the parameter: `plMap c k t` is the point at time `t` of
the segment `[c i, c (i + 1)]` that is run during `[i, i + 1]`, a sum of continuous functions of `t`. On a simple chain
it is injective on `[0, k]`, and on a simple closed chain injective on `[0, k)` with `plMap c k k = plMap c k 0`; so
the union of the segments is homeomorphic to `[0, 1]` in the first case and to the circle in the second.

## Main results

* `PolygonalChain.IsSimple.exists_homeomorph`: a simple chain is homeomorphic to `[0, 1]`, by a homeomorphism that
  sends `0` and `1` to its ends.
* `PolygonalChain.IsSimpleCycle.nonempty_homeomorph`: a simple closed chain is homeomorphic to the circle.
-/

@[expose] public noncomputable section

open Set

namespace PolygonalChain

variable {c : ℕ → ℂ} {k : ℕ}

/-- The parametrization of the chain with corners `c 0, …, c k`: at time `t ∈ [i, i + 1]` it is at
`c i + (t - i) • (c (i + 1) - c i)`. -/
def plMap (c : ℕ → ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  c 0 + ∑ i ∈ Finset.range k, (projIcc (0 : ℝ) 1 zero_le_one (t - i) : ℝ) • (c (i + 1) - c i)

/-- The parametrization is continuous: each term is a clamped affine function of `t` times a
vector. -/
theorem continuous_plMap (c : ℕ → ℂ) (k : ℕ) : Continuous (plMap c k) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ =>
    (continuous_subtypeVal.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))).smul
      continuous_const)

/-- On `[i, i + 1]` the parametrization runs along the segment `[c i, c (i + 1)]`: the earlier terms sum
to `c i - c 0` and the later ones vanish. -/
private theorem plMap_eq {i : ℕ} (hi : i < k) {t : ℝ} (ht : t ∈ Icc (i : ℝ) (i + 1)) :
    plMap c k t = c i + (t - i) • (c (i + 1) - c i) := by
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun l => (projIcc (0 : ℝ) 1 zero_le_one (t - l) : ℝ) • (c (l + 1) - c l)) (Nat.succ_le_of_lt hi)
  rw [plMap, ← hsplit, Finset.sum_range_succ]
  have h1 : ∑ l ∈ Finset.range i, (projIcc (0 : ℝ) 1 zero_le_one (t - l) : ℝ) • (c (l + 1) - c l) =
      c i - c 0 := by
    rw [← Finset.sum_range_sub (fun l => c l)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl : (l : ℝ) + 1 ≤ i := by exact_mod_cast Finset.mem_range.1 hl
    rw [projIcc_of_right_le _ (by linarith [ht.1])]
    simp
  have h2 : ∑ l ∈ Finset.Ico (i + 1) k, (projIcc (0 : ℝ) 1 zero_le_one (t - l) : ℝ) • (c (l + 1) - c l) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl : (i : ℝ) + 1 ≤ l := by exact_mod_cast (Finset.mem_Ico.1 hl).1
    rw [projIcc_of_le_left _ (by linarith [ht.2])]
    simp
  rw [h1, h2, projIcc_of_mem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simp only [add_zero]
  abel

/-- At the integer time `j ≤ k` the parametrization is at the corner `c j`. -/
private theorem plMap_natCast {j : ℕ} (hj : j ≤ k) : plMap c k j = c j := by
  rcases hj.lt_or_eq with hj | rfl
  · rw [plMap_eq hj ⟨le_rfl, by linarith⟩]
    simp
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp [plMap]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [plMap_eq (Nat.lt_succ_self i) ⟨by push_cast; linarith, by push_cast; linarith⟩]
      push_cast
      simp

/-- At time `0` the parametrization is at the first corner. -/
private theorem plMap_zero : plMap c k 0 = c 0 := by
  simpa using plMap_natCast (c := c) (Nat.zero_le k)

/-- The image of `[i, i + 1]` is the `i`-th segment. -/
private theorem image_plMap_Icc {i : ℕ} (hi : i < k) : plMap c k '' Icc (i : ℝ) (i + 1) = seg c i := by
  rw [seg, segment_eq_image']
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - i, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (plMap_eq hi ht).symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨θ + i, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    rw [plMap_eq hi ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
    simp

/-- A time of `[0, k]` is in some `[i, i + 1]`, `i < k`. -/
private theorem exists_mem_Icc (hk : 0 < k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) k) : ∃ i < k, t ∈ Icc (i : ℝ) (i + 1) := by
  by_cases h : ⌊t⌋₊ < k
  · exact ⟨⌊t⌋₊, h, Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
  · refine ⟨k - 1, by omega, ?_⟩
    have h1 : (k : ℝ) ≤ t := (Nat.cast_le.2 (Nat.not_lt.1 h)).trans (Nat.floor_le ht.1)
    have h2 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [h2]
    exact ⟨by linarith, by linarith [ht.2]⟩

/-- The image of `[0, k]` is the chain. -/
theorem image_plMap (hk : 0 < k) : plMap c k '' Icc (0 : ℝ) k = points c k := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, hi, hti⟩ := exists_mem_Icc hk ht
    exact seg_subset_points hi (image_plMap_Icc hi ▸ mem_image_of_mem _ hti)
  · intro hx
    obtain ⟨i, hi, hx⟩ := mem_points.1 hx
    rw [← image_plMap_Icc hi] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    exact ⟨t, ⟨(Nat.cast_nonneg i).trans ht.1, ht.2.trans hi'⟩, rfl⟩

/-- On a nondegenerate segment, the parametrization is at its first end only at the time `i`. -/
private theorem eq_of_plMap_eq_left {i : ℕ} (hi : i < k) {t : ℝ} (ht : t ∈ Icc (i : ℝ) (i + 1))
    (hne : c i ≠ c (i + 1)) (h : plMap c k t = c i) : t = i := by
  rw [plMap_eq hi ht, add_eq_left, smul_eq_zero] at h
  rcases h with h | h
  · linarith
  · exact absurd (sub_eq_zero.1 h).symm hne

/-- On a nondegenerate segment, the parametrization is at its second end only at the time
`i + 1`. -/
private theorem eq_of_plMap_eq_right {i : ℕ} (hi : i < k) {t : ℝ} (ht : t ∈ Icc (i : ℝ) (i + 1))
    (hne : c i ≠ c (i + 1)) (h : plMap c k t = c (i + 1)) : t = i + 1 := by
  rw [plMap_eq hi ht] at h
  have h' : (t - i) • (c (i + 1) - c i) = (1 : ℝ) • (c (i + 1) - c i) := by
    rw [one_smul]; exact eq_sub_of_add_eq' h
  have := smul_left_injective ℝ (sub_ne_zero.2 hne.symm) h'
  linarith

/-- Two times of `[0, k]` with the same point are equal, or are corners `a`, `b` with `c a = c b`. -/
private theorem plMap_eq_plMap (hinter : ∀ i < k, ∀ j < k, i ≠ j → seg c i ∩ seg c j ⊆ {c i, c (i + 1)})
    (hne : ∀ i < k, c i ≠ c (i + 1)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) k) (ht : t ∈ Icc (0 : ℝ) k)
    (h : plMap c k s = plMap c k t) :
    s = t ∨ ∃ a ≤ k, ∃ b ≤ k, s = a ∧ t = b ∧ c a = c b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · left
    simp only [CharP.cast_eq_zero, Icc_self, mem_singleton_iff] at hs ht
    rw [hs, ht]
  obtain ⟨i, hi, hsi⟩ := exists_mem_Icc hk hs
  obtain ⟨j, hj, htj⟩ := exists_mem_Icc hk ht
  by_cases hij : i = j
  · subst hij
    left
    rw [plMap_eq hi hsi, plMap_eq hi htj, add_right_inj] at h
    have := smul_left_injective ℝ (sub_ne_zero.2 (hne i hi).symm) h
    simpa using this
  right
  have hxs : plMap c k s ∈ seg c i := image_plMap_Icc hi ▸ mem_image_of_mem _ hsi
  have hxt : plMap c k s ∈ seg c j := h ▸ image_plMap_Icc hj ▸ mem_image_of_mem _ htj
  have key : ∀ (i : ℕ) (hi : i < k) (s : ℝ), s ∈ Icc (i : ℝ) (i + 1) → plMap c k s ∈ ({c i, c (i + 1)} : Set ℂ) →
      ∃ a ≤ k, s = a ∧ plMap c k s = c a := fun i hi s hs hmem => by
    rcases hmem with hmem | hmem
    · exact ⟨i, hi.le, eq_of_plMap_eq_left hi hs (hne i hi) hmem, hmem⟩
    · refine ⟨i + 1, hi, ?_, hmem⟩
      push_cast
      exact eq_of_plMap_eq_right hi hs (hne i hi) hmem
  obtain ⟨a, ha, hsa, hxa⟩ := key i hi s hsi (hinter i hi j hj hij ⟨hxs, hxt⟩)
  obtain ⟨b, hb, htb, hxb⟩ := key j hj t htj (h ▸ hinter j hj i hi (Ne.symm hij) ⟨hxt, hxs⟩)
  exact ⟨a, ha, b, hb, hsa, htb, hxa.symm.trans (h.trans hxb)⟩

/-- The parametrization of a simple chain is injective on `[0, k]`. -/
private theorem IsSimple.injOn_plMap (h : IsSimple c k) : InjOn (plMap c k) (Icc (0 : ℝ) k) := by
  intro s hs t ht hst
  rcases plMap_eq_plMap (fun i hi j hj hij => h.inter_subset i hi j hj hij)
    (fun i hi hc => by have := h.injOn (mem_Iic.2 hi.le) (mem_Iic.2 hi) hc; omega) hs ht hst with
    h' | ⟨a, ha, b, hb, rfl, rfl, hab⟩
  · exact h'
  · rw [h.injOn (mem_Iic.2 ha) (mem_Iic.2 hb) hab]

/-- The parametrization of a simple closed chain is injective on `[0, k)`. -/
private theorem IsSimpleCycle.injOn_plMap (h : IsSimpleCycle c k) : InjOn (plMap c k) (Ico (0 : ℝ) k) := by
  have hne : ∀ i < k, c i ≠ c (i + 1) := fun i hi hc => by
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with hi' | hi'
    · have := h.injOn (mem_Iio.2 hi) (mem_Iio.2 hi') hc; omega
    · rw [show i + 1 = k from hi', h.last_eq] at hc
      have := h.injOn (mem_Iio.2 hi) (mem_Iio.2 (by have := h.three_le; omega)) hc
      have := h.three_le
      omega
  intro s hs t ht hst
  rcases plMap_eq_plMap (fun i hi j hj hij => h.inter_subset i hi j hj hij) hne (Ico_subset_Icc_self hs)
    (Ico_subset_Icc_self ht) hst with h' | ⟨a, ha, b, hb, rfl, rfl, hab⟩
  · exact h'
  · have ha' : a < k := by exact_mod_cast hs.2
    have hb' : b < k := by exact_mod_cast ht.2
    rw [h.injOn (mem_Iio.2 ha') (mem_Iio.2 hb') hab]

/-- A simple chain with a segment at least is homeomorphic to `[0, 1]`, by a homeomorphism sending `0` and `1` to its
ends: `t ↦ plMap c k (k * t)` is continuous and injective from a compact space to a Hausdorff one. -/
theorem IsSimple.exists_homeomorph (h : IsSimple c k) (hk : 0 < k) :
    ∃ e : unitInterval ≃ₜ points c k, (e 0 : ℂ) = c 0 ∧ (e 1 : ℂ) = c k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hmem : ∀ t : unitInterval, (k : ℝ) * t ∈ Icc (0 : ℝ) k := fun t =>
    ⟨mul_nonneg hk'.le t.2.1, mul_le_of_le_one_right hk'.le t.2.2⟩
  let F : unitInterval → points c k := fun t =>
    ⟨plMap c k (k * t), image_plMap hk ▸ mem_image_of_mem _ (hmem t)⟩
  have hF : Continuous F :=
    ((continuous_plMap c k).comp (continuous_const.mul continuous_subtypeVal)).subtype_mk _
  have hinj : Function.Injective F := fun s t hst => by
    have := h.injOn_plMap (hmem s) (hmem t) (congrArg Subtype.val hst)
    exact Subtype.ext (mul_left_cancel₀ hk'.ne' this)
  have hsurj : Function.Surjective F := fun x => by
    have hx : (x : ℂ) ∈ plMap c k '' Icc (0 : ℝ) k := by rw [image_plMap hk]; exact x.2
    obtain ⟨u, hu, hux⟩ := hx
    refine ⟨⟨u / k, div_nonneg hu.1 hk'.le, (div_le_one hk').2 hu.2⟩, Subtype.ext ?_⟩
    simp only [F]
    rw [mul_div_cancel₀ _ hk'.ne', hux]
  refine ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩), ?_, ?_⟩
  · change plMap c k (k * ((0 : unitInterval) : ℝ)) = c 0
    simp [plMap_zero]
  · change plMap c k (k * ((1 : unitInterval) : ℝ)) = c k
    simp [plMap_natCast (le_refl k)]

/-- A simple closed chain is homeomorphic to the circle: `t ↦ plMap c k (k * t)` takes the same value at `0` and `1`
and is injective on `[0, 1)`, so it factors through a continuous bijection from `ℝ / ℤ`. -/
theorem IsSimpleCycle.nonempty_homeomorph (h : IsSimpleCycle c k) : Nonempty (Circle ≃ₜ points c k) := by
  have hk : 0 < k := by have := h.three_le; omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set f : ℝ → ℂ := fun t => plMap c k (k * t) with hfdef
  have hf : Continuous f := (continuous_plMap c k).comp (continuous_const.mul continuous_id)
  have hf01 : f 0 = f (0 + 1) := by
    simp only [hfdef, mul_zero, zero_add, mul_one, plMap_zero, plMap_natCast (le_refl k), h.last_eq]
  let L := AddCircle.liftIco (1 : ℝ) 0 f
  have hLapp : ∀ t ∈ Ico (0 : ℝ) (0 + 1), L t = f t := fun t ht => AddCircle.liftIco_coe_apply ht
  have hL : Continuous L := AddCircle.liftIco_continuous hf01 hf.continuousOn
  have hIco : ∀ t ∈ Ico (0 : ℝ) (0 + 1), (k : ℝ) * t ∈ Ico (0 : ℝ) k := fun t ht => by
    rw [zero_add] at ht
    exact ⟨mul_nonneg hk'.le ht.1, by nlinarith [ht.2]⟩
  have hLmem : ∀ x : AddCircle (1 : ℝ), L x ∈ points c k := fun x => by
    rw [← AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x)]
    rw [hLapp _ (AddCircle.equivIco 1 0 x).2, ← image_plMap hk]
    exact mem_image_of_mem _ (Ico_subset_Icc_self (hIco _ (AddCircle.equivIco 1 0 x).2))
  let G : AddCircle (1 : ℝ) → points c k := fun x => ⟨L x, hLmem x⟩
  have hG : Continuous G := hL.subtype_mk _
  have hinj : Function.Injective G := fun x y hxy => by
    rw [← AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x),
      ← AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := y)]
    have hx := (AddCircle.equivIco 1 0 x).2
    have hy := (AddCircle.equivIco 1 0 y).2
    have hxy' := congrArg Subtype.val hxy
    simp only [G] at hxy'
    rw [← AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x),
      ← AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := y), hLapp _ hx,
      hLapp _ hy] at hxy'
    have := h.injOn_plMap (hIco _ hx) (hIco _ hy) hxy'
    rw [mul_left_cancel₀ hk'.ne' this]
  have hsurj : Function.Surjective G := fun z => by
    have hz : (z : ℂ) ∈ plMap c k '' Icc (0 : ℝ) k := by rw [image_plMap hk]; exact z.2
    obtain ⟨u, hu, huz⟩ := hz
    rcases hu.2.lt_or_eq with hu2 | hu2
    · have hmem : u / k ∈ Ico (0 : ℝ) (0 + 1) :=
        ⟨div_nonneg hu.1 hk'.le, by rw [zero_add]; exact (div_lt_one hk').2 hu2⟩
      refine ⟨(u / k : ℝ), Subtype.ext ?_⟩
      simp only [G]
      rw [hLapp _ hmem, hfdef]
      simp only
      rw [mul_div_cancel₀ _ hk'.ne', huz]
    · have hmem : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
      refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), Subtype.ext ?_⟩
      simp only [G]
      rw [hLapp _ hmem, ← huz, hu2, plMap_natCast (le_refl k), hfdef]
      simp only [mul_zero, plMap_zero, h.last_eq]
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact ⟨(AddCircle.homeomorphCircle one_ne_zero).symm.trans
    (hG.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hinj, hsurj⟩))⟩

end PolygonalChain
