module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Counting flips along a segment

A function with values in `ZMod 2`, locally constant along an interval except at finitely many points, where it
changes by given amounts: its values at the two ends differ by the sum of the changes. This is the parity count of
the proof of Diestel's Lemma 4.1.3 (`Nanuq/Basic/Planar/Theta/Parity.lean`), applied along the segments of an arc
crossing a grid and along the sides of the grid crossing the arc.

## Main results

* `PolygonalArc.Theta.walk`: along an interval of `ℝ`.
* `PolygonalArc.Theta.walk_segment`: along a segment of `ℂ`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace PolygonalArc.Theta

/-- A function into `ZMod 2` that is locally constant on `[α, β]` takes the same value at `α` and `β`. -/
theorem eq_of_locallyConstant {g : ℝ → ZMod 2} {α β : ℝ} (hαβ : α ≤ β)
    (hg : ∀ x ∈ Icc α β, ∃ η > 0, ∀ s ∈ Icc α β, |s - x| < η → g s = g x) : g β = g α := by
  set b : ℝ → Bool := fun x => decide (g x = g α)
  have hb : ContinuousOn b (Icc α β) := by
    intro x hx
    obtain ⟨η, hη, h⟩ := hg x hx
    refine (tendsto_pure.2 ?_).mono_right (pure_le_nhds _)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨η, hη, fun s hs hsI => ?_⟩
    simp only [b, h s hsI (by rwa [← Real.dist_eq])]
  have := isPreconnected_Icc.constant hb (right_mem_Icc.2 hαβ) (left_mem_Icc.2 hαβ)
  simpa [b] using this

/-- **Counting flips along an interval.** Let `f : ℝ → ZMod 2` be locally constant on `[α, β]` off a finite set `T`
of inner points, and at each `t ∈ T` constant on each side of `t` near `t`, the value on the right being the value on
the left plus `δ t`. Then `f β = f α + ∑ t ∈ T, δ t`. -/
theorem walk {f : ℝ → ZMod 2} {α β : ℝ} (hαβ : α ≤ β) (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Ioo α β)
    (δ : ℝ → ZMod 2) (hloc : ∀ t ∈ Icc α β, t ∉ T → ∃ η > 0, ∀ s ∈ Icc α β, |s - t| < η → f s = f t)
    (hflip : ∀ t ∈ T, ∃ c : ZMod 2, ∃ η > 0,
      (∀ s ∈ Ioo (t - η) t, f s = c) ∧ ∀ s ∈ Ioo t (t + η), f s = c + δ t) :
    f β = f α + ∑ t ∈ T, δ t := by
  classical
  set cnt : ℝ → ZMod 2 := fun x => ∑ t ∈ T with t < x, δ t with hcnt
  set F : ℝ → ZMod 2 := fun x => if h : x ∈ T then Classical.choose (hflip x h) + cnt x else f x + cnt x with hF
  -- points of `T` other than a given point stay away from it
  have hsep : ∀ x : ℝ, ∃ η > 0, ∀ t ∈ T, t ≠ x → η ≤ |t - x| := by
    intro x
    have hc : IsClosed (((T.erase x : Finset ℝ)) : Set ℝ) := (T.erase x).isClosed
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hc.isOpen_compl x (by simp)
    refine ⟨η, hη, fun t ht htx => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hball (show t ∈ ball x η by rw [mem_ball, Real.dist_eq]; exact hlt) (by simp [ht, htx])
  have hloc' : ∀ x ∈ Icc α β, ∃ η > 0, ∀ s ∈ Icc α β, |s - x| < η → F s = F x := by
    intro x hx
    obtain ⟨η₂, hη₂, hsep'⟩ := hsep x
    have hfil : ∀ s, |s - x| < η₂ → ∀ t ∈ T, t ≠ x → (t < s ↔ t < x) := by
      intro s hs t ht htx
      have h1 := hsep' t ht htx
      constructor
      · intro hts
        by_contra hxt
        push Not at hxt
        rcases eq_or_lt_of_le hxt with e | e
        · exact htx e.symm
        rw [abs_of_pos (sub_pos.2 e)] at h1
        have : s - x ≤ |s - x| := le_abs_self _
        linarith
      · intro htx'
        by_contra hst
        push Not at hst
        rw [abs_of_neg (sub_neg.2 htx')] at h1
        have : -(s - x) ≤ |s - x| := neg_le_abs _
        linarith
    by_cases hxT : x ∈ T
    · obtain ⟨η₁, hη₁, hl, hr⟩ := Classical.choose_spec (hflip x hxT)
      set c := Classical.choose (hflip x hxT)
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hsx => ?_⟩
      have hsx₁ : |s - x| < η₁ := hsx.trans_le (min_le_left _ _)
      have hsx₂ : |s - x| < η₂ := hsx.trans_le (min_le_right _ _)
      have hFx : F x = c + cnt x := by simp only [hF, hxT, ↓reduceDIte, c]
      rcases lt_trichotomy s x with hlt | rfl | hgt
      · have hsT : s ∉ T := fun hsT => (hsep' s hsT hlt.ne).not_gt hsx₂
        have hcs : cnt s = cnt x := by
          simp only [hcnt]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext t
          simp only [Finset.mem_filter]
          refine and_congr_right fun ht => ?_
          by_cases htx : t = x
          · subst htx
            exact ⟨fun h => absurd (h.trans hlt) (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
          · exact hfil s hsx₂ t ht htx
        have hfs : f s = c := hl s ⟨by rw [abs_lt] at hsx₁; linarith, hlt⟩
        rw [hFx]
        simp only [hF, hsT, ↓reduceDIte, hfs, hcs]
      · rfl
      · have hsT : s ∉ T := fun hsT => (hsep' s hsT hgt.ne').not_gt hsx₂
        have hcs : cnt s = cnt x + δ x := by
          simp only [hcnt]
          have : T.filter (· < s) = insert x (T.filter (· < x)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨ht, hts⟩
              by_cases htx : t = x
              · exact Or.inl htx
              · exact Or.inr ⟨ht, (hfil s hsx₂ t ht htx).1 hts⟩
            · rintro (rfl | ⟨ht, htx⟩)
              · exact ⟨hxT, hgt⟩
              · exact ⟨ht, (hfil s hsx₂ t ht (ne_of_lt htx)).2 htx⟩
          rw [this, Finset.sum_insert (by simp), add_comm]
        have hfs : f s = c + δ x := hr s ⟨hgt, by rw [abs_lt] at hsx₁; linarith⟩
        rw [hFx]
        simp only [hF, hsT, ↓reduceDIte, hfs, hcs]
        have h2 : (2 : ZMod 2) = 0 := rfl
        linear_combination (δ x) * h2
    · obtain ⟨η₁, hη₁, hf₁⟩ := hloc x hx hxT
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hsx => ?_⟩
      have hsx₁ : |s - x| < η₁ := hsx.trans_le (min_le_left _ _)
      have hsx₂ : |s - x| < η₂ := hsx.trans_le (min_le_right _ _)
      have hsT : s ∉ T := by
        intro hsT
        by_cases hsx' : s = x
        · exact hxT (hsx' ▸ hsT)
        · exact (hsep' s hsT hsx').not_gt hsx₂
      have hcs : cnt s = cnt x := by
        simp only [hcnt]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext t
        simp only [Finset.mem_filter]
        exact and_congr_right fun ht => hfil s hsx₂ t ht (fun h => hxT (h ▸ ht))
      simp only [hF, hsT, hxT, ↓reduceDIte, hf₁ s hs hsx₁, hcs]
  have key := eq_of_locallyConstant hαβ hloc'
  have hαT : α ∉ T := fun h => (hT α h).1.false
  have hβT : β ∉ T := fun h => (hT β h).2.false
  have hcα : cnt α = 0 := by
    simp only [hcnt]
    refine Finset.sum_eq_zero fun t ht => ?_
    exact absurd (Finset.mem_filter.1 ht).2 (not_lt.2 (hT t (Finset.mem_filter.1 ht).1).1.le)
  have hcβ : cnt β = ∑ t ∈ T, δ t := by
    simp only [hcnt]
    congr 1
    exact Finset.filter_true_of_mem fun t ht => (hT t ht).2
  simp only [hF, hαT, hβT, ↓reduceDIte, hcα, hcβ, add_zero] at key
  rw [← key, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **Counting flips along a segment.** Let `F : ℂ → ZMod 2` be locally constant along the segment `[c, c']` off a
finite set `Q` of inner points of it, and at each `q ∈ Q`, near `q`, constant on each side of `q` along the segment,
the value after `q` being the value before plus `δ q`. Then `F c' = F c + ∑ q ∈ Q, δ q`. -/
theorem walk_segment {c c' : ℂ} (hcc : c ≠ c') {F : ℂ → ZMod 2} (Q : Finset ℂ)
    (hQ : ∀ q ∈ Q, q ∈ openSegment ℝ c c') (δ : ℂ → ZMod 2)
    (hloc : ∀ z ∈ segment ℝ c c', z ∉ Q → ∀ᶠ w in 𝓝 z, w ∈ segment ℝ c c' → F w = F z)
    (hflip : ∀ q ∈ Q, ∃ g : ZMod 2, ∀ᶠ s : ℝ in 𝓝[>] 0,
      F (q - (s : ℂ) * (c' - c)) = g ∧ F (q + (s : ℂ) * (c' - c)) = g + δ q) :
    F c' = F c + ∑ q ∈ Q, δ q := by
  classical
  set σ : ℝ → ℂ := fun t => c + t * (c' - c) with hσ
  have hd : c' - c ≠ 0 := sub_ne_zero.2 hcc.symm
  have hσinj : Function.Injective σ := by
    intro s t h
    simp only [hσ, add_right_inj] at h
    exact_mod_cast mul_right_cancel₀ hd h
  have hσcont : Continuous σ := by fun_prop
  have hσseg : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ segment ℝ c c' := by
    intro t ht
    rw [segment_eq_image']
    exact ⟨t, ht, by simp [hσ]⟩
  have hσopen : ∀ q ∈ openSegment ℝ c c', ∃ t ∈ Ioo (0 : ℝ) 1, σ t = q := by
    intro q hq
    rw [openSegment_eq_image'] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact ⟨t, ht, by simp [hσ]⟩
  set T := Q.preimage σ hσinj.injOn with hT
  have hTmem : ∀ t ∈ T, t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    rw [Finset.mem_preimage] at ht
    obtain ⟨t', ht', he⟩ := hσopen _ (hQ _ ht)
    rwa [← hσinj he]
  have hσ0 : σ 0 = c := by simp [hσ]
  have hσ1 : σ 1 = c' := by simp [hσ]
  have hshift : ∀ t s : ℝ, σ (t + s) = σ t + s * (c' - c) := fun t s => by simp only [hσ]; push_cast; ring
  have key := walk (f := F ∘ σ) zero_le_one T hTmem (δ ∘ σ) ?_ ?_
  · simp only [Function.comp_apply, hσ0, hσ1] at key
    rw [key, Finset.sum_preimage σ Q hσinj.injOn δ]
    intro q hq hqr
    exact absurd (let ⟨t, _, h⟩ := hσopen q (hQ q hq); ⟨t, h⟩) hqr
  · intro t ht htT
    have hq : σ t ∉ Q := fun h => htT (Finset.mem_preimage.2 h)
    have hev := hloc (σ t) (hσseg t ht) hq
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨η, hη, hη'⟩ := Metric.continuous_iff.1 hσcont t ε hε
    refine ⟨η, hη, fun s hs hst => ?_⟩
    exact hball (hη' s (by rwa [Real.dist_eq])) (hσseg s hs)
  · intro t ht
    have hq : σ t ∈ Q := Finset.mem_preimage.1 ht
    obtain ⟨g, hg⟩ := hflip (σ t) hq
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hg
    refine ⟨g, u, hu, fun s hs => ?_, fun s hs => ?_⟩
    · have := (hsub ⟨sub_pos.2 hs.2, by linarith [hs.1]⟩ : t - s ∈ _).1
      have he : σ s = σ t - ((t - s : ℝ) : ℂ) * (c' - c) := by
        rw [show s = t + -(t - s) by ring, hshift]
        push_cast
        ring
      simp only [Function.comp_apply, he, this]
    · have := (hsub ⟨sub_pos.2 hs.1, by linarith [hs.2]⟩ : s - t ∈ _).2
      have he : σ s = σ t + ((s - t : ℝ) : ℂ) * (c' - c) := by
        simp only [hσ]
        push_cast
        ring
      simp only [Function.comp_apply, he, this]

end PolygonalArc.Theta
