module

public import Nanuq.Basic.Planar.Arc.Chain
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.Compact

/-!
# Curves on a finite union of segments

Let `A` be a finite union of segments of the plane. Its nodes are the ends of the segments and the points where two
of them meet in a single point; they are finitely many. A continuous injective curve on `A` that misses the nodes
between two times runs, between these times, along the segment that joins its positions at these times: off the nodes,
the segments through a point all lie on one line, so the curve cannot leave the line of the segment it starts on, and
on a line a continuous injective curve is monotone.

Cutting a curve at the times where it is at a node turns a homeomorphism from `[0, 1]`, or from the circle, onto `A`
into a simple chain, or a simple closed chain, with union `A`.

## Main results

* `PolygonalChain.image_Icc_eq_segment`: a continuous injective curve on `A` that misses the nodes on `(α, β)` maps
  `[α, β]` onto the segment between its positions at `α` and `β`.
* `PolygonalChain.exists_isSimple_of_injOn`: the image of `[0, 1]` under a continuous injective curve, if it is a
  finite union of segments, is a simple chain from the position at `0` to the position at `1`.
* `PolygonalChain.exists_isSimpleCycle_of_injOn`: likewise for a closed curve, injective on `[0, 1)`, and a simple
  closed chain.
-/

@[expose] public noncomputable section

open Set

namespace PolygonalChain

/-- The nodes of the finite union of the segments `[p.1, p.2]`, `p ∈ S`: the ends of the segments, and the points
where two of the segments meet in a single point. -/
private def nodes (S : Finset (ℂ × ℂ)) : Set ℂ :=
  (⋃ p ∈ S, {p.1, p.2}) ∪ ⋃ p ∈ S, ⋃ q ∈ S,
    {x | x ∈ segment ℝ p.1 p.2 ∩ segment ℝ q.1 q.2 ∧ (segment ℝ p.1 p.2 ∩ segment ℝ q.1 q.2).Subsingleton}

/-- A finite union of segments has finitely many nodes. -/
private theorem finite_nodes (S : Finset (ℂ × ℂ)) : (nodes S).Finite := by
  refine Finite.union (S.finite_toSet.biUnion fun p _ => toFinite _)
    (S.finite_toSet.biUnion fun p _ => S.finite_toSet.biUnion fun q _ => ?_)
  refine Subsingleton.finite fun x hx y hy => hx.2 hx.1 hy.1

/-! ### Lines -/

/-- The coordinate of `z` on the line through `u` in the direction `d`: `z = u + lineCoord u d z * d`, and `z` is on
the line iff the coordinate is real. -/
private def lineCoord (u d z : ℂ) : ℂ := (z - u) / d

/-- The coordinate on a line is continuous. -/
private theorem continuous_lineCoord (u d : ℂ) : Continuous (lineCoord u d) :=
  (continuous_id.sub continuous_const).div_const d

/-- The coordinate on a line is affine along a segment. -/
private theorem lineCoord_add_smul (u d y w : ℂ) (θ : ℝ) :
    lineCoord u d (y + θ • (w - y)) = lineCoord u d y + θ • (lineCoord u d w - lineCoord u d y) := by
  simp only [lineCoord, Complex.real_smul]
  ring

/-- A point is recovered from its coordinate on a line. -/
private theorem eq_add_lineCoord_mul {d : ℂ} (hd : d ≠ 0) (u z : ℂ) : z = u + lineCoord u d z * d := by
  simp only [lineCoord, div_mul_cancel₀ _ hd]
  ring

/-- A segment lies on the line `{z | (lineCoord u d z).im = 0}` or meets it in one point at most. -/
private theorem segment_subset_or_subsingleton (u d y w : ℂ) :
    segment ℝ y w ⊆ {z | (lineCoord u d z).im = 0} ∨
      (segment ℝ y w ∩ {z | (lineCoord u d z).im = 0}).Subsingleton := by
  have him : ∀ θ : ℝ, (lineCoord u d (y + θ • (w - y))).im =
      (lineCoord u d y).im + θ * ((lineCoord u d w).im - (lineCoord u d y).im) := fun θ => by
    rw [lineCoord_add_smul]
    simp
  by_cases h : (lineCoord u d y).im = 0 ∧ (lineCoord u d w).im = 0
  · left
    rw [segment_eq_image']
    rintro _ ⟨θ, -, rfl⟩
    simp only [mem_ofPred_eq, him, h.1, h.2]
    ring
  · right
    rw [segment_eq_image']
    rintro _ ⟨⟨θ₁, -, rfl⟩, h₁⟩ _ ⟨⟨θ₂, -, rfl⟩, h₂⟩
    simp only [mem_ofPred_eq, him] at h₁ h₂
    have hne : (lineCoord u d w).im - (lineCoord u d y).im ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at h₁
      exact h ⟨h₁, by linarith⟩
    have : θ₁ = θ₂ := by
      have := mul_right_cancel₀ hne (show θ₁ * _ = θ₂ * _ by linarith)
      exact this
    rw [this]

/-! ### Curves between nodes -/

/-- A continuous injective curve on the union of the segments of `S` that misses the nodes on `(α, β)` maps `[α, β]`
onto the segment between its positions at `α` and `β`. Off the nodes, the segments through a point lie on one line,
so the curve stays on the line `L` of a segment through its position at the middle time (the times where it is on a
segment of `L` are open and closed in `(α, β)`); on `L`, its coordinate is continuous and injective, so monotone. -/
private theorem image_Icc_eq_segment {S : Finset (ℂ × ℂ)} {W : Set ℂ} (hW : nodes S ⊆ W) {g : ℝ → ℂ} {α β : ℝ}
    (hαβ : α < β) (hc : ContinuousOn g (Icc α β)) (hi : InjOn g (Icc α β))
    (hA : g '' Icc α β ⊆ ⋃ p ∈ S, segment ℝ p.1 p.2) (hV : ∀ s ∈ Ioo α β, g s ∉ W) :
    g '' Icc α β = segment ℝ (g α) (g β) := by
  classical
  have hs0 : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  have hgA : ∀ s ∈ Icc α β, ∃ p ∈ S, g s ∈ segment ℝ p.1 p.2 := fun s hs => by
    simpa using hA (mem_image_of_mem g hs)
  obtain ⟨p, hpS, hp⟩ := hgA _ (Ioo_subset_Icc_self hs0)
  have hpne : p.1 ≠ p.2 := by
    intro h
    rw [h, segment_same, mem_singleton_iff] at hp
    refine hV _ hs0 (hW (Or.inl (mem_iUnion₂.2 ⟨p, hpS, ?_⟩)))
    rw [hp]
    exact mem_insert_of_mem _ rfl
  set d := p.2 - p.1 with hddef
  have hd : d ≠ 0 := sub_ne_zero.2 hpne.symm
  set L : Set ℂ := {z | (lineCoord p.1 d z).im = 0} with hLdef
  have hLc : IsClosed L :=
    isClosed_eq (Complex.continuous_im.comp (continuous_lineCoord _ _)) continuous_const
  have hpL : segment ℝ p.1 p.2 ⊆ L := by
    rcases segment_subset_or_subsingleton p.1 d p.1 p.2 with h | h
    · exact h
    · exfalso
      have h1 : p.1 ∈ L := by simp [hLdef, lineCoord]
      have h2 : p.2 ∈ L := by
        change (lineCoord p.1 d p.2).im = 0
        simp only [lineCoord]
        rw [← hddef, div_self hd, Complex.one_im]
      exact hpne (h ⟨left_mem_segment ℝ _ _, h1⟩ ⟨right_mem_segment ℝ _ _, h2⟩)
  set AL := ⋃ q ∈ S.filter (fun q => segment ℝ q.1 q.2 ⊆ L), segment ℝ q.1 q.2 with hALdef
  set B := ⋃ q ∈ S.filter (fun q => ¬ segment ℝ q.1 q.2 ⊆ L), segment ℝ q.1 q.2 with hBdef
  have hALc : IsClosed AL := isClosed_biUnion_finset fun q _ => (isCompact_segment ℝ q.1 q.2).isClosed
  have hBc : IsClosed B := isClosed_biUnion_finset fun q _ => (isCompact_segment ℝ q.1 q.2).isClosed
  have hcover : ∀ s ∈ Icc α β, g s ∈ AL ∨ g s ∈ B := fun s hs => by
    obtain ⟨q, hqS, hq⟩ := hgA s hs
    by_cases hqL : segment ℝ q.1 q.2 ⊆ L
    · exact Or.inl (mem_iUnion₂.2 ⟨q, Finset.mem_filter.2 ⟨hqS, hqL⟩, hq⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨q, Finset.mem_filter.2 ⟨hqS, hqL⟩, hq⟩)
  have hboth : ∀ s ∈ Ioo α β, g s ∈ AL → g s ∉ B := fun s hs hAL hB => by
    obtain ⟨q, hq, hqs⟩ := mem_iUnion₂.1 hAL
    obtain ⟨r, hr, hrs⟩ := mem_iUnion₂.1 hB
    rw [Finset.mem_filter] at hq hr
    have hsub : (segment ℝ q.1 q.2 ∩ segment ℝ r.1 r.2).Subsingleton := by
      rcases segment_subset_or_subsingleton p.1 d r.1 r.2 with h | h
      · exact absurd h hr.2
      · exact h.anti fun x hx => ⟨hx.2, hq.2 hx.1⟩
    exact hV s hs (hW (Or.inr (mem_iUnion₂.2 ⟨q, hq.1, mem_iUnion₂.2 ⟨r, hr.1, ⟨hqs, hrs⟩, hsub⟩⟩)))
  have hc' : ContinuousOn g (Ioo α β) := hc.mono Ioo_subset_Icc_self
  have hu : IsOpen (Ioo α β ∩ g ⁻¹' Bᶜ) := hc'.isOpen_inter_preimage isOpen_Ioo hBc.isOpen_compl
  have hv : IsOpen (Ioo α β ∩ g ⁻¹' ALᶜ) := hc'.isOpen_inter_preimage isOpen_Ioo hALc.isOpen_compl
  have hIoo : Ioo α β ⊆ Ioo α β ∩ g ⁻¹' Bᶜ := by
    refine isPreconnected_Ioo.subset_left_of_subset_union hu hv ?_ ?_ ?_
    · rw [Set.disjoint_left]
      rintro s ⟨hs, hsB⟩ ⟨-, hsAL⟩
      rcases hcover s (Ioo_subset_Icc_self hs) with h | h
      · exact hsAL h
      · exact hsB h
    · intro s hs
      rcases hcover s (Ioo_subset_Icc_self hs) with h | h
      · exact Or.inl ⟨hs, hboth s hs h⟩
      · exact Or.inr ⟨hs, fun h' => hboth s hs h' h⟩
    · refine ⟨_, hs0, hs0, hboth _ hs0 (mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hpS, hpL⟩, hp⟩)⟩
  have hgL : ∀ s ∈ Icc α β, g s ∈ L := by
    have hsub : Ioo α β ⊆ Icc α β ∩ g ⁻¹' L := fun s hs => by
      refine ⟨Ioo_subset_Icc_self hs, ?_⟩
      rcases hcover s (Ioo_subset_Icc_self hs) with h | h
      · obtain ⟨q, hq, hqs⟩ := mem_iUnion₂.1 h
        exact (Finset.mem_filter.1 hq).2 hqs
      · exact absurd h (hIoo hs).2
    have := closure_minimal hsub (hc.preimage_isClosed_of_isClosed isClosed_Icc hLc)
    rw [closure_Ioo hαβ.ne] at this
    exact fun s hs => (this hs).2
  set φ : ℝ → ℝ := fun s => (lineCoord p.1 d (g s)).re with hφdef
  have hφc : ContinuousOn φ (Icc α β) :=
    Complex.continuous_re.comp_continuousOn ((continuous_lineCoord _ _).comp_continuousOn hc)
  have hrep : ∀ s ∈ Icc α β, g s = AffineMap.lineMap p.1 p.2 (φ s) := fun s hs => by
    rw [AffineMap.lineMap_apply_module', Complex.real_smul]
    have hre : (lineCoord p.1 d (g s)) = (φ s : ℂ) := Complex.ext (by simp [hφdef])
      (by rw [Complex.ofReal_im]; exact hgL s hs)
    conv_lhs => rw [eq_add_lineCoord_mul hd p.1 (g s), hre]
    ring
  have hφi : InjOn φ (Icc α β) := fun s hs t ht hst => hi hs ht (by rw [hrep s hs, hrep t ht, hst])
  have himφ : φ '' Icc α β = uIcc (φ α) (φ β) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      have hα : α ∈ Icc α β := left_mem_Icc.2 hαβ.le
      have hβ : β ∈ Icc α β := right_mem_Icc.2 hαβ.le
      rcases hφc.strictMonoOn_of_injOn_Icc' hαβ.le hφi with hm | hm
      · exact Icc_subset_uIcc ⟨hm.monotoneOn hα hs hs.1, hm.monotoneOn hs hβ hs.2⟩
      · exact Icc_subset_uIcc' ⟨hm.antitoneOn hs hβ hs.2, hm.antitoneOn hα hs hs.1⟩
    · have := intermediate_value_uIcc (f := φ) (a := α) (b := β) (by rwa [uIcc_of_le hαβ.le])
      rwa [uIcc_of_le hαβ.le] at this
  calc g '' Icc α β = AffineMap.lineMap p.1 p.2 '' (φ '' Icc α β) := by
        rw [image_image]
        exact image_congr hrep
    _ = segment ℝ (g α) (g β) := by
        rw [himφ, ← segment_eq_uIcc, image_segment, ← hrep α (left_mem_Icc.2 hαβ.le),
          ← hrep β (right_mem_Icc.2 hαβ.le)]

/-! ### Cutting a curve at the nodes -/

/-- The points of a finite set of `[α, β]` containing `α` and `β`, in increasing order. -/
private theorem exists_sort {T : Set ℝ} (hT : T.Finite) {α β : ℝ} (hαβ : α < β) (hα : α ∈ T) (hβ : β ∈ T)
    (hsub : T ⊆ Icc α β) :
    ∃ (r : ℕ) (t : ℕ → ℝ), 0 < r ∧ StrictMonoOn t (Iic r) ∧ t 0 = α ∧ t r = β ∧ (∀ i ≤ r, t i ∈ T) ∧
      ∀ x ∈ T, ∃ i ≤ r, t i = x := by
  set F := hT.toFinset with hF
  have hαF : α ∈ F := hT.mem_toFinset.2 hα
  have hβF : β ∈ F := hT.mem_toFinset.2 hβ
  have hcard : 1 < F.card := Finset.one_lt_card.2 ⟨α, hαF, β, hβF, hαβ.ne⟩
  set r := F.card - 1 with hr
  have hlt : ∀ i, min i r < F.card := fun i => by omega
  set e := F.orderEmbOfFin rfl
  refine ⟨r, fun i => e ⟨min i r, hlt i⟩, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [mem_Iic] at hi hj
    refine e.strictMono ?_
    simp only [Fin.mk_lt_mk]
    omega
  · simp only [Nat.zero_min]
    rw [Finset.orderEmbOfFin_zero rfl (by omega)]
    exact le_antisymm (F.min'_le α hαF) (F.le_min' _ _ fun y hy => (hsub (hT.mem_toFinset.1 hy)).1)
  · simp only [min_self]
    rw [Finset.orderEmbOfFin_last rfl (by omega)]
    exact le_antisymm (F.max'_le _ _ fun y hy => (hsub (hT.mem_toFinset.1 hy)).2) (F.le_max' β hβF)
  · exact fun i _ => hT.mem_toFinset.1 (Finset.orderEmbOfFin_mem F rfl _)
  · intro x hx
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hT.mem_toFinset.2 hx
    obtain ⟨j, rfl⟩ := this
    have hj := j.2
    have hjr : min (j : ℕ) r = j := by omega
    refine ⟨j, by omega, ?_⟩
    show e ⟨min (j : ℕ) r, hlt j⟩ = e j
    congr 1
    apply Fin.ext
    exact hjr

/-- A time between `t 0` and `t r` lies between two consecutive times `t i`, `t (i + 1)`. -/
private theorem exists_mem_Icc_of_le {t : ℕ → ℝ} {r : ℕ} (hr : 0 < r) {s : ℝ} (h0 : t 0 ≤ s) (hr' : s ≤ t r) :
    ∃ i < r, s ∈ Icc (t i) (t (i + 1)) := by
  induction r with
  | zero => exact absurd hr (lt_irrefl 0)
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact ⟨0, Nat.one_pos, h0, hr'⟩
    · by_cases hs : s ≤ t r
      · obtain ⟨i, hi, h⟩ := ih hpos hs
        exact ⟨i, hi.trans (Nat.lt_succ_self r), h⟩
      · exact ⟨r, Nat.lt_succ_self r, (not_le.1 hs).le, hr'⟩

/-- Two distinct intervals between consecutive increasing times meet only in their common
end. -/
private theorem Icc_inter_Icc_subset {t : ℕ → ℝ} {r : ℕ} (hm : StrictMonoOn t (Iic r)) {i j : ℕ} (hi : i < r)
    (hj : j < r) (hij : i ≠ j) : Icc (t i) (t (i + 1)) ∩ Icc (t j) (t (j + 1)) ⊆ {t i, t (i + 1)} := by
  rintro s ⟨⟨hs1, hs2⟩, hs3, hs4⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : t (i + 1) ≤ t j := hm.monotoneOn (mem_Iic.2 hi) (mem_Iic.2 hj.le) h
    exact Or.inr (le_antisymm hs2 (this.trans hs3))
  · have : t (j + 1) ≤ t i := hm.monotoneOn (mem_Iic.2 hj) (mem_Iic.2 hi.le) h
    exact Or.inl (le_antisymm (hs4.trans this) hs1)

/-- If a curve runs along the segment between its positions at consecutive times, the
chain of these positions is the image of the curve. -/
private theorem points_comp_eq_image {g : ℝ → ℂ} {t : ℕ → ℝ} {r : ℕ} (hr : 0 < r) {α β : ℝ} (h0 : t 0 = α)
    (hr' : t r = β) (hm : StrictMonoOn t (Iic r))
    (hpiece : ∀ i < r, g '' Icc (t i) (t (i + 1)) = seg (g ∘ t) i) :
    points (g ∘ t) r = g '' Icc α β := by
  ext x
  rw [mem_points]
  constructor
  · rintro ⟨i, hi, hx⟩
    rw [← hpiece i hi] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨s, ⟨?_, ?_⟩, rfl⟩
    · rw [← h0]; exact (hm.monotoneOn (mem_Iic.2 (Nat.zero_le r)) (mem_Iic.2 hi.le) (Nat.zero_le i)).trans hs.1
    · rw [← hr']; exact hs.2.trans (hm.monotoneOn (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi)
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, hi, hsi⟩ := exists_mem_Icc_of_le hr (h0 ▸ hs.1) (hr' ▸ hs.2)
    exact ⟨i, hi, hpiece i hi ▸ mem_image_of_mem g hsi⟩

/-- The image of `[0, 1]` under a continuous curve injective on `[0, 1]`, if it is the union of the segments of `S`,
is a simple chain from the position at `0` to the position at `1`: its corners are the positions of the curve at the
times when it is at a node of `S`, or at an end. -/
theorem exists_isSimple_of_injOn {S : Finset (ℂ × ℂ)} {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 1))
    (hinj : InjOn g (Icc 0 1)) (hA : g '' Icc 0 1 = ⋃ p ∈ S, segment ℝ p.1 p.2) :
    ∃ (c : ℕ → ℂ) (k : ℕ), 0 < k ∧ IsSimple c k ∧ c 0 = g 0 ∧ c k = g 1 ∧ points c k = g '' Icc 0 1 := by
  set W := nodes S ∪ {g 0, g 1} with hWdef
  have hWf : W.Finite := (finite_nodes S).union (toFinite _)
  set T := Icc (0 : ℝ) 1 ∩ g ⁻¹' W with hTdef
  have hTf : T.Finite :=
    Finite.of_finite_image (hWf.subset (image_preimage_subset g W |>.trans' (image_mono inter_subset_right)))
      (hinj.mono inter_subset_left)
  have h0T : (0 : ℝ) ∈ T := ⟨left_mem_Icc.2 zero_le_one, Or.inr (mem_insert _ _)⟩
  have h1T : (1 : ℝ) ∈ T := ⟨right_mem_Icc.2 zero_le_one, Or.inr (mem_insert_of_mem _ rfl)⟩
  obtain ⟨r, t, hr, hm, ht0, htr, htT, hTt⟩ := exists_sort hTf zero_lt_one h0T h1T inter_subset_left
  have hlt : ∀ i < r, t i < t (i + 1) := fun i hi => hm (mem_Iic.2 hi.le) (mem_Iic.2 hi) (Nat.lt_succ_self i)
  have hsubI : ∀ i < r, Icc (t i) (t (i + 1)) ⊆ Icc 0 1 := fun i hi =>
    Icc_subset_Icc (htT i hi.le).1.1 (htT (i + 1) hi).1.2
  have hpiece : ∀ i < r, g '' Icc (t i) (t (i + 1)) = seg (g ∘ t) i := fun i hi => by
    refine image_Icc_eq_segment (W := W) subset_union_left (hlt i hi) (hc.mono (hsubI i hi)) (hinj.mono (hsubI i hi))
      (hA ▸ image_mono (hsubI i hi)) fun s hs hsW => ?_
    obtain ⟨j, hj, rfl⟩ := hTt s ⟨hsubI i hi (Ioo_subset_Icc_self hs), hsW⟩
    have h1 := (hm.lt_iff_lt (mem_Iic.2 hi.le) (mem_Iic.2 hj)).1 hs.1
    have h2 := (hm.lt_iff_lt (mem_Iic.2 hj) (mem_Iic.2 hi)).1 hs.2
    omega
  refine ⟨g ∘ t, r, hr, ⟨?_, ?_⟩, by simp [ht0], by simp [htr], points_comp_eq_image hr ht0 htr hm hpiece⟩
  · intro i hi' j hj' hij
    exact hm.injOn hi' hj' (hinj (htT i hi').1 (htT j hj').1 hij)
  · intro i hi' j hj' hij
    rw [← hpiece i hi', ← hpiece j hj', ← (hinj.mono (union_subset (hsubI i hi') (hsubI j hj'))).image_inter
      subset_union_left subset_union_right]
    refine (image_mono (Icc_inter_Icc_subset hm hi' hj' hij)).trans ?_
    rw [image_pair]
    rfl

/-- The image of `[0, 1]` under a continuous closed curve (`g 0 = g 1`) injective on `[0, 1)`, if it is the union of
the segments of `S`, is a simple closed chain: its corners are the positions of the curve at the times of `[0, 1)` when
it is at a node of `S` or at one of the times `0`, `1 / 3`, `2 / 3`, which makes three corners at least. -/
theorem exists_isSimpleCycle_of_injOn {S : Finset (ℂ × ℂ)} {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 1))
    (h01 : g 0 = g 1) (hinj : InjOn g (Ico 0 1)) (hA : g '' Icc 0 1 = ⋃ p ∈ S, segment ℝ p.1 p.2) :
    ∃ (c : ℕ → ℂ) (k : ℕ), IsSimpleCycle c k ∧ points c k = g '' Icc 0 1 := by
  set W := nodes S ∪ {g 0, g (1 / 3), g (2 / 3)} with hWdef
  have hWf : W.Finite := (finite_nodes S).union (toFinite _)
  set T := Icc (0 : ℝ) 1 ∩ g ⁻¹' W with hTdef
  have hTf : T.Finite := by
    have h1 : (Ico (0 : ℝ) 1 ∩ g ⁻¹' W).Finite :=
      Finite.of_finite_image (hWf.subset ((image_mono inter_subset_right).trans (image_preimage_subset g W)))
        (hinj.mono inter_subset_left)
    refine (h1.union (finite_singleton 1)).subset ?_
    rintro s ⟨hs, hsW⟩
    rcases hs.2.lt_or_eq with h | h
    · exact Or.inl ⟨⟨hs.1, h⟩, hsW⟩
    · exact Or.inr h
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, Or.inr (mem_insert _ _)⟩
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, Or.inr (by rw [← h01]; exact mem_insert _ _)⟩
  have h13T : (1 / 3 : ℝ) ∈ T :=
    ⟨⟨by norm_num, by norm_num⟩, Or.inr (mem_insert_of_mem _ (mem_insert _ _))⟩
  have h23T : (2 / 3 : ℝ) ∈ T :=
    ⟨⟨by norm_num, by norm_num⟩, Or.inr (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))⟩
  obtain ⟨r, t, hr, hm, ht0, htr, htT, hTt⟩ := exists_sort hTf zero_lt_one h0T h1T inter_subset_left
  obtain ⟨a, ha, hta⟩ := hTt _ h13T
  obtain ⟨b, hb, htb⟩ := hTt _ h23T
  have hab : a < b := (hm.lt_iff_lt (mem_Iic.2 ha) (mem_Iic.2 hb)).1 (by rw [hta, htb]; norm_num)
  have ha0 : a ≠ 0 := fun h => by rw [h, ht0] at hta; norm_num at hta
  have hbr : b ≠ r := fun h => by rw [h, htr] at htb; norm_num at htb
  have h3 : 3 ≤ r := by omega
  have hmod : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, g s = g s' →
      s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
    intro s hs s' hs' h
    rcases hs.2.lt_or_eq with h1 | rfl <;> rcases hs'.2.lt_or_eq with h1' | rfl
    · exact Or.inl (hinj ⟨hs.1, h1⟩ ⟨hs'.1, h1'⟩ h)
    · exact Or.inr (Or.inl ⟨hinj ⟨hs.1, h1⟩ ⟨le_rfl, one_pos⟩ (h.trans h01.symm), rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, hinj ⟨hs'.1, h1'⟩ ⟨le_rfl, one_pos⟩ (h.symm.trans h01.symm)⟩)
    · exact Or.inl rfl
  have hlt : ∀ i < r, t i < t (i + 1) := fun i hi => hm (mem_Iic.2 hi.le) (mem_Iic.2 hi) (Nat.lt_succ_self i)
  have hsubI : ∀ i < r, Icc (t i) (t (i + 1)) ⊆ Icc 0 1 := fun i hi =>
    Icc_subset_Icc (htT i hi.le).1.1 (htT (i + 1) hi).1.2
  have ht_pos : ∀ i ≤ r, 0 < i → 0 < t i := fun i hi hi0 =>
    ht0 ▸ hm (mem_Iic.2 (Nat.zero_le r)) (mem_Iic.2 hi) hi0
  have ht_lt1 : ∀ i < r, t i < 1 := fun i hi => htr ▸ hm (mem_Iic.2 hi.le) (mem_Iic.2 le_rfl) hi
  have hzero : ∀ i < r, t i ≤ 0 → i = 0 := fun i hi h => by
    by_contra h0
    exact absurd h (not_le.2 (ht_pos i hi.le (Nat.pos_of_ne_zero h0)))
  have hone : ∀ i < r, 1 ≤ t (i + 1) → i + 1 = r := fun i hi h => by
    by_contra h'
    exact absurd h (not_le.2 (ht_lt1 (i + 1) (by omega)))
  have hinjI : ∀ i < r, InjOn g (Icc (t i) (t (i + 1))) := fun i hi s hs s' hs' h => by
    rcases hmod s (hsubI i hi hs) s' (hsubI i hi hs') h with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · have := hzero i hi hs.1
      have := hone i hi hs'.2
      omega
    · have := hzero i hi hs'.1
      have := hone i hi hs.2
      omega
  have hpiece : ∀ i < r, g '' Icc (t i) (t (i + 1)) = seg (g ∘ t) i := fun i hi => by
    refine image_Icc_eq_segment (W := W) subset_union_left (hlt i hi) (hc.mono (hsubI i hi)) (hinjI i hi)
      (hA ▸ image_mono (hsubI i hi)) fun s hs hsW => ?_
    obtain ⟨j, hj, rfl⟩ := hTt s ⟨hsubI i hi (Ioo_subset_Icc_self hs), hsW⟩
    have h1 := (hm.lt_iff_lt (mem_Iic.2 hi.le) (mem_Iic.2 hj)).1 hs.1
    have h2 := (hm.lt_iff_lt (mem_Iic.2 hj) (mem_Iic.2 hi)).1 hs.2
    omega
  refine ⟨g ∘ t, r, ⟨h3, ?_, by simp [htr, ht0, h01], ?_⟩, points_comp_eq_image hr ht0 htr hm hpiece⟩
  · intro i hi j hj hij
    exact hm.injOn (mem_Iic.2 (le_of_lt hi)) (mem_Iic.2 (le_of_lt hj))
      (hinj ⟨(htT i (le_of_lt hi)).1.1, ht_lt1 i hi⟩ ⟨(htT j (le_of_lt hj)).1.1, ht_lt1 j hj⟩ hij)
  · intro i hi j hj hij x ⟨hx1, hx2⟩
    rw [← hpiece i hi] at hx1
    rw [← hpiece j hj] at hx2
    obtain ⟨s, hs, rfl⟩ := hx1
    obtain ⟨s', hs', hss'⟩ := hx2
    rcases hmod s (hsubI i hi hs) s' (hsubI j hj hs') hss'.symm with h' | ⟨h0, -⟩ | ⟨h1, -⟩
    · subst h'
      rcases Icc_inter_Icc_subset hm hi hj hij ⟨hs, hs'⟩ with h | h
      · rw [h]; exact Or.inl rfl
      · rw [mem_singleton_iff.1 h]; exact Or.inr rfl
    · have hi0 := hzero i hi (h0 ▸ hs.1)
      subst hi0
      left
      simp [h0, ht0]
    · have hi1 := hone i hi (h1 ▸ hs.2)
      right
      simp [h1, hi1, htr]

end PolygonalChain
