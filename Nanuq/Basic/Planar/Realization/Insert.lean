module

public import Nanuq.Basic.Planar.Realization.Corner
public import Nanuq.Basic.Planar.Realization.Geometry

/-!
# Adding an edge to a drawing

`RealizationAux.insertArc` draws a new edge `uv` of `H ⊔ edge u v` as a given arc, possibly moving the point of an
isolated vertex. Two cases are used: a pendant edge to an isolated vertex `v`, drawn as a short segment from `u` in a
free direction, with `v` moved to its end (`exists_leaf`); and an edge between two vertices whose corners lie on one
face, drawn inside the face (`exists_chord`). Both keep the other arcs, so the directions of the old darts, and both
avoid a ray from the origin that the drawing meets only at the origin.
-/

@[expose] public noncomputable section

open Set Complex Metric SimpleGraph
open scoped Classical

namespace RealizationAux

variable {V : Type*} {H : SimpleGraph V}

/-- `u` and `v` are adjacent in `H ⊔ edge u v`. -/
theorem adj_sup_edge {u v : V} (huv : u ≠ v) : (H ⊔ edge u v).Adj u v :=
  (sup_adj _ _ _ _).2 (Or.inr ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))

/-- The interior of an edge lies in the drawing. -/
theorem inner_subset_points (D : H.PlaneDrawing) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    (D.arc e).inner ⊆ D.points := fun _ hz =>
  Or.inr (mem_biUnion he (Set.sdiff_subset hz))

/-- The arc of an edge lies in the drawing. -/
theorem carrier_subset_points (D : H.PlaneDrawing) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    (D.arc e).carrier ⊆ D.points := fun _ hz => Or.inr (mem_biUnion he hz)

/-- The point of a vertex lies in the drawing. -/
theorem pos_mem_points (D : H.PlaneDrawing) (w : V) : D.pos w ∈ D.points := Or.inl ⟨w, rfl⟩

/-- A point of an arc is an inner point or an end. -/
theorem mem_or_eq_of_mem_carrier (A : PolygonalArc) {z : ℂ} (hz : z ∈ A.carrier) :
    z ∈ A.inner ∨ z = A.start ∨ z = A.finish := by
  by_cases h : z = A.start ∨ z = A.finish
  · exact Or.inr h
  · exact Or.inl ⟨hz, by simpa using h⟩

/-- An edge of `H` is not a pair that is no edge of `H`. -/
theorem ne_of_mem_of_notMem' {e e' : Sym2 V} (he : e ∈ H.edgeSet) (he' : e' ∉ H.edgeSet) : e ≠ e' :=
  fun h => he' (h ▸ he)

/-- The drawing of `H ⊔ edge u v` that draws the new edge as the arc `A`, with the points `pos'`, which agree with
those of `D` at the ends of the edges of `H`. -/
def insertArc (D : H.PlaneDrawing) {u v : V} (huv : u ≠ v) (hn : s(u, v) ∉ H.edgeSet) (pos' : V → ℂ)
    (A : PolygonalArc) (h₁ : Function.Injective pos') (h₂ : ∀ e ∈ H.edgeSet, e.map pos' = e.map D.pos)
    (h₃ : A.start = pos' u) (h₄ : A.finish = pos' v) (h₅ : ∀ w, pos' w ∉ A.inner)
    (h₆ : ∀ e ∈ H.edgeSet, ∀ w, pos' w ∉ (D.arc e).inner)
    (h₇ : ∀ e ∈ H.edgeSet, Disjoint A.inner (D.arc e).carrier)
    (h₈ : ∀ e ∈ H.edgeSet, Disjoint (D.arc e).inner A.carrier) : (H ⊔ edge u v).PlaneDrawing where
  pos := pos'
  pos_injective := h₁
  arc := Function.update D.arc s(u, v) A
  map_eq e he := by
    rcases (mem_edgeSet_sup_edge huv).1 he with he | rfl
    · rw [Function.update_of_ne (ne_of_mem_of_notMem' he hn), h₂ e he, D.map_eq e he]
    · rw [Function.update_self, Sym2.map_mk, h₃, h₄]
  pos_notMem_inner e he w := by
    rcases (mem_edgeSet_sup_edge huv).1 he with he | rfl
    · rw [Function.update_of_ne (ne_of_mem_of_notMem' he hn)]; exact h₆ e he w
    · rw [Function.update_self]; exact h₅ w
  disjoint_inner e he e' he' hne := by
    rcases (mem_edgeSet_sup_edge huv).1 he with he | rfl <;>
      rcases (mem_edgeSet_sup_edge huv).1 he' with he' | rfl
    · rw [Function.update_of_ne (ne_of_mem_of_notMem' he hn), Function.update_of_ne (ne_of_mem_of_notMem' he' hn)]
      exact D.disjoint_inner e he e' he' hne
    · rw [Function.update_of_ne (ne_of_mem_of_notMem' he hn), Function.update_self]; exact h₈ e he
    · rw [Function.update_of_ne (ne_of_mem_of_notMem' he' hn), Function.update_self]; exact h₇ e' he'
    · exact absurd rfl hne

section InsertArc

variable (D : H.PlaneDrawing) {u v : V} (huv : u ≠ v) (hn : s(u, v) ∉ H.edgeSet) {pos' : V → ℂ}
  {A : PolygonalArc} {h₁ : Function.Injective pos'} {h₂ : ∀ e ∈ H.edgeSet, e.map pos' = e.map D.pos}
  {h₃ : A.start = pos' u} {h₄ : A.finish = pos' v} {h₅ : ∀ w, pos' w ∉ A.inner}
  {h₆ : ∀ e ∈ H.edgeSet, ∀ w, pos' w ∉ (D.arc e).inner}
  {h₇ : ∀ e ∈ H.edgeSet, Disjoint A.inner (D.arc e).carrier}
  {h₈ : ∀ e ∈ H.edgeSet, Disjoint (D.arc e).inner A.carrier}

/-- The drawing with the new arc lies in the old drawing, the new points of the vertices and the new arc. -/
theorem points_insertArc_subset :
    (insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).points ⊆ range pos' ∪ D.points ∪ A.carrier := by
  rintro z (hz | hz)
  · exact Or.inl (Or.inl hz)
  · simp only [mem_iUnion] at hz
    obtain ⟨e, he, hz⟩ := hz
    rcases (mem_edgeSet_sup_edge huv).1 he with he | rfl
    · have : (insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).arc e = D.arc e :=
        Function.update_of_ne (ne_of_mem_of_notMem' he hn) _ _
      rw [this] at hz
      exact Or.inl (Or.inr (carrier_subset_points D he hz))
    · have : (insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).arc s(u, v) = A := Function.update_self _ _ _
      rw [this] at hz
      exact Or.inr hz

/-- The old darts keep their directions. -/
theorem dir_insertArc_old (x : (H ⊔ edge u v).Dart) (hx : x.edge ∈ H.edgeSet) (hpos : pos' x.fst = D.pos x.fst) :
    (insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).dir x = D.dir ⟨x.toProd, hx⟩ := by
  have harc : (insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).arc x.edge = D.arc x.edge :=
    Function.update_of_ne (ne_of_mem_of_notMem' hx hn) _ _
  unfold SimpleGraph.PlaneDrawing.dir
  rw [harc]
  show (if (D.arc x.edge).start = pos' x.fst then _ else _) = _
  rw [hpos]
  rfl

/-- The dart `(u, v)` of the new edge leaves `u` in the direction of the new arc. -/
theorem dir_insertArc_uv (x : (H ⊔ edge u v).Dart) (hx : x.toProd = (u, v)) :
    (insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).dir x = A.startDir := by
  have he : x.edge = s(u, v) := by rw [Dart.edge, hx]
  have harc : (insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).arc x.edge = A := by
    rw [he]; exact Function.update_self _ _ _
  have hf : x.fst = u := by rw [hx]
  unfold SimpleGraph.PlaneDrawing.dir
  rw [harc]
  show (if A.start = pos' x.fst then _ else _) = _
  rw [hf, ite_eq_left h₃]

/-- The dart `(v, u)` of the new edge leaves `v` in the direction of the new arc run backwards. -/
theorem dir_insertArc_vu (x : (H ⊔ edge u v).Dart) (hx : x.toProd = (v, u)) :
    (insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).dir x = A.reverse.startDir := by
  have he : x.edge = s(u, v) := by rw [Dart.edge, hx]; exact Sym2.eq_swap
  have harc : (insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).arc x.edge = A := by
    rw [he]; exact Function.update_self _ _ _
  have hf : x.fst = v := by rw [hx]
  unfold SimpleGraph.PlaneDrawing.dir
  rw [harc]
  show (if A.start = pos' x.fst then _ else _) = _
  rw [hf, h₃, ite_eq_right (h₁.ne huv)]

end InsertArc

/-! ### Finite unions of segments -/

/-- The union of two finite unions of segments is one. -/
theorem isSegmentUnion_union {X Y : Set ℂ} (hX : X.IsSegmentUnion) (hY : Y.IsSegmentUnion) :
    (X ∪ Y).IsSegmentUnion := by
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨T, rfl⟩ := hY
  exact ⟨S ∪ T, by rw [Finset.set_biUnion_union]⟩

/-- A finite union of finite unions of segments is one. -/
theorem isSegmentUnion_biUnion {ι : Type*} (s : Finset ι) (f : ι → Set ℂ)
    (h : ∀ i ∈ s, (f i).IsSegmentUnion) : (⋃ i ∈ s, f i).IsSegmentUnion := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isSegmentUnion_union (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A segment is a finite union of segments. -/
theorem isSegmentUnion_segment (a b : ℂ) : (segment ℝ a b).IsSegmentUnion := ⟨{(a, b)}, by simp⟩

/-- The point set of a polygonal arc is a finite union of segments. -/
theorem isSegmentUnion_carrier (γ : PolygonalArc) : γ.carrier.IsSegmentUnion := by
  have : γ.carrier = ⋃ i ∈ (Finset.univ : Finset (Fin γ.n)), γ.seg i := by simp [PolygonalArc.carrier]
  rw [this]
  exact isSegmentUnion_biUnion _ _ fun i _ => isSegmentUnion_segment _ _

/-- The point set of a drawing is a finite union of segments, the points of the vertices being degenerate segments. -/
theorem isSegmentUnion_points [Finite V] (D : H.PlaneDrawing) : D.points.IsSegmentUnion := by
  have := Fintype.ofFinite V
  have hfin : H.edgeSet.Finite := Set.toFinite _
  have hr : range D.pos = ⋃ w ∈ (Finset.univ : Finset V), segment ℝ (D.pos w) (D.pos w) := by
    ext z; simp [segment_same, eq_comm]
  have he : (⋃ e ∈ H.edgeSet, (D.arc e).carrier) = ⋃ e ∈ hfin.toFinset, (D.arc e).carrier := by
    simp
  unfold SimpleGraph.PlaneDrawing.points
  rw [hr, he]
  exact isSegmentUnion_union (isSegmentUnion_biUnion _ _ fun _ _ => isSegmentUnion_segment _ _)
    (isSegmentUnion_biUnion _ _ fun e _ => isSegmentUnion_carrier _)

/-! ### A pendant edge -/

/-- A point of the segment from `a` to `a + s ζ`, `s > 0`, is `a` or `a + t ζ` with `0 < t ≤ s`. -/
theorem segment_param {a ζ z : ℂ} {s : ℝ} (hs : 0 < s) (hz : z ∈ segment ℝ a (a + s * ζ)) :
    z = a ∨ ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ z = a + t * ζ := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := mem_segment_iff'.1 hz
  rcases eq_or_lt_of_le hθ0 with h | h
  · left; rw [← h]; simp
  · right
    refine ⟨θ * s, mul_pos h hs, by nlinarith, ?_⟩
    push_cast; ring

/-- The first end of a nondegenerate segment is not in the open segment. -/
theorem notMem_openSegment_left {a b : ℂ} (h : a ≠ b) : a ∉ openSegment ℝ a b := fun ha =>
  h (left_mem_openSegment_iff.1 ha)

/-- The second end of a nondegenerate segment is not in the open segment. -/
theorem notMem_openSegment_right {a b : ℂ} (h : a ≠ b) : b ∉ openSegment ℝ a b := fun hb =>
  h (right_mem_openSegment_iff.1 hb)

/-- A pendant edge from `u` to the isolated vertex `v`: a short segment from `u` in a direction `ζ` that misses the
rays of the darts at `u`, with `v` moved to its end. It misses a set `K` that the ray from `u` in the direction `ζ`
misses near `u`. -/
theorem exists_leaf [Finite V] (D : H.PlaneDrawing) {u v : V} (huv : u ≠ v) (hv : ∀ w, ¬ H.Adj v w) {ζ : ℂ}
    (hζ : ζ ≠ 0) (hray : ∀ x : H.Dart, x.fst = u → ∀ s : ℝ, 0 < s → ζ ≠ s * D.dir x) {K : Set ℂ}
    (hK : ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ → D.pos u + t * ζ ∉ K) :
    ∃ s : ℝ, 0 < s ∧ ∃ D' : (H ⊔ edge u v).PlaneDrawing,
      (∀ w, w ≠ v → D'.pos w = D.pos w) ∧ (∀ z ∈ D'.points, z ∈ K → z ∈ D.points) ∧
      (∀ x : (H ⊔ edge u v).Dart, ∀ hx : x.edge ∈ H.edgeSet, D'.dir x = D.dir ⟨x.toProd, hx⟩) ∧
      (∀ x : (H ⊔ edge u v).Dart, x.toProd = (u, v) → D'.dir x = s * ζ) ∧
      (∀ x : (H ⊔ edge u v).Dart, x.toProd = (v, u) → D'.dir x = -(s * ζ)) := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_points D u
  obtain ⟨δ, hδ, hδK⟩ := hK
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  set s := min δ (ε / (2 * ‖ζ‖))
  have hs : 0 < s := lt_min hδ (div_pos hε (by positivity))
  have key : ∀ t : ℝ, 0 < t → t ≤ s → D.pos u + t * ζ ∉ D.points ∧ D.pos u + t * ζ ∉ K := by
    intro t ht hts
    refine ⟨fun hz => ?_, hδK t ht (hts.trans (min_le_left _ _))⟩
    have hd : dist (D.pos u + t * ζ) (D.pos u) < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      have h1 : t * ‖ζ‖ ≤ s * ‖ζ‖ := by gcongr
      have h2 : s * ‖ζ‖ ≤ ε / (2 * ‖ζ‖) * ‖ζ‖ := by gcongr; exact min_le_right _ _
      have h3 : ε / (2 * ‖ζ‖) * ‖ζ‖ = ε / 2 := by field_simp
      linarith
    rcases hball _ hd hz with h | ⟨x, hx, t', ht', h⟩
    · have : (t : ℂ) * ζ = 0 := by linear_combination h
      simp only [mul_eq_zero, ofReal_eq_zero] at this
      rcases this with h' | h'
      · exact ht.ne' h'
      · exact hζ h'
    · refine hray x hx (t' / t) (div_pos ht' ht) ?_
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      field_simp
      linear_combination h
  set q := D.pos u + s * ζ
  have hseg : ∀ z ∈ segment ℝ (D.pos u) q, z ≠ D.pos u → z ∉ D.points ∧ z ∉ K := by
    intro z hz hzu
    rcases segment_param hs hz with h | ⟨t, ht, hts, rfl⟩
    · exact absurd h hzu
    · exact key t ht hts
  have hq := key s hs le_rfl
  have hpq : D.pos u ≠ q := by
    intro h
    have : (s : ℂ) * ζ = 0 := by linear_combination -h
    simp only [mul_eq_zero, ofReal_eq_zero] at this
    rcases this with h' | h'
    · exact hs.ne' h'
    · exact hζ h'
  set A := PolygonalArc.ofSegment (D.pos u) q hpq
  have hAinner : ∀ z ∈ A.inner, z ∉ D.points ∧ z ∉ K := by
    intro z hz
    rw [inner_ofSegment] at hz
    exact hseg z (openSegment_subset_segment _ _ _ hz) (fun h => notMem_openSegment_left hpq (h ▸ hz))
  set pos' := Function.update D.pos v q
  have hpos' : ∀ w, w ≠ v → pos' w = D.pos w := fun w hw => Function.update_of_ne hw _ _
  have hposv : pos' v = q := Function.update_self _ _ _
  have hn : s(u, v) ∉ H.edgeSet := fun h => hv u ((H.mem_edgeSet.1 h).symm)
  have hvnot : ∀ e ∈ H.edgeSet, v ∉ e := by
    intro e he hve
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    exact hv w he
  have h₁ : Function.Injective pos' := by
    intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · rw [ha, hb]
    · rw [ha, hposv, hpos' b hb] at hab
      exact absurd (show q ∈ D.points by rw [hab]; exact pos_mem_points D b) hq.1
    · rw [hb, hposv, hpos' a ha] at hab
      exact absurd (show q ∈ D.points by rw [← hab]; exact pos_mem_points D a) hq.1
    · rw [hpos' a ha, hpos' b hb] at hab
      exact D.pos_injective hab
  have h₂ : ∀ e ∈ H.edgeSet, e.map pos' = e.map D.pos := by
    intro e he
    have hv' := hvnot e he
    induction e using Sym2.ind with
    | h a b =>
      rw [Sym2.map_mk, Sym2.map_mk, hpos' a fun h => hv' (h ▸ Sym2.mem_mk_left _ _),
        hpos' b fun h => hv' (h ▸ Sym2.mem_mk_right _ _)]
  have h₃ : A.start = pos' u := by rw [start_ofSegment, hpos' u huv]
  have h₄ : A.finish = pos' v := by rw [finish_ofSegment, hposv]
  have h₅ : ∀ w, pos' w ∉ A.inner := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv, hposv, inner_ofSegment] at hw
      exact notMem_openSegment_right hpq hw
    · rw [hpos' w hwv] at hw
      exact (hAinner _ hw).1 (pos_mem_points D w)
  have h₆ : ∀ e ∈ H.edgeSet, ∀ w, pos' w ∉ (D.arc e).inner := by
    intro e he w hw
    by_cases hwv : w = v
    · rw [hwv, hposv] at hw
      exact hq.1 (inner_subset_points D he hw)
    · rw [hpos' w hwv] at hw
      exact D.pos_notMem_inner e he w hw
  have h₇ : ∀ e ∈ H.edgeSet, Disjoint A.inner (D.arc e).carrier := fun e he =>
    Set.disjoint_left.2 fun z hz hz' => (hAinner z hz).1 (carrier_subset_points D he hz')
  have h₈ : ∀ e ∈ H.edgeSet, Disjoint (D.arc e).inner A.carrier := by
    intro e he
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    rw [carrier_ofSegment] at hz'
    by_cases hzu : z = D.pos u
    · exact D.pos_notMem_inner e he u (hzu ▸ hz)
    · exact (hseg z hz' hzu).1 (inner_subset_points D he hz)
  refine ⟨s, hs, insertArc D huv hn pos' A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, hpos', ?_, ?_, ?_, ?_⟩
  · intro z hz hzK
    rcases points_insertArc_subset D huv hn hz with (⟨w, rfl⟩ | hz) | hz
    · by_cases hwv : w = v
      · rw [hwv, hposv] at hzK
        exact absurd hzK hq.2
      · rw [hpos' w hwv]; exact pos_mem_points D w
    · exact hz
    · rw [carrier_ofSegment] at hz
      by_cases hzu : z = D.pos u
      · rw [hzu]; exact pos_mem_points D u
      · exact absurd hzK (hseg z hz hzu).2
  · intro x hx
    refine dir_insertArc_old D huv hn x hx (hpos' _ fun h => hv x.snd ?_)
    have : H.Adj x.fst x.snd := hx
    rwa [h] at this
  · intro x hx
    rw [dir_insertArc_uv D huv hn x hx, startDir_ofSegment]
    simp [q]
  · intro x hx
    rw [dir_insertArc_vu D huv hn x hx, startDir_reverse_ofSegment]
    simp [q]

/-! ### An edge inside a face -/

/-- A segment of the plane is compact. -/
theorem isCompact_segment' (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- The chain `a`, the corners of `γ`, `b`. -/
def chainOf (a b : ℂ) (γ : PolygonalArc) : Fin (γ.n + 1 + 1 + 1) → ℂ := Fin.cons a (Fin.snoc γ.corner b)

/-- The chain starts at `a`. -/
theorem chainOf_zero (a b : ℂ) (γ : PolygonalArc) : chainOf a b γ 0 = a := Fin.cons_zero _ _

/-- The chain ends at `b`. -/
theorem chainOf_last (a b : ℂ) (γ : PolygonalArc) : chainOf a b γ (Fin.last (γ.n + 1 + 1)) = b := by
  unfold chainOf
  rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- Each segment of the chain lies in `[a, γ.start]`, in `γ` or in `[γ.finish, b]`. -/
theorem chainOf_subset (a b : ℂ) (γ : PolygonalArc) (i : Fin (γ.n + 1 + 1)) :
    segment ℝ (chainOf a b γ i.castSucc) (chainOf a b γ i.succ) ⊆
      segment ℝ a γ.start ∪ γ.carrier ∪ segment ℝ γ.finish b := by
  unfold chainOf
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    rw [show (0 : Fin (γ.n + 1 + 1)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
    exact Set.subset_union_left.trans Set.subset_union_left
  · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, Fin.snoc_last]
      exact Set.subset_union_right
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      exact (Set.subset_iUnion (fun k => γ.seg k) k).trans
        (Set.subset_union_right.trans Set.subset_union_left)

/-- An edge between `u` and `v` inside a face `F`, leaving `u` in the direction `ζu` and `v` in the direction `ζv`,
where the short segments from `u` and `v` in these directions lie in `F`. It misses a ray `L` from the origin, a
point of the drawing that `L` meets only at the origin, when the two short segments miss `L`. The arc runs from `u`
to a point `p` of its segment, along a polygonal arc in `F` that misses `L` (`exists_arc_avoid_ray`) to a point `q`
of the segment of `v`, and to `v`. -/
theorem exists_chord [Finite V] (D : H.PlaneDrawing) {u v : V} (huv : u ≠ v) (hn : ¬ H.Adj u v)
    {F : Set ℂ} (hF : F ∈ D.faces) {ζu ζv : ℂ} (hζu : ζu ≠ 0) (hζv : ζv ≠ 0)
    (hu : ∃ ε > 0, ∀ t : ℝ, 0 < t → t ≤ ε → D.pos u + t * ζu ∈ F)
    (hv : ∃ ε > 0, ∀ t : ℝ, 0 < t → t ≤ ε → D.pos v + t * ζv ∈ F)
    {w : ℂ} (hw : w ≠ 0) (h0 : (0 : ℂ) ∈ D.points) (hL : ∀ z ∈ D.points, z ∈ ray0 w → z = 0)
    (hLu : ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ → D.pos u + t * ζu ∉ ray0 w)
    (hLv : ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ → D.pos v + t * ζv ∉ ray0 w) :
    ∃ D' : (H ⊔ edge u v).PlaneDrawing, (∀ w, D'.pos w = D.pos w) ∧
      (∀ z ∈ D'.points, z ∈ ray0 w → z = 0) ∧
      (∀ x : (H ⊔ edge u v).Dart, ∀ hx : x.edge ∈ H.edgeSet, D'.dir x = D.dir ⟨x.toProd, hx⟩) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x : (H ⊔ edge u v).Dart, x.toProd = (u, v) → D'.dir x = s * ζu) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x : (H ⊔ edge u v).Dart, x.toProd = (v, u) → D'.dir x = s * ζv) := by
  obtain ⟨εu, hεu, hFu⟩ := hu
  obtain ⟨εv, hεv, hFv⟩ := hv
  obtain ⟨δu, hδu, hLu⟩ := hLu
  obtain ⟨δv, hδv, hLv⟩ := hLv
  have hFc : F ⊆ D.pointsᶜ := by
    obtain ⟨y, -, rfl⟩ := hF
    exact connectedComponentIn_subset _ _
  set d := dist (D.pos u) (D.pos v) with hd_def
  have hd : 0 < d := _root_.dist_pos.2 (D.pos_injective.ne huv)
  have hnu : 0 < ‖ζu‖ := norm_pos_iff.2 hζu
  have hnv : 0 < ‖ζv‖ := norm_pos_iff.2 hζv
  set c := d / (2 * (‖ζu‖ + ‖ζv‖))
  have hc : 0 < c := div_pos hd (by positivity)
  set t₁ := min (min εu εv) (min (min δu δv) c)
  have ht₁ : 0 < t₁ := lt_min (lt_min hεu hεv) (lt_min (lt_min hδu hδv) hc)
  have ht₁εu : t₁ ≤ εu := (min_le_left _ _).trans (min_le_left _ _)
  have ht₁εv : t₁ ≤ εv := (min_le_left _ _).trans (min_le_right _ _)
  have ht₁δu : t₁ ≤ δu := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht₁δv : t₁ ≤ δv := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht₁c : t₁ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hcu : c * ‖ζu‖ < d / 2 := by
    simp only [c]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hcv : c * ‖ζv‖ < d / 2 := by
    simp only [c]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hnear : ∀ {a ζ : ℂ} {t : ℝ}, 0 < t → t ≤ t₁ → t₁ * ‖ζ‖ < d / 2 → dist (a + t * ζ) a < d / 2 := by
    intro a ζ t ht htt h
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc t * ‖ζ‖ ≤ t₁ * ‖ζ‖ := by gcongr
      _ < d / 2 := h
  have hu' : t₁ * ‖ζu‖ < d / 2 := lt_of_le_of_lt (by gcongr) hcu
  have hv' : t₁ * ‖ζv‖ < d / 2 := lt_of_le_of_lt (by gcongr) hcv
  set p := D.pos u + t₁ * ζu
  set q := D.pos v + t₁ * ζv
  have hpF : p ∈ F := hFu t₁ ht₁ ht₁εu
  have hqF : q ∈ F := hFv t₁ ht₁ ht₁εv
  have hpL : p ∉ ray0 w := hLu t₁ ht₁ ht₁δu
  have hqL : q ∉ ray0 w := hLv t₁ ht₁ ht₁δv
  have hpu : dist p (D.pos u) < d / 2 := hnear ht₁ le_rfl hu'
  have hqv : dist q (D.pos v) < d / 2 := hnear ht₁ le_rfl hv'
  have hpq : p ≠ q := by
    intro h
    have h1 := _root_.dist_triangle (D.pos u) p (D.pos v)
    have h2 : dist p (D.pos v) < d / 2 := by rw [h]; exact hqv
    have h3 : dist (D.pos u) p < d / 2 := by rw [_root_.dist_comm]; exact hpu
    linarith
  -- the polygonal arc inside the face
  obtain ⟨γ, hγs, hγf, hγF, hγL⟩ := exists_arc_avoid_ray (isSegmentUnion_points D) D.isCompact_points hF hw h0 hL
    hpF hqF hpL hqL hpq
  have hγp : γ.carrier ⊆ D.pointsᶜ := hγF.trans hFc
  obtain ⟨A, hAs, hAf, hAc⟩ := PolygonalArc.exists_of_chain (chainOf (D.pos u) (D.pos v) γ)
    (by rw [chainOf_zero, chainOf_last]; exact D.pos_injective.ne huv)
  rw [chainOf_zero] at hAs
  rw [chainOf_last] at hAf
  have hAsub : A.carrier ⊆ segment ℝ (D.pos u) p ∪ γ.carrier ∪ segment ℝ (D.pos v) q := by
    refine hAc.trans (Set.iUnion_subset fun i => ?_)
    have := chainOf_subset (D.pos u) (D.pos v) γ i
    rwa [hγs, hγf, segment_symm ℝ q] at this
  -- the two segments
  have hsegu : ∀ z ∈ segment ℝ (D.pos u) p, z = D.pos u ∨
      (z ∈ F ∧ z ∉ ray0 w ∧ dist z (D.pos u) < d / 2) := by
    intro z hz
    rcases segment_param ht₁ hz with h | ⟨t, ht, htt, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨hFu t ht (htt.trans ht₁εu), hLu t ht (htt.trans ht₁δu), hnear ht htt hu'⟩
  have hsegv : ∀ z ∈ segment ℝ (D.pos v) q, z = D.pos v ∨
      (z ∈ F ∧ z ∉ ray0 w ∧ dist z (D.pos v) < d / 2) := by
    intro z hz
    rcases segment_param ht₁ hz with h | ⟨t, ht, htt, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨hFv t ht (htt.trans ht₁εv), hLv t ht (htt.trans ht₁δv), hnear ht htt hv'⟩
  have hAinner : A.inner ⊆ F := by
    intro z ⟨hz, hze⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, hAs, hAf] at hze
    rcases hAsub hz with (hz | hz) | hz
    · rcases hsegu z hz with h | h
      · exact absurd h hze.1
      · exact h.1
    · exact hγF hz
    · rcases hsegv z hz with h | h
      · exact absurd h hze.2
      · exact h.1
  have hAL : ∀ z ∈ A.carrier, z ∈ ray0 w → z = 0 := by
    intro z hz hzL
    rcases hAsub hz with (hz | hz) | hz
    · rcases hsegu z hz with h | h
      · exact hL z (h ▸ pos_mem_points D u) hzL
      · exact absurd hzL h.2.1
    · exact absurd hzL (Set.disjoint_left.1 hγL hz)
    · rcases hsegv z hz with h | h
      · exact hL z (h ▸ pos_mem_points D v) hzL
      · exact absurd hzL h.2.1
  -- the directions at the two ends
  have hdu : ∃ l : ℝ, 0 < l ∧ A.startDir = l * (p - D.pos u) := by
    refine startDir_eq_of_subset hAs
      (γ.isCompact_carrier.isClosed.union (isCompact_segment' (D.pos v) q).isClosed)
      ?_ (by rw [← Set.union_assoc]; exact hAsub)
    rintro (h | h)
    · exact hγp h (pos_mem_points D u)
    · rcases hsegv _ h with h' | h'
      · exact D.pos_injective.ne huv h'
      · have := h'.2.2
        linarith
  have hdv : ∃ l : ℝ, 0 < l ∧ A.reverse.startDir = l * (q - D.pos v) := by
    refine startDir_eq_of_subset (by rw [PolygonalArc.start_reverse, hAf])
      ((isCompact_segment' (D.pos u) p).isClosed.union γ.isCompact_carrier.isClosed) ?_ ?_
    · rintro (h | h)
      · rcases hsegu _ h with h' | h'
        · exact D.pos_injective.ne huv h'.symm
        · have := h'.2.2
          rw [_root_.dist_comm] at this
          linarith
      · exact hγp h (pos_mem_points D v)
    · rw [PolygonalArc.carrier_reverse]
      intro z hz
      rcases hAsub hz with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  -- the drawing
  have hn' : s(u, v) ∉ H.edgeSet := fun h => hn h
  have h₅ : ∀ w', D.pos w' ∉ A.inner := fun w' h => hFc (hAinner h) (pos_mem_points D w')
  have h₇ : ∀ e ∈ H.edgeSet, Disjoint A.inner (D.arc e).carrier := fun e he =>
    Set.disjoint_left.2 fun z hz hz' => hFc (hAinner hz) (carrier_subset_points D he hz')
  have h₈ : ∀ e ∈ H.edgeSet, Disjoint (D.arc e).inner A.carrier := by
    intro e he
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    rcases mem_or_eq_of_mem_carrier A hz' with h | h | h
    · exact hFc (hAinner h) (inner_subset_points D he hz)
    · rw [h, hAs] at hz; exact D.pos_notMem_inner e he u hz
    · rw [h, hAf] at hz; exact D.pos_notMem_inner e he v hz
  obtain ⟨lu, hlu, hAu⟩ := hdu
  obtain ⟨lv, hlv, hAv⟩ := hdv
  refine ⟨insertArc D huv hn' D.pos A D.pos_injective (fun _ _ => rfl) hAs hAf h₅ D.pos_notMem_inner h₇ h₈,
    fun _ => rfl, ?_, fun x hx => dir_insertArc_old D huv hn' x hx rfl, ⟨lu * t₁, mul_pos hlu ht₁, ?_⟩,
    ⟨lv * t₁, mul_pos hlv ht₁, ?_⟩⟩
  · intro z hz hzL
    rcases points_insertArc_subset D huv hn' hz with (hz | hz) | hz
    · obtain ⟨w', rfl⟩ := hz
      exact hL _ (pos_mem_points D w') hzL
    · exact hL z hz hzL
    · exact hAL z hz hzL
  · intro x hx
    rw [dir_insertArc_uv D huv hn' x hx, hAu]
    simp [p]; ring
  · intro x hx
    rw [dir_insertArc_vu D huv hn' x hx, hAv]
    simp [q]; ring

end RealizationAux
