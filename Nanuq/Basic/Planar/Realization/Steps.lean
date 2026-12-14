module

public import Nanuq.Basic.Planar.Realization.Insert

/-!
# The steps of the realization

The realization draws a growing spanning subgraph `H` of `G`, keeping the invariant
`SimpleGraph.RotationSystem.RealizationInv`: the arc of each dart of `H` leaves its tail in the direction `omega`
turned by a factor `c v` at its tail `v`, with `c u₀ = 1` at a chosen vertex `u₀`, which is drawn at the origin; and
the drawing meets the ray from the origin in the direction `w` only at the origin. It starts from the drawing of the
empty graph (`realizationInv_bot`), adds pendant edges to isolated vertices (`realizationInv_leaf`) until every vertex
is reached from `u₀` (`exists_realizationInv_reachable`), then adds the other edges inside faces
(`realizationInv_chord`) until the whole of `G` is drawn (`exists_realizationInv_top`).
-/

@[expose] public noncomputable section

open Set Complex Metric SimpleGraph

namespace SimpleGraph.RotationSystem

variable {V : Type*} [Finite V] {G : SimpleGraph V} (R : G.RotationSystem) (u₀ : V) (w : ℂ)

/-- The invariant of the realization, for a drawing of a spanning subgraph `H` of `G`. -/
def RealizationInv (H : SimpleGraph V) (D : H.PlaneDrawing) : Prop :=
  ∃ h : H ≤ G, ∃ c : V → ℂ, (∀ v, c v ≠ 0) ∧ c u₀ = 1 ∧ DirectionInv R h D c ∧ D.pos u₀ = 0 ∧
    ∀ z ∈ D.points, z ∈ ray0 w → z = 0

/-- A ray from the origin is closed. -/
private theorem isClosed_ray0 {w : ℂ} (hw : w ≠ 0) : IsClosed (ray0 w) := by
  have : ray0 w = (fun z => z / w) ⁻¹' {z | z.im = 0 ∧ 0 ≤ z.re} := by
    ext z
    simp only [ray0, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mul_div_cancel_right₀ _ hw]
      simp [ht]
    · rintro ⟨h1, h2⟩
      refine ⟨(z / w).re, h2, ?_⟩
      have : ((z / w).re : ℂ) = z / w := Complex.ext (by simp) (by simp [h1])
      rw [this, div_mul_cancel₀ _ hw]
  rw [this]
  exact (isClosed_eq continuous_im continuous_const |>.inter
    (isClosed_le continuous_const continuous_re)).preimage (by fun_prop)

open scoped Classical in
/-- The positions of the vertices in the drawing of the empty graph, as multiples of `w`: `0` for `u₀`, distinct
negative numbers for the others. -/
def kBot (e : V → ℕ) (v : V) : ℝ := if v = u₀ then 0 else -((e v : ℝ) + 1)

omit [Finite V] in
/-- The vertices other than `u₀` get negative multiples of `w`. -/
private theorem kBot_neg (e : V → ℕ) {v : V} (hv : v ≠ u₀) : kBot u₀ e v < 0 := by
  simp only [kBot, hv, ↓reduceIte]
  linarith [(Nat.cast_nonneg (e v) : (0 : ℝ) ≤ e v)]

omit [Finite V] in
/-- Distinct vertices get distinct multiples of `w`. -/
theorem kBot_injective (e : V → ℕ) (he : Function.Injective e) : Function.Injective (kBot u₀ e) := by
  intro a b hab
  by_cases ha : a = u₀ <;> by_cases hb : b = u₀
  · rw [ha, hb]
  · have := kBot_neg u₀ e hb
    rw [← hab] at this
    simp [kBot, ha] at this
  · have := kBot_neg u₀ e ha
    rw [hab] at this
    simp [kBot, hb] at this
  · simp only [kBot, ha, hb, ↓reduceIte, neg_inj, add_left_inj, Nat.cast_inj] at hab
    exact he hab

/-- The drawing of the empty graph: `u₀` at the origin, the other vertices on the ray opposite to `w`. -/
def drawBot {w : ℂ} (hw : w ≠ 0) (e : V → ℕ) (he : Function.Injective e) :
    (⊥ : SimpleGraph V).PlaneDrawing where
  pos v := (kBot u₀ e v : ℂ) * w
  pos_injective a b hab := kBot_injective u₀ e he (Complex.ofReal_injective (mul_right_cancel₀ hw hab))
  arc _ := default
  map_eq e he := by simp at he
  pos_notMem_inner e he := by simp at he
  disjoint_inner e he := by simp at he

variable {R u₀ w}

/-- The drawing of the empty graph satisfies the invariant. -/
theorem realizationInv_bot (hw : w ≠ 0) (e : V → ℕ) (he : Function.Injective e) :
    RealizationInv R u₀ w ⊥ (drawBot u₀ hw e he) := by
  refine ⟨bot_le, fun _ => 1, fun _ => one_ne_zero, rfl, fun x => absurd x.adj (by simp),
    by simp [drawBot, kBot], ?_⟩
  rintro z (⟨v, rfl⟩ | hz) ⟨t, ht, hzt⟩
  · by_cases hv : v = u₀
    · simp [drawBot, kBot, hv]
    · exfalso
      have h1 : kBot u₀ e v = t := Complex.ofReal_injective (mul_right_cancel₀ hw hzt)
      linarith [kBot_neg u₀ e hv]
  · simp at hz

/-- The directions of the drawing of `H ⊔ edge u v`, when the old darts keep theirs. -/
private theorem dirInv_sup {H : SimpleGraph V} (h : H ≤ G) {D : H.PlaneDrawing} {c c' : V → ℂ}
    (hdir : DirectionInv R h D c)
    {u v : V} (huv : G.Adj u v) {D' : (H ⊔ edge u v).PlaneDrawing}
    (hold : ∀ x : (H ⊔ edge u v).Dart, ∀ hx : x.edge ∈ H.edgeSet, D'.dir x = D.dir ⟨x.toProd, hx⟩)
    (hc : ∀ x : H.Dart, c' x.fst = c x.fst)
    (huv' : ∀ x : (H ⊔ edge u v).Dart, x.toProd = (u, v) →
      ∃ r : ℝ, 0 < r ∧ D'.dir x = r * (c' u * omega R ⟨(u, v), huv⟩))
    (hvu' : ∀ x : (H ⊔ edge u v).Dart, x.toProd = (v, u) →
      ∃ r : ℝ, 0 < r ∧ D'.dir x = r * (c' v * omega R ⟨(v, u), huv.symm⟩)) :
    DirectionInv R (sup_edge_le h huv) D' c' := by
  intro x
  by_cases hx : x.edge ∈ H.edgeSet
  · obtain ⟨r, hr, hD⟩ := hdir ⟨x.toProd, hx⟩
    refine ⟨r, hr, ?_⟩
    rw [hold x hx, hD, hc ⟨x.toProd, hx⟩]
    rfl
  · have he := (mem_edgeSet_sup_edge huv.ne).1 x.edge_mem
    rcases he with he | he
    · exact absurd he hx
    · have : s(x.fst, x.snd) = s(u, v) := he
      rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp : x.toProd = (u, v) := Prod.ext h1 h2
        obtain ⟨r, hr, hD⟩ := huv' x hp
        refine ⟨r, hr, ?_⟩
        rw [hD, h1]
        congr 3
        exact Dart.ext _ _ hp.symm
      · have hp : x.toProd = (v, u) := Prod.ext h1 h2
        obtain ⟨r, hr, hD⟩ := hvu' x hp
        refine ⟨r, hr, ?_⟩
        rw [hD, h1]
        congr 3
        exact Dart.ext _ _ hp.symm

/-- The new dart `(u, v)` points strictly inside the corner after the dart `y` of `H` at `u` that the restricted
rotation puts before it. -/
private theorem corner_dir {H : SimpleGraph V} {h : H ≤ G} {D : H.PlaneDrawing} {c : V → ℂ} (hc0 : ∀ v, c v ≠ 0)
    (hdir : DirectionInv R h D c) {u v : V} (huv : G.Adj u v) (hn : ¬ H.Adj u v) (x₀ : H.Dart) (hx₀ : x₀.fst = u)
    {y : G.Dart} (hy : (restrict R (H ⊔ edge u v)).rot y = ⟨(u, v), huv⟩) :
    ∃ hyH : y.edge ∈ H.edgeSet, y.fst = u ∧
      gap (D.dir (ofG y hyH)) (c u * omega R ⟨(u, v), huv⟩) <
        gap (D.dir (ofG y hyH)) (D.dir (D.rotationSystem.rot (ofG y hyH))) := by
  obtain ⟨hyu, hyH, hgap⟩ := corner_spec R huv hn (y₀ := toG h x₀) hx₀ (edge_toG h x₀) hy
  refine ⟨hyH, hyu, ?_⟩
  set yH := ofG y hyH
  obtain ⟨r, hr, hD⟩ := hdir yH
  have hyHu : yH.fst = u := hyu
  rw [gap_dir_eq R hc0 hdir (D.rotationSystem.fst_rot yH), toG_rot_rotationSystem R hc0 hdir]
  rw [hD, gap_ofReal_mul_left hr, hyHu, gap_mul_mul (hc0 u) (omega_ne_zero R _) (omega_ne_zero R _)]
  exact hgap

/-- A direction strictly inside the corner after `x` misses the rays of the darts at the tail of `x`. -/
private theorem ne_mul_dir_of_gap_lt {H : SimpleGraph V} (D : H.PlaneDrawing) {x : H.Dart} {ζ : ℂ}
    (hζ : gap (D.dir x) ζ < gap (D.dir x) (D.dir (D.rotationSystem.rot x))) (x' : H.Dart) (hx' : x'.fst = x.fst)
    (s : ℝ) (hs : 0 < s) : ζ ≠ s * D.dir x' := by
  intro h
  rw [h, gap_ofReal_mul_right hs] at hζ
  exact absurd (D.gap_rot_le x x' hx') (not_le.2 hζ)

/-- Points of a direction strictly inside the corner after `x` lie, near the tail, in the face on the right of the
next dart. -/
theorem _root_.SimpleGraph.PlaneDrawing.exists_ray_mem_dartFace {H : SimpleGraph V} (D : H.PlaneDrawing) {x : H.Dart}
    {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : gap (D.dir x) ζ < gap (D.dir x) (D.dir (D.rotationSystem.rot x))) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t ≤ ε → D.pos x.fst + t * ζ ∈ D.dartFace (D.rotationSystem.rot x) := by
  obtain ⟨ε, hε, hsec⟩ := PlaneDrawing.exists_sector D x
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  refine ⟨ε / (2 * ‖ζ‖), div_pos hε (by positivity), fun t ht hte => hsec _ ?_ ?_ ?_⟩
  · intro h
    have : (t : ℂ) * ζ = 0 := by linear_combination h
    simp only [mul_eq_zero, ofReal_eq_zero] at this
    rcases this with h' | h'
    · exact ht.ne' h'
    · exact hζ0 h'
  · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have h1 : t * ‖ζ‖ ≤ ε / (2 * ‖ζ‖) * ‖ζ‖ := by gcongr
    have h2 : ε / (2 * ‖ζ‖) * ‖ζ‖ = ε / 2 := by field_simp
    linarith
  · rw [add_sub_cancel_left, gap_ofReal_mul_right ht]
    exact hζ

/-- Near its tail, the ray of a dart of `G` in its prescribed direction misses the ray `L` from the origin. -/
private theorem exists_notMem_ray0 (hwdir : ∀ a : G.Dart, a.fst = u₀ → ∀ s : ℝ, 0 < s → w ≠ s * omega R a)
    (hw : w ≠ 0) {H : SimpleGraph V} {D : H.PlaneDrawing} {c : V → ℂ} (hc0 : ∀ v, c v ≠ 0)
    (hcu₀ : c u₀ = 1) (hpos : D.pos u₀ = 0) (hray : ∀ z ∈ D.points, z ∈ ray0 w → z = 0) (a : G.Dart) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ → D.pos a.fst + t * (c a.fst * omega R a) ∉ ray0 w := by
  have hζ : c a.fst * omega R a ≠ 0 := mul_ne_zero (hc0 _) (omega_ne_zero R a)
  by_cases hu : a.fst = u₀
  · refine ⟨1, one_pos, fun t ht _ ⟨t', ht', h⟩ => ?_⟩
    rw [hu, hpos, hcu₀, zero_add, one_mul] at h
    have ht'0 : t' ≠ 0 := by
      rintro rfl
      simp only [ofReal_zero, zero_mul, mul_eq_zero, ofReal_eq_zero] at h
      rcases h with h | h
      · exact ht.ne' h
      · exact omega_ne_zero R a h
    refine hwdir a hu (t / t') (div_pos ht (lt_of_le_of_ne ht' (Ne.symm ht'0))) ?_
    have : (t' : ℂ) ≠ 0 := by exact_mod_cast ht'0
    push_cast
    field_simp
    linear_combination -h
  · have hnot : D.pos a.fst ∉ ray0 w := fun h =>
      hu (D.pos_injective ((hray _ (PlaneDrawing.pos_mem_points D _) h).trans hpos.symm))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((isClosed_ray0 hw).isOpen_compl.mem_nhds hnot)
    have hn : 0 < ‖c a.fst * omega R a‖ := norm_pos_iff.2 hζ
    refine ⟨ε / (2 * ‖c a.fst * omega R a‖), div_pos hε (by positivity), fun t ht hte => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
    have h1 : t * ‖c a.fst * omega R a‖ ≤ ε / (2 * ‖c a.fst * omega R a‖) * ‖c a.fst * omega R a‖ := by gcongr
    have h2 : ε / (2 * ‖c a.fst * omega R a‖) * ‖c a.fst * omega R a‖ = ε / 2 := by field_simp
    linarith

/-- **The pendant step.** An edge `uv` of `G` to a vertex `v ≠ u₀` that is isolated in `H` can be added, drawn as a
short segment in the direction of its dart at `u`, with `v` moved to its end. -/
private theorem realizationInv_leaf (hw : w ≠ 0) (hwdir : ∀ a : G.Dart, a.fst = u₀ → ∀ s : ℝ, 0 < s → w ≠ s * omega R a)
    {H : SimpleGraph V} {D : H.PlaneDrawing} (hI : RealizationInv R u₀ w H D) {u v : V} (huv : G.Adj u v)
    (hv : ∀ x, ¬ H.Adj v x) (hvu₀ : v ≠ u₀) :
    ∃ D' : (H ⊔ edge u v).PlaneDrawing, RealizationInv R u₀ w (H ⊔ edge u v) D' := by
  classical
  obtain ⟨h, c, hc0, hcu₀, hdir, hpos, hray⟩ := hI
  set a : G.Dart := ⟨(u, v), huv⟩
  set ζ := c u * omega R a
  have hne : u ≠ v := huv.ne
  have hζ : ζ ≠ 0 := mul_ne_zero (hc0 u) (omega_ne_zero R a)
  have hn : ¬ H.Adj u v := fun h' => hv u h'.symm
  have hrayζ : ∀ x : H.Dart, x.fst = u → ∀ s : ℝ, 0 < s → ζ ≠ s * D.dir x := by
    intro x hx
    set y := (restrict R (H ⊔ edge u v)).rot.symm a
    have hy : (restrict R (H ⊔ edge u v)).rot y = a := Equiv.apply_symm_apply _ _
    obtain ⟨hyH, hyu, hgap⟩ := corner_dir hc0 hdir huv hn x hx hy
    exact ne_mul_dir_of_gap_lt D hgap x (by rw [hx]; exact hyu.symm)
  obtain ⟨s, hs, D', hpos', hpts, hold, huv', hvu'⟩ :=
    PlaneDrawing.exists_leaf D hne hv hζ hrayζ (exists_notMem_ray0 hwdir hw hc0 hcu₀ hpos hray a)
  set b : G.Dart := ⟨(v, u), huv.symm⟩
  set c' := Function.update c v (-(c u * omega R a) / omega R b)
  have hc'v : c' v = -(c u * omega R a) / omega R b := Function.update_self _ _ _
  have hc' : ∀ x, x ≠ v → c' x = c x := fun x hx => Function.update_of_ne hx _ _
  refine ⟨D', sup_edge_le h huv, c', fun x => ?_, by rw [hc' u₀ hvu₀.symm, hcu₀], dirInv_sup h hdir huv hold
    (fun x => hc' _ fun hxv => hv x.snd (hxv ▸ x.adj)) (fun x hx => ⟨s, hs, ?_⟩) (fun x hx => ⟨s, hs, ?_⟩),
    by rw [hpos' u₀ hvu₀.symm, hpos], fun z hz hzL => hray z (hpts z hz hzL) hzL⟩
  · by_cases hxv : x = v
    · rw [hxv, hc'v]
      exact div_ne_zero (neg_ne_zero.2 hζ) (omega_ne_zero R b)
    · rw [hc' x hxv]; exact hc0 x
  · rw [huv' x hx, hc' u hne]
  · rw [hvu' x hx, hc'v]
    have := omega_ne_zero R b
    field_simp
    simp only [ζ, b]
    ring

omit [Finite V] in
/-- In a connected graph with at least two vertices, every vertex has a neighbour. -/
private theorem exists_adj_of_preconnected [Nontrivial V] {H : SimpleGraph V} (hH : H.Preconnected) (u : V) :
    ∃ x, H.Adj u x := by
  obtain ⟨x, hx⟩ := exists_ne u
  obtain ⟨p⟩ := hH u x
  cases p with
  | nil => exact absurd rfl hx
  | cons h _ => exact ⟨_, h⟩

/-- **The face step.** In a planar rotation system, an edge `uv` of `G` between two vertices of a connected spanning
subgraph `H` can be added: the corners of its two darts lie on one face of `H` (`sameFace_corners`), and the edge is
drawn inside it (`exists_chord`). -/
private theorem realizationInv_chord [Nontrivial V] (hR : R.IsPlanar) (hw : w ≠ 0)
    (hwdir : ∀ a : G.Dart, a.fst = u₀ → ∀ s : ℝ, 0 < s → w ≠ s * omega R a)
    {H : SimpleGraph V} {D : H.PlaneDrawing} (hI : RealizationInv R u₀ w H D) (hconn : H.Connected) {u v : V}
    (huv : G.Adj u v) (hn : ¬ H.Adj u v) :
    ∃ D' : (H ⊔ edge u v).PlaneDrawing, RealizationInv R u₀ w (H ⊔ edge u v) D' := by
  obtain ⟨h, c, hc0, hcu₀, hdir, hpos, hray⟩ := hI
  set a : G.Dart := ⟨(u, v), huv⟩
  set b : G.Dart := ⟨(v, u), huv.symm⟩
  have hne : u ≠ v := huv.ne
  have hn' : ¬ H.Adj v u := fun h' => hn h'.symm
  set y := (restrict R (H ⊔ edge u v)).rot.symm a
  have hy : (restrict R (H ⊔ edge u v)).rot y = a := Equiv.apply_symm_apply _ _
  set z := (restrict R (H ⊔ edge u v)).rot.symm b
  have hz : (restrict R (H ⊔ edge u v)).rot z = b := Equiv.apply_symm_apply _ _
  have hz' : (restrict R (H ⊔ edge v u)).rot z = ⟨(v, u), huv.symm⟩ := by rw [edge_comm]; exact hz
  obtain ⟨xu, hxu⟩ := exists_adj_of_preconnected hconn.preconnected u
  obtain ⟨xv, hxv⟩ := exists_adj_of_preconnected hconn.preconnected v
  obtain ⟨hyH, hyu, hgu⟩ := corner_dir hc0 hdir huv hn ⟨(u, xu), hxu⟩ rfl hy
  obtain ⟨hzH, hzv, hgv⟩ := corner_dir hc0 hdir huv.symm hn' ⟨(v, xv), hxv⟩ rfl hz'
  set yH := ofG y hyH
  set zH := ofG z hzH
  have hsf := sameFace_corners R hR h hconn.preconnected huv hn hy hz hyH hzH
  have hsf' : (restrict R H).SameFace (toG h (D.rotationSystem.rot yH)) (toG h (D.rotationSystem.rot zH)) := by
    rw [toG_rot_rotationSystem R hc0 hdir, toG_rot_rotationSystem R hc0 hdir]
    exact hsf
  have hF : D.dartFace (D.rotationSystem.rot yH) = D.dartFace (D.rotationSystem.rot zH) :=
    (D.dartFace_eq_dartFace_iff hconn _ _).2 (sameFace_of_restrict R hc0 hdir hsf')
  have hζu : c u * omega R a ≠ 0 := mul_ne_zero (hc0 u) (omega_ne_zero R a)
  have hζv : c v * omega R b ≠ 0 := mul_ne_zero (hc0 v) (omega_ne_zero R b)
  obtain ⟨εu, hεu, hFu⟩ := PlaneDrawing.exists_ray_mem_dartFace D hζu hgu
  obtain ⟨εv, hεv, hFv⟩ := PlaneDrawing.exists_ray_mem_dartFace D hζv hgv
  have hyHu : yH.fst = u := hyu
  have hzHv : zH.fst = v := hzv
  rw [hyHu] at hFu
  rw [hzHv, ← hF] at hFv
  have h0 : (0 : ℂ) ∈ D.points := hpos ▸ PlaneDrawing.pos_mem_points D u₀
  obtain ⟨D', hpos', hray', hold, ⟨su, hsu, huv'⟩, ⟨sv, hsv, hvu'⟩⟩ :=
    PlaneDrawing.exists_chord D hne hn (D.dartFace_mem_faces _) hζu hζv ⟨εu, hεu, hFu⟩ ⟨εv, hεv, hFv⟩ hw h0 hray
      (exists_notMem_ray0 hwdir hw hc0 hcu₀ hpos hray a) (exists_notMem_ray0 hwdir hw hc0 hcu₀ hpos hray b)
  exact ⟨D', sup_edge_le h huv, c, hc0, hcu₀, dirInv_sup h hdir huv hold (fun _ => rfl)
    (fun x hx => ⟨su, hsu, huv' x hx⟩) (fun x hx => ⟨sv, hsv, hvu' x hx⟩), by rw [hpos', hpos], hray'⟩

/-- The pendant steps, until every vertex is reached from `u₀`. -/
theorem exists_realizationInv_reachable (hG : G.Connected) (hw : w ≠ 0)
    (hwdir : ∀ a : G.Dart, a.fst = u₀ → ∀ s : ℝ, 0 < s → w ≠ s * omega R a) :
    ∀ N : ℕ, ∀ (H : SimpleGraph V) (D : H.PlaneDrawing), RealizationInv R u₀ w H D →
      (∀ x, H.Reachable u₀ x ∨ ∀ y, ¬ H.Adj x y) → {x | ¬ H.Reachable u₀ x}.ncard ≤ N →
      ∃ (H' : SimpleGraph V) (D' : H'.PlaneDrawing), RealizationInv R u₀ w H' D' ∧ ∀ x, H'.Reachable u₀ x := by
  intro N
  induction N with
  | zero =>
    intro H D hI _ hN
    refine ⟨H, D, hI, fun x => ?_⟩
    have h0 : {x | ¬ H.Reachable u₀ x} = ∅ := (Set.ncard_eq_zero (s := {x | ¬ H.Reachable u₀ x})).1 (by omega)
    by_contra hx
    exact (Set.eq_empty_iff_forall_notMem.1 h0 x) hx
  | succ N ih =>
    intro H D hI hreach hN
    by_cases hall : ∀ x, H.Reachable u₀ x
    · exact ⟨H, D, hI, hall⟩
    simp only [not_forall] at hall
    obtain ⟨x₁, hx₁⟩ := hall
    obtain ⟨p⟩ := hG.preconnected u₀ x₁
    obtain ⟨d, -, hdu, hdv⟩ := p.exists_boundary_dart {x | H.Reachable u₀ x} (Reachable.refl u₀) hx₁
    set u := d.fst
    set v := d.snd
    have huv : G.Adj u v := d.adj
    have hne : u ≠ v := huv.ne
    have hv : ∀ y, ¬ H.Adj v y := (hreach v).resolve_left hdv
    have hvu₀ : v ≠ u₀ := by
      intro h
      apply hdv
      show H.Reachable u₀ v
      rw [h]
    obtain ⟨D', hI'⟩ := realizationInv_leaf hw hwdir hI huv hv hvu₀
    have hle : H ≤ H ⊔ edge u v := le_sup_left
    have hreach' : ∀ x, (H ⊔ edge u v).Reachable u₀ x ∨ ∀ y, ¬ (H ⊔ edge u v).Adj x y := by
      intro x
      by_cases hx : H.Reachable u₀ x
      · exact Or.inl (hx.mono hle)
      by_cases hxv : x = v
      · rw [hxv]
        exact Or.inl ((Reachable.mono hle hdu).trans (adj_sup_edge hne).reachable)
      · refine Or.inr fun y hy => ?_
        rcases (sup_adj _ _ _ _).1 hy with hy | hy
        · exact (hreach x).resolve_left hx y hy
        · rw [edge_adj] at hy
          rcases hy.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hx hdu
          · exact hxv rfl
    refine ih _ D' hI' hreach' (Nat.lt_succ_iff.1 (lt_of_lt_of_le ?_ hN))
    refine Set.ncard_lt_ncard ⟨fun x hx h => hx (h.mono hle), fun hsub => ?_⟩ (Set.toFinite _)
    exact hsub hdv ((Reachable.mono hle hdu).trans (adj_sup_edge hne).reachable)

/-- The face steps, until every edge of `G` is drawn. -/
theorem exists_realizationInv_top [Nontrivial V] (hR : R.IsPlanar) (hw : w ≠ 0)
    (hwdir : ∀ a : G.Dart, a.fst = u₀ → ∀ s : ℝ, 0 < s → w ≠ s * omega R a) :
    ∀ N : ℕ, ∀ (H : SimpleGraph V) (D : H.PlaneDrawing), RealizationInv R u₀ w H D → H.Connected →
      (G.edgeSet \ H.edgeSet).ncard ≤ N → ∃ D' : G.PlaneDrawing, RealizationInv R u₀ w G D' := by
  have hdone : ∀ (H : SimpleGraph V) (D : H.PlaneDrawing), RealizationInv R u₀ w H D → G.edgeSet ⊆ H.edgeSet →
      ∃ D' : G.PlaneDrawing, RealizationInv R u₀ w G D' := by
    intro H D hI hsub
    obtain ⟨h, hrest⟩ := hI
    have hHG : H = G := le_antisymm h (edgeSet_subset_edgeSet.1 hsub)
    subst hHG
    exact ⟨D, h, hrest⟩
  intro N
  induction N with
  | zero =>
    intro H D hI _ hN
    have h0 : G.edgeSet \ H.edgeSet = ∅ := (Set.ncard_eq_zero (s := G.edgeSet \ H.edgeSet)).1 (by omega)
    exact hdone H D hI (Set.sdiff_eq_empty.1 h0)
  | succ N ih =>
    intro H D hI hconn hN
    by_cases hsub : G.edgeSet ⊆ H.edgeSet
    · exact hdone H D hI hsub
    obtain ⟨e, heG, heH⟩ := Set.not_subset.1 hsub
    induction e using Sym2.ind with
    | h u v =>
      have huv : G.Adj u v := heG
      have hn : ¬ H.Adj u v := heH
      obtain ⟨D', hI'⟩ := realizationInv_chord hR hw hwdir hI hconn huv hn
      have hle : H ≤ H ⊔ edge u v := le_sup_left
      refine ih _ D' hI' (hconn.mono hle) (Nat.lt_succ_iff.1 (lt_of_lt_of_le ?_ hN))
      refine Set.ncard_lt_ncard ⟨fun e he => ⟨he.1, fun h => he.2 (edgeSet_mono hle h)⟩, fun hsub' => ?_⟩
        (Set.toFinite _)
      have := (hsub' ⟨heG, heH⟩).2
      exact this ((mem_edgeSet_sup_edge huv.ne).2 (Or.inr rfl))

end SimpleGraph.RotationSystem
