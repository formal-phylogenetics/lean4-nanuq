module

public import Nanuq.Basic.Planar.Theta.Local
public import Nanuq.Basic.Planar.Theta.Walk
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# A square grid

The square grid of mesh `ε` through `x₀ + i ε` and `y₀ + j ε` (`i, j ∈ ℤ`): its cells, closed squares, vertices
and sides, and the position of a polygonal arc with respect to it. Generic offsets put an arc in general position:
no corner of the arc on a grid line and no vertex of the grid on the arc
(`PolygonalArc.Theta.exists_generic_grid`). The arc then meets the grid lines in finitely many points, inner points of
its segments, where it crosses a single side of the grid (`PolygonalArc.Theta.finite_carrier_inter_onGrid`).

This is the grid of the parity argument for Diestel's Lemma 4.1.3 (`Nanuq/Basic/Planar/Theta/Parity.lean`).
-/

@[expose] public noncomputable section

open Set Filter Topology Metric

namespace PolygonalArc.Theta

/-! ### One coordinate -/

section Line

variable {t₀ ε : ℝ}

/-- `x` is on one of the lines `t₀ + i ε`, `i ∈ ℤ`. -/
def OnLine (t₀ ε x : ℝ) : Prop := ∃ i : ℤ, x = t₀ + i * ε

/-- The index of the cell `[t₀ + i ε, t₀ + (i + 1) ε)` of `x`. -/
def cell (t₀ ε x : ℝ) : ℤ := ⌊(x - t₀) / ε⌋

theorem cell_eq_iff (hε : 0 < ε) {x : ℝ} {i : ℤ} : cell t₀ ε x = i ↔ t₀ + i * ε ≤ x ∧ x < t₀ + (i + 1) * ε := by
  rw [cell, Int.floor_eq_iff, le_div_iff₀ hε, div_lt_iff₀ hε]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem cell_le (hε : 0 < ε) (x : ℝ) : t₀ + cell t₀ ε x * ε ≤ x := ((cell_eq_iff hε).1 rfl).1

theorem lt_cell (hε : 0 < ε) (x : ℝ) : x < t₀ + (cell t₀ ε x + 1) * ε := ((cell_eq_iff hε).1 rfl).2

theorem cell_of_eq (hε : 0 < ε) {x : ℝ} {i : ℤ} (h : x = t₀ + i * ε) : cell t₀ ε x = i :=
  (cell_eq_iff hε).2 ⟨h.ge, by rw [h]; linarith⟩

theorem onLine_iff (hε : 0 < ε) {x : ℝ} : OnLine t₀ ε x ↔ x = t₀ + cell t₀ ε x * ε := by
  refine ⟨fun ⟨i, hi⟩ => by rw [cell_of_eq hε hi]; exact hi, fun h => ⟨_, h⟩⟩

/-- Off the lines, the cell is strictly inside. -/
theorem cell_lt (hε : 0 < ε) {x : ℝ} (h : ¬ OnLine t₀ ε x) : t₀ + cell t₀ ε x * ε < x :=
  lt_of_le_of_ne (cell_le hε x) fun e => h ⟨_, e.symm⟩

/-- Off the lines, the cell is locally constant. -/
theorem eventually_cell_eq (hε : 0 < ε) {x : ℝ} (h : ¬ OnLine t₀ ε x) :
    ∀ᶠ y in 𝓝 x, cell t₀ ε y = cell t₀ ε x := by
  filter_upwards [lt_mem_nhds (cell_lt hε h), gt_mem_nhds (lt_cell hε x)] with y h1 h2
  exact (cell_eq_iff hε).2 ⟨h1.le, h2⟩

/-- Just after a line, the cell is that of the line. -/
theorem cell_add (hε : 0 < ε) {i : ℤ} {a : ℝ} (ha : 0 ≤ a) (ha' : a < ε) :
    cell t₀ ε (t₀ + i * ε + a) = i :=
  (cell_eq_iff hε).2 ⟨by linarith, by linarith⟩

/-- Just before a line, the cell is the one before. -/
theorem cell_sub (hε : 0 < ε) {i : ℤ} {a : ℝ} (ha : 0 < a) (ha' : a ≤ ε) :
    cell t₀ ε (t₀ + i * ε - a) = i - 1 :=
  (cell_eq_iff hε).2 ⟨by push_cast; linarith, by push_cast; linarith⟩

end Line

/-! ### The grid -/

/-- A square grid of the plane: mesh `ε`, lines `re = x₀ + i ε` and `im = y₀ + j ε`. -/
structure Grid where
  ε : ℝ
  x₀ : ℝ
  y₀ : ℝ
  ε_pos : 0 < ε

namespace Grid

variable (g : Grid)

/-- `z` is on a vertical line of the grid. -/
def OnV (z : ℂ) : Prop := OnLine g.x₀ g.ε z.re

/-- `z` is on a horizontal line of the grid. -/
def OnH (z : ℂ) : Prop := OnLine g.y₀ g.ε z.im

/-- The cell of `z`: the index of the half-open square containing it. -/
def idx (z : ℂ) : ℤ × ℤ := (cell g.x₀ g.ε z.re, cell g.y₀ g.ε z.im)

/-- The closed square of index `s`. -/
def square (s : ℤ × ℤ) : Set ℂ :=
  {z | z.re ∈ Icc (g.x₀ + s.1 * g.ε) (g.x₀ + (s.1 + 1) * g.ε) ∧
    z.im ∈ Icc (g.y₀ + s.2 * g.ε) (g.y₀ + (s.2 + 1) * g.ε)}

/-- The vertex of index `s`. -/
def vtx (s : ℤ × ℤ) : ℂ := ⟨g.x₀ + s.1 * g.ε, g.y₀ + s.2 * g.ε⟩

/-- The vertical side from the vertex `s` up. -/
def vEdge (s : ℤ × ℤ) : Set ℂ := segment ℝ (g.vtx s) (g.vtx (s.1, s.2 + 1))

/-- The horizontal side from the vertex `s` to the right. -/
def hEdge (s : ℤ × ℤ) : Set ℂ := segment ℝ (g.vtx s) (g.vtx (s.1 + 1, s.2))

theorem vtx_up (s : ℤ × ℤ) : g.vtx (s.1, s.2 + 1) = g.vtx s + (g.ε : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [vtx]
  ring

theorem vtx_right (s : ℤ × ℤ) : g.vtx (s.1 + 1, s.2) = g.vtx s + (g.ε : ℂ) := by
  apply Complex.ext <;> simp [vtx]
  ring

theorem mem_square_idx (z : ℂ) : z ∈ g.square (g.idx z) :=
  ⟨⟨cell_le g.ε_pos _, (lt_cell g.ε_pos _).le⟩, ⟨cell_le g.ε_pos _, (lt_cell g.ε_pos _).le⟩⟩

theorem norm_sub_le_of_mem_square {s : ℤ × ℤ} {z w : ℂ} (hz : z ∈ g.square s) (hw : w ∈ g.square s) :
    ‖z - w‖ ≤ 2 * g.ε := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hw
  have e1 : |(z - w).re| ≤ g.ε := by rw [Complex.sub_re, abs_le]; constructor <;> linarith
  have e2 : |(z - w).im| ≤ g.ε := by rw [Complex.sub_im, abs_le]; constructor <;> linarith
  linarith

theorem mem_vEdge {s : ℤ × ℤ} {z : ℂ} :
    z ∈ g.vEdge s ↔ z.re = g.x₀ + s.1 * g.ε ∧ z.im ∈ Icc (g.y₀ + s.2 * g.ε) (g.y₀ + (s.2 + 1) * g.ε) := by
  have hε := g.ε_pos
  rw [vEdge, vtx_up, segment_eq_image']
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [add_sub_cancel_left, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, vtx]
    refine ⟨by ring, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(z.im - (g.y₀ + s.2 * g.ε)) / g.ε, ⟨div_nonneg (by linarith) hε.le, (div_le_one hε).2 (by linarith)⟩, ?_⟩
    apply Complex.ext
    · simp [vtx, h1]
    · simp [vtx]
      field_simp
      ring

theorem mem_hEdge {s : ℤ × ℤ} {z : ℂ} :
    z ∈ g.hEdge s ↔ z.im = g.y₀ + s.2 * g.ε ∧ z.re ∈ Icc (g.x₀ + s.1 * g.ε) (g.x₀ + (s.1 + 1) * g.ε) := by
  have hε := g.ε_pos
  rw [hEdge, vtx_right, segment_eq_image']
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [add_sub_cancel_left, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, vtx]
    refine ⟨by ring, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(z.re - (g.x₀ + s.1 * g.ε)) / g.ε, ⟨div_nonneg (by linarith) hε.le, (div_le_one hε).2 (by linarith)⟩, ?_⟩
    apply Complex.ext
    · simp [vtx]
      field_simp
      ring
    · simp [vtx, h1]

/-- A vertical side lies in the two squares on its sides. -/
theorem vEdge_subset {s : ℤ × ℤ} : g.vEdge s ⊆ g.square s ∩ g.square (s.1 - 1, s.2) := by
  intro z hz
  obtain ⟨h1, h2⟩ := (g.mem_vEdge).1 hz
  have hε := g.ε_pos
  refine ⟨⟨⟨h1.ge, by rw [h1]; linarith⟩, h2⟩, ⟨⟨by rw [h1]; push_cast; linarith, by rw [h1]; push_cast; linarith⟩, h2⟩⟩

/-- A horizontal side lies in the two squares on its sides. -/
theorem hEdge_subset {s : ℤ × ℤ} : g.hEdge s ⊆ g.square s ∩ g.square (s.1, s.2 - 1) := by
  intro z hz
  obtain ⟨h1, h2⟩ := (g.mem_hEdge).1 hz
  have hε := g.ε_pos
  refine ⟨⟨h2, ⟨h1.ge, by rw [h1]; linarith⟩⟩, ⟨h2, ⟨by rw [h1]; push_cast; linarith, by rw [h1]; push_cast; linarith⟩⟩⟩

/-- A point of a vertical line that is on no horizontal line lies on the vertical side of its own cell, and on no
other side. -/
theorem mem_vEdge_iff_of_onV {z : ℂ} (hv : g.OnV z) (hh : ¬ g.OnH z) {s : ℤ × ℤ} :
    z ∈ g.vEdge s ↔ s = g.idx z := by
  have hε := g.ε_pos
  rw [g.mem_vEdge]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext (cell_of_eq hε h1).symm ((cell_eq_iff hε).2 ⟨h2, lt_of_le_of_ne h3 fun e =>
      hh ⟨s.2 + 1, by rw [e]; push_cast; ring⟩⟩).symm
  · rintro rfl
    exact ⟨(onLine_iff hε).1 hv, cell_le hε _, (lt_cell hε _).le⟩

theorem mem_hEdge_iff_of_onH {z : ℂ} (hh : g.OnH z) (hv : ¬ g.OnV z) {s : ℤ × ℤ} :
    z ∈ g.hEdge s ↔ s = g.idx z := by
  have hε := g.ε_pos
  rw [g.mem_hEdge]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext ((cell_eq_iff hε).2 ⟨h2, lt_of_le_of_ne h3 fun e =>
      hv ⟨s.1 + 1, by rw [e]; push_cast; ring⟩⟩).symm (cell_of_eq hε h1).symm
  · rintro rfl
    exact ⟨(onLine_iff hε).1 hh, cell_le hε _, (lt_cell hε _).le⟩

theorem onV_of_mem_vEdge {s : ℤ × ℤ} {z : ℂ} (hz : z ∈ g.vEdge s) : g.OnV z := ⟨s.1, ((g.mem_vEdge).1 hz).1⟩

theorem onH_of_mem_hEdge {s : ℤ × ℤ} {z : ℂ} (hz : z ∈ g.hEdge s) : g.OnH z := ⟨s.2, ((g.mem_hEdge).1 hz).1⟩

theorem onV_vtx (s : ℤ × ℤ) : g.OnV (g.vtx s) := ⟨s.1, rfl⟩

theorem onH_vtx (s : ℤ × ℤ) : g.OnH (g.vtx s) := ⟨s.2, rfl⟩

/-- A point on both a vertical and a horizontal line is a vertex. -/
theorem eq_vtx_of_onV_of_onH {z : ℂ} (hv : g.OnV z) (hh : g.OnH z) : ∃ s, z = g.vtx s := by
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ := hh
  exact ⟨(i, j), Complex.ext hi hj⟩

/-- Off the grid lines, the cell is locally constant. -/
theorem eventually_idx_eq {z : ℂ} (hv : ¬ g.OnV z) (hh : ¬ g.OnH z) : ∀ᶠ w in 𝓝 z, g.idx w = g.idx z := by
  have h1 := (Complex.continuous_re.tendsto z).eventually (eventually_cell_eq g.ε_pos hv)
  have h2 := (Complex.continuous_im.tendsto z).eventually (eventually_cell_eq g.ε_pos hh)
  filter_upwards [h1, h2] with w hw1 hw2
  exact Prod.ext hw1 hw2

end Grid

/-! ### A segment and the grid lines -/

/-- A segment whose ends are not on the lines `L z = t₀ + i ε` meets them in finitely many points: in none if `L` is
constant along it, and in at most one point per line otherwise. -/
theorem finite_segment_inter_onLine (L : ℂ →ₗ[ℝ] ℝ) {t₀ ε : ℝ} (hε : 0 < ε) {c c' : ℂ}
    (hc : ¬ OnLine t₀ ε (L c)) :
    (segment ℝ c c' ∩ {z | OnLine t₀ ε (L z)}).Finite := by
  have hL : ∀ t : ℝ, L (c + t • (c' - c)) = L c + t * (L c' - L c) := fun t => by
    rw [map_add, map_smul, map_sub, smul_eq_mul]
  by_cases hcc : L c = L c'
  · convert Set.finite_empty
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hz
    rw [segment_eq_image'] at hz
    obtain ⟨t, -, rfl⟩ := hz
    rwa [hL, hcc, sub_self, mul_zero, add_zero, ← hcc]
  · have hinj : InjOn L (segment ℝ c c') := by
      intro z hz w hw hzw
      rw [segment_eq_image'] at hz hw
      obtain ⟨t, -, rfl⟩ := hz
      obtain ⟨u, -, rfl⟩ := hw
      rw [hL, hL] at hzw
      have : t = u := mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm hcc)) (add_left_cancel hzw)
      rw [this]
    refine Set.Finite.of_finite_image (f := L) ?_ (hinj.mono inter_subset_left)
    -- the values of `L` on the segment are bounded
    set M := |L c| + |L c' - L c| with hM
    have hbound : ∀ z ∈ segment ℝ c c', |L z| ≤ M := by
      intro z hz
      rw [segment_eq_image'] at hz
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
      rw [hL]
      have : |t * (L c' - L c)| ≤ |L c' - L c| := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact mul_le_of_le_one_left (abs_nonneg _) ht1
      linarith [abs_add_le (L c) (t * (L c' - L c))]
    refine ((Set.finite_Icc (⌊(-M - t₀) / ε⌋) (⌈(M - t₀) / ε⌉)).image (fun i : ℤ => t₀ + i * ε)).subset ?_
    rintro _ ⟨z, ⟨hz, ⟨i, hi⟩⟩, rfl⟩
    have hb := hbound z hz
    rw [abs_le] at hb
    refine ⟨i, ⟨?_, ?_⟩, hi.symm⟩
    · refine Int.floor_le_iff.2 ?_
      rw [div_lt_iff₀ hε]
      nlinarith
    · refine Int.le_ceil_iff.2 ?_
      rw [lt_div_iff₀ hε]
      nlinarith

/-! ### An arc in general position -/

namespace Grid

variable (g : Grid) (P : PolygonalArc)

/-- An arc is in general position with respect to a grid: no corner of the arc is on a grid line, and no vertex of
the grid is on the arc. -/
structure Generic : Prop where
  corner_v : ∀ m, ¬ g.OnV (P.corner m)
  corner_h : ∀ m, ¬ g.OnH (P.corner m)
  vtx : ∀ s, g.vtx s ∉ P.carrier

theorem finite_carrier_inter_onV (hv : ∀ m, ¬ g.OnV (P.corner m)) : (P.carrier ∩ {z | g.OnV z}).Finite := by
  have : P.carrier ∩ {z | g.OnV z} = ⋃ k : Fin P.n, (P.seg k ∩ {z | OnLine g.x₀ g.ε (Complex.reLm z)}) := by
    simp only [carrier, iUnion_inter, OnV, Complex.reLm_coe]
  rw [this]
  exact Set.finite_iUnion fun k => finite_segment_inter_onLine Complex.reLm g.ε_pos
    (fun h => hv k.castSucc (by simp only [Complex.reLm_coe] at h; exact h))

theorem finite_carrier_inter_onH (hh : ∀ m, ¬ g.OnH (P.corner m)) : (P.carrier ∩ {z | g.OnH z}).Finite := by
  have : P.carrier ∩ {z | g.OnH z} = ⋃ k : Fin P.n, (P.seg k ∩ {z | OnLine g.y₀ g.ε (Complex.imLm z)}) := by
    simp only [carrier, iUnion_inter, OnH, Complex.imLm_coe]
  rw [this]
  exact Set.finite_iUnion fun k => finite_segment_inter_onLine Complex.imLm g.ε_pos
    (fun h => hh k.castSucc (by simp only [Complex.imLm_coe] at h; exact h))

/-- An arc in general position meets the grid lines in finitely many points. -/
theorem Generic.finite (h : g.Generic P) : (P.carrier ∩ {z | g.OnV z ∨ g.OnH z}).Finite := by
  rw [show {z | g.OnV z ∨ g.OnH z} = {z | g.OnV z} ∪ {z | g.OnH z} from rfl, inter_union_distrib_left]
  exact (g.finite_carrier_inter_onV P h.corner_v).union (g.finite_carrier_inter_onH P h.corner_h)

end Grid

/-- **Generic grids.** For every mesh `ε > 0`, some offsets put a given arc in general position: avoiding countably
many values of `x₀` keeps the corners off the vertical lines, and then avoiding countably many values of `y₀` keeps
the corners off the horizontal lines and the vertices, which lie on the vertical lines, off the arc. -/
theorem exists_generic_grid (P : PolygonalArc) {ε : ℝ} (hε : 0 < ε) : ∃ g : Grid, g.ε = ε ∧ g.Generic P := by
  set A := range (fun p : Fin (P.n + 1) × ℤ => (P.corner p.1).re - p.2 * ε) with hA
  obtain ⟨x₀, hx₀⟩ := (Set.Countable.dense_compl ℝ (countable_range _) : Dense Aᶜ).nonempty
  have hv : ∀ m, ¬ OnLine x₀ ε (P.corner m).re := by
    rintro m ⟨i, hi⟩
    exact hx₀ ⟨(m, i), by simp only; linarith⟩
  have hF : (P.carrier ∩ {z | OnLine x₀ ε z.re}).Finite :=
    Grid.finite_carrier_inter_onV ⟨ε, x₀, 0, hε⟩ P hv
  set B := range (fun p : Fin (P.n + 1) × ℤ => (P.corner p.1).im - p.2 * ε) ∪
    (fun p : ℂ × ℤ => p.1.im - p.2 * ε) '' ((P.carrier ∩ {z | OnLine x₀ ε z.re}) ×ˢ univ) with hB
  have hBc : B.Countable :=
    (countable_range _).union ((hF.countable.prod (Set.countable_univ)).image _)
  obtain ⟨y₀, hy₀⟩ := (Set.Countable.dense_compl ℝ hBc).nonempty
  refine ⟨⟨ε, x₀, y₀, hε⟩, rfl, hv, ?_, ?_⟩
  · rintro m ⟨j, hj⟩
    exact hy₀ (Or.inl ⟨(m, j), by simp only; linarith⟩)
  · rintro ⟨i, j⟩ hs
    refine hy₀ (Or.inr ⟨(Grid.vtx ⟨ε, x₀, y₀, hε⟩ (i, j), j), ⟨⟨hs, ⟨i, rfl⟩⟩, mem_univ _⟩, ?_⟩)
    simp [Grid.vtx]

end PolygonalArc.Theta
