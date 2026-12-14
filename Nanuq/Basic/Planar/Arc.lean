module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UnitInterval
public import Nanuq.Basic.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Nanuq.Basic.Planar.Arc.Param
import Nanuq.Basic.Planar.Arc.Pieces

/-!
# Polygonal arcs and polygons in the plane

The plane is `ℂ`: the anticlockwise order of the directions at a point is the order of their arguments
(`Complex.arg`), which is how a drawing gives a rotation system (`Nanuq/Basic/Planar/Bridge.lean`), and the
Euclidean metric of `ℂ` gives the bounded sets.

Diestel, *Graph Theory* (GTM 173), Section 4.1, works with polygonal arcs: "A polygonal arc is a subset of `ℝ²`
which is the union of finitely many straight line segments and is homeomorphic to the closed unit interval `[0, 1]`",
called arcs in that chapter. The images of `0` and `1` are its endpoints, and its other points form its interior `P̊`.
A polygon is a finite union of straight line segments homeomorphic to the circle. The regions of an open set `O` are
the classes of points of `O` linked by arcs in `O`.

## Main definitions

* `PolygonalArc`: an arc, given by its corners; its point set `carrier`, its ends `start` and `finish`, its interior
  `inner` (Diestel's `P̊`), the direction `startDir` of its first segment, `reverse`, `ofSegment`.
* `Polygon.IsSimple`: a polygon of Mathlib's `Polygon ℂ n` whose sides meet only in common corners.
* `Set.IsSegmentUnion`: a finite union of segments, Diestel's "union of finitely many points and arcs".
* `Set.IsPolygonalArc`, `Set.IsPolygon`: Diestel's arcs and polygons, as point sets.
* `Set.regions`: the regions of a set, its connected components.

## Main results

* `PolygonalArc.isPolygonalArc`, `Set.IsPolygonalArc.exists_polygonalArc`: the carriers of `PolygonalArc` are exactly
  Diestel's arcs; `Polygon.IsSimple.isPolygon`, `Set.IsPolygon.exists_isSimple`: the boundaries of simple polygons are
  exactly Diestel's polygons.
* `IsOpen.mem_connectedComponentIn_iff_polygonalArc`: two distinct points of an open set of the plane are in the same
  connected component iff a polygonal arc in the set links them, so the regions of Diestel are the connected
  components.
* `PolygonalArc.exists_of_chain`: a chain of segments between distinct points contains an arc between them.
* `PolygonalArc.exists_isSimple_union`: two arcs between the same ends, otherwise disjoint, form a polygon.
* `IsCompact.existsUnique_not_isBounded`: the complement of a compact set has exactly one unbounded region.

## Implementation notes

The proofs translate arcs and polygons to polygonal chains, given by their corners indexed by `ℕ`
(`Nanuq/Basic/Planar/Arc/Chain.lean`). Running along a chain at constant speed gives the homeomorphisms from `[0, 1]`
and from the circle (`Nanuq/Basic/Planar/Arc/Param.lean`); cutting a curve on a finite union of segments at the times
when it is at a node gives the converses (`Nanuq/Basic/Planar/Arc/Pieces.lean`).
-/

@[expose] public noncomputable section

open Set Bornology

/-! ### Polygonal arcs -/

/-- A polygonal arc in the plane, given by its corners `corner 0, …, corner n`, `n ≥ 1`: the union of the segments
`[corner i, corner (i + 1)]`. The corners are distinct and two distinct segments meet only in common corners, so the
union is homeomorphic to `[0, 1]` (`PolygonalArc.isPolygonalArc`); every arc of Diestel's Section 4.1 has this form
(`Set.IsPolygonalArc.exists_polygonalArc`). -/
structure PolygonalArc where
  /-- The number of segments. -/
  n : ℕ
  /-- The corners, in order along the arc. -/
  corner : Fin (n + 1) → ℂ
  pos : 0 < n
  injective : Function.Injective corner
  /-- Two distinct segments meet only in ends of the first (so, by symmetry, only in common corners). -/
  inter_subset : ∀ i j : Fin n, i ≠ j →
    segment ℝ (corner i.castSucc) (corner i.succ) ∩ segment ℝ (corner j.castSucc) (corner j.succ) ⊆
      {corner i.castSucc, corner i.succ}

namespace PolygonalArc

variable (γ : PolygonalArc)

/-- The `i`-th segment, from `corner i` to `corner (i + 1)`. -/
def seg (i : Fin γ.n) : Set ℂ := segment ℝ (γ.corner i.castSucc) (γ.corner i.succ)

/-- The point set of the arc. -/
def carrier : Set ℂ := ⋃ i, γ.seg i

/-- The end at the first corner. -/
def start : ℂ := γ.corner 0

/-- The end at the last corner. -/
def finish : ℂ := γ.corner (Fin.last γ.n)

/-- The interior `P̊` of the arc, in Diestel's sense: its points other than its ends. -/
def inner : Set ℂ := γ.carrier \ {γ.start, γ.finish}

/-- The direction of the first segment, from the start. -/
def startDir : ℂ := γ.corner (Fin.succ ⟨0, γ.pos⟩) - γ.start

/-- The arc run backwards. -/
def reverse : PolygonalArc where
  n := γ.n
  corner := γ.corner ∘ Fin.rev
  pos := γ.pos
  injective := γ.injective.comp Fin.rev_injective
  inter_subset i j hij := by
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    rw [segment_symm ℝ (γ.corner i.rev.succ), segment_symm ℝ (γ.corner j.rev.succ), Set.pair_comm]
    exact γ.inter_subset _ _ (Fin.rev_injective.ne hij)

/-- The segment from `a` to `b ≠ a`, as an arc. -/
def ofSegment (a b : ℂ) (h : a ≠ b) : PolygonalArc where
  n := 1
  corner := ![a, b]
  pos := Nat.one_pos
  injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  inter_subset i j hij := absurd (Subsingleton.elim i j) hij

instance : Inhabited PolygonalArc := ⟨ofSegment 0 1 zero_ne_one⟩

/-! #### The corners as a chain

The proofs translate an arc to the polygonal chain of its corners, indexed by `ℕ`
(`Nanuq/Basic/Planar/Arc/Chain.lean`). -/

/-- The corners of `γ`, indexed by `ℕ`; past the last corner, the last corner again. -/
private def cn : ℕ → ℂ := fun j => γ.corner ⟨min j γ.n, by omega⟩

private theorem cn_fin (i : Fin (γ.n + 1)) : γ.cn i = γ.corner i := by
  have := i.2
  simp only [cn]
  congr
  omega

private theorem cn_castSucc (i : Fin γ.n) : γ.cn i = γ.corner i.castSucc := by
  rw [← γ.cn_fin, Fin.val_castSucc]

private theorem cn_succ (i : Fin γ.n) : γ.cn (i + 1) = γ.corner i.succ := by
  rw [← γ.cn_fin, Fin.val_succ]

private theorem seg_eq (i : Fin γ.n) : γ.seg i = PolygonalChain.seg γ.cn i := by
  rw [seg, PolygonalChain.seg, cn_castSucc, cn_succ]

private theorem carrier_eq : γ.carrier = PolygonalChain.points γ.cn γ.n := by
  ext x
  simp only [carrier, mem_iUnion, PolygonalChain.mem_points]
  constructor
  · rintro ⟨i, hx⟩
    exact ⟨i, i.2, by rwa [← seg_eq]⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨⟨i, hi⟩, by rwa [seg_eq]⟩

private theorem start_eq : γ.start = γ.cn 0 := by
  rw [start, ← γ.cn_fin, Fin.val_zero]

private theorem finish_eq : γ.finish = γ.cn γ.n := by
  rw [finish, ← γ.cn_fin, Fin.val_last]

private theorem isSimple : PolygonalChain.IsSimple γ.cn γ.n where
  injOn i hi j hj hij := by
    have h := @γ.injective ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ (by
      rw [← γ.cn_fin, ← γ.cn_fin]
      exact hij)
    exact congrArg Fin.val h
  inter_subset i hi j hj hij := by
    have h := γ.inter_subset ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))
    change γ.seg _ ∩ γ.seg _ ⊆ _ at h
    rwa [seg_eq, seg_eq, ← cn_castSucc, ← cn_succ] at h

/-- A simple chain with a segment at least is the chain of corners of an arc. -/
private theorem exists_of_isSimple {c : ℕ → ℂ} {k : ℕ} (h : PolygonalChain.IsSimple c k) (hk : 0 < k) :
    ∃ γ : PolygonalArc, γ.carrier = PolygonalChain.points c k ∧ γ.start = c 0 ∧ γ.finish = c k := by
  refine ⟨⟨k, fun i => c i, hk, fun i j hij => Fin.ext (h.injOn (mem_Iic.2 (Nat.lt_succ_iff.1 i.2))
    (mem_Iic.2 (Nat.lt_succ_iff.1 j.2)) hij), fun i j hij => ?_⟩, ?_, by simp [start], by simp [finish]⟩
  · have := h.inter_subset i i.2 j j.2 (Fin.val_ne_of_ne hij)
    simpa [PolygonalChain.seg] using this
  · ext x
    simp only [carrier, seg, mem_iUnion, PolygonalChain.mem_points, PolygonalChain.seg, Fin.val_castSucc,
      Fin.val_succ]
    constructor
    · rintro ⟨i, hx⟩
      exact ⟨i, i.2, hx⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨⟨i, hi⟩, hx⟩

/-! #### Basic properties -/

/-- The start of an arc is on it. -/
theorem start_mem_carrier : γ.start ∈ γ.carrier := by
  rw [carrier_eq, start_eq]
  exact PolygonalChain.corner_mem_points (Nat.zero_le _) γ.pos

/-- The finish of an arc is on it. -/
theorem finish_mem_carrier : γ.finish ∈ γ.carrier := by
  rw [carrier_eq, finish_eq]
  exact PolygonalChain.corner_mem_points le_rfl γ.pos

/-- The two ends of an arc are distinct: they are distinct corners. -/
theorem start_ne_finish : γ.start ≠ γ.finish := by
  refine γ.injective.ne fun h => ?_
  have := congrArg Fin.val h
  simp only [Fin.val_zero, Fin.val_last] at this
  exact γ.pos.ne this

/-- An arc is compact, a finite union of segments. -/
theorem isCompact_carrier : IsCompact γ.carrier := by
  rw [carrier_eq]
  exact PolygonalChain.isCompact_points _ _

/-- The carrier is path-connected: it is the image of `[0, n]` under the parametrization of the chain of corners. -/
theorem isPathConnected_carrier : IsPathConnected γ.carrier := by
  rw [carrier_eq, ← PolygonalChain.image_plMap γ.pos]
  exact ((convex_Icc 0 (γ.n : ℝ)).isPathConnected (nonempty_Icc.2 (Nat.cast_nonneg _))).image
    (PolygonalChain.continuous_plMap _ _)

/-- An arc run backwards has the same points. -/
@[simp]
theorem carrier_reverse : γ.reverse.carrier = γ.carrier := by
  ext x
  simp only [carrier, seg, reverse, mem_iUnion, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  constructor
  · rintro ⟨i, hx⟩
    exact ⟨i.rev, by rwa [segment_symm]⟩
  · rintro ⟨i, hx⟩
    exact ⟨i.rev, by rwa [Fin.rev_rev, segment_symm]⟩

/-- An arc run backwards starts at the finish. -/
@[simp]
theorem start_reverse : γ.reverse.start = γ.finish := by
  change γ.corner (Fin.rev 0) = γ.corner (Fin.last γ.n)
  rw [Fin.rev_zero]

/-- An arc run backwards finishes at the start. -/
@[simp]
theorem finish_reverse : γ.reverse.finish = γ.start := by
  change γ.corner (Fin.rev (Fin.last γ.n)) = γ.corner 0
  rw [Fin.rev_last]

/-- An arc run backwards has the same interior. -/
@[simp]
theorem inner_reverse : γ.reverse.inner = γ.inner := by
  rw [inner, inner, carrier_reverse, start_reverse, finish_reverse, pair_comm]

/-- The first segment of an arc has a direction: its two corners are distinct. -/
theorem startDir_ne_zero : γ.startDir ≠ 0 := by
  refine sub_ne_zero.2 (γ.injective.ne fun h => ?_)
  exact Fin.succ_ne_zero _ h

/-- Near its start, an arc is the ray of its first segment: some open ball about the start meets the arc exactly in
the points `start + t • startDir`, `t ≥ 0`, of the ball. The other segments miss the start (two segments meet only in
common corners), so a ball about the start that misses them, of radius at most the length of the first segment,
meets the arc in the first segment only. -/
theorem exists_ball_inter_carrier :
    ∃ ε > 0, Metric.ball γ.start ε ∩ γ.carrier =
      Metric.ball γ.start ε ∩ {z | ∃ t : ℝ, 0 ≤ t ∧ z = γ.start + t * γ.startDir} := by
  have hdir : γ.startDir = γ.cn 1 - γ.cn 0 := by
    rw [startDir, start_eq]
    have := γ.cn_succ ⟨0, γ.pos⟩
    rw [← this]
  have hd : γ.cn 1 - γ.cn 0 ≠ 0 := hdir ▸ γ.startDir_ne_zero
  rw [carrier_eq, start_eq, hdir]
  set c := γ.cn with hc
  set d := c 1 - c 0 with hddef
  set B := ⋃ j ∈ Ioo 0 γ.n, PolygonalChain.seg c j with hBdef
  have hBc : IsClosed B :=
    ((finite_Ioo 0 γ.n).isCompact_biUnion fun j _ => PolygonalChain.isCompact_seg c j).isClosed
  have hB0 : c 0 ∉ B := by
    intro h
    obtain ⟨j, hj, hjB⟩ := mem_iUnion₂.1 h
    rcases γ.isSimple.eq_of_mem_seg hj.2 (Nat.zero_le _) hjB with h | h
    · exact absurd h.symm (Nat.pos_iff_ne_zero.1 hj.1)
    · omega
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hBc.isOpen_compl (c 0) hB0
  refine ⟨min ε₁ ‖d‖, lt_min hε₁ (norm_pos_iff.2 hd), ?_⟩
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hzb, hz⟩
    refine ⟨hzb, ?_⟩
    obtain ⟨j, hj, hzj⟩ := PolygonalChain.mem_points.1 hz
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [PolygonalChain.seg, segment_eq_image'] at hzj
      obtain ⟨θ, hθ, rfl⟩ := hzj
      exact ⟨θ, hθ.1, by simp only [zero_add, Complex.real_smul, hddef]⟩
    · exact absurd (mem_iUnion₂.2 ⟨j, ⟨hj0, hj⟩, hzj⟩)
        (hball (Metric.ball_subset_ball (min_le_left _ _) hzb))
  · rintro ⟨hzb, t, ht, rfl⟩
    refine ⟨hzb, PolygonalChain.seg_subset_points γ.pos ?_⟩
    rw [PolygonalChain.seg, segment_eq_image']
    refine ⟨t, ⟨ht, ?_⟩, by simp only [zero_add, Complex.real_smul, hddef]⟩
    have h1 : ‖(t : ℂ) * d‖ < ‖d‖ := by
      have := Metric.mem_ball.1 hzb
      rw [dist_eq_norm, add_sub_cancel_left] at this
      exact this.trans_le (min_le_right _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at h1
    exact ((mul_lt_iff_lt_one_left (norm_pos_iff.2 hd)).1 h1).le

/-- A chain of segments `[p 0, p 1], …, [p (m - 1), p m]` between distinct points `p 0 ≠ p m` contains a polygonal arc
from `p 0` to `p m`. The proof is by loop erasure (`PolygonalChain.exists_isSimple_of_chain`): along the chain, a simple
chain from `p 0` to `p i` is kept, and the segment to `p (i + 1)` is attached at the first point where, run backwards
from `p (i + 1)`, it meets that chain. -/
theorem exists_of_chain {m : ℕ} (p : Fin (m + 1) → ℂ) (h : p 0 ≠ p (Fin.last m)) :
    ∃ γ : PolygonalArc, γ.start = p 0 ∧ γ.finish = p (Fin.last m) ∧
      γ.carrier ⊆ ⋃ i : Fin m, segment ℝ (p i.castSucc) (p i.succ) := by
  set q : ℕ → ℂ := fun j => p ⟨min j m, by omega⟩ with hq
  have hqi : ∀ i : Fin (m + 1), q i = p i := fun i => by
    have := i.2
    simp only [hq]
    congr
    omega
  obtain ⟨c, k, hs, h0, hk, hsub⟩ := PolygonalChain.exists_isSimple_of_chain q m
  have hq0 : q 0 = p 0 := hqi 0
  have hqm : q m = p (Fin.last m) := hqi (Fin.last m)
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact absurd (hq0.symm.trans (h0.symm.trans (hk.trans hqm))) h
    · exact hk0
  obtain ⟨γ, hγc, hγs, hγf⟩ := exists_of_isSimple hs hk0
  refine ⟨γ, by rw [hγs, h0, hq0], by rw [hγf, hk, hqm], ?_⟩
  rw [hγc]
  refine hsub.trans fun x hx => ?_
  obtain ⟨i, hi, hx⟩ := PolygonalChain.mem_points.1 hx
  refine mem_iUnion.2 ⟨⟨i, hi⟩, ?_⟩
  have e1 : q i = p (Fin.castSucc ⟨i, hi⟩) := hqi (Fin.castSucc ⟨i, hi⟩)
  have e2 : q (i + 1) = p (Fin.succ ⟨i, hi⟩) := hqi (Fin.succ ⟨i, hi⟩)
  rwa [PolygonalChain.seg, e1, e2] at hx

end PolygonalArc

/-! ### Simple polygons -/

/-- A simple polygon: at least three corners, all distinct, and two distinct sides meet only in ends of the first (so,
by symmetry, only in common corners). Its boundary is a polygon of Diestel's (`Polygon.IsSimple.isPolygon`), and every
polygon of Diestel's is the boundary of one (`Set.IsPolygon.exists_isSimple`). -/
structure Polygon.IsSimple {n : ℕ} (P : Polygon ℂ n) : Prop where
  three_le : 3 ≤ n
  injective : Function.Injective P.vertices
  inter_subset : ∀ i j : Fin n, i ≠ j → P.edgeSet ℝ i ∩ P.edgeSet ℝ j ⊆ {P i, P (finRotate n i)}

private theorem comp_finRotate {c : ℕ → ℂ} {k : ℕ} (hc : c k = c 0) (i : Fin k) :
    c (finRotate k i) = c (i + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := i.2; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · rw [h, Fin.val_last, ← hc]
  · rfl

/-- The simple polygon with the corners of a simple closed chain. -/
private theorem exists_isSimple_of_isSimpleCycle {c : ℕ → ℂ} {k : ℕ} (h : PolygonalChain.IsSimpleCycle c k) :
    ∃ P : Polygon ℂ k, P.IsSimple ∧ P.boundary ℝ = PolygonalChain.points c k := by
  have hedge : ∀ i : Fin k, (⟨fun i : Fin k => c i⟩ : Polygon ℂ k).edgeSet ℝ i = PolygonalChain.seg c i :=
    fun i => by
      simp only [Polygon.edgeSet, affineSegment_eq_segment, PolygonalChain.seg]
      rw [← comp_finRotate h.last_eq]
  refine ⟨⟨fun i => c i⟩, ⟨h.three_le, fun i j hij => Fin.ext (h.injOn i.2 j.2 hij), fun i j hij => ?_⟩, ?_⟩
  · rw [hedge, hedge]
    have := h.inter_subset i i.2 j j.2 (Fin.val_ne_of_ne hij)
    rw [← comp_finRotate h.last_eq] at this
    exact this
  · ext x
    simp only [Polygon.boundary, mem_iUnion, hedge, PolygonalChain.mem_points]
    constructor
    · rintro ⟨i, hx⟩
      exact ⟨i, i.2, hx⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨⟨i, hi⟩, hx⟩

/-- The corners of a simple polygon, indexed by `ℕ` modulo `n`, form a simple closed chain. -/
private theorem Polygon.IsSimple.exists_isSimpleCycle {n : ℕ} {P : Polygon ℂ n} (hP : P.IsSimple) :
    ∃ c : ℕ → ℂ, PolygonalChain.IsSimpleCycle c n ∧ PolygonalChain.points c n = P.boundary ℝ := by
  have hn : 0 < n := by have := hP.three_le; omega
  set c : ℕ → ℂ := fun j => P ⟨j % n, Nat.mod_lt _ hn⟩ with hcdef
  have hci : ∀ i : Fin n, c i = P i := fun i => by simp only [hcdef, Nat.mod_eq_of_lt i.2]
  have hcn : c n = c 0 := by simp [hcdef]
  have hseg : ∀ i : Fin n, PolygonalChain.seg c i = P.edgeSet ℝ i := fun i => by
    rw [PolygonalChain.seg, Polygon.edgeSet, affineSegment_eq_segment, ← comp_finRotate hcn, hci, hci]
  refine ⟨c, ⟨hP.three_le, fun i hi j hj hij => ?_, hcn, fun i hi j hj hij => ?_⟩, ?_⟩
  · have := @hP.injective ⟨i, hi⟩ ⟨j, hj⟩ (by rw [← hci, ← hci]; exact hij)
    exact congrArg Fin.val this
  · have := hP.inter_subset ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))
    rw [← hseg, ← hseg, ← hci, ← hci, comp_finRotate hcn] at this
    exact this
  · ext x
    simp only [Polygon.boundary, mem_iUnion, PolygonalChain.mem_points]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨⟨i, hi⟩, by rwa [← hseg]⟩
    · rintro ⟨i, hx⟩
      exact ⟨i, i.2, by rwa [hseg]⟩

/-- Two polygonal arcs between the same ends, otherwise disjoint, form a polygon: its corners are those of the first
arc followed by the inner corners of the second, run backwards. Two segments of the same arc meet only in common
corners, and two segments of different arcs only in the common ends. The polygon has three sides at least, since
two arcs made of one segment each would be the same segment, with a common interior. -/
theorem PolygonalArc.exists_isSimple_union {γ δ : PolygonalArc} (hs : δ.start = γ.start) (hf : δ.finish = γ.finish)
    (hd : Disjoint γ.inner δ.inner) :
    ∃ n, ∃ P : Polygon ℂ n, P.IsSimple ∧ P.boundary ℝ = γ.carrier ∪ δ.carrier := by
  have h0 : δ.cn 0 = γ.cn 0 := by rw [← start_eq, ← start_eq, hs]
  have hnm : δ.cn δ.n = γ.cn γ.n := by rw [← finish_eq, ← finish_eq, hf]
  have hends : γ.carrier ∩ δ.carrier ⊆ {γ.start, γ.finish} := fun x ⟨hxγ, hxδ⟩ => by
    by_contra hx
    exact (Set.disjoint_left.1 hd) ⟨hxγ, hx⟩ ⟨hxδ, by rwa [hs, hf]⟩
  have hinter : PolygonalChain.points γ.cn γ.n ∩ PolygonalChain.points δ.cn δ.n ⊆ {γ.cn 0, γ.cn γ.n} := by
    rw [← carrier_eq, ← carrier_eq, ← start_eq, ← finish_eq]
    exact hends
  have hone : ∀ α : PolygonalArc, α.n = 1 → α.carrier = segment ℝ α.start α.finish := fun α h1 => by
    rw [carrier_eq, start_eq, finish_eq, h1]
    ext x
    simp only [PolygonalChain.mem_points, PolygonalChain.seg]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain rfl : i = 0 := by omega
      exact hx
    · exact fun hx => ⟨0, one_pos, hx⟩
  have h3 : 3 ≤ γ.n + δ.n := by
    by_contra h3
    have hγ1 : γ.n = 1 := by have := γ.pos; have := δ.pos; omega
    have hδ1 : δ.n = 1 := by have := γ.pos; have := δ.pos; omega
    have hab := γ.start_ne_finish
    set x := midpoint ℝ γ.start γ.finish
    have hx : x ∈ segment ℝ γ.start γ.finish := midpoint_mem_segment _ _
    have hxa : x ∉ ({γ.start, γ.finish} : Set ℂ) := by
      rintro (h | h)
      · exact hab ((midpoint_eq_left_iff ℝ).1 h)
      · exact hab ((midpoint_eq_right_iff ℝ).1 h)
    refine (Set.disjoint_left.1 hd) ⟨by rw [hone γ hγ1]; exact hx, hxa⟩ ⟨?_, by rwa [hs, hf]⟩
    rw [hone δ hδ1, hs, hf]
    exact hx
  obtain ⟨P, hP, hPb⟩ := exists_isSimple_of_isSimpleCycle
    (γ.isSimple.isSimpleCycle_append δ.isSimple h0 hnm hinter γ.pos δ.pos h3)
  refine ⟨_, P, hP, ?_⟩
  rw [hPb, PolygonalChain.points_append hnm, carrier_eq, carrier_eq]

/-! ### Diestel's arcs and polygons as point sets -/

/-- `X` is a finite union of closed segments, a segment `[a, a]` being a point: Diestel's "union of finitely many
points and arcs" (his arcs being polygonal). -/
def Set.IsSegmentUnion (X : Set ℂ) : Prop :=
  ∃ S : Finset (ℂ × ℂ), X = ⋃ p ∈ S, segment ℝ p.1 p.2

/-- An arc of Diestel's Section 4.1 with ends `a` and `b`: a finite union of straight line segments, with a
homeomorphism from `[0, 1]` that sends `0` to `a` and `1` to `b`. -/
def Set.IsPolygonalArc (A : Set ℂ) (a b : ℂ) : Prop :=
  A.IsSegmentUnion ∧ ∃ h : unitInterval ≃ₜ A, (h 0 : ℂ) = a ∧ (h 1 : ℂ) = b

/-- A polygon of Diestel's Section 4.1: a finite union of straight line segments homeomorphic to the circle. -/
def Set.IsPolygon (C : Set ℂ) : Prop :=
  C.IsSegmentUnion ∧ Nonempty (Circle ≃ₜ C)

/-- The empty set is a finite union of segments. -/
theorem Set.isSegmentUnion_empty : (∅ : Set ℂ).IsSegmentUnion := ⟨∅, by simp⟩

/-- The union of two finite unions of segments is one. -/
theorem Set.IsSegmentUnion.union {X Y : Set ℂ} (hX : X.IsSegmentUnion) (hY : Y.IsSegmentUnion) :
    (X ∪ Y).IsSegmentUnion := by
  classical
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨T, rfl⟩ := hY
  exact ⟨S ∪ T, by rw [Finset.set_biUnion_union]⟩

/-- A point is a segment. -/
theorem Set.isSegmentUnion_singleton (a : ℂ) : ({a} : Set ℂ).IsSegmentUnion :=
  ⟨{(a, a)}, by simp [segment_same]⟩

/-- A segment is a finite union of segments. -/
theorem Set.isSegmentUnion_segment (a b : ℂ) : (segment ℝ a b).IsSegmentUnion := ⟨{(a, b)}, by simp⟩

/-- A finite union of finite unions of segments is one. -/
theorem Set.isSegmentUnion_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {f : ι → Set ℂ}
    (h : ∀ i ∈ s, (f i).IsSegmentUnion) : (⋃ i ∈ s, f i).IsSegmentUnion := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using Set.isSegmentUnion_empty
  | @insert a s _ _ ih =>
    rw [biUnion_insert]
    exact (h a (mem_insert _ _)).union (ih fun i hi => h i (mem_insert_of_mem _ hi))

/-- An arc is a finite union of segments, its sides. -/
theorem PolygonalArc.isSegmentUnion_carrier (γ : PolygonalArc) : γ.carrier.IsSegmentUnion := by
  classical
  refine ⟨Finset.univ.image fun i : Fin γ.n => (γ.corner i.castSucc, γ.corner i.succ), ?_⟩
  rw [Finset.set_biUnion_finset_image]
  simp [PolygonalArc.carrier, PolygonalArc.seg]

/-- The carrier of a `PolygonalArc` is an arc of Diestel's, with the same ends. The homeomorphism runs along the
segments in turn at constant speed (`PolygonalChain.plMap`): it is continuous, and injective since two segments meet
only in common corners, so a homeomorphism from the compact `[0, 1]` onto the carrier. -/
theorem PolygonalArc.isPolygonalArc (γ : PolygonalArc) : γ.carrier.IsPolygonalArc γ.start γ.finish := by
  classical
  refine ⟨⟨Finset.univ.image fun i : Fin γ.n => (γ.corner i.castSucc, γ.corner i.succ), ?_⟩, ?_⟩
  · ext x
    simp [PolygonalArc.carrier, PolygonalArc.seg]
  · obtain ⟨e, he0, he1⟩ := γ.isSimple.exists_homeomorph γ.pos
    refine ⟨e.trans (Homeomorph.setCongr γ.carrier_eq.symm), ?_, ?_⟩
    · rw [γ.start_eq]
      exact he0
    · rw [γ.finish_eq]
      exact he1

namespace PolygonalArc

variable (γ : PolygonalArc)

/-- The carrier of an arc is its interior and its two ends. -/
theorem carrier_eq_inner_union : γ.carrier = γ.inner ∪ {γ.start, γ.finish} := by
  rw [inner, sdiff_union_self]
  refine (union_eq_left.2 ?_).symm
  rintro z (rfl | rfl)
  exacts [γ.start_mem_carrier, γ.finish_mem_carrier]

/-- The interior of an arc lies on the arc. -/
theorem inner_subset_carrier : γ.inner ⊆ γ.carrier := sdiff_subset

/-- An arc is closed. -/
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

/-- An arc lies in the closure of its interior. -/
theorem carrier_subset_closure_inner : γ.carrier ⊆ closure γ.inner := by
  rw [carrier_eq_inner_union]
  refine union_subset subset_closure ?_
  rintro z (rfl | rfl)
  exacts [γ.start_mem_closure_inner, γ.finish_mem_closure_inner]

end PolygonalArc

/-- Every arc of Diestel's is the carrier of a `PolygonalArc`, with the same ends. The corners are the images of the
times when the homeomorphism from `[0, 1]` is at a node of the union of segments: an end of a segment, or a point
where two segments meet in a single point. Between two such times the arc stays on one line, where it is monotone,
so it runs along the segment between the two corners (`Nanuq/Basic/Planar/Arc/Pieces.lean`). -/
theorem Set.IsPolygonalArc.exists_polygonalArc {A : Set ℂ} {a b : ℂ} (h : A.IsPolygonalArc a b) :
    ∃ γ : PolygonalArc, γ.carrier = A ∧ γ.start = a ∧ γ.finish = b := by
  obtain ⟨⟨S, hS⟩, e, he0, he1⟩ := h
  set g : ℝ → ℂ := fun t => (e (projIcc 0 1 zero_le_one t) : ℂ) with hg
  have hgc : Continuous g := continuous_subtypeVal.comp (e.continuous.comp continuous_projIcc)
  have hgi : InjOn g (Icc 0 1) := fun s hs t ht hst => by
    have := e.injective (Subtype.ext hst)
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this
    exact congrArg Subtype.val this
  have hgA : g '' Icc 0 1 = A := by
    ext x
    constructor
    · rintro ⟨t, -, rfl⟩
      exact (e _).2
    · intro hx
      refine ⟨(e.symm ⟨x, hx⟩ : ℝ), (e.symm ⟨x, hx⟩).2, ?_⟩
      simp only [hg, projIcc_val, Homeomorph.apply_symm_apply]
  have hg0 : g 0 = a := by
    rw [← he0]
    simp only [hg, projIcc_left]
    rfl
  have hg1 : g 1 = b := by
    rw [← he1]
    simp only [hg, projIcc_right]
    rfl
  obtain ⟨c, k, hk, hs, hc0, hck, hpts⟩ :=
    PolygonalChain.exists_isSimple_of_injOn hgc.continuousOn hgi (hgA.trans hS)
  obtain ⟨γ, hγc, hγs, hγf⟩ := PolygonalArc.exists_of_isSimple hs hk
  exact ⟨γ, hγc.trans (hpts.trans hgA), hγs.trans (hc0.trans hg0), hγf.trans (hck.trans hg1)⟩

/-- The boundary of a simple polygon is a polygon of Diestel's. The sides, run in turn at constant speed, give a
continuous map from `ℝ / ℤ`, injective since two sides meet only in common corners, so a homeomorphism from the
circle onto the boundary. -/
theorem Polygon.IsSimple.isPolygon {n : ℕ} {P : Polygon ℂ n} (hP : P.IsSimple) : (P.boundary ℝ).IsPolygon := by
  classical
  refine ⟨⟨Finset.univ.image fun i : Fin n => (P i, P (finRotate n i)), ?_⟩, ?_⟩
  · ext x
    simp [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment]
  · obtain ⟨c, hc, hcP⟩ := hP.exists_isSimpleCycle
    obtain ⟨e⟩ := hc.nonempty_homeomorph
    exact ⟨e.trans (Homeomorph.setCongr hcP)⟩

/-- Every polygon of Diestel's is the boundary of a simple polygon. As for arcs, the corners are the images of the
times when the homeomorphism from the circle is at a node of the union of segments, or at one of three fixed times,
which makes three corners at least (`PolygonalChain.exists_isSimpleCycle_of_injOn`). -/
theorem Set.IsPolygon.exists_isSimple {C : Set ℂ} (h : C.IsPolygon) :
    ∃ n, ∃ P : Polygon ℂ n, P.IsSimple ∧ P.boundary ℝ = C := by
  obtain ⟨⟨S, hS⟩, ⟨e⟩⟩ := h
  set E := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  set g : ℝ → ℂ := fun t => (e (E (t : AddCircle (1 : ℝ))) : ℂ) with hg
  have hgc : Continuous g :=
    continuous_subtypeVal.comp (e.continuous.comp (E.continuous.comp (AddCircle.continuous_mk' 1)))
  have hg01 : g 0 = g 1 := by
    have : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
    simp only [hg, this]
  have hgi : InjOn g (Ico 0 1) := fun s hs t ht hst => by
    have h1 := E.injective (e.injective (Subtype.ext hst))
    rw [← zero_add (1 : ℝ)] at hs ht
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).1 h1
  have hgC : g '' Icc 0 1 = C := by
    ext x
    constructor
    · rintro ⟨t, -, rfl⟩
      exact (e _).2
    · intro hx
      have hu := (AddCircle.equivIco 1 0 (E.symm (e.symm ⟨x, hx⟩))).2
      have hu' : ((AddCircle.equivIco 1 0 (E.symm (e.symm ⟨x, hx⟩)) : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨hu.1, by linarith [hu.2]⟩
      refine ⟨_, hu', ?_⟩
      simp only [hg, AddCircle.coe_equivIco, Homeomorph.apply_symm_apply]
  obtain ⟨c, k, hc, hpts⟩ := PolygonalChain.exists_isSimpleCycle_of_injOn hgc.continuousOn hg01 hgi (hgC.trans hS)
  obtain ⟨P, hP, hPb⟩ := exists_isSimple_of_isSimpleCycle hc
  exact ⟨k, P, hP, hPb.trans (hpts.trans hgC)⟩

/-! ### Regions -/

/-- The regions of a set `O` (Diestel, Section 4.1, for `O` open in the plane: the classes of points of `O` linked by
arcs in `O`), defined here as the connected components of `O`, which they are
(`IsOpen.mem_connectedComponentIn_iff_polygonalArc`). -/
def Set.regions {α : Type*} [TopologicalSpace α] (O : Set α) : Set (Set α) :=
  {R | ∃ x ∈ O, connectedComponentIn O x = R}

namespace Set

variable {α : Type*} [TopologicalSpace α] {O O' R R' S X : Set α}

/-- A region of `O` lies in `O`. -/
theorem subset_of_mem_regions (hR : R ∈ O.regions) : R ⊆ O := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_subset O x

/-- A region of an open set of a locally connected space is open. -/
theorem isOpen_of_mem_regions [LocallyConnectedSpace α] (hO : IsOpen O) (hR : R ∈ O.regions) : IsOpen R := by
  obtain ⟨x, -, rfl⟩ := hR
  exact hO.connectedComponentIn

/-- A region is nonempty. -/
theorem nonempty_of_mem_regions (hR : R ∈ O.regions) : R.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact ⟨x, mem_connectedComponentIn hx⟩

/-- A region is connected. -/
theorem isConnected_of_mem_regions (hR : R ∈ O.regions) : IsConnected R := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact isConnected_connectedComponentIn_iff.2 hx

/-- A region is preconnected. -/
theorem isPreconnected_of_mem_regions (hR : R ∈ O.regions) : IsPreconnected R :=
  (isConnected_of_mem_regions hR).isPreconnected

/-- A region is the connected component of each of its points. -/
theorem eq_connectedComponentIn_of_mem_regions (hR : R ∈ O.regions) {y : α} (hy : y ∈ R) :
    R = connectedComponentIn O y := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_eq hy

/-- The connected component in `O` of a point of `O` is a region of `O`. -/
theorem connectedComponentIn_mem_regions {y : α} (hy : y ∈ O) : connectedComponentIn O y ∈ O.regions :=
  ⟨y, hy, rfl⟩

/-- Two regions that meet are equal. -/
theorem eq_of_mem_regions (hR : R ∈ O.regions) (hR' : R' ∈ O.regions) (h : (R ∩ R').Nonempty) : R = R' := by
  obtain ⟨y, hy, hy'⟩ := h
  rw [eq_connectedComponentIn_of_mem_regions hR hy, eq_connectedComponentIn_of_mem_regions hR' hy']

/-- A region of `O` lies in a region of any larger set `O'`: **Lemma 4.2.1 (i)** (Diestel), for point sets, with `O`
and `O'` the complements of `Y ⊇ X`. -/
theorem exists_mem_regions_superset (hOO' : O ⊆ O') (hR : R ∈ O.regions) : ∃ R' ∈ O'.regions, R ⊆ R' := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact ⟨_, ⟨x, hOO' hx, rfl⟩, connectedComponentIn_mono x hOO'⟩

/-- A region of `O` that lies in a smaller set `O'` is a region of `O'`. -/
theorem mem_regions_of_subset (hR : R ∈ O.regions) (hO' : O' ⊆ O) (hRO' : R ⊆ O') : R ∈ O'.regions := by
  obtain ⟨x, hx, rfl⟩ := hR
  refine ⟨x, hRO' (mem_connectedComponentIn hx), subset_antisymm (connectedComponentIn_mono x hO') ?_⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx) hRO'

/-- The points of an open set `O` in the closure of a region of `O` lie in the region. -/
theorem closure_inter_subset_of_mem_regions [LocallyConnectedSpace α] (hO : IsOpen O) (hR : R ∈ O.regions) :
    closure R ∩ O ⊆ R := by
  rintro y ⟨hy, hyO⟩
  obtain ⟨z, hz, hzR⟩ := mem_closure_iff.1 hy _ hO.connectedComponentIn (mem_connectedComponentIn hyO)
  rw [eq_of_mem_regions hR (connectedComponentIn_mem_regions hyO) ⟨z, hzR, hz⟩]
  exact mem_connectedComponentIn hyO

/-- The frontier of a region of the complement of a closed set `X` lies in `X`. -/
theorem frontier_subset_of_mem_regions [LocallyConnectedSpace α] (hX : IsClosed X) (hR : R ∈ Xᶜ.regions) :
    frontier R ⊆ X := by
  intro y hy
  by_contra hyX
  rw [(isOpen_of_mem_regions hX.isOpen_compl hR).frontier_eq] at hy
  exact hy.2 (closure_inter_subset_of_mem_regions hX.isOpen_compl hR ⟨hy.1, hyX⟩)

/-- A point of the closure of a region of an open set, not in the region, is on its frontier. -/
theorem mem_frontier_of_mem_regions [LocallyConnectedSpace α] (hO : IsOpen O) (hR : R ∈ O.regions) {y : α}
    (hy : y ∈ closure R) (hyR : y ∉ R) : y ∈ frontier R :=
  ⟨hy, by rwa [(isOpen_of_mem_regions hO hR).interior_eq]⟩

/-- **Lemma 4.2.1 (ii)** (Diestel), for point sets: for closed `X ⊆ Y`, a region of the complement of `Y` whose
frontier lies in `X` is a region of the complement of `X`. Diestel's argument: the region `R'` of the complement of
`X` containing it is connected and misses its frontier, so it lies in it. -/
theorem mem_regions_of_frontier_subset [LocallyConnectedSpace α] {Y : Set α} (hY : IsClosed Y) (hXY : X ⊆ Y)
    (hR : R ∈ Yᶜ.regions) (hfr : frontier R ⊆ X) : R ∈ Xᶜ.regions := by
  obtain ⟨R', hR', hRR'⟩ := exists_mem_regions_superset (compl_subset_compl.2 hXY) hR
  suffices R' ⊆ R by rwa [hRR'.antisymm this]
  have hRo := isOpen_of_mem_regions hY.isOpen_compl hR
  have hsub : R' ⊆ R ∪ (closure R)ᶜ := by
    intro y hy
    by_cases hyR : y ∈ closure R
    · left
      by_contra h
      exact subset_of_mem_regions hR' hy (hfr ⟨hyR, by rwa [hRo.interior_eq]⟩)
    · exact Or.inr hyR
  rcases (isPreconnected_of_mem_regions hR').subset_or_subset hRo isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.2 subset_closure) hsub with h | h
  · exact h
  · obtain ⟨z, hz⟩ := nonempty_of_mem_regions hR
    exact absurd (subset_closure hz) (h (hRR' hz))

end Set

/-- A preconnected subset of `O` that meets a region of `O` lies in it. -/
theorem IsPreconnected.subset_of_mem_regions {α : Type*} [TopologicalSpace α] {O R S : Set α}
    (hS : IsPreconnected S) (hR : R ∈ O.regions) (hSO : S ⊆ O) (h : (S ∩ R).Nonempty) : S ⊆ R := by
  obtain ⟨y, hyS, hyR⟩ := h
  rw [Set.eq_connectedComponentIn_of_mem_regions hR hyR]
  exact hS.subset_connectedComponentIn hyS hSO

/-- A nonempty preconnected subset of `O` lies in a region of `O`. -/
theorem IsPreconnected.exists_mem_regions_superset {α : Type*} [TopologicalSpace α] {O S : Set α}
    (hS : IsPreconnected S) (hne : S.Nonempty) (hSO : S ⊆ O) : ∃ R ∈ O.regions, S ⊆ R := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨_, ⟨x, hSO hx, rfl⟩, hS.subset_connectedComponentIn hx hSO⟩

/-- A connected open subset of the complement of a closed set `Y`, with its frontier in `Y`, is a region of the
complement. -/
theorem IsConnected.mem_regions_of_frontier_subset {α : Type*} [TopologicalSpace α] {Y F : Set α}
    (hFc : IsConnected F) (hFo : IsOpen F) (hFY : F ⊆ Yᶜ) (hfr : frontier F ⊆ Y) : F ∈ Yᶜ.regions := by
  obtain ⟨x, hx⟩ := hFc.nonempty
  refine ⟨x, hFY hx, Set.Subset.antisymm ?_ (hFc.isPreconnected.subset_connectedComponentIn hx hFY)⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hFo
    ⟨x, mem_connectedComponentIn (hFY hx), hx⟩ ?_
  rintro z ⟨hz, hzR⟩
  rw [closure_eq_self_union_frontier] at hz
  rcases hz with hz | hz
  · exact hz
  · exact absurd (hfr hz) (connectedComponentIn_subset _ _ hzR)

/-- Two distinct points of an open set of the plane are in the same connected component iff a polygonal arc in the set
links them. An arc is connected, which gives one direction. For the other, the points linked to `x` by a chain of
segments in `O` form a set that is open and closed in `O`, as `O` contains a ball about each of its points; so it
contains the component of `x`, and a chain from `x` to `y` contains an arc (`PolygonalArc.exists_of_chain`). -/
theorem IsOpen.mem_connectedComponentIn_iff_polygonalArc {O : Set ℂ} (hO : IsOpen O) {x y : ℂ} (hx : x ∈ O)
    (hxy : x ≠ y) :
    y ∈ connectedComponentIn O x ↔ ∃ γ : PolygonalArc, γ.start = x ∧ γ.finish = y ∧ γ.carrier ⊆ O := by
  constructor
  · intro hy
    set R : Set ℂ := {z | ∃ (p : ℕ → ℂ) (m : ℕ), p 0 = x ∧ p m = z ∧ PolygonalChain.points p m ⊆ O} with hR
    have hext : ∀ z ∈ R, ∀ w, segment ℝ z w ⊆ O → w ∈ R := by
      rintro z ⟨p, m, hp0, hpm, hpO⟩ w hzw
      refine ⟨PolygonalChain.snoc p m w, m + 1, by rw [PolygonalChain.snoc_of_le (Nat.zero_le m), hp0],
        PolygonalChain.snoc_succ w, ?_⟩
      rw [PolygonalChain.points_snoc, hpm]
      exact union_subset hpO hzw
    have hxR : x ∈ R := ⟨fun _ => x, 0, rfl, rfl, by rw [PolygonalChain.points_zero]; exact empty_subset _⟩
    have hu : IsOpen (O ∩ R) := by
      rw [Metric.isOpen_iff]
      rintro z ⟨hzO, hzR⟩
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO z hzO
      exact ⟨ε, hε, fun w hw => ⟨hεO hw, hext z hzR w
        (((convex_ball z ε).segment_subset (Metric.mem_ball_self hε) hw).trans hεO)⟩⟩
    have hv : IsOpen (O ∩ Rᶜ) := by
      rw [Metric.isOpen_iff]
      rintro z ⟨hzO, hzR⟩
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO z hzO
      exact ⟨ε, hε, fun w hw => ⟨hεO hw, fun hwR => hzR (hext w hwR z
        (((convex_ball z ε).segment_subset hw (Metric.mem_ball_self hε)).trans hεO))⟩⟩
    have hsub : connectedComponentIn O x ⊆ O ∩ R := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv
        (disjoint_left.2 fun z hz hz' => hz'.2 hz.2) (fun z hz => ?_)
        ⟨x, mem_connectedComponentIn hx, hx, hxR⟩
      by_cases hzR : z ∈ R
      · exact Or.inl ⟨connectedComponentIn_subset _ _ hz, hzR⟩
      · exact Or.inr ⟨connectedComponentIn_subset _ _ hz, hzR⟩
    obtain ⟨p, m, hp0, hpm, hpO⟩ := (hsub hy).2
    obtain ⟨c, k, hs, hc0, hck, hsub'⟩ := PolygonalChain.exists_isSimple_of_chain p m
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact absurd (hp0.symm.trans (hc0.symm.trans (hck.trans hpm))) hxy
      · exact hk
    obtain ⟨γ, hγc, hγs, hγf⟩ := PolygonalArc.exists_of_isSimple hs hk
    refine ⟨γ, by rw [hγs, hc0, hp0], by rw [hγf, hck, hpm], ?_⟩
    rw [hγc]
    exact hsub'.trans hpO
  · rintro ⟨γ, rfl, rfl, hγO⟩
    exact γ.isPathConnected_carrier.isConnected.isPreconnected.subset_connectedComponentIn γ.start_mem_carrier
      hγO γ.finish_mem_carrier

/-- The complement of a compact set of the plane has exactly one unbounded region. The set lies in a closed ball, whose
complement is connected (the image of `(r, ∞) × S¹` under `(ρ, u) ↦ ρ • u`) and unbounded; the region containing it
is unbounded, and every unbounded region meets it. -/
theorem IsCompact.existsUnique_not_isBounded {X : Set ℂ} (hX : IsCompact X) :
    ∃! R, R ∈ Xᶜ.regions ∧ ¬ IsBounded R := by
  obtain ⟨r₀, hr₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hX.isBounded
  set r := max r₀ 0 with hrdef
  have hr : 0 ≤ r := le_max_right _ _
  have hXr : X ⊆ Metric.closedBall 0 r := hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  set E := (Metric.closedBall (0 : ℂ) r)ᶜ with hE
  have hmemE : ∀ z, z ∈ E ↔ r < ‖z‖ := fun z => by simp [hE]
  have hEX : E ⊆ Xᶜ := compl_subset_compl.2 hXr
  have hEconn : IsPreconnected E := by
    have himg : (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioi r ×ˢ Metric.sphere 0 1) = E := by
      ext z
      rw [hmemE]
      simp only [mem_image, mem_prod, mem_Ioi, mem_sphere_zero_iff_norm, Prod.exists]
      constructor
      · rintro ⟨ρ, u, ⟨hρ, hu⟩, rfl⟩
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (hr.trans_lt hρ)]
        exact hρ
      · intro hz
        have hz0 : ‖z‖ ≠ 0 := (hr.trans_lt hz).ne'
        exact ⟨‖z‖, ‖z‖⁻¹ • z, ⟨hz, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0]⟩,
          smul_inv_smul₀ hz0 z⟩
    rw [← himg]
    exact (isPreconnected_Ioi.prod (isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 1)).image _
      (continuous_fst.smul continuous_snd).continuousOn
  have hreal : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ)‖ = t := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hEunb : ¬ IsBounded E := fun h => by
    obtain ⟨s, hs⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 h
    have ht : (((max r s + 1 : ℝ)) : ℂ) ∈ E := by
      rw [hmemE, hreal _ (by positivity)]
      linarith [le_max_left r s]
    have := hs ht
    rw [Metric.mem_closedBall, dist_zero_right, hreal _ (by positivity)] at this
    linarith [le_max_right r s]
  set z₀ : ℂ := ((r + 1 : ℝ) : ℂ) with hz₀def
  have hz₀ : z₀ ∈ E := by
    rw [hmemE, hreal _ (by positivity)]
    linarith
  have hER : E ⊆ connectedComponentIn Xᶜ z₀ := hEconn.subset_connectedComponentIn hz₀ hEX
  refine ⟨connectedComponentIn Xᶜ z₀, ⟨⟨z₀, hEX hz₀, rfl⟩, fun h => hEunb (h.subset hER)⟩, ?_⟩
  rintro R ⟨⟨w, hw, rfl⟩, hRunb⟩
  obtain ⟨z, hzR, hzE⟩ : ∃ z ∈ connectedComponentIn Xᶜ w, z ∈ E := by
    by_contra hcon
    exact hRunb ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset fun z hz => by
      by_contra h
      exact hcon ⟨z, hz, h⟩)
  rw [connectedComponentIn_eq hzR, connectedComponentIn_eq (hER hzE)]
