module

public import Mathlib.Analysis.Normed.Module.Convex
public import Nanuq.Basic.Planar.Arc
public import Nanuq.Basic.Planar.Jordan.Parity
public import Nanuq.Basic.Planar.Jordan.Sectors

/-!
# The Jordan curve theorem for polygons

Diestel, *Graph Theory* (GTM 173), **Theorem 4.1.1**: for every polygon `P` in the plane, `ℂ \ P` has exactly two
regions, of which exactly one is bounded, and each of the two regions has the whole of `P` as its frontier.

## Main results

* `Polygon.IsSimple.regions_compl`: Theorem 4.1.1 for a simple polygon of Mathlib's `Polygon ℂ n`.
* `Set.IsPolygon.regions_compl`: Theorem 4.1.1 for a polygon of Diestel's, given as a point set.

The proof counts the sides that a ray crosses: the parity of the count is constant on each region and differs on the
two sides of a side, which gives two regions at least; a point near the polygon can be linked alongside it to a point
near any given side, on one of its two sides, which gives two regions at most.

## The argument

Diestel's proof (Theorem 4.1.1), in these steps.

* At least two regions. After a rotation (`Polygon.Jordan.exists_rotation`) no side is horizontal, and the parity of
  the number of sides that a horizontal ray crosses (`Polygon.Jordan.parity`) is locally constant off `P`
  (`Polygon.Jordan.parity_eventually_eq`), so constant on each region; it differs at two points close to the midpoint
  of a side, on its two sides (`Polygon.Jordan.parity_flip`).
* At most two regions. Departure from the paper: Diestel links a point near `P` to a point near a given side by an arc
  that runs alongside `P` in a narrow strip around it. Here the strip is replaced by small discs about the points of
  `P`, and following the strip by the connectedness of `P` (`Polygon.Jordan.isConnected_boundary`), which avoids
  building that arc around each corner. In a small disc about a point of `P`, the points off `P` form two sectors,
  each connected and with all of `P` in the disc in its closure (`Polygon.Jordan.exists_local`,
  `Polygon.Jordan.exists_two_sectors`). So the points of `P` in the closure of a region form a subset of `P` that is
  open in `P`; it is also closed and not empty, so it is all of `P`. In a disc about one point of `P`, every region
  then meets, and so contains, one of the two sectors: there are at most two regions.
* Exactly one region is unbounded, since `P` is compact (`IsCompact.existsUnique_not_isBounded`).
* Frontiers: the frontier of a region lies in `P` (`Polygon.Jordan.frontier_connectedComponentIn_subset`), and every
  point of `P` is in the closure of every region, by the step above.
-/

@[expose] public section

open Set Bornology Filter Topology Metric

namespace Polygon.Jordan

variable {n : ℕ} {P : Polygon ℂ n}

/-- The boundary of a polygon is the union of its sides, as segments. -/
theorem boundary_eq (P : Polygon ℂ n) : P.boundary ℝ = ⋃ j, segment ℝ (P j) (P (finRotate n j)) := by
  simp [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment]

/-- A point of the boundary lies on a side. -/
theorem mem_boundary_iff {z : ℂ} : z ∈ P.boundary ℝ ↔ ∃ j, z ∈ segment ℝ (P j) (P (finRotate n j)) := by
  rw [boundary_eq, mem_iUnion]

/-- With at least two corners, the next corner is another one. -/
theorem finRotate_ne_self (h : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro h'
  have := congrArg Fin.val h'
  rw [coe_finRotate] at this
  split_ifs at this with h1
  · rw [h1, Fin.val_last] at this
    omega
  · omega

/-- With at least three corners, the corner after the next is another one. -/
theorem finRotate_finRotate_ne_self (h : 3 ≤ n) (i : Fin n) : finRotate n (finRotate n i) ≠ i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro h'
  have := congrArg Fin.val h'
  simp only [coe_finRotate, Fin.ext_iff, Fin.val_last] at this
  split_ifs at this with h1 h2 h2 <;> simp_all [Fin.ext_iff] <;> omega

/-- Two sides of a simple polygon meet only in ends of the first. -/
theorem eq_or_eq_of_mem_side (hP : P.IsSimple) {i j : Fin n} (hij : i ≠ j) {z : ℂ}
    (hi : z ∈ segment ℝ (P i) (P (finRotate n i))) (hj : z ∈ segment ℝ (P j) (P (finRotate n j))) :
    z = P i ∨ z = P (finRotate n i) := by
  have := hP.inter_subset i j hij
    ⟨by rwa [Polygon.edgeSet, affineSegment_eq_segment], by rwa [Polygon.edgeSet, affineSegment_eq_segment]⟩
  simpa using this

/-- For `q ≠ a` on the segment `[a, b]`, the segments `[q, a]` and `[q, b]` meet only in `q`. -/
theorem segment_inter_segment_subset {a b q : ℂ} (hq : q ∈ segment ℝ a b) (ha : a ≠ q) :
    segment ℝ q a ∩ segment ℝ q b ⊆ {q} := by
  rintro z ⟨hza, hzb⟩
  obtain ⟨t, ht0, ht1, hqt⟩ := mem_segment_iff_eq_mul.mp hq
  obtain ⟨l₁, hl₁, -, h₁⟩ := mem_segment_iff_eq_mul.mp hza
  obtain ⟨l₂, hl₂, -, h₂⟩ := mem_segment_iff_eq_mul.mp hzb
  have hba : b - a ≠ 0 := by
    intro h
    rw [h, mul_zero, sub_eq_zero] at hqt
    exact ha hqt.symm
  have ht0' : t ≠ 0 := by
    rintro rfl
    rw [Complex.ofReal_zero, zero_mul, sub_eq_zero] at hqt
    exact ha hqt.symm
  have e₁ : a - q = (-t : ℝ) * (b - a) := by
    rw [show a - q = -(q - a) by ring, hqt]
    push_cast
    ring
  have e₂ : b - q = (1 - t : ℝ) * (b - a) := by
    rw [show b - q = (b - a) - (q - a) by ring, hqt]
    push_cast
    ring
  have key : ((l₁ * t + l₂ * (1 - t) : ℝ) : ℂ) * (b - a) = 0 := by
    have := h₁.symm.trans h₂
    rw [e₁, e₂] at this
    push_cast at this ⊢
    linear_combination -this
  have hsum : l₁ * t + l₂ * (1 - t) = 0 := by
    exact_mod_cast (mul_eq_zero.mp key).resolve_right hba
  have hl₁0 : l₁ = 0 := by
    have h1 : 0 ≤ l₂ * (1 - t) := mul_nonneg hl₂ (by linarith)
    have h2 : l₁ * t = 0 := by nlinarith [mul_nonneg hl₁ ht0]
    exact (mul_eq_zero.mp h2).resolve_right ht0'
  rw [hl₁0, Complex.ofReal_zero, zero_mul, sub_eq_zero] at h₁
  exact h₁

/-- A point `q` of the segment `[a, b]`, other than its ends, splits it into `[q, a]` and `[q, b]`. -/
theorem segment_subset_union {a b q : ℂ} (hq : q ∈ segment ℝ a b) (ha : a ≠ q) (hb : b ≠ q) :
    segment ℝ a b ⊆ segment ℝ q a ∪ segment ℝ q b := by
  intro z hz
  obtain ⟨t, ht0, ht1, hqt⟩ := mem_segment_iff_eq_mul.mp hq
  obtain ⟨θ, hθ0, hθ1, hzθ⟩ := mem_segment_iff_eq_mul.mp hz
  have ht0' : t ≠ 0 := by
    rintro rfl
    rw [Complex.ofReal_zero, zero_mul, sub_eq_zero] at hqt
    exact ha hqt.symm
  have ht1' : t ≠ 1 := by
    rintro rfl
    rw [Complex.ofReal_one, one_mul, sub_left_inj] at hqt
    exact hb hqt.symm
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have htlt : t < 1 := lt_of_le_of_ne ht1 ht1'
  rcases le_total θ t with h | h
  · left
    refine mem_segment_iff_eq_mul.mpr ⟨(t - θ) / t, div_nonneg (by linarith) htpos.le,
      (div_le_one htpos).mpr (by linarith), ?_⟩
    rw [show z - q = (z - a) - (q - a) by ring, show a - q = -(q - a) by ring, hzθ, hqt]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht0'
    push_cast
    field_simp
    ring
  · right
    refine mem_segment_iff_eq_mul.mpr ⟨(θ - t) / (1 - t), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    rw [show z - q = (z - a) - (q - a) by ring, show b - q = (b - a) - (q - a) by ring, hzθ, hqt]
    have : (1 : ℂ) - t ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast htlt.ne'
    push_cast
    field_simp

/-- **The local picture.** About each of its points `q`, a simple polygon is the union of two segments `[q, a]` and
`[q, b]` meeting only in `q`: the two sides at a corner, or the two halves of a side. -/
theorem exists_local (hP : P.IsSimple) {q : ℂ} (hq : q ∈ P.boundary ℝ) :
    ∃ a b : ℂ, a ≠ q ∧ b ≠ q ∧ segment ℝ q a ∩ segment ℝ q b ⊆ {q} ∧
      segment ℝ q a ∪ segment ℝ q b ⊆ P.boundary ℝ ∧
      ∀ᶠ z in 𝓝 q, z ∈ P.boundary ℝ → z ∈ segment ℝ q a ∪ segment ℝ q b := by
  have h3 := hP.three_le
  set σ := finRotate n
  have hσ : ∀ i, σ i ≠ i := finRotate_ne_self (by omega)
  have hσσ : ∀ i, σ (σ i) ≠ i := finRotate_finRotate_ne_self h3
  have hside : ∀ i, segment ℝ (P i) (P (σ i)) ⊆ P.boundary ℝ := fun i z hz => mem_boundary_iff.mpr ⟨i, hz⟩
  -- near `q`, only the sides through `q` remain
  have hev : ∀ᶠ z in 𝓝 q, ∀ j, q ∉ segment ℝ (P j) (P (σ j)) → z ∉ segment ℝ (P j) (P (σ j)) := by
    rw [eventually_all]
    intro j
    by_cases hj : q ∈ segment ℝ (P j) (P (σ j))
    · exact Eventually.of_forall fun _ h => absurd hj h
    · filter_upwards [(isCompact_segment (P j) (P (σ j))).isClosed.isOpen_compl.mem_nhds hj] with z hz _
      exact hz
  by_cases hc : ∃ m, q = P m
  · obtain ⟨m, rfl⟩ := hc
    have hm : σ (σ.symm m) = m := σ.apply_symm_apply m
    have h1 : σ.symm m ≠ m := fun h => hσ (σ.symm m) (by rw [hm, h])
    have h2 : σ.symm m ≠ σ m := fun h => hσσ (σ.symm m) (by rw [hm, h])
    have hsymm : segment ℝ (P m) (P (σ.symm m)) = segment ℝ (P (σ.symm m)) (P (σ (σ.symm m))) := by
      rw [hm, segment_symm]
    refine ⟨P (σ.symm m), P (σ m), fun h => h1 (hP.injective h), fun h => hσ m (hP.injective h), ?_, ?_, ?_⟩
    · rintro z ⟨hza, hzb⟩
      rw [hsymm] at hza
      rcases eq_or_eq_of_mem_side hP h1 hza hzb with h | h
      · subst h
        rw [← hsymm] at hza
        rcases eq_or_eq_of_mem_side hP h1.symm hzb (by rwa [← hsymm]) with h' | h'
        · exact absurd (hP.injective h') h1
        · exact absurd (hP.injective h') h2
      · rw [hm] at h
        exact h
    · rintro z (hz | hz)
      · rw [hsymm] at hz
        exact hside _ hz
      · exact hside _ hz
    · filter_upwards [hev] with z hz hzC
      obtain ⟨j, hj⟩ := mem_boundary_iff.mp hzC
      by_cases hjm : j = m
      · subst hjm
        exact Or.inr hj
      by_cases hjm' : j = σ.symm m
      · subst hjm'
        left
        rw [hsymm]
        exact hj
      exfalso
      refine hz j (fun hq => ?_) hj
      rcases eq_or_eq_of_mem_side hP hjm hq (left_mem_segment ℝ (P m) (P (σ m))) with h | h
      · exact hjm (hP.injective h).symm
      · exact hjm' (by rw [hP.injective h]; exact (σ.symm_apply_apply j).symm)
  · push Not at hc
    obtain ⟨k, hk⟩ := mem_boundary_iff.mp hq
    have ha : P k ≠ q := fun h => hc k h.symm
    have hb : P (σ k) ≠ q := fun h => hc (σ k) h.symm
    refine ⟨P k, P (σ k), ha, hb, segment_inter_segment_subset hk ha, ?_, ?_⟩
    · rintro z (hz | hz)
      · exact hside k ((convex_segment _ _).segment_subset hk (left_mem_segment ℝ _ _) hz)
      · exact hside k ((convex_segment _ _).segment_subset hk (right_mem_segment ℝ _ _) hz)
    · filter_upwards [hev] with z hz hzC
      obtain ⟨j, hj⟩ := mem_boundary_iff.mp hzC
      by_cases hjk : j = k
      · subst hjk
        exact segment_subset_union hk ha hb hj
      exfalso
      refine hz j (fun hq' => ?_) hj
      rcases eq_or_eq_of_mem_side hP hjk hq' hk with h | h
      · rcases eq_or_eq_of_mem_side hP (Ne.symm hjk) hk hq' with h' | h'
        · exact hc k h'
        · exact hc (σ k) h'
      · rcases eq_or_eq_of_mem_side hP (Ne.symm hjk) hk hq' with h' | h'
        · exact hc k h'
        · exact hc (σ k) h'

/-- The boundary of a simple polygon is connected: consecutive sides share a corner. -/
theorem isConnected_boundary (hP : P.IsSimple) : IsConnected (P.boundary ℝ) := by
  have h3 := hP.three_le
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : Nonempty (Fin (k + 1)) := ⟨0⟩
  set s : Fin (k + 1) → Set ℂ := fun j => segment ℝ (P j) (P (finRotate (k + 1) j))
  set r : Fin (k + 1) → Fin (k + 1) → Prop := fun i j => (s i ∩ s j).Nonempty
  have hstep : ∀ i : Fin k, r i.castSucc i.succ := by
    intro i
    have : finRotate (k + 1) i.castSucc = i.succ := by
      ext
      rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
      simp
    refine ⟨P i.succ, ?_, left_mem_segment ℝ _ _⟩
    show P i.succ ∈ segment ℝ (P i.castSucc) (P (finRotate (k + 1) i.castSucc))
    rw [this]
    exact right_mem_segment ℝ _ _
  have hfrom0 : ∀ j : Fin (k + 1), Relation.ReflTransGen r 0 j := by
    intro j
    induction j using Fin.induction with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih => exact ih.tail (hstep i)
  have hto0 : ∀ j : Fin (k + 1), Relation.ReflTransGen r j 0 := by
    intro j
    have := hfrom0 j
    induction this with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine Relation.ReflTransGen.head ?_ ih
      obtain ⟨z, hz1, hz2⟩ := hbc
      exact ⟨z, hz2, hz1⟩
  rw [boundary_eq]
  exact IsConnected.iUnion_of_reflTransGen
    (fun j => ⟨⟨_, left_mem_segment ℝ _ _⟩, (convex_segment _ _).isPreconnected⟩)
    (fun i j => (hto0 i).trans (hfrom0 j))

/-- The frontier of a connected component of an open set `U` lies outside `U`. -/
theorem frontier_connectedComponentIn_subset {U : Set ℂ} (hU : IsOpen U) (x : ℂ) :
    frontier (connectedComponentIn U x) ⊆ Uᶜ := by
  intro z hz hzU
  have hRo : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
  have hnhds : connectedComponentIn U z ∈ 𝓝 z :=
    hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzU)
  obtain ⟨w, hwz, hwx⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hz) _ hnhds
  have : connectedComponentIn U x = connectedComponentIn U z :=
    (connectedComponentIn_eq hwx).trans (connectedComponentIn_eq hwz).symm
  rw [hRo.frontier_eq] at hz
  exact hz.2 (this ▸ mem_connectedComponentIn hzU)

end Polygon.Jordan

open Polygon.Jordan in
/-- **Theorem 4.1.1** (Diestel, the Jordan curve theorem for polygons). For a simple polygon `P`, `ℂ \ P` has exactly
two regions, one bounded and one unbounded, and each has the whole of `P` as its frontier.

Diestel, proof of Theorem 4.1.1: the parity of the crossings of a ray gives two regions at least, and following `P`
gives two at most; the module docstring gives the steps, and the departure from the paper in the second. -/
theorem Polygon.IsSimple.regions_compl {n : ℕ} {P : Polygon ℂ n} (hP : P.IsSimple) :
    ∃ I O : Set ℂ, (P.boundary ℝ)ᶜ.regions = {I, O} ∧ IsBounded I ∧ ¬ IsBounded O ∧
      frontier I = P.boundary ℝ ∧ frontier O = P.boundary ℝ := by
  have h3 := hP.three_le
  have : NeZero n := ⟨by omega⟩
  set σ := finRotate n
  set C := P.boundary ℝ with hC
  set U := Cᶜ with hU
  have hCc : IsCompact C := by
    rw [hC, boundary_eq]
    exact isCompact_iUnion fun j => isCompact_segment _ _
  have hUo : IsOpen U := hCc.isClosed.isOpen_compl
  have hCconn : IsConnected C := isConnected_boundary hP
  -- In a small disc about a point of `C`, the points off `C` form two sectors.
  have hloc : ∀ q ∈ C, ∃ r > 0, ∃ S₁ S₂ : Set ℂ, IsPreconnected S₁ ∧ IsPreconnected S₂ ∧
      S₁ ∪ S₂ = ball q r \ C ∧ ball q r ∩ C ⊆ closure S₁ ∩ closure S₂ := by
    intro q hq
    obtain ⟨a, b, ha, hb, hab, hTC, hev⟩ := exists_local hP hq
    obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hpa : 0 < ‖a - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
    have hpb : 0 < ‖b - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
    set r := min r₁ (min ‖a - q‖ ‖b - q‖)
    have hr : 0 < r := lt_min hr₁ (lt_min hpa hpb)
    obtain ⟨S₁, S₂, h₁, h₂, hS, hcl⟩ := exists_two_sectors ha hb hab hr
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    have hBT : ∀ z ∈ ball q r, z ∈ C ↔ z ∈ segment ℝ q a ∪ segment ℝ q b := fun z hz =>
      ⟨hball ((mem_ball.mp hz).trans_le (min_le_left _ _)), fun h => hTC h⟩
    refine ⟨r, hr, S₁, S₂, h₁, h₂, ?_, ?_⟩
    · rw [hS]
      ext z
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨hz, h⟩ => ⟨hz, fun h' => h ((hBT z hz).mp h')⟩,
        fun ⟨hz, h⟩ => ⟨hz, fun h' => h ((hBT z hz).mpr h')⟩⟩
    · rintro z ⟨hz, hzC⟩
      exact hcl ⟨hz, (hBT z hz).mp hzC⟩
  -- Every point of `C` is in the closure of every region.
  have hfr : ∀ x, frontier (connectedComponentIn U x) ⊆ C := fun x z hz => by
    simpa [hU] using frontier_connectedComponentIn_subset hUo x hz
  have hclos : ∀ x ∈ U, C ⊆ closure (connectedComponentIn U x) := by
    intro x hx
    set R := connectedComponentIn U x
    have hRU : R ⊆ U := connectedComponentIn_subset U x
    have hRo : IsOpen R := hUo.connectedComponentIn
    have hfne : (frontier R).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr h) with h' | h'
      · exact (h' ▸ mem_connectedComponentIn hx : x ∈ (∅ : Set ℂ))
      · have hP0 : P 0 ∈ C := mem_boundary_iff.mpr ⟨0, left_mem_segment ℝ _ _⟩
        exact hRU (h' ▸ mem_univ (P 0)) hP0
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp hCconn
    have hA : IsClopen {q : C | (q : ℂ) ∈ closure R} := by
      refine ⟨isClosed_closure.preimage continuous_subtypeVal, ?_⟩
      rw [isOpen_iff_mem_nhds]
      intro q hq
      obtain ⟨r, hr, S₁, S₂, h₁, h₂, hS, hcl⟩ := hloc q q.2
      obtain ⟨y, hyR, hyq⟩ := Metric.mem_closure_iff.mp hq r hr
      have hy : y ∈ S₁ ∪ S₂ := by
        rw [hS]
        exact ⟨mem_ball.mpr (by rwa [dist_comm]), hRU hyR⟩
      have hSU : ∀ z ∈ S₁ ∪ S₂, z ∈ U := fun z hz => by
        rw [hS] at hz
        exact hz.2
      have hsub : ∀ S, IsPreconnected S → S ⊆ S₁ ∪ S₂ → y ∈ S → closure S ⊆ closure R := by
        intro S hS' hSS hyS
        refine closure_mono ?_
        rw [show R = connectedComponentIn U y from connectedComponentIn_eq hyR]
        exact hS'.subset_connectedComponentIn hyS fun z hz => hSU z (hSS hz)
      have hballR : ball (q : ℂ) r ∩ C ⊆ closure R := by
        rcases hy with hy | hy
        · exact fun z hz => hsub S₁ h₁ subset_union_left hy (hcl hz).1
        · exact fun z hz => hsub S₂ h₂ subset_union_right hy (hcl hz).2
      filter_upwards [(continuous_subtypeVal.tendsto q) (isOpen_ball.mem_nhds (mem_ball_self hr))] with q' hq'
      exact hballR ⟨hq', q'.2⟩
    obtain ⟨z₀, hz₀⟩ := hfne
    have huniv := hA.eq_univ ⟨⟨z₀, hfr x hz₀⟩, frontier_subset_closure hz₀⟩
    intro q hq
    have : (⟨q, hq⟩ : C) ∈ {q : C | (q : ℂ) ∈ closure R} := huniv ▸ mem_univ _
    exact this
  have hfront : ∀ x ∈ U, frontier (connectedComponentIn U x) = C := by
    intro x hx
    refine (hfr x).antisymm fun q hq => ?_
    rw [hUo.connectedComponentIn.frontier_eq]
    exact ⟨hclos x hx hq, fun h => connectedComponentIn_subset U x h hq⟩
  -- At most two regions: those of the two sectors at a point of `C`.
  have hP0 : P 0 ∈ C := mem_boundary_iff.mpr ⟨0, left_mem_segment ℝ _ _⟩
  obtain ⟨r₀, hr₀, S₁, S₂, h₁, h₂, hS, hcl⟩ := hloc (P 0) hP0
  have hS₁ne : S₁.Nonempty := closure_nonempty_iff.mp ⟨P 0, (hcl ⟨mem_ball_self hr₀, hP0⟩).1⟩
  have hS₂ne : S₂.Nonempty := closure_nonempty_iff.mp ⟨P 0, (hcl ⟨mem_ball_self hr₀, hP0⟩).2⟩
  obtain ⟨s₁, hs₁⟩ := hS₁ne
  obtain ⟨s₂, hs₂⟩ := hS₂ne
  have hSU : ∀ z ∈ S₁ ∪ S₂, z ∈ U := fun z hz => by
    rw [hS] at hz
    exact hz.2
  have htwo : ∀ R ∈ U.regions, R = connectedComponentIn U s₁ ∨ R = connectedComponentIn U s₂ := by
    rintro R ⟨x, hx, rfl⟩
    obtain ⟨y, hyR, hyq⟩ := Metric.mem_closure_iff.mp (hclos x hx hP0) r₀ hr₀
    have hy : y ∈ S₁ ∪ S₂ := by
      rw [hS]
      exact ⟨mem_ball.mpr (by rwa [dist_comm]), connectedComponentIn_subset U x hyR⟩
    rw [connectedComponentIn_eq hyR]
    rcases hy with hy | hy
    · left
      exact connectedComponentIn_eq (h₁.subset_connectedComponentIn hy (fun z hz => hSU z (Or.inl hz)) hs₁)
    · right
      exact connectedComponentIn_eq (h₂.subset_connectedComponentIn hy (fun z hz => hSU z (Or.inr hz)) hs₂)
  -- At least two regions: the crossing parity.
  have hnd : ∀ j, P j ≠ P (σ j) := fun j h => finRotate_ne_self (by omega) j (hP.injective h).symm
  obtain ⟨w, hw0, hw⟩ := exists_rotation P hnd
  set Q : Polygon ℂ n := ⟨fun k => P k * w⟩ with hQ
  have hQside : ∀ z j, z * w ∈ segment ℝ (Q j) (Q (σ j)) ↔ z ∈ segment ℝ (P j) (P (σ j)) :=
    fun z j => mul_mem_segment_iff hw0
  set π : ℂ → ZMod 2 := fun z => parity Q (z * w) with hπ
  have hπloc : ∀ z₀ ∈ U, ∀ᶠ z in 𝓝 z₀, π z = π z₀ := by
    intro z₀ hz₀
    have hz : ∀ j, z₀ * w ∉ segment ℝ (Q j) (Q (σ j)) := fun j h =>
      hz₀ (mem_boundary_iff.mpr ⟨j, (hQside z₀ j).mp h⟩)
    have hc : Continuous fun z : ℂ => z * w := continuous_id.mul continuous_const
    exact (hc.tendsto z₀).eventually (parity_eventually_eq hw hz)
  have hconst : ∀ x ∈ U, ∀ y ∈ connectedComponentIn U x, π y = π x := by
    intro x hx y hy
    let _ : TopologicalSpace (ZMod 2) := ⊥
    have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    refine isPreconnected_connectedComponentIn.constant (fun z hz => ?_) hy (mem_connectedComponentIn hx)
    exact (continuousAt_const.congr (EventuallyEq.symm
      (hπloc z (connectedComponentIn_subset U x hz)))).continuousWithinAt
  have hm : ∀ j ≠ 0, (Q 0 + Q (σ 0)) / 2 ∉ segment ℝ (Q j) (Q (σ j)) := by
    intro j hj h
    have hmid : (Q 0 + Q (σ 0)) / 2 = (P 0 + P (σ 0)) / 2 * w := by
      simp only [hQ]
      ring
    rw [hmid, hQside] at h
    have hm0 : (P 0 + P (σ 0)) / 2 ∈ segment ℝ (P 0) (P (σ 0)) := by
      refine mem_segment_iff_eq_mul.mpr ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      push_cast
      ring
    rcases eq_or_eq_of_mem_side hP (Ne.symm hj) hm0 h with h' | h'
    · exact hnd 0 (by linear_combination -2 * h')
    · exact hnd 0 (by linear_combination 2 * h')
  obtain ⟨ε, -, h₁ε, h₂ε, hpar⟩ := parity_flip hw 0 hm
  set mQ := (Q 0 + Q (σ 0)) / 2
  set x₁ := (mQ - ε) / w
  set x₂ := (mQ + ε) / w
  have hx₁w : x₁ * w = mQ - ε := div_mul_cancel₀ _ hw0
  have hx₂w : x₂ * w = mQ + ε := div_mul_cancel₀ _ hw0
  have hx₁ : x₁ ∈ U := fun h => by
    obtain ⟨j, hj⟩ := mem_boundary_iff.mp h
    exact h₁ε j (hx₁w ▸ (hQside x₁ j).mpr hj)
  have hx₂ : x₂ ∈ U := fun h => by
    obtain ⟨j, hj⟩ := mem_boundary_iff.mp h
    exact h₂ε j (hx₂w ▸ (hQside x₂ j).mpr hj)
  have hdiff : connectedComponentIn U x₁ ≠ connectedComponentIn U x₂ := by
    intro h
    have h' := hconst x₁ hx₁ x₂ (h ▸ mem_connectedComponentIn hx₂)
    simp only [hπ, hx₁w, hx₂w] at h'
    rw [hpar] at h'
    have : (1 : ZMod 2) = 0 := by simpa using h'.symm
    exact absurd this (by decide)
  -- The regions.
  have hreg : U.regions = {connectedComponentIn U x₁, connectedComponentIn U x₂} := by
    ext R
    constructor
    · intro hR
      have e₁ := htwo _ ⟨x₁, hx₁, rfl⟩
      have e₂ := htwo _ ⟨x₂, hx₂, rfl⟩
      rcases htwo R hR with rfl | rfl <;> rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂ <;>
        simp_all
    · rintro (rfl | rfl)
      · exact ⟨x₁, hx₁, rfl⟩
      · exact ⟨x₂, hx₂, rfl⟩
  obtain ⟨O, ⟨hO, hOb⟩, huniq⟩ := hCc.existsUnique_not_isBounded
  rw [hreg] at hO huniq
  rcases hO with rfl | rfl
  · refine ⟨connectedComponentIn U x₂, connectedComponentIn U x₁, by rw [hreg, Set.pair_comm], ?_, hOb,
      hfront x₂ hx₂, hfront x₁ hx₁⟩
    by_contra hb
    exact hdiff (huniq _ ⟨Or.inr rfl, hb⟩).symm
  · refine ⟨connectedComponentIn U x₁, connectedComponentIn U x₂, hreg, ?_, hOb, hfront x₁ hx₁,
      hfront x₂ hx₂⟩
    by_contra hb
    exact hdiff (huniq _ ⟨Or.inl rfl, hb⟩)

/-- **Theorem 4.1.1** for a polygon of Diestel's, given as a point set. -/
theorem Set.IsPolygon.regions_compl {C : Set ℂ} (hC : C.IsPolygon) :
    ∃ I O : Set ℂ, Cᶜ.regions = {I, O} ∧ IsBounded I ∧ ¬ IsBounded O ∧ frontier I = C ∧ frontier O = C := by
  obtain ⟨n, P, hP, rfl⟩ := hC.exists_isSimple
  exact hP.regions_compl
