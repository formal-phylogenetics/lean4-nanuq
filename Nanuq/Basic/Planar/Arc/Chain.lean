module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval

/-!
# Polygonal chains in the plane

A polygonal chain is given by its corners `c 0, …, c k`, as a function `c : ℕ → ℂ` whose values past `k` play no
role; it is the union of the segments `[c i, c (i + 1)]`, `i < k`. Indexing by `ℕ` keeps the arithmetic of the
corners out of `Fin`; the arcs and polygons of `Nanuq/Basic/Planar/Arc.lean` are translated to chains in their proofs.

## Main definitions

* `PolygonalChain.seg`, `PolygonalChain.points`: the segments of a chain and their union.
* `PolygonalChain.IsSimple`: distinct corners, two distinct segments meeting only in ends of the first; with `k > 0`,
  the corners of a `PolygonalArc`.
* `PolygonalChain.IsSimpleCycle`: the same for a closed chain, `c k = c 0`; the corners of a simple polygon.
* `PolygonalChain.snoc`, `PolygonalChain.append`: a chain extended by a corner; two chains with common ends, joined
  into a closed chain.

## Main results

* `PolygonalChain.exists_isSimple_of_chain`: every chain contains a simple chain with the same ends (loop erasure).
* `PolygonalChain.IsSimple.isSimpleCycle_append`: two simple chains with common ends, otherwise disjoint, form a
  simple closed chain.
-/

@[expose] public noncomputable section

open Set

namespace PolygonalChain

/-- The `i`-th segment of the chain with corners `c`, from `c i` to `c (i + 1)`. -/
def seg (c : ℕ → ℂ) (i : ℕ) : Set ℂ := segment ℝ (c i) (c (i + 1))

/-- The union of the segments `[c i, c (i + 1)]`, `i < k`. -/
def points (c : ℕ → ℂ) (k : ℕ) : Set ℂ := ⋃ i ∈ Iio k, seg c i

/-- The chain with corners `c 0, …, c k` is simple: its corners are distinct and two distinct segments meet only in
ends of the first (so, by symmetry, only in common corners). -/
structure IsSimple (c : ℕ → ℂ) (k : ℕ) : Prop where
  injOn : InjOn c (Iic k)
  inter_subset : ∀ i < k, ∀ j < k, i ≠ j → seg c i ∩ seg c j ⊆ {c i, c (i + 1)}

/-- The chain extended by the corner `x` after `c k`. -/
def snoc (c : ℕ → ℂ) (k : ℕ) (x : ℂ) : ℕ → ℂ := fun j => if j ≤ k then c j else x

variable {c : ℕ → ℂ} {k : ℕ}

/-- The first end of a segment is on it. -/
theorem left_mem_seg (c : ℕ → ℂ) (i : ℕ) : c i ∈ seg c i := left_mem_segment ℝ _ _

/-- The second end of a segment is on it. -/
theorem right_mem_seg (c : ℕ → ℂ) (i : ℕ) : c (i + 1) ∈ seg c i := right_mem_segment ℝ _ _

/-- A point is on the chain iff it is on one of its segments. -/
theorem mem_points {x : ℂ} : x ∈ points c k ↔ ∃ i < k, x ∈ seg c i := by
  simp [points]

/-- Each segment is part of the chain. -/
theorem seg_subset_points {i : ℕ} (hi : i < k) : seg c i ⊆ points c k := fun _ hx => mem_points.2 ⟨i, hi, hx⟩

/-- The chain up to `c j` is part of the chain up to `c k`, `j ≤ k`. -/
theorem points_mono {j : ℕ} (h : j ≤ k) : points c j ⊆ points c k := fun _ hx => by
  obtain ⟨i, hi, hx⟩ := mem_points.1 hx
  exact mem_points.2 ⟨i, hi.trans_le h, hx⟩

/-- A segment of the plane is compact, the image of `[0, 1]`. -/
theorem isCompact_segment (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

/-- A segment of a chain is compact. -/
theorem isCompact_seg (c : ℕ → ℂ) (i : ℕ) : IsCompact (seg c i) := isCompact_segment _ _

/-- A chain is compact, a finite union of segments. -/
theorem isCompact_points (c : ℕ → ℂ) (k : ℕ) : IsCompact (points c k) :=
  (finite_Iio k).isCompact_biUnion fun i _ => isCompact_seg c i

/-- A segment of a chain is convex. -/
theorem convex_seg (c : ℕ → ℂ) (i : ℕ) : Convex ℝ (seg c i) := convex_segment _ _

/-- The last corner is on the chain, or is its first corner when the chain has no segment. -/
theorem last_mem_insert_points (c : ℕ → ℂ) (k : ℕ) : c k ∈ insert (c 0) (points c k) := by
  rcases k with _ | k
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (seg_subset_points (Nat.lt_succ_self k) (right_mem_seg c k))

/-- The chain up to an earlier corner of a simple chain is simple. -/
theorem IsSimple.mono {j : ℕ} (h : IsSimple c k) (hj : j ≤ k) : IsSimple c j where
  injOn := h.injOn.mono (Iic_subset_Iic.2 hj)
  inter_subset i hi l hl := h.inter_subset i (hi.trans_le hj) l (hl.trans_le hj)

/-- A corner of a simple chain on a segment is an end of it. -/
theorem IsSimple.eq_of_mem_seg (h : IsSimple c k) {i l : ℕ} (hi : i < k) (hl : l ≤ k) (hmem : c l ∈ seg c i) :
    l = i ∨ l = i + 1 := by
  have key : ∀ j < k, j ≠ i → c l ∈ seg c j → l = i ∨ l = i + 1 := fun j hj hji hlj => by
    have := h.inter_subset i hi j hj hji.symm ⟨hmem, hlj⟩
    rcases this with h' | h'
    · exact Or.inl (h.injOn hl (mem_Iic.2 hi.le) h')
    · exact Or.inr (h.injOn hl (mem_Iic.2 hi) h')
  rcases hl.lt_or_eq with hl | rfl
  · by_cases hli : l = i
    · exact Or.inl hli
    · exact key l hl hli (left_mem_seg c l)
  · obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    by_cases hji : j = i
    · exact Or.inr (by rw [hji])
    · exact key j (Nat.lt_succ_self j) hji (right_mem_seg c j)

/-- The extended chain has the old corners up to `c k`. -/
theorem snoc_of_le {x : ℂ} {j : ℕ} (hj : j ≤ k) : snoc c k x j = c j := by simp [snoc, hj]

/-- The extended chain has the new corner after `c k`. -/
theorem snoc_succ (x : ℂ) : snoc c k x (k + 1) = x := by simp [snoc]

/-- The extended chain has the old segments before `c k`. -/
theorem seg_snoc_of_lt {x : ℂ} {i : ℕ} (hi : i < k) : seg (snoc c k x) i = seg c i := by
  simp only [seg, snoc_of_le hi.le, snoc_of_le (Nat.succ_le_of_lt hi)]

/-- The new segment of the extended chain, from `c k` to the new corner. -/
theorem seg_snoc_self (x : ℂ) : seg (snoc c k x) k = segment ℝ (c k) x := by
  simp only [seg, snoc_of_le le_rfl, snoc_succ]

/-- The extended chain is the old chain and the new segment. -/
theorem points_snoc (x : ℂ) : points (snoc c k x) (k + 1) = points c k ∪ segment ℝ (c k) x := by
  ext y
  simp only [mem_points, mem_union]
  constructor
  · rintro ⟨i, hi, hy⟩
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
    · exact Or.inl ⟨i, hi, by rwa [seg_snoc_of_lt hi] at hy⟩
    · exact Or.inr (by rwa [seg_snoc_self] at hy)
  · rintro (⟨i, hi, hy⟩ | hy)
    · exact ⟨i, hi.trans (Nat.lt_succ_self k), by rwa [seg_snoc_of_lt hi]⟩
    · exact ⟨k, Nat.lt_succ_self k, by rwa [seg_snoc_self]⟩

/-- A simple chain extended by a segment that meets it only in its last corner is simple. -/
theorem IsSimple.extend (h : IsSimple c k) {x : ℂ} (hx : x ≠ c k)
    (hmeet : ∀ i < k, seg c i ∩ segment ℝ (c k) x ⊆ {c k}) : IsSimple (snoc c k x) (k + 1) where
  injOn i hi j hj hij := by
    simp only [mem_Iic] at hi hj
    have hxi : ∀ l ≤ k, c l ≠ x := fun l hl hlx => by
      rcases hl.lt_or_eq with hl | rfl
      · have := hmeet l hl ⟨left_mem_seg c l, hlx ▸ right_mem_segment ℝ _ _⟩
        exact hx (hlx ▸ this)
      · exact hx hlx.symm
    rcases hi.lt_or_eq with hi | rfl <;> rcases hj.lt_or_eq with hj | rfl
    · rw [snoc_of_le (Nat.lt_succ_iff.1 hi), snoc_of_le (Nat.lt_succ_iff.1 hj)] at hij
      exact h.injOn (mem_Iic.2 (Nat.lt_succ_iff.1 hi)) (mem_Iic.2 (Nat.lt_succ_iff.1 hj)) hij
    · rw [snoc_of_le (Nat.lt_succ_iff.1 hi), snoc_succ] at hij
      exact absurd hij (hxi i (Nat.lt_succ_iff.1 hi))
    · rw [snoc_of_le (Nat.lt_succ_iff.1 hj), snoc_succ] at hij
      exact absurd hij.symm (hxi j (Nat.lt_succ_iff.1 hj))
    · rfl
  inter_subset i hi j hj hij := by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi' | rfl <;>
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | rfl
    · rw [seg_snoc_of_lt hi', seg_snoc_of_lt hj', snoc_of_le hi'.le, snoc_of_le (Nat.succ_le_of_lt hi')]
      exact h.inter_subset i hi' j hj' hij
    · rw [seg_snoc_of_lt hi', seg_snoc_self, snoc_of_le hi'.le, snoc_of_le (Nat.succ_le_of_lt hi')]
      intro y hy
      have hy' := hmeet i hi' hy
      rw [mem_singleton_iff] at hy'
      subst hy'
      rcases h.eq_of_mem_seg hi' le_rfl hy.1 with h' | h'
      · exact absurd h' (by omega)
      · rw [h']; exact mem_insert_of_mem _ rfl
    · rw [seg_snoc_of_lt hj', seg_snoc_self, snoc_of_le le_rfl, snoc_succ]
      intro y hy
      have := hmeet j hj' ⟨hy.2, hy.1⟩
      rw [mem_singleton_iff] at this
      exact this ▸ mem_insert _ _
    · exact absurd rfl hij

/-- A chain without segments has no points. -/
theorem points_zero (c : ℕ → ℂ) : points c 0 = ∅ := by
  simp [points]

/-- A chain without segments is simple. -/
theorem isSimple_zero (c : ℕ → ℂ) : IsSimple c 0 where
  injOn i hi j hj _ := by simp only [mem_Iic, nonpos_iff_eq_zero] at hi hj; rw [hi, hj]
  inter_subset i hi := absurd hi (Nat.not_lt_zero i)

/-- A point `x` of a simple chain, or its first corner, ends a simple chain with the same first corner, contained in
the first one: the chain up to the first segment through `x`, cut at `x`. -/
theorem IsSimple.exists_truncate (h : IsSimple c k) {x : ℂ} (hx : x ∈ insert (c 0) (points c k)) :
    ∃ (c' : ℕ → ℂ) (k' : ℕ), IsSimple c' k' ∧ c' 0 = c 0 ∧ c' k' = x ∧ points c' k' ⊆ points c k := by
  classical
  by_cases hx0 : x = c 0
  · exact ⟨c, 0, isSimple_zero c, rfl, hx0.symm, by simp [points_zero]⟩
  have hex : ∃ j, j < k ∧ x ∈ seg c j := by
    rcases hx with hx | hx
    · exact absurd hx hx0
    · exact mem_points.1 hx
  set j := Nat.find hex with hjdef
  have hj : j < k ∧ x ∈ seg c j := Nat.find_spec hex
  have hmin : ∀ i < j, x ∉ seg c i := fun i hi hxi => Nat.find_min hex hi ⟨hi.trans hj.1, hxi⟩
  have hxj : x ≠ c j := by
    intro hxj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exact hx0 (hxj.trans (by rw [h0]))
    · refine hmin (j - 1) (by omega) ?_
      rw [hxj]
      have := right_mem_seg c (j - 1)
      rwa [Nat.sub_add_cancel hpos] at this
  have hsub : segment ℝ (c j) x ⊆ seg c j := (convex_seg c j).segment_subset (left_mem_seg c j) hj.2
  refine ⟨snoc c j x, j + 1, (h.mono hj.1.le).extend hxj ?_, snoc_of_le (Nat.zero_le j), snoc_succ x, ?_⟩
  · intro i hi y hy
    have hik : i < k := hi.trans hj.1
    obtain h1 | h1 := h.inter_subset j hj.1 i hik hi.ne' ⟨hsub hy.2, hy.1⟩
    · exact h1
    · exfalso
      have h2 := h.inter_subset i hik j hj.1 hi.ne ⟨hy.1, hsub hy.2⟩
      rw [mem_singleton_iff.1 h1] at h2
      obtain h2 | h2 := h2
      · have := h.injOn (mem_Iic.2 hj.1) (mem_Iic.2 hik.le) h2; omega
      · have := h.injOn (mem_Iic.2 hj.1) (mem_Iic.2 hik) (mem_singleton_iff.1 h2); omega
  · rw [points_snoc]
    exact union_subset (points_mono hj.1.le) (hsub.trans (seg_subset_points hj.1))

/-- Loop erasure: the chain with corners `p 0, …, p m` contains a simple chain from `p 0` to `p m`. Along the chain,
a simple chain from `p 0` to `p i` is kept: it is cut at `p (i + 1)` if it passes through `p (i + 1)`, and otherwise
cut at the first point where the segment from `p (i + 1)` back to `p i` meets it, then extended by that part of the
segment. -/
theorem exists_isSimple_of_chain (p : ℕ → ℂ) (m : ℕ) :
    ∃ (c : ℕ → ℂ) (k : ℕ), IsSimple c k ∧ c 0 = p 0 ∧ c k = p m ∧ points c k ⊆ points p m := by
  induction m with
  | zero => exact ⟨p, 0, isSimple_zero p, rfl, rfl, subset_rfl⟩
  | succ m ih =>
    obtain ⟨c, k, hs, h0, hk, hsub⟩ := ih
    have hsub' : points p m ⊆ points p (m + 1) := points_mono (Nat.le_succ m)
    have hseg : seg p m ⊆ points p (m + 1) := seg_subset_points (Nat.lt_succ_self m)
    by_cases hd : p (m + 1) ∈ insert (c 0) (points c k)
    · obtain ⟨c', k', hs', h0', hk', hsub''⟩ := hs.exists_truncate hd
      exact ⟨c', k', hs', h0'.trans h0, hk', hsub''.trans (hsub.trans hsub')⟩
    set K := insert (c 0) (points c k) with hK
    set d := p (m + 1) with hddef
    set b := p m with hbdef
    set f : ℝ → ℂ := fun t => d + t • (b - d) with hfdef
    have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have hKc : IsClosed K := ((isCompact_points c k).insert (c 0)).isClosed
    set T := Icc (0 : ℝ) 1 ∩ f ⁻¹' K with hT
    have hTc : IsCompact T := isCompact_Icc.inter_right (hKc.preimage hf)
    have hT1 : (1 : ℝ) ∈ T := by
      refine ⟨right_mem_Icc.2 zero_le_one, ?_⟩
      simp only [mem_preimage, hfdef, one_smul, add_sub_cancel]
      rw [← hk]
      exact last_mem_insert_points c k
    set t0 := sInf T with ht0def
    have ht0 : t0 ∈ T := hTc.sInf_mem ⟨1, hT1⟩
    have ht0le : ∀ t ∈ T, t0 ≤ t := fun t ht => csInf_le hTc.bddBelow ht
    obtain ⟨c', k', hs', h0', hk', hsub''⟩ := hs.exists_truncate ht0.2
    have hqd : d ≠ f t0 := fun h => hd (h ▸ ht0.2)
    refine ⟨snoc c' k' d, k' + 1, hs'.extend (by rw [hk']; exact hqd) ?_, ?_, snoc_succ d, ?_⟩
    · intro i hi y hy
      rw [hk'] at hy ⊢
      have hyK : y ∈ K := mem_insert_of_mem _ (hsub'' (seg_subset_points hi hy.1))
      have hy2 := hy.2
      rw [segment_symm, segment_eq_image'] at hy2
      obtain ⟨θ, hθ, rfl⟩ := hy2
      have heq : d + θ • (f t0 - d) = f (θ * t0) := by
        simp only [hfdef, add_sub_cancel_left, smul_smul]
      beta_reduce at hyK ⊢
      rw [heq] at hyK ⊢
      have hmem : θ * t0 ∈ T :=
        ⟨⟨mul_nonneg hθ.1 ht0.1.1, (mul_le_of_le_one_left ht0.1.1 hθ.2).trans ht0.1.2⟩, hyK⟩
      have h1 := ht0le _ hmem
      have h2 : θ * t0 = t0 := le_antisymm (mul_le_of_le_one_left ht0.1.1 hθ.2) h1
      rw [h2]
      rfl
    · rw [snoc_of_le (Nat.zero_le k'), h0', h0]
    · rw [points_snoc, hk']
      refine union_subset (hsub''.trans (hsub.trans hsub')) (Subset.trans ?_ hseg)
      have hq : f t0 ∈ seg p m := by
        rw [seg, segment_symm, segment_eq_image']
        exact ⟨t0, ht0.1, rfl⟩
      exact (convex_seg p m).segment_subset hq (right_mem_seg p m)

/-- A corner of a chain with a segment at least is on it. -/
theorem corner_mem_points {l : ℕ} (hl : l ≤ k) (hk : 0 < k) : c l ∈ points c k := by
  rcases hl.lt_or_eq with hl | rfl
  · exact seg_subset_points hl (left_mem_seg c l)
  · obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    exact seg_subset_points (Nat.lt_succ_self j) (right_mem_seg c j)

/-! ### Closed chains -/

/-- The closed chain with corners `c 0, …, c (k - 1)` and `c k = c 0` is simple: at least three corners, all
distinct, and two distinct segments meet only in ends of the first; these are the vertices of a simple polygon. -/
structure IsSimpleCycle (c : ℕ → ℂ) (k : ℕ) : Prop where
  three_le : 3 ≤ k
  injOn : InjOn c (Iio k)
  last_eq : c k = c 0
  inter_subset : ∀ i < k, ∀ j < k, i ≠ j → seg c i ∩ seg c j ⊆ {c i, c (i + 1)}

/-- The closed chain along `a 0, …, a n` and back along `b m, …, b 0`. -/
def append (a b : ℕ → ℂ) (n m : ℕ) : ℕ → ℂ := fun j => if j ≤ n then a j else b (n + m - j)

section Append

variable {a b : ℕ → ℂ} {n m : ℕ}

/-- The closed chain `append a b n m` runs along `a` up to `a n`. -/
theorem append_of_le {j : ℕ} (hj : j ≤ n) : append a b n m j = a j := by simp [append, hj]

/-- The closed chain `append a b n m` runs back along `b` after `a n = b m`. -/
theorem append_of_ge (hnm : b m = a n) {j : ℕ} (hj : n ≤ j) : append a b n m j = b (n + m - j) := by
  rcases hj.lt_or_eq with hj | rfl
  · simp [append, Nat.not_le.2 hj]
  · simp [append, hnm]

/-- The segments of the closed chain along `a`. -/
theorem seg_append_of_lt {i : ℕ} (hi : i < n) : seg (append a b n m) i = seg a i := by
  simp only [seg, append_of_le hi.le, append_of_le (Nat.succ_le_of_lt hi)]

/-- The segments of the closed chain along `b`, run backwards. -/
theorem seg_append_of_ge (hnm : b m = a n) {i : ℕ} (hi : n ≤ i) (him : i < n + m) :
    seg (append a b n m) i = seg b (n + m - 1 - i) := by
  simp only [seg, append_of_ge hnm hi, append_of_ge hnm (hi.trans (Nat.le_succ i))]
  rw [segment_symm]
  congr 2 <;> omega

/-- The closed chain `append a b n m` is the union of the two chains. -/
theorem points_append (hnm : b m = a n) : points (append a b n m) (n + m) = points a n ∪ points b m := by
  ext x
  simp only [mem_points, mem_union]
  constructor
  · rintro ⟨i, hi, hx⟩
    by_cases hin : i < n
    · exact Or.inl ⟨i, hin, by rwa [seg_append_of_lt hin] at hx⟩
    · exact Or.inr ⟨n + m - 1 - i, by omega, by rwa [seg_append_of_ge hnm (Nat.not_lt.1 hin) hi] at hx⟩
  · rintro (⟨i, hi, hx⟩ | ⟨j, hj, hx⟩)
    · exact ⟨i, by omega, by rwa [seg_append_of_lt hi]⟩
    · refine ⟨n + m - 1 - j, by omega, ?_⟩
      rw [seg_append_of_ge hnm (by omega) (by omega)]
      convert hx using 2
      omega

/-- Two simple chains with common ends, otherwise disjoint, form a simple closed chain, when they have three
segments at least. -/
theorem IsSimple.isSimpleCycle_append (ha : IsSimple a n) (hb : IsSimple b m) (h0 : b 0 = a 0)
    (hnm : b m = a n) (hinter : points a n ∩ points b m ⊆ {a 0, a n}) (hn : 0 < n) (hm : 0 < m)
    (h3 : 3 ≤ n + m) : IsSimpleCycle (append a b n m) (n + m) where
  three_le := h3
  injOn := by
    have cross : ∀ i ≤ n, ∀ l, 0 < l → l < m → a i ≠ b l := fun i hi l hl0 hlm hab => by
      have := hinter ⟨corner_mem_points hi hn, hab ▸ corner_mem_points hlm.le hm⟩
      rw [hab, ← h0, ← hnm] at this
      rcases this with h | h
      · have := hb.injOn (mem_Iic.2 hlm.le) (mem_Iic.2 (Nat.zero_le m)) h; omega
      · have := hb.injOn (mem_Iic.2 hlm.le) (mem_Iic.2 le_rfl) (mem_singleton_iff.1 h); omega
    intro i hi j hj hij
    simp only [mem_Iio] at hi hj
    by_cases hin : i ≤ n <;> by_cases hjn : j ≤ n
    · rw [append_of_le hin, append_of_le hjn] at hij
      exact ha.injOn (mem_Iic.2 hin) (mem_Iic.2 hjn) hij
    · rw [append_of_le hin, append_of_ge hnm (by omega)] at hij
      exact absurd hij (cross i hin _ (by omega) (by omega))
    · rw [append_of_le hjn, append_of_ge hnm (by omega)] at hij
      exact absurd hij.symm (cross j hjn _ (by omega) (by omega))
    · rw [append_of_ge hnm (by omega), append_of_ge hnm (by omega)] at hij
      have := hb.injOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) hij
      omega
  last_eq := by
    rw [append_of_ge hnm (by omega), append_of_le (Nat.zero_le n), Nat.sub_self, h0]
  inter_subset i hi j hj hij := by
    -- a point common to the two chains is an end of each segment through it
    have enda : ∀ l < n, ∀ x ∈ seg a l, x ∈ points b m → x ∈ ({a l, a (l + 1)} : Set ℂ) := fun l hl x hx hxb => by
      rcases hinter ⟨seg_subset_points hl hx, hxb⟩ with rfl | hx'
      · rcases ha.eq_of_mem_seg hl (Nat.zero_le n) hx with h | h
        · rw [← h]; exact mem_insert _ _
        · rw [← h]; exact mem_insert_of_mem _ rfl
      · rw [mem_singleton_iff.1 hx'] at hx ⊢
        rcases ha.eq_of_mem_seg hl le_rfl hx with h | h
        · rw [h]; exact mem_insert _ _
        · rw [h]; exact mem_insert_of_mem _ rfl
    have endb : ∀ l < m, ∀ x ∈ seg b l, x ∈ points a n → x ∈ ({b l, b (l + 1)} : Set ℂ) := fun l hl x hx hxa => by
      rcases hinter ⟨hxa, seg_subset_points hl hx⟩ with rfl | hx'
      · rw [← h0] at hx ⊢
        rcases hb.eq_of_mem_seg hl (Nat.zero_le m) hx with h | h
        · rw [← h]; exact mem_insert _ _
        · rw [← h]; exact mem_insert_of_mem _ rfl
      · rw [mem_singleton_iff.1 hx', ← hnm] at hx ⊢
        rcases hb.eq_of_mem_seg hl le_rfl hx with h | h
        · rw [h]; exact mem_insert _ _
        · rw [h]; exact mem_insert_of_mem _ rfl
    by_cases hin : i < n <;> by_cases hjn : j < n
    · rw [seg_append_of_lt hin, seg_append_of_lt hjn, append_of_le hin.le, append_of_le hin]
      exact ha.inter_subset i hin j hjn hij
    · rw [seg_append_of_lt hin, seg_append_of_ge hnm (Nat.not_lt.1 hjn) hj, append_of_le hin.le,
        append_of_le hin]
      exact fun x hx => enda i hin x hx.1 (seg_subset_points (by omega) hx.2)
    · rw [seg_append_of_ge hnm (Nat.not_lt.1 hin) hi, seg_append_of_lt hjn,
        append_of_ge hnm (Nat.not_lt.1 hin), append_of_ge hnm (by omega : n ≤ i + 1)]
      intro x hx
      have := endb _ (by omega) x hx.1 (seg_subset_points hjn hx.2)
      rw [pair_comm, show n + m - (i + 1) = n + m - 1 - i by omega,
        show n + m - i = n + m - 1 - i + 1 by omega]
      exact this
    · rw [seg_append_of_ge hnm (Nat.not_lt.1 hin) hi, seg_append_of_ge hnm (Nat.not_lt.1 hjn) hj,
        append_of_ge hnm (Nat.not_lt.1 hin), append_of_ge hnm (by omega : n ≤ i + 1)]
      have := hb.inter_subset (n + m - 1 - i) (by omega) (n + m - 1 - j) (by omega) (by omega)
      rw [pair_comm, show n + m - (i + 1) = n + m - 1 - i by omega,
        show n + m - i = n + m - 1 - i + 1 by omega]
      exact this

end Append

end PolygonalChain
