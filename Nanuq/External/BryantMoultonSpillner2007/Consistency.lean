module

public import Nanuq.External.BryantMoulton2004.NeighborNet
public import Nanuq.External.BandeltDress1992.Theorem3
public import Nanuq.External.BryantMoultonSpillner2007.Theorem42

/-!
# Bryant, Moulton, Spillner 2007: the consistency of Neighbor-Net

D. Bryant, V. Moulton, A. Spillner, *Consistency of the Neighbor-Net algorithm*, Algorithms Mol. Biol. 2 (2007), 8,
<https://doi.org/10.1186/1748-7188-2-8>. NANUQ cites it as [Bryant2007], for its terminology on splits ("We adopt
standard terminology concerning splits [Bryant2007]", line 899) and for the uniqueness of the weighted split system of
a circular distance (lines 939-940). Its main theorem, that Neighbor-Net returns the weighted split system of a circular
distance, is what Step 4 of NANUQ needs on the theoretical distance, and what Bryant, Moulton 2004 state ("If the input
distance matrix is circular, Neighbor-Net is guaranteed to return the corresponding circular splits with their split
weights") and refer to a technical report for.

The source's terms (its Section 2), on the splits of `External.BandeltDress1992`, with the orderings, the procedure
FINDORDERING and the output of Neighbor-Net of `External.BryantMoulton2004`, which follows the source's Section 3:

* `IsSplitWeightFunction`, `support`: "A split weight function on `X` is a map `ω: 𝒮(X) → ℝ≥0`", and its support
  `{S ∈ 𝒮(X) | ω(S) > 0}`.
* `IsCircularWeightFunction`, `IsCircularDistance`, `IsCompatibleOrdering`: circular split weight functions, circular
  distance functions, and orderings compatible with a distance. A circular distance function is a distance function,
  "a map `d: X × X → ℝ≥0` such that for all `x, y ∈ X` both `d(x, x) = 0` and `d(x, y) = d(y, x)` hold"; Neighbor-Net
  is defined on every real function of two taxa.
* `isCircular_iff`: the circular split systems of the source are those of Bandelt, Dress 1992.
* `eq_of_isCircularWeightFunction`: "the representation of a circular distance function `d` is unique" (Section 2).
* `IsCompatibleSplitOn`, `theorem4_2`: **Theorem 4.2**, FINDORDERING on clusters of a set `Y`.
* `qPoints`, `theorem4_8`: **Theorem 4.8**, the `Q`-criterion selects two elements adjacent in an ordering compatible
  with the distance.
* `findOrdering_singletons`: FINDORDERING from the singletons returns an ordering compatible with a circular distance.
* `theorem4_1`: **Theorem 4.1**, the consistency of Neighbor-Net; `exists_isNeighborNetOutput`, and
  `isNeighborNetOutput_splitDist_iff`: on the distance of a circular split weight function, Neighbor-Net returns it,
  and only it.

The source writes the split systems as nonempty sets of splits; the empty set of splits is taken circular here, so that
the zero distance is circular, with the zero split weight function.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.BryantMoultonSpillner2007

open External.BandeltDress1992 (Split splitDist)
open External.BryantMoulton2004

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The source's terms -/

/-- A split weight function: "a map `ω: 𝒮(X) → ℝ≥0`" (Section 2), a real function with nonnegative values. -/
def IsSplitWeightFunction (ω : Split X → ℝ) : Prop := ∀ S, 0 ≤ ω S

/-- The support of a split weight function: "the set `{S ∈ 𝒮(X) | ω(S) > 0}`" (Section 2). -/
def support (ω : Split X → ℝ) : Set (Split X) := {S | 0 < ω S}

/-- A circular split weight function: "A split weight function `ω` is called circular if the split system [its
support] is circular" (Section 2), a split system being circular "if there exists an ordering `Θ` of `X` such that
[it] is compatible with `Θ`", as in Bryant, Moulton 2004 (`External.BryantMoulton2004.IsCircular`). -/
def IsCircularWeightFunction (ω : Split X → ℝ) : Prop := IsCircular (support ω)

/-- A circular distance function: "A distance function `d` is called circular if there exists a circular split weight
function `ω` such that `d = d_ω`" (Section 2). -/
def IsCircularDistance (d : X → X → ℝ) : Prop :=
  ∃ ω, IsSplitWeightFunction ω ∧ IsCircularWeightFunction ω ∧ d = splitDist ω

/-- An ordering compatible with a distance function: "An ordering `Θ` of `X` is said to be compatible with `d` if there
exists `ω` such that `d = d_ω` and [its support] `⊆ 𝒮_Θ`" (Section 2). -/
def IsCompatibleOrdering (Θ : List X) (d : X → X → ℝ) : Prop :=
  ∃ ω, IsSplitWeightFunction ω ∧ d = splitDist ω ∧ ∀ S ∈ support ω, IsCompatibleSplit Θ S

/-! ### Circular split systems and the uniqueness of the representation -/

/-- **The circular split systems are those of Bandelt, Dress 1992**: a split system whose splits each have a side of
consecutive taxa of an ordering `x₁, …, xₙ` is a set of splits of the convex `n`-gon with vertices `x₁, …, xₙ`, whose
sides avoiding `x₁` are runs among `x₂, …, xₙ`, and conversely. -/
theorem isCircular_iff {𝒮 : Set (Split X)} : IsCircular 𝒮 ↔ External.BandeltDress1992.IsCircular 𝒮 := by
  constructor
  · rintro ⟨Θ, hΘ, h⟩
    refine BMS.isCircular_of_isRun hΘ fun S hS => ?_
    obtain ⟨l, hl, hne, hm⟩ := h S hS
    exact ⟨_, hm, BMS.isRun_of_infix hΘ.1 hl hne⟩
  · rintro ⟨Θ, hnd, hall, h⟩
    refine ⟨Θ, ⟨hnd, fun x => ⟨fun _ => mem_univ x, fun _ => hall x⟩⟩, fun S hS => ?_⟩
    obtain ⟨l, hl, hne, hm⟩ := h hS
    exact ⟨l, hl.trans (List.tail_suffix Θ).isInfix, hne, hm⟩

/-- **The representation of a circular distance function is unique** (Section 2): "if `d = d_{ω₁}` and `d = d_{ω₂}` for
circular split weight functions `ω₁` and `ω₂` then `ω₁ = ω₂` holds [10]", [10] being Bandelt, Dress 1992
(`External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular`, with `isCircular_iff`). -/
theorem eq_of_isCircularWeightFunction {ω₁ ω₂ : Split X → ℝ} (h₁ : IsSplitWeightFunction ω₁)
    (hc₁ : IsCircularWeightFunction ω₁) (h₂ : IsSplitWeightFunction ω₂) (hc₂ : IsCircularWeightFunction ω₂)
    (h : splitDist ω₁ = splitDist ω₂) : ω₁ = ω₂ := by
  have e : ∀ ω : Split X → ℝ, IsSplitWeightFunction ω → {S | ω S ≠ 0} = support ω := fun ω hω => by
    ext S
    exact ⟨fun hS => lt_of_le_of_ne (hω S) (Ne.symm hS), fun hS => ne_of_gt hS⟩
  exact External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular h₁ h₂
    (e ω₁ h₁ ▸ isCircular_iff.1 hc₁) (e ω₂ h₂ ▸ isCircular_iff.1 hc₂) h

/-! ### Theorem 4.2 -/

/-- A split `S` of the nodes of `Y` is compatible with the ordering `Θ` of `Y`: one of its sides is the set of a
nonempty run of consecutive nodes of `Θ` (Section 2, for the set `Y`). -/
def IsCompatibleSplitOn {Y : Finset X} (Θ : List X) (S : Split ↥Y) : Prop :=
  ∃ l : List X, l <:+: Θ ∧ l ≠ [] ∧ ∃ A ∈ S.val, l.toFinset = A.map (Function.Embedding.subtype (· ∈ Y))

set_option linter.unusedSectionVars false in
/-- **Theorem 4.2**: "Let `d: Y × Y → ℝ≥0` be a distance function that is induced by a circular split weight function
`ω: 𝒮(Y) → ℝ≥0`. In addition, let `𝒞` be a collection of mutually disjoint clusters with the property that
`Y = ⋃_{C ∈ 𝒞} C`, and assume there exists an ordering of `Y` that is compatible with `ω` and with `𝒞`. Then
FINDORDERING(`𝒞`, `d`) will compute an ordering that is compatible with the collection of clusters `𝒞` and with the
split weight function `ω`." Every ordering that FINDORDERING can return is.

The source's proof is by induction, on `|Y|` and then on `|𝒞|`: the reduction case by Propositions 4.3 and 4.4 (the
reduced distance satisfies Kalmanson's inequalities for the reduced ordering, and the expanded ordering is compatible
with `ω`, by the formula of the weight `ω'(S')` of a circular split as a combination of four distances), the selection
case by Propositions 4.5 and 4.6 (the distance between the clusters is circular, `BMS.prop4_6`), Theorem 4.8
(`BMS.theorem4_8_list`), Corollary 4.9 (`BMS.corollary4_9`) and Proposition 4.10 (the selected nodes can be made
adjacent, `BMS.prop4_10`). -/
theorem theorem4_2 (c : ReductionCoeffs) {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {d : X → X → ℝ}
    {ω : Split ↥(clusterSet 𝒞) → ℝ} (hω : ∀ S, 0 ≤ ω S) (hd : ∀ a b : ↥(clusterSet 𝒞), d a b = splitDist ω a b)
    (h₀ : ∃ Θ₀, IsOrdering (clusterSet 𝒞) Θ₀ ∧ IsCompatibleWithClusters 𝒞 Θ₀ ∧
      ∀ S, 0 < ω S → IsCompatibleSplitOn Θ₀ S)
    {Θ : List X} (hΘ : FindOrdering c 𝒞 d Θ) :
    IsOrdering (clusterSet 𝒞) Θ ∧ IsCompatibleWithClusters 𝒞 Θ ∧ ∀ S, 0 < ω S → IsCompatibleSplitOn Θ S := by
  obtain ⟨Θ₀, h₀, h₀c, h₀ω⟩ := h₀
  have hd₀ := BMS.lcompat_of_splitOn h₀ hω hd h₀ω
  have hdΘ := BMS.findOrdering_lcompat c h𝒞 hΘ ⟨Θ₀, h₀, h₀c, hd₀⟩
  obtain ⟨hord, hcl⟩ := FindOrdering.isOrdering h𝒞 hΘ
  exact ⟨hord, hcl, BMS.splitOn_of_lcompat h₀ hord hω hd h₀ω hdΘ⟩

/-! ### Theorem 4.8 -/

/-- The `Q`-criterion on the elements of `M`, `Q(x, y) = (n - 2) d(x, y) - ∑_{z ∈ M} d(x, z) - ∑_{z ∈ M} d(y, z)` with
`n = |M|` (Theorem 4.8): (3) of Bryant, Moulton, Spillner 2007 on the clusters `{z}`, `z ∈ M`. -/
def qPoints {M : Type*} [Fintype M] (d : M → M → ℝ) (x y : M) : ℝ :=
  ((Fintype.card M : ℝ) - 2) * d x y - ∑ z, d x z - ∑ z, d y z

/-- **Theorem 4.8**: "Let `M` be a set of `n` elements and `d: M × M → ℝ≥0` be a circular distance function. Suppose
that `x, y` minimize `Q(x, y)`. Then there is an ordering of `M` that is compatible with `d` in which `x` and `y` are
adjacent." The minimum is over pairs of distinct elements. The source's proof: for an ordering `x₁, …, xₙ` compatible
with `d` with `x = x₁`, `y = x_r`, `r ≥ 3`, moving `x_r` next to `x₁` keeps every split of positive weight compatible,
by the sign of `λ(S) = ∑_{l < r} Q_S(x_l, x_{l+1}) - (r - 1) Q_S(x₁, x_r)` (Lemma 4.7), here `BMS.theorem4_8_list` on
an ordering of `M`. Departure from the paper: the source takes, "without loss of generality, `2 ≤ r ≤ ⌈n/2⌉`", which
misses `y` opposite `x` for an even `n` (`r = n/2 + 1`; for `n = 4`, `x₁` and `x₃`), so the WLOG fails. The proof here
takes `2 ≤ r ≤ ⌊n/2⌋ + 1`, which a rotation or a reversal of the ordering always reaches, and uses Lemma 4.7 for
`3 ≤ r ≤ ⌊n/2⌋ + 1`, where its case (iii) gives only `λ(S) ≤ 0` (`BMS.lemma4_7`); that suffices, as the splits of
case (iii) stay compatible with the new ordering. -/
theorem theorem4_8 {M : Type*} [Fintype M] [DecidableEq M] {d : M → M → ℝ} (hd : IsCircularDistance d) {x y : M}
    (hxy : x ≠ y) (hmin : ∀ a b : M, a ≠ b → qPoints d x y ≤ qPoints d a b) :
    ∃ Θ, IsOrdering univ Θ ∧ IsCompatibleOrdering Θ d ∧ Adjacent Θ x y := by
  obtain ⟨ω, hω, ⟨Θ₀, h₀, hc⟩, rfl⟩ := hd
  have hd₀ : BMS.LCompat Θ₀ (splitDist ω) := (BMS.lcompat_iff_exists_split h₀).2 ⟨ω, hω, rfl, hc⟩
  have hm : ∀ w, w ∈ Θ₀ := fun w => (h₀.2 w).2 (mem_univ w)
  have hq : ∀ u v, BMS.qList Θ₀ (splitDist ω) u v = qPoints (splitDist ω) u v := by
    intro u v
    have ht : Θ₀.toFinset = univ := by ext w; simp [hm w]
    have hl : (Θ₀.length : ℝ) = Fintype.card M := by
      rw [← List.toFinset_card_of_nodup h₀.1, ht, card_univ]
    simp only [BMS.qList, qPoints, ht, hl]
  obtain ⟨Θ, hnd, hmem, hdΘ, hadj⟩ := BMS.theorem4_8_list h₀.1 hd₀ (hm x) (hm y) hxy
    (fun u _ v _ huv => by rw [hq, hq]; exact hmin u v huv)
  have hΘ : IsOrdering univ Θ := ⟨hnd, fun w => ⟨fun _ => mem_univ w, fun _ => (hmem w).2 (hm w)⟩⟩
  exact ⟨Θ, hΘ, (BMS.lcompat_iff_exists_split hΘ).1 hdΘ, hadj⟩

/-! ### Theorem 4.1 -/

/-- **FINDORDERING finds an ordering compatible with a circular distance** (Section 4): "We will show that, for a
circular distance function `d = d_ω` on `X`, the call FINDORDERING(`{{x} | x ∈ X}`, `d`) will produce an ordering `Θ`
of `X` that is compatible with `d`": Theorem 4.2 on the singletons, which every ordering compatible with `ω` is
compatible with. -/
theorem findOrdering_singletons {c : ReductionCoeffs} {d : X → X → ℝ} (hd : IsCircularDistance d) {Θ : List X}
    (h : FindOrdering c singletons d Θ) : IsOrdering univ Θ ∧ IsCompatibleOrdering Θ d := by
  obtain ⟨ω, hω, ⟨Θ₀, h₀, hc⟩, rfl⟩ := hd
  have hd₀ : BMS.LCompat Θ₀ (splitDist ω) := (BMS.lcompat_iff_exists_split h₀).2 ⟨ω, hω, rfl, hc⟩
  have hsing : IsClusterSet (singletons : Finset (List X)) := by
    refine ⟨fun C hC => ?_, fun C hC D hD hCD w hw hw' => ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
      simp
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hD
      simp only [List.mem_singleton] at hw hw'
      exact hCD (by rw [← hw, ← hw'])
  have hY : clusterSet (singletons : Finset (List X)) = univ := by
    ext w
    simp only [clusterSet, singletons, Finset.mem_biUnion, Finset.mem_image, mem_univ, true_and, iff_true]
    exact ⟨[w], ⟨w, rfl⟩, by simp⟩
  have hcl : IsCompatibleWithClusters (singletons : Finset (List X)) Θ₀ := by
    intro C hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
    exact Or.inl ((List.singleton_infix_iff x Θ₀).2 ((h₀.2 x).2 (mem_univ x)))
  have hdΘ := BMS.findOrdering_lcompat c hsing h ⟨Θ₀, hY ▸ h₀, hcl, hd₀⟩
  have hΘ : IsOrdering univ Θ := hY ▸ (FindOrdering.isOrdering hsing h).1
  exact ⟨hΘ, (BMS.lcompat_iff_exists_split hΘ).1 hdΘ⟩

/-- A split metric vanishes on the diagonal. -/
private theorem splitDist_self (ω : Split X → ℝ) (x : X) : splitDist ω x x = 0 := by
  simp [splitDist, External.BandeltDress1992.splitMetric]

/-- The least squares criterion is nonnegative for weights positive off the diagonal, when `d` vanishes on the
diagonal. -/
private theorem lsResidual_nonneg {W d : X → X → ℝ} (hW : ∀ x y, x ≠ y → 0 < W x y) (hd : ∀ x, d x x = 0)
    (ψ : Split X → ℝ) : 0 ≤ lsResidual W d ψ := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp [hd, splitDist_self]
  · exact mul_nonneg (hW x y hxy).le (sq_nonneg _)

/-- The least squares criterion of a representation of `d` is `0`. -/
private theorem lsResidual_self {W : X → X → ℝ} {ω : Split X → ℝ} :
    lsResidual W (splitDist ω : X → X → ℝ) ω = 0 := by
  simp [lsResidual]

/-- **Theorem 4.1**, the consistency of Neighbor-Net: "If `d: X × X → ℝ≥0` is a circular distance function, then the
output of the Neighbor-Net algorithm is a circular split weight function `ω: 𝒮(X) → ℝ≥0` with the property that
`d = d_ω`." For every resolution of the choices of FINDORDERING and every positive weights `W` of the least squares.
The source's proof: the ordering is compatible with `d` (`findOrdering_singletons`), and "The non-negative least squares
procedure finds the distance function in `{d_φ | φ: 𝒮(X) → ℝ≥0, [support of φ] ⊆ 𝒮_Θ}` that is closest to `d`. As this
set of distance functions includes `d_ω`, the least squares procedure returns exactly `d = d_ω`." -/
theorem theorem4_1 {c : ReductionCoeffs} {W d : X → X → ℝ} (hW : ∀ x y, x ≠ y → 0 < W x y)
    (hd : IsCircularDistance d) {ω : Split X → ℝ} (h : IsNeighborNetOutput c W d ω) :
    IsSplitWeightFunction ω ∧ IsCircularWeightFunction ω ∧ d = splitDist ω := by
  obtain ⟨Θ, hF, hω, hc, hmin⟩ := h
  obtain ⟨hΘ, ω', hω', rfl, hc'⟩ := findOrdering_singletons hd hF
  have h1 := hmin ω' hω' fun S hS => hc' S (lt_of_le_of_ne (hω' S) (Ne.symm hS))
  rw [lsResidual_self] at h1
  have h0 : lsResidual W (splitDist ω') ω = 0 :=
    le_antisymm h1 (lsResidual_nonneg hW (splitDist_self ω') ω)
  have heq : splitDist ω' = splitDist ω := by
    funext x y
    by_cases hxy : x = y
    · subst hxy; rw [splitDist_self, splitDist_self]
    · have hterm := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => ?_).1 h0 x (mem_univ x)
      · have h1 := (sum_eq_zero_iff_of_nonneg fun y _ => ?_).1 hterm y (mem_univ y)
        · have h2 := (mul_eq_zero.1 h1).resolve_left (hW x y hxy).ne'
          linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h2]
        · by_cases hy : x = y
          · subst hy; simp [splitDist_self]
          · exact mul_nonneg (hW x y hy).le (sq_nonneg _)
      · by_cases hy : x = y
        · subst hy; simp [splitDist_self]
        · exact mul_nonneg (hW x y hy).le (sq_nonneg _)
  exact ⟨hω, ⟨Θ, hΘ, fun S hS => hc S (ne_of_gt hS)⟩, heq⟩

/-- **Neighbor-Net returns an output on a circular distance**: FINDORDERING returns an ordering
(`FindOrdering.exists`), compatible with `d` (`findOrdering_singletons`), and the split weight function representing
`d` on it has the least possible least squares criterion, `0`. -/
theorem exists_isNeighborNetOutput (c : ReductionCoeffs) {W d : X → X → ℝ} (hW : ∀ x y, x ≠ y → 0 < W x y)
    (hd : IsCircularDistance d) : ∃ ω, IsNeighborNetOutput c W d ω := by
  have hsing : IsClusterSet (singletons : Finset (List X)) := by
    refine ⟨fun C hC => ?_, fun C hC D hD hCD w hw hw' => ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
      simp
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hD
      simp only [List.mem_singleton] at hw hw'
      exact hCD (by rw [← hw, ← hw'])
  obtain ⟨Θ, hF⟩ := FindOrdering.exists c hsing d
  obtain ⟨-, ω, hω, rfl, hc⟩ := findOrdering_singletons hd hF
  refine ⟨ω, Θ, hF, hω, fun S hS => hc S (lt_of_le_of_ne (hω S) (Ne.symm hS)), fun ψ _ _ => ?_⟩
  rw [lsResidual_self]
  exact lsResidual_nonneg hW (splitDist_self ω) ψ

/-- **On the distance of a circular split weight function, Neighbor-Net returns it, and only it**: "If the input
distance matrix is circular, Neighbor-Net is guaranteed to return the corresponding circular splits with their split
weights" (Bryant, Moulton 2004). An output exists (`exists_isNeighborNetOutput`), is circular with the same distance
(`theorem4_1`), and so is `ω₀` (`eq_of_isCircularWeightFunction`). -/
theorem isNeighborNetOutput_splitDist_iff (c : ReductionCoeffs) {W : X → X → ℝ} (hW : ∀ x y, x ≠ y → 0 < W x y)
    {ω₀ : Split X → ℝ} (h₀ : IsSplitWeightFunction ω₀) (hc₀ : IsCircularWeightFunction ω₀) (ω : Split X → ℝ) :
    IsNeighborNetOutput c W (splitDist ω₀) ω ↔ ω = ω₀ := by
  have hd : IsCircularDistance (splitDist ω₀) := ⟨ω₀, h₀, hc₀, rfl⟩
  have key : ∀ ω, IsNeighborNetOutput c W (splitDist ω₀) ω → ω = ω₀ := fun ω h => by
    obtain ⟨hω, hc, he⟩ := theorem4_1 hW hd h
    exact eq_of_isCircularWeightFunction hω hc h₀ hc₀ he.symm
  refine ⟨key ω, ?_⟩
  rintro rfl
  obtain ⟨ω₁, h₁⟩ := exists_isNeighborNetOutput c hW hd
  exact key ω₁ h₁ ▸ h₁

end External.BryantMoultonSpillner2007
