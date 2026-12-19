module

public import Nanuq.ConcordanceFactors.Proposition9Part2
public import Nanuq.QuartetDistance.Class
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Phylogenetics.MSC.Defs
public import Phylogenetics.MSC.Relabel
public import Phylogenetics.Computation.ThreeTaxa

/-!
# `3₂`-cycles: Proposition 10 and the tree-like parameters of Figure 5

The subsection "`3₂`-cycles" (lines 765-885).

* `figure5_treelike_iff` (`cl:32-treelike-region`): the tree-like parameters are those with `CF_AB|CD ≥ CF_AC|BD`;
  `map_neg_log_uniform` (`cl:32-sample`): uniform `x_i` are exponential `t_i`.
* `figure5_le_of_x₁` (`cl:32-region`): from (eq:CFdiff) (`figure5_equation_one`), the tree-like region
  `x₁ ≤ 4/(5 - x₃)`; `area_figure5_region`: "This region has area `4 ln(5/4) ≈ .89`".
* `figure5_le_of_M`, `figure5_le_of_M_half`, `area_figure5_M_region` (`cl:32-M`): with `M = max(x₂, x₄)`, the region
  `M ≤ min(2/x₁ - 3/2, 1)`, its area `2 log(5/4) + .5`, and `M ≤ 1/2`.
* `msc_rooted_match_lt_half` (`cl:32-ils-compare`): on a rooted 3-taxon species tree with internal branch `t < log(5/4)`,
  fewer than half of the gene trees match the species tree.
* `figure5_treelike_of_short` (`cl:32-not-necessary`): the branch-length condition is sufficient, not necessary.
* `three_two_treelike_of_length` (`cl:32-general`): "The result generalizes without difficulty to these more general
  networks, with `t₁` the length of the edge descended from the `3₂`-hybrid node" (lines 822-825).
* `proposition10`: **Proposition 10**, on binary level-1 networks, at any `0 ≤ ρ ≤ 1`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset MeasureTheory
open scoped Classical

namespace Nanuq

/-! ### The printed formula of Figure 5 -/

/-- Two smallest of three values are equal: the shape of a tree-like concordance factor (Definition 8). -/
def TwoSmallestEqual (p q r : ℝ) : Prop := (q = r ∧ q ≤ p) ∨ (p = r ∧ p ≤ q) ∨ (p = q ∧ p ≤ r)

/-- **The tree-like parameters are a polynomial region** (`cl:32-treelike-region`): "We say a choice of parameters is
tree-like if the CF for the network is tree-like for those parameters. The set of tree-like parameters for `N⁻` is a
region in the 5-dimensional cube, `0 ≤ x₁, x₂, x₃, x₄, γ ≤ 1`, defined by the polynomial inequality
`CF_AB|CD ≥ CF_AC|BD`" (lines 789-794): with `CF_AC|BD = CF_AD|BC`, the two smallest entries are equal exactly when
`CF_AC|BD ≤ CF_AB|CD`. (eq:CFdiff) itself is `figure5_equation_one`, in `Nanuq/Algorithm/Consistency.lean`. -/
theorem figure5_treelike_iff (γ x₁ x₂ x₃ x₄ : ℝ) :
    TwoSmallestEqual (figure5CFab γ x₁ x₂ x₃ x₄) (figure5CFac γ x₁ x₂ x₃ x₄) (figure5CFac γ x₁ x₂ x₃ x₄) ↔
      figure5CFac γ x₁ x₂ x₃ x₄ ≤ figure5CFab γ x₁ x₂ x₃ x₄ := by
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact h.ge
    · exact h.ge
  · exact fun h => Or.inl ⟨rfl, h⟩

/-- **Uniform `x` is exponential `t`** (`cl:32-sample`): "To get a sense of the size of the tree-like region on `N⁻`, we
sampled uniformly at random `10^10` points in `[0,1]^5`. For untransformed branch length parameters `t_i`, this
corresponds to sampling from an exponential distribution with mean 1" (lines 796-799): the law of `t = -log x` for `x`
uniform on `[0,1]` is the exponential distribution of rate `1`. The estimate `0.00532` itself is empirical. -/
theorem map_neg_log_uniform :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x => -Real.log x) = ProbabilityTheory.expMeasure 1 := by
  have hmeas : Measurable fun x : ℝ => -Real.log x := Real.measurable_log.neg
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply (hmeas measurableSet_Iic),
    ← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
  split_ifs with ha
  · -- `-log x ≤ a` on `[0,1]` at `x = 0`, where `log 0 = 0`, and for `x ≥ e^{-a}`
    have hset : (fun x : ℝ => -Real.log x) ⁻¹' Set.Iic a ∩ Set.Icc 0 1 = insert 0 (Set.Icc (Real.exp (-a)) 1) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, Set.mem_insert_iff]
      constructor
      · rintro ⟨hx, hx0, hx1⟩
        rcases hx0.eq_or_lt with h0 | hpos
        · exact Or.inl h0.symm
        · refine Or.inr ⟨?_, hx1⟩
          rw [← Real.exp_log hpos]
          exact Real.exp_le_exp.2 (by linarith)
      · rintro (rfl | ⟨hx, hx1⟩)
        · simp [ha]
        · have hpos : 0 < x := (Real.exp_pos _).trans_le hx
          refine ⟨?_, hpos.le, hx1⟩
          have := Real.log_le_log (Real.exp_pos _) hx
          rw [Real.log_exp] at this
          linarith
    rw [hset, measure_congr (insert_ae_eq_self _ _), Real.volume_Icc, one_mul]
  · have hset : (fun x : ℝ => -Real.log x) ⁻¹' Set.Iic a ∩ Set.Icc 0 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx hx0 hx1
      have := Real.log_nonpos hx0 hx1
      linarith
    rw [hset, measure_empty, ENNReal.ofReal_zero]

/-- Bounds on `log(5/4)`, from the series `log(5/4) = -log(1 - 1/5) = ∑ (1/5)^k / k`. -/
private theorem P10.log_five_fourths_bounds : 0.2226 < Real.log (5 / 4) ∧ Real.log (5 / 4) < 0.2235 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 5) (by norm_num) 4
  have h45 : Real.log (1 - 1 / 5) = -Real.log (5 / 4) := by
    rw [← Real.log_inv]
    norm_num
  rw [h45] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- **The tree-like region of `(x₁, x₃)`** (`cl:32-region`): "parameters are tree-like for any values of `x₂, x₄, γ` when
`x₁ ≤ 4/(5 - x₃)`" (lines 811-815), for `0 ≤ x₁, x₂, x₃, x₄, γ ≤ 1`. -/
theorem figure5_le_of_x₁ {γ x₁ x₂ x₃ x₄ : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (hx₁ : 0 ≤ x₁) (hx₂ : x₂ ≤ 1) (hx₃ : x₃ ≤ 1)
    (hx₄ : x₄ ≤ 1) (h : x₁ ≤ 4 / (5 - x₃)) : figure5CFac γ x₁ x₂ x₃ x₄ ≤ figure5CFab γ x₁ x₂ x₃ x₄ := by
  have h5 : 0 < 5 - x₃ := by linarith
  have hg : γ * (1 - γ) ≤ 1 / 4 := by nlinarith [sq_nonneg (γ - 1 / 2)]
  have hg₀ : 0 ≤ γ * (1 - γ) := mul_nonneg hγ.1 (by linarith [hγ.2])
  have h₂ : (1 - γ) ^ 2 * x₂ ≤ (1 - γ) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hx₂
  have h₄ : γ ^ 2 * x₄ ≤ γ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hx₄
  have hx : x₁ * (5 - x₃) ≤ 4 := (le_div_iff₀ h5).1 h
  have key : 0 ≤ figure5CFab γ x₁ x₂ x₃ x₄ - figure5CFac γ x₁ x₂ x₃ x₄ :=
    calc (0 : ℝ) ≤ 1 - 1 / 4 * x₁ * (5 - x₃) := by nlinarith
      _ = 1 - x₁ - 1 / 4 * x₁ * (1 - x₃) := by ring
      _ ≤ 1 - x₁ - γ * (1 - γ) * x₁ * (1 - x₃) := by
          have := mul_le_mul_of_nonneg_right hg (mul_nonneg hx₁ (by linarith : (0 : ℝ) ≤ 1 - x₃))
          nlinarith
      _ = 1 - x₁ * ((1 - γ) ^ 2 + γ * (1 - γ) * (3 - x₃) + γ ^ 2) := by ring
      _ ≤ 1 - x₁ * ((1 - γ) ^ 2 * x₂ + γ * (1 - γ) * (3 - x₃) + γ ^ 2 * x₄) := by
          have := mul_le_mul_of_nonneg_left (by linarith : (1 - γ) ^ 2 * x₂ + γ * (1 - γ) * (3 - x₃) + γ ^ 2 * x₄ ≤
            (1 - γ) ^ 2 + γ * (1 - γ) * (3 - x₃) + γ ^ 2) hx₁
          linarith
      _ = figure5CFab γ x₁ x₂ x₃ x₄ - figure5CFac γ x₁ x₂ x₃ x₄ := (figure5_equation_one γ x₁ x₂ x₃ x₄).symm
  linarith

/-- **The area of the tree-like region** (`cl:32-region`): "This region has area `4 ln(5/4) ≈ .89`" (lines 815-816): the
set of `(x₁, x₃) ∈ [0,1]²` with `x₁ ≤ 4/(5 - x₃)`. -/
theorem area_figure5_region :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 ≤ 4 / (5 - p.2)} =
      ENNReal.ofReal (4 * Real.log (5 / 4)) ∧ |4 * Real.log (5 / 4) - 0.89| < 0.005 := by
  refine ⟨?_, ?_⟩
  · set S := {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 ≤ 4 / (5 - p.2)} with hS
    have hms : MeasurableSet S :=
      (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
        (measurableSet_le measurable_fst (by fun_prop)))
    -- the section at `x₃ ∈ [0,1]` is `[0, 4/(5 - x₃)]`, as `4/(5 - x₃) ≤ 1`
    have hsec : ∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' S) =
        (Set.Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (4 / (5 - y))) y := by
      intro y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy]
        have hle : 4 / (5 - y) ≤ 1 := by
          rw [div_le_one (by linarith [hy.2])]
          linarith [hy.2]
        have : (fun x => (x, y)) ⁻¹' S = Set.Icc 0 (4 / (5 - y)) := by
          ext x
          simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
          constructor
          · rintro ⟨⟨hx0, -⟩, -, hx⟩
            exact ⟨hx0, hx⟩
          · rintro ⟨hx0, hx⟩
            exact ⟨⟨hx0, hx.trans hle⟩, hy, hx⟩
        rw [this, Real.volume_Icc, sub_zero]
      · rw [Set.indicator_of_notMem hy]
        have : (fun x => (x, y)) ⁻¹' S = ∅ := by
          ext x
          simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hy h.2.1
        rw [this, measure_empty]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hms]
    simp only [hsec]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · -- `∫₀¹ 4/(5 - y) dy = 4 ∫₄⁵ dx/x`
      congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have h1 : ∫ y in (0 : ℝ)..1, 4 / (5 - y) = 4 * ∫ y in (0 : ℝ)..1, (5 - y)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        rfl
      rw [h1, intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) 5]
      norm_num
    · have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1, (5 : ℝ) - y ≠ 0 := fun y hy => ne_of_gt (by linarith [hy.2])
      have hc : ContinuousOn (fun y : ℝ => 4 / (5 - y)) (Set.Icc 0 1) :=
        continuousOn_const.div (continuousOn_const.sub continuousOn_id) hne
      exact hc.integrableOn_Icc
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy => ?_)
      exact div_nonneg (by norm_num) (by linarith [hy.2])
  · obtain ⟨h₁, h₂⟩ := P10.log_five_fourths_bounds
    rw [abs_lt]
    constructor <;> linarith

/-- **The tree-like region of `(x₁, M)`** (`cl:32-M`): "with `M = max(x₂, x₄) ≤ 1` [...] for any `x₃`, `γ`,
`CF_AB|CD - CF_AC|BD ≥ 1 - x₁((3 + 2M)/4)`, and parameters are tree-like if `M ≤ min(2/x₁ - 3/2, 1)`" (lines 859-867). -/
theorem figure5_le_of_M {γ x₁ x₂ x₃ x₄ : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (hx₁ : 0 < x₁) (hx₃ : 0 ≤ x₃)
    (hx₂₀ : 0 ≤ x₂) (hx₄₀ : 0 ≤ x₄) (hM : max x₂ x₄ ≤ min (2 / x₁ - 3 / 2) 1) :
    1 - x₁ * ((3 + 2 * max x₂ x₄) / 4) ≤ figure5CFab γ x₁ x₂ x₃ x₄ - figure5CFac γ x₁ x₂ x₃ x₄ ∧
      figure5CFac γ x₁ x₂ x₃ x₄ ≤ figure5CFab γ x₁ x₂ x₃ x₄ := by
  set M := max x₂ x₄ with hMdef
  have hM₀ : 0 ≤ M := (le_min hx₂₀ hx₄₀).trans min_le_max
  have hM₁ : M ≤ 1 := hM.trans (min_le_right _ _)
  have hM₂ : M ≤ 2 / x₁ - 3 / 2 := hM.trans (min_le_left _ _)
  have hg : γ * (1 - γ) ≤ 1 / 4 := by nlinarith [sq_nonneg (γ - 1 / 2)]
  have hg₀ : 0 ≤ γ * (1 - γ) := mul_nonneg hγ.1 (by linarith [hγ.2])
  have h₂ : (1 - γ) ^ 2 * x₂ ≤ (1 - γ) ^ 2 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
  have h₄ : γ ^ 2 * x₄ ≤ γ ^ 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
  have h₃ : γ * (1 - γ) * (3 - x₃) ≤ 3 * (γ * (1 - γ)) := by nlinarith
  have hlow : 1 - x₁ * ((3 + 2 * M) / 4) ≤ figure5CFab γ x₁ x₂ x₃ x₄ - figure5CFac γ x₁ x₂ x₃ x₄ :=
    calc 1 - x₁ * ((3 + 2 * M) / 4)
        ≤ 1 - x₁ * ((1 - γ) ^ 2 * M + 3 * γ * (1 - γ) + γ ^ 2 * M) := by
          have hB : (1 - γ) ^ 2 * M + 3 * γ * (1 - γ) + γ ^ 2 * M ≤ (3 + 2 * M) / 4 := by
            have : (3 - 2 * M) * (γ * (1 - γ)) ≤ (3 - 2 * M) * (1 / 4) :=
              mul_le_mul_of_nonneg_left hg (by linarith)
            nlinarith
          nlinarith
      _ ≤ 1 - x₁ * ((1 - γ) ^ 2 * x₂ + γ * (1 - γ) * (3 - x₃) + γ ^ 2 * x₄) := by
          have hB : (1 - γ) ^ 2 * x₂ + γ * (1 - γ) * (3 - x₃) + γ ^ 2 * x₄ ≤
              (1 - γ) ^ 2 * M + 3 * γ * (1 - γ) + γ ^ 2 * M := by linarith
          nlinarith
      _ = _ := (figure5_equation_one γ x₁ x₂ x₃ x₄).symm
  refine ⟨hlow, ?_⟩
  have : x₁ * (3 + 2 * M) ≤ 4 := by
    have h' : M + 3 / 2 ≤ 2 / x₁ := by linarith
    rw [le_div_iff₀ hx₁] at h'
    linarith
  linarith

/-- **The area of the region of `(x₁, M)`** (`cl:32-M`): "Its area is `2 log(5/4) + .5 ≈ 95%` of the `(x₁, M)`-parameter
space shown" (lines 868-869). -/
theorem area_figure5_M_region :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ≤ 2 / p.1 - 3 / 2} =
      ENNReal.ofReal (2 * Real.log (5 / 4) + 1 / 2) ∧ |2 * Real.log (5 / 4) + 1 / 2 - 0.95| < 0.005 := by
  obtain ⟨hlog₁, hlog₂⟩ := P10.log_five_fourths_bounds
  refine ⟨?_, ?_⟩
  · set S := {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ≤ 2 / p.1 - 3 / 2} with hS
    have hms : MeasurableSet S :=
      (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
        (measurableSet_le measurable_snd (by fun_prop)))
    -- the section at `x₁ ∈ [0,1]` is `[0, min(2/x₁ - 3/2, 1)]`
    have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
        (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (min 1 (2 / x - 3 / 2))) x := by
      intro x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        have : Prod.mk x ⁻¹' S = Set.Icc 0 (min 1 (2 / x - 3 / 2)) := by
          ext y
          simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
          constructor
          · rintro ⟨-, ⟨hy0, hy1⟩, hy⟩
            exact ⟨hy0, hy1, hy⟩
          · rintro ⟨hy0, hy1, hy⟩
            exact ⟨hx, ⟨hy0, hy1⟩, hy⟩
        rw [this, Real.volume_Icc, sub_zero]
      · rw [Set.indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' S = ∅ := by
          ext y
          simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hx h.1
        rw [this, measure_empty]
    rw [Measure.volume_eq_prod, Measure.prod_apply hms]
    simp only [hsec]
    rw [lintegral_indicator measurableSet_Icc]
    have hsplit : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (4 / 5) ∪ Set.Ioc (4 / 5) 1 :=
      (Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hsplit, lintegral_union measurableSet_Ioc ((Set.Iic_disjoint_Ioc le_rfl).mono_left Set.Icc_subset_Iic_self)]
    -- on `(0, 4/5]` the section is all of `[0,1]`
    have hA : ∫⁻ x in Set.Icc (0 : ℝ) (4 / 5), ENNReal.ofReal (min 1 (2 / x - 3 / 2)) = ENNReal.ofReal (4 / 5) := by
      rw [← setLIntegral_congr Ioc_ae_eq_Icc]
      rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ENNReal)) fun x hx => by
        have : 1 ≤ 2 / x - 3 / 2 := by
          have : 5 / 2 ≤ 2 / x := by rw [le_div_iff₀ hx.1]; linarith [hx.2]
          linarith
        rw [min_eq_left this, ENNReal.ofReal_one]]
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, one_mul,
        sub_zero]
    -- on `(4/5, 1]` it is `[0, 2/x₁ - 3/2]`, and `∫_{4/5}^1 (2/x - 3/2) dx = 2 log(5/4) - 3/10`
    have hB : ∫⁻ x in Set.Ioc (4 / 5 : ℝ) 1, ENNReal.ofReal (min 1 (2 / x - 3 / 2)) =
        ENNReal.ofReal (2 * Real.log (5 / 4) - 3 / 10) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun x => ENNReal.ofReal (2 / x - 3 / 2)) fun x hx => by
        have : 2 / x - 3 / 2 ≤ 1 := by
          have : 2 / x ≤ 5 / 2 := by rw [div_le_iff₀ (by linarith [hx.1])]; linarith [hx.1]
          linarith
        rw [min_eq_right this]]
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [← intervalIntegral.integral_of_le (by norm_num)]
        congr 1
        rw [intervalIntegral.integral_sub]
        · have h1 : ∫ x in (4 / 5 : ℝ)..1, 2 / x = 2 * ∫ x in (4 / 5 : ℝ)..1, x⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            rfl
          rw [h1, integral_inv_of_pos (by norm_num) (by norm_num), intervalIntegral.integral_const]
          norm_num
        · exact (continuousOn_const.div continuousOn_id fun x hx => by
            rw [Set.uIcc_of_le (by norm_num)] at hx
            exact ne_of_gt (show (0 : ℝ) < x by linarith [hx.1])).intervalIntegrable
        · exact intervalIntegrable_const
      · have hne : ∀ x ∈ Set.Icc (4 / 5 : ℝ) 1, x ≠ 0 := fun x hx => ne_of_gt (by linarith [hx.1])
        have hc : ContinuousOn (fun x : ℝ => 2 / x - 3 / 2) (Set.Icc (4 / 5) 1) :=
          (continuousOn_const.div continuousOn_id hne).sub continuousOn_const
        exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
        have : 2 ≤ 2 / x := by rw [le_div_iff₀ (by linarith [hx.1])]; linarith [hx.2]
        simp only [Pi.zero_apply]
        linarith
    rw [hA, hB, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
    congr 1
    ring
  · rw [abs_lt]
    constructor <;> linarith

/-- **`M ≤ 1/2`** (`cl:32-M`): "if `M ≤ 1/2` (equivalently, `min{t₂, t₄} ≥ log(2) ≈ 0.693` coalescent units), parameters
are tree-like for all choices of `(x₁, x₃, γ)`" (lines 869-872). -/
theorem figure5_le_of_M_half {γ x₁ x₂ x₃ x₄ : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (hx₁ : 0 ≤ x₁) (hx₁' : x₁ ≤ 1)
    (hx₃ : 0 ≤ x₃) (hx₂₀ : 0 ≤ x₂) (hx₄₀ : 0 ≤ x₄) (hM : max x₂ x₄ ≤ 1 / 2) :
    figure5CFac γ x₁ x₂ x₃ x₄ ≤ figure5CFab γ x₁ x₂ x₃ x₄ := by
  rcases hx₁.eq_or_lt with h0 | hpos
  · subst h0
    have := figure5_equation_one γ 0 x₂ x₃ x₄
    linarith
  · refine (figure5_le_of_M hγ hpos hx₃ hx₂₀ hx₄₀ (le_min ?_ (hM.trans (by norm_num)))).2
    have : 2 ≤ 2 / x₁ := by rw [le_div_iff₀ hpos]; linarith
    linarith

/-- **Incomplete lineage sorting on a rooted 3-taxon tree** (`cl:32-ils-compare`): "if the internal branch on a rooted
3-taxon species tree has length `t < log(5/4)`, then fewer than half of the gene trees match the species tree under the
MSC" (lines 819-820): on a species tree on three taxa `a, b, c` with clusters `{a, b}`, the singletons and the root, the
internal branch (above `{a, b}`) of length `t < log(5/4)`, the multispecies coalescent gives the rooted gene tree `ab|c`
with probability `1 - (2/3) e^{-t} < 1/2`. -/
theorem msc_rooted_match_lt_half {X : Type*} [Fintype X] [DecidableEq X] {σ : SpeciesTree X}
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hX : (univ : Finset X) = {a, b, c})
    (hcl : σ.clusters = {univ, {a, b}, {a}, {b}, {c}}) (ht : σ.length {a, b} < Real.log (5 / 4)) :
    σ.rootedTripleProb a b c = 1 - 2 / 3 * Real.exp (-σ.length {a, b}) ∧ σ.rootedTripleProb a b c < 1 / 2 := by
  -- the relabelling `a, b, c ↦ 0, 1, 2` onto the tree `((a,b):t,c)` of `Computation.rootedDist_three_01`
  have hmem : ∀ x : X, x = a ∨ x = b ∨ x = c := fun x => by
    have : x ∈ (univ : Finset X) := mem_univ x
    rw [hX] at this
    simpa using this
  let f : X → Fin 3 := fun x => if x = a then 0 else if x = b then 1 else 2
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = 1 := by simp [f, hab.symm]
  have hfc : f c = 2 := by simp [f, hac.symm, hbc.symm]
  let e : X ≃ Fin 3 :=
    { toFun := f
      invFun := ![a, b, c]
      left_inv := fun x => by
        rcases hmem x with rfl | rfl | rfl
        · rw [hfa]; rfl
        · rw [hfb]; rfl
        · rw [hfc]; rfl
      right_inv := fun i => by
        fin_cases i
        · exact hfa
        · exact hfb
        · exact hfc }
  have hea : e a = 0 := hfa
  have heb : e b = 1 := hfb
  have hec : e c = 2 := hfc
  have hesa : e.symm 0 = a := rfl
  have hesb : e.symm 1 = b := rfl
  have hesc : e.symm 2 = c := rfl
  set σ' := σ.relabel e with hσ'
  have hcl' : σ'.clusters = hierarchyOf {{0, 1}} := by
    rw [hσ', SpeciesTree.relabel_clusters, hcl]
    simp only [relabelFamily, image_insert, image_singleton, map_insert, map_singleton, map_univ_equiv,
      Equiv.coe_toEmbedding, hea, heb, hec]
    decide
  have hlen : σ'.length {0, 1} = σ.length {a, b} := by
    rw [hσ', SpeciesTree.relabel_length]
    congr 1
    simp [map_insert, map_singleton, hesa, hesb]
  set x := Real.exp (-σ.length {a, b}) with hx
  -- `ab|c` is the gene tree `rootedTree3 {0, 1}`, of probability `1 - (2/3) e^{-t}`
  have hval : σ.rootedTripleProb a b c = 1 - 2 / 3 * x := by
    unfold SpeciesTree.rootedTripleProb
    have hterm : ∀ G : Finset (Finset X), (if ∃ C ∈ G, a ∈ C ∧ b ∈ C ∧ c ∉ C then σ.rootedDist id G else 0) =
        (fun G' : Finset (Finset (Fin 3)) => if ∃ C ∈ G', (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C ∧ (2 : Fin 3) ∉ C then
          σ'.rootedDist id G' else 0) (relabelFamilyEquiv e G) := by
      intro G
      simp only [relabelFamilyEquiv_apply]
      rw [σ.rootedDist_relabel e G]
      congr 1
      apply propext
      constructor
      · rintro ⟨C, hC, h1, h2, h3⟩
        refine ⟨C.map e.toEmbedding, map_mem_relabelFamily.2 hC, ?_, ?_, ?_⟩
        · rw [← hea]; exact mem_map_of_mem _ h1
        · rw [← heb]; exact mem_map_of_mem _ h2
        · rw [← hec, mem_map_equiv, Equiv.symm_apply_apply]; exact h3
      · rintro ⟨C, hC, h1, h2, h3⟩
        refine ⟨C.map e.symm.toEmbedding, mem_relabelFamily.1 hC, ?_, ?_, ?_⟩
        · rw [← hesa]; exact mem_map_of_mem _ h1
        · rw [← hesb]; exact mem_map_of_mem _ h2
        · rw [← hesc, mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]; exact h3
    rw [Finset.sum_congr rfl fun G _ => hterm G, Equiv.sum_comp (relabelFamilyEquiv e)
      (fun G' : Finset (Finset (Fin 3)) => if ∃ C ∈ G', (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C ∧ (2 : Fin 3) ∉ C then
          σ'.rootedDist id G' else 0)]
    simp only [Computation.rootedDist_three_01 σ' hcl', hlen]
    rw [Finset.sum_eq_single (rootedTree3 {0, 1})]
    · have : ∃ C ∈ rootedTree3 {0, 1}, (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C ∧ (2 : Fin 3) ∉ C := by decide
      rw [ite_eq_left this, ite_eq_left rfl]
    · intro G _ hG
      have h02 : ¬ ∃ C ∈ rootedTree3 {0, 2}, (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C ∧ (2 : Fin 3) ∉ C := by decide
      have h12 : ¬ ∃ C ∈ rootedTree3 {1, 2}, (0 : Fin 3) ∈ C ∧ (1 : Fin 3) ∈ C ∧ (2 : Fin 3) ∉ C := by decide
      rw [ite_eq_right hG]
      split_ifs with h1 h2 h3 <;> first | rfl | (subst h2; exact absurd h1 h02) | (subst h3; exact absurd h1 h12)
    · exact fun h => absurd (mem_univ _) h
  -- `t < log(5/4)` is `e^{-t} > 4/5 > 3/4`
  refine ⟨hval, ?_⟩
  have hx45 : 4 / 5 < x := by
    rw [hx, show (4 / 5 : ℝ) = Real.exp (-Real.log (5 / 4)) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_lt_exp.2 (by linarith)
  rw [hval]
  linarith

/-- **The condition is not necessary** (`cl:32-not-necessary`): "The branch length hypotheses in Proposition 10 are
sufficient, but not necessary, for tree-like CFs in the presence of `3₂`-cycles" (lines 847-848): parameters in
`(0,1]` with `x₁ > 4/5` (`t₁ < log(5/4)`) can be tree-like; the centroid of `figure5_centroid` is one. -/
theorem figure5_treelike_of_short :
    ∃ γ x₁ x₂ x₃ x₄ : ℝ, 0 < γ ∧ γ < 1 ∧ 4 / 5 < x₁ ∧ x₁ < 1 ∧ 0 < x₂ ∧ x₂ < 1 ∧ 0 < x₃ ∧ x₃ < 1 ∧ 0 < x₄ ∧ x₄ < 1 ∧
      figure5CFac γ x₁ x₂ x₃ x₄ ≤ figure5CFab γ x₁ x₂ x₃ x₄ := by
  refine ⟨1 / 2, 40 / 43, 9 / 10, 1 / 2, 9 / 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [figure5_centroid.1, figure5_centroid.2]

/-! ### Proposition 10 -/

open Phylogenetics.NMSC PhyloNetwork PhyloNetwork.Level1 Nanuq.Placement Phylogenetics.NMSC.Chain

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X} {θ : RootedNetwork.MetricData E} {ρ : ℝ}

omit [Fintype X] [DecidableEq X] in
/-- A cycle with three distinct vertices `h`, `b₁`, `b₂` has at least three arcs: with only the two reticulation arcs,
every vertex of the cycle other than `h` is the source of both. -/
private theorem P10.three_le_ncard_blobArcs (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    {h : V} (hh₂ : 2 ≤ N.graph.indegree h) {b₁ b₂ : V} (hb₁ : N.graph.blobSetoid h b₁)
    (hb₂ : N.graph.blobSetoid h b₂) (h₁ : b₁ ≠ h) (h₂ : b₂ ≠ h) (h₁₂ : b₁ ≠ b₂) :
    3 ≤ (N.graph.blobArcs h).ncard := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  have hk₁ : k₁ ∈ N.graph.blobArcs h := mem_blobArcs_iff.2 ⟨C.source₁_sameBlob hN, C.target₁ ▸ C.reticulation⟩
  have hk₂ : k₂ ∈ N.graph.blobArcs h :=
    mem_blobArcs_iff.2 ⟨C.swap.source₁_sameBlob hN, C.target₂ ▸ C.reticulation⟩
  have hsub : ({k₁, k₂} : Set E) ⊆ N.graph.blobArcs h := by
    rintro f (rfl | rfl)
    · exact hk₁
    · exact hk₂
  have heq : ({k₁, k₂} : Set E) = N.graph.blobArcs h :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair C.ne]; omega) (Set.toFinite _)
  -- a vertex of the cycle other than `h` is the source of `k₁`
  have hsrc : ∀ {b : V}, N.graph.blobSetoid h b → b ≠ h → N.graph.source k₁ = b := by
    intro b hb hbh
    obtain ⟨f, g, hfg, hf, hg, hfb, hgb⟩ := Quartet.exists_two_blobArcs hN hBin hLevel hh₂ hb
    rw [← heq] at hf hg
    have hs : ∀ {f : E}, (f = k₁ ∨ f = k₂) → (N.graph.source f = b ∨ N.graph.target f = b) → N.graph.source f = b := by
      rintro f (rfl | rfl) (h' | h')
      · exact h'
      · exact absurd (C.target₁ ▸ h') (Ne.symm hbh)
      · exact h'
      · exact absurd (C.target₂ ▸ h') (Ne.symm hbh)
    rcases hf with rfl | rfl
    · exact hs (Or.inl rfl) hfb
    · rcases hg with rfl | rfl
      · exact hs (Or.inl rfl) hgb
      · exact absurd rfl hfg
  exact h₁₂ ((hsrc hb₁ h₁).symm.trans (hsrc hb₂ h₂))

/-! ### The argument after (eq:CFdiff), on a whole network -/

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A bridge is the only arc into its target. -/
private theorem P10.eq_of_target_eq_of_isBridge (hN : N.IsPhylogenetic) {e : E} (he : N.graph.underlying.IsBridge e)
    {f : E} (hf : N.graph.target f = N.graph.target e) : f = e := by
  by_contra hfe
  have hr : N.graph.Reaches (N.graph.target e) (N.graph.source f) :=
    (isBridge_iff_reaches hN e).1 he f hfe (by rw [hf]; exact .refl)
  rw [← hf] at hr
  exact hN.not_reaches_target_source f hr

/-- **Two lineages below an arc that dominates them, the only arc into its target, coalesce on it with probability at
least `1 - e^{-t}`**: the mass of the histories below the arc with their cherry at its top. Two lineages arriving at the
bottom of the arc apart coalesce on it with probability `1 - e^{-t}`, and if they arrive together they stay so. -/
private theorem P10.one_sub_exp_mul_setMass_le (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {q : Finset X} {x y : X} (hxq : x ∈ q) (hyq : y ∈ q) (hxy : x ≠ y) {e : E}
    (hu : ∀ f, N.graph.target f = N.graph.target e → f = e) (hdx : ¬ N.AvoidingReach e N.root (N.leaf x))
    (hdy : ¬ N.AvoidingReach e N.root (N.leaf y))
    (hoth : ∀ z ∈ q, z ≠ x → z ≠ y → ¬ N.graph.Reaches (N.graph.target e) (N.leaf z)) :
    (1 - Real.exp (-θ.length e)) * setMass X N (belowSet N e) ≤
      ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
        (∏ u ∈ belowSet N e, vertexWeight N θ ρ (taxaInj N q) u bot top) *
          (if ({x, y} : Finset X) ∈ top e then 1 else 0) := by
  have hinj := validInj_taxaInj (N := N) q
  have hP2 : #({x, y} : Finset X) = 2 := card_pair hxy
  have hPq : ({x, y} : Finset X) ⊆ q := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxq
    · exact hyq
  let φ : (E → Finset (Finset X)) → ℝ := fun top => if ({x, y} : Finset X) ∈ top e then 1 else 0
  have hD₀ := downClosed_belowSet_erase (N := N) hN e
  have hdel : N.IsDeletion (∅ : Set E) := isDeletion_empty hN
  have hd : ∀ z ∈ ({x, y} : Finset X), N.DominatesOff ∅ e z := fun z hz => by
    rw [dominatesOff_empty_iff]
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hdx
    · exact hdy
  have hQ : ∀ z ∈ q \ {x, y}, ¬ N.IsBelowOff ∅ e z := fun z hz hb => by
    rw [isBelowOff_empty_iff] at hb
    obtain ⟨hzq, hzn⟩ := mem_sdiff.1 hz
    simp only [mem_insert, mem_singleton, not_or] at hzn
    exact hoth z hzq hzn.1 hzn.2 hb
  have hte : N.IsTreeArc e :=
    (N.graph.indegree_eq_one_iff _).2 ⟨e, fun f => ⟨fun h => hu _ h, fun h => h ▸ rfl⟩⟩
  have h1 : θ.inheritance e = 1 := hθ.2.2.1 e hte
  have h0 : ∀ f, N.graph.target f = N.graph.target e → f ≠ e → θ.inheritance f = 0 :=
    fun f hf hne => absurd (hu _ hf) hne
  have hge := le_sum_of_le_vertexKernel (θ := θ) (ρ := ρ) (c₀ := 1 - Real.exp (-θ.length e)) hN
    hθ.isNormalized hρ.1 hinj hD₀
    (fun h => root_notMem_belowSet hN e (mem_of_mem_erase h)) (notMem_erase _ _)
    (fun f hf => target_mem_belowSet_erase hN hf) φ
    (fun bot top => prod_vertexWeight_nonneg hθ hρ _ _ _ _)
    (fun bot top hg => by
      have hF := (frontier_of_prod_ne_zero hN hinj hD₀ hg).good_arriving hinj (notMem_erase _ _)
        fun f hf => target_mem_belowSet_erase hN hf
      have hlin := lineages_arriving_eq hN hdel (fun _ h => absurd h (Set.notMem_empty _))
        (Set.notMem_empty _) hPq hd hQ hg
      have hψ : (fun t => φ (overwrite (arcsInto N (N.graph.target e)) top t)) =
          fun t => if ({x, y} : Finset X) ∈ t e then 1 else 0 := by
        funext t
        simp only [φ, overwrite_of_mem (mem_arcsInto.2 rfl : e ∈ arcsInto N (N.graph.target e))]
      rw [hψ]
      exact one_sub_exp_mul_le_vertexKernel hρ.1 rfl h1 h0 hF hlin hP2)
  rw [insert_erase (target_mem_belowSet e)] at hge
  unfold setMass arcsIn
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  exact hge.trans_eq (mul_comm _ _)

/-- **Conditioning on the coalescence on an arc**, for the difference of the masses of a quartet tree `s` and an
alternative `r`. Two taxa `x, y`, a cherry of `s`, are below an arc that dominates them and is the only arc into its
target. If they coalesce on the arc, `s` has mass one and `r` none. Otherwise they reach the source of the arc apart, or
they coalesced below it, and a lower bound `c ≤ 1` on the difference with them apart at the source gives
`1 - e^{-t} (1 - c)`. -/
private theorem P10.le_sub_cherryMass_pair (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {q : Finset X} {x y : X} (hxq : x ∈ q) (hyq : y ∈ q) (hxy : x ≠ y) {s r : QuartetTree X}
    (hC : ({x, y} : Finset X) ∈ s.val) (hr : r ∈ s.alternatives) {e : E}
    (hu : ∀ f, N.graph.target f = N.graph.target e → f = e)
    (hbx : N.graph.Reaches (N.graph.target e) (N.leaf x)) (hby : N.graph.Reaches (N.graph.target e) (N.leaf y))
    (hdx : ¬ N.AvoidingReach e N.root (N.leaf x)) (hdy : ¬ N.AvoidingReach e N.root (N.leaf y))
    (hoth : ∀ z ∈ q, z ≠ x → z ≠ y → ¬ N.graph.Reaches (N.graph.target e) (N.leaf z)) {c : ℝ} (hc : c ≤ 1)
    (hge : c ≤ cherryMass N θ ρ (placeInj q (movePair N.leaf x y (N.graph.source e))) s -
      cherryMass N θ ρ (placeInj q (movePair N.leaf x y (N.graph.source e))) r) :
    1 - Real.exp (-θ.length e) * (1 - c) ≤
      cherryMass N θ ρ (placeInj q N.leaf) s - cherryMass N θ ρ (placeInj q N.leaf) r := by
  have hv := validInj_placeInj q N.leaf
  have hD := downClosed_belowSet (N := N) e
  have hroot := root_notMem_belowSet hN e
  have hpos := setMass_pos (X := X) (N := N) (belowSet N e)
  have hMs := setMass_mul_cherryMass hN hθ.isNormalized hρ.1 hv hD hroot s
  have hMr := setMass_mul_cherryMass hN hθ.isNormalized hρ.1 hv hD hroot r
  have hT := sum_sum_prod_eq_setMass (θ := θ) (ρ := ρ) hN hθ.isNormalized hρ.1 hv hD hroot
  have hcoal := P10.one_sub_exp_mul_setMass_le (θ := θ) (ρ := ρ) hN hθ hρ hxq hyq hxy hu hdx hdy hoth
  rw [← placeInj_leaf] at hcoal
  -- what the forest at the top of the arc gives
  have hterm : ∀ bot top : E → Finset (Finset X),
      (∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
          (c + (1 - c) * (if ({x, y} : Finset X) ∈ top e then 1 else 0)) ≤
        (∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
          (cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) s -
            cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) r) := by
    intro bot top
    by_cases hz : ∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_left ?_ (prod_vertexWeight_nonneg hθ hρ _ _ _ _)
    have hl := validInj_liftSet hv (frontier_of_prod_ne_zero hN hv hD hz)
    have hone : ({x, y} : Finset X) ∈ liftSet N (belowSet N e) (placeInj q N.leaf) top (N.graph.source e) →
        cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) s -
          cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) r = 1 := fun hmem => by
      obtain ⟨h0, h1⟩ := cherryMass_of_mem_val hN hθ hρ hl hmem hC hr
      rw [h0, h1, sub_zero]
    by_cases hxyt : ({x, y} : Finset X) ∈ top e
    · have hmem : ({x, y} : Finset X) ∈ liftSet N (belowSet N e) (placeInj q N.leaf) top (N.graph.source e) := by
        unfold liftSet
        rw [ite_eq_right (source_notMem_belowSet hN e)]
        exact mem_union_right _ (mem_biUnion.2 ⟨e, mem_filter.2 ⟨mem_univ _, rfl, target_mem_belowSet e⟩, hxyt⟩)
      rw [hone hmem, ite_eq_left hxyt]
      ring_nf
      exact le_rfl
    · rw [ite_eq_right hxyt, mul_zero, add_zero]
      rcases liftSet_pair_cases hN hxq hyq hxy hbx hby hdx hdy hoth hz with hmem | heq
      · rw [hone hmem]
        exact hc
      · rw [heq]
        exact hge
  have hsplit : ∀ bot top : E → Finset (Finset X),
      (∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
          (c + (1 - c) * (if ({x, y} : Finset X) ∈ top e then 1 else 0)) =
        c * ∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top +
          (1 - c) * ((∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
            (if ({x, y} : Finset X) ∈ top e then 1 else 0)) := fun bot top => by ring
  have hdiff : ∀ bot top : E → Finset (Finset X),
      (∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
          (cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) s -
            cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) r) =
        (∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
            cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) s -
          (∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
            cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) r := fun bot top => by ring
  refine le_of_mul_le_mul_left ?_ hpos
  calc setMass X N (belowSet N e) * (1 - Real.exp (-θ.length e) * (1 - c))
      = c * setMass X N (belowSet N e) + (1 - c) * ((1 - Real.exp (-θ.length e)) * setMass X N (belowSet N e)) := by
        ring
    _ ≤ c * setMass X N (belowSet N e) + (1 - c) * ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
          (∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
            (if ({x, y} : Finset X) ∈ top e then 1 else 0) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoal (sub_nonneg.2 hc))
    _ = ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
          (∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
            (c + (1 - c) * (if ({x, y} : Finset X) ∈ top e then 1 else 0)) := by
        simp only [hsplit, sum_add_distrib, ← mul_sum, hT]
    _ ≤ ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
          (∏ u ∈ belowSet N e, vertexWeight N θ ρ (placeInj q N.leaf) u bot top) *
            (cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) s -
              cherryMass N θ ρ (liftSet N (belowSet N e) (placeInj q N.leaf) top) r) :=
        sum_le_sum fun bot _ => sum_le_sum fun top _ => hterm bot top
    _ = setMass X N (belowSet N e) *
          (cherryMass N θ ρ (placeInj q N.leaf) s - cherryMass N θ ρ (placeInj q N.leaf) r) := by
        simp only [hdiff, sum_sub_distrib, mul_sub, hMs, hMr]

/-- **Two lineages of a cherry of `s` at one vertex are exchangeable**: the alternatives of `s` have equal mass. The
transposition of the two fixes the placement and maps one alternative to the other, the partners of a third taxon in
the two alternatives being the two lineages. -/
private theorem P10.cherryMass_alternatives_eq_of_colocated {q : Finset X} {P : X → V} {a b : X} (hPab : P a = P b)
    {s : QuartetTree X} (hsq : s.taxa = q) (hC : ({a, b} : Finset X) ∈ s.val) {r r' : QuartetTree X}
    (hr : r ∈ s.alternatives) (hr' : r' ∈ s.alternatives) :
    cherryMass N θ ρ (placeInj q P) r = cherryMass N θ ρ (placeInj q P) r' := by
  by_cases hrr : r = r'
  · rw [hrr]
  obtain ⟨hrt, -⟩ := QuartetTree.mem_alternatives.1 hr
  obtain ⟨hrt', -⟩ := QuartetTree.mem_alternatives.1 hr'
  have hQ := s.sdiff_mem hC
  obtain ⟨c, d, hcd, hQe⟩ := card_eq_two.1 (s.card_of_mem hQ)
  have hcs : c ∈ s.taxa := (mem_sdiff.1 (by rw [hQe]; simp : c ∈ s.taxa \ {a, b})).1
  -- the partner of `c` in an alternative is `a` or `b`
  have hpartner : ∀ {u : QuartetTree X}, u ∈ s.alternatives →
      ∃ B ∈ u.val, ∃ z, B = {c, z} ∧ z ≠ c ∧ z ∈ s.taxa ∧ (z = a ∨ z = b) := by
    intro u hu
    obtain ⟨hut, hus⟩ := QuartetTree.mem_alternatives.1 hu
    obtain ⟨B, hB, hcB⟩ := exists_cherry_mem u (hut ▸ hcs)
    obtain ⟨z, hBz, hzc⟩ : ∃ z, B = {c, z} ∧ z ≠ c := by
      obtain ⟨v, w, hvw, hBe⟩ := card_eq_two.1 (u.card_of_mem hB)
      rw [hBe, mem_insert, mem_singleton] at hcB
      rcases hcB with rfl | rfl
      · exact ⟨w, hBe, hvw.symm⟩
      · exact ⟨v, by rw [hBe, pair_comm], hvw⟩
    have hzs : z ∈ s.taxa := hut ▸ u.subset_taxa hB (by simp [hBz])
    refine ⟨B, hB, z, hBz, hzc, hzs, ?_⟩
    by_contra hzab
    push Not at hzab
    -- otherwise `B = {c, d}` is a cherry of `s`
    have hzQ : z ∈ s.taxa \ {a, b} := mem_sdiff.2 ⟨hzs, by simp [hzab.1, hzab.2]⟩
    rw [hQe, mem_insert, mem_singleton] at hzQ
    have hzd : z = d := hzQ.resolve_left hzc
    have hBQ : B ∈ s.val := by rw [hBz, hzd, ← hQe]; exact hQ
    exact hus (QuartetTree.eq_of_taxa_eq_of_mem hut hB hBQ)
  obtain ⟨B₁, hB₁, x₁, hBe₁, hxc₁, hxs₁, hx₁⟩ := hpartner hr
  obtain ⟨B₂, hB₂, x₂, hBe₂, hxc₂, hxs₂, hx₂⟩ := hpartner hr'
  have hx₁₂ : x₁ ≠ x₂ := fun he => hrr (QuartetTree.eq_of_taxa_eq_of_mem (hrt.trans hrt'.symm) hB₁
    (by rw [hBe₁, he, ← hBe₂]; exact hB₂))
  have hsw : relabelQuartet (Equiv.swap x₁ x₂) r = r' := by
    refine QuartetTree.eq_of_taxa_eq_of_mem ?_ (B := B₂) ?_ hB₂
    · rw [taxa_relabelQuartet, hrt, hrt']
      ext z
      simp only [mem_map_equiv, Equiv.symm_swap]
      by_cases hz1 : z = x₁
      · subst hz1
        simp [hxs₁, hxs₂]
      by_cases hz2 : z = x₂
      · subst hz2
        simp [hxs₁, hxs₂]
      rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
    · have : B₂ = B₁.map (Equiv.swap x₁ x₂).toEmbedding := by
        rw [hBe₁, hBe₂, map_insert, map_singleton]
        simp [Equiv.swap_apply_of_ne_of_ne hxc₁.symm hxc₂.symm]
      rw [this]
      exact mem_image_of_mem _ hB₁
  have hPx : ∀ z, z = a ∨ z = b → P z = P a := by
    rintro z (rfl | rfl)
    · rfl
    · exact hPab.symm
  have hinv : relabelInj (Equiv.swap x₁ x₂) (placeInj q P) = placeInj q P := by
    have hmap : q.map (Equiv.swap x₁ x₂).toEmbedding = q := by
      rw [← hsq]
      ext z
      rw [mem_map_equiv, Equiv.symm_swap]
      by_cases hzx : z = x₁
      · subst hzx
        rw [Equiv.swap_apply_left]
        exact ⟨fun _ => hxs₁, fun _ => hxs₂⟩
      by_cases hzy : z = x₂
      · subst hzy
        rw [Equiv.swap_apply_right]
        exact ⟨fun _ => hxs₂, fun _ => hxs₁⟩
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    rw [relabelInj_placeInj, hmap]
    refine placeInj_congr fun z _ => ?_
    simp only [Function.comp, Equiv.symm_swap]
    by_cases hzx : z = x₁
    · subst hzx
      rw [Equiv.swap_apply_left, hPx _ hx₁, hPx _ hx₂]
    by_cases hzy : z = x₂
    · subst hzy
      rw [Equiv.swap_apply_right, hPx _ hx₁, hPx _ hx₂]
    rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have := cherryMass_relabel (N := N) (θ := θ) (ρ := ρ) (Equiv.swap x₁ x₂) (placeInj q P) r
  rw [hsw, hinv] at this
  exact this.symm

/-- **A `3₂`-cycle with a long edge below its hybrid node is tree-like** (`cl:32-general`, lines 822-825): on a binary
level-1 network, if the set of four taxa `q` has a `3₂`-cycle whose hybrid node has its out-arc of length at least
`log(5/4)`, then the concordance factor of `q` is tree-like, `CF_AB|CD ≥ CF_AC|BD = CF_AD|BC`.

The source prints no proof. The proof here is the argument after (eq:CFdiff), in a form with no formula, `a, b` being
the taxa below the hybrid node `h` and `t ≥ log(5/4)` the length of the arc leaving it.

1. The lineages of `a, b` reach `h` apart with probability at most `x = e^{-t} ≤ 4/5`: two lineages at the bottom of
   the arc coalesce on it with probability `1 - e^{-t}`. Coalesced, they give `ab|cd`.
2. Apart at `h`, they take one parent with probability at least `1/2`, and there the masses are tree-like towards
   `ab|cd`, so that `ab|cd` has mass at least `1/6` (`half_le_cherryMass_two_reticulation`, as in the bound of
   Proposition 9, part 2). The two lineages are exchangeable at `h`, so the alternatives of `ab|cd` have equal masses
   there, and `ab|cd` is at most `1/4` below each.
3. So `CF_AB|CD - CF_AC|BD ≥ (1 - x) - x/4 ≥ 0`, and `CF_AC|BD = CF_AD|BC` is Proposition 9, part 2
   (`proposition9_part2`). -/
theorem three_two_treelike_of_length (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hθ : N.IsMetric θ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {q : Finset X} (hq : #q = 4) {h : V} (hh₂ : 2 ≤ N.graph.indegree h)
    (hcard : (q.filter fun x => N.graph.Reaches h (N.leaf x)).card = 2)
    (hblock : ∀ x ∈ q, ∀ y ∈ q, x ≠ y → ¬ N.graph.Reaches h (N.leaf x) → ¬ N.graph.Reaches h (N.leaf y) →
      ¬ PhyloNetwork.Level1.BlockWalk N h (N.leaf x) (N.leaf y))
    (hlen : ∀ e, N.graph.source e = h → Real.log (5 / 4) ≤ θ.length e) :
    IsT3Null (nmscCF N θ ρ) q := by
  -- the taxa `a, b` below `h`, a cherry of the quartet tree `s₀`
  obtain ⟨a, b, hab, hB⟩ := card_eq_two.1 hcard
  have hne : Nonempty X := ⟨a⟩
  have hmemB : ∀ z, z ∈ ({a, b} : Finset X) ↔ z ∈ q ∧ N.graph.Reaches h (N.leaf z) := fun z => by
    rw [← hB, mem_filter]
  have hsub : ({a, b} : Finset X) ⊆ q := fun z hz => ((hmemB z).1 hz).1
  set s₀ := quartetOfCherry q {a, b} hq hsub (card_pair hab) with hs₀
  have hs₀q : s₀.taxa = q := quartetOfCherry_taxa _ _ _ _ _
  have hA : ({a, b} : Finset X) ∈ s₀.val := by
    rw [hs₀, quartetOfCherry_val]
    simp
  have haq : a ∈ s₀.taxa := s₀.subset_taxa hA (by simp)
  have hbq : b ∈ s₀.taxa := s₀.subset_taxa hA (by simp)
  have hba : N.graph.Reaches h (N.leaf a) := ((hmemB a).1 (by simp)).2
  have hbb : N.graph.Reaches h (N.leaf b) := ((hmemB b).1 (by simp)).2
  have hnotb : ∀ z ∈ s₀.taxa, z ∉ ({a, b} : Finset X) → ¬ N.graph.Reaches h (N.leaf z) := fun z hz hzn hr =>
    hzn ((hmemB z).2 ⟨hs₀q ▸ hz, hr⟩)
  have hbelow : ∀ z ∈ s₀.taxa, z ≠ a → z ≠ b → ¬ N.graph.Reaches h (N.leaf z) := fun z hz hza hzb =>
    hnotb z hz (by simp [hza, hzb])
  -- the arc `eh` leaving `h`, of length `t ≥ log(5/4)`
  obtain ⟨eh, hehs, hehu, hehb⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hh₂
  have hleaf : ∀ z, N.leaf z ≠ h := by
    rintro z rfl
    rw [hN.leaf_indegree] at hh₂
    omega
  have hra : N.graph.Reaches (N.graph.target eh) (N.leaf a) := reaches_target_of_unique_out hehu hba (hleaf a)
  have hrb : N.graph.Reaches (N.graph.target eh) (N.leaf b) := reaches_target_of_unique_out hehu hbb (hleaf b)
  -- Proposition 9, part 2: the alternatives of `s₀` have equal concordance factors
  have hcut₀ : InducedCutSplit N s₀ := by
    refine ⟨{a, b}, hA, eh, ⟨a, by rw [hs₀q]; exact hsub (by simp), hra⟩,
      {u | N.graph.Reaches (N.graph.target eh) u}, fun f _ => isBridge_crosses_iff hN hehb f, fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq, mem_coe]
    constructor
    · intro hr
      exact (hmemB x).2 ⟨mem_coe.1 (by rw [hs₀q] at hx; exact hx), hehs ▸ (reaches_of_arc N eh).trans hr⟩
    · intro hx'
      exact reaches_target_of_unique_out hehu ((hmemB x).1 hx').2 (hleaf x)
  obtain ⟨s, hsm, hscut, -, -, halt, -⟩ := proposition9_part2 hN hBin hLevel hθ hρ hq ⟨h, hh₂, hcard, hblock⟩
  have hss : s = s₀ := PhyloNetwork.inducedCutSplit_unique hN hscut hcut₀ ((mem_treesOn.1 hsm).trans hs₀q.symm)
  rw [hss] at halt
  -- uncoalesced at `h`: the mass of `s₀` is at least `1/6` (Proposition 9, part 2), and its alternatives have equal
  -- masses, `a` and `b` being exchangeable there, so `s₀` is at most `1/4` below each
  set P₁ := movePair N.leaf a b h with hP₁
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  have hhr : h ≠ N.root := RootedNetwork.ne_root_of_two_le_indegree hN hh₂
  have hblock' : ∀ x ∈ s₀.taxa, ∀ y ∈ s₀.taxa, x ≠ y → x ∉ ({a, b} : Finset X) → y ∉ ({a, b} : Finset X) →
      ¬ BlockWalk N h (N.leaf x) (N.leaf y) := fun x hx y hy hxy hxA hyA =>
    hblock x (hs₀q ▸ hx) y (hs₀q ▸ hy) hxy (hnotb x hx hxA) (hnotb y hy hyA)
  have hmove : ∀ {k : E}, N.graph.blobSetoid h (N.graph.source k) → ¬ N.graph.Reaches h (N.graph.source k) →
      1 / 3 ≤ cherryMass N θ ρ (placeInj s₀.taxa (movePair P₁ a b (N.graph.source k))) s₀ := by
    intro k hks hkn
    rw [hP₁, movePair_movePair]
    exact third_le_cherryMass_of_isTL hN hθ hρ (isTL_of_colocated hN hLevel hθ hρ hab hA C hh₂ hbelow hblock' hks hkn)
  have hP₁o : ∀ z, z ≠ a → z ≠ b → P₁ z = N.leaf z := fun z h₁ h₂ => ite_eq_right (by tauto)
  have hP₁a : P₁ a = h := ite_eq_left (Or.inl rfl)
  have hP₁b : P₁ b = h := ite_eq_left (Or.inr rfl)
  have hat : 1 / 3 / 2 ≤ cherryMass N θ ρ (placeInj s₀.taxa P₁) s₀ :=
    half_le_cherryMass_two_reticulation hN hθ hρ haq hbq hab hA hhr hP₁a hP₁b
      (fun z hz hza hzb => by rw [hP₁o z hza hzb]; exact hbelow z hz hza hzb) C.target₁ C.target₂ C.ne C.arcs
      (by norm_num) (by norm_num) (hmove (C.source₁_sameBlob hN) (C.not_reaches_of_target₁ hN))
      (hmove (C.swap.source₁_sameBlob hN) (C.swap.not_reaches_of_target₁ hN))
  obtain ⟨r₁, r₂, hne₂, ha⟩ := QuartetTests.QuartetTree.exists_alternatives s₀
  have hr₁ : r₁ ∈ s₀.alternatives := by rw [ha]; simp
  have hr₂ : r₂ ∈ s₀.alternatives := by rw [ha]; simp
  have hT : treesOn s₀.taxa = {s₀, r₁, r₂} := by
    ext r
    simp only [mem_treesOn, mem_insert, mem_singleton]
    constructor
    · intro hr
      by_cases hrs : r = s₀
      · exact Or.inl hrs
      · have : r ∈ s₀.alternatives := QuartetTree.mem_alternatives.2 ⟨hr, hrs⟩
        rw [ha] at this
        simpa using Or.inr (by simpa using this)
    · rintro (rfl | rfl | rfl)
      · rfl
      · exact (QuartetTree.mem_alternatives.1 hr₁).1
      · exact (QuartetTree.mem_alternatives.1 hr₂).1
  have hsr₁ : s₀ ≠ r₁ := (QuartetTree.mem_alternatives.1 hr₁).2.symm
  have hsr₂ : s₀ ≠ r₂ := (QuartetTree.mem_alternatives.1 hr₂).2.symm
  have hsum := sum_cherryMass (θ := θ) (ρ := ρ) hN hθ hρ (validInj_placeInj s₀.taxa P₁) s₀.card_taxa
    lineages_placeInj_iff
  rw [hT, sum_insert (by simp [hsr₁, hsr₂]), sum_pair hne₂] at hsum
  have hex := P10.cherryMass_alternatives_eq_of_colocated (N := N) (θ := θ) (ρ := ρ) (hP₁a.trans hP₁b.symm) rfl hA
    hr₁ hr₂
  have hDh : ∀ r ∈ s₀.alternatives, -(1 / 4) ≤ cherryMass N θ ρ (placeInj s₀.taxa P₁) s₀ -
      cherryMass N θ ρ (placeInj s₀.taxa P₁) r := by
    intro r hr
    rw [ha] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> linarith
  -- coalescence on `eh`: `CF_s₀ - CF_r ≥ (1 - x) - x/4 ≥ 0` with `x = e^{-t} ≤ 4/5`
  have hx : Real.exp (-θ.length eh) ≤ 4 / 5 := by
    rw [show (4 / 5 : ℝ) = Real.exp (-Real.log (5 / 4)) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.2 (by linarith [hlen eh hehs])
  have hoth : ∀ z ∈ s₀.taxa, z ≠ a → z ≠ b → ¬ N.graph.Reaches (N.graph.target eh) (N.leaf z) :=
    fun z hz hza hzb hr => hbelow z hz hza hzb (hehs ▸ (reaches_of_arc N eh).trans hr)
  refine ⟨s₀, mem_treesOn.2 hs₀q, fun r hr => ?_, halt⟩
  have hge := P10.le_sub_cherryMass_pair (θ := θ) (ρ := ρ) hN hθ hρ haq hbq hab hA hr
    (fun f hf => P10.eq_of_target_eq_of_isBridge hN hehb hf) hra hrb
    (not_avoidingReach_of_isBridge hN hehb hra) (not_avoidingReach_of_isBridge hN hehb hrb) hoth
    (c := -(1 / 4)) (by norm_num) (by rw [hehs]; exact hDh r hr)
  rw [placeInj_leaf, ← (QuartetTree.mem_alternatives.1 hr).1, ← nmscCF_eq_cherryMass hN hθ hρ r,
    (QuartetTree.mem_alternatives.1 hr).1, ← nmscCF_eq_cherryMass hN hθ hρ s₀] at hge
  nlinarith [Real.exp_pos (-θ.length eh)]

/-- **Proposition 10** (`prop:nobad32`): "Suppose `N⁺` is a level-1 network on `n` taxa and that for each `m_k`-cycle with
`m ≥ 3` and `k ≥ 2` the branch descending from the hybrid node has length `t ≥ log(5/4)`. Then under the NMSC model all
CFs for induced quartet networks `𝒬` on `N⁻` are tree-like, except when `𝒬` has a 4-cycle" (lines 828-833). On a binary
level-1 network, at any `0 ≤ ρ ≤ 1`: an `m_k`-cycle of `N⁺` has `m` arcs and `k` taxa below its hybrid node, and a set of
four taxa has a tree-like concordance factor (Definition 8) exactly when its quartet network has no `4₁`-cycle. The
paper's proof: "Choose taxa so that the `3₂`-cycle in `N⁻_abcd` and its parameters are named as in Figure 5. Then
`t₁ ≥ t` since the edge of length `t₁` in `N⁻_abcd` is made by (possibly) conjoining several edges in `N⁺`, including the
one of length `t`. The argument following equation (eq:CFdiff) now applies" (lines 840-845).

The proof. With a `3₂`-cycle (`Quartet.hasThreeTwoCycle_iff`), its hybrid node has the two taxa of `q` below it, and
its cycle has at least three arcs, since the other two taxa of `q` attach to it at two distinct vertices other than the
hybrid node; so the hypothesis gives the length, and `three_two_treelike_of_length` applies. With no `4₁`-cycle and no
`3₂`-cycle, Proposition 9, part 1 (`nmscCF_lt_of_no_three_two`) gives a tree-like concordance factor, and with a
`4₁`-cycle Proposition 9, part 3 gives one that is not tree-like.

Departure from the paper: the paper applies the argument after (eq:CFdiff) to the induced quartet network `N⁻_abcd`.
That route rests on three facts the formalization does not have: that `CF_abcd` depends only on the metric quartet
network `Q_abcd`, which the paper cites from its references (lines 631-633); the formula of Figure 5 for that quartet
network, also cited (lines 769-787), which the formalization derives for the network of Figure 5 alone, at `ρ = 0`
(`ThreeTwo.nmscCF_N₃_abcd`); and its extension to quartet networks that also have `2₁`-, `2₂`- or `3₁`-cycles, which the
paper asserts "without difficulty" (lines 822-825) and does not prove. The proof here runs the argument after
(eq:CFdiff) on `N⁺` itself, from the definition of the concordance factor `nmscCF` (`three_two_treelike_of_length`),
with the arc leaving the hybrid node in place of the edge of length `t₁` of `N⁻_abcd`; the comparison `t₁ ≥ t` is then
not needed. -/
theorem proposition10 (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hθ : N.IsMetric θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hlen : ∀ h : V, 2 ≤ N.graph.indegree h → 3 ≤ (N.graph.blobArcs h).ncard →
      2 ≤ (univ.filter fun x => N.graph.Reaches h (N.leaf x)).card →
      ∀ e, N.graph.source e = h → Real.log (5 / 4) ≤ θ.length e)
    {q : Finset X} (hq : #q = 4) :
    IsT3Null (nmscCF N θ ρ) q ↔ ¬ Quartet.HasCycleType N q 4 1 := by
  have hne : Nonempty X := by
    obtain ⟨x, -⟩ : q.Nonempty := card_pos.1 (by omega)
    exact ⟨x⟩
  have hP9 := proposition9 hN hBin hLevel hθ hρ
  constructor
  · -- a `4₁`-cycle: Proposition 9, part 3
    intro hnull h41
    have hnt := (Quartet.hasCycleType_four_one_iff hN hBin hLevel hq).1 h41
    obtain ⟨s, hs, hng, -⟩ := hP9.cycle_exists q hq hnt
    have hst := mem_treesOn.1 hs
    have hmin := hP9.cycle_min s (by rwa [hst]) hng
    have := Quartet.not_isT3Null_of_isStrictMin hmin
    rw [hst] at this
    exact this hnull
  · intro h41
    have ht : IsTreelike N q := by
      by_contra hnt
      exact h41 ((Quartet.hasCycleType_four_one_iff hN hBin hLevel hq).2 hnt)
    by_cases h3 : HasThreeTwoCycle N q
    · -- a `3₂`-cycle: its cycle in `N⁺` has `m ≥ 3` arcs and `k ≥ 2` taxa below its hybrid node
      obtain ⟨h, hh₂, hcard, hblock⟩ := h3
      refine three_two_treelike_of_length hN hBin hLevel hθ hρ hq hh₂ hcard hblock (hlen h hh₂ ?_ ?_)
      · obtain ⟨c, d, hcd, hcq, hdq, hc, hd⟩ : ∃ c d, c ≠ d ∧ c ∈ q ∧ d ∈ q ∧ ¬ N.graph.Reaches h (N.leaf c) ∧
            ¬ N.graph.Reaches h (N.leaf d) := by
          have hc2 : (q.filter fun x => ¬ N.graph.Reaches h (N.leaf x)).card = 2 := by
            have := card_filter_add_card_filter_not (s := q) fun x => N.graph.Reaches h (N.leaf x)
            omega
          obtain ⟨c, d, hcd, hE⟩ := card_eq_two.1 hc2
          have hc : c ∈ q.filter fun x => ¬ N.graph.Reaches h (N.leaf x) := by rw [hE]; simp
          have hd : d ∈ q.filter fun x => ¬ N.graph.Reaches h (N.leaf x) := by rw [hE]; simp
          exact ⟨c, d, hcd, (mem_filter.1 hc).1, (mem_filter.1 hd).1, (mem_filter.1 hc).2, (mem_filter.1 hd).2⟩
        have hx : ∀ x, ¬ N.graph.blobSetoid h (N.leaf x) := PhyloNetwork.Level1.leaf_not_sameBlob hN .refl hh₂
        obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
        obtain ⟨b₁, hb₁⟩ := exists_isAttachment hN (hx c)
        obtain ⟨b₂, hb₂⟩ := exists_isAttachment hN (hx d)
        refine P10.three_le_ncard_blobArcs hN hBin hLevel hh₂ hb₁.1 hb₂.1
          (Quartet.IsAttachment.ne_of_not_below hN hBin hLevel hh₂ hb₁ hc)
          (Quartet.IsAttachment.ne_of_not_below hN hBin hLevel hh₂ hb₂ hd) ?_
        rintro rfl
        exact hblock c hcq d hdq hcd hc hd (IsAttachment.blockWalk_of_eq hN hBin hLevel hh₂ C hb₁ hb₂)
      · rw [← hcard]
        exact card_le_card (filter_subset_filter _ (subset_univ q))
    · -- no `3₂`-cycle: Proposition 9, part 1
      obtain ⟨s, hs, hcut⟩ := ht
      have hst := mem_treesOn.1 hs
      exact ⟨s, hs, fun r hr => (nmscCF_lt_of_no_three_two hN hBin hLevel hθ hρ hcut (by rwa [hst]) hr).le,
        NMSC.cut_alternatives hN hθ hρ s hcut⟩

end Nanuq
