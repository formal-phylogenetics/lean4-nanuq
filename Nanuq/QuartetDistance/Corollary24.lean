module

public import Nanuq.QuartetDistance.Theorem23
public import Nanuq.SplitSystems.Circular

/-!
# The network quartet distance is circular: Corollary 24

"Furthermore, since by Corollary 16 the underlying quartet weighted split system is circular, we have the following"
(lines 1169-1175).

* `isCircularWeighted_omegaMinus` (`cl:supp-omega`): "by Corollary 16, the quartet weight function `ω_{N⁻}` is a weighted
  circular split system for `N⁻`" (lines 1063-1064).
* `corollary24`: **Corollary 24**, except on two taxa: there `d_{Q,N⁻}` is `0`, which no weighting with support `𝒮(N⁻)`,
  a single split, gives (`not_corollary24_of_card_eq_two`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}

/-- The support of `ω_{N⁻}` is part of `𝒮(N⁻)`: `w_T` is `0` off the splits of `T`. -/
private theorem splitSupport_omegaMinus_subset : splitSupport (omegaMinus N) ⊆ minusSplits N := by
  intro s hs
  have hs' : ∑ T ∈ grove N, treeQuartetWeight T s ≠ 0 := (mem_filter.1 hs).2
  obtain ⟨T, hT, hne⟩ := exists_ne_zero_of_sum_ne_zero hs'
  refine mem_biUnion.2 ⟨T, hT, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  by_contra hno
  exact hne (by rw [treeQuartetWeight, ite_eq_right hno])

/-- **`ω_{N⁻}` is circular** (`cl:supp-omega`, lines 1063-1064): its support is part of `𝒮(N⁻)`, circular by Corollary 16. -/
theorem isCircularWeighted_omegaMinus (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) :
    IsCircularWeighted (omegaMinus N) := by
  obtain ⟨σ, hσ⟩ := corollary16 hN hBin hLevel
  exact ⟨σ, fun s hs => hσ s (mem_coe.2 (splitSupport_omegaMinus_subset (mem_coe.1 hs)))⟩

/-- **Corollary 24** (`cor:DQcirc`): "Let `N⁻` be an unrooted level-1 network. Then the distance `d_{Q,N⁻}` arises from a
weighted circular split system, with support `𝒮(N⁻)`" (lines 1171-1175), except on two taxa: by Theorem 23,
`d_{Q,N⁻} = d_ω` for `ω = 2^{-k} ω_{N⁻}`, whose support is that of `ω_{N⁻}`, which is `𝒮(N⁻)` and circular by
Corollary 16. -/
theorem corollary24 (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : Fintype.card X ≠ 2) :
    ∃ ω : Split X → ℝ, IsMinusWeighting N ω ∧ IsCircularWeighted ω ∧ Quartet.sourceDistance hN = splitDist ω := by
  set k := (bigCycles N).card
  have hk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsupp : splitSupport (fun s => 1 / 2 ^ k * omegaMinus N s) = splitSupport (omegaMinus N) := by
    ext s
    simp only [splitSupport, mem_filter, mem_univ, true_and, ne_eq, mul_eq_zero, one_div, inv_eq_zero, hk,
      false_or]
  refine ⟨fun s => 1 / 2 ^ k * omegaMinus N s, ⟨fun s => ?_, ?_⟩, ?_, ?_⟩
  · exact mul_nonneg (by positivity) ((isMinusWeighting_omegaMinus hN hBin hLevel hX).1 s)
  · rw [hsupp, splitSupport_omegaMinus hN hBin hLevel hX]
  · unfold IsCircularWeighted
    rw [hsupp]
    exact isCircularWeighted_omegaMinus hN hBin hLevel
  · funext x y
    have h23 := theorem23 hN hBin hLevel x y
    unfold splitDist at h23 ⊢
    rw [← mul_sum, h23]
    field_simp
    rfl

/-- On two taxa Corollary 24 fails: `d_{Q,N⁻}` is `0`, and `𝒮(N⁻)` is the one split of the two taxa, which a weighting
with that support gives a positive distance. -/
theorem not_corollary24_of_card_eq_two (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : Fintype.card X = 2) :
    ¬ ∃ ω : Split X → ℝ, IsMinusWeighting N ω ∧ Quartet.sourceDistance hN = splitDist ω := by
  rintro ⟨ω, ⟨hω, hsupp⟩, hd⟩
  obtain ⟨a, b, hab, huniv⟩ := card_eq_two.1 (show (univ : Finset X).card = 2 from hX)
  have hb : b ∈ ({a} : Finset X)ᶜ := by simp [Ne.symm hab]
  -- the split `{a}|{b}`
  let s : Split X := ⟨{{a}, {a}ᶜ}, {a}, singleton_nonempty a, ⟨b, hb⟩, rfl⟩
  -- it is a split of the tree of every parent choice
  obtain ⟨c⟩ := nonempty_parentChoice hN
  have : Nonempty X := ⟨a⟩
  have hs : s ∈ minusSplits N := by
    refine mem_biUnion.2 ⟨N.displayedSides c, mem_image_of_mem _ (mem_univ c), mem_filter.2 ⟨mem_univ _, {a},
      by simp [s], ?_⟩⟩
    refine mem_unroot.2 (Or.inl ⟨(isHierarchy_displayedClusters hN c).2.1 a, fun h => ?_⟩)
    have : b ∈ ({a} : Finset X) := h ▸ mem_univ b
    exact hab (mem_singleton.1 this).symm
  have hpos : 0 < ω s := by
    rw [← hsupp] at hs
    exact lt_of_le_of_ne (hω s) (Ne.symm (mem_filter.1 hs).2)
  have hsep : s.Separates a b := ⟨{a}, by simp [s], mem_singleton_self a, by simp [Ne.symm hab]⟩
  have hdist : 0 < splitDist ω a b :=
    sum_pos' (fun t _ => hω t) ⟨s, mem_filter.2 ⟨mem_univ _, hsep⟩, hpos⟩
  -- `d_{Q,N⁻}` is `0`: there is no set of four taxa
  have hzero : Quartet.sourceDistance hN a b = 0 := by
    have hempty : univ.filter (fun q : Finset X => q.card = 4 ∧ a ∈ q ∧ b ∈ q) = ∅ :=
      filter_eq_empty_iff.2 fun q _ hq => by
        have := card_le_univ q
        omega
    rw [Quartet.sourceDistance, ite_eq_right hab, hempty, sum_empty, hX]
    norm_num
  rw [hd] at hzero
  linarith

end Nanuq
