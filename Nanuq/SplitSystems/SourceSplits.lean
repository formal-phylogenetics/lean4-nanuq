module

public import Nanuq.SplitSystems.Splits
public import Nanuq.External.BandeltDress1992.Splits

/-!
# The splits of the paper are those of the sources

The splits of the paper (lines 899-900) are those of Bandelt, Dress 1992, which Bryant, Moulton, Spillner 2007 use: the
unordered pairs `{A, Aᶜ}` of two nonempty complementary sets of taxa. Corollary 35 reads the uniqueness of Bandelt and
Dress through this identification, and Step 4 the theorem of Bryant, Moulton and Spillner.

* `splitToSource`: the identification of the splits.
* `splitDist_comp_splitToSource`: the distance `d_ω` of a weighted split system is that of the sources.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The splits of the paper, `Split`, are those of Bandelt, Dress 1992 and Bryant, Moulton, Spillner 2007: the root
library's `Phylogenetics.Split`, the unordered pairs `{A, Aᶜ}` of nonempty complementary sets. -/
def splitToSource : Split X ≃ External.BandeltDress1992.Split X where
  toFun s := ⟨s.val, s.property⟩
  invFun s := ⟨s.val, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The distance `d_ω` of the paper is that of the sources: a split separates `x` and `y` exactly when its split metric
`δ_S(x, y)` is `1`. -/
theorem splitDist_comp_splitToSource (ω : External.BandeltDress1992.Split X → ℝ) :
    splitDist (ω ∘ splitToSource) = External.BandeltDress1992.splitDist ω := by
  funext x y
  unfold splitDist External.BandeltDress1992.splitDist External.BandeltDress1992.splitMetric
  rw [sum_filter]
  exact Fintype.sum_equiv splitToSource _ _ fun s => by
    simp only [Function.comp_apply, mul_ite, mul_one, mul_zero]
    exact if_congr Iff.rfl rfl rfl

end Nanuq
