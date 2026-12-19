module

public import Nanuq.SplitSystems.Splits
public import Nanuq.External.Gambette2012.Theorem2

/-!
# The splits and circular split systems of Gambette et al. are NANUQ's

Theorem 15 (`thm:gambette`, lines 991-995) is Theorem 2 of Gambette, Berry, Paul 2012
(`External.Gambette2012.theorem2`), stated in the source's terms.

* `splitToGambette`: the splits of `X` (line 901) are the source's splits, both being the unordered pairs `{A, Aᶜ}` of
  two nonempty complementary sets.
* `isCircularG_iff`: the source's circular split systems are those of Definition 11.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The splits of `X` (line 901) are the splits of Gambette et al.: both are the root library's `Phylogenetics.Split`,
the unordered pairs `{A, Aᶜ}` of two nonempty complementary sets of taxa. -/
def splitToGambette : Split X ≃ External.Gambette2012.Split X where
  toFun s := ⟨s.1, s.2⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A split and the source's split it is have the same sides. -/
@[simp]
theorem splitToGambette_val (s : Split X) : (splitToGambette s).val = s.val := rfl

/-- **The source's circular split systems are NANUQ's** (Definition 11): a side that is an interval may be taken to avoid
the last element, by passing to the complement. -/
theorem isCircularG_iff (S : Set (Split X)) :
    External.Gambette2012.IsCircularG (splitToGambette '' S) ↔ IsCircular S := by
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun s hs => ?_⟩
    obtain ⟨A, hA, p, q, hpq, hq, rfl⟩ := h _ ⟨s, hs, rfl⟩
    rw [splitToGambette_val] at hA
    by_cases hq' : q + 1 < Fintype.card X
    · exact ⟨p, q, hpq, hq', hA⟩
    -- the interval ends at the last element: its complement is an interval avoiding it
    obtain ⟨hAc, -, hne⟩ := External.Gambette2012.compl_mem_split (s := splitToGambette s) hA
    have hp : 0 < p := by
      obtain ⟨x, hx⟩ := hne
      simp only [External.Gambette2012.orderInterval, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and, not_and, not_le] at hx
      have := (σ.symm x).isLt
      by_contra hp0
      have := hx (by omega)
      omega
    rw [splitToGambette_val] at hAc
    refine ⟨0, p - 1, Nat.zero_le _, by omega, ?_⟩
    convert hAc using 1
    ext x
    simp only [orderInterval, External.Gambette2012.orderInterval, Finset.mem_compl, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_le]
    have := (σ.symm x).isLt
    omega
  · rintro ⟨σ, h⟩
    refine ⟨σ, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨p, q, hpq, hq, hmem⟩ := h s hs
    exact ⟨_, hmem, p, q, hpq, by omega, rfl⟩

end Nanuq
