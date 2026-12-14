module

public import Nanuq.External.DressHuson2004.Algorithm

/-!
# The order of processing of Algorithm 4

"Order the set `Σ^I` by increasing size of the split part containing `x₁`": the nontrivial splits of a set, finite as
the splits of `X` are, sorted by the size of `homeSide` (`List.insertionSort`, whose result is sorted for a total and
transitive relation, `List.pairwise_insertionSort`, and a permutation of its input, `List.perm_insertionSort`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **An order of processing exists**: the nontrivial splits of `S`, sorted by the size of their side containing
`x₁`. -/
theorem exists_isProcessingOrder (σ : Fin (Fintype.card X) ≃ X) (S : Set (Split X)) :
    ∃ L, IsProcessingOrder σ S L := by
  let r : Split X → Split X → Prop := fun s t => (homeSide σ s).card ≤ (homeSide σ t).card
  have : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans (Split X) r := ⟨fun _ _ _ => le_trans⟩
  let F : Finset (Split X) := univ.filter fun s => s ∈ S ∧ ¬ IsTrivialSplit s
  have hp := List.perm_insertionSort r F.toList
  refine ⟨F.toList.insertionSort r, hp.nodup_iff.2 F.nodup_toList, fun s => ?_, List.pairwise_insertionSort r _⟩
  rw [hp.mem_iff, mem_toList, mem_filter]
  simp

end External.DressHuson2004.CNA
