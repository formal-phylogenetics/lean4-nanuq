module

public import Nanuq.SplitsGraphs.PlaneSplitsGraph
public import Nanuq.External.DressHuson2004.Correctness
public import Nanuq.SplitsGraphs.Lemma28.Frontier

/-!
# The splits graph of the Circular Network Algorithm: Lemma 28

* `isCircularFor_iff`: the circular orderings of Dress and Huson are those of Definition 11.
* `isOuterLabelledPlanarSplitsGraph_of_isOuterLabeled`: an outer-labeled plane splits graph of Dress and Huson is an
  outer-labelled planar splits graph of the paper, which does not ask the labelled vertices to have degree one.
* `lemma28`: **Lemma 28** (`lem:goodsplitgraph`): the Circular Network Algorithm produces an outer-labelled planar
  splits graph with properties (1)-(3).

The algorithm is `External.DressHuson2004.run`, on an ordering `σ` of the taxa that is circular for `S` (Definition 11)
and an order of processing of the nontrivial splits (`External.DressHuson2004.IsProcessingOrder`), its open choices; its
output is read as a plane graph by `External.DressHuson2004.IsDrawing`. The source's splits are those of Huson, Rupp and
Scornavacca, and the paper's are read as them through `splitToHRS`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq

open External.HusonRuppScornavacca2010 (IsSplitNetwork)
open External.DressHuson2004 (IsTrivialSplit IsCircularFor IsProcessingOrder IsDrawing run
  IsOuterLabeledPlaneSplitsGraph)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The circular orderings of Dress and Huson are those of Definition 11**: a side of each split is an interval
avoiding the last taxon exactly when the side avoiding the first taxon is an interval. -/
theorem isCircularFor_iff {σ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)} :
    IsCircularFor σ (splitToHRS '' S) ↔ IsCircularOrdering σ S := by
  -- a split `{A, Aᶜ}` holds an interval `[p, q]` with `1 ≤ p ≤ q < n` iff it holds one with `q + 1 < n`: the
  -- complement of `[p, n - 1]` is `[0, p - 1]`, that of `[0, q]` is `[q + 1, n - 1]`, the other intervals serve both
  have hcompl : ∀ (s : Split X) (A : Finset X), A ∈ s.val → Aᶜ ∈ s.val := by
    intro s A hA
    obtain ⟨B, -, -, hs⟩ := s.property
    rw [hs] at hA ⊢
    rcases Finset.mem_insert.1 hA with rfl | h
    · simp
    · rw [Finset.mem_singleton.1 h, compl_compl]
      simp
  have hint : ∀ p q : ℕ, (univ.filter fun x => p ≤ External.DressHuson2004.pos σ x ∧
      External.DressHuson2004.pos σ x ≤ q) = orderInterval σ p q := fun _ _ => rfl
  have hc : ∀ p q r : ℕ, q + 1 = Fintype.card X → r + 1 = p →
      (orderInterval σ p q)ᶜ = orderInterval σ 0 r := by
    intro p q r hq hr
    ext x
    have := (σ.symm x).isLt
    simp only [orderInterval, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  constructor
  · intro h s hs
    obtain ⟨p, q, hp, hpq, hq, hmem⟩ := h _ ⟨s, hs, rfl⟩
    rw [hint, splitToHRS_val] at hmem
    by_cases hq' : q + 1 < Fintype.card X
    · exact ⟨p, q, hpq, hq', hmem⟩
    · refine ⟨0, p - 1, Nat.zero_le _, by omega, ?_⟩
      rw [← hc p q (p - 1) (by omega) (by omega)]
      exact hcompl s _ hmem
  · rintro h _ ⟨s, hs, rfl⟩
    obtain ⟨p, q, hpq, hq, hmem⟩ := h s hs
    rw [External.DressHuson2004.IsIntervalRealizable, splitToHRS_val]
    simp only [hint]
    by_cases hp : 1 ≤ p
    · exact ⟨p, q, hp, hpq, by omega, hmem⟩
    · refine ⟨q + 1, Fintype.card X - 1, by omega, by omega, by omega, ?_⟩
      have := hc (q + 1) (Fintype.card X - 1) q (by omega) rfl
      obtain rfl : p = 0 := by omega
      rw [← compl_compl (orderInterval σ (q + 1) _), this]
      exact hcompl s _ hmem

/-- An outer-labeled plane splits graph in the sense of Dress and Huson ("all labeled vertices of `G` are of degree one
and contained in the frontier of `G`") is outer-labelled in the paper's sense ("the labelled vertices are in the
frontier"). -/
theorem isOuterLabelledPlanarSplitsGraph_of_isOuterLabeled {W : Type*} [Finite W] {S : Set (Split X)}
    {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}
    (h : IsOuterLabeledPlaneSplitsGraph (splitToHRS '' S) G (splitToHRS ∘ σ) lab D) :
    IsOuterLabelledPlanarSplitsGraph S G σ lab D :=
  ⟨h.splitNetwork, h.frontier⟩

/-- **Lemma 28** (`lem:goodsplitgraph`): "Let `S = S_c ⊔ S_i` be a circular split system, with `S_c` the subset of
splits compatible with all others in `S`, and `S_i` those incompatible with at least one other. Then the Circular
Network Algorithm of [Dress2004] produces an outer-labelled planar splits graph `N_S` such that" properties (1)-(3) hold
(`HasFrontierProperties`), lines 1340-1353.

The algorithm runs on an ordering `σ` circular for `S` (Definition 11) and any order of processing allowed by Dress and
Huson, the splits read as theirs (`splitToHRS`); it produces a drawing, and every drawing of its output has the
properties. Its output represents `S` with the trivial splits (`External.DressHuson2004.outputSplits`).

Correction of the statement: the hypothesis `hO`, the trivial splits are in `S`. The printed statement is false
without it: for `S = {ab|cd}` on `X = {a, b, c, d}` the output is a tree whose edges at the leaves are coloured by the
trivial splits, which are not in `S`, so it is not a splits graph on `S`. The hypothesis is the proof's "We may assume
the trivial splits are in the system" (line 1358). The hypothesis `h3`, `3 ≤ |X|`: the algorithm starts from a star on
the taxa, which is a splits graph only on three taxa or more (on two, its two edges carry the one split).

The proof (lines 1354-1375) follows the algorithm: the star has the properties; adding a split `s` incompatible with
some earlier splits duplicates the path of Algorithm 2 along the frontier and joins the copy by a ladder of edges of the
colour `s`, which "makes the frontier grow by 2 edges colored by `s`, and ensures that any splits incompatible with `s`
previously coloring only one frontier edge in `G_i`, now color two frontier edges in `G_{i+1}`"; a split compatible with
all the others is added as "a single new edge", in no blob. -/
theorem lemma28 {σ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)} (hσ : IsCircularOrdering σ S)
    (hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S) (h3 : 3 ≤ Fintype.card X) {L : List (Split X)}
    (hL : IsProcessingOrder σ (splitToHRS '' S) (L.map splitToHRS)) :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Split X) (lab : X → Fin n) (D : G.PlaneDrawing),
        IsDrawing (run σ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Split X) (lab : X → Fin n) (D : G.PlaneDrawing),
        IsDrawing (run σ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D →
          IsOuterLabelledPlanarSplitsGraph S G col lab D ∧ HasFrontierProperties S G col D := by
  have hσ' := isCircularFor_iff.2 hσ
  have hout : External.DressHuson2004.outputSplits (splitToHRS '' S) = splitToHRS '' S := by
    refine Set.union_eq_left.2 fun t ht => ⟨splitToHRS.symm t, hO _ ?_, splitToHRS.apply_symm_apply t⟩
    rw [splitToHRS.apply_symm_apply]
    exact ht
  refine ⟨?_, fun n G col lab D hD => ⟨?_, L28.hasFrontierProperties hσ' hO h3 hL hD⟩⟩
  · obtain ⟨n, G, col, lab, D, hD⟩ := External.DressHuson2004.exists_isDrawing h3 hσ' hL
    refine ⟨n, G, splitToHRS.symm ∘ col, lab, D, ?_⟩
    rwa [← Function.comp_assoc, splitToHRS.self_comp_symm, Function.id_comp]
  · apply isOuterLabelledPlanarSplitsGraph_of_isOuterLabeled
    rw [← hout]
    exact External.DressHuson2004.isOuterLabeledPlaneSplitsGraph_of_isDrawing h3 hσ' hL hD

end Nanuq
