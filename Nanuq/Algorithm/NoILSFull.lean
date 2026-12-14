module

public import Nanuq.Algorithm.Theorem36Full
public import Nanuq.Algorithm.NoILS

/-!
# NANUQ without incomplete lineage sorting, through Steps 4 and 5

The remark after Theorem 36 (`cl:no-ils`, lines 2057-2066): "NANUQ remains statistically consistent even in the absence
of incomplete lineage sorting". `theorem36_noILS` (`Nanuq/Algorithm/NoILS.lean`) gives the classes of the sets of four
taxa and the distance of Step 3 under the pure hybridization model; `theorem36_full_noILS` carries it through Steps 4
and 5 as `theorem36_full` does under the network multispecies coalescent: with probability tending to one, Step 4
returns `2^{-k} ω_{N⁻}` and only it (`step4_networkDistance`), on which Step 5 has an output (`exists_step5`), and every
output of Step 5 is a frontier-minimal splits graph for `𝒮(N⁻)` whose frontier is the graph of Theorem 34
(`step5_output`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC Finset Filter Topology
open PhyloNetwork PhyloNetwork.Level1
open External.BryantMoulton2004 (ReductionCoeffs)
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X} {θ : MetricData E}

/-- **Consistency without ILS, the whole algorithm** (`cl:no-ils`): the conclusion of `theorem36_full` for gene trees
from the pure hybridization model (`hybridDist`), on a binary level-1 metric phylogenetic network on at least three taxa,
with no condition on `3₂`-cycles or on the centroid. The argument is the formalization's (the source gives none): the
classes and the distance of Step 3 are correct with probability tending to one (`theorem36_noILS`), and on that event
Steps 4 and 5 return what they return on the network quartet distance (`step4_networkDistance`, `step4_output`,
`exists_step5`, `step5_output`). -/
theorem theorem36_full_noILS [Nonempty X] (hX : 3 ≤ Fintype.card X) (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hθ : N.IsMetric θ) :
    ∃ α : ℕ → ℝ, (∀ m, 0 < α m) ∧ (∀ m, 1 ≤ m → α m < 1) ∧ Tendsto α atTop (𝓝 0) ∧
      ∀ β : ℝ, 0 < β → β < 1 → ∀ mlT mlC : (QuartetTree X → ℝ) → Finset X → QuartetTree X,
        IsMaxCountSelection mlT → IsMinCountSelection mlC →
        ∀ (c : ReductionCoeffs) (W : (X → X → ℝ) → X → X → ℝ), (∀ d x y, x ≠ y → 0 < W d x y) →
        Tendsto (fun m => iidProb (hybridDist N θ) m fun ω =>
          (step4 c W (nanuqDistance (classify mlT mlC (α m) β (quartetCount unroot ω)))).Nonempty ∧
          ∀ w ∈ step4 c W (nanuqDistance (classify mlT mlC (α m) β (quartetCount unroot ω))),
            (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Split X) (lab : X → Fin n)
              (D : G.PlaneDrawing), IsStep5Output w G col lab D) ∧
            ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Split X) (lab : X → Fin n)
              (D : G.PlaneDrawing), IsStep5Output w G col lab D →
                IsFrontierMinimal (minusSplits N : Set (Split X)) G col lab D ∧
                  ∃ φ : (D.boundary D.outerFace).coe ≃g dartGraph hN (by omega : 2 ≤ Fintype.card X),
                    ∀ x (hx : lab x ∈ (D.boundary D.outerFace).verts), φ ⟨lab x, hx⟩ = dartLeaf hN _ x)
          atTop (𝓝 1) := by
  obtain ⟨α, hαpos, hαlt, hα₀, h⟩ := theorem36_noILS hN hBin hLevel hθ
  refine ⟨α, hαpos, hαlt, hα₀, fun β hβ hβ₁ mlT mlC hmlT hmlC c W hW => ?_⟩
  have hstep4 := step4_networkDistance hN hBin hLevel c (hW (networkDistance N))
  -- `2^{-k} ω_{N⁻}` is a weighted split system for `N⁻`: Step 4 returns it on `d_{Q,N⁻}`
  have hmw : IsMinusWeighting N fun s => omegaMinus N s / 2 ^ (bigCycles N).card :=
    (step4_output hN hBin hLevel (by omega) (hW (networkDistance N)) (hstep4.symm ▸ Set.mem_singleton _)).1
  refine tendsto_iidProb_of_imp (isDist_hybridDist hN hθ) (Eventually.of_forall fun m ω hω => ?_)
    (h β hβ hβ₁ mlT mlC hmlT hmlC)
  rw [hω.2, hstep4]
  refine ⟨Set.singleton_nonempty _, fun w hw => ?_⟩
  rw [Set.mem_singleton_iff] at hw
  subst hw
  exact ⟨exists_step5 hN hBin hLevel hX hmw, fun n G col lab D h5 => step5_output hN hBin hLevel hX hmw h5⟩

end Nanuq
