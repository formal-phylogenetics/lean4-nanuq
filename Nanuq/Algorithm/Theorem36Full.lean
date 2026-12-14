module

public import Nanuq.Algorithm.Step4
public import Nanuq.SplitsGraphs.Theorem34

/-!
# Step 5 of NANUQ and Theorem 36 in full

"5. Use the Circular Network Algorithm [Dress2004] to determine a frontier minimal splits graph for the circular system.
Output: A splits graph to interpret via Theorem 34 for features of `N⁺`" (lines 1699-1702). Theorem 36 says that NANUQ
"will, with probability approaching 1 as `m → ∞`, infer the binary unrooted phylogenetic network associated to `N⁺` by
Theorem 34" (lines 1959-1965); its proof stops at the distance (`theorem36`), Step 4 is `theorem36_step4`, and this
module adds Step 5 and Theorem 34.

* `IsStep5Output`: **Step 5**, the plane splits graphs that the Circular Network Algorithm can draw for the support of a
  weighted split system, for a circular ordering of it and an order of processing, the choices the algorithm leaves
  open, its splits read as those of Huson, Rupp and Scornavacca (`splitToHRS`).
* `isTrivialSplit_mem_minusSplits`: `𝒮(N⁻)` holds the trivial splits.
* `exists_step5`, `step5_output`: on a weighted split system for `N⁻`, Step 5 has an output, and every output is a
  frontier-minimal splits graph for `𝒮(N⁻)` (Proposition 30) whose frontier is the graph of Theorem 34.
* `theorem36_full`: **Theorem 36**, the whole conclusion: with probability tending to one, Steps 4 and 5 on the data
  have an output, and every output is a frontier-minimal splits graph for `𝒮(N⁻)` whose frontier is the graph of Theorem
  34.

The Circular Network Algorithm of Dress and Huson starts from a star, which is a splits graph only on three taxa or
more: the theorems of Step 5 take `3 ≤ |X|`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC Finset Filter Topology
open PhyloNetwork PhyloNetwork.Level1
open External.BryantMoulton2004 (ReductionCoeffs)
open External.DressHuson2004 (IsTrivialSplit IsCircularFor IsProcessingOrder IsDrawing run)
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

/-- **Step 5** (`item:CNA`): "Use the Circular Network Algorithm [Dress2004] to determine a frontier minimal splits
graph for the circular system" (lines 1699-1700). The plane splits graphs `(G, col, lab, D)` that the algorithm draws
for the support of the weighted split system `w` returned by Step 4, for any ordering of the taxa circular for it and
any order of processing (`External.DressHuson2004.IsProcessingOrder`), the splits read as those of Huson, Rupp and
Scornavacca, on which the algorithm runs (`splitToHRS`). -/
def IsStep5Output (w : Split X → ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Split X) (lab : X → Fin n)
    (D : G.PlaneDrawing) : Prop :=
  ∃ (σ : Fin (Fintype.card X) ≃ X) (L : List (Split X)),
    IsCircularFor σ (splitToHRS '' (splitSupport w : Set (Split X))) ∧
    IsProcessingOrder σ (splitToHRS '' (splitSupport w : Set (Split X))) (L.map splitToHRS) ∧
    IsDrawing (run σ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D

/-- A side of a split is not the set of all taxa: its complement, the other side, is not empty. -/
private theorem T36F.ne_univ_of_mem_val {s : Split X} {A : Finset X} (hA : A ∈ s.val) : A ≠ univ := by
  obtain ⟨B, hB, hBc, hs⟩ := s.property
  rw [hs, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl
  · rintro rfl
    simp at hBc
  · intro h
    rw [compl_eq_univ_iff] at h
    exact hB.ne_empty h

omit [Fintype E] in
/-- `{x}` is a cluster of the tree of every parent choice: the taxa below the leaf `x` along the arcs kept. -/
private theorem T36F.singleton_mem_displayedClusters {N : RootedNetwork V E X} (hN : N.IsPhylogenetic)
    (c : N.ParentChoice) (x : X) : {x} ∈ N.displayedClusters c := by
  refine mem_displayedClusters.2 ⟨(singleton_nonempty x).ne_empty, N.leaf x, ?_⟩
  ext y
  rw [mem_displayedCluster, mem_singleton]
  exact ⟨fun h => eq_of_leaf_reachesOff_leaf hN h, fun h => h ▸ Relation.ReflTransGen.refl⟩

/-- `𝒮(N⁻)` holds the trivial splits `{x}|X - {x}`: the cluster of a taxon `x` is `{x}` under every parent choice, so
every tree of the grove has the split, and the grove is not empty. -/
theorem isTrivialSplit_mem_minusSplits {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) {s : Split X}
    (hs : IsTrivialSplit (splitToHRS s)) : s ∈ minusSplits N := by
  obtain ⟨A, hA, hA1⟩ := hs
  rw [splitToHRS_val] at hA
  obtain ⟨x, rfl⟩ := card_eq_one.1 hA1
  obtain ⟨c⟩ := nonempty_parentChoice hN
  refine mem_biUnion.2 ⟨N.displayedSides c, mem_image_of_mem _ (mem_univ c), ?_⟩
  exact mem_filter.2 ⟨mem_univ _, {x}, hA,
    mem_unroot.2 (Or.inl ⟨T36F.singleton_mem_displayedClusters hN c x, T36F.ne_univ_of_mem_val hA⟩)⟩

/-- **Step 5 on a weighted split system for `N⁻`** has an output: its support `𝒮(N⁻)` is circular (Corollary 16), an
order of processing exists, and the algorithm's output is drawn (`External.DressHuson2004.exists_isDrawing`). -/
theorem exists_step5 {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 3 ≤ Fintype.card X) {w : Split X → ℝ} (hw : IsMinusWeighting N w) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Split X) (lab : X → Fin n) (D : G.PlaneDrawing),
      IsStep5Output w G col lab D := by
  obtain ⟨σ, hσ⟩ := corollary16 hN hBin hLevel
  rw [← hw.2] at hσ
  obtain ⟨L, hL⟩ :=
    External.DressHuson2004.exists_isProcessingOrder σ (splitToHRS '' (splitSupport w : Set (Split X)))
  obtain ⟨n, G, col, lab, D, hD⟩ := External.DressHuson2004.exists_isDrawing hX (isCircularFor_iff.2 hσ) hL
  have hL' : (L.map splitToHRS.symm).map splitToHRS = L := by simp
  have hcol : splitToHRS ∘ (splitToHRS.symm ∘ col) = col := by
    funext e
    simp
  refine ⟨n, G, splitToHRS.symm ∘ col, lab, D, σ, L.map splitToHRS.symm, isCircularFor_iff.2 hσ, ?_, ?_⟩
  · rwa [hL']
  · rwa [hL', hcol]

/-- **What Step 5 returns on a weighted split system for `N⁻`**: a frontier-minimal splits graph for `𝒮(N⁻)`
(Proposition 30, `proposition30_cna`, `𝒮(N⁻)` holding the trivial splits), whose frontier is the graph of Theorem 34
(`theorem34`). -/
theorem step5_output {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 3 ≤ Fintype.card X) {w : Split X → ℝ} (hw : IsMinusWeighting N w) {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing} (h5 : IsStep5Output w G col lab D) :
    IsFrontierMinimal (minusSplits N : Set (Split X)) G col lab D ∧
      ∃ φ : (D.boundary D.outerFace).coe ≃g dartGraph hN (by omega : 2 ≤ Fintype.card X),
        ∀ x (hx : lab x ∈ (D.boundary D.outerFace).verts), φ ⟨lab x, hx⟩ = dartLeaf hN _ x := by
  obtain ⟨σ, L, hσ, hL, hD⟩ := h5
  rw [hw.2] at hσ hL
  have hmin := proposition30_cna (isCircularFor_iff.1 hσ) (fun s hs => isTrivialSplit_mem_minusSplits hN hs) hX hL hD
  exact ⟨hmin, theorem34 hN hBin hLevel _ hmin⟩

variable {N : RootedNetwork V E X} {θ : MetricData E}

/-- **Theorem 36** (`thm:statcons`), the whole conclusion: "Under the NMSC model on a binary level-1 metric phylogenetic
network `N⁺`, for numerical parameters in which all induced quartet networks with `3₂`-cycles are tree-like, there
exists a sequence `α₁, α₂, …`, with `0 < α_m < 1` and `α_m → 0` such that for any `0 < β < 1` the NANUQ algorithm with
significance levels `α_m` and `β` on a data set of `m` gene trees will, with probability approaching 1 as `m → ∞`, infer
the binary unrooted phylogenetic network associated to `N⁺` by Theorem 34" (lines 1959-1965). With the correction `hcen`
of `theorem36` (no set of four taxa at the centroid concordance factor), for the levels it gives, any maximum likelihood
selections, and Neighbor-Net with any reduction coefficients and least squares weights positive off the diagonal: with
probability tending to one, Step 4 on `m` gene trees has an output, and for each of its outputs Step 5 has one, and
every output of Step 5 is a frontier-minimal splits graph for `𝒮(N⁻)` whose frontier is, keeping the taxa, the graph of
Theorem 34, from which Theorem 34 in reverse (`reverse_interp`) reads `N⁻` with its 2- and 3-cycles contracted and its
4-cycles undirected.

The proof: with probability tending to one Step 4 returns `2^{-k} ω_{N⁻}` and only it (`theorem36_step4`), a weighted
split system for `N⁻` (`step4_output`), on which Step 5 has an output (`exists_step5`) and returns graphs as stated
(`step5_output`). -/
theorem theorem36_full [Nonempty X] (hX : 3 ≤ Fintype.card X) (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : IsLevelOne N) (hθ : N.IsMetric θ) (h32 : ThreeTwoTreelike N (nmscCF N θ 0))
    (hcen : Tinnik.NoCentroidCF (nmscCF N θ 0)) :
    ∃ α : ℕ → ℝ, (∀ m, 0 < α m) ∧ (∀ m, 1 ≤ m → α m < 1) ∧ Tendsto α atTop (𝓝 0) ∧
      ∀ β : ℝ, 0 < β → β < 1 → ∀ mlT mlC : (QuartetTree X → ℝ) → Finset X → QuartetTree X,
        IsMaxCountSelection mlT → IsMinCountSelection mlC →
        ∀ (c : ReductionCoeffs) (W : (X → X → ℝ) → X → X → ℝ), (∀ d x y, x ≠ y → 0 < W d x y) →
        Tendsto (fun m => iidProb (geneTreeDist N θ 0) m fun ω =>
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
  obtain ⟨α, hαpos, hαlt, hα₀, h⟩ := theorem36_step4 hN hBin hLevel hθ h32 hcen
  refine ⟨α, hαpos, hαlt, hα₀, fun β hβ hβ₁ mlT mlC hmlT hmlC c W hW => ?_⟩
  -- `2^{-k} ω_{N⁻}` is a weighted split system for `N⁻`: Step 4 returns it on `d_{Q,N⁻}`
  have hmw : IsMinusWeighting N fun s => omegaMinus N s / 2 ^ (bigCycles N).card :=
    (step4_output hN hBin hLevel (by omega) (hW (networkDistance N))
      ((step4_networkDistance hN hBin hLevel c (hW (networkDistance N))).symm ▸ Set.mem_singleton _)).1
  refine tendsto_iidProb_of_imp (isDist_geneTreeDist hN hθ ⟨le_rfl, zero_le_one⟩)
    (Eventually.of_forall fun m ω hω => ?_) (h β hβ hβ₁ mlT mlC hmlT hmlC c W hW)
  rw [hω]
  refine ⟨Set.singleton_nonempty _, fun w hw => ?_⟩
  rw [Set.mem_singleton_iff] at hw
  subst hw
  exact ⟨exists_step5 hN hBin hLevel hX hmw, fun n G col lab D h5 => step5_output hN hBin hLevel hX hmw h5⟩

end Nanuq
