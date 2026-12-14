module

public import Nanuq.Algorithm.NoILS

/-!
# NANUQ without incomplete lineage sorting: the limit of long branches

The source, after the proof of Theorem 36 (lines 2059-2064): "Informally, one can 'turn off' ILS in the multispecies
coalescent model by shrinking all population sizes on the species network. Equivalently, if the species network's
branch lengths, measured in coalescent units, go to `∞`, then the distribution of rooted topological gene trees
approaches that of a hybridization model with no ILS."

The source gives no proof; the argument here is the formalization's. It is for the network multispecies coalescent with
independent inheritance (`ρ = 0`), and the hybridization model with no ILS is `hybridDist`
(`Nanuq/Algorithm/NoILS.lean`).

## Main results

* `NoILSLimit.scaleLengths θ t`: the arc lengths of `θ` multiplied by `t`, with the inheritance probabilities of `θ`.
* `tendsto_geneTreeDist_hybridDist`: as `t → ∞`, the distribution of rooted gene trees under `scaleLengths θ t` tends
  to `hybridDist N θ`, on a binary metric phylogenetic network.
* `tendsto_nmscCF_hybridCF`: the quartet concordance factors tend to those of the hybridization model, `hybridCF`.

## The argument

1. *The limit of a history.* `geneTreeDist` is a finite sum over the histories, the forests at the bottom and at the
   top of every arc, and in the weight of a history only the coalescent along the arcs depends on `t`. Along an arc of
   positive length `ℓ`, Kingman's coalescent run for the time `t ℓ` tends to the coalescent run for an infinite time
   (`tendsto_kingmanTransition`); along an arc of length `0` the transition is the identity for every `t`. A history
   whose forests at the bottom of the arcs are not all binary forests has weight `0` for every `t`
   (`frontier_of_prod_ne_zero`). The limit of `geneTreeDist` is thus the sum of the limit weights
   (`NoILSLimit.limWeight`), which have total mass one (`NoILSLimit.sum_limWeight`).
2. *The history of a parent choice.* With all the inheritance on the parents that a parent choice `c` keeps
   (`choiceMetric`), one history has nonzero limit weight (`NoILSLimit.eq_choiceTop_of_limWeight_ne_zero`), by
   induction up the network: at the top of an arc that `c` keeps are the clusters of the tree of `c` below the arc
   (`NoILSLimit.choiceTop`). In a binary network at most two lineages enter an arc, and the coalescent run for an
   infinite time joins them in the one way possible (`NoILSLimit.kingmanAbsorption_eq_joinAll`). An arc of length `0`
   is a reticulation arc, whose target has one child, so that it carries the single lineage that reaches it. The gene
   tree of this history is the tree of `c` (`NoILSLimit.sum_limWeight_choice_mul`).
3. *The mixture over the parent choices.* At `ρ = 1` the limit weight of a history is the mixture over the parent
   choices `c` of the limit weights under `choiceMetric θ c`, with the weights `choiceWeight` (`historyWeight_rho_one`,
   in the limit `NoILSLimit.limWeight_rho_one`). Where this mixture is nonzero, the history is that of a parent
   choice, so that at most one lineage reaches a reticulation (`NoILSLimit.card_roots_le_one`). A single lineage takes
   the parent `e` with probability `γ_e` whatever the inheritance correlation, and there the limit weight at `ρ = 0` is
   the one at `ρ = 1` (`NoILSLimit.limWeight_zero_eq_one`). The limit weight at `ρ = 0` is thus at least the mixture at
   every history, and both have total mass one, so that they are equal (`NoILSLimit.limWeight_eq_sum_choice`).
   Summing over the histories gives `∑ c, [tree of c = G] · choiceWeight c`, which is `hybridDist N θ G`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC Finset Filter Topology
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace NoILSLimit

variable {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}

/-! ### Long branches -/

/-- **Consistency without ILS: the limit** (`cl:no-ils`): the metric data `θ_t` of the source's "branch lengths [...]
go to `∞`" (lines 2061-2062), with the arc lengths of `θ` multiplied by `t` and the inheritance probabilities of
`θ`. -/
def scaleLengths (θ : MetricData E) (t : ℝ) : MetricData E where
  length e := t * θ.length e
  inheritance := θ.inheritance

omit [Fintype X] [DecidableEq X] [Fintype E] in
/-- The limit of the transition along the arc `e` as its length `t ℓ_e` grows: Kingman's coalescent run for an
infinite time if `ℓ_e > 0`, and the identity if `ℓ_e = 0`. -/
def limTransition (θ : MetricData E) (e : E) (F G : Finset (Finset X)) : ℝ :=
  if θ.length e = 0 then kingmanTransition 0 F G else kingmanAbsorption F G

variable (N) in
/-- The limit weight of a history, as the lengths of `θ` are multiplied by `t → ∞`: the allocations at the vertices,
which do not depend on the lengths, and the limit transitions along the arcs (`limTransition`). It is `0` unless the
forests at the bottom of the arcs are binary forests, as is the weight of a history for every `t`. -/
def limWeight (θ : MetricData E) (ρ : ℝ) (bot top : E → Finset (Finset X)) : ℝ :=
  if ∀ e, IsGoodForest (bot e) then
    (∏ v ∈ univ.erase N.root, allocationFactor N θ ρ (arrivingForest N top v) v bot) *
      ∏ e, limTransition θ e (bot e) (top e)
  else 0

/-- **The weight of a history tends to its limit weight** as the lengths are multiplied by `t → ∞`. -/
theorem tendsto_historyWeight (hN : N.IsPhylogenetic) {θ : MetricData E} (hℓ : ∀ e, 0 ≤ θ.length e)
    (ρ : ℝ) (bot top : E → Finset (Finset X)) :
    Tendsto (fun t => historyWeight N (scaleLengths θ t) ρ bot top) atTop (𝓝 (limWeight N θ ρ bot top)) := by
  unfold limWeight
  split_ifs with hg
  · unfold historyWeight
    refine Tendsto.const_mul _ (tendsto_finsetProd _ fun e _ => ?_)
    unfold limTransition
    split_ifs with h0
    · simp only [scaleLengths, h0, mul_zero]
      exact tendsto_const_nhds
    · have hpos : 0 < θ.length e := lt_of_le_of_ne (hℓ e) (Ne.symm h0)
      exact (tendsto_kingmanTransition (hg e).1 _).comp (tendsto_id.atTop_mul_const hpos)
  · refine tendsto_const_nhds.congr fun t => ?_
    by_contra hne
    apply hg
    have hw : injWeight N (scaleLengths θ t) ρ (taxaInj N univ) bot top ≠ 0 := by
      rw [← historyWeight_eq_injWeight hN]
      exact Ne.symm hne
    have hF := frontier_of_prod_ne_zero hN (validInj_taxaInj univ) (downClosed_erase_root hN) hw
    exact fun e => hF.good_bot e (mem_erase.2 ⟨target_ne_root hN e, mem_univ _⟩)

/-- The limit weights of the histories have total mass one, as the weights do for every `t`. -/
theorem sum_limWeight (hN : N.IsPhylogenetic) {θ : MetricData E} (hθ : N.IsNormalized θ)
    (hℓ : ∀ e, 0 ≤ θ.length e) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X), limWeight N θ ρ bot top = 1 := by
  have hlim : Tendsto (fun t => ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
      historyWeight N (scaleLengths θ t) ρ bot top) atTop
      (𝓝 (∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X), limWeight N θ ρ bot top)) :=
    tendsto_finsetSum _ fun bot _ => tendsto_finsetSum _ fun top _ => tendsto_historyWeight hN hℓ ρ bot top
  have hone : ∀ t, ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
      historyWeight N (scaleLengths θ t) ρ bot top = 1 := fun t =>
    sum_sum_historyWeight_weak hN (θ := scaleLengths θ t) hθ hρ
  simp only [hone] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

/-- The limit weights are nonnegative. -/
theorem limWeight_nonneg {θ : MetricData E} (hθ : N.IsWeakMetric θ) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (bot top : E → Finset (Finset X)) : 0 ≤ limWeight N θ ρ bot top := by
  unfold limWeight
  split_ifs with hg
  · refine mul_nonneg (prod_nonneg fun v _ => allocationFactor_nonneg_weak hθ hρ _ _ _) (prod_nonneg fun e _ => ?_)
    unfold limTransition
    split_ifs
    · exact kingmanTransition_nonneg le_rfl _ _
    · exact kingmanAbsorption_nonneg (hg e).1 _
  · exact le_rfl

/-! ### The inheritance correlation in the limit -/

/-- At `ρ = 1` the limit weight of a history is the mixture over the parent choices, the limit of
`historyWeight_rho_one`. -/
theorem limWeight_rho_one (hN : N.IsPhylogenetic) {θ : MetricData E} (hθ : N.IsNormalized θ)
    (hℓ : ∀ e, 0 ≤ θ.length e) (bot top : E → Finset (Finset X)) :
    limWeight N θ 1 bot top =
      ∑ c : N.ParentChoice, N.choiceWeight θ c * limWeight N (N.choiceMetric θ c) 1 bot top := by
  have h1 := tendsto_historyWeight hN hℓ 1 bot top
  have h2 : Tendsto (fun t => ∑ c : N.ParentChoice, N.choiceWeight θ c *
      historyWeight N (scaleLengths (N.choiceMetric θ c) t) 1 bot top) atTop
      (𝓝 (∑ c : N.ParentChoice, N.choiceWeight θ c * limWeight N (N.choiceMetric θ c) 1 bot top)) :=
    tendsto_finsetSum _ fun c _ =>
      (tendsto_historyWeight hN (θ := N.choiceMetric θ c) hℓ 1 bot top).const_mul _
  refine tendsto_nhds_unique h1 (h2.congr fun t => ?_)
  rw [historyWeight_rho_one hN (θ := scaleLengths θ t) hθ]
  rfl

omit [Fintype X] [DecidableEq X] [Fintype V] [Fintype E] in
/-- Zero lineages, or one, choose their parents with the same probabilities at `ρ = 0` and at `ρ = 1`. -/
theorem allocationWeight_zero_eq_one {R P : Type*} [Fintype R] [Fintype P] [DecidableEq P]
    (hR : Fintype.card R ≤ 1) (γ : P → ℝ) (a : R → P) : allocationWeight 0 γ a = allocationWeight 1 γ a := by
  rw [allocationWeight_rho_zero]
  rcases isEmpty_or_nonempty R with hE | ⟨⟨r₀⟩⟩
  · simp [allocationWeight]
  · have : Subsingleton R := Fintype.card_le_one_iff_subsingleton.1 hR
    rw [allocationWeight_rho_one r₀, Fintype.prod_subsingleton _ r₀,
      ite_eq_left fun r => by rw [Subsingleton.elim r r₀]]

omit [Fintype V] in
/-- The allocation at a vertex is the same at `ρ = 0` and at `ρ = 1` if the vertex has one parent, or if at most one
lineage arrives at it. -/
theorem allocationFactor_zero_eq_one {θ : MetricData E} (hθ : N.IsNormalized θ) {v : V} {F : Finset (Finset X)}
    (h : N.graph.indegree v = 1 ∨ #(roots F) ≤ 1) (bot : E → Finset (Finset X)) :
    allocationFactor N θ 0 F v bot = allocationFactor N θ 1 F v bot := by
  rcases h with h1 | h1
  · obtain ⟨k, hk⟩ := (N.graph.indegree_eq_one_iff v).1 h1
    have hkv : N.graph.target k = v := (hk k).2 rfl
    have hk1 : θ.inheritance k = 1 := hθ.1 k (by rw [IsTreeArc, hkv, h1])
    have h0 : ∀ g, N.graph.target g = v → g ≠ k → θ.inheritance g = 0 :=
      fun g hg hgk => absurd ((hk g).1 hg) hgk
    rw [allocationFactor_of_inheritance le_rfl hkv hk1 h0, allocationFactor_of_inheritance zero_le_one hkv hk1 h0]
  · unfold allocationFactor
    refine sum_congr rfl fun a _ => ?_
    rw [allocationWeight_zero_eq_one (by rwa [Fintype.card_coe])]

/-- The limit weight of a history is the same at `ρ = 0` and at `ρ = 1` if at most one lineage arrives at each vertex
with two or more parents. -/
theorem limWeight_zero_eq_one {θ : MetricData E} (hθ : N.IsNormalized θ) {bot top : E → Finset (Finset X)}
    (h : ∀ v, v ≠ N.root → N.graph.indegree v = 1 ∨ #(roots (arrivingForest N top v)) ≤ 1) :
    limWeight N θ 0 bot top = limWeight N θ 1 bot top := by
  unfold limWeight
  rw [prod_congr rfl fun v hv => allocationFactor_zero_eq_one hθ (h v (mem_erase.1 hv).1) bot]

omit [Fintype V] in
/-- `allocationFactor_choiceMetric` at a vertex given with its proof of not being the root. -/
theorem allocationFactor_choiceMetric_of_ne_root {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : MetricData E) (c : N.ParentChoice)
    {v : V} (hv : v ≠ N.root) (F : Finset (Finset X)) (bot : E → Finset (Finset X)) :
    allocationFactor N (N.choiceMetric θ c) ρ F v bot =
      if bot (c ⟨v, hv⟩).val = F ∧ ∀ g, N.graph.target g = v → g ≠ (c ⟨v, hv⟩).val → bot g = ∅ then 1 else 0 :=
  allocationFactor_choiceMetric hρ θ c ⟨v, hv⟩ F bot

/-! ### The history of a parent choice -/

variable (N) in
/-- The clusters of the tree of the parent choice `c` at and below the vertex `v`. -/
def subtreeClusters (c : N.ParentChoice) (v : V) : Finset (Finset X) :=
  ((univ.filter fun u => N.ReachesOff (N.deletedArcs c) v u).image (N.displayedCluster c)).erase ∅

variable (N) in
/-- The forest at the top of the arc `e` in the limit history of the parent choice `c`: the clusters of the tree of
`c` below `e` if `c` keeps `e`, and none otherwise. -/
def choiceTop (c : N.ParentChoice) (e : E) : Finset (Finset X) :=
  if e ∈ N.deletedArcs c then ∅ else subtreeClusters N c (N.graph.target e)

variable (N) in
/-- The forest at the bottom of the arc `e` in the limit history of the parent choice `c`: the forest arriving at its
target if `c` keeps `e`, and none otherwise. -/
def choiceBot (c : N.ParentChoice) (e : E) : Finset (Finset X) :=
  if e ∈ N.deletedArcs c then ∅ else arrivingForest N (choiceTop N c) (N.graph.target e)

omit [Fintype X] [DecidableEq X] in
/-- The forest `F` with the cluster of all its lineages added, the empty forest staying empty: where the coalescent
run for an infinite time takes a forest with at most two roots (`kingmanAbsorption_eq_joinAll`). -/
def joinAll (F : Finset (Finset X)) : Finset (Finset X) :=
  (insert (lineages F) F).erase ∅

omit [Fintype E] in
/-- The clusters at and below `v`: the nonempty clusters of the vertices that `v` reaches along the arcs kept. -/
theorem mem_subtreeClusters {c : N.ParentChoice} {v : V} {A : Finset X} :
    A ∈ subtreeClusters N c v ↔ A ≠ ∅ ∧ ∃ u, N.ReachesOff (N.deletedArcs c) v u ∧ N.displayedCluster c u = A := by
  simp [subtreeClusters]

omit [Fintype E] in
/-- The clusters below `v` are contained in the cluster of `v`. -/
theorem subset_of_mem_subtreeClusters {c : N.ParentChoice} {v : V} {A : Finset X}
    (h : A ∈ subtreeClusters N c v) : A ⊆ N.displayedCluster c v := by
  obtain ⟨-, u, hu, rfl⟩ := mem_subtreeClusters.1 h
  intro x hx
  exact mem_displayedCluster.2 (hu.trans (mem_displayedCluster.1 hx))

omit [DecidableEq X] [Fintype V] [Fintype E] in
/-- The cluster of a leaf is its taxon. -/
theorem displayedCluster_leaf (hN : N.IsPhylogenetic) (c : N.ParentChoice) (x : X) :
    N.displayedCluster c (N.leaf x) = {x} := by
  ext y
  rw [mem_displayedCluster, mem_singleton]
  exact ⟨fun h => eq_of_leaf_reachesOff_leaf hN h, fun h => h ▸ Relation.ReflTransGen.refl⟩

omit [Fintype V] in
/-- The forest arriving at `v`: the taxon of `v`, if `v` is a leaf, and the forests at the top of its child arcs. -/
theorem mem_arrivingForest {top : E → Finset (Finset X)} {v : V} {A : Finset X} :
    A ∈ arrivingForest N top v ↔ (∃ x, N.leaf x = v ∧ {x} = A) ∨ ∃ f, N.graph.source f = v ∧ A ∈ top f := by
  simp [arrivingForest]

omit [Fintype X] [DecidableEq X] [Fintype V] [Fintype E] in
/-- A path off `D` is empty or starts with an arc off `D`. -/
theorem reachesOff_iff_head {D : Set E} {v w : V} :
    N.ReachesOff D v w ↔ v = w ∨ ∃ f, f ∉ D ∧ N.graph.source f = v ∧ N.ReachesOff D (N.graph.target f) w := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨u, ⟨f, hf, hs, rfl⟩, hu⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨f, hf, hs, hu⟩
  · rintro (rfl | ⟨f, hf, rfl, h⟩)
    · exact Relation.ReflTransGen.refl
    · exact h.head_arc hf

/-- The clusters at and below `v` are the cluster of `v` and the forest arriving at `v`. -/
theorem subtreeClusters_eq (hN : N.IsPhylogenetic) (c : N.ParentChoice) (v : V) :
    subtreeClusters N c v = (insert (N.displayedCluster c v) (arrivingForest N (choiceTop N c) v)).erase ∅ := by
  ext A
  rw [mem_subtreeClusters, mem_erase, mem_insert, mem_arrivingForest]
  constructor
  · rintro ⟨hA, u, hu, rfl⟩
    refine ⟨hA, ?_⟩
    rcases reachesOff_iff_head.1 hu with rfl | ⟨f, hf, hs, hu'⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ⟨f, hs, ?_⟩)
      rw [choiceTop, ite_eq_right hf]
      exact mem_subtreeClusters.2 ⟨hA, u, hu', rfl⟩
  · rintro ⟨hA, rfl | ⟨x, hx, rfl⟩ | ⟨f, hs, hf⟩⟩
    · exact ⟨hA, v, Relation.ReflTransGen.refl, rfl⟩
    · exact ⟨hA, v, Relation.ReflTransGen.refl, by rw [← hx, displayedCluster_leaf hN]⟩
    · unfold choiceTop at hf
      split_ifs at hf with hfD
      · exact absurd hf (notMem_empty _)
      · obtain ⟨-, u, hu, rfl⟩ := mem_subtreeClusters.1 hf
        exact ⟨hA, u, hs ▸ hu.head_arc hfD, rfl⟩

/-- The lineages arriving at `v` are the taxa of the cluster of `v`. -/
theorem lineages_arrivingForest_choiceTop (c : N.ParentChoice) (v : V) :
    lineages (arrivingForest N (choiceTop N c) v) = N.displayedCluster c v := by
  ext x
  rw [mem_lineages, mem_displayedCluster, reachesOff_iff_head]
  constructor
  · rintro ⟨A, hA, hxA⟩
    rcases mem_arrivingForest.1 hA with ⟨y, hy, rfl⟩ | ⟨f, hs, hf⟩
    · rw [mem_singleton.1 hxA]
      exact Or.inl hy.symm
    · unfold choiceTop at hf
      split_ifs at hf with hfD
      · exact absurd hf (notMem_empty _)
      · exact Or.inr ⟨f, hfD, hs, mem_displayedCluster.1 (subset_of_mem_subtreeClusters hf hxA)⟩
  · rintro (h | ⟨f, hfD, hs, hr⟩)
    · exact ⟨{x}, mem_arrivingForest.2 (Or.inl ⟨x, h.symm, rfl⟩), mem_singleton_self x⟩
    · refine ⟨N.displayedCluster c (N.graph.target f), mem_arrivingForest.2 (Or.inr ⟨f, hs, ?_⟩),
        mem_displayedCluster.2 hr⟩
      rw [choiceTop, ite_eq_right hfD]
      exact mem_subtreeClusters.2 ⟨ne_empty_of_mem (mem_displayedCluster.2 hr), _, Relation.ReflTransGen.refl, rfl⟩

/-- The clusters at and below `v` are the forest arriving at `v` with all its lineages joined. -/
theorem subtreeClusters_eq_joinAll (hN : N.IsPhylogenetic) (c : N.ParentChoice) (v : V) :
    subtreeClusters N c v = joinAll (arrivingForest N (choiceTop N c) v) := by
  rw [joinAll, lineages_arrivingForest_choiceTop, subtreeClusters_eq hN]

/-- The forest arriving at a vertex consists of clusters of the tree of the parent choice. -/
theorem arrivingForest_choiceTop_subset (hN : N.IsPhylogenetic) (c : N.ParentChoice) (v : V) :
    arrivingForest N (choiceTop N c) v ⊆ N.displayedClusters c := by
  intro A hA
  rcases mem_arrivingForest.1 hA with ⟨x, -, rfl⟩ | ⟨f, -, hf⟩
  · exact mem_displayedClusters.2 ⟨(singleton_nonempty x).ne_empty, N.leaf x, displayedCluster_leaf hN c x⟩
  · unfold choiceTop at hf
    split_ifs at hf
    · exact absurd hf (notMem_empty _)
    · obtain ⟨hA, u, -, rfl⟩ := mem_subtreeClusters.1 hf
      exact mem_displayedClusters.2 ⟨hA, u, rfl⟩

omit [Fintype E] in
/-- A family of clusters of the tree of a parent choice is a forest. -/
theorem isForest_of_subset (hN : N.IsPhylogenetic) (c : N.ParentChoice) {F : Finset (Finset X)}
    (hF : F ⊆ N.displayedClusters c) : IsForest F := by
  refine ⟨fun A hA => ne_empty_iff_nonempty.1 (mem_displayedClusters.1 (hF hA)).1, fun A hA B hB => ?_⟩
  obtain ⟨x, -⟩ := ne_empty_iff_nonempty.1 (mem_displayedClusters.1 (hF hA)).1
  have : Nonempty X := ⟨x⟩
  exact (isHierarchy_displayedClusters hN c).2.2.2 A (hF hA) B (hF hB)

/-- A root of the forest arriving at `v` is the taxon of `v`, if `v` is a leaf, or the cluster of a child of `v`. -/
theorem roots_arrivingForest_choiceTop_subset (c : N.ParentChoice) (v : V) :
    roots (arrivingForest N (choiceTop N c) v) ⊆
      ((univ.filter fun x => N.leaf x = v).image fun x => ({x} : Finset X)) ∪
        (univ.filter fun f => N.graph.source f = v).image fun f => N.displayedCluster c (N.graph.target f) := by
  intro A hA
  obtain ⟨hAF, hmax⟩ := mem_roots.1 hA
  rcases mem_arrivingForest.1 hAF with ⟨x, hx, rfl⟩ | ⟨f, hs, hf⟩
  · exact mem_union_left _ (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
  · unfold choiceTop at hf
    split_ifs at hf with hfD
    · exact absurd hf (notMem_empty _)
    · refine mem_union_right _ (mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, hs⟩, ?_⟩)
      have hsub := subset_of_mem_subtreeClusters hf
      have hne : N.displayedCluster c (N.graph.target f) ≠ ∅ := by
        intro h
        rw [h] at hsub
        exact (mem_subtreeClusters.1 hf).1 (subset_empty.1 hsub)
      have hmem : N.displayedCluster c (N.graph.target f) ∈ arrivingForest N (choiceTop N c) v := by
        refine mem_arrivingForest.2 (Or.inr ⟨f, hs, ?_⟩)
        rw [choiceTop, ite_eq_right hfD]
        exact mem_subtreeClusters.2 ⟨hne, _, Relation.ReflTransGen.refl, rfl⟩
      exact hmax _ hmem hsub

/-- The forest arriving at `v` has at most as many roots as `v` has taxa and children. -/
theorem card_roots_arrivingForest_choiceTop_le (c : N.ParentChoice) (v : V) :
    #(roots (arrivingForest N (choiceTop N c) v)) ≤
      #(univ.filter fun x => N.leaf x = v) + #(univ.filter fun f => N.graph.source f = v) :=
  (card_le_card (roots_arrivingForest_choiceTop_subset c v)).trans
    ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

omit [Fintype X] [DecidableEq X] [Fintype V] in
/-- The outdegree of a vertex is the number of its child arcs. -/
theorem outdegree_eq_card (v : V) : N.graph.outdegree v = #(univ.filter fun f => N.graph.source f = v) := by
  unfold DirectedMultigraph.outdegree
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

omit [DecidableEq X] [Fintype V] [Fintype E] in
/-- A vertex is the leaf of at most one taxon. -/
theorem card_filter_leaf_le (hN : N.IsPhylogenetic) (v : V) : #(univ.filter fun x => N.leaf x = v) ≤ 1 :=
  card_le_one.2 fun _ hx _ hy => hN.leaf_injective ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)

omit [DecidableEq X] [Fintype V] [Fintype E] in
/-- A vertex with a child is the leaf of no taxon. -/
theorem card_filter_leaf_eq_zero (hN : N.IsPhylogenetic) {v : V} (h : N.graph.outdegree v ≠ 0) :
    #(univ.filter fun x => N.leaf x = v) = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx => h ((hN.leaves v).2 ⟨x, hx⟩))

/-- **In a binary network at most two lineages arrive at a vertex** in the limit history of a parent choice. -/
theorem card_roots_le_two (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (c : N.ParentChoice) (v : V) :
    #(roots (arrivingForest N (choiceTop N c) v)) ≤ 2 := by
  have h := card_roots_arrivingForest_choiceTop_le (N := N) c v
  rw [← outdegree_eq_card] at h
  have hle := degree_le_three_of_isBinary hN hBin v
  by_cases h0 : N.graph.outdegree v = 0
  · have := card_filter_leaf_le hN v
    omega
  · rw [card_filter_leaf_eq_zero hN h0] at h
    by_cases hv : v = N.root
    · subst hv
      rw [hBin.1] at h
      omega
    · have := hN.nonroot_indegree v hv
      omega

/-- **In a binary network at most one lineage arrives at a reticulation** in the limit history of a parent choice: a
reticulation has one child. -/
theorem card_roots_le_one (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (c : N.ParentChoice) {v : V}
    (hv : 2 ≤ N.graph.indegree v) : #(roots (arrivingForest N (choiceTop N c) v)) ≤ 1 := by
  have h := card_roots_arrivingForest_choiceTop_le (N := N) c v
  rw [← outdegree_eq_card] at h
  have hle := degree_le_three_of_isBinary hN hBin v
  have h0 : N.graph.outdegree v ≠ 0 := by
    intro h0
    obtain ⟨x, rfl⟩ := (hN.leaves v).1 h0
    have := hN.leaf_indegree x
    omega
  rw [card_filter_leaf_eq_zero hN h0] at h
  omega

/-- A forest with at most one root has its lineages joined already. -/
theorem joinAll_eq_self {F : Finset (Finset X)} (hF : IsForest F) (h1 : #(roots F) ≤ 1) : joinAll F = F := by
  have hemp : ∅ ∉ F := fun h => (hF.1 ∅ h).ne_empty rfl
  rcases Nat.lt_or_ge (#(roots F)) 1 with h0 | h1'
  · have hF0 : F = ∅ := card_roots_eq_zero_iff.1 (by omega)
    subst hF0
    simp [joinAll]
  · rw [joinAll, insert_eq_of_mem (lineages_mem_of_card_roots_eq_one (by omega)), erase_eq_of_notMem hemp]

/-- From a forest with at most two roots, the coalescent run for an infinite time reaches only the forest with all
its lineages joined. -/
theorem eq_joinAll_of_kingmanAbsorption_ne_zero {F G : Finset (Finset X)} (hF : IsForest F) (h2 : #(roots F) ≤ 2)
    (h : kingmanAbsorption F G ≠ 0) : G = joinAll F := by
  rw [kingmanAbsorption_apply hF] at h
  split_ifs at h with h0 hGF h1
  · rw [hGF, joinAll_eq_self hF (by omega)]
  · exact absurd rfl h
  · rcases (show #(roots F) = 1 ∨ #(roots F) = 2 by omega) with hk | hk
    · rw [hk, Nat.sub_self, pow_zero] at h
      rw [joinAll_eq_self hF hk.le]
      by_contra hne
      exact h (Matrix.one_apply_ne (Ne.symm hne))
    · rw [hk, show 2 - 1 = 1 from rfl, pow_one, jumpMatrix_apply_of_isForest (by omega)] at h
      have hG : G ∈ merges F := by
        by_contra hn
        exact h (ite_eq_right hn)
      obtain ⟨A, hA, B, hB, hAB, rfl⟩ := mem_merges.1 hG
      have hroots : roots F = {A, B} :=
        (eq_of_subset_of_card_le (insert_subset hA (singleton_subset_iff.2 hB)) (by rw [card_pair hAB, hk])).symm
      have hlin : lineages F = A ∪ B := by
        rw [← lineages_roots, hroots, lineages_insert, lineages_singleton]
      have hemp : ∅ ∉ insert (A ∪ B) F := by
        intro h'
        rcases mem_insert.1 h' with h' | h'
        · exact (hF.1 A (roots_subset F hA)).ne_empty (union_eq_empty.1 h'.symm).1
        · exact (hF.1 ∅ h').ne_empty rfl
      rw [joinAll, hlin, erase_eq_of_notMem hemp]
  · exact absurd rfl h

/-- **From a forest with at most two roots, the coalescent run for an infinite time joins all its lineages**, in the
one way possible. -/
theorem kingmanAbsorption_eq_joinAll {F : Finset (Finset X)} (hF : IsForest F) (h2 : #(roots F) ≤ 2)
    (G : Finset (Finset X)) : kingmanAbsorption F G = if G = joinAll F then 1 else 0 := by
  have hsum := kingmanAbsorption_sum hF
  rw [Finset.sum_eq_single (joinAll F) (fun G _ hG => by
      by_contra h
      exact hG (eq_joinAll_of_kingmanAbsorption_ne_zero hF h2 h))
    (fun h => absurd (mem_univ _) h)] at hsum
  split_ifs with hG
  · rw [hG, hsum]
  · by_contra h
    exact hG (eq_joinAll_of_kingmanAbsorption_ne_zero hF h2 h)

omit [Fintype E] in
/-- Along any arc, the empty forest stays empty in the limit. -/
theorem eq_empty_of_limTransition_ne_zero {θ : MetricData E} {e : E} {G : Finset (Finset X)}
    (h : limTransition θ e ∅ G ≠ 0) : G = ∅ := by
  unfold limTransition at h
  split_ifs at h
  · rw [kingmanTransition_zero] at h
    by_contra hne
    exact h (Matrix.one_apply_ne (Ne.symm hne))
  · have := eq_joinAll_of_kingmanAbsorption_ne_zero isForest_empty (by simp) h
    simpa [joinAll] using this

/-- **The limit history of a parent choice.** With all the inheritance on the parents that `c` keeps, the only history
of nonzero limit weight is `(choiceBot N c, choiceTop N c)`: at the top of an arc that `c` keeps are the clusters of
the tree of `c` below it, and the other arcs carry nothing. By induction up the network. An arc of positive length
receives at most two lineages (`card_roots_le_two`), which the coalescent run for an infinite time joins
(`kingmanAbsorption_eq_joinAll`). An arc of length `0` is a reticulation arc (tree arcs having positive length), and
at most one lineage reaches it (`card_roots_le_one`), which it carries unchanged. -/
theorem eq_choiceTop_of_limWeight_ne_zero (hN : N.IsPhylogenetic) (hBin : N.IsBinary) {θ : MetricData E}
    (hθ : N.IsMetric θ) (c : N.ParentChoice) {ρ : ℝ} (hρ : 0 ≤ ρ) {bot top : E → Finset (Finset X)}
    (h : limWeight N (N.choiceMetric θ c) ρ bot top ≠ 0) : top = choiceTop N c ∧ bot = choiceBot N c := by
  unfold limWeight at h
  split_ifs at h with hg
  swap
  · exact absurd rfl h
  have halloc := left_ne_zero_of_mul h
  have hK := right_ne_zero_of_mul h
  -- the allocations put the forest arriving at a vertex on the parent that `c` keeps
  have hbot : ∀ e, bot e = if e ∈ N.deletedArcs c then ∅ else arrivingForest N top (N.graph.target e) := by
    intro e
    have hv := target_ne_root hN e
    have ha := prod_ne_zero_iff.1 halloc _ (mem_erase.2 ⟨hv, mem_univ _⟩)
    rw [allocationFactor_choiceMetric_of_ne_root hρ θ c hv] at ha
    have hcond := (ite_ne_right_iff.1 ha).1
    split_ifs with hD
    · exact hcond.2 e rfl fun h' => notMem_deletedArcs_choice c ⟨_, hv⟩ (h' ▸ hD)
    · have he : (c ⟨_, hv⟩).val = e := eq_choice_of_notMem_deletedArcs hN hD
      have := hcond.1
      rwa [he] at this
  -- up the network
  have hmain : ∀ v, ∀ e, N.graph.target e = v → top e = choiceTop N c e := by
    intro v
    induction v using (wellFounded_transGen_adj_flip hN).induction with
    | _ v ih =>
      intro e he
      have harr : arrivingForest N top v = arrivingForest N (choiceTop N c) v := by
        unfold arrivingForest
        congr 1
        exact biUnion_congr rfl fun f hf => ih _ (Relation.TransGen.single ⟨f, (mem_filter.1 hf).2, rfl⟩) f rfl
      have hKe := prod_ne_zero_iff.1 hK e (mem_univ e)
      rw [hbot e, he] at hKe
      unfold choiceTop
      split_ifs at hKe ⊢ with hD
      · exact eq_empty_of_limTransition_ne_zero hKe
      · rw [harr] at hKe
        have hF := isForest_of_subset hN c (arrivingForest_choiceTop_subset hN c v)
        rw [he, subtreeClusters_eq_joinAll hN]
        unfold limTransition at hKe
        split_ifs at hKe with h0
        · rw [kingmanTransition_zero] at hKe
          have htop : top e = arrivingForest N (choiceTop N c) v := by
            by_contra hne
            exact hKe (Matrix.one_apply_ne (Ne.symm hne))
          have hhyb : 2 ≤ N.graph.indegree v := by
            rcases isTreeArc_or_isHybridArc (N := N) e with ht | hh
            · exact absurd h0 (hθ.1 e ht).ne'
            · exact he ▸ hh
          rw [htop, joinAll_eq_self hF (card_roots_le_one hN hBin c hhyb)]
        · exact eq_joinAll_of_kingmanAbsorption_ne_zero hF (card_roots_le_two hN hBin c v) hKe
  have htop : top = choiceTop N c := funext fun e => hmain _ e rfl
  subst htop
  exact ⟨rfl, funext fun e => hbot e⟩

omit [Fintype X] [DecidableEq X] [Fintype V] [Fintype E] in
/-- A double sum with a single nonzero term. -/
theorem sum_sum_eq_single {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) (a₀ : α) (b₀ : β)
    (h : ∀ a b, f a b ≠ 0 → a = a₀ ∧ b = b₀) : ∑ a, ∑ b, f a b = f a₀ b₀ := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha => Finset.sum_eq_zero fun b _ => by
      by_contra hne
      exact ha (h a b hne).1) (fun h => absurd (mem_univ _) h)]
  exact Finset.sum_eq_single b₀ (fun b _ hb => by
    by_contra hne
    exact hb (h a₀ b hne).2) (fun h => absurd (mem_univ _) h)

/-- The limit history of a parent choice has limit weight one: it is the only one of nonzero limit weight, and the
limit weights have total mass one. -/
theorem limWeight_choice_eq_one (hN : N.IsPhylogenetic) (hBin : N.IsBinary) {θ : MetricData E} (hθ : N.IsMetric θ)
    (c : N.ParentChoice) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    limWeight N (N.choiceMetric θ c) ρ (choiceBot N c) (choiceTop N c) = 1 := by
  have hsum := sum_limWeight hN (isNormalized_choiceMetric hN θ c) (fun e => length_nonneg hθ e) hρ
  rwa [sum_sum_eq_single _ (choiceBot N c) (choiceTop N c) fun bot top h =>
    (eq_choiceTop_of_limWeight_ne_zero hN hBin hθ c hρ h).symm] at hsum

omit [Fintype E] in
/-- The clusters at and below the root are those of the tree of the parent choice. -/
theorem subtreeClusters_root (hN : N.IsPhylogenetic) (c : N.ParentChoice) :
    subtreeClusters N c N.root = N.displayedClusters c := by
  unfold subtreeClusters displayedClusters
  rw [filter_true_of_mem fun u _ => (isDeletion_deletedArcs hN c).root_reachesOff hN u]

/-- Above the root of the limit history of a parent choice, the gene tree is the tree of the parent choice. -/
theorem kingmanAbsorption_choice_root (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (c : N.ParentChoice)
    (G : Finset (Finset X)) :
    kingmanAbsorption (arrivingForest N (choiceTop N c) N.root) G = if N.displayedClusters c = G then 1 else 0 := by
  rw [kingmanAbsorption_eq_joinAll (isForest_of_subset hN c (arrivingForest_choiceTop_subset hN c _))
    (card_roots_le_two hN hBin c _), ← subtreeClusters_eq_joinAll hN, subtreeClusters_root hN]
  simp only [eq_comm]

/-- **With all the inheritance on the parents of a parent choice, the limit gene tree is the tree of the choice.** -/
theorem sum_limWeight_choice_mul (hN : N.IsPhylogenetic) (hBin : N.IsBinary) {θ : MetricData E} (hθ : N.IsMetric θ)
    (c : N.ParentChoice) (G : Finset (Finset X)) :
    ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
      limWeight N (N.choiceMetric θ c) 1 bot top * kingmanAbsorption (arrivingForest N top N.root) G =
      if N.displayedClusters c = G then 1 else 0 := by
  rw [sum_sum_eq_single _ (choiceBot N c) (choiceTop N c) fun bot top h =>
    (eq_choiceTop_of_limWeight_ne_zero hN hBin hθ c zero_le_one (left_ne_zero_of_mul h)).symm,
    limWeight_choice_eq_one hN hBin hθ c zero_le_one, one_mul, kingmanAbsorption_choice_root hN hBin c]

/-! ### The mixture over the parent choices -/

/-- **The limit weight of a history at `ρ = 0` is the mixture over the parent choices.** Where the mixture is
nonzero, the history is that of a parent choice (`eq_choiceTop_of_limWeight_ne_zero`), at most one lineage arrives
at each reticulation (`card_roots_le_one`), and the limit weight is the one at `ρ = 1` (`limWeight_zero_eq_one`),
the mixture (`limWeight_rho_one`). So the limit weight is at least the mixture at every history, and both have total
mass one (`sum_limWeight`, `sum_choiceWeight`). -/
theorem limWeight_eq_sum_choice (hN : N.IsPhylogenetic) (hBin : N.IsBinary) {θ : MetricData E} (hθ : N.IsMetric θ)
    (bot top : E → Finset (Finset X)) :
    limWeight N θ 0 bot top =
      ∑ c : N.ParentChoice, N.choiceWeight θ c * limWeight N (N.choiceMetric θ c) 1 bot top := by
  let f : (E → Finset (Finset X)) × (E → Finset (Finset X)) → ℝ := fun p => limWeight N θ 0 p.1 p.2
  let g : (E → Finset (Finset X)) × (E → Finset (Finset X)) → ℝ := fun p =>
    ∑ c : N.ParentChoice, N.choiceWeight θ c * limWeight N (N.choiceMetric θ c) 1 p.1 p.2
  have hle : ∀ p ∈ (univ : Finset ((E → Finset (Finset X)) × (E → Finset (Finset X)))), g p ≤ f p := by
    rintro ⟨bot, top⟩ -
    by_cases hz : g (bot, top) = 0
    · rw [hz]
      exact limWeight_nonneg hθ.isWeakMetric ⟨le_rfl, zero_le_one⟩ bot top
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hz
      have htop : top = choiceTop N c := (eq_choiceTop_of_limWeight_ne_zero hN hBin hθ c zero_le_one
        (right_ne_zero_of_mul hc : limWeight N (N.choiceMetric θ c) 1 bot top ≠ 0)).1
      have hcond : ∀ v, v ≠ N.root → N.graph.indegree v = 1 ∨ #(roots (arrivingForest N top v)) ≤ 1 := by
        intro v hv
        rw [htop]
        by_cases h2 : 2 ≤ N.graph.indegree v
        · exact Or.inr (card_roots_le_one hN hBin c h2)
        · have := hN.nonroot_indegree v hv
          exact Or.inl (by omega)
      exact ((limWeight_zero_eq_one hθ.isNormalized hcond).trans
        (limWeight_rho_one hN hθ.isNormalized (length_nonneg hθ) bot top)).symm.le
  have hf : ∑ p, f p = 1 := by
    rw [Fintype.sum_prod_type']
    exact sum_limWeight hN hθ.isNormalized (length_nonneg hθ) le_rfl
  have hg : ∑ p, g p = 1 := by
    have h1 : ∀ c : N.ParentChoice, ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
        limWeight N (N.choiceMetric θ c) 1 bot top = 1 := fun c =>
      sum_limWeight hN (isNormalized_choiceMetric hN θ c) (fun e => length_nonneg hθ e) zero_le_one
    rw [show ∑ p, g p = ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
        ∑ c : N.ParentChoice, N.choiceWeight θ c * limWeight N (N.choiceMetric θ c) 1 bot top from
      Fintype.sum_prod_type' fun bot top =>
        ∑ c : N.ParentChoice, N.choiceWeight θ c * limWeight N (N.choiceMetric θ c) 1 bot top]
    calc ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X), ∑ c : N.ParentChoice,
          N.choiceWeight θ c * limWeight N (N.choiceMetric θ c) 1 bot top
        = ∑ bot : E → Finset (Finset X), ∑ c : N.ParentChoice, ∑ top : E → Finset (Finset X),
          N.choiceWeight θ c * limWeight N (N.choiceMetric θ c) 1 bot top :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ c : N.ParentChoice, ∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
          N.choiceWeight θ c * limWeight N (N.choiceMetric θ c) 1 bot top := sum_comm
      _ = ∑ c : N.ParentChoice, N.choiceWeight θ c := by
          simp only [← mul_sum, h1, mul_one]
      _ = 1 := sum_choiceWeight hN hθ.isNormalized
  exact ((sum_eq_sum_iff_of_le hle).1 (hg.trans hf.symm) (bot, top) (mem_univ _)).symm

end NoILSLimit

/-! ### The limit -/

variable {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X} {θ : MetricData E}

/-- **Consistency without ILS: the limit** (`cl:no-ils`): "if the species network's branch lengths, measured in
coalescent units, go to `∞`, then the distribution of rooted topological gene trees approaches that of a
hybridization model with no ILS" (lines 2061-2064). With the arc lengths of `θ` multiplied by `t` and its
inheritance probabilities kept (`NoILSLimit.scaleLengths`), the distribution of rooted gene trees under the network
multispecies coalescent with independent inheritance tends to the pure hybridization model `hybridDist N θ` as
`t → ∞`.

The source gives no proof; the argument is the formalization's, in the module docstring: the limit of each history, the
single limit history of each parent choice, and the limit at `ρ = 0` as the mixture over the parent choices
(`NoILSLimit.limWeight_eq_sum_choice`, `NoILSLimit.sum_limWeight_choice_mul`).

The hypotheses. `IsPhylogenetic` is the structure of the network that the histories use. `IsMetric` makes the
lengths nonnegative, so that the transition along each arc converges; it makes the lengths of tree arcs positive, so
that an arc of length `0` enters a reticulation, which has one child; and it makes the inheritance probabilities
nonnegative, one on tree arcs and summing to one at each reticulation, so that the weights of the histories and of
the parent choices are probabilities. `IsBinary` makes at most two
lineages enter an arc, which the coalescent run for an infinite time joins in the one way possible (three would be
resolved at random, where the tree of a parent choice keeps a polytomy), and gives a reticulation one child, so that
at most one lineage reaches it and its choice of parent is that of the hybridization model (two lineages from two
children would take their parents independently). The level-1 condition is not needed. -/
theorem tendsto_geneTreeDist_hybridDist (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hθ : N.IsMetric θ)
    (G : Finset (Finset X)) :
    Tendsto (fun t => geneTreeDist N (NoILSLimit.scaleLengths θ t) 0 G) atTop (𝓝 (hybridDist N θ G)) := by
  have hlim : Tendsto (fun t => geneTreeDist N (NoILSLimit.scaleLengths θ t) 0 G) atTop
      (𝓝 (∑ bot : E → Finset (Finset X), ∑ top : E → Finset (Finset X),
        NoILSLimit.limWeight N θ 0 bot top * kingmanAbsorption (arrivingForest N top N.root) G)) :=
    tendsto_finsetSum _ fun bot _ => tendsto_finsetSum _ fun top _ =>
      (NoILSLimit.tendsto_historyWeight hN (length_nonneg hθ) 0 bot top).mul_const _
  convert hlim using 2
  unfold hybridDist
  calc ∑ c : N.ParentChoice, (if N.displayedClusters c = G then N.choiceWeight θ c else 0)
      = ∑ c : N.ParentChoice, N.choiceWeight θ c * ∑ bot : E → Finset (Finset X),
          ∑ top : E → Finset (Finset X), NoILSLimit.limWeight N (N.choiceMetric θ c) 1 bot top *
            kingmanAbsorption (arrivingForest N top N.root) G := by
        refine sum_congr rfl fun c _ => ?_
        rw [NoILSLimit.sum_limWeight_choice_mul hN hBin hθ c G, mul_ite, mul_one, mul_zero]
    _ = ∑ bot : E → Finset (Finset X), ∑ c : N.ParentChoice, ∑ top : E → Finset (Finset X),
          N.choiceWeight θ c * (NoILSLimit.limWeight N (N.choiceMetric θ c) 1 bot top *
            kingmanAbsorption (arrivingForest N top N.root) G) := by
        simp only [mul_sum]
        exact sum_comm
    _ = _ := by
        refine sum_congr rfl fun bot _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun top _ => ?_
        rw [NoILSLimit.limWeight_eq_sum_choice hN hBin hθ, sum_mul]
        simp only [mul_assoc]

/-- **Consistency without ILS: the limit** (`cl:no-ils`), for the quartet concordance factors: with the arc lengths
of `θ` multiplied by `t → ∞`, the concordance factors of the network multispecies coalescent with independent
inheritance tend to those of the pure hybridization model, `hybridCF N θ`. A finite sum of the limits of
`tendsto_geneTreeDist_hybridDist`. -/
theorem tendsto_nmscCF_hybridCF (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hθ : N.IsMetric θ)
    (s : QuartetTree X) :
    Tendsto (fun t => nmscCF N (NoILSLimit.scaleLengths θ t) 0 s) atTop (𝓝 (hybridCF N θ s)) :=
  tendsto_finsetSum _ fun G _ => by
    split_ifs
    · exact tendsto_geneTreeDist_hybridDist hN hBin hθ G
    · exact tendsto_const_nhds

end Nanuq
