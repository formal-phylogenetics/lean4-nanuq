module

public import Nanuq.ConcordanceFactors.Proposition9
public import Nanuq.QuartetDistance.Theorem23

/-!
# NANUQ without incomplete lineage sorting

The source, after the proof of Theorem 36 (lines 2057-2066): "Although we do not give a formal proof here, NANUQ
remains statistically consistent even in the absence of incomplete lineage sorting. Informally, one can 'turn off' ILS
in the multispecies coalescent model by shrinking all population sizes on the species network. Equivalently, if the
species network's branch lengths, measured in coalescent units, go to `∞`, then the distribution of rooted topological
gene trees approaches that of a hybridization model with no ILS. One can thus establish consistency either by taking
appropriate limits in the argument above, or by analyzing quartet concordance factors for the pure hybridization model
directly."

The source gives no proof. The argument here is the second route it names, analyzing the quartet concordance factors
of the pure hybridization model directly. The limit of the remark's second sentence, the distribution of gene trees
under the network multispecies coalescent tending to that of the pure hybridization model as the branch lengths grow,
is `tendsto_geneTreeDist_hybridDist` in `Nanuq/Algorithm/NoILSLimit.lean`.

## Main results

* `hybridDist`: the pure hybridization model. Each non-root vertex takes one parent, independently, with the
  inheritance probabilities, and the gene tree is the tree displayed by this choice of parents (the library's
  `ParentChoice`, `choiceWeight` and `displayedClusters`). `isDist_hybridDist`: it is a distribution.
* `hybridCF`: its quartet concordance factors. `hybridCF_of_networkClass_eq_tree`: on a set of four taxa whose class is
  the quartet tree `s`, they are `1` at `s` and `0` elsewhere. `hybridCF_of_networkClass_eq_cycle`: on a set whose class
  is a 4-cycle, they are `0` at the quartet tree that the grove does not display and positive at the two others.
* `theorem36_noILS`: the conclusion of Theorem 36 under this model, on a binary level-1 metric phylogenetic network,
  with no condition on `3₂`-cycles or on the centroid: the classes of Step 2 and the distance of Step 3.
* `theorem36_full_noILS`, in `Nanuq/Algorithm/NoILSFull.lean`: the same carried through Steps 4 and 5 and the reading
  of the output by Theorem 34, as `theorem36_full` does under the network multispecies coalescent.

## The argument

On a quartet tree `s` of a cut-edge split every displayed tree displays `s`, so the concordance factor is `(1, 0, 0)`.
On a 4-cycle the quartet tree `s` that the grove does not display is displayed by no tree of a parent choice
(`NoILS.groveDisplays_of_displays`), and the two others by choices of positive probability, so the concordance factor
is `(0, p, 1 - p)` with `0 < p < 1`. The first is on the tree-like half-line of `s`, at its end; the second is off the
three half-lines, its smallest entry being strict. Neither is the centroid. A `3₂`-cycle has a cut-edge split
(`isTreelike_of_hasThreeTwoCycle`), so it gives the first pattern.

The limit lemmas of Theorem 36 assume positive concordance factors only in the T3 test on a tree-like concordance
factor (`tendsto_maxCount_t3`). At `(1, 0, 0)` the counts are `(m, 0, 0)` with probability one, and there the statistic
of the T3 test is `0`, so that its p-value is at least `P(χ²₁ > 0) / 2`
(`NoILS.tendsto_maxCount_t3_of_displayCF_eq_one`). The star test, the rejection of the T3 test off its null with the
levels of `exists_levels`, and the selection of the topology of least count use no positivity, and they apply as they
are.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset Filter Topology
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The T3 test at a concordance factor `(1, 0, 0)` -/

namespace NoILS

section Sample

variable {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)}

omit [Fintype X] [DecidableEq X] in
/-- An event that holds whenever all the draws have positive probability has probability one. -/
theorem iidProb_eq_one_of_support (hd : IsDist dist) {n : ℕ} {Ev : (Fin n → Γ) → Prop}
    (h : ∀ ω : Fin n → Γ, (∀ i, dist (ω i) ≠ 0) → Ev ω) : iidProb dist n Ev = 1 := by
  rw [← iidProb_true hd n]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hEv : Ev ω
  · simp [hEv]
  · have hz : ∃ i, dist (ω i) = 0 := by
      by_contra hne
      push Not at hne
      exact hEv (h ω hne)
    obtain ⟨i, hi⟩ := hz
    rw [ite_eq_right hEv, ite_eq_left trivial, Finset.prod_eq_zero (f := fun i => dist (ω i)) (mem_univ i) hi]

omit [Fintype X] in
/-- A quartet tree of concordance factor one is displayed by every gene tree of positive probability. -/
theorem displays_of_displayCF_eq_one (hd : IsDist dist) {s : QuartetTree X} (h1 : displayCF dist sides s = 1)
    {g : Γ} (hg : dist g ≠ 0) : Displays (sides g) s := by
  have hsplit : ∀ g, dist g = (if Displays (sides g) s then dist g else 0) +
      (if Displays (sides g) s then 0 else dist g) := fun g => by split_ifs <;> simp
  have hsum : ∑ g, (if Displays (sides g) s then 0 else dist g) = 0 := by
    have h := hd.2
    rw [Finset.sum_congr rfl fun g _ => hsplit g, Finset.sum_add_distrib] at h
    unfold displayCF at h1
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => by split_ifs <;> simp [hd.1 g]).1 hsum g (mem_univ g)
  by_contra hn
  exact hg (by simpa [hn] using hz)

/-- **The T3 test at a concordance factor `(1, 0, 0)`.** If every gene tree of positive probability displays `s`, the
counts are `(m, 0, 0)` with probability one. Then the topology of largest count is `s`, the statistic of the T3 test is
`0`, and its p-value is at least `P(χ²₁ > 0) / 2`, so that at levels `α_n → 0` the test does not reject. This is
`tendsto_maxCount_t3` at the boundary of the simplex, where its hypothesis of positive concordance factors fails. -/
theorem tendsto_maxCount_t3_of_displayCF_eq_one (hd : IsDist dist) (hs : QuartetTests.DisplaysOne dist sides)
    {s : QuartetTree X} (h1 : displayCF dist sides s = 1) {α : ℕ → ℝ} (hα₀ : Tendsto α atTop (𝓝 0))
    {mlT : (QuartetTree X → ℝ) → Finset X → QuartetTree X} (hmlT : IsMaxCountSelection mlT) :
    Tendsto (fun n => iidProb dist n fun ω =>
      mlT (quartetCount sides ω) s.taxa = s ∧ α n ≤ t3PValue (quartetCount sides ω) s) atTop (𝓝 1) := by
  set δ : ℝ := 1 / 2 * chiSqOneTail (10 * 0)
  have hδ₀ : 0 < δ := mul_pos (by norm_num) (QuartetTests.chiSqOneTail_pos _)
  -- on the support, `s` is displayed and its alternatives are not
  have hdisp : ∀ g, dist g ≠ 0 → Displays (sides g) s := fun g hg => displays_of_displayCF_eq_one hd h1 hg
  have hnot : ∀ g, dist g ≠ 0 → ∀ r ∈ s.alternatives, ¬ Displays (sides g) r := by
    intro g hg r hr hdr
    obtain ⟨u, -, hu⟩ := hs g hg s.taxa s.card_taxa
    have h₁ := hu s ⟨QuartetTests.mem_treesOn_taxa s, hdisp g hg⟩
    have h₂ := hu r ⟨QuartetTests.mem_treesOn_taxa_of_mem_alternatives hr, hdr⟩
    exact (QuartetTree.mem_alternatives.1 hr).2 (h₂.trans h₁.symm)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hα₀.eventually (gt_mem_nhds hδ₀)] with n hn hαn
  refine (iidProb_eq_one_of_support hd fun ω hω => ?_).symm
  set c := quartetCount sides ω with hc
  have hc0 : ∀ r, 0 ≤ c r := QuartetTests.quartetCount_nonneg ω
  have hcs : c s = n := by
    rw [hc, quartetCount, Finset.filter_true_of_mem fun i _ => hdisp _ (hω i)]
    simp
  have hcr : ∀ r ∈ s.alternatives, c r = 0 := by
    intro r hr
    rw [hc, quartetCount, Finset.filter_false_of_mem fun i _ => hnot _ (hω i) r hr]
    simp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · obtain ⟨hm, hmax⟩ := hmlT c s.taxa s.card_taxa
    by_contra hne
    have halt : mlT c s.taxa ∈ s.alternatives := QuartetTree.mem_alternatives.2 ⟨mem_treesOn.1 hm, hne⟩
    have hle := hmax s (QuartetTests.mem_treesOn_taxa s)
    rw [hcs, hcr _ halt] at hle
    linarith
  · have hsum : ∑ r ∈ s.alternatives, c r = 0 := Finset.sum_eq_zero hcr
    have ht1 : t1Stat c s = 0 := by
      have hle : (∑ r ∈ s.alternatives, c r) / 2 ≤ c s := by rw [hsum, hcs, zero_div]; positivity
      rw [t1Stat, ite_eq_left hle, lineStat, hsum, Finset.sum_eq_zero fun r hr => by rw [hcr r hr, zero_mul]]
      simp
    have ht3 : t3Stat c s.taxa = 0 :=
      le_antisymm ((QuartetTests.t3Stat_le_t1Stat c (QuartetTests.mem_treesOn_taxa s)).trans ht1.le)
        (QuartetTests.t3Stat_nonneg hc0 s.card_taxa)
    have hp := QuartetTests.half_chiSqOneTail_le_t3PValue hc0 s
    rw [ht3] at hp
    exact hαn.le.trans hp

end Sample

end NoILS

/-! ### The pure hybridization model -/

section Model

variable {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X} {θ : MetricData E}

/-- **Consistency without ILS** (`cl:no-ils`): "a hybridization model with no ILS" (lines 2063-2064). Each non-root
vertex takes one parent arc, independently, with its inheritance probability (`choiceWeight`, a tree vertex taking its
only parent with probability one), and the rooted gene tree is the tree displayed by the choice of parents
(`displayedClusters`), given by its clusters as in `geneTreeDist`. -/
def hybridDist (N : RootedNetwork V E X) (θ : MetricData E) (G : Finset (Finset X)) : ℝ :=
  ∑ c : N.ParentChoice, if N.displayedClusters c = G then N.choiceWeight θ c else 0

/-- **Consistency without ILS** (`cl:no-ils`): the quartet concordance factor of the quartet tree `s` under the pure
hybridization model, the probability that a gene tree displays `s`. Parallel to `nmscCF`. -/
def hybridCF (N : RootedNetwork V E X) (θ : MetricData E) (s : QuartetTree X) : ℝ :=
  ∑ G : Finset (Finset X), if Displays (unroot G) s then hybridDist N θ G else 0

omit [Fintype X] [DecidableEq X] in
/-- On a metric network every parent choice has positive probability, every arc having positive inheritance
probability (`NMSC.inheritance_pos`). -/
theorem NoILS.choiceWeight_pos (hθ : N.IsMetric θ) (c : N.ParentChoice) : 0 < N.choiceWeight θ c :=
  Finset.prod_pos fun _ _ => NMSC.inheritance_pos hθ _

/-- **Consistency without ILS** (`cl:no-ils`): the pure hybridization model is a distribution on rooted gene trees. -/
theorem isDist_hybridDist (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) : IsDist (hybridDist N θ) := by
  refine ⟨fun G => Finset.sum_nonneg fun c _ => ?_, ?_⟩
  · split_ifs
    · exact (NoILS.choiceWeight_pos hθ c).le
    · exact le_rfl
  · unfold hybridDist
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_choiceWeight hN hθ.isNormalized

/-- The concordance factor as a sum over the parent choices whose tree displays the quartet tree. -/
theorem hybridCF_eq (N : RootedNetwork V E X) (θ : MetricData E) (s : QuartetTree X) :
    hybridCF N θ s = ∑ c : N.ParentChoice, if Displays (N.displayedSides c) s then N.choiceWeight θ c else 0 := by
  unfold hybridCF hybridDist
  calc ∑ G : Finset (Finset X), (if Displays (unroot G) s then
          ∑ c : N.ParentChoice, (if N.displayedClusters c = G then N.choiceWeight θ c else 0) else 0)
      = ∑ G : Finset (Finset X), ∑ c : N.ParentChoice,
          (if N.displayedClusters c = G then (if Displays (unroot G) s then N.choiceWeight θ c else 0) else 0) := by
        refine Finset.sum_congr rfl fun G _ => ?_
        split_ifs with h
        · exact Finset.sum_congr rfl fun c _ => by split_ifs <;> rfl
        · exact (Finset.sum_eq_zero fun c _ => by split_ifs <;> rfl).symm
    _ = ∑ c : N.ParentChoice, ∑ G : Finset (Finset X),
          (if N.displayedClusters c = G then (if Displays (unroot G) s then N.choiceWeight θ c else 0) else 0) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        rfl

/-- The pure hybridization model on a binary level-1 network gives binary gene trees: the trees of the grove are binary
(`isBinaryTree_of_mem_grove`). So each displays one quartet tree on each set of four taxa. -/
theorem displaysOne_hybridDist [Nonempty X] (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) :
    QuartetTests.DisplaysOne (hybridDist N θ) (unroot (L := X)) := by
  intro G hG q hq
  obtain ⟨c, hc⟩ : ∃ c : N.ParentChoice, N.displayedClusters c = G := by
    by_contra hne
    push Not at hne
    exact hG (Finset.sum_eq_zero fun c _ => ite_eq_right (hne c))
  have hsides : unroot G = N.displayedSides c := by rw [← hc]; rfl
  rw [hsides]
  have hbin := isBinaryTree_of_mem_grove hN hBin hLevel (mem_image_of_mem N.displayedSides (mem_univ c))
  obtain ⟨s, hs, hd⟩ := hbin.exists_displays hq
  refine ⟨s, ⟨hs, hd⟩, fun s' h' => ?_⟩
  exact (isUnrootedTree_displayedSides hN c).displays_unique h'.2 hd
    ((mem_treesOn.1 h'.1).trans (mem_treesOn.1 hs).symm)

/-! ### The concordance factors -/

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Along the arcs kept by a parent choice, a vertex below the chosen parent `e` of a vertex is reached from the root
only through `e`: the arcs kept form a tree. -/
private theorem not_reachesOff_insert (hN : N.IsPhylogenetic) (c : N.ParentChoice) (v : {v : V // v ≠ N.root})
    {w : V} (hw : N.ReachesOff (N.deletedArcs c) v.val w) :
    ¬ N.ReachesOff (insert (c v).val (N.deletedArcs c)) N.root w := by
  have hv : N.graph.target (c v).val = v.val := (c v).property
  rw [← hv] at hw
  induction hw with
  | refl =>
    intro hr
    obtain ⟨f, hf, hft, -⟩ := hr.exists_last (target_ne_root_of_isPhylogenetic hN _).symm
    have hfD : f ∉ N.deletedArcs c := fun h => hf (Set.mem_insert_of_mem _ h)
    have hfe : f ≠ (c v).val := fun h => hf (h ▸ Set.mem_insert _ _)
    exact hfe (eq_of_notMem_deletedArcs hN hfD (notMem_deletedArcs_choice c v) hft)
  | @tail b w _ hstep ih =>
    intro hr
    obtain ⟨g, hg, hgs, hgt⟩ := hstep
    obtain ⟨f, hf, hft, hfr⟩ := hr.exists_last (hgt ▸ target_ne_root_of_isPhylogenetic hN g).symm
    have hfD : f ∉ N.deletedArcs c := fun h => hf (Set.mem_insert_of_mem _ h)
    have hfg : f = g := eq_of_notMem_deletedArcs hN hfD hg (hft.trans hgt.symm)
    rw [hfg, hgs] at hfr
    exact ih hfr

omit [Fintype E] in
/-- **A quartet tree displayed by the tree of a parent choice is displayed by the grove.** Its split is given by a
cluster of the choice, the cluster of a non-root vertex `v`; with the arcs left out by the choice deleted, the arc kept
above `v` dominates the taxa of the cluster, and no other taxon is below it. The converse is
`Allman2023.InPassing.displays_displayedSides_of_splitOffAt`. -/
theorem NoILS.groveDisplays_of_displays (hN : N.IsPhylogenetic) (c : N.ParentChoice)
    {s : QuartetTree X} (h : Displays (N.displayedSides c) s) : GroveDisplays N s := by
  obtain ⟨A, hA, hAs⟩ := h
  -- a cluster `C` of the choice, with `C ∩ s.taxa` a cherry of `s`
  obtain ⟨C, hC, hCu, hCs⟩ : ∃ C ∈ N.displayedClusters c, C ≠ univ ∧ C ∩ s.taxa ∈ s.val := by
    rcases mem_unroot.1 hA with ⟨hA, hAu⟩ | ⟨hA, hAu⟩
    · exact ⟨A, hA, hAu, hAs⟩
    · refine ⟨Aᶜ, hA, hAu, ?_⟩
      have := s.sdiff_mem hAs
      have he : s.taxa \ (A ∩ s.taxa) = Aᶜ ∩ s.taxa := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
        tauto
      rwa [he] at this
  obtain ⟨-, v, rfl⟩ := mem_displayedClusters.1 hC
  have hv : v ≠ N.root := by
    rintro rfl
    refine hCu (eq_univ_of_forall fun x => mem_displayedCluster.2 ?_)
    exact (isDeletion_deletedArcs hN c).root_reachesOff hN _
  set P := N.displayedCluster c v ∩ s.taxa
  refine ⟨N.deletedArcs c, isDeletion_deletedArcs hN c,
    fun f g hf hg hfg => eq_of_notMem_deletedArcs hN hf hg hfg, (c ⟨v, hv⟩).val, P, hCs, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ N.displayedCluster c v := (mem_inter.1 (Finset.mem_coe.1 hx)).1
    exact not_reachesOff_insert hN c ⟨v, hv⟩ (mem_displayedCluster.1 hx')
  · rintro x hx ⟨-, hr⟩
    obtain ⟨hxq, hxP⟩ := mem_sdiff.1 (Finset.mem_coe.1 hx)
    rw [(c ⟨v, hv⟩).property] at hr
    exact hxP (mem_inter.2 ⟨mem_displayedCluster.2 hr, hxq⟩)

/-- A quartet tree that the grove displays has positive concordance factor: the trees of the parent choices leaving out
the deleted arcs display it, and they have positive probability. -/
theorem NoILS.hybridCF_pos_of_groveDisplays (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    {s : QuartetTree X} (h : GroveDisplays N s) : 0 < hybridCF N θ s := by
  obtain ⟨D, hD, -, e, hse⟩ := h
  obtain ⟨c, hc⟩ := Allman2023.InPassing.exists_parentChoice hD
  have hdc := Allman2023.InPassing.displays_displayedSides_of_splitOffAt hN c hc hse
  rw [hybridCF_eq]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun c : N.ParentChoice =>
    if Displays (N.displayedSides c) s then N.choiceWeight θ c else 0)
    (fun c' _ => by split_ifs; exacts [(NoILS.choiceWeight_pos hθ c').le, le_rfl]) (mem_univ c))
  simp only [ite_eq_left hdc]
  exact NoILS.choiceWeight_pos hθ c

/-- **Consistency without ILS** (`cl:no-ils`), the concordance factors on a set of four taxa whose class is a quartet
tree `s`: `s` is the split of a cut edge of the induced network, every tree of a parent choice displays it
(`displays_displayedSides_of_inducedCutSplit`), so that the concordance factor is `1` at `s` and `0` at the two other
quartet trees. -/
theorem hybridCF_of_networkClass_eq_tree [Nonempty X] (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ) {q : Finset X}
    {s : QuartetTree X} (h : networkClass N q = .tree s) :
    ∀ r ∈ treesOn q, hybridCF N θ r = if r = s then 1 else 0 := by
  obtain ⟨hsq, hcut⟩ : s ∈ treesOn q ∧ InducedCutSplit N s := by
    unfold networkClass at h
    split_ifs at h with h₁
    cases h
    exact h₁.choose_spec
  have hall : ∀ c : N.ParentChoice, Displays (N.displayedSides c) s := fun c =>
    displays_displayedSides_of_inducedCutSplit hN c hcut
  intro r hr
  rw [hybridCF_eq]
  split_ifs with hrs
  · subst hrs
    simp only [hall, ↓reduceIte]
    exact sum_choiceWeight hN hθ.isNormalized
  · refine Finset.sum_eq_zero fun c _ => ite_eq_right fun hd => hrs ?_
    exact (isUnrootedTree_displayedSides hN c).displays_unique hd (hall c)
      ((mem_treesOn.1 hr).trans (mem_treesOn.1 hsq).symm)

/-- **Consistency without ILS** (`cl:no-ils`), the concordance factors on a set of four taxa whose class is a 4-cycle:
the quartet tree `s` of the class is displayed by no tree of a parent choice (`NoILS.groveDisplays_of_displays`), and
the two others are displayed by the grove (`exists_two_displayed`), so by choices of positive probability. The
concordance factor is `0` at `s` and positive at the two others. -/
theorem hybridCF_of_networkClass_eq_cycle (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hθ : N.IsMetric θ) {q : Finset X} (hq : q.card = 4) {s : QuartetTree X} (h : networkClass N q = .cycle s) :
    hybridCF N θ s = 0 ∧ ∀ r ∈ s.alternatives, 0 < hybridCF N θ r := by
  obtain ⟨hnt, hsq, hng⟩ : ¬ IsTreelike N q ∧ s ∈ treesOn q ∧ ¬ GroveDisplays N s := by
    unfold networkClass at h
    split_ifs at h with h₁ h₂
    cases h
    exact ⟨h₁, h₂.choose_spec.1, h₂.choose_spec.2.1⟩
  refine ⟨?_, fun r hr => ?_⟩
  · rw [hybridCF_eq]
    exact Finset.sum_eq_zero fun c _ => ite_eq_right fun hd => hng (NoILS.groveDisplays_of_displays hN c hd)
  · obtain ⟨s₁, s₂, hs₁, hs₂, hne, hg₁, hg₂, -, -⟩ := exists_two_displayed hN hBin hLevel hq hnt
    have hst : s.taxa = q := mem_treesOn.1 hsq
    have hs1 : s ≠ s₁ := fun h' => hng (h' ▸ hg₁)
    have hs2 : s ≠ s₂ := fun h' => hng (h' ▸ hg₂)
    obtain ⟨r₁, r₂, -, ha⟩ := QuartetTests.QuartetTree.exists_alternatives s
    have hm₁ : s₁ ∈ s.alternatives := QuartetTree.mem_alternatives.2 ⟨hs₁.trans hst.symm, hs1.symm⟩
    have hm₂ : s₂ ∈ s.alternatives := QuartetTree.mem_alternatives.2 ⟨hs₂.trans hst.symm, hs2.symm⟩
    rw [ha] at hr hm₁ hm₂
    simp only [mem_insert, mem_singleton] at hr hm₁ hm₂
    have hcases : r = s₁ ∨ r = s₂ := by grind
    rcases hcases with rfl | rfl
    · exact NoILS.hybridCF_pos_of_groveDisplays hN hθ hg₁
    · exact NoILS.hybridCF_pos_of_groveDisplays hN hθ hg₂

end Model

/-! ### Theorem 36 without incomplete lineage sorting -/

section Consistency

variable {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X} {θ : MetricData E}

/-- **Consistency without ILS** (`cl:no-ils`), on one set of four taxa: Step 2 gives the network's class with
probability tending to one, for levels `α_n → 0` that reject off the null of the T3 test and a fixed level `β`. On a
quartet tree `s` the concordance factor is `(1, 0, 0)` (`hybridCF_of_networkClass_eq_tree`): the star test rejects
(`tendsto_starPValue_lt`), and the T3 test does not, at the topology of largest count
(`NoILS.tendsto_maxCount_t3_of_displayCF_eq_one`). On a 4-cycle it is `(0, p, 1 - p)` with `0 < p < 1`
(`hybridCF_of_networkClass_eq_cycle`): the star test rejects, the T3 test rejects since the smallest entry is strict,
and the topology of least count is the class (`tendsto_minCount`). -/
theorem NoILS.tendsto_classify_eq_networkClass [Nonempty X] (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hθ : N.IsMetric θ) {α : ℕ → ℝ} (hα₀ : Tendsto α atTop (𝓝 0))
    (hrej : RejectsOffNull (hybridDist N θ) unroot α) {β : ℝ} (hβ : 0 < β)
    {mlT mlC : (QuartetTree X → ℝ) → Finset X → QuartetTree X} (hmlT : IsMaxCountSelection mlT)
    (hmlC : IsMinCountSelection mlC) {q : Finset X} (hq : q.card = 4) :
    Tendsto (fun n => iidProb (hybridDist N θ) n fun ω =>
      classify mlT mlC (α n) β (quartetCount unroot ω) q = networkClass N q) atTop (𝓝 1) := by
  have hd := isDist_hybridDist hN hθ
  have hs := displaysOne_hybridDist (θ := θ) hN hBin hLevel
  have hcf : ∀ r, displayCF (hybridDist N θ) unroot r = hybridCF N θ r := fun _ => rfl
  have hclass := networkClass_isClassOn N q
  have hstar := fun (hoff : ¬ ∀ r ∈ treesOn q, displayCF (hybridDist N θ) unroot r = 1 / 3) =>
    tendsto_starPValue_lt hd hs hq hoff (β := fun _ => β) (fun _ => hβ) (tendsto_log_const_div β)
  rcases hcl : networkClass N q with _ | s | s
  · exact absurd hcl (networkClass_ne_star_of_binary hN hBin hLevel hq)
  · rw [hcl] at hclass
    have hsq : s ∈ treesOn q := hclass
    have h1 : displayCF (hybridDist N θ) unroot s = 1 := by
      rw [hcf, hybridCF_of_networkClass_eq_tree hN hθ hcl s hsq, ite_eq_left rfl]
    have hoff : ¬ ∀ r ∈ treesOn q, displayCF (hybridDist N θ) unroot r = 1 / 3 := fun hall => by
      have := hall s hsq
      rw [h1] at this
      norm_num at this
    have hst : s.taxa = q := mem_treesOn.1 hsq
    subst hst
    refine tendsto_iidProb_of_imp hd (Eventually.of_forall fun n ω hω => ?_)
      (tendsto_iidProb_and hd (hstar hoff) (NoILS.tendsto_maxCount_t3_of_displayCF_eq_one hd hs h1 hα₀ hmlT))
    obtain ⟨h₁, h₂, h₃⟩ := hω
    rw [classify, ite_eq_right (not_le.2 h₁), h₂, ite_eq_left h₃]
  · rw [hcl] at hclass
    have hsq : s ∈ treesOn q := hclass
    obtain ⟨h0, hpos⟩ := hybridCF_of_networkClass_eq_cycle (θ := θ) hN hBin hLevel hθ hq hcl
    have hmin : IsStrictMin (displayCF (hybridDist N θ) unroot) s := fun r hr => by
      rw [hcf, hcf, h0]
      exact hpos r hr
    have hoff : ¬ ∀ r ∈ treesOn q, displayCF (hybridDist N θ) unroot r = 1 / 3 := fun hall => by
      have := hall s hsq
      rw [hcf, h0] at this
      norm_num at this
    have hst : s.taxa = q := mem_treesOn.1 hsq
    subst hst
    refine tendsto_iidProb_of_imp hd (Eventually.of_forall fun n ω hω => ?_)
      (tendsto_iidProb_and hd (hstar hoff)
        (tendsto_iidProb_and hd (hrej _ hq (Quartet.not_isT3Null_of_isStrictMin hmin))
          (tendsto_minCount hd hmin hmlC)))
    obtain ⟨h₁, h₂, h₃⟩ := hω
    rw [classify, ite_eq_right (not_le.2 h₁), ite_eq_right (not_le.2 (h₂ _ (hmlT _ _ hq).1)), h₃]

/-- **Consistency without ILS** (`cl:no-ils`): "NANUQ remains statistically consistent even in the absence of
incomplete lineage sorting" (lines 2057-2059). The conclusion of `theorem36`, for gene trees from the pure hybridization
model (`hybridDist`) on a binary level-1 metric phylogenetic network: there are levels `0 < α_m < 1` with `α_m → 0`
such that for any `0 < β < 1` the classes of Step 2 and the distance of Step 3 are those of the network, with
probability tending to one. Steps 4 and 5 follow from the distance as under the coalescent: `theorem36_full_noILS`.

The source gives no proof, and names two routes. The argument here is the second, "analyzing quartet concordance
factors for the pure hybridization model directly" (lines 2065-2066): the concordance factors are `(1, 0, 0)` on a
quartet tree and `(0, p, 1 - p)`, `0 < p < 1`, on a 4-cycle (`hybridCF_of_networkClass_eq_tree`,
`hybridCF_of_networkClass_eq_cycle`), and the tests of Step 2 give the class on each
(`NoILS.tendsto_classify_eq_networkClass`), with the levels `α_m` of `exists_levels`.

`theorem36` has two more hypotheses, which are not needed here. The condition on `3₂`-cycles makes their concordance
factors tree-like under the coalescent; here a `3₂`-cycle has a cut-edge split (`isTreelike_of_hasThreeTwoCycle`), and
every gene tree displays it. The centroid is not a concordance factor of this model. The binary and level-1 hypotheses
give binary gene trees (`displaysOne_hybridDist`) and the two quartet trees that the grove displays on a 4-cycle
(`exists_two_displayed`). Of the parameters `θ` only the inheritance probabilities enter: positive, and summing to one
at each reticulation. -/
theorem theorem36_noILS [Nonempty X] (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hθ : N.IsMetric θ) :
    ∃ α : ℕ → ℝ, (∀ m, 0 < α m) ∧ (∀ m, 1 ≤ m → α m < 1) ∧ Tendsto α atTop (𝓝 0) ∧
      ∀ β : ℝ, 0 < β → β < 1 → ∀ mlT mlC : (QuartetTree X → ℝ) → Finset X → QuartetTree X,
        IsMaxCountSelection mlT → IsMinCountSelection mlC →
        Tendsto (fun m => iidProb (hybridDist N θ) m fun ω =>
          (∀ q : Finset X, q.card = 4 → classify mlT mlC (α m) β (quartetCount unroot ω) q = networkClass N q) ∧
            nanuqDistance (classify mlT mlC (α m) β (quartetCount unroot ω)) = networkDistance N)
          atTop (𝓝 1) := by
  have hd := isDist_hybridDist hN hθ
  obtain ⟨α, hα₀, hαpos, hαlt, hrej⟩ := exists_levels hd (displaysOne_hybridDist (θ := θ) hN hBin hLevel)
  refine ⟨α, hαpos, hαlt, hα₀, fun β hβ _ mlT mlC hmlT hmlC => ?_⟩
  refine tendsto_iidProb_of_imp hd (Eventually.of_forall fun m ω hω => ?_)
    (tendsto_iidProb_forall hd (ι := {q : Finset X // q.card = 4})
      (fun q m ω => classify mlT mlC (α m) β (quartetCount unroot ω) q.val = networkClass N q.val)
      fun q => NoILS.tendsto_classify_eq_networkClass hN hBin hLevel hθ hα₀ hrej hβ hmlT hmlC q.property)
  have hall : ∀ q : Finset X, q.card = 4 →
      classify mlT mlC (α m) β (quartetCount unroot ω) q = networkClass N q := fun q hq => hω ⟨q, hq⟩
  exact ⟨hall, nanuqDistance_congr hall⟩

end Consistency

end Nanuq
