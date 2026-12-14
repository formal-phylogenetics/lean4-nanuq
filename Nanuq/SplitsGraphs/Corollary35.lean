module

public import Nanuq.SplitsGraphs.Theorem34
public import Nanuq.ConcordanceFactors.Proposition9
public import Nanuq.QuartetDistance.Corollary24
public import Nanuq.External.BandeltDress1992.Theorem3

/-!
# Identifiability of the network: Corollary 35

* `genericClass`: the rule that reads a set of four taxa off its concordance factors at generic parameters: two equal
  entries give the quartet tree of the third, three distinct entries a 4-cycle, given by the smallest.
* `genericClass_eq_networkClass`: at `CF`-detectable concordance factors (`Allman2023.CFDetectable`), the rule gives the
  network's class of every set of four taxa.
* `minusSplits_eq_of_networkClass_eq`: the classes of the sets of four taxa determine `𝒮(N⁻)`.
* `corollary35`: **Corollary 35** (`cor:netid`).

The lemmas prefixed `C35.` are steps of these proofs: `C35.isStrictlyCutAt_unique` (concordance factors are strictly
cut at one quartet tree at most), `C35.eq_of_splitDist_eq` (the uniqueness of Bandelt, Dress 1992 on the splits of the
paper, read through `C35.toBD`), `C35.minusSplits_eq_univ` (on two taxa `𝒮(N⁻)` is the single split).

## The argument, and a gap in the paper's

The paper derives the corollary from Theorem 34 "in reverse" and "in conjunction with previous sections of this paper"
(lines 1648-1650): the concordance factors give the quartet networks `Q̃`, hence the distance `d_{Q,N⁻}` (Definition
22), hence `𝒮(N⁻)` (Corollary 24 and the uniqueness of a circular decomposition, lines 939-940), hence the frontier of a
frontier-minimal splits graph (Theorem 34), which determines `N⁻` up to its 2- and 3-cycles and the hybrid nodes of its
4-cycles. The previous sections tell a quartet tree from a 4-cycle by whether the concordance factor is tree-like
(Definition 8 and Proposition 9), which fails on an open set of parameters: a quartet network with a `3₂`-cycle has a
tree `Q̃` and may have a concordance factor that is not tree-like (Figure 5, lines 752-815). The first step holds by the
rule of Baños 2019: the concordance factors of a quartet network with a cut-edge split are equal on the two other
quartet trees for all parameters, and different on the third for generic parameters; those of a 4-cycle are distinct for
generic parameters (`External.Allman2023.cfDetectable_generic`, the `CF`-detectability of Allman et al. 2023), with the
smallest at the quartet tree that the 4-cycle does not display (Proposition 9 (3)). Departure from the paper: the
quartet networks are read by this rule, which the paper does not state.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The rule for generic parameters** (Baños 2019): on the set of four taxa `q`, the concordance factors `p` give the
quartet tree `s` when they are strictly `s`-cut (equal on the two other quartet trees on `q`, different on `s`), a
4-cycle when the three entries are distinct, given by the quartet tree of smallest entry, whose cherries are the taxa
opposite on the cycle (`QuartetClass.cycle`), and the star tree otherwise. -/
def genericClass (p : QuartetTree X → ℝ) (q : Finset X) : QuartetClass X :=
  if h : ∃ s ∈ treesOn q, Allman2023.IsStrictlyCutAt p s then .tree h.choose
  else if h' : ∃ s ∈ treesOn q, IsStrictMin p s then .cycle h'.choose
  else .star

/-- The concordance factors are strictly cut at one quartet tree on a set of four taxa at most: strictly cut at `s` and
at `s' ≠ s`, the third quartet tree `t` would have `p t = p s'` (both alternatives of `s`) and `p s = p t` (both
alternatives of `s'`), while `p s ≠ p s'`. -/
theorem C35.isStrictlyCutAt_unique {p : QuartetTree X → ℝ} {s s' : QuartetTree X}
    (h : Allman2023.IsStrictlyCutAt p s) (h' : Allman2023.IsStrictlyCutAt p s') (hq : s.taxa = s'.taxa) : s = s' := by
  by_contra hne
  have hs' : s' ∈ s.alternatives := QuartetTree.mem_alternatives.2 ⟨hq.symm, Ne.symm hne⟩
  have hs : s ∈ s'.alternatives := QuartetTree.mem_alternatives.2 ⟨hq, hne⟩
  -- the third quartet tree on the taxa of `s`
  obtain ⟨t, ht, hts'⟩ : ∃ t ∈ s.alternatives, t ≠ s' := by
    obtain ⟨r₁, r₂, hr, ha⟩ := QuartetTests.QuartetTree.exists_alternatives s
    by_cases h₁ : r₁ = s'
    · exact ⟨r₂, by rw [ha]; simp, fun h₂ => hr (h₁.trans h₂.symm)⟩
    · exact ⟨r₁, by rw [ha]; simp, h₁⟩
  obtain ⟨htt, -⟩ := QuartetTree.mem_alternatives.1 ht
  have ht' : t ∈ s'.alternatives := QuartetTree.mem_alternatives.2 ⟨htt.trans hq, hts'⟩
  exact h.1 s' hs' ((h'.2 s hs t ht').trans (h.2 t ht s' hs')).symm

/-- Non-cut concordance factors on the set of four taxa `q` are strictly cut at no quartet tree on `q`: the two
alternatives of such a tree are distinct quartet trees on `q` with equal entries. -/
theorem C35.not_isStrictlyCutAt_of_isNonCut {p : QuartetTree X → ℝ} {q : Finset X} (h : Allman2023.IsNonCut p q)
    {s : QuartetTree X} (hs : s ∈ treesOn q) : ¬ Allman2023.IsStrictlyCutAt p s := by
  intro hc
  obtain ⟨r₁, r₂, hr, ha⟩ := QuartetTests.QuartetTree.exists_alternatives s
  have h₁ : r₁ ∈ s.alternatives := by rw [ha]; simp
  have h₂ : r₂ ∈ s.alternatives := by rw [ha]; simp
  have hq₁ : r₁ ∈ treesOn q := mem_treesOn.2 ((QuartetTree.mem_alternatives.1 h₁).1.trans (mem_treesOn.1 hs))
  have hq₂ : r₂ ∈ treesOn q := mem_treesOn.2 ((QuartetTree.mem_alternatives.1 h₂).1.trans (mem_treesOn.1 hs))
  exact h r₁ hq₁ r₂ hq₂ hr (hc.2 r₁ h₁ r₂ h₂)

/-! ### The splits of Bandelt and Dress -/

/-- The splits of the paper (lines 899-900) are those of Bandelt, Dress 1992: the unordered pairs `{A, Aᶜ}` of two
nonempty complementary sets of taxa. -/
def C35.toBD : Split X ≃ External.BandeltDress1992.Split X where
  toFun s := ⟨s.val, s.property⟩
  invFun s := ⟨s.val, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The distance `d_ω` of the paper is that of Bandelt and Dress: a split separates `x` and `y` exactly when its split
metric `δ_S(x, y)` is `1`. -/
theorem C35.splitDist_eq (ω : Split X → ℝ) :
    splitDist ω = External.BandeltDress1992.splitDist (ω ∘ C35.toBD.symm) := by
  funext x y
  unfold splitDist External.BandeltDress1992.splitDist External.BandeltDress1992.splitMetric
  rw [sum_filter]
  exact Fintype.sum_equiv C35.toBD _ _ fun s => by
    simp only [Function.comp_apply, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero]
    exact if_congr Iff.rfl rfl rfl

/-- **A circular weighted split system of the paper (Definition 12) has a circular support in the sense of Bandelt and
Dress**: for the circular ordering `x_1, …, x_n`, the polygon with the vertices `x_n, x_1, …, x_{n-1}` in this order
has the interval `{x_p, …, x_q}`, `q < n`, of Definition 11 as a run of consecutive vertices other than the first. -/
theorem C35.isCircular_of_isCircularWeighted {ω : Split X → ℝ} (hω : IsCircularWeighted ω) :
    External.BandeltDress1992.IsCircular {S | (ω ∘ C35.toBD.symm) S ≠ 0} := by
  obtain ⟨σ, hσ⟩ := hω
  set L := List.ofFn σ with hL
  have hLn : L.length = Fintype.card X := List.length_ofFn
  refine ⟨L.rotate (Fintype.card X - 1), List.nodup_rotate.2 (List.nodup_ofFn.2 σ.injective),
    fun x => List.mem_rotate.2 (List.mem_ofFn.2 ⟨σ.symm x, σ.apply_symm_apply x⟩), fun S hS => ?_⟩
  have hs : C35.toBD.symm S ∈ (splitSupport ω : Set (Split X)) := mem_coe.2 (mem_filter.2 ⟨mem_univ _, hS⟩)
  obtain ⟨p, q, hpq, hq, hpqS⟩ := hσ _ hs
  -- the run `x_p, …, x_q` of the vertices after the first
  set Θ := (L.rotate (Fintype.card X - 1)).tail
  have hΘn : Θ.length = Fintype.card X - 1 := by simp [Θ, hLn]
  have hΘ : ∀ k (hk : k < Θ.length), Θ[k] = σ ⟨k, by omega⟩ := by
    intro k hk
    simp only [Θ, List.getElem_tail, List.getElem_rotate, hL, List.getElem_ofFn, List.length_ofFn]
    congr 2
    rw [show k + 1 + (Fintype.card X - 1) = k + Fintype.card X by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  set R := (Θ.drop p).take (q + 1 - p)
  have hRn : R.length = q + 1 - p := by simp only [R, List.length_take, List.length_drop, hΘn]; omega
  refine ⟨R, ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix, fun h => ?_, ?_⟩
  · have := congrArg List.length h
    rw [hRn, List.length_nil] at this
    omega
  · have heq : R.toFinset = orderInterval σ p q := by
      ext x
      simp only [List.mem_toFinset, List.mem_iff_getElem, orderInterval, mem_filter, mem_univ, true_and, hRn]
      constructor
      · rintro ⟨k, hk, rfl⟩
        simp only [R, List.getElem_take, List.getElem_drop]
        rw [hΘ _ (by omega), Equiv.symm_apply_apply]
        simp only
        omega
      · rintro ⟨h₁, h₂⟩
        refine ⟨(σ.symm x : ℕ) - p, by omega, ?_⟩
        simp only [R, List.getElem_take, List.getElem_drop]
        rw [hΘ _ (by omega)]
        conv_rhs => rw [← σ.apply_symm_apply x]
        congr 1
        ext
        simp only
        omega
    rw [heq]
    exact hpqS

/-- **A circular distance determines its circular weighted split system** (`cl:circular-unique`, lines 939-940): Bandelt
and Dress's uniqueness (`External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular`) on the splits of the paper. -/
theorem C35.eq_of_splitDist_eq {ω₁ ω₂ : Split X → ℝ} (h₁ : IsWeightedSplitSystem ω₁) (h₂ : IsWeightedSplitSystem ω₂)
    (hc₁ : IsCircularWeighted ω₁) (hc₂ : IsCircularWeighted ω₂) (h : splitDist ω₁ = splitDist ω₂) : ω₁ = ω₂ := by
  have := External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular (w₁ := ω₁ ∘ C35.toBD.symm)
    (w₂ := ω₂ ∘ C35.toBD.symm) (fun S => h₁ _) (fun S => h₂ _)
    (C35.isCircular_of_isCircularWeighted hc₁) (C35.isCircular_of_isCircularWeighted hc₂)
    (by rw [← C35.splitDist_eq, ← C35.splitDist_eq, h])
  funext s
  simpa using congrFun this (C35.toBD s)

/-- On two taxa there is a single split, `{a}|{b}`: the sides of a split are nonempty and complementary, so each holds
one taxon. -/
theorem C35.split_eq_of_card_eq_two (hX : Fintype.card X = 2) (s t : Split X) : s = t := by
  obtain ⟨A, hA, hAc, hs⟩ := s.property
  obtain ⟨B, hB, hBc, ht⟩ := t.property
  have hc : ∀ C : Finset X, C.Nonempty → Cᶜ.Nonempty → C.card = 1 := by
    intro C hC hCc
    have h₁ := card_pos.2 hC
    have h₂ := card_pos.2 hCc
    rw [card_compl, hX] at h₂
    omega
  obtain ⟨u, rfl⟩ := card_eq_one.1 (hc A hA hAc)
  obtain ⟨w, rfl⟩ := card_eq_one.1 (hc B hB hBc)
  apply Subtype.ext
  rw [hs, ht]
  by_cases huw : u = w
  · rw [huw]
  · have hwu : ({w} : Finset X) = {u}ᶜ := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · rw [mem_singleton.1 hz, mem_compl, mem_singleton]
        exact Ne.symm huw
      · rw [card_compl, hX, card_singleton, card_singleton]
    rw [hwu, compl_compl, pair_comm]

variable {V E : Type*} [Fintype V] [Fintype E]

set_option linter.unusedVariables false in
/-- At `CF`-detectable concordance factors satisfying Proposition 9, the rule gives the network's class of every set of
four taxa: a cut-edge split `s` gives strictly `s`-cut factors, and a 4-cycle distinct factors with the smallest at the
quartet tree it does not display (`Proposition9.cycle_min`). -/
theorem genericClass_eq_networkClass {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {p : QuartetTree X → ℝ} (hd : Allman2023.CFDetectable N p) (h9 : Proposition9 N p)
    {q : Finset X} (hq : q.card = 4) : genericClass p q = networkClass N q := by
  unfold genericClass networkClass
  by_cases ht : ∃ s ∈ treesOn q, InducedCutSplit N s
  · -- a cut-edge split `s`: the factors are strictly `s`-cut, and at no other quartet tree
    have hc : Allman2023.IsStrictlyCutAt p ht.choose := hd.cut _ ht.choose_spec.2
    have hg : ∃ s ∈ treesOn q, Allman2023.IsStrictlyCutAt p s := ⟨_, ht.choose_spec.1, hc⟩
    rw [dite_eq_left hg, dite_eq_left ht]
    exact congrArg QuartetClass.tree (C35.isStrictlyCutAt_unique hg.choose_spec.2 hc
      ((mem_treesOn.1 hg.choose_spec.1).trans (mem_treesOn.1 ht.choose_spec.1).symm))
  · -- a 4-cycle: the factors are distinct, with the strict minimum at the quartet tree it does not display
    have hg : ¬ ∃ s ∈ treesOn q, Allman2023.IsStrictlyCutAt p s := fun ⟨s, hs, hsc⟩ =>
      C35.not_isStrictlyCutAt_of_isNonCut (hd.blob q hq ht) hs hsc
    have hcy := h9.cycle_exists q hq ht
    have hnt : ¬ IsTreelike N hcy.choose.taxa := by
      rw [mem_treesOn.1 hcy.choose_spec.1]
      exact ht
    have hmin : IsStrictMin p hcy.choose := h9.cycle_min _ hnt hcy.choose_spec.2.1
    have hm : ∃ s ∈ treesOn q, IsStrictMin p s := ⟨_, hcy.choose_spec.1, hmin⟩
    rw [dite_eq_right hg, dite_eq_right ht, dite_eq_left hm, dite_eq_left hcy]
    exact congrArg QuartetClass.cycle (hm.choose_spec.2.unique hmin
      ((mem_treesOn.1 hm.choose_spec.1).trans (mem_treesOn.1 hcy.choose_spec.1).symm))

/-- **On two taxa `𝒮(N⁻)` holds the single split**: it is not empty, as otherwise the weighting `0`, with support
`𝒮(N⁻)` and the distance `0` that `d_{Q,N⁻}` is on two taxa, would satisfy Corollary 24, which fails there
(`not_corollary24_of_card_eq_two`). -/
theorem C35.minusSplits_eq_univ {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : Fintype.card X = 2) : minusSplits N = univ := by
  rcases (minusSplits N).eq_empty_or_nonempty with he | ⟨s, hs⟩
  · refine absurd ⟨0, ⟨fun _ => le_rfl, ?_⟩, ?_⟩ (not_corollary24_of_card_eq_two hN hBin hLevel hX)
    · rw [he]
      exact filter_false_of_mem fun _ _ => not_not.2 rfl
    · funext x y
      have hzero : splitDist (0 : Split X → ℝ) x y = 0 := sum_eq_zero fun _ _ => rfl
      rw [hzero, Quartet.sourceDistance]
      split_ifs with hxy
      · rfl
      · have hempty : univ.filter (fun q : Finset X => q.card = 4 ∧ x ∈ q ∧ y ∈ q) = ∅ :=
          filter_eq_empty_iff.2 fun q _ hq => by
            have := card_le_univ q
            omega
        rw [hempty, sum_empty, hX]
        norm_num
  · exact eq_univ_of_forall fun t => C35.split_eq_of_card_eq_two hX s t ▸ hs

/-- **The classes of the sets of four taxa determine `𝒮(N⁻)`**: they determine the distance `d_{Q,N⁻}`
(`networkDistance`), which is the distance of the circular weighted split system `2^{-k} ω_{N⁻}` with support `𝒮(N⁻)`
(Theorem 23, Corollary 24), and a circular distance determines its circular weighted split system (lines 939-940,
`External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular`). On two taxa `𝒮(N⁻)` is the single split. -/
theorem minusSplits_eq_of_networkClass_eq {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {V' E' : Type*} [Fintype V'] [Fintype E'] {N' : RootedNetwork V' E' X}
    (hN' : N'.IsPhylogenetic) (hBin' : N'.IsBinary) (hLevel' : N'.IsLevelOne)
    (h : ∀ q : Finset X, q.card = 4 → networkClass N q = networkClass N' q) : minusSplits N = minusSplits N' := by
  by_cases hX : Fintype.card X = 2
  · rw [C35.minusSplits_eq_univ hN hBin hLevel hX, C35.minusSplits_eq_univ hN' hBin' hLevel' hX]
  -- the classes give `d_{Q,N⁻}`, the distance of a circular weighting with support `𝒮(N⁻)`
  have hd : networkDistance N = networkDistance N' := nanuqDistance_congr h
  obtain ⟨ω, hωm, hωc, hωd⟩ := corollary24 hN hBin hLevel hX
  obtain ⟨ω', hωm', hωc', hωd'⟩ := corollary24 hN' hBin' hLevel' hX
  have hdist : splitDist ω = splitDist ω' := by
    funext x y
    rw [← congrFun₂ hωd x y, ← congrFun₂ hωd' x y, ← Quartet.networkDistance_eq_sourceDistance hN hBin hLevel,
      ← Quartet.networkDistance_eq_sourceDistance hN' hBin' hLevel', hd]
  -- the circular distance determines the weighting, hence its support
  rw [← hωm.2, ← hωm'.2, C35.eq_of_splitDist_eq hωm.1 hωm'.1 hωc hωc' hdist]

/-- **Corollary 35** (`cor:netid`): "Under the NMSC model on a level-1 network `N⁺`, for generic parameters, the network
obtained from `N⁻` by suppressing 2- and 3-cycles and undirecting 4-cycles is identifiable" (lines 1652-1656). The
parameters at which the concordance factors of `N` are not `CF`-detectable form a null set
(`External.Allman2023.cfDetectable_generic`); off it, the concordance factors determine the network up to `ReducedIso`:
two binary level-1 networks with valid `CF`-detectable parameters and the same concordance factors have isomorphic
reduced networks.

Both networks carry `CF`-detectable parameters: this is generic identifiability in its symmetric form, a generic point
of `N` against a generic point of `N'`. The one-sided form, with any valid parameters `θ'` on `N'`, is false. On an
open set of parameters, a quartet network with a `3₂`-cycle, whose class is a quartet tree, has concordance factors
equal on two quartet trees and smaller on the third (Figure 5); these are the concordance factors of a 4-cycle at
particular parameters, equal on its two displayed quartet trees, which are not `CF`-detectable: "concordance factors
arising from quartet networks with a `3₂`-cycle coincide with CFs for particular parameter choices for `4₁`-cycle
networks" (lines 743-745).

The proof: the rule `genericClass` reads the classes of the sets of four taxa off the concordance factors
(`genericClass_eq_networkClass`, with Proposition 9, `proposition9`), which determine `𝒮(N⁻)`
(`minusSplits_eq_of_networkClass_eq`); a frontier-minimal splits graph for it exists (`exists_isFrontierMinimal`,
Corollary 16), its frontier is the graph of Theorem 34 of both networks (`theorem34`), and Theorem 34 in reverse
(`reverse_interp`) gives the isomorphism. Departure from the paper: the quartet networks are read by the rule for
generic parameters (see the module docstring). -/
theorem corollary35 {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 2 ≤ Fintype.card X) :
    IsGenericNull N {θ | N.IsMetric θ ∧ ¬ Allman2023.CFDetectable N (nmscCF N θ 0)} ∧
      ∀ {V' E' : Type*} [Fintype V'] [Fintype E'] {N' : RootedNetwork V' E' X} (hN' : N'.IsPhylogenetic),
        N'.IsBinary → N'.IsLevelOne → ∀ (θ : MetricData E) (θ' : MetricData E'), N.IsMetric θ → N'.IsMetric θ' →
          Allman2023.CFDetectable N (nmscCF N θ 0) → Allman2023.CFDetectable N' (nmscCF N' θ' 0) →
          nmscCF N θ 0 = nmscCF N' θ' 0 → ReducedIso hN hN' hX := by
  refine ⟨External.Allman2023.cfDetectable_generic hN hBin, ?_⟩
  intro V' E' _ _ N' hN' hBin' hLevel' θ θ' hθ hθ' hd hd' hp
  -- the concordance factors give the classes of the sets of four taxa, the same for both networks
  have hcl : ∀ q : Finset X, q.card = 4 → networkClass N q = networkClass N' q := fun q hq => by
    rw [← genericClass_eq_networkClass hN hBin hLevel hd (proposition9 hN hBin hLevel hθ ⟨le_rfl, zero_le_one⟩) hq,
      ← genericClass_eq_networkClass hN' hBin' hLevel' hd' (proposition9 hN' hBin' hLevel' hθ' ⟨le_rfl, zero_le_one⟩)
        hq, hp]
  -- hence the same `𝒮(N⁻)`, and a frontier-minimal splits graph for it
  have hS := minusSplits_eq_of_networkClass_eq hN hBin hLevel hN' hBin' hLevel' hcl
  obtain ⟨n, G, σ, lab, D, hmin⟩ := exists_isFrontierMinimal hX (corollary16 hN hBin hLevel)
  have hmin' : IsFrontierMinimal (minusSplits N' : Set (Split X)) G σ lab D := by
    rw [← hS]
    exact hmin
  -- its frontier is the graph of Theorem 34 of either network, the taxa on the frontier
  obtain ⟨φ, hφ⟩ := theorem34 hN hBin hLevel hX hmin
  obtain ⟨φ', hφ'⟩ := theorem34 hN' hBin' hLevel' hX hmin'
  refine (reverse_interp hN hBin hLevel hX hN' hBin' hLevel').1 ⟨φ.symm.trans φ', fun x => ?_⟩
  have hx : lab x ∈ (D.boundary D.outerFace).verts := hmin.1.outerLabelled x
  rw [RelIso.trans_apply, ← hφ x hx, RelIso.symm_apply_apply, hφ' x hx]

end Nanuq
