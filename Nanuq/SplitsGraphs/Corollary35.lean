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

variable {V E : Type*} [Fintype V] [Fintype E]

/-- At `CF`-detectable concordance factors satisfying Proposition 9, the rule gives the network's class of every set of
four taxa: a cut-edge split `s` gives strictly `s`-cut factors, and a 4-cycle distinct factors with the smallest at the
quartet tree it does not display (`Proposition9.cycle_min`). -/
theorem genericClass_eq_networkClass {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {p : QuartetTree X → ℝ} (hd : Allman2023.CFDetectable N p) (h9 : Proposition9 N p)
    {q : Finset X} (hq : q.card = 4) : genericClass p q = networkClass N q := by
  sorry

/-- **The classes of the sets of four taxa determine `𝒮(N⁻)`**: they determine the distance `d_{Q,N⁻}`
(`networkDistance`), which is the distance of the circular weighted split system `2^{-k} ω_{N⁻}` with support `𝒮(N⁻)`
(Theorem 23, Corollary 24), and a circular distance determines its circular weighted split system (lines 939-940,
`External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular`). On two taxa `𝒮(N⁻)` is the single split. -/
theorem minusSplits_eq_of_networkClass_eq {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) {V' E' : Type*} [Fintype V'] [Fintype E'] {N' : RootedNetwork V' E' X}
    (hN' : N'.IsPhylogenetic) (hBin' : N'.IsBinary) (hLevel' : N'.IsLevelOne)
    (h : ∀ q : Finset X, q.card = 4 → networkClass N q = networkClass N' q) : minusSplits N = minusSplits N' := by
  sorry

/-- **Corollary 35** (`cor:netid`): "Under the NMSC model on a level-1 network `N⁺`, for generic parameters, the network
obtained from `N⁻` by suppressing 2- and 3-cycles and undirecting 4-cycles is identifiable" (lines 1652-1656). The
parameters at which the concordance factors of `N` are not `CF`-detectable form a null set
(`External.Allman2023.cfDetectable_generic`); off it, the concordance factors determine the network up to `ReducedIso`:
two binary level-1 networks with valid `CF`-detectable parameters and the same concordance factors have isomorphic
reduced networks.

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
  sorry

end Nanuq
