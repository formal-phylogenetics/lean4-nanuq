module

public import Nanuq.SplitSystems.Grove
public import Nanuq.QuartetDistance.Class
public import PhyloNetwork.External.Rhodes2020.Theorem2

/-!
# The quartet weight function of a tree and of a network

The section "Quartet Distance for level-1 networks" (lines 1007-1181): the quartet weights of a binary tree (Rhodes 2020),
and their sum over the grove (Definition 18). `Nanuq/QuartetDistance/Theorem23.lean` has the network analog of
Theorem 17.

* `childSides`, `treeQuartetWeight`: the quartet weight function `w_T` of a binary tree, by the blocks at an edge
  (lines 1017-1031), nonnegative (`treeQuartetWeight_nonneg`); `treeQuartetWeight_eq_quartetWeight`: it is Rhodes's
  `External.Rhodes2020.quartetWeight`.
* `quartetRho`, `theorem17`: **Theorem 17**, in the paper's terms.
* `omegaMinus`, `omegaOf`: **Definition 18**, `ω_{N⁻}`, read on `N⁺` and on a semidirected network; it is nonnegative
  (`omegaMinus_nonneg`).
* `lemma19`: **Lemma 19**, `d_{ω_{N⁻}} = ∑_{T ∈ 𝒢(N⁻)} d_{w_T}`.
* `splitDist_treeQuartetWeight_eq_treeMetric`, `quartetWeight_pos` (`cl:wT-tree-metric`): `d_{w_T}` is a tree metric;
  `splitSupport_treeQuartetWeight`: `supp(w_T) = 𝒮(T)`.
* `treeRho`, `rhoTilde_of_hasQuartetTopology` (`cl:rho-tree`), `rhoTilde_of_hasFourCycleTopology` (`cl:rho-average`):
  `ρ_xy` on a tree, and on a 4-cycle in circular order `a, b, c, d` as the average over the quartet trees `ab|cd` and
  `ad|bc`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype X] [DecidableEq X]

/-! ### The quartet weight function of a tree -/

/-- The blocks on the side `A` of an edge of the tree `T`: the sides of `T` maximal among those properly inside `A`, the
sides of the adjacent edges on that side. On a binary tree there are two, unless `A` is a single taxon. -/
def childSides (T : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  T.filter fun B => B ⊂ A ∧ ¬ ∃ C ∈ T, B ⊂ C ∧ C ⊂ A

/-- **The quartet weight function `w_T`** (`def:tree-quartet-weight`) of a binary tree `T` (lines 1017-1031): an internal
edge `e` with split `X₁ ∪ X₂ | X₃ ∪ X₄` has weight `|X₁||X₂| + |X₃||X₄|`, a pendant edge with split `{a} | X₁ ∪ X₂` has
weight `|X₁||X₂|`, and a split not on `T` has weight `0`. Each side contributes the products of the sizes of its blocks,
two by two; a single taxon has no block. -/
def treeQuartetWeight (T : Finset (Finset X)) (s : Split X) : ℝ :=
  if ∃ A ∈ s.val, A ∈ T then
    ∑ A ∈ s.val, ∑ p ∈ (childSides T A).powersetCard 2, ∏ B ∈ p, (B.card : ℝ)
  else 0

/-- The quartet weights `w_T` are nonnegative: each is a sum of products of sizes of blocks, or `0`. -/
theorem treeQuartetWeight_nonneg (T : Finset (Finset X)) (s : Split X) : 0 ≤ treeQuartetWeight T s := by
  unfold treeQuartetWeight
  split_ifs
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _
  · exact le_rfl

/-! ### Blocks and pairs at a side -/

/-- The sides of a split with side `A` are `A` and `Aᶜ`. -/
private theorem split_val_eq_pair {s : Split X} {A : Finset X} (hA : A ∈ s.val) : s.val = {A, Aᶜ} := by
  obtain ⟨B, -, -, hs⟩ := s.property
  rw [hs] at hA ⊢
  rcases mem_insert.1 hA with rfl | h
  · rfl
  · rw [mem_singleton.1 h, compl_compl, pair_comm]

/-- The child sides of a side `A` of a tree, with `y ∉ A`, are the blocks other than `Aᶜ` of the node at the end of the
edge of `A` on the side `A` (`Phylogenetics.TreeMetric.nodeOfSide`). -/
private theorem nodeOfSide_erase_compl {T : Finset (Finset X)} (hS : IsSplitFamily T) {y : X} {A : Finset X}
    (hA : A ∈ T) (hy : y ∉ A) : (TreeMetric.nodeOfSide T y A).erase Aᶜ = childSides T A := by
  have hnot : Aᶜ ∉ childClusters (rootedAt T y) A := fun h => by
    obtain ⟨t, ht⟩ := hS.compl_nonempty A hA
    exact mem_compl.1 ht ((mem_childClusters.1 h).2.1.1 ht)
  have hmem : ∀ {C : Finset X}, C ∈ T → C ⊂ A → C ∈ rootedAt T y := fun hC hCA =>
    mem_rootedAt.2 (Or.inr (Or.inr ⟨hC, fun h => hy (hCA.1 h)⟩))
  rw [TreeMetric.nodeOfSide, erase_insert hnot]
  ext B
  simp only [mem_childClusters, childSides, mem_filter]
  constructor
  · rintro ⟨hB, hBA, hmax⟩
    refine ⟨TreeMetric.mem_of_mem_rootedAt hB fun h => hy (hBA.1 h), hBA, ?_⟩
    rintro ⟨C, hC, hBC, hCA⟩
    exact hmax C (hmem hC hCA) hBC hCA
  · rintro ⟨hB, hBA, hno⟩
    exact ⟨hmem hB hBA, hBA, fun C hC hBC hCA =>
      hno ⟨C, TreeMetric.mem_of_mem_rootedAt hC fun h => hy (hCA.1 h), hBC, hCA⟩⟩

/-- The pairs of taxa of a side `A` of a tree in distinct blocks (`External.Rhodes2020.sidePairs`) number
`∑_{i<j} |Xᵢ||Xⱼ|` over the blocks `Xᵢ` of `A`, its child sides: by `External.Rhodes2020.sidePairs_compl_block` at the
node at the end of the edge of `A` on the side `A`. A single taxon has no pair and no block. -/
private theorem sidePairs_eq_crossSum {T : Finset (Finset X)} (hS : IsSplitFamily T) {A : Finset X} (hA : A ∈ T) :
    External.Rhodes2020.sidePairs T A = External.Rhodes2020.crossSum (childSides T A) := by
  obtain ⟨y, hy⟩ := hS.compl_nonempty A hA
  rw [mem_compl] at hy
  by_cases h2 : 2 ≤ A.card
  · have hP := TreeMetric.isVertexPartition_nodeOfSide hS hA hy h2
    have h := External.Rhodes2020.sidePairs_compl_block hS hP (B := Aᶜ) (mem_insert_self _ _)
    rw [compl_compl] at h
    rw [h, nodeOfSide_erase_compl hS hA hy]
  · have hp : External.Rhodes2020.sidePairs T A = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ hp => by
        have := card_le_card hp.2.1
        omega)
    have hc : childSides T A = ∅ := filter_eq_empty_iff.2 fun B hB hBA => by
      have := card_lt_card hBA.1
      have := (hS.nonempty B hB).card_pos
      omega
    rw [hp, hc, External.Rhodes2020.crossSum, powersetCard_eq_empty.2 (by simp), sum_empty]

/-- A side with at least two taxa has a pair of taxa in distinct blocks: the node at the end of its edge has at least
three blocks, so the side has at least two. -/
private theorem one_le_sidePairs {T : Finset (Finset X)} (hS : IsSplitFamily T) {A : Finset X} (hA : A ∈ T)
    (h2 : 2 ≤ A.card) : 1 ≤ External.Rhodes2020.sidePairs T A := by
  obtain ⟨y, hy⟩ := hS.compl_nonempty A hA
  rw [mem_compl] at hy
  have hP := TreeMetric.isVertexPartition_nodeOfSide hS hA hy h2
  have hmem : Aᶜ ∈ TreeMetric.nodeOfSide T y A := mem_insert_self _ _
  rw [sidePairs_eq_crossSum hS hA, ← nodeOfSide_erase_compl hS hA hy]
  have hc : 1 < ((TreeMetric.nodeOfSide T y A).erase Aᶜ).card := by
    rw [card_erase_of_mem hmem]
    have := hP.three_le
    omega
  obtain ⟨D₁, hD₁, D₂, hD₂, hne⟩ := one_lt_card.1 hc
  have h₁ := (hS.nonempty D₁ (hP.mem D₁ (mem_of_mem_erase hD₁))).card_pos
  have h₂ := (hS.nonempty D₂ (hP.mem D₂ (mem_of_mem_erase hD₂))).card_pos
  calc 1 ≤ D₁.card * D₂.card := Nat.one_le_iff_ne_zero.2 (by positivity)
    _ = ∏ C ∈ {D₁, D₂}, C.card := (prod_pair hne).symm
    _ ≤ External.Rhodes2020.crossSum ((TreeMetric.nodeOfSide T y A).erase Aᶜ) :=
      single_le_sum (f := fun p : Finset (Finset X) => ∏ C ∈ p, C.card) (fun _ _ => Nat.zero_le _)
        (mem_powersetCard.2 ⟨insert_subset hD₁ (singleton_subset_iff.2 hD₂), card_pair hne⟩)

/-- **The weight `w_T` is Rhodes's quartet weight**: on a binary tree, the weight of the split of a side `A` is
`External.Rhodes2020.quartetWeight T A`, the number of pairs of taxa on each side in distinct blocks. On each side, these
pairs number `∑_{i<j} |Xᵢ||Xⱼ|` over its blocks `Xᵢ`, the child sides (`External.Rhodes2020.sidePairs_compl_block` at the
node at the end of the edge). -/
theorem treeQuartetWeight_eq_quartetWeight {T : Finset (Finset X)} (hT : IsBinaryTree T) {A : Finset X} (hA : A ∈ T)
    {s : Split X} (hs : A ∈ s.val) :
    treeQuartetWeight T s = External.Rhodes2020.quartetWeight T A := by
  obtain ⟨H, hH, hHT, -⟩ := hT
  have hU : IsUnrootedTree T := ⟨H, hH, hHT⟩
  have hS : IsSplitFamily T := hU.isSplitFamily (hU.two_le_card_of_mem hA)
  have hne : A ≠ Aᶜ := fun h => by
    obtain ⟨t, ht⟩ := hS.nonempty A hA
    exact mem_compl.1 (h ▸ ht) ht
  rw [treeQuartetWeight, ite_eq_left ⟨A, hs, hA⟩, split_val_eq_pair hs, sum_pair hne,
    External.Rhodes2020.quartetWeight, sidePairs_eq_crossSum hS hA,
    sidePairs_eq_crossSum hS (hS.compl_mem A hA)]
  simp [External.Rhodes2020.crossSum]

/-- **`d_{w_T}` is a tree metric** (`cl:wT-tree-metric`): "This split weight function then induces `d_{w_T}`, the quartet
distance function on `X`. This distance is a tree metric" (lines 1033-1035): it is the tree metric of `T` with the
weights `w_T` (`Phylogenetics.treeMetric`), positive on every edge when `X` has at least three taxa. The splits not on
`T` have weight `0`, and a split on `T` separating `x` from `y` has exactly one side containing `x` and not `y`. -/
theorem splitDist_treeQuartetWeight_eq_treeMetric {T : Finset (Finset X)} (hT : IsBinaryTree T) (x y : X) :
    splitDist (treeQuartetWeight T) x y = treeMetric T (External.Rhodes2020.quartetWeight T) x y := by
  obtain ⟨H, hH, hHT, -⟩ := id hT
  have hU : IsUnrootedTree T := ⟨H, hH, hHT⟩
  have hsplit : ∀ A ∈ T, IsSplit ({A, Aᶜ} : Finset (Finset X)) := fun A hA =>
    ⟨A, hU.nonempty_of_mem hA, hU.nonempty_of_mem (hU.compl_mem hA), rfl⟩
  unfold splitDist treeMetric
  -- the splits not on `T` have weight `0`
  rw [← sum_filter_of_ne (p := fun s : Split X => ∃ A ∈ s.val, A ∈ T) fun s _ hs => by
    by_contra hno
    exact hs (by rw [treeQuartetWeight, ite_eq_right hno]), filter_filter]
  -- a split on `T` separating `x` from `y` is given by its side containing `x`
  symm
  refine sum_bij (fun A hA => (⟨{A, Aᶜ}, hsplit A (mem_filter.1 hA).1⟩ : Split X)) (fun A hA => ?_)
    (fun A₁ hA₁ A₂ hA₂ he => ?_) (fun s hs => ?_) (fun A hA => ?_)
  · obtain ⟨hAT, hx, hy⟩ := mem_filter.1 hA
    exact mem_filter.2 ⟨mem_univ _, ⟨A, by simp, hx, hy⟩, ⟨A, by simp, hAT⟩⟩
  · have h₁ : A₁ ∈ ({A₂, A₂ᶜ} : Finset (Finset X)) := by
      have he' := congrArg Subtype.val he
      simp only at he'
      rw [← he']
      simp
    rcases mem_insert.1 h₁ with h | h
    · exact h
    · have hx := (mem_filter.1 hA₁).2.1
      rw [mem_singleton.1 h, mem_compl] at hx
      exact absurd (mem_filter.1 hA₂).2.1 hx
  · obtain ⟨-, ⟨A, hAs, hx, hy⟩, ⟨C, hCs, hCT⟩⟩ := mem_filter.1 hs
    have hAT : A ∈ T := by
      rw [split_val_eq_pair hCs] at hAs
      rcases mem_insert.1 hAs with rfl | h
      · exact hCT
      · exact mem_singleton.1 h ▸ hU.compl_mem hCT
    exact ⟨A, mem_filter.2 ⟨hAT, hx, hy⟩, Subtype.ext (split_val_eq_pair hAs).symm⟩
  · exact (treeQuartetWeight_eq_quartetWeight hT (mem_filter.1 hA).1 (by simp)).symm

/-- The weights `w_T` are positive on the edges of a binary tree on at least three taxa (`cl:wT-tree-metric`). One of the
two sides of an edge has at least two taxa; the node at the end of the edge on that side has at least three blocks, so
the side has two blocks at least, and a pair of taxa in distinct blocks. -/
theorem quartetWeight_pos {T : Finset (Finset X)} (hT : IsBinaryTree T) (hX : 3 ≤ Fintype.card X) {A : Finset X}
    (hA : A ∈ T) : 0 < External.Rhodes2020.quartetWeight T A := by
  obtain ⟨H, hH, hHT, -⟩ := hT
  have hU : IsUnrootedTree T := ⟨H, hH, hHT⟩
  have hS : IsSplitFamily T := hU.isSplitFamily (by omega)
  have hcard : A.card + Aᶜ.card = Fintype.card X := card_add_card_compl A
  rw [External.Rhodes2020.quartetWeight]
  by_cases h2 : 2 ≤ A.card
  · have h := one_le_sidePairs hS hA h2
    have h' : (1 : ℝ) ≤ External.Rhodes2020.sidePairs T A := by exact_mod_cast h
    positivity
  · have h := one_le_sidePairs hS (hS.compl_mem A hA) (by omega)
    have h' : (1 : ℝ) ≤ External.Rhodes2020.sidePairs T Aᶜ := by exact_mod_cast h
    positivity

/-- **The support of `w_T`** (`cl:supp-omega`, line 1062): "`supp(w_T) = 𝒮(T)` for each `T`", for a binary tree on at
least three taxa: `w_T` is `0` off the splits of `T`, and positive on them (`quartetWeight_pos`). -/
theorem splitSupport_treeQuartetWeight {T : Finset (Finset X)} (hT : IsBinaryTree T) (hX : 3 ≤ Fintype.card X) :
    splitSupport (treeQuartetWeight T) = splitsOf T := by
  ext s
  simp only [splitSupport, splitsOf, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_contra hno
    exact h (by rw [treeQuartetWeight, ite_eq_right hno])
  · rintro ⟨A, hAs, hAT⟩
    rw [treeQuartetWeight_eq_quartetWeight hT hAT hAs]
    exact (quartetWeight_pos hT hX hAT).ne'

/-- `ρ_xy(q)` of Theorem 17: "`ρ_xy(q) = 1` if `q = xz|yw` separates `x, y`, and `0` otherwise". -/
def quartetRho (s : QuartetTree X) (x y : X) : ℝ := if Separated s x y then 1 else 0

/-- **Theorem 17** (`prop:treequart`), Rhodes 2020, Theorem 2, in the paper's terms: "for an unrooted binary tree `T` on
`X`, and any `x, y ∈ X`, `d_{w_T}(x,y) = 2 ∑_{q on T} ρ_xy(q) + 2n - 4`" (lines 1040-1047), the sum over the quartet trees
that `T` displays. The statement departs from the paper's: as printed, "any `x, y`" (line 1042) includes `x = y`, where
the left side is `0` and the right side `2n - 4`; the theorem is for `x ≠ y`, as in Rhodes 2020 and as the proof of
Theorem 23 uses it ("for `x ≠ y ∈ X`", lines 1145-1146).

The proof is Rhodes's Theorem 2 (`External.Rhodes2020.theorem2`), with `d_{w_T}` the tree metric of Rhodes's weights
(`splitDist_treeQuartetWeight_eq_treeMetric`). A binary tree displays exactly one quartet tree on each set of four taxa
(`IsBinaryTree.exists_displays`, `IsUnrootedTree.displays_unique`): there are no unresolved sets, and the sets of four
taxa counted by Rhodes are those of the displayed quartet trees separating `x` and `y`. -/
theorem theorem17 {T : Finset (Finset X)} (hT : IsBinaryTree T) {x y : X} (hxy : x ≠ y) :
    splitDist (treeQuartetWeight T) x y =
      2 * ∑ s ∈ univ.filter (fun s : QuartetTree X => Displays T s), quartetRho s x y +
        2 * (Fintype.card X : ℝ) - 4 := by
  obtain ⟨H, hH, hHT, -⟩ := id hT
  have hU : IsUnrootedTree T := ⟨H, hH, hHT⟩
  rw [splitDist_treeQuartetWeight_eq_treeMetric hT, External.Rhodes2020.theorem2 hU hxy, quartetDistance,
    ite_eq_right hxy]
  -- the sum of the indicators counts the displayed quartet trees separating `x` and `y`
  have hrho : ∑ s ∈ univ.filter (fun s : QuartetTree X => Displays T s), quartetRho s x y =
      ((univ.filter fun s : QuartetTree X => Displays T s ∧ Separated s x y).card : ℝ) := by
    simp only [quartetRho, sum_boole, filter_filter]
  rw [hrho]
  congr 3
  norm_cast
  -- a binary tree has no unresolved set of four taxa, and displays one quartet tree on each
  refine (card_bij (fun (s : QuartetTree X) _ => s.taxa) (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ he => ?_)
    (fun q hq => ?_)).symm
  · obtain ⟨-, hs, hsep⟩ := mem_filter.1 hs
    simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨s.card_taxa, hsep.1, hsep.2.1, Or.inr ⟨s, hs, rfl, hsep⟩⟩
  · exact hU.displays_unique (mem_filter.1 hs₁).2.1 (mem_filter.1 hs₂).2.1 he
  · simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
    obtain ⟨hq4, -, -, hq⟩ := hq
    rcases hq with hq | ⟨s, hs, rfl, hsep⟩
    · obtain ⟨s, hs, hd⟩ := hT.exists_displays hq4
      exact absurd hd (hq s hs)
    · exact ⟨s, mem_filter.2 ⟨mem_univ _, hs, hsep⟩, rfl⟩

/-! ### Definition 18 and Lemma 19 -/

variable [Fintype V] [Fintype E]

/-- **Definition 18** (`def:netsplitwts`): "the quartet weight function `ω_{N⁻}` is defined by
`ω_{N⁻}(s) = ∑_{T ∈ 𝒢(N⁻)} w_T(s)`" (lines 1054-1060). -/
def omegaMinus (N : RootedNetwork V E X) (s : Split X) : ℝ :=
  ∑ T ∈ grove N, treeQuartetWeight T s

/-- `ω_{N⁻}` is nonnegative, a sum of quartet weights. -/
theorem omegaMinus_nonneg (N : RootedNetwork V E X) (s : Split X) : 0 ≤ omegaMinus N s :=
  sum_nonneg fun T _ => treeQuartetWeight_nonneg T s

/-- `ω` of Definition 18 for a semidirected network, on the grove of Definition 13 as printed. -/
def omegaOf {W F : Type*} (S : SemidirectedNetwork W F X) (s : Split X) : ℝ :=
  ∑ T ∈ groveOf S, treeQuartetWeight T s

/-- **Lemma 19** (`lem:quartet tress`): "`d_{ω_{N⁻}} = ∑_{T ∈ 𝒢(N⁻)} d_{w_T}`" (lines 1068-1079). The paper's proof
exchanges the two sums; it uses nothing of the network. -/
theorem lemma19 (N : RootedNetwork V E X) (x y : X) :
    splitDist (omegaMinus N) x y = ∑ T ∈ grove N, splitDist (treeQuartetWeight T) x y := by
  unfold splitDist omegaMinus
  exact sum_comm

/-! ### `ρ_xy` on trees and on 4-cycles -/

/-- `ρ_xy(T_xyzw)`: `1` when the quartet tree that `T` displays on the taxa `q` separates `x` and `y`, `0` otherwise. -/
def treeRho (T : Finset (Finset X)) (q : Finset X) (x y : X) : ℝ :=
  if ∃ s : QuartetTree X, s.taxa = q ∧ Displays T s ∧ Separated s x y then 1 else 0

omit [Fintype X] [DecidableEq X] in
/-- The quartet topology `ab|cd` is the quartet topology `ba|cd`. -/
private theorem hasQuartetTopology_swap {W : Type*} {T : Allman2023.LabelledGraph W X} {a b c d : X}
    (h : T.HasQuartetTopology a b c d) : T.HasQuartetTopology b a c d := by
  obtain ⟨u, w, hnd, hall, hE⟩ := h
  refine ⟨u, w, ?_, fun v => ?_, ?_⟩
  · refine (List.Perm.nodup_iff ?_).1 hnd
    simp only [List.perm_iff_count]
    intro v
    simp only [List.count_cons, List.count_nil]
    omega
  · have := hall v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · rw [hE]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

omit [Fintype X] [DecidableEq X] in
/-- The quartet topology `ab|cd` is the quartet topology `cd|ab`. -/
private theorem hasQuartetTopology_flip {W : Type*} {T : Allman2023.LabelledGraph W X} {a b c d : X}
    (h : T.HasQuartetTopology a b c d) : T.HasQuartetTopology c d a b := by
  obtain ⟨u, w, hnd, hall, hE⟩ := h
  refine ⟨w, u, ?_, fun v => ?_, ?_⟩
  · refine (List.Perm.nodup_iff ?_).1 hnd
    simp only [List.perm_iff_count]
    intro v
    simp only [List.count_cons, List.count_nil]
    omega
  · have := hall v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · rw [hE]
    ext e
    have h₁ : s(w, u) = s(u, w) := Sym2.eq_swap
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h₁]
    tauto

omit [Fintype X] [DecidableEq X] in
/-- In a graph with the quartet topology `ab|cd`, two distinct taxa among `a, b, c, d` with a common neighbour form a
cherry, `{a, b}` or `{c, d}`. -/
private theorem cherry_of_hasQuartetTopology {W : Type*} {T : Allman2023.LabelledGraph W X} {a b c d : X}
    (h : T.HasQuartetTopology a b c d) {x y : X} (hx : x = a ∨ x = b ∨ x = c ∨ x = d)
    (hy : y = a ∨ y = b ∨ y = c ∨ y = d) (hxy : x ≠ y) {v : W} (hxv : T.graph.Adj (T.leaf x) v)
    (hyv : T.graph.Adj (T.leaf y) v) :
    ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) ∨ ((x = c ∨ x = d) ∧ (y = c ∨ y = d)) := by
  obtain ⟨u, w, hnd, -, hE⟩ := h
  have hmem : ∀ {p r : W}, T.graph.Adj p r → s(p, r) ∈ T.graph.edgeSet := fun h => h
  have h₁ := hmem hxv
  have h₂ := hmem hyv
  rw [hE] at h₁ h₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h₁ h₂
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> grind

/-- `ρ_xy` on a 4-cycle with `x, y` adjacent is `1/2`. -/
private theorem ite_fourCycle_of {W Y : Type*} {T : Allman2023.LabelledGraph W Y} {x y z w : Y}
    (h : Quartet.HasFourCycleTopology T x y z w) :
    (if ∃ z w, Quartet.HasFourCycleTopology T x y z w then (1 / 2 : ℝ) else 1) = 1 / 2 :=
  ite_eq_left ⟨z, w, h⟩

/-- `ρ_xy` with `x, y` not adjacent is not `1/2`. -/
private theorem ite_fourCycle_of_not_adjTaxa {W Y : Type*} {T : Allman2023.LabelledGraph W Y} {x y : Y}
    (h : ¬ Quartet.AdjTaxa T x y) :
    (if ∃ z w, Quartet.HasFourCycleTopology T x y z w then (1 / 2 : ℝ) else 1) = 1 :=
  ite_eq_right fun ⟨_, _, hf⟩ => h hf.adjTaxa

omit [Fintype X] in
/-- **`ρ_xy` on a tree** (`cl:rho-tree`): "In the case `Q_xyzw` is a tree, this definition agrees with that in Theorem 17"
(lines 1110-1111): when `Q̃` has the form of the quartet tree `s`, `ρ_xy(Q̃) = ρ_xy(s)`. A graph with a quartet topology
has no 4-cycle topology, and its quartet topologies `xy|zw` are those with `x, y` a cherry of `s`. -/
theorem rhoTilde_of_hasQuartetTopology {W : Type*} {T : Allman2023.LabelledGraph W X} {a b c d : X}
    (h : T.HasQuartetTopology a b c d) (hq : ({a, b, c, d} : Finset X).card = 4) {x y : X}
    (hx : x ∈ ({a, b, c, d} : Finset X)) (hy : y ∈ ({a, b, c, d} : Finset X)) (hxy : x ≠ y) :
    Quartet.rhoTilde T x y = quartetRho (quartetTree a b c d hq) x y := by
  simp only [mem_insert, mem_singleton] at hx hy
  -- a graph with a quartet topology has no 4-cycle topology
  have hnF : ¬ ∃ z w, Quartet.HasFourCycleTopology T x y z w := fun ⟨_, _, hf⟩ => hf.not_hasQuartetTopology h
  -- its quartet topologies `xy|zw` are those with `x, y` a cherry of `ab|cd`
  have hQ : (∃ z w, T.HasQuartetTopology x y z w) ↔
      ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) ∨ ((x = c ∨ x = d) ∧ (y = c ∨ y = d)) := by
    constructor
    · rintro ⟨z, w, u, v, -, -, hE⟩
      have hadj : ∀ {p r : W}, s(p, r) ∈ T.graph.edgeSet → T.graph.Adj p r := fun h => h
      exact cherry_of_hasQuartetTopology h hx hy hxy (v := u) (hadj (by rw [hE]; simp))
        (hadj (by rw [hE]; simp))
    · rintro (⟨hx', hy'⟩ | ⟨hx', hy'⟩) <;> rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact ⟨_, _, h⟩
        | exact ⟨_, _, hasQuartetTopology_swap h⟩
        | exact ⟨_, _, hasQuartetTopology_flip h⟩
        | exact ⟨_, _, hasQuartetTopology_swap (hasQuartetTopology_flip h)⟩
  have hsep : Separated (quartetTree a b c d hq) x y ↔
      ¬ (((x = a ∨ x = b) ∧ (y = a ∨ y = b)) ∨ ((x = c ∨ x = d) ∧ (y = c ∨ y = d))) := by
    have htx : x ∈ (quartetTree a b c d hq).taxa := by
      rw [quartetTree_taxa]
      simpa only [mem_insert, mem_singleton] using hx
    have hty : y ∈ (quartetTree a b c d hq).taxa := by
      rw [quartetTree_taxa]
      simpa only [mem_insert, mem_singleton] using hy
    simp only [Separated, htx, hty, true_and, quartetTree_val, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, not_or]
  unfold Quartet.rhoTilde quartetRho
  rw [ite_eq_right hnF]
  by_cases hc : ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) ∨ ((x = c ∨ x = d) ∧ (y = c ∨ y = d))
  · rw [ite_eq_left (hQ.2 hc), ite_eq_right fun h' => hsep.1 h' hc]
  · rw [ite_eq_right fun h' => hc (hQ.1 h'), ite_eq_left (hsep.2 hc)]

omit [Fintype X] in
/-- **`ρ_xy` on a 4-cycle is the average over `ab|cd` and `ad|bc`** (`cl:rho-average`): "when `Q̃_xyzw` is a 4-cycle,
`ρ_xy(Q_xyzw)` is the average of the values of `ρ_xy(T)` for `T ∈ 𝒢(Q̃_xyzw)`" (lines 1111-1114). The graph `Q̃` of the
statement is an undirected labelled graph, a 4-cycle with the taxa in circular order `a, b, c, d`; it carries no hybrid
edges, and so no grove. The statement reads `𝒢(Q̃_xyzw)` as the quartet trees `ab|cd` and `ad|bc`, those whose splits
are circular for that order, and averages over these two. The graph has no quartet topology; two adjacent taxa of the
cycle are separated by exactly one of the two trees, and have `ρ_xy = 1/2`; two opposite taxa are separated by both,
and are not adjacent (`Quartet.HasFourCycleTopology.not_adjTaxa`), so `ρ_xy = 1`. -/
theorem rhoTilde_of_hasFourCycleTopology {W : Type*} {T : Allman2023.LabelledGraph W X} {a b c d : X}
    (h : Quartet.HasFourCycleTopology T a b c d) (hq : ({a, b, c, d} : Finset X).card = 4)
    (hq' : ({a, d, b, c} : Finset X).card = 4) {x y : X} (hx : x ∈ ({a, b, c, d} : Finset X))
    (hy : y ∈ ({a, b, c, d} : Finset X)) (hxy : x ≠ y) :
    Quartet.rhoTilde T x y = (quartetRho (quartetTree a b c d hq) x y + quartetRho (quartetTree a d b c hq') x y) / 2 := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := Finset.ne_of_card_four hq
  -- a graph with the 4-cycle topology has no quartet topology
  have hnQ : ¬ ∃ z w, T.HasQuartetTopology x y z w := fun ⟨_, _, hT⟩ => h.not_hasQuartetTopology hT
  -- the 4-cycle read from each taxon, in both directions
  have h₁ := h.rotate
  have h₂ := h₁.rotate
  have h₃ := h₂.rotate
  unfold Quartet.rhoTilde
  rw [ite_eq_right hnQ]
  simp only [mem_insert, mem_singleton] at hx hy
  -- adjacent taxa give `1/2`, opposite taxa `1`
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  any_goals exact absurd rfl hxy
  all_goals first
    | rw [ite_fourCycle_of h] | rw [ite_fourCycle_of h₁] | rw [ite_fourCycle_of h₂]
    | rw [ite_fourCycle_of h₃] | rw [ite_fourCycle_of h.reflect] | rw [ite_fourCycle_of h₁.reflect]
    | rw [ite_fourCycle_of h₂.reflect] | rw [ite_fourCycle_of h₃.reflect]
    | rw [ite_fourCycle_of_not_adjTaxa h.not_adjTaxa] | rw [ite_fourCycle_of_not_adjTaxa h₁.not_adjTaxa]
    | rw [ite_fourCycle_of_not_adjTaxa h₂.not_adjTaxa] | rw [ite_fourCycle_of_not_adjTaxa h₃.not_adjTaxa]
  all_goals simp [quartetRho, Separated, quartetTree_val, quartetTree_taxa, hab, hac, had, hbc, hbd, hcd,
    hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]

end Nanuq
