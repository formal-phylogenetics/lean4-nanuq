module

public import Nanuq.SplitSystems.Circular.Defs
public import Nanuq.SplitSystems.Circular.Gambette
public import Nanuq.SplitSystems.Circular.LevelOne
public import Nanuq.SplitSystems.Circular.GroveTrees
public import Nanuq.SplitSystems.GroveBridge
public import Nanuq.SplitSystems.Circular.Minus
public import Nanuq.SplitSystems.Circular.Contracted
public import Nanuq.SplitsGraphs.Lemma25

/-!
# `𝒮(N⁻)` is circular: Corollary 16

"Note that if `N^u` is the undirected network underlying the unrooted network `N⁻`, then `𝒮(N⁻) ⊆ 𝒮(N^u)`. As a
consequence, we obtain the following" (lines 997-1003), by Theorem 15 (Gambette et al. 2012, Theorem 2).

The networks of Gambette et al. have no multiple edges and no blob with fewer than four vertices, so `N^u` is one of them
only when `N⁻` has no 2- or 3-cycle (`not_isLevelOneNetwork_minusUnderlying`). The proof here applies Theorem 15 to the
network `N_c^u` obtained by contracting the 2- and 3-cycles of `N⁻` and suppressing the vertices of degree two, which is
one of them (`isLevelOneNetwork_contractedUnderlying`) and on which `𝒮(N⁻)` is consistent
(`minusSplits_subset_contractedUnderlying`), by the argument of Lemma 25.

* `minusSplits_subset_minusUnderlying` (`cl:minus-sub-u`): `𝒮(N⁻) ⊆ 𝒮(N^u)`, with `N^u` the network `minusUnderlying`
  (`Nanuq/SplitSystems/Circular/Defs.lean`) and the splits of `𝒮(N⁻)` read as those of Gambette et al. through
  `splitToGambette` (`Nanuq/SplitSystems/Circular/Gambette.lean`).
* `minusSplits_subset_contractedUnderlying`: `𝒮(N⁻) ⊆ 𝒮(N_c^u)`; `N_c^u` (`contractedUnderlying`) is a level-1 network
  of Gambette et al. (`isLevelOneNetwork_contractedUnderlying`, `Nanuq/SplitSystems/Circular/LevelOne.lean`).
* `corollary16`: **Corollary 16**, `𝒮(N⁻)` is circular.

The trees of the grove are contained in `N^u` and in `N_c^u` by `CC.exists_contained_of_isDisplayedTree`
(`Nanuq/SplitSystems/Circular/Contained.lean`), with the degrees of `N⁻` (`Nanuq/SplitSystems/Circular/Minus.lean`)
and of `N_c⁻` (`Nanuq/SplitSystems/Circular/Contracted.lean`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open External.Gambette2012
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]


/-- **`𝒮(N⁻) ⊆ 𝒮(N_c^u)`**: each tree of the grove is contained in `N_c^u`, deleting the edges of the 2- and 3-cycles
changing no tree (Lemma 25's argument). By Lemma 25 (`groveOf_contractedMinus`), each tree of the grove is displayed on
`N_c⁻` by Definition 13 as printed, and each side of its splits is a side of a split of a tree contained in `N_c^u`
(`CC.exists_contained_of_isDisplayedTree`), as for `N^u` in `minusSplits_subset_minusUnderlying`: the vertices of
`N_c⁻` have degree at most three (`CC.nodeDegree_tildeGraph_le`). `𝒮(N_c^u)` is a set of splits of Gambette et al., and
the splits of `𝒮(N⁻)` are read as theirs through `splitToGambette`. -/
theorem minusSplits_subset_contractedUnderlying {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : 2 ≤ Fintype.card X) :
    splitToGambette '' (minusSplits N : Set (Split X)) ⊆ (contractedUnderlying hN hX).networkSplits := by
  set S := contractedMinus hN hX
  have hq : 2 ≤ #(univ : Finset X) := by rwa [card_univ]
  have hinj : Function.Injective S.leaf := fun x y h =>
    hN.leaf_injective (Quartet.eq_of_toV_leaf_eq hN (hx := Quartet.isKept_leaf' hN hq (mem_univ y))
      (hv := Quartet.isKept_leaf' hN hq (mem_univ x)) h)
  have hleaf : ∀ x, Allman2023.nodeDegree S.graph (S.leaf x) = 1 := fun x =>
    Quartet.nodeDegree_toV_leaf hN (Quartet.isKept_leaf' hN hq (mem_univ x))
  rintro _ ⟨s, hs, rfl⟩
  simp only [minusSplits, coe_biUnion, Set.mem_iUnion, mem_coe] at hs
  obtain ⟨T, hT, hsT⟩ := hs
  simp only [splitsOf, mem_filter, mem_univ, true_and] at hsT
  obtain ⟨A, hA, hAT⟩ := hsT
  have hT' : T ∈ groveOf S := by
    rw [groveOf_contractedMinus hN hBin hLevel hX]
    exact hT
  have hD : IsDisplayedTree S T := (mem_filter.1 hT').2
  obtain ⟨n, T', hT'', hc, hsplit⟩ := CC.exists_contained_of_isDisplayedTree S hinj hleaf
    (CC.nodeDegree_tildeGraph_le hN hBin hLevel) (Quartet.tildeGraph_isConnected hN hq) hD hAT
  exact ⟨A, hA, n, T', hT'', hc, hsplit⟩

/-! ### Relabelling the vertices of a network -/

section Relabel

variable {W W' : Type*}

/-- An isomorphism of graphs maps the graph with some edges deleted to the graph with their images deleted. -/
private def isoDeleteEdges {G : SimpleGraph W} {G' : SimpleGraph W'} (ι : G ≃g G') (R : Set (Sym2 W)) :
    G.deleteEdges R ≃g G'.deleteEdges (Sym2.map ι '' R) where
  toEquiv := ι.toEquiv
  map_rel_iff' := by
    intro a b
    have hinj : Function.Injective (Sym2.map ι) := Sym2.map.injective ι.injective
    rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj]
    change G'.Adj (ι a) (ι b) ∧ s(ι a, ι b) ∉ Sym2.map ι '' R ↔ G.Adj a b ∧ s(a, b) ∉ R
    rw [ι.map_adj_iff, ← Sym2.map_mk, hinj.mem_set_image]

/-- An isomorphism of graphs maps the bridges to the bridges. -/
private theorem isBridge_map_iff {G : SimpleGraph W} {G' : SimpleGraph W'} (ι : G ≃g G') (e : Sym2 W) :
    G'.IsBridge (Sym2.map ι e) ↔ G.IsBridge e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk, SimpleGraph.isBridge_iff, SimpleGraph.isBridge_iff]
    have : Sym2.map ι '' {s(u, v)} = {s(ι u, ι v)} := by simp
    rw [← this]
    exact not_congr ((isoDeleteEdges ι {s(u, v)}).reachable_iff)

private theorem sym2_map_symm_apply {G : SimpleGraph W} {G' : SimpleGraph W'} (ι : G ≃g G') (e : Sym2 W') :
    Sym2.map ι (Sym2.map ι.symm e) = e := by
  induction e using Sym2.ind with
  | _ a b => simp

private theorem image_bridges {G : SimpleGraph W} {G' : SimpleGraph W'} (ι : G ≃g G') :
    Sym2.map ι '' {e | G.IsBridge e} = {e | G'.IsBridge e} := by
  ext e
  constructor
  · rintro ⟨e, he, rfl⟩
    exact (isBridge_map_iff ι e).2 he
  · intro he
    refine ⟨Sym2.map ι.symm e, ?_, sym2_map_symm_apply ι e⟩
    rw [Set.mem_ofPred_eq, ← isBridge_map_iff ι, sym2_map_symm_apply]
    exact he

variable {M : UnrootedNetwork W X} {M' : UnrootedNetwork W' X}

omit [Fintype X] [DecidableEq X] in
/-- An isomorphism of graphs keeps the blobs. -/
private theorem sameBlob_map_iff (ι : M.graph ≃g M'.graph) (u v : W) :
    M'.SameBlob (ι u) (ι v) ↔ M.SameBlob u v := by
  unfold UnrootedNetwork.SameBlob
  rw [← image_bridges ι]
  exact (isoDeleteEdges ι _).reachable_iff

omit [Fintype X] [DecidableEq X] in
/-- An isomorphism of graphs keeps the degrees. -/
private theorem degree_map [Fintype W] [Fintype W'] (ι : M.graph ≃g M'.graph) (v : W) :
    M'.graph.degree (ι v) = M.graph.degree v := by
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet]
  have : M'.graph.neighborSet (ι v) = ι '' M.graph.neighborSet v := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro h
      exact ⟨ι.symm w, by rwa [← ι.map_adj_iff, ι.apply_symm_apply], ι.apply_symm_apply w⟩
    · rintro ⟨w, hw, rfl⟩
      exact ι.map_adj_iff.2 hw
  rw [this, Set.ncard_image_of_injective _ ι.injective]

omit [Fintype X] [DecidableEq X] in
/-- **An unrooted level-1 network stays one under an isomorphism of its graph that respects the taxa.** -/
private theorem isLevelOneNetwork_map [Fintype W] [Fintype W'] (ι : M.graph ≃g M'.graph)
    (hleaf : ∀ x, ι (M.leaf x) = M'.leaf x) (hM : M.IsLevelOneNetwork) : M'.IsLevelOneNetwork := by
  obtain ⟨⟨hdeg, hinj, hleaves⟩, ⟨R, hR, hT, hRb⟩, hlarge⟩ := hM
  have hι : ∀ w : W', ι (ι.symm w) = w := ι.apply_symm_apply
  refine ⟨⟨fun v => ?_, fun x y hxy => hinj ?_, fun v => ?_⟩, ⟨Sym2.map ι '' R, ?_, ?_, fun v => ?_⟩, ?_⟩
  · rw [← hι v, degree_map ι]
    exact hdeg _
  · rw [← hleaf x, ← hleaf y] at hxy
    exact ι.injective hxy
  · rw [← hι v, degree_map ι, hleaves]
    refine exists_congr fun x => ?_
    rw [← hleaf x]
    exact ι.injective.eq_iff.symm
  · rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ a b => exact ι.map_adj_iff.2 (hR he)
  · exact (isoDeleteEdges ι R).isTree_iff.1 hT
  · rw [← hι v]
    refine le_trans (le_of_eq ?_) (hRb (ι.symm v))
    have : {e ∈ Sym2.map ι '' R | ∀ w ∈ e, M'.SameBlob (ι (ι.symm v)) w} =
        Sym2.map ι '' {e ∈ R | ∀ w ∈ e, M.SameBlob (ι.symm v) w} := by
      ext e'
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hb⟩
        refine ⟨e, ⟨he, fun w hw => ?_⟩, rfl⟩
        rw [← sameBlob_map_iff ι]
        exact hb _ (Sym2.mem_map.2 ⟨w, hw, rfl⟩)
      · rintro ⟨e, ⟨he, hb⟩, rfl⟩
        refine ⟨⟨e, he, rfl⟩, fun w hw => ?_⟩
        obtain ⟨w', hw', rfl⟩ := Sym2.mem_map.1 hw
        exact (sameBlob_map_iff ι _ _).2 (hb w' hw')
    rw [this, Set.ncard_image_of_injective _ (Sym2.map.injective ι.injective)]
  · intro u v huv hb
    rw [← hι u, ← hι v, sameBlob_map_iff ι] at hb
    have huv' : ι.symm u ≠ ι.symm v := fun h => huv (ι.symm.injective h)
    refine le_trans (hlarge _ _ huv' hb) (le_of_eq ?_)
    have : {w | M'.SameBlob u w} = ι '' {w | M.SameBlob (ι.symm u) w} := by
      ext w
      constructor
      · intro hw
        refine ⟨ι.symm w, ?_, hι w⟩
        rw [Set.mem_ofPred_eq, ← sameBlob_map_iff ι, hι, hι]
        exact hw
      · rintro ⟨w, hw, rfl⟩
        rw [Set.mem_ofPred_eq, ← hι u, sameBlob_map_iff ι]
        exact hw
    rw [this, Set.ncard_image_of_injective _ ι.injective]

omit [Fintype X] [DecidableEq X] in
/-- **A tree contained in a network is contained in its image under an isomorphism of its graph that respects the
taxa.** -/
private theorem isContained_map {W'' : Type*} (ι : M.graph ≃g M'.graph) (hleaf : ∀ x, ι (M.leaf x) = M'.leaf x)
    {T : UnrootedNetwork W'' X} (h : M.IsContained T) : M'.IsContained T := by
  obtain ⟨φ, hsurj, hconn, hφleaf, hadj⟩ := h
  have hι : ∀ w : W', ι (ι.symm w) = w := ι.apply_symm_apply
  refine ⟨φ ∘ ι.symm, hsurj.comp ι.symm.surjective, fun t => ?_, fun x => ?_, fun t t' htt' => ?_⟩
  · have hbij : Set.BijOn ι {v | φ v = t} {v | (φ ∘ ι.symm) v = t} := by
      refine ⟨fun v hv => ?_, ι.injective.injOn, fun w hw => ⟨ι.symm w, hw, hι w⟩⟩
      simpa using hv
    exact (ι.induce hbij).connected_iff.1 (hconn t)
  · simp only [Function.comp_apply, ← hleaf x, ι.symm_apply_apply]
    exact hφleaf x
  · obtain ⟨u, v, huv, rfl, rfl⟩ := hadj t t' htt'
    exact ⟨ι u, ι v, ι.map_adj_iff.2 huv, by simp, by simp⟩

/-- `𝒮(N)` grows, or stays, under an isomorphism of the graph that respects the taxa. -/
private theorem networkSplits_subset_map (ι : M.graph ≃g M'.graph) (hleaf : ∀ x, ι (M.leaf x) = M'.leaf x) :
    M.networkSplits ⊆ M'.networkSplits := by
  rintro s ⟨A, hA, n, T, hT, hc, hs⟩
  exact ⟨A, hA, n, T, hT, isContained_map ι hleaf hc, hs⟩

end Relabel

/-- A graph with no vertex of degree two is its graph with the vertices of degree two suppressed. -/
private def suppressIso {W F : Type*} (G : DirectedMultigraph W F) (h : ∀ w, Allman2023.nodeDegree G w ≠ 2) :
    Allman2023.suppressDegreeTwo G ≃g G.toSimpleGraph where
  toEquiv := Equiv.subtypeUnivEquiv h
  map_rel_iff' := by
    intro a b
    have key : ∀ u w : W, Allman2023.ChainLink G u w ↔ G.AdjOn Set.univ u w := by
      intro u w
      constructor
      · rintro ⟨x, hx, hxw⟩
        rcases Relation.ReflTransGen.cases_head hx with rfl | ⟨c, hc, -⟩
        · exact hxw
        · exact absurd hc.2 (h c)
      · exact fun huw => ⟨u, .refl, huw⟩
    have hadj : ∀ u w : W, G.AdjOn Set.univ u w ↔ G.Adj u w ∨ G.Adj w u := by
      intro u w
      constructor
      · rintro ⟨e, -, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        · exact Or.inl ⟨e, h₁, h₂⟩
        · exact Or.inr ⟨e, h₁, h₂⟩
      · rintro (⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩)
        · exact ⟨e, Set.mem_univ _, Or.inl ⟨h₁, h₂⟩⟩
        · exact ⟨e, Set.mem_univ _, Or.inr ⟨h₁, h₂⟩⟩
    change (SimpleGraph.fromRel G.Adj).Adj a.1 b.1 ↔
      (SimpleGraph.fromRel fun u w : {w // Allman2023.nodeDegree G w ≠ 2} => Allman2023.ChainLink G u.1 w.1).Adj a b
    rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, key, key, hadj, hadj]
    simp only [ne_eq, Subtype.ext_iff]
    tauto

/-- **`𝒮(N⁻) ⊆ 𝒮(N^u)`** (`cl:minus-sub-u`, lines 997-998): "Note that if `N^u` is the undirected network underlying
the unrooted network `N⁻`, then `𝒮(N⁻) ⊆ 𝒮(N^u)`". The paper gives no proof. Each tree of the grove is displayed on
`N⁻` by Definition 13 as printed (`isDisplayedTree_semidirected_iff`), and each side of its splits is a side of a split
of a tree contained in `N^u` (`CC.exists_contained_of_isDisplayedTree`): the tree of the edges kept with taxa on both
sides, its vertices of degree two suppressed, onto which the edges kept along a chain of vertices of degree two are
contracted, and the other vertices go to the fiber of a neighbour. `N⁻` has no vertex of degree two
(`CC.nodeDegree_semidirected_cases`), so suppressing them changes nothing. `𝒮(N^u)` is a set of splits of Gambette et
al., and the splits of `𝒮(N⁻)` are read as theirs through `splitToGambette`. -/
theorem minusSplits_subset_minusUnderlying {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : Nontrivial X) :
    splitToGambette '' (minusSplits N : Set (Split X)) ⊆ (minusUnderlying hN hBin hX).networkSplits := by
  have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
  set S := N.semidirected hN hBin hX
  have hcases := CC.nodeDegree_semidirected_cases hNB hX
  have hinj : Function.Injective S.leaf := fun x y h =>
    hN.leaf_injective (congrArg (fun w : SemidirectedVertex hN hX => w.1.1) h)
  have hleaf : ∀ x, Allman2023.nodeDegree S.graph (S.leaf x) = 1 := fun x => by
    rcases hcases (S.leaf x) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd rfl (h x)
  have hdeg : ∀ w, Allman2023.nodeDegree S.graph w ≤ 3 := fun w => by
    rcases hcases w with ⟨h, -⟩ | ⟨h, -⟩ <;> (change Allman2023.nodeDegree S.graph w = _ at h; omega)
  have hne2 : ∀ w, Allman2023.nodeDegree S.graph w ≠ 2 := fun w => by
    rcases hcases w with ⟨h, -⟩ | ⟨h, -⟩ <;> (change Allman2023.nodeDegree S.graph w = _ at h; omega)
  have hconn : S.graph.IsConnected :=
    Allman2023.unrootAt_isConnected (lsaPlus_isPhylogenetic hN hX) (rootTreeArc_spec hN hBin hX).1
      (lsaPlus_outdegree_root hN hBin hX)
  rintro _ ⟨s, hs, rfl⟩
  simp only [minusSplits, coe_biUnion, Set.mem_iUnion, mem_coe] at hs
  obtain ⟨T, hT, hsT⟩ := hs
  simp only [splitsOf, mem_filter, mem_univ, true_and] at hsT
  obtain ⟨A, hA, hAT⟩ := hsT
  have hD := (isDisplayedTree_semidirected_iff hN hBin hLevel hX T).2 hT
  obtain ⟨n, T', hT', hc, hsplit⟩ := CC.exists_contained_of_isDisplayedTree S hinj hleaf hdeg hconn hD hAT
  exact ⟨A, hA, n, T', hT', isContained_map (suppressIso S.graph hne2) (fun _ => rfl) hc, hsplit⟩

/-- **Corollary 16** (`cor:splitcirc`): "If `N⁻` is a level-1 unrooted network, then `𝒮(N⁻)` is circular"
(lines 1001-1003), as a consequence of Theorem 15 and of `𝒮(N⁻) ⊆ 𝒮(N^u)`.

Departure from the paper: Theorem 15 is about the networks of Gambette et al., which have no multiple edges and no blob
with fewer than four vertices, and `N^u` is not one of them when `N⁻` has a 2- or 3-cycle
(`not_isLevelOneNetwork_minusUnderlying`). The proof applies Theorem 15 to `N_c^u`, the network `N⁻` with its 2- and
3-cycles contracted, undirected, with its vertices of degree two suppressed, which is one of them
(`isLevelOneNetwork_contractedUnderlying`) and on which `𝒮(N⁻)` is consistent
(`minusSplits_subset_contractedUnderlying`), its vertices renamed `0, …, n - 1`. On fewer than two taxa there is no
split. -/
theorem corollary16 {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) :
    IsCircular (minusSplits N : Set (Split X)) := by
  by_cases hX : 2 ≤ Fintype.card X
  · let e := Fintype.equivFin {w // Allman2023.nodeDegree (Quartet.tildeGraph N univ) w ≠ 2}
    let G := contractedUnderlying hN hX
    let G' : UnrootedNetwork (Fin _) X := ⟨G.graph.map e.toEmbedding, fun x => e (G.leaf x)⟩
    let ι : G.graph ≃g G'.graph := SimpleGraph.Iso.map e G.graph
    have hleaf : ∀ x, ι (G.leaf x) = G'.leaf x := fun _ => rfl
    refine (isCircularG_iff _).1 ((theorem2 hX _).2 ⟨_, G', ?_, ?_⟩)
    · exact isLevelOneNetwork_map ι hleaf (isLevelOneNetwork_contractedUnderlying hN hBin hLevel hX)
    · exact (minusSplits_subset_contractedUnderlying hN hBin hLevel hX).trans (networkSplits_subset_map ι hleaf)
  · refine ⟨(Fintype.equivFin X).symm, fun s _ => ?_⟩
    exfalso
    obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := s.2
    have hab : a ≠ b := by
      rintro rfl
      exact (Finset.mem_compl.1 hb) ha
    exact hX (Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩)

end Nanuq
