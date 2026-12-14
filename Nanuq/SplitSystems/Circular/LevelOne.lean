module

public import Nanuq.SplitSystems.Circular.Defs
public import Nanuq.SplitSystems.GroveBridge
public import Nanuq.SplitSystems.Circular.Minus
public import Nanuq.SplitSystems.Circular.Contracted
public import Nanuq.SplitSystems.Circular.Kept
public import Nanuq.SplitSystems.Circular.LevelOne.Tilde

/-!
# `N_c^u` is a network of Gambette et al., and `N^u` is not when `N⁻` has a 2- or 3-cycle

The networks of Gambette et al. 2012 have no multiple edges and no blob with fewer than four vertices.

* `isLevelOneNetwork_contractedUnderlying`: `N_c^u` is an unrooted level-1 network of Gambette et al. The blobs of
  `N_c⁻` are the cycles of `N⁻` with at least four vertices of degree three
  (`Nanuq/SplitSystems/Circular/LevelOne/Tilde.lean`), and suppressing the vertices of degree two of such a graph gives
  a level-1 network (`Nanuq/SplitSystems/Circular/LevelOne/Suppressed.lean`), read along the chains of vertices of
  degree two (`Nanuq/SplitSystems/Circular/LevelOne/Chains.lean`).
* `not_isLevelOneNetwork_minusUnderlying`: `N^u` is not, when `N⁻` has a 2- or 3-cycle (the gap in the proof of
  Corollary 16, lines 997-1003). The bridges and blobs of the simple graph of a multigraph come from those of the
  multigraph (`LO.isBridge_toSimpleGraph`, `LO.walks_of_reachable_deleteBridges`, `LO.not_isBridge_toSimpleGraph`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open External.Gambette2012
open scoped Classical

namespace Nanuq

namespace LO

section SimpleOfMulti

variable {W F : Type*} (D : DirectedMultigraph W F)

/-- **A bridge of a multigraph is a bridge of its simple graph**: no other edge crosses the cut that only it
crosses. -/
theorem isBridge_toSimpleGraph {f : F} (hf : D.underlying.IsBridge f) :
    D.toSimpleGraph.IsBridge s(D.source f, D.target f) := by
  obtain ⟨S, hS⟩ := (D.isBridge_iff f).1 hf
  rw [SimpleGraph.isBridge_iff]
  intro hr
  have key : ∀ a b, (D.toSimpleGraph.deleteEdges {s(D.source f, D.target f)}).Adj a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hab
    rw [SimpleGraph.deleteEdges_adj] at hab
    obtain ⟨hadj, hne⟩ := hab
    rw [DirectedMultigraph.toSimpleGraph, SimpleGraph.fromRel_adj] at hadj
    by_contra hc
    obtain ⟨-, ⟨g, hgs, hgt⟩ | ⟨g, hgs, hgt⟩⟩ := hadj
    · have hg : D.Crosses g S := by
        unfold DirectedMultigraph.Crosses
        rw [hgs, hgt]
        tauto
      rw [(hS g).1 hg] at hgs hgt
      exact hne (by rw [Set.mem_singleton_iff, ← hgs, ← hgt])
    · have hg : D.Crosses g S := by
        unfold DirectedMultigraph.Crosses
        rw [hgs, hgt]
        tauto
      rw [(hS g).1 hg] at hgs hgt
      exact hne (by rw [Set.mem_singleton_iff, ← hgs, ← hgt, Sym2.eq_swap])
  have hc := (hS f).2 rfl
  have := mem_iff_of_reachable key hr
  unfold DirectedMultigraph.Crosses at hc
  tauto

/-- **Two vertices in one blob of the simple graph of a multigraph are in one blob of the multigraph**: a bridge of
the multigraph is one of the simple graph. -/
theorem walks_of_reachable_deleteBridges {u v : W}
    (h : (D.toSimpleGraph.deleteEdges {e | D.toSimpleGraph.IsBridge e}).Reachable u v) :
    D.Walks {e | ¬ D.underlying.IsBridge e} u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    rw [SimpleGraph.deleteEdges_adj] at hab
    obtain ⟨hadj, hnb⟩ := hab
    rw [DirectedMultigraph.toSimpleGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, ⟨g, hgs, hgt⟩ | ⟨g, hgs, hgt⟩⟩ := hadj
    · refine ih.tail ⟨g, fun hg => hnb ?_, Or.inl ⟨hgs, hgt⟩⟩
      have := isBridge_toSimpleGraph D hg
      rwa [hgs, hgt] at this
    · refine ih.tail ⟨g, fun hg => hnb ?_, Or.inr ⟨hgs, hgt⟩⟩
      have := isBridge_toSimpleGraph D hg
      rwa [hgs, hgt, Sym2.eq_swap] at this

/-- **An arc that is not a bridge, and the only arc between its ends, gives an edge of the simple graph that is not a
bridge**: a walk avoiding it avoids the edge. -/
theorem not_isBridge_toSimpleGraph {f : F} (hf : ¬ D.underlying.IsBridge f)
    (huniq : ∀ g, (D.source g = D.source f ∧ D.target g = D.target f) ∨
      (D.source g = D.target f ∧ D.target g = D.source f) → g = f) :
    ¬ D.toSimpleGraph.IsBridge s(D.source f, D.target f) := by
  rw [SimpleGraph.isBridge_iff, not_not]
  have hw : D.Walks {f}ᶜ (D.source f) (D.target f) := by
    by_contra hw
    exact hf ((D.isBridge_iff_not_walks_delete f).2 hw)
  suffices key : ∀ v, D.Walks {f}ᶜ (D.source f) v →
      (D.toSimpleGraph.deleteEdges {s(D.source f, D.target f)}).Reachable (D.source f) v from key _ hw
  intro v hv
  induction hv with
  | refl => exact .refl _
  | @tail a b _ hab ih =>
    refine ih.trans ?_
    obtain ⟨g, hgf, hl⟩ := hab
    by_cases hab' : a = b
    · subst hab'
      exact .refl _
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.deleteEdges_adj, DirectedMultigraph.toSimpleGraph, SimpleGraph.fromRel_adj]
    refine ⟨⟨hab', ?_⟩, fun he => hgf (huniq g ?_)⟩
    · rcases hl with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact Or.inl ⟨g, hs, ht⟩
      · exact Or.inr ⟨g, hs, ht⟩
    · rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
      rcases hl with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨hs.trans h₁, ht.trans h₂⟩
      · exact Or.inr ⟨hs.trans h₁, ht.trans h₂⟩
      · exact Or.inr ⟨hs.trans h₂, ht.trans h₁⟩
      · exact Or.inl ⟨hs.trans h₂, ht.trans h₁⟩

end SimpleOfMulti

end LO

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- **`N^u` is not a network of Gambette et al. when `N⁻` has a 2- or 3-cycle**: a 2-cycle leaves a vertex of degree two
in the simple graph, and a 3-cycle a blob of three vertices.

The argument, for the hybrid node `h` of the cycle and the vertices `s₁`, `s₂` of `N⁻` at the sources of its two
arcs: if `s₁ = s₂`, the vertex `h` has the two neighbours `s₁` and the child of `h` in the simple graph, but degree three
in `N⁻`. Otherwise the edge from `s₁` to `h` is the only edge of `N⁻` between them, and not a bridge, so `h` and `s₁`
are in one blob of `N^u`; a blob of `N^u` lies in a blob of `N⁻` (`LO.walks_of_reachable_deleteBridges`), which has at
most three vertices. -/
theorem not_isLevelOneNetwork_minusUnderlying {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : Nontrivial X) {h : V} (hh : IsMinusCycle N h) (h3 : minusCycleSize N h ≤ 3) :
    ¬ (minusUnderlying hN hBin hX).IsLevelOneNetwork := by
  intro hM
  have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
  have hA := hN.acyclic
  set P := N.semidirected hN hBin hX with hP
  set l := lsa hN Set.univ Set.univ_nonempty with hl
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := PhyloNetwork.Level1.exists_blobCycle hN hBin hLevel (v := h) .refl hh.1
  have hk₁ : k₁ ∈ N.graph.blobArcs h :=
    PhyloNetwork.Level1.mem_blobArcs_iff.2 ⟨C.source₁_sameBlob hN, C.target₁ ▸ C.reticulation⟩
  have hk₂ : k₂ ∈ N.graph.blobArcs h :=
    PhyloNetwork.Level1.mem_blobArcs_iff.2 ⟨C.swap.source₁_sameBlob hN, C.target₂ ▸ C.reticulation⟩
  -- the vertices strictly below `LSA(X)` are their own vertices of `N⁻`
  have hproj : ∀ {v : V}, N.graph.Reaches l v → v ≠ l → (GB.proj hN hBin hX v).1.1 = v := by
    intro v hv hvl
    unfold GB.proj
    rw [dite_eq_left (show N.graph.Reaches l v ∧ v ≠ l from ⟨hv, hvl⟩)]
  have htgt : ∀ e : SemidirectedArc hN hBin hX, N.graph.Reaches l (N.graph.target e.1.1) ∧
      N.graph.target e.1.1 ≠ l := fun e =>
    ⟨e.1.2.1.tail ⟨e.1.1, rfl, rfl⟩, fun he => GB.not_reaches_lsa hN hBin hX e (he ▸ .refl)⟩
  have hk₁l := GB.reaches_source_of_mem_blobArcs hN hBin hX hh hk₁
  have hhl : N.graph.Reaches l h ∧ h ≠ l := by
    refine ⟨C.target₁ ▸ hk₁l.tail ⟨k₁, rfl, rfl⟩, fun he => ?_⟩
    exact PhyloNetwork.Level1.not_reaches_source hN k₁ (C.target₁ ▸ he ▸ hk₁l)
  set h' := GB.proj hN hBin hX h with hh'def
  have hh' : h'.1.1 = h := hproj hhl.1 hhl.2
  -- the root child is not `h`, which has two parents
  have hrc : N.graph.target (rootTreeArc hN hBin hX).1 ≠ h := by
    intro he
    have h1 := GB.isTreeArc_rootTreeArc hN hBin hX
    unfold IsTreeArc at h1
    rw [he] at h1
    have := hh.1
    omega
  have hkr : ∀ {k : E}, N.graph.target k = h → k ≠ (rootTreeArc hN hBin hX).1 := fun hk hkr =>
    hrc (hkr ▸ hk)
  obtain ⟨a₁, ha₁⟩ := GB.exists_semiArc hN hBin hX hk₁l (hkr C.target₁)
  obtain ⟨a₂, ha₂⟩ := GB.exists_semiArc hN hBin hX (GB.reaches_source_of_mem_blobArcs hN hBin hX hh hk₂)
    (hkr C.target₂)
  set s₁ := GB.proj hN hBin hX (N.graph.source k₁) with hs₁def
  set s₂ := GB.proj hN hBin hX (N.graph.source k₂) with hs₂def
  have hsrc₁ : P.graph.source a₁ = s₁ := by rw [GB.source_eq_proj, ha₁]
  have hsrc₂ : P.graph.source a₂ = s₂ := by rw [GB.source_eq_proj, ha₂]
  have htgt₁ : P.graph.target a₁ = h' := by rw [GB.target_eq_proj, ha₁, C.target₁]
  have htgt₂ : P.graph.target a₂ = h' := by rw [GB.target_eq_proj, ha₂, C.target₂]
  -- the edges of `N⁻` into `h`
  have hin : ∀ a : SemidirectedArc hN hBin hX, P.graph.target a = h' → a = a₁ ∨ a = a₂ := by
    intro a ha
    rw [GB.target_eq_proj] at ha
    have : N.graph.target a.1.1 = h := by
      rw [← hproj (htgt a).1 (htgt a).2, ha, hh']
    rcases C.arcs a.1.1 this with h' | h'
    · exact Or.inl (GB.semiA_ext hN hBin hX (h'.trans ha₁.symm))
    · exact Or.inr (GB.semiA_ext hN hBin hX (h'.trans ha₂.symm))
  -- the edges of `N⁻` out of `h`
  have hout : ∀ a : SemidirectedArc hN hBin hX, P.graph.source a = h' → N.graph.source a.1.1 = h := by
    intro a ha
    rw [GB.source_eq_proj] at ha
    by_cases hsl : N.graph.source a.1.1 = l
    · rw [hsl, GB.proj_lsa] at ha
      exact absurd (congrArg (fun w => w.1.1) ha) (by rw [GB.rootChild_val, hh']; exact hrc)
    · rw [← hproj a.1.2.1 hsl, ha, hh']
  obtain ⟨o, hos, houniq, hob⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hh.1
  have hot : ¬ N.graph.blobSetoid h (N.graph.target o) := by
    intro hb
    obtain ⟨S, hS, hts, hss⟩ := PhyloNetwork.Level1.exists_oriented_cut hob
    rw [hos] at hss
    exact hss ((PhyloNetwork.Level1.mem_iff_of_sameBlob hS hb).2 hts)
  have hdeg3 : Allman2023.nodeDegree P.graph h' = 3 := by
    rw [CC.nodeDegree_semidirected hNB hX h', hh', Allman2023.nodeDegree]
    exact hBin.2 h (PhyloNetwork.Level1.reticulation_ne_root hN hh.1)
      (by rw [PhyloNetwork.Level1.outdegree_eq_one_of_reticulation hN hBin hh.1]; omega)
  have hnotleaf : ∀ x, P.leaf x ≠ h' := by
    rcases CC.nodeDegree_semidirected_cases hNB hX h' with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd (h1.symm.trans hdeg3) (by omega)
    · exact h2
  have hG : (minusUnderlying hN hBin hX).graph = P.graph.toSimpleGraph := rfl
  -- the source of `k₁` is in the cycle, in `N⁻`
  have hs₁b : N.graph.blobSetoid h s₁.1.1 := by
    have hb := (PhyloNetwork.Level1.mem_blobArcs_iff.1 hk₁).1
    by_cases hsl : N.graph.source k₁ = l
    · have hr : (rootTreeArc hN hBin hX).1 ∈ N.graph.blobArcs h :=
        (GB.rootTreeArc_mem_blobArcs_iff hN hBin hLevel hX hh).2 (by rwa [hsl] at hb)
      rw [hs₁def, hsl, GB.proj_lsa, GB.rootChild_val]
      exact (PhyloNetwork.Level1.mem_blobArcs_iff.1 hr).2
    · rw [hs₁def, hproj hk₁l hsl]
      exact hb
  have hs₁h : s₁ ≠ h' := by
    intro he
    by_cases hsl : N.graph.source k₁ = l
    · rw [hs₁def, hsl, GB.proj_lsa] at he
      exact hrc (by rw [← GB.rootChild_val hN hBin hX, he, hh'])
    · have := congrArg (fun w => w.1.1) he
      simp only [hs₁def, hproj hk₁l hsl, hh'] at this
      exact PhyloNetwork.Level1.target_ne_source hN k₁ (C.target₁.trans this.symm)
  by_cases hs : s₁ = s₂
  · -- `h` has two neighbours in the simple graph
    have hsub : (minusUnderlying hN hBin hX).graph.neighborSet h' ⊆
        {s₁, GB.proj hN hBin hX (N.graph.target o)} := by
      intro v hv
      rw [SimpleGraph.mem_neighborSet, hG, DirectedMultigraph.toSimpleGraph, SimpleGraph.fromRel_adj] at hv
      obtain ⟨-, ⟨a, has, hat⟩ | ⟨a, has, hat⟩⟩ := hv
      · have ho : a.1.1 = o := houniq _ (hout a has)
        rw [GB.target_eq_proj, ho] at hat
        exact Or.inr hat.symm
      · rcases hin a hat with rfl | rfl
        · exact Or.inl (hsrc₁.symm.trans has).symm
        · exact Or.inl ((hsrc₂.symm.trans has).symm.trans hs.symm)
    have hle : ((minusUnderlying hN hBin hX).graph.neighborSet h').ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    rcases hM.phylogenetic.degree h' with h3' | h1'
    · rw [degree_eq_ncard] at h3'
      omega
    · obtain ⟨x, hx⟩ := (hM.phylogenetic.leaves h').1 h1'
      exact hnotleaf x hx
  · -- `h` and `s₁` are in one blob of the simple graph, of at most three vertices
    have hnb₁ : ¬ P.graph.underlying.IsBridge a₁ := fun hb => by
      have h₁ := (Allman2023.InPassing.isBridge_unrootAt_iff (lsaPlus_isPhylogenetic hN hX)
        (rootTreeArc_spec hN hBin hX).1 (lsaPlus_outdegree_root hN hBin hX) a₁).1 hb
      have h₂ := (Allman2023.BlobStructure.isBridge_lsaPlus_iff hNB hX a₁.1).1 h₁
      rw [ha₁] at h₂
      exact PhyloNetwork.Level1.not_isBridge_of_two_le_indegree hN (by rw [C.target₁]; exact hh.1) h₂
    have huniq : ∀ g, (P.graph.source g = P.graph.source a₁ ∧ P.graph.target g = P.graph.target a₁) ∨
        (P.graph.source g = P.graph.target a₁ ∧ P.graph.target g = P.graph.source a₁) → g = a₁ := by
      rintro g (⟨hgs, hgt⟩ | ⟨hgs, hgt⟩)
      · rw [htgt₁] at hgt
        rcases hin g hgt with rfl | rfl
        · rfl
        · exact absurd (hsrc₁ ▸ hsrc₂ ▸ hgs).symm hs
      · rw [htgt₁] at hgs
        have ho : g.1.1 = o := houniq _ (hout g hgs)
        rw [hsrc₁, GB.target_eq_proj] at hgt
        have : (GB.proj hN hBin hX (N.graph.target g.1.1)).1.1 = s₁.1.1 := congrArg (fun w => w.1.1) hgt
        rw [hproj (htgt g).1 (htgt g).2, ho] at this
        exact absurd (by rw [this]; exact hs₁b) hot
    have hnbG := LO.not_isBridge_toSimpleGraph P.graph hnb₁ huniq
    rw [hsrc₁, htgt₁] at hnbG
    have hsame : (minusUnderlying hN hBin hX).SameBlob h' s₁ := by
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.deleteEdges_adj, hG, DirectedMultigraph.toSimpleGraph, SimpleGraph.fromRel_adj]
      refine ⟨⟨hs₁h.symm, Or.inr ⟨a₁, hsrc₁, htgt₁⟩⟩, fun hb => hnbG ?_⟩
      rw [Sym2.eq_swap]
      exact hb
    have h4 := hM.large h' s₁ hs₁h.symm hsame
    -- the blob lies in the cycle
    have hsub : {w | (minusUnderlying hN hBin hX).SameBlob h' w} ⊆
        {w : SemidirectedVertex hN hX | N.graph.blobSetoid h w.1.1} := by
      intro w hw
      have hW := LO.walks_of_reachable_deleteBridges P.graph hw
      have hq : Allman2023.blobOf (Allman2023.semidirected hNB hX).graph h' =
          Allman2023.blobOf (Allman2023.semidirected hNB hX).graph w := Quotient.sound hW
      rw [Allman2023.BlobStructure.blobOf_semidirected_iff, hh'] at hq
      exact Quotient.exact hq
    have hcard : {w : SemidirectedVertex hN hX | N.graph.blobSetoid h w.1.1}.ncard ≤ 3 := by
      refine le_trans (Set.ncard_le_ncard_of_injOn (fun w => w.1.1) ?_ ?_ (Set.toFinite _)) h3
      · intro w hw
        refine ⟨hw, (GB.keptDegree_ne_two_iff hN hBin hLevel hX hh hw).2 ?_⟩
        exact Quartet.semiV_ne_lsa hNB hX w
      · intro u _ w _ he
        exact GB.semiV_ext hN hX he
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

omit [DecidableEq X] in
/-- `N_c^u` is an unrooted level-1 network of Gambette et al.

The argument: `N_c⁻` has no loop (`LO.source_ne_target_tilde`), its vertices have degree three, two, or one at the
taxa (`LO.nodeDegree_tilde_cases`), and its arcs that are not bridges are those of the cycles of `N⁻` with at least four
vertices of degree three (`LO.nbAt_tilde`, `LO.four_le_ncard_blob_tilde`). Suppressing the vertices of degree two of
such a graph gives an unrooted level-1 network (`LO.isLevelOneNetwork_suppressDegreeTwo`): the vertices keep their
degrees, the blobs are the cycles, and deleting one edge of each cycle leaves a tree. -/
theorem isLevelOneNetwork_contractedUnderlying {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : 2 ≤ Fintype.card X) : (contractedUnderlying hN hX).IsLevelOneNetwork := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have hq : 2 ≤ #(univ : Finset X) := by rwa [card_univ]
  refine LO.isLevelOneNetwork_suppressDegreeTwo (contractedUnderlying hN hX).leaf (LO.source_ne_target_tilde hN)
    (LO.nbAt_tilde hN hBin hLevel hX') (Quartet.tildeGraph_isConnected hN hq) (fun w h2 => ?_) (fun w => ?_)
    (fun x y hxy => ?_) (fun w _ hne => LO.four_le_ncard_blob_tilde hN hBin hLevel hX' w hne)
  · rcases LO.nodeDegree_tilde_cases hN hBin hLevel w h2 with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · constructor
    · intro h1
      rcases LO.nodeDegree_tilde_cases hN hBin hLevel w.1 w.2 with h | ⟨⟨x, hx, hxw⟩, -⟩
      · omega
      · exact ⟨x, Subtype.ext hxw⟩
    · rintro ⟨x, rfl⟩
      exact Quartet.nodeDegree_toV_leaf hN (Quartet.isKept_leaf' hN hq (mem_univ x))
  · exact hN.leaf_injective (Quartet.eq_of_toV_leaf_eq hN (hx := Quartet.isKept_leaf' hN hq (mem_univ y))
      (hv := Quartet.isKept_leaf' hN hq (mem_univ x)) (congrArg Subtype.val hxy))

end Nanuq
