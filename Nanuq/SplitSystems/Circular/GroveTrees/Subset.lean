module

public import Nanuq.SplitSystems.Circular.Defs
public import Nanuq.SplitSystems.Circular.Contained
public import Nanuq.SplitSystems.Circular.Minus
public import Nanuq.SplitSystems.GroveBridge

/-!
# The trees of the grove are contained in `N^u`

A set `D` of edges of `N⁻` whose kept edges join the taxa, each kept edge joining a taxon being the only connection
between its ends (`CC.Good`), leaves a tree: that of its essential edges, its vertices of degree two suppressed
(`CC.treeNet`). It is contained in `N^u` (`CC.isContained_treeNet`), and the sides of its splits are the sides that
Definition 13 reads after deleting `D` (`minusTreeSides`): a side of a kept edge is a side of a split of the tree
(`CC.isSplitOfTree_treeNet`), and conversely a side of an edge of the tree is the side of an essential edge in the tree
of the essential edges (`Allman2023.TreeSuppression.hasSide_iff`), which is the set of vertices joined to one of its
ends by the other kept edges (`GT.mem_iff_walks`).

* `GT.minusTreeSides_mem_containedTrees`: the tree read after deleting `D` is a tree contained in `N^u`.
* `GT.grove_subset_containedTrees`: the grove is part of the trees contained in `N^u`.

Helper declarations of `Nanuq/SplitSystems/Circular/GroveTrees.lean`, in the namespace `Nanuq.GT`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open Allman2023 (nodeDegree suppressDegreeTwo ChainLink)
open Allman2023.TreeSuppression
open External.Gambette2012
open scoped Classical

namespace Nanuq.GT

/-! ### The sides of an arc of a tree -/

section Side

variable {W F : Type*} {G : DirectedMultigraph W F}

/-- **In a tree, a side of an arc is the set of vertices joined without the arc to its end on that side.** A vertex of
the side reaches the other end, and so the end on the side without the arc (`CC.walks_exit`); a walk without the arc
crosses no other arc out of the side. -/
theorem mem_side_iff (hG : G.IsTree) {e : F} {Sd : Set W} (hSd : IsSideOf G e Sd) {p q : W} (hpq : Ends G e p q)
    (hp : p ∈ Sd) (w : W) : w ∈ Sd ↔ G.Walks {e}ᶜ p w := by
  have hq : q ∉ Sd := by
    intro hq
    rcases hSd.crosses with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h2 (h4 ▸ hq)
    · exact h2 (h4 ▸ hp)
    · exact h2 (h3 ▸ hp)
    · exact h2 (h3 ▸ hq)
  constructor
  · intro hw
    have hR : ∀ g ∈ (Set.univ : Set F), g ≠ e → ¬ G.Crosses g Sdᶜ := fun g _ hg hc =>
      hg ((hSd g).1 ((G.crosses_compl g Sd).1 hc))
    have h' := CC.walks_exit hR hpq hq (hG.1 w q) (fun h => h hw) hq
    refine G.walks_symm (DirectedMultigraph.walks_mono (fun f hf => ?_) h')
    exact hf.2
  · intro hw
    induction hw with
    | refl => exact hp
    | @tail a b _ hab ih =>
      obtain ⟨f, hf, hl⟩ := hab
      by_contra hb
      apply hf
      refine (hSd f).1 ?_
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ ih, h2 ▸ hb⟩
      · exact Or.inr ⟨h2 ▸ ih, h1 ▸ hb⟩

end Side

/-! ### The sides of the essential arcs -/

section Ess

variable {W F X : Type*} {H : DirectedMultigraph W F} {ℓ : X → W} {D : Set F}

/-- **The vertices of the tree of the essential arcs joined to an end of an essential arc `e` by the arcs kept other
than `e` form a side of `e`**: no other kept arc leaves them, and `e` does, its ends being joined only by `e`. -/
theorem isSideOf_walks (hG : CC.Good H ℓ D) {e : F} (he : CC.IsEss H ℓ D e) {v o : W} (heo : Ends H e v o) :
    IsSideOf (CC.essGraph H ℓ D hG) ⟨e, he⟩ {w | H.Walks (Dᶜ \ {e}) v w.1} := by
  have hR : ∀ g ∈ Dᶜ, g ≠ e → ¬ H.Crosses g {w | H.Walks (Dᶜ \ {e}) v w} :=
    fun g hg hge => H.not_crosses_walk_component _ v ⟨hg, hge⟩
  have hvo : ¬ H.Walks (Dᶜ \ {e}) v o := by
    have := CC.IsEss.not_walks hG he
    rcases heo with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂] at this
      exact this
    · rw [h₁, h₂] at this
      exact fun h => this (H.walks_symm h)
  intro f
  constructor
  · intro hc
    by_contra hfe
    have hfe' : f.1 ≠ e := fun h => hfe (Subtype.ext h)
    apply hR f.1 f.2.1 hfe'
    rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, h₂⟩
  · rintro rfl
    rcases heo with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine Or.inl ⟨?_, ?_⟩
      · change H.Walks (Dᶜ \ {e}) v (H.source e)
        rw [h₁]
        exact .refl
      · change ¬ H.Walks (Dᶜ \ {e}) v (H.target e)
        rw [h₂]
        exact hvo
    · refine Or.inr ⟨?_, ?_⟩
      · change H.Walks (Dᶜ \ {e}) v (H.target e)
        rw [h₂]
        exact .refl
      · change ¬ H.Walks (Dᶜ \ {e}) v (H.source e)
        rw [h₁]
        exact hvo

/-- **A side of an essential arc in the tree of the essential arcs is the set of vertices joined to its end on that side
by the arcs kept other than it**: both are sides of the arc in a tree containing that end (`mem_side_iff`). -/
theorem mem_iff_walks (hG : CC.Good H ℓ D) (e' : CC.EssE H ℓ D) {Sd : Set (CC.EssV H ℓ D)}
    (hSd : IsSideOf (CC.essGraph H ℓ D hG) e' Sd) {p q : CC.EssV H ℓ D} (hpq : Ends (CC.essGraph H ℓ D hG) e' p q)
    (hp : p ∈ Sd) (w : CC.EssV H ℓ D) : w ∈ Sd ↔ H.Walks (Dᶜ \ {e'.1}) p.1 w.1 := by
  have hpq' : Ends H e'.1 p.1 q.1 := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  have h0 := isSideOf_walks hG e'.2 hpq'
  have hT := CC.essGraph_isTree hG
  rw [mem_side_iff hT hSd hpq hp w]
  exact (mem_side_iff hT h0 hpq (show H.Walks _ p.1 p.1 from .refl) w).symm

end Ess

/-! ### Renaming and suppressing -/

section Rename

variable {X U : Type*} [Fintype U] {n : ℕ}

omit [Fintype U] in
/-- A side of a split of the tree with its vertices renamed is a side of a split of the tree. -/
theorem isSplitOfTree_of_renameNet [DecidableEq X] {T : UnrootedNetwork U X} (e : U ≃ Fin n) {A : Finset X}
    (h : UnrootedNetwork.IsSplitOfTree (CC.renameNet T e) A) : UnrootedNetwork.IsSplitOfTree T A := by
  obtain ⟨u, v, huv, hA⟩ := h
  refine ⟨e.symm u, e.symm v, ?_, fun x => (hA x).trans ?_⟩
  · rw [← CC.renameNet_adj T e, e.apply_symm_apply, e.apply_symm_apply]
    exact huv
  · have himg : Sym2.map (CC.renameIso T e) '' {s(e.symm u, e.symm v)} = {s(u, v)} := by
      simp [CC.renameIso_apply]
    have key : ((CC.renameNet T e).graph.deleteEdges (Sym2.map (CC.renameIso T e) '' {s(e.symm u, e.symm v)})).Reachable
        (e (e.symm u)) (e (T.leaf x)) ↔ (T.graph.deleteEdges {s(e.symm u, e.symm v)}).Reachable (e.symm u) (T.leaf x) :=
      (CC.isoDeleteEdges' (CC.renameIso T e) {s(e.symm u, e.symm v)}).reachable_iff
    rw [himg, e.apply_symm_apply] at key
    exact key

/-- A graph with no vertex of degree two is its graph with the vertices of degree two suppressed. -/
def suppressIso {W F : Type*} (G : DirectedMultigraph W F) (h : ∀ w, nodeDegree G w ≠ 2) :
    suppressDegreeTwo G ≃g G.toSimpleGraph where
  toEquiv := Equiv.subtypeUnivEquiv h
  map_rel_iff' := by
    intro a b
    have key : ∀ u w : W, ChainLink G u w ↔ G.AdjOn Set.univ u w := by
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
      (SimpleGraph.fromRel fun u w : {w // nodeDegree G w ≠ 2} => ChainLink G u.1 w.1).Adj a b
    rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, key, key, hadj, hadj]
    simp only [ne_eq, Subtype.ext_iff]
    tauto

/-- **A tree contained in a network is contained in its image under an isomorphism of its graph that respects the
taxa.** -/
theorem isContained_map {W W' W'' : Type*} {M : UnrootedNetwork W X} {M' : UnrootedNetwork W' X}
    (ι : M.graph ≃g M'.graph) (hleaf : ∀ x, ι (M.leaf x) = M'.leaf x) {T : UnrootedNetwork W'' X}
    (h : M.IsContained T) : M'.IsContained T := by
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

end Rename

/-! ### The trees of `N⁻` -/

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

/-- **The tree that Definition 13 reads on `N⁻` after deleting edges `D` is contained in `N^u`**, when the edges kept
join the taxa and each of them joining a taxon is the only connection between its ends. It is the tree of the
essential edges, its vertices of degree two suppressed (`CC.treeNet`): it is contained in `N⁻` with its vertices of
degree two suppressed (`CC.isContained_treeNet`), which is `N^u` (`CC.nodeDegree_semidirected_cases`); a side of a
kept edge with taxa on both sides is a side of a split of it (`CC.isSplitOfTree_treeNet`), and a side of a split of it
is a side of an essential edge in the tree of the essential edges (`Allman2023.TreeSuppression.hasSide_iff`), which is
read by Definition 13 (`mem_iff_walks`). -/
theorem minusTreeSides_mem_containedTrees {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hX : Nontrivial X) {D : Set (SemidirectedArc hN hBin hX)}
    (hG : CC.Good (N.semidirected hN hBin hX).graph (N.semidirected hN hBin hX).leaf D) :
    minusTreeSides (N.semidirected hN hBin hX) D ∈ containedTrees (minusUnderlying hN hBin hX) := by
  have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
  set S := N.semidirected hN hBin hX
  have hcases := CC.nodeDegree_semidirected_cases hNB hX
  have hinj : Function.Injective S.leaf := fun x y h =>
    hN.leaf_injective (congrArg (fun w : SemidirectedVertex hN hX => w.1.1) h)
  have hleaf : ∀ x, nodeDegree S.graph (S.leaf x) = 1 := fun x => by
    rcases hcases (S.leaf x) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd rfl (h x)
  have hdeg : ∀ w, nodeDegree S.graph w ≤ 3 := fun w => by
    rcases hcases w with ⟨h, -⟩ | ⟨h, -⟩ <;> (change nodeDegree S.graph w = _ at h; omega)
  have hne2 : ∀ w, nodeDegree S.graph w ≠ 2 := fun w => by
    rcases hcases w with ⟨h, -⟩ | ⟨h, -⟩ <;> (change nodeDegree S.graph w = _ at h; omega)
  have hconn : S.graph.IsConnected :=
    Allman2023.unrootAt_isConnected (lsaPlus_isPhylogenetic hN hX) (rootTreeArc_spec hN hBin hX).1
      (lsaPlus_outdegree_root hN hBin hX)
  have hS : CC.Setup S.graph S.leaf D := ⟨hG, hinj, hleaf, hdeg⟩
  let eq := Fintype.equivFin (CC.TreeV hS)
  refine ⟨_, CC.renameNet (CC.treeNet S.graph S.leaf D hS) eq,
    CC.renameNet_isPhylogeneticTree eq (CC.treeNet_isPhylogeneticTree hS),
    CC.renameNet_isContained eq (isContained_map (suppressIso S.graph hne2) (fun _ => rfl)
      (CC.isContained_treeNet hS hconn)), fun A => ?_⟩
  constructor
  · intro hA
    simp only [minusTreeSides, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨hAn, hAc, e, heD, hside⟩ := hA
    refine ⟨hAn, hAc, CC.renameNet_isSplitOfTree eq ?_⟩
    rcases hside with h | h
    · exact CC.isSplitOfTree_treeNet hS heD (Or.inr ⟨rfl, rfl⟩) hAn hAc h
    · exact CC.isSplitOfTree_treeNet hS heD (Or.inl ⟨rfl, rfl⟩) hAn hAc h
  · rintro ⟨hAn, hAc, hsplit⟩
    have hs := isSplitOfTree_of_renameNet eq hsplit
    obtain ⟨u, w, hadj, hAuw⟩ := hs
    obtain ⟨e', Sd, hSd, hpre⟩ := (hasSide_iff (CC.essGraph_isTree hS.good) (CC.treeLeaf hS) (A : Set X)).1
      ⟨u, w, hadj, fun x => hAuw x⟩
    have hmem : ∀ x, x ∈ A ↔ (CC.treeLeaf hS x).1 ∈ Sd := fun x => by
      rw [← Finset.mem_coe, ← hpre]
      rfl
    simp only [minusTreeSides, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hAn, hAc, e'.1, e'.2.1, ?_⟩
    rcases hSd.crosses with ⟨h1, -⟩ | ⟨h1, -⟩
    · refine Or.inr fun x => (hmem x).trans ?_
      exact mem_iff_walks hS.good e' hSd (Or.inl ⟨rfl, rfl⟩) h1 _
    · refine Or.inl fun x => (hmem x).trans ?_
      exact mem_iff_walks hS.good e' hSd (Or.inr ⟨rfl, rfl⟩) h1 _

/-- **The grove is part of the trees contained in `N^u`**: a tree of the grove is read by Definition 13 on `N⁻` after
deleting edges whose kept edges join the taxa, each the only connection between its ends
(`isDisplayedTree_semidirected_iff`), and such a tree is contained in `N^u` (`minusTreeSides_mem_containedTrees`). -/
theorem grove_subset_containedTrees {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : N.IsLevelOne) (hX : Nontrivial X) :
    (grove N : Set (Finset (Finset X))) ⊆ containedTrees (minusUnderlying hN hBin hX) := by
  intro T hT
  obtain ⟨D, -, hconn, hbr, rfl⟩ := (isDisplayedTree_semidirected_iff hN hBin hLevel hX T).2 hT
  exact minusTreeSides_mem_containedTrees hN hBin hX ⟨hconn, hbr⟩

end Nanuq.GT
