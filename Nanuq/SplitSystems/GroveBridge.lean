module

public import Nanuq.SplitSystems.GroveStructure

/-!
# The grove of `N⁻` as printed, and the edges of its cycles

`N⁻` is the library's `Phylogenetics.RootedNetwork.semidirected` (Allman et al. 2023, Definition 5; the paper's
Definition 4). This module connects the readings on `N⁺` of `Nanuq/SplitSystems/Grove.lean` with it.

* `isDisplayedTree_semidirected_iff`, `groveOf_semidirected`: the trees that Definition 13 displays on `N⁻`, as printed,
  are those of the parent choices of `N⁺`.
* `card_cycle_undirected`, `card_cycle_directed` (`cl:cycle-edges`): "Any `k`-cycle in `N⁻` is then composed of `k - 2`
  cycle edges and 2 hybrid edges" (line 1209).

## The argument

The paper prints no proof of these statements. A parent choice `c` deletes the edges `GB.delSet c` of `N⁻`, those
whose arcs it deletes. The arcs that `c` keeps below `LSA(X)` form a tree rooted at `LSA(X)` (`GB.reachesOff_lsa`),
and the edges of `N⁻` that `c` keeps come from them by merging `rootTreeArc` into the other arc out of `LSA(X)`
(`GB.proj`, `GB.walks_proj`). So they form a tree (`GB.not_walks_of_notMem`) in which the side of an edge is the
cluster of its target under `c`, or its complement (`GB.walks_target_iff`, `GB.walks_source_iff`), and Definition 13
with these deletions reads the tree of `c` (`GB.minusTreeSides_delSet`). Deletions with a hybrid edge into each hybrid
node contain those of a parent choice (`GB.exists_delSet_subset`), and deleting more edges while the taxa stay joined
leaves the same splits (`GB.minusTreeSides_eq_of_subset`).

A cycle has as many arcs as vertices (`GB.ncard_blobArcs`). A vertex of a cycle of `N⁻` has degree two before
suppression only if it is `LSA(X)` (`GB.keptDegree_ne_two_iff`), whose two arcs give one edge of `N⁻`, and the hybrid
edges of the cycle are the two arcs into its hybrid node (`GB.directed_edges_cycle`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]

namespace GB

/-- A walk on `A` avoids the edge `e`, or reaches an end of `e` avoiding it. -/
theorem walks_diff_or {W F : Type*} {G : DirectedMultigraph W F} {A : Set F} (e : F) {u v : W}
    (h : G.Walks A u v) :
    G.Walks (A \ {e}) u v ∨ G.Walks (A \ {e}) u (G.source e) ∨ G.Walks (A \ {e}) u (G.target e) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail a b _ hab ih =>
    rcases ih with ih | ih
    · obtain ⟨f, hf, hlink⟩ := hab
      by_cases hfe : f = e
      · subst hfe
        rcases hlink with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact Or.inr (Or.inl (h1 ▸ ih))
        · exact Or.inr (Or.inr (h2 ▸ ih))
      · exact Or.inl (ih.tail ⟨f, ⟨hf, hfe⟩, hlink⟩)
    · exact Or.inr ih

section Printed

variable {W F : Type*} (S : SemidirectedNetwork W F X)

omit [Fintype X] [DecidableEq X] in
/-- A taxon `x` on the side at `a` of the edge `e` kept by `D'`, where `D'ᶜ ⊇ Dᶜ` has no other path from `a` to the
other end `b`, is on that side for `D` when a taxon `y` is. -/
private theorem side_of_mem {D D' : Set F} (hDD' : D' ⊆ D)
    (hconn : ∀ x y, S.graph.Walks Dᶜ (S.leaf x) (S.leaf y)) {e : F} {a b : W}
    (hab : (a = S.graph.source e ∧ b = S.graph.target e) ∨ (a = S.graph.target e ∧ b = S.graph.source e))
    (hbr : ¬ S.graph.Walks (D'ᶜ \ {e}) a b) {x y : X} (hy : S.graph.Walks (Dᶜ \ {e}) a (S.leaf y))
    (hx : S.graph.Walks (D'ᶜ \ {e}) a (S.leaf x)) : S.graph.Walks (Dᶜ \ {e}) a (S.leaf x) := by
  have hsub : Dᶜ \ {e} ⊆ D'ᶜ \ {e} := fun f ⟨hf, hfe⟩ => ⟨fun h => hf (hDD' h), hfe⟩
  rcases walks_diff_or e (hconn x y) with h | h | h
  · exact hy.trans (S.graph.walks_symm h)
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact S.graph.walks_symm h
    · exact absurd (hx.trans (DirectedMultigraph.walks_mono hsub h)) hbr
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hx.trans (DirectedMultigraph.walks_mono hsub h)) hbr
    · exact S.graph.walks_symm h

omit [Fintype X] [DecidableEq X] in
/-- A taxon `x` on the side at `a` of the edge `e` kept by `D'`, where `D'ᶜ ⊇ Dᶜ` has no other path from `a` to the
other end `b`, is on that side for `D` when a taxon `z` is not on it for `D'`. -/
private theorem side_of_not_mem {D D' : Set F} (hDD' : D' ⊆ D)
    (hconn : ∀ x y, S.graph.Walks Dᶜ (S.leaf x) (S.leaf y)) {e : F} {a b : W}
    (hab : (a = S.graph.source e ∧ b = S.graph.target e) ∨ (a = S.graph.target e ∧ b = S.graph.source e))
    (hbr : ¬ S.graph.Walks (D'ᶜ \ {e}) a b) {x z : X} (hz : ¬ S.graph.Walks (D'ᶜ \ {e}) a (S.leaf z))
    (hx : S.graph.Walks (D'ᶜ \ {e}) a (S.leaf x)) : S.graph.Walks (Dᶜ \ {e}) a (S.leaf x) := by
  have hsub : Dᶜ \ {e} ⊆ D'ᶜ \ {e} := fun f ⟨hf, hfe⟩ => ⟨fun h => hf (hDD' h), hfe⟩
  rcases walks_diff_or e (hconn x z) with h | h | h
  · exact absurd (hx.trans (DirectedMultigraph.walks_mono hsub h)) hz
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact S.graph.walks_symm h
    · exact absurd (hx.trans (DirectedMultigraph.walks_mono hsub h)) hbr
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hx.trans (DirectedMultigraph.walks_mono hsub h)) hbr
    · exact S.graph.walks_symm h

/-- **Deleting more edges leaves the same tree**: when the edges kept by `D` join the taxa, and those kept by `D' ⊆ D`
are each the only path between their ends, the sides that Definition 13 reads after deleting `D` and `D'` agree. -/
theorem minusTreeSides_eq_of_subset {D D' : Set F} (hDD' : D' ⊆ D)
    (hconn : ∀ x y, S.graph.Walks Dᶜ (S.leaf x) (S.leaf y))
    (htree : ∀ e, e ∉ D' → ¬ S.graph.Walks (D'ᶜ \ {e}) (S.graph.source e) (S.graph.target e)) :
    minusTreeSides S D = minusTreeSides S D' := by
  have hsub : ∀ e, Dᶜ \ {e} ⊆ D'ᶜ \ {e} := fun e f ⟨hf, hfe⟩ => ⟨fun h => hf (hDD' h), hfe⟩
  -- the two ends of an edge
  have hends : ∀ e, ∀ a b : W, ((a = S.graph.source e ∧ b = S.graph.target e) ∨
      (a = S.graph.target e ∧ b = S.graph.source e)) → e ∉ D' → ¬ S.graph.Walks (D'ᶜ \ {e}) a b := by
    rintro e a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) he hw
    · exact htree e he hw
    · exact htree e he (S.graph.walks_symm hw)
  ext A
  simp only [minusTreeSides, mem_filter, mem_univ, true_and]
  refine and_congr_right fun hA => and_congr_right fun hAc => ?_
  constructor
  · rintro ⟨e, he, hside⟩
    have he' : e ∉ D' := fun h => he (hDD' h)
    -- the side `{x | walk from a}` with `(a, b)` the ends of `e`
    have key : ∀ a b : W, ((a = S.graph.source e ∧ b = S.graph.target e) ∨
        (a = S.graph.target e ∧ b = S.graph.source e)) →
        (∀ x, x ∈ A ↔ S.graph.Walks (Dᶜ \ {e}) a (S.leaf x)) →
        ∀ x, x ∈ A ↔ S.graph.Walks (D'ᶜ \ {e}) a (S.leaf x) := by
      intro a b hab hAx x
      obtain ⟨y, hy⟩ := hA
      refine ⟨fun hx => DirectedMultigraph.walks_mono (hsub e) ((hAx x).1 hx), fun hx => (hAx x).2 ?_⟩
      exact side_of_mem S hDD' hconn hab (hends e a b hab he') ((hAx y).1 hy) hx
    refine ⟨e, he', ?_⟩
    rcases hside with h | h
    · exact Or.inl (key _ _ (Or.inr ⟨rfl, rfl⟩) h)
    · exact Or.inr (key _ _ (Or.inl ⟨rfl, rfl⟩) h)
  · rintro ⟨e, he', hside⟩
    obtain ⟨z, hz⟩ := hAc
    have hzA : z ∉ A := Finset.mem_compl.1 hz
    obtain ⟨y, hy⟩ := hA
    have key : ∀ a b : W, ((a = S.graph.source e ∧ b = S.graph.target e) ∨
        (a = S.graph.target e ∧ b = S.graph.source e)) →
        (∀ x, x ∈ A ↔ S.graph.Walks (D'ᶜ \ {e}) a (S.leaf x)) →
        e ∉ D ∧ ∀ x, x ∈ A ↔ S.graph.Walks (Dᶜ \ {e}) a (S.leaf x) := by
      intro a b hab hAx
      have hza : ¬ S.graph.Walks (D'ᶜ \ {e}) a (S.leaf z) := fun h => hzA ((hAx z).2 h)
      have he : e ∉ D := by
        intro he
        have hw : S.graph.Walks (D'ᶜ \ {e}) (S.leaf y) (S.leaf z) :=
          DirectedMultigraph.walks_mono (F := Dᶜ) (F' := D'ᶜ \ {e})
            (fun f hf => ⟨fun h => hf (hDD' h), fun h => hf (h ▸ he)⟩) (hconn y z)
        exact hza (((hAx y).1 hy).trans hw)
      refine ⟨he, fun x => ⟨fun hx => ?_, fun hx => (hAx x).2 (DirectedMultigraph.walks_mono (hsub e) hx)⟩⟩
      exact side_of_not_mem S hDD' hconn hab (hends e a b hab he') hza ((hAx x).1 hx)
    rcases hside with h | h
    · obtain ⟨he, h⟩ := key _ _ (Or.inr ⟨rfl, rfl⟩) h
      exact ⟨e, he, Or.inl h⟩
    · obtain ⟨he, h⟩ := key _ _ (Or.inl ⟨rfl, rfl⟩) h
      exact ⟨e, he, Or.inr h⟩

end Printed

section Minus

variable {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hX : Nontrivial X)
include hN hBin hX

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hBin in
/-- Vertices of `N⁻` are equal when they are the same vertex of `N`. -/
theorem semiV_ext {u w : SemidirectedVertex hN hX} (h : u.1.1 = w.1.1) : u = w :=
  Subtype.ext (Subtype.ext h)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Edges of `N⁻` are equal when they come from the same arc of `N`. -/
theorem semiA_ext {e f : SemidirectedArc hN hBin hX} (h : e.1.1 = f.1.1) : e = f :=
  Subtype.ext (Subtype.ext h)

/-- The child of `rootTreeArc`, a vertex of `N⁻`. -/
def rootChild : SemidirectedVertex hN hX :=
  ⟨(lsaPlus hN hX).graph.target (rootTreeArc hN hBin hX), (lsaPlus_isPhylogenetic hN hX).target_ne_root _⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The child of `rootTreeArc`, as a vertex of `N`. -/
theorem rootChild_val : (rootChild hN hBin hX).1.1 = N.graph.target (rootTreeArc hN hBin hX).1 := rfl

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- `rootTreeArc` leaves `LSA(X)`. -/
theorem source_rootTreeArc :
    N.graph.source (rootTreeArc hN hBin hX).1 = lsa hN Set.univ Set.univ_nonempty :=
  congrArg Subtype.val (rootTreeArc_spec hN hBin hX).1

/-- The vertex of `N⁻` of a vertex of `N`: itself if it is strictly below `LSA(X)`, the child of `rootTreeArc`
otherwise. -/
def proj (w : V) : SemidirectedVertex hN hX :=
  if h : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) w ∧ w ≠ lsa hN Set.univ Set.univ_nonempty then
    ⟨⟨w, h.1, mem_ancestralVertices_univ hN w⟩, fun he => h.2 (congrArg Subtype.val he)⟩
  else rootChild hN hBin hX

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A vertex of `N⁻` is its own vertex of `N⁻`. -/
theorem proj_val (u : SemidirectedVertex hN hX) : proj hN hBin hX u.1.1 = u := by
  have h : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) u.1.1 ∧
      u.1.1 ≠ lsa hN Set.univ Set.univ_nonempty := ⟨u.1.2.1, fun he => u.2 (Subtype.ext he)⟩
  exact dite_eq_left h

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- `LSA(X)` goes to the child of `rootTreeArc`, with which it is merged. -/
theorem proj_lsa : proj hN hBin hX (lsa hN Set.univ Set.univ_nonempty) = rootChild hN hBin hX := by
  exact dite_eq_right fun h => h.2 rfl

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The child of `rootTreeArc` is its own vertex of `N⁻`. -/
theorem proj_rootChild : proj hN hBin hX (N.graph.target (rootTreeArc hN hBin hX).1) = rootChild hN hBin hX :=
  proj_val hN hBin hX (rootChild hN hBin hX)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The target of an edge of `N⁻` is the target of its arc. -/
theorem target_eq_proj (e : SemidirectedArc hN hBin hX) :
    (N.semidirected hN hBin hX).graph.target e = proj hN hBin hX (N.graph.target e.1.1) :=
  (proj_val hN hBin hX _).symm

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The taxa of `N⁻` are those of `N`. -/
theorem leaf_eq_proj (x : X) : (N.semidirected hN hBin hX).leaf x = proj hN hBin hX (N.leaf x) :=
  (proj_val hN hBin hX _).symm

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The source of an edge of `N⁻` is that of its arc, or the child of `rootTreeArc` for the arc leaving `LSA(X)`. -/
theorem source_eq_proj (e : SemidirectedArc hN hBin hX) :
    (N.semidirected hN hBin hX).graph.source e = proj hN hBin hX (N.graph.source e.1.1) := by
  by_cases h : N.graph.source e.1.1 = lsa hN Set.univ Set.univ_nonempty
  · have h' : (lsaPlus hN hX).graph.source e.1 = (lsaPlus hN hX).root := Subtype.ext h
    have key : (N.semidirected hN hBin hX).graph.source e = rootChild hN hBin hX := dite_eq_left h'
    rw [key, h, proj_lsa]
  · have h' : ¬ (lsaPlus hN hX).graph.source e.1 = (lsaPlus hN hX).root := fun he => h (congrArg Subtype.val he)
    have key : (N.semidirected hN hBin hX).graph.source e = ⟨(lsaPlus hN hX).graph.source e.1, h'⟩ :=
      dite_eq_right h'
    rw [key]
    exact (proj_val hN hBin hX _).symm

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **A walk of `N` below `LSA(X)` is a walk of `N⁻`**, on the edges of its arcs other than `rootTreeArc`. -/
theorem walks_proj {A : Set (SemidirectedArc hN hBin hX)} {G : Set E}
    (hG : ∀ g ∈ G, g = (rootTreeArc hN hBin hX).1 ∨ ∃ f ∈ A, f.1.1 = g) {a b : V} (h : N.graph.Walks G a b) :
    (N.semidirected hN hBin hX).graph.Walks A (proj hN hBin hX a) (proj hN hBin hX b) := by
  have step : ∀ g ∈ G, (N.semidirected hN hBin hX).graph.Walks A (proj hN hBin hX (N.graph.source g))
      (proj hN hBin hX (N.graph.target g)) := by
    intro g hg
    rcases hG g hg with rfl | ⟨f, hf, rfl⟩
    · rw [source_rootTreeArc, proj_lsa, proj_rootChild]
      exact .refl
    · rw [← source_eq_proj, ← target_eq_proj]
      exact .single ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨g, hg, hl⟩ := hab
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.trans (step g hg)
    · exact ih.trans (DirectedMultigraph.walks_symm _ (step g hg))

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hN hBin hX in
/-- A path off `D` is a walk on the arcs off `D` below its start. -/
theorem walks_of_reachesOff {D : Set E} {a b : V} (h : N.ReachesOff D a b) :
    N.graph.Walks {g | g ∉ D ∧ N.graph.Reaches a (N.graph.source g)} a b := by
  induction h with
  | refl => exact .refl
  | @tail u w hau huw ih =>
    obtain ⟨f, hf, hs, ht⟩ := huw
    exact ih.tail ⟨f, ⟨hf, hs ▸ ReachesOff.reaches hau⟩, Or.inl ⟨hs, ht⟩⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- An arc of `N` from a vertex below `LSA(X)`, other than `rootTreeArc`, is an edge of `N⁻`. -/
theorem exists_semiArc {g : E} (hg : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source g))
    (hgr : g ≠ (rootTreeArc hN hBin hX).1) : ∃ f : SemidirectedArc hN hBin hX, f.1.1 = g :=
  ⟨⟨⟨g, hg, mem_ancestralVertices_univ hN _⟩, fun h => hgr (congrArg Subtype.val h)⟩, rfl⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The target of an edge of `N⁻` does not reach `LSA(X)`. -/
theorem not_reaches_lsa (e : SemidirectedArc hN hBin hX) :
    ¬ N.graph.Reaches (N.graph.target e.1.1) (lsa hN Set.univ Set.univ_nonempty) := fun h =>
  not_reaches_target_source hN.acyclic e.1.1 (h.trans e.1.2.1)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- `rootTreeArc` is a tree arc of `N`. -/
theorem isTreeArc_rootTreeArc : N.IsTreeArc (rootTreeArc hN hBin hX).1 :=
  Quartet.isTreeArc_of_lsaPlus (Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩) hX (rootTreeArc_spec hN hBin hX).2

variable (c : N.ParentChoice)

/-- The edges of `N⁻` whose arcs the parent choice `c` deletes. -/
def delSet : Set (SemidirectedArc hN hBin hX) := {f | f.1.1 ∈ N.deletedArcs c}

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- `c` keeps `rootTreeArc`, a tree arc. -/
theorem rootTreeArc_notMem : (rootTreeArc hN hBin hX).1 ∉ N.deletedArcs c := fun h => by
  have h₁ := (isDeletion_deletedArcs hN c).hybrid _ h
  have h₂ := isTreeArc_rootTreeArc hN hBin hX
  unfold IsHybridArc at h₁
  unfold IsTreeArc at h₂
  omega

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **`LSA(X)` reaches every vertex below it along the arcs that `c` keeps.** The arc that `c` keeps into a vertex
strictly below `LSA(X)` leaves a vertex below `LSA(X)`. -/
theorem reachesOff_lsa {w : V} (hw : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) w) :
    N.ReachesOff (N.deletedArcs c) (lsa hN Set.univ Set.univ_nonempty) w := by
  have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
  induction w using (wellFounded_transGen_adj hN).induction with
  | _ v ih =>
    by_cases hv : v = lsa hN Set.univ Set.univ_nonempty
    · rw [hv]
      exact .refl
    · have hvr : v ≠ N.root := by
        rintro rfl
        exact hv (eq_of_reaches_of_reaches hN.acyclic (hN.root_reaches _) hw)
      have hft : N.graph.target (c ⟨v, hvr⟩).val = v := (c ⟨v, hvr⟩).property
      have hfk : (c ⟨v, hvr⟩).val ∉ N.deletedArcs c := notMem_deletedArcs_choice c _
      have hs : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source (c ⟨v, hvr⟩).val) :=
        ((Allman2023.mem_belowArcs_univ_iff hNB hX _).2 fun h =>
          hv (eq_of_reaches_of_reaches hN.acyclic (hft ▸ h) hw)).1
      have := (ih _ (.single ⟨_, rfl, hft⟩) hs).tail_arc hfk
      rwa [hft] at this

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **The edges kept by `c` join every vertex of `N⁻` to the child of `rootTreeArc`.** -/
theorem walks_rootChild (u : SemidirectedVertex hN hX) :
    (N.semidirected hN hBin hX).graph.Walks (delSet hN hBin hX c)ᶜ (rootChild hN hBin hX) u := by
  have h := walks_proj hN hBin hX (A := (delSet hN hBin hX c)ᶜ) ?_
    (walks_of_reachesOff (reachesOff_lsa hN hBin hX c u.1.2.1))
  · rwa [proj_lsa, proj_val] at h
  rintro g ⟨hg, hgs⟩
  by_cases hgr : g = (rootTreeArc hN hBin hX).1
  · exact Or.inl hgr
  · obtain ⟨f, rfl⟩ := exists_semiArc hN hBin hX hgs hgr
    exact Or.inr ⟨f, hg, rfl⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The edges kept by `c` join all the taxa. -/
theorem walks_leaf (x y : X) :
    (N.semidirected hN hBin hX).graph.Walks (delSet hN hBin hX c)ᶜ ((N.semidirected hN hBin hX).leaf x)
      ((N.semidirected hN hBin hX).leaf y) :=
  (DirectedMultigraph.walks_symm _ (walks_rootChild hN hBin hX c _)).trans (walks_rootChild hN hBin hX c _)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hBin hX in
/-- A path kept by `c` from the target of the kept arc `k` into the target of another kept arc `f` passes through the
source of `f`: `c` keeps one arc into each vertex. -/
theorem reachesOff_source_of_target {f k : E} (hf : f ∉ N.deletedArcs c) (hk : k ∉ N.deletedArcs c) (hfk : f ≠ k)
    (h : N.ReachesOff (N.deletedArcs c) (N.graph.target k) (N.graph.target f)) :
    N.ReachesOff (N.deletedArcs c) (N.graph.target k) (N.graph.source f) := by
  rcases Relation.ReflTransGen.cases_tail h with heq | ⟨b, hb, g, hg, hgs, hgt⟩
  · exact absurd (eq_of_notMem_deletedArcs hN hf hk heq) hfk
  · have : g = f := eq_of_notMem_deletedArcs hN hg hf hgt
    subst this
    rwa [hgs]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The child of `rootTreeArc` is not below the target of another edge kept by `c`. -/
theorem not_reachesOff_rootChild {e : SemidirectedArc hN hBin hX} (he : e ∉ delSet hN hBin hX c) :
    ¬ N.ReachesOff (N.deletedArcs c) (N.graph.target e.1.1) (N.graph.target (rootTreeArc hN hBin hX).1) := by
  intro h
  have h' := reachesOff_source_of_target hN c (rootTreeArc_notMem hN hBin hX c) he
    (fun h => e.2 (Subtype.ext h).symm) h
  rw [source_rootTreeArc] at h'
  exact not_reaches_lsa hN hBin hX e (ReachesOff.reaches h')

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **No edge kept by `c` other than `e` leaves the vertices below the target of `e` in the tree of `c`.** -/
theorem below_iff {e f : SemidirectedArc hN hBin hX} (he : e ∉ delSet hN hBin hX c) (hf : f ∉ delSet hN hBin hX c)
    (hfe : f ≠ e) :
    N.ReachesOff (N.deletedArcs c) (N.graph.target e.1.1) ((N.semidirected hN hBin hX).graph.target f).1.1 ↔
      N.ReachesOff (N.deletedArcs c) (N.graph.target e.1.1) ((N.semidirected hN hBin hX).graph.source f).1.1 := by
  have hfe' : f.1.1 ≠ e.1.1 := fun h => hfe (semiA_ext hN hBin hX h)
  rw [source_eq_proj]
  by_cases hs : N.graph.source f.1.1 = lsa hN Set.univ Set.univ_nonempty
  · rw [hs, proj_lsa, rootChild_val]
    refine ⟨fun h => ?_, fun h => absurd h (not_reachesOff_rootChild hN hBin hX c he)⟩
    have h' := reachesOff_source_of_target hN c hf he hfe' h
    rw [hs] at h'
    exact absurd (ReachesOff.reaches h') (not_reaches_lsa hN hBin hX e)
  · have hp : (proj hN hBin hX (N.graph.source f.1.1)).1.1 = N.graph.source f.1.1 := by
      rw [← source_eq_proj]
      rw [source_eq_proj]
      unfold proj
      rw [dite_eq_left_of_eq_true (eq_true ⟨f.1.2.1, hs⟩)]
    rw [hp]
    exact ⟨reachesOff_source_of_target hN c hf he hfe', fun h => h.tail_arc hf⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Walks on the edges kept by `c` other than `e` stay on one side of `e`. -/
theorem below_iff_of_walks {e : SemidirectedArc hN hBin hX} (he : e ∉ delSet hN hBin hX c) {u w}
    (h : (N.semidirected hN hBin hX).graph.Walks ((delSet hN hBin hX c)ᶜ \ {e}) u w) :
    N.ReachesOff (N.deletedArcs c) (N.graph.target e.1.1) u.1.1 ↔
      N.ReachesOff (N.deletedArcs c) (N.graph.target e.1.1) w.1.1 := by
  refine (N.semidirected hN hBin hX).graph.mem_iff_mem_of_walks
    (S := {u | N.ReachesOff (N.deletedArcs c) (N.graph.target e.1.1) u.1.1}) ?_ h
  rintro f ⟨hf, hfe⟩ hc
  have := below_iff hN hBin hX c he hf hfe
  unfold DirectedMultigraph.Crosses at hc
  simp only [Set.mem_ofPred_eq] at hc
  tauto

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The source of a kept edge is not below its target. -/
theorem not_below_source {e : SemidirectedArc hN hBin hX} (he : e ∉ delSet hN hBin hX c) :
    ¬ N.ReachesOff (N.deletedArcs c) (N.graph.target e.1.1) ((N.semidirected hN hBin hX).graph.source e).1.1 := by
  rw [source_eq_proj]
  by_cases hs : N.graph.source e.1.1 = lsa hN Set.univ Set.univ_nonempty
  · rw [hs, proj_lsa, rootChild_val]
    exact not_reachesOff_rootChild hN hBin hX c he
  · have hp : (proj hN hBin hX (N.graph.source e.1.1)).1.1 = N.graph.source e.1.1 := by
      unfold proj
      rw [dite_eq_left_of_eq_true (eq_true ⟨e.1.2.1, hs⟩)]
    rw [hp]
    exact fun h => not_reaches_target_source hN.acyclic _ (ReachesOff.reaches h)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **Every edge kept by `c` is a bridge of the kept edges.** -/
theorem not_walks_of_notMem {e : SemidirectedArc hN hBin hX} (he : e ∉ delSet hN hBin hX c) :
    ¬ (N.semidirected hN hBin hX).graph.Walks ((delSet hN hBin hX c)ᶜ \ {e})
      ((N.semidirected hN hBin hX).graph.source e) ((N.semidirected hN hBin hX).graph.target e) := fun h =>
  not_below_source hN hBin hX c he ((below_iff_of_walks hN hBin hX c he h).2 .refl)

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- **The taxa joined to the target of a kept edge `e` without it are its cluster in the tree of `c`.** -/
theorem walks_target_iff {e : SemidirectedArc hN hBin hX} (he : e ∉ delSet hN hBin hX c) (x : X) :
    (N.semidirected hN hBin hX).graph.Walks ((delSet hN hBin hX c)ᶜ \ {e})
      ((N.semidirected hN hBin hX).graph.target e) ((N.semidirected hN hBin hX).leaf x) ↔
      x ∈ N.displayedCluster c (N.graph.target e.1.1) := by
  rw [mem_displayedCluster]
  refine ⟨fun h => (below_iff_of_walks hN hBin hX c he h).1 .refl, fun h => ?_⟩
  have hw := walks_proj hN hBin hX (A := (delSet hN hBin hX c)ᶜ \ {e}) ?_ (walks_of_reachesOff h)
  · rwa [← target_eq_proj, ← leaf_eq_proj] at hw
  rintro g ⟨hg, hgs⟩
  have hl : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source g) :=
    (e.1.2.1.tail ⟨e.1.1, rfl, rfl⟩).trans hgs
  have hgr : g ≠ (rootTreeArc hN hBin hX).1 := by
    rintro rfl
    rw [source_rootTreeArc] at hgs
    exact not_reaches_lsa hN hBin hX e hgs
  obtain ⟨f, rfl⟩ := exists_semiArc hN hBin hX hl hgr
  refine Or.inr ⟨f, ⟨hg, fun hfe => ?_⟩, rfl⟩
  rw [Set.mem_singleton_iff] at hfe
  subst hfe
  exact not_reaches_target_source hN.acyclic _ hgs

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- **The taxa joined to the source of a kept edge `e` without it are the others.** -/
theorem walks_source_iff {e : SemidirectedArc hN hBin hX} (he : e ∉ delSet hN hBin hX c) (x : X) :
    (N.semidirected hN hBin hX).graph.Walks ((delSet hN hBin hX c)ᶜ \ {e})
      ((N.semidirected hN hBin hX).graph.source e) ((N.semidirected hN hBin hX).leaf x) ↔
      x ∉ N.displayedCluster c (N.graph.target e.1.1) := by
  rw [mem_displayedCluster]
  refine ⟨fun h hx => not_below_source hN hBin hX c he ((below_iff_of_walks hN hBin hX c he h).2 hx), fun hx => ?_⟩
  have hw := (DirectedMultigraph.walks_symm _ (walks_rootChild hN hBin hX c ((N.semidirected hN hBin hX).leaf x))).trans
    (walks_rootChild hN hBin hX c ((N.semidirected hN hBin hX).graph.source e))
  rcases walks_diff_or e hw with h | h | h
  · exact DirectedMultigraph.walks_symm _ h
  · exact DirectedMultigraph.walks_symm _ h
  · exact absurd ((walks_target_iff hN hBin hX c he x).1 (DirectedMultigraph.walks_symm _ h))
      (by rw [mem_displayedCluster]; exact hx)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hBin in
/-- A vertex of `N⁻` does not reach `LSA(X)`. -/
theorem not_reaches_lsa_vertex (u : SemidirectedVertex hN hX) :
    ¬ N.graph.Reaches u.1.1 (lsa hN Set.univ Set.univ_nonempty) := fun h =>
  u.2 (Subtype.ext (eq_of_reaches_of_reaches hN.acyclic h u.1.2.1))

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hN hBin hX in
/-- A path that cannot avoid `w` passes through it. -/
theorem reachesOff_of_not_hasPathAvoiding {D : Set E} {u t w : V} (h : N.ReachesOff D u t)
    (hn : ¬ N.HasPathAvoiding u t w) : N.ReachesOff D u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have : t = w := by
      by_contra hne
      exact hn ⟨hne, hne, .refl⟩
    rw [this]
    exact .refl
  | @head a b hab hbt ih =>
    by_cases ha : a = w
    · rw [ha]
      exact .refl
    · obtain ⟨f, hfD, hs, ht⟩ := hab
      by_cases hb : N.HasPathAvoiding b t w
      · exact absurd (hasPathAvoiding_head ⟨f, hs, ht⟩ ha hb) hn
      · exact Relation.ReflTransGen.head ⟨f, hfD, hs, ht⟩ (ih hb)

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- The cluster of `LSA(X)` in the tree of `c` is all of `X`. -/
theorem displayedCluster_lsa :
    N.displayedCluster c (lsa hN Set.univ Set.univ_nonempty) = univ :=
  eq_univ_of_forall fun x => mem_displayedCluster.2 (reachesOff_lsa hN hBin hX c
    ((lsa_spec hN Set.univ Set.univ_nonempty).1.reaches_leaf hN (Set.mem_univ x)))

omit [Fintype V] [Fintype E] in
/-- **Every cluster of the tree of `c` other than `∅` and `X` is the cluster of an edge of `N⁻` that `c` keeps, or its
complement**, the complement for the child of `rootTreeArc`. -/
theorem exists_cluster_eq (v : V) (hne : N.displayedCluster c v ≠ ∅) (hnu : N.displayedCluster c v ≠ univ) :
    ∃ e : SemidirectedArc hN hBin hX, e ∉ delSet hN hBin hX c ∧
      (N.displayedCluster c v = N.displayedCluster c (N.graph.target e.1.1) ∨
        N.displayedCluster c v = (N.displayedCluster c (N.graph.target e.1.1))ᶜ) := by
  have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
  have hst := (lsa_spec hN Set.univ Set.univ_nonempty).1
  by_cases hv : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) v
  swap
  · -- above `LSA(X)`, a cluster is empty or `X`
    exfalso
    obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty hne
    refine hnu (eq_univ_of_forall fun y => ?_)
    have hxv := mem_displayedCluster.1 hx
    have hvl : N.ReachesOff (N.deletedArcs c) v (lsa hN Set.univ Set.univ_nonempty) := by
      refine reachesOff_of_not_hasPathAvoiding hxv fun hp => ?_
      have hr : N.HasPathAvoiding N.root v (lsa hN Set.univ Set.univ_nonempty) := by
        by_contra hr
        exact hv (reaches_of_not_hasPathAvoiding (hN.root_reaches v) hr).2
      exact hst x (Set.mem_univ x) ⟨hr.1, hp.2.1, hr.2.2.trans hp.2.2⟩
    exact mem_displayedCluster.2 (hvl.trans (mem_displayedCluster.1
      ((displayedCluster_lsa hN hBin hX c).symm ▸ mem_univ y)))
  by_cases hvl : v = lsa hN Set.univ Set.univ_nonempty
  · exact absurd (hvl ▸ displayedCluster_lsa hN hBin hX c) hnu
  have hvr : v ≠ N.root := by
    rintro rfl
    exact hvl (eq_of_reaches_of_reaches hN.acyclic (hN.root_reaches _) hv)
  by_cases ht : v = N.graph.target (rootTreeArc hN hBin hX).1
  · -- the child of `rootTreeArc`: the complement of the cluster of the other arc out of `LSA(X)`
    obtain ⟨y, hy⟩ : ∃ y, y ∉ N.displayedCluster c v := by
      by_contra hall
      push Not at hall
      exact hnu (eq_univ_of_forall hall)
    have hyl : N.leaf y ≠ lsa hN Set.univ Set.univ_nonempty := hst.leaf_ne hN Set.nontrivial_univ y
    obtain ⟨g, hg, hgs, hgy⟩ := (reachesOff_lsa hN hBin hX c (hst.reaches_leaf hN (Set.mem_univ y))).exists_first
      hyl.symm
    have hgr : g ≠ (rootTreeArc hN hBin hX).1 := by
      rintro rfl
      exact hy (mem_displayedCluster.2 (ht ▸ hgy))
    obtain ⟨e, rfl⟩ := exists_semiArc hN hBin hX (hgs ▸ .refl) hgr
    refine ⟨e, hg, Or.inr ?_⟩
    ext x
    rw [mem_compl, mem_displayedCluster, mem_displayedCluster, ht]
    constructor
    · intro hx hx'
      rcases ReachesOff.comparable hN hx hx' with h | h
      · have h' := reachesOff_source_of_target hN c hg (rootTreeArc_notMem hN hBin hX c) hgr h
        rw [hgs] at h'
        exact not_reaches_lsa_vertex hN hX (rootChild hN hBin hX) (ReachesOff.reaches h')
      · exact not_reachesOff_rootChild hN hBin hX c hg h
    · intro hx
      obtain ⟨g', hg', hgs', hgx⟩ := (reachesOff_lsa hN hBin hX c
        (hst.reaches_leaf hN (Set.mem_univ x))).exists_first (hst.leaf_ne hN Set.nontrivial_univ x).symm
      by_cases hg'r : g' = (rootTreeArc hN hBin hX).1
      · rwa [hg'r] at hgx
      · exact absurd (Quartet.eq_of_source_eq_lsa hNB hX hgs' hgs hg'r hgr ▸ hgx) hx
  · -- a vertex strictly below `LSA(X)`: the arc that `c` keeps into it
    have hft : N.graph.target (c ⟨v, hvr⟩).val = v := (c ⟨v, hvr⟩).property
    have hs : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source (c ⟨v, hvr⟩).val) :=
      ((Allman2023.mem_belowArcs_univ_iff hNB hX _).2 fun h =>
        hvl (eq_of_reaches_of_reaches hN.acyclic (hft ▸ h) hv)).1
    obtain ⟨e, he⟩ := exists_semiArc hN hBin hX hs (fun h => ht (hft ▸ h ▸ rfl))
    refine ⟨e, ?_, Or.inl ?_⟩
    · show e.1.1 ∉ N.deletedArcs c
      rw [he]
      exact notMem_deletedArcs_choice c _
    · rw [he, hft]

omit [Fintype E] in
/-- **The tree that Definition 13 reads after deleting the edges that `c` deletes is the tree of `c`.** -/
theorem minusTreeSides_delSet :
    minusTreeSides (N.semidirected hN hBin hX) (delSet hN hBin hX c) = N.displayedSides c := by
  ext A
  simp only [minusTreeSides, mem_filter, mem_univ, true_and]
  have hiff : ∀ e : SemidirectedArc hN hBin hX, e ∉ delSet hN hBin hX c →
      (((∀ x, x ∈ A ↔ (N.semidirected hN hBin hX).graph.Walks ((delSet hN hBin hX c)ᶜ \ {e})
        ((N.semidirected hN hBin hX).graph.target e) ((N.semidirected hN hBin hX).leaf x)) ∨
      ∀ x, x ∈ A ↔ (N.semidirected hN hBin hX).graph.Walks ((delSet hN hBin hX c)ᶜ \ {e})
        ((N.semidirected hN hBin hX).graph.source e) ((N.semidirected hN hBin hX).leaf x)) ↔
      (A = N.displayedCluster c (N.graph.target e.1.1) ∨ A = (N.displayedCluster c (N.graph.target e.1.1))ᶜ)) := by
    intro e he
    simp only [walks_target_iff hN hBin hX c he, walks_source_iff hN hBin hX c he, Finset.ext_iff, mem_compl]
  rw [displayedSides, mem_unroot]
  constructor
  · rintro ⟨hA, hAc, e, he, hside⟩
    rcases (hiff e he).1 hside with rfl | rfl
    · refine Or.inl ⟨mem_displayedClusters.2 ⟨hA.ne_empty, _, rfl⟩, fun h => ?_⟩
      rw [h, compl_univ] at hAc
      exact Finset.not_nonempty_empty hAc
    · refine Or.inr ⟨mem_displayedClusters.2 ⟨hAc.ne_empty, _, by rw [compl_compl]⟩, fun h => ?_⟩
      rw [compl_compl] at h
      rw [h, compl_univ] at hA
      exact Finset.not_nonempty_empty hA
  · have key : ∀ B ∈ N.displayedClusters c, B ≠ univ → ∃ e : SemidirectedArc hN hBin hX,
        e ∉ delSet hN hBin hX c ∧ (B = N.displayedCluster c (N.graph.target e.1.1) ∨
          B = (N.displayedCluster c (N.graph.target e.1.1))ᶜ) := by
      intro B hB hBu
      obtain ⟨hBe, v, rfl⟩ := mem_displayedClusters.1 hB
      exact exists_cluster_eq hN hBin hX c v hBe hBu
    rintro (⟨hA, hAu⟩ | ⟨hA, hAu⟩)
    · obtain ⟨e, he, h⟩ := key A hA hAu
      refine ⟨Finset.nonempty_of_ne_empty (mem_displayedClusters.1 hA).1, ?_, e, he, (hiff e he).2 h⟩
      by_contra hc
      rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hc
      exact hAu hc
    · obtain ⟨e, he, h⟩ := key _ hA hAu
      refine ⟨?_, Finset.nonempty_of_ne_empty (mem_displayedClusters.1 hA).1, e, he, (hiff e he).2 ?_⟩
      · by_contra hc
        rw [not_nonempty_iff_eq_empty] at hc
        rw [hc, compl_empty] at hAu
        exact hAu rfl
      · rcases h with h | h
        · exact Or.inr (by rw [← h, compl_compl])
        · exact Or.inl (by rw [← compl_compl A, h, compl_compl])

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hBin in
/-- Two distinct arcs of `𝒩⊕` into one vertex make it a hybrid node of `𝒩⊕`. -/
theorem two_le_indegree_lsaPlus {a b : N.belowArcs (lsa hN Set.univ Set.univ_nonempty) Set.univ} (hab : a ≠ b)
    (ht : N.graph.target a.1 = N.graph.target b.1) :
    2 ≤ (lsaPlus hN hX).graph.indegree ((lsaPlus hN hX).graph.target b) := by
  have := hN.finite_arcs
  have hsub : ({a, b} : Set (N.belowArcs (lsa hN Set.univ Set.univ_nonempty) Set.univ)) ⊆
      {f | (lsaPlus hN hX).graph.target f = (lsaPlus hN hX).graph.target b} := by
    rintro f (rfl | rfl)
    · exact Subtype.ext ht
    · rfl
  rw [← Set.ncard_pair hab]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **`c` deletes a hybrid edge of `N⁻` into each hybrid node of `N⁻`.** -/
theorem exists_mem_delSet (e : SemidirectedArc hN hBin hX) (he : (N.semidirected hN hBin hX).IsDirected e) :
    ∃ f ∈ delSet hN hBin hX c, (N.semidirected hN hBin hX).IsDirected f ∧
      (N.semidirected hN hBin hX).graph.target f = (N.semidirected hN hBin hX).graph.target e := by
  have := hN.finite_arcs
  have he' : 1 < (lsaPlus hN hX).graph.indegree ((lsaPlus hN hX).graph.target e.1) := he
  obtain ⟨a₁, a₂, ha₁, ha₂, hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 he'
  have ht₁ : N.graph.target a₁.1 = N.graph.target e.1.1 := congrArg Subtype.val ha₁
  have ht₂ : N.graph.target a₂.1 = N.graph.target e.1.1 := congrArg Subtype.val ha₂
  -- one of them is deleted
  obtain ⟨a, haD, hat⟩ : ∃ a : N.belowArcs (lsa hN Set.univ Set.univ_nonempty) Set.univ,
      a.1 ∈ N.deletedArcs c ∧ N.graph.target a.1 = N.graph.target e.1.1 := by
    by_cases h₁ : a₁.1 ∈ N.deletedArcs c
    · exact ⟨a₁, h₁, ht₁⟩
    · refine ⟨a₂, ?_, ht₂⟩
      by_contra h₂
      exact hne (Subtype.ext (eq_of_notMem_deletedArcs hN h₁ h₂ (ht₁.trans ht₂.symm)))
  have hlt : 2 ≤ (lsaPlus hN hX).graph.indegree ((lsaPlus hN hX).graph.target a) := by
    have : (lsaPlus hN hX).graph.target a = (lsaPlus hN hX).graph.target e.1 := Subtype.ext hat
    rw [this]
    exact he
  have har : a ≠ rootTreeArc hN hBin hX := by
    rintro rfl
    have h₁ := (rootTreeArc_spec hN hBin hX).2
    unfold IsTreeArc at h₁
    omega
  exact ⟨⟨a, har⟩, haD, hlt, semiV_ext hN hX hat⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **A set of edges of `N⁻` with a hybrid edge into each hybrid node contains the edges that some parent choice
deletes**: at a hybrid node, `c` keeps the other parent. -/
theorem exists_delSet_subset {D : Set (SemidirectedArc hN hBin hX)}
    (hD : ∀ e, (N.semidirected hN hBin hX).IsDirected e → ∃ f ∈ D, (N.semidirected hN hBin hX).IsDirected f ∧
      (N.semidirected hN hBin hX).graph.target f = (N.semidirected hN hBin hX).graph.target e) :
    ∃ c : N.ParentChoice, delSet hN hBin hX c ⊆ D := by
  have := hN.finite_arcs
  have hloc : ∀ v : {v : V // v ≠ N.root}, ∃ g : E, N.graph.target g = v.val ∧
      ∀ f : SemidirectedArc hN hBin hX, N.graph.target f.1.1 = v.val → f.1.1 ≠ g → f ∈ D := by
    intro v
    by_cases hdir : ∃ f₀ : SemidirectedArc hN hBin hX, N.graph.target f₀.1.1 = v.val ∧
        (N.semidirected hN hBin hX).IsDirected f₀
    · obtain ⟨f₀, hf₀v, hf₀d⟩ := hdir
      obtain ⟨f₁, hf₁D, hf₁d, hf₁t⟩ := hD f₀ hf₀d
      have hf₁v : N.graph.target f₁.1.1 = v.val := (congrArg (fun u => u.1.1) hf₁t).trans hf₀v
      have h2 : 2 ≤ N.graph.indegree v.val := by
        refine le_trans (show 2 ≤ (lsaPlus hN hX).graph.indegree ((lsaPlus hN hX).graph.target f₁.1) from hf₁d)
          (Set.ncard_le_ncard_of_injOn (fun e => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) (Set.toFinite _))
        intro a ha
        exact (congrArg Subtype.val ha).trans hf₁v
      have hin : N.graph.indegree v.val = 2 := by
        have hout : N.graph.outdegree v.val ≠ 0 := by
          intro h0
          obtain ⟨x, hx⟩ := (hN.leaves _).1 h0
          have := hN.leaf_indegree x
          rw [hx] at this
          omega
        have := hBin.2 v.val v.2 hout
        omega
      obtain ⟨k₁, k₂, -, hset⟩ := Set.ncard_eq_two.mp hin
      have hmem : ∀ a, N.graph.target a = v.val → a = k₁ ∨ a = k₂ := fun a ha => by
        have : a ∈ ({k₁, k₂} : Set E) := hset ▸ ha
        simpa using this
      obtain ⟨g, hgv, hgf₁⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < N.graph.indegree v.val by omega) f₁.1.1
      refine ⟨g, hgv, fun f hfv hfg => ?_⟩
      have hff : f.1.1 = f₁.1.1 := by
        rcases hmem _ hfv with h1 | h1 <;> rcases hmem _ hgv with h2 | h2 <;> rcases hmem _ hf₁v with h3 | h3 <;>
          first
          | exact h1.trans h3.symm
          | exact absurd (h1.trans h2.symm) hfg
          | exact absurd (h2.trans h3.symm) hgf₁
      rw [semiA_ext hN hBin hX hff]
      exact hf₁D
    · by_cases hex : ∃ f₀ : SemidirectedArc hN hBin hX, N.graph.target f₀.1.1 = v.val
      · obtain ⟨f₀, hf₀v⟩ := hex
        refine ⟨f₀.1.1, hf₀v, fun f hfv hff₀ => absurd ⟨f₀, hf₀v, ?_⟩ hdir⟩
        exact two_le_indegree_lsaPlus hN hX (fun h => hff₀ (congrArg Subtype.val h)) (hfv.trans hf₀v.symm)
      · obtain ⟨g, hg⟩ := (N.graph.one_le_indegree_iff v.val).mp (hN.nonroot_indegree v.val v.2)
        exact ⟨g, hg, fun f hfv _ => absurd ⟨f, hfv⟩ hex⟩
  choose g hg hgD using hloc
  refine ⟨fun v => ⟨g v, hg v⟩, fun f hf => ?_⟩
  have hne := hf (hN.target_ne_root f.1.1)
  exact hgD _ f rfl (Ne.symm hne)

end Minus

/-! ### The cycles of `N⁻` -/

section Cycle

variable {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
include hN hBin hLevel

omit [Fintype X] [DecidableEq X] in
/-- **A cycle has as many arcs as vertices**: each vertex of it has exactly two arcs of it. -/
theorem ncard_blobArcs {h : V} (hh₂ : 2 ≤ N.graph.indegree h) :
    (N.graph.blobArcs h).ncard = {u | N.graph.blobSetoid h u}.ncard := by
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  set A : Finset E := univ.filter (· ∈ N.graph.blobArcs h) with hAdef
  set B : Finset V := univ.filter (N.graph.blobSetoid h ·) with hBdef
  have hA : (N.graph.blobArcs h).ncard = A.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [A]
  have hB : {u | N.graph.blobSetoid h u}.ncard = B.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [B]
  have hs : ((A : Set E)).MapsTo N.graph.source B := fun f hf => by
    simp only [A, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simpa [B] using (mem_blobArcs_iff.1 hf).1
  have ht : ((A : Set E)).MapsTo N.graph.target B := fun f hf => by
    simp only [A, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simpa [B] using (mem_blobArcs_iff.1 hf).2
  have hdeg : ∀ u ∈ B, #{f ∈ A | N.graph.source f = u} + #{f ∈ A | N.graph.target f = u} = 2 := by
    intro u hu
    have hu' : N.graph.blobSetoid h u := by simpa [B] using hu
    obtain ⟨f, g, hfg, hf, hg, hfu, hgu⟩ := Quartet.exists_two_blobArcs hN hBin hLevel hh₂ hu'
    rw [← card_union_of_disjoint]
    · have heq : {f ∈ A | N.graph.source f = u} ∪ {f ∈ A | N.graph.target f = u} = {f, g} := by
        ext e
        simp only [A, mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro (⟨heb, hei⟩ | ⟨heb, hei⟩) <;> by_contra hcon <;> push Not at hcon <;>
            exact C.degLeTwo hN hLevel hh₂ u e f g heb hf hg (by unfold Incident; tauto) hfu hgu hcon.1 hcon.2 hfg
        · rintro (rfl | rfl)
          · rcases hfu with h' | h'
            · exact Or.inl ⟨hf, h'⟩
            · exact Or.inr ⟨hf, h'⟩
          · rcases hgu with h' | h'
            · exact Or.inl ⟨hg, h'⟩
            · exact Or.inr ⟨hg, h'⟩
      rw [heq, card_pair hfg]
    · refine disjoint_left.2 fun e he he' => ?_
      simp only [mem_filter] at he he'
      exact (hN.source_ne_target e).symm (he'.2.trans he.2.symm)
  have h1 := card_eq_sum_card_fiberwise hs
  have h2 := card_eq_sum_card_fiberwise ht
  have hsum : A.card + A.card = 2 * B.card :=
    calc A.card + A.card = ∑ b ∈ B, #{a ∈ A | N.graph.source a = b} + ∑ b ∈ B, #{a ∈ A | N.graph.target a = b} :=
          congrArg₂ (· + ·) h1 h2
      _ = ∑ _b ∈ B, 2 := by
          rw [← sum_add_distrib]
          exact sum_congr rfl hdeg
      _ = 2 * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [hA, hB]
  omega

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hN hBin hLevel in
/-- A directed path to a vertex that the target of `g` does not reach avoids `g`. -/
theorem walks_compl_of_not_reaches_target {g : E} {a b : V} (h : N.graph.Reaches a b)
    (hb : ¬ N.graph.Reaches (N.graph.target g) b) : N.graph.Walks {g}ᶜ a b := by
  induction h with
  | refl => exact .refl
  | @tail c d _ hcd ih =>
    obtain ⟨f, hfs, hft⟩ := hcd
    have hfg : f ≠ g := by
      rintro rfl
      exact hb (hft ▸ .refl)
    exact (ih fun hc => hb (hc.tail ⟨f, hfs, hft⟩)).tail ⟨f, hfg, Or.inl ⟨hfs, hft⟩⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hN hBin hLevel in
/-- A directed path from a vertex that does not reach the source of `g` avoids `g`. -/
theorem walks_compl_of_not_reaches_source {g : E} {a b : V} (h : N.graph.Reaches a b)
    (ha : ¬ N.graph.Reaches a (N.graph.source g)) : N.graph.Walks {g}ᶜ a b := by
  induction h with
  | refl => exact .refl
  | @tail c d hac hcd ih =>
    obtain ⟨f, hfs, hft⟩ := hcd
    have hfg : f ≠ g := by
      rintro rfl
      exact ha (hfs ▸ hac)
    exact ih.tail ⟨f, hfg, Or.inl ⟨hfs, hft⟩⟩

variable (hX : Nontrivial X)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hBin hLevel in
/-- **A vertex strictly below `LSA(X)` entered by a bridge has a taxon not below it**: else every path from the root to
a taxon would go through the bridge, and the vertex would be a stable ancestor of the taxa below `LSA(X)`. -/
theorem exists_not_reaches_of_isBridge {g : E} (hb : N.graph.underlying.IsBridge g)
    (hl : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.target g))
    (hne : N.graph.target g ≠ lsa hN Set.univ Set.univ_nonempty) :
    ∃ z, ¬ N.graph.Reaches (N.graph.target g) (N.leaf z) := by
  by_contra hall
  push Not at hall
  have hst : N.IsStableAncestor Set.univ (N.graph.target g) := by
    intro x _ hp
    have w₁ : N.graph.Walks {g}ᶜ (N.graph.source g) N.root := DirectedMultigraph.walks_symm _
      (walks_compl_of_not_reaches_target (hN.root_reaches _) (not_reaches_target_source hN.acyclic g))
    have w₂ : N.graph.Walks {g}ᶜ N.root (N.leaf x) := by
      refine Relation.ReflTransGen.mono ?_ _ _ hp.2.2
      rintro a b ⟨⟨f, hfs, hft⟩, -, hb'⟩
      refine ⟨f, fun hfg => hb' ?_, Or.inl ⟨hfs, hft⟩⟩
      rw [← hft, Set.mem_singleton_iff.1 hfg]
    have w₃ : N.graph.Walks {g}ᶜ (N.leaf x) (N.graph.target g) := DirectedMultigraph.walks_symm _
      (walks_compl_of_not_reaches_source (hall x) (not_reaches_target_source hN.acyclic g))
    exact (N.graph.isBridge_iff_not_walks_delete g).1 hb ((w₁.trans w₂).trans w₃)
  exact hne (eq_of_reaches_of_reaches hN.acyclic ((lsa_spec hN Set.univ Set.univ_nonempty).2 _ hst) hl)

omit [Fintype V] [Fintype E] [DecidableEq X] hLevel in
/-- An arc of a cycle of `N⁻` is an arc of `𝒩⊕`. -/
theorem reaches_source_of_mem_blobArcs {h : V} (hC : IsMinusCycle N h) {f : E} (hf : f ∈ N.graph.blobArcs h) :
    N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source f) :=
  (Quartet.mem_belowArcs_of_mem_trekArcs (Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩) hX (hC.2 f hf)).1

omit [DecidableEq X] in
/-- **A taxon attaches at every vertex of a cycle of `N⁻` other than `LSA(X)`**: the vertex has a third arc, a bridge,
with taxa beyond it. -/
theorem exists_isAttachment_of_ne_lsa {h u : V} (hC : IsMinusCycle N h) (hu : N.graph.blobSetoid h u)
    (hul : u ≠ lsa hN Set.univ Set.univ_nonempty) : ∃ x, IsAttachment N h x u := by
  have := hN.finite_arcs
  have hh₂ := hC.1
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  have hx : ∀ x, ¬ N.graph.blobSetoid h (N.leaf x) := leaf_not_sameBlob hN .refl hh₂
  obtain ⟨f, g, hfg, hf, hg, hfu, hgu⟩ := Quartet.exists_two_blobArcs hN hBin hLevel hh₂ hu
  have hfl := reaches_source_of_mem_blobArcs hN hBin hX hC hf
  have hlu : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) u := by
    rcases hfu with h' | h'
    · exact h' ▸ hfl
    · exact h' ▸ hfl.tail ⟨f, rfl, rfl⟩
  have hur : u ≠ N.root := by
    rintro rfl
    exact hul (eq_of_reaches_of_reaches hN.acyclic (hN.root_reaches _) hlu)
  have hout : N.graph.outdegree u ≠ 0 := fun h0 => by
    obtain ⟨x, hx'⟩ := (hN.leaves u).1 h0
    exact hx x (hx' ▸ hu)
  have h3 := hBin.2 u hur hout
  -- a third arc at `u`, off the cycle
  obtain ⟨k, hkinc, hkb⟩ : ∃ k, (N.graph.source k = u ∨ N.graph.target k = u) ∧ k ∉ N.graph.blobArcs h := by
    by_contra hall
    push Not at hall
    have hsub : {e | N.graph.target e = u} ∪ {e | N.graph.source e = u} ⊆ ({f, g} : Set E) := by
      intro e he
      have hinc : N.Incident e u := by
        rcases he with he | he
        · exact Or.inr he
        · exact Or.inl he
      by_contra hcon
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcon
      push Not at hcon
      exact C.degLeTwo hN hLevel hh₂ u e f g (hall e hinc) hf hg hinc hfu hgu hcon.1 hcon.2 hfg
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq (Set.disjoint_left.2 fun e (he : N.graph.target e = u) (he' : N.graph.source e = u) =>
        (hN.source_ne_target e).symm (he.trans he'.symm))
      (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hfg] at hle
    unfold DirectedMultigraph.indegree DirectedMultigraph.outdegree at h3
    omega
  have hkbr : N.graph.underlying.IsBridge k := by
    by_contra hnb
    refine hkb (mem_blobArcs_iff.2 ?_)
    have hsame := sameBlob_of_not_isBridge hnb
    rcases hkinc with h' | h'
    · rw [← h'] at hu
      exact ⟨hu, sameBlob_trans hu hsame⟩
    · rw [← h'] at hu
      exact ⟨sameBlob_trans hu (sameBlob_symm hsame), hu⟩
  rcases hkinc with hs | ht
  · obtain ⟨z, hz⟩ := exists_reaches_leaf hN (N.graph.target k)
    have hub : N.graph.blobSetoid h (N.graph.source k) := hs ▸ hu
    exact ⟨z, Quartet.isAttachment_of_bridge hN (hx z) (w := N.graph.target k) hkbr hu (Or.inl ⟨hs, rfl⟩)
      (blockWalk_symm (blockWalk_of_reaches hz fun w hw _ hbw => not_sameBlob_of_reaches_exit hN hkbr hub hw hbw))⟩
  · have hub : N.graph.blobSetoid h (N.graph.target k) := ht ▸ hu
    obtain ⟨z, hz⟩ := exists_not_reaches_of_isBridge hN hX hkbr (ht ▸ hlu) (ht ▸ hul)
    have hnz : ∀ w, N.graph.Reaches w (N.leaf z) → ¬ N.graph.blobSetoid h w := fun w hwz hbw =>
      hz ((reaches_of_sameBlob hN hkbr (sameBlob_trans (sameBlob_symm hub) hbw)).trans hwz)
    have hns : ∀ w, N.graph.Reaches w (N.graph.source k) → ¬ N.graph.blobSetoid h w := fun w hws hbw =>
      hN.not_reaches_target_source k ((reaches_of_sameBlob hN hkbr (sameBlob_trans (sameBlob_symm hub) hbw)).trans hws)
    exact ⟨z, Quartet.isAttachment_of_bridge hN (hx z) (w := N.graph.source k) hkbr hu (Or.inr ⟨ht, rfl⟩)
      (blockWalk_trans (blockWalk_symm (blockWalk_of_reaches (hN.root_reaches _) fun w _ hwz => hnz w hwz))
        (blockWalk_of_reaches (hN.root_reaches _) fun w _ hws => hns w hws))⟩

omit [DecidableEq X] in
/-- **A vertex of a cycle of `N⁻` has degree two before suppression exactly when it is `LSA(X)`.** -/
theorem keptDegree_ne_two_iff {h u : V} (hC : IsMinusCycle N h) (hu : N.graph.blobSetoid h u) :
    Quartet.keptDegree N univ u ≠ 2 ↔ u ≠ lsa hN Set.univ Set.univ_nonempty := by
  constructor
  · rintro hne rfl
    apply hne
    have hle := Quartet.keptDegree_lsa_le hN (lsa_spec hN Set.univ Set.univ_nonempty) univ
    have h2 := RootedNetwork.outdegree_le_two_of_isBinary hN hBin (lsa hN Set.univ Set.univ_nonempty)
    obtain ⟨f, g, hfg, hf, hg, hfu, hgu⟩ := Quartet.exists_two_blobArcs hN hBin hLevel hC.1 hu
    have hge : 2 ≤ Quartet.keptDegree N univ (lsa hN Set.univ Set.univ_nonempty) := by
      rw [Quartet.keptDegree_eq_ncard hN]
      have hsub : ({f, g} : Set E) ⊆ {e | e ∈ Quartet.trekArcs N univ ∧
          (N.graph.target e = lsa hN Set.univ Set.univ_nonempty ∨
            N.graph.source e = lsa hN Set.univ Set.univ_nonempty)} := by
        rintro e (rfl | rfl)
        · exact ⟨hC.2 _ hf, hfu.symm⟩
        · exact ⟨hC.2 _ hg, hgu.symm⟩
      rw [← Set.ncard_pair hfg]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · intro hul
    obtain ⟨x, hx⟩ := exists_isAttachment_of_ne_lsa hN hBin hLevel hX hC hu hul
    exact (Quartet.keptDegree_ne_two_iff hN hBin hLevel hC hu).2 ⟨x, mem_univ x, hx⟩

omit [DecidableEq X] in
/-- `rootTreeArc` is an arc of a cycle of `N⁻` exactly when `LSA(X)` is a vertex of it. -/
theorem rootTreeArc_mem_blobArcs_iff {h : V} (hC : IsMinusCycle N h) :
    (rootTreeArc hN hBin hX).1 ∈ N.graph.blobArcs h ↔
      N.graph.blobSetoid h (lsa hN Set.univ Set.univ_nonempty) := by
  constructor
  · intro hr
    have := (mem_blobArcs_iff.1 hr).1
    rwa [source_rootTreeArc] at this
  · intro hl
    obtain ⟨f, g, hfg, hf, hg, hfu, hgu⟩ := Quartet.exists_two_blobArcs hN hBin hLevel hC.1 hl
    have hsrc : ∀ {k : E}, k ∈ N.graph.blobArcs h → (N.graph.source k = lsa hN Set.univ Set.univ_nonempty ∨
        N.graph.target k = lsa hN Set.univ Set.univ_nonempty) →
        N.graph.source k = lsa hN Set.univ Set.univ_nonempty := by
      intro k hk hinc
      rcases hinc with h' | h'
      · exact h'
      · exact absurd (h' ▸ reaches_source_of_mem_blobArcs hN hBin hX hC hk)
          (not_reaches_target_source hN.acyclic k)
    by_contra hr
    have hfr : f ≠ (rootTreeArc hN hBin hX).1 := fun h' => hr (h' ▸ hf)
    have hgr : g ≠ (rootTreeArc hN hBin hX).1 := fun h' => hr (h' ▸ hg)
    exact hfg (Quartet.eq_of_source_eq_lsa (Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩) hX (hsrc hf hfu)
      (hsrc hg hgu) hfr hgr)

omit [DecidableEq X] in
/-- **The edges of `N⁻` on a cycle are as many as its size.** The arcs of `𝒩⊕` on it are as many as its vertices; if
`LSA(X)` is one of them, `rootTreeArc` is merged and `LSA(X)` is suppressed. -/
theorem ncard_edges_cycle {h : V} (hC : IsMinusCycle N h) :
    {e : SemidirectedArc hN hBin hX | e.1.1 ∈ N.graph.blobArcs h}.ncard = minusCycleSize N h := by
  have himg : (fun e : SemidirectedArc hN hBin hX => e.1.1) '' {e | e.1.1 ∈ N.graph.blobArcs h} =
      N.graph.blobArcs h \ {(rootTreeArc hN hBin hX).1} := by
    ext f
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨he, fun h' => e.2 (Subtype.ext h')⟩
    · rintro ⟨hf, hfr⟩
      obtain ⟨e, rfl⟩ := exists_semiArc hN hBin hX (reaches_source_of_mem_blobArcs hN hBin hX hC hf) hfr
      exact ⟨e, hf, rfl⟩
  have hsize : {u | N.graph.blobSetoid h u ∧ Quartet.keptDegree N univ u ≠ 2} =
      {u | N.graph.blobSetoid h u} \ {lsa hN Set.univ Set.univ_nonempty} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    exact and_congr_right fun hu => keptDegree_ne_two_iff hN hBin hLevel hX hC hu
  rw [← Set.ncard_image_of_injective _ (fun a b h => semiA_ext hN hBin hX h), himg, minusCycleSize,
    Quartet.cycleSize, hsize]
  have hcard := ncard_blobArcs hN hBin hLevel hC.1
  by_cases hl : N.graph.blobSetoid h (lsa hN Set.univ Set.univ_nonempty)
  · have h₁ := Set.ncard_sdiff_singleton_add_one ((rootTreeArc_mem_blobArcs_iff hN hBin hLevel hX hC).2 hl)
      (Set.toFinite _)
    have h₂ := Set.ncard_sdiff_singleton_add_one (s := {u | N.graph.blobSetoid h u}) hl (Set.toFinite _)
    omega
  · rw [Set.sdiff_singleton_eq_self (fun h' => hl ((rootTreeArc_mem_blobArcs_iff hN hBin hLevel hX hC).1 h')),
      Set.sdiff_singleton_eq_self (s := {u | N.graph.blobSetoid h u}) hl, hcard]

omit [DecidableEq X] in
/-- The hybrid edges of `N⁻` on a cycle are the two arcs into its hybrid node: by `reticulation_unique`, no other
vertex of the cycle is a hybrid node. -/
theorem directed_edges_cycle {h : V} (hC : IsMinusCycle N h) :
    ∃ a₁ a₂ : SemidirectedArc hN hBin hX, a₁ ≠ a₂ ∧
      {e : SemidirectedArc hN hBin hX | e.1.1 ∈ N.graph.blobArcs h ∧ (N.semidirected hN hBin hX).IsDirected e} =
        {a₁, a₂} := by
  have := hN.finite_arcs
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hC.1
  have hk₁ : k₁ ∈ N.graph.blobArcs h := mem_blobArcs_iff.2 ⟨C.source₁_sameBlob hN, C.target₁ ▸ C.reticulation⟩
  have hk₂ : k₂ ∈ N.graph.blobArcs h := mem_blobArcs_iff.2 ⟨C.swap.source₁_sameBlob hN, C.target₂ ▸ C.reticulation⟩
  have hkr : ∀ {k : E}, N.graph.target k = h → k ≠ (rootTreeArc hN hBin hX).1 := by
    intro k hk hkr
    have h1 := isTreeArc_rootTreeArc hN hBin hX
    unfold IsTreeArc at h1
    rw [← hkr, hk] at h1
    have := hC.1
    omega
  obtain ⟨a₁, ha₁⟩ := exists_semiArc hN hBin hX (reaches_source_of_mem_blobArcs hN hBin hX hC hk₁)
    (hkr C.target₁)
  obtain ⟨a₂, ha₂⟩ := exists_semiArc hN hBin hX (reaches_source_of_mem_blobArcs hN hBin hX hC hk₂)
    (hkr C.target₂)
  have hne : a₁ ≠ a₂ := fun h' => C.ne (ha₁.symm.trans ((congrArg (fun e => e.1.1) h').trans ha₂))
  have ht : N.graph.target a₁.1.1 = N.graph.target a₂.1.1 := by rw [ha₁, ha₂, C.target₁, C.target₂]
  refine ⟨a₁, a₂, hne, ?_⟩
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨heb, hed⟩
    have h2 : 2 ≤ N.graph.indegree (N.graph.target e.1.1) := by
      refine le_trans (show 2 ≤ (lsaPlus hN hX).graph.indegree ((lsaPlus hN hX).graph.target e.1) from hed)
        (Set.ncard_le_ncard_of_injOn (fun e => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) (Set.toFinite _))
      intro a ha
      exact congrArg Subtype.val ha
    have heq := reticulation_unique hN hLevel .refl hC.1 (mem_blobArcs_iff.1 heb).2 h2
    rcases C.arcs e.1.1 heq.symm with h' | h'
    · exact Or.inl (semiA_ext hN hBin hX (h'.trans ha₁.symm))
    · exact Or.inr (semiA_ext hN hBin hX (h'.trans ha₂.symm))
  · rintro (rfl | rfl)
    · exact ⟨ha₁ ▸ hk₁, two_le_indegree_lsaPlus hN hX (fun h' => hne (Subtype.ext h').symm) ht.symm⟩
    · exact ⟨ha₂ ▸ hk₂, two_le_indegree_lsaPlus hN hX (fun h' => hne (Subtype.ext h')) ht⟩

end Cycle

end GB

/-- **The grove as printed is the grove read on `N⁺`**: on a binary level-1 network, the trees that Definition 13 displays
on `N⁻` are those of the parent choices of `N⁺`.

The paper prints no proof. A parent choice `c` deletes a hybrid edge into each hybrid node; the edges it keeps form a
tree on the vertices of `N⁻`, in which the side of an edge is the cluster of its target under `c` or its complement,
so the tree read is that of `c`. Conversely, for deletions `D` as in Definition 13, a parent choice keeping at each
hybrid node a parent whose other hybrid edge is in `D` deletes only edges of `D`; the edges that `D` keeps join the
taxa inside the tree of `c`, so their splits are its splits. The statement holds for every binary network, of level
1 or not. -/
theorem isDisplayedTree_semidirected_iff {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hX : Nontrivial X) (T : Finset (Finset X)) :
    IsDisplayedTree (N.semidirected hN hBin hX) T ↔ T ∈ grove N := by
  constructor
  · rintro ⟨D, hD, hconn, -, rfl⟩
    obtain ⟨c, hc⟩ := GB.exists_delSet_subset hN hBin hX hD
    refine mem_image.2 ⟨c, mem_univ _, ?_⟩
    rw [GB.minusTreeSides_eq_of_subset _ hc hconn fun e he => GB.not_walks_of_notMem hN hBin hX c he,
      GB.minusTreeSides_delSet]
  · intro hT
    obtain ⟨c, -, rfl⟩ := mem_image.1 hT
    exact ⟨GB.delSet hN hBin hX c, GB.exists_mem_delSet hN hBin hX c, GB.walks_leaf hN hBin hX c,
      fun e he _ => GB.not_walks_of_notMem hN hBin hX c he, (GB.minusTreeSides_delSet hN hBin hX c).symm⟩

/-- The grove of `N⁻` as printed is the grove read on `N⁺` (`isDisplayedTree_semidirected_iff`). -/
theorem groveOf_semidirected {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hX : Nontrivial X) : groveOf (N.semidirected hN hBin hX) = grove N := by
  ext T
  simp only [groveOf, mem_filter, mem_univ, true_and]
  exact isDisplayedTree_semidirected_iff hN hBin hX T

variable {N : RootedNetwork V E X}

omit [DecidableEq X] in
/-- **The undirected edges of a cycle** (`cl:cycle-edges`): "Any `k`-cycle in `N⁻` is then composed of `k - 2` cycle
edges and 2 hybrid edges" (line 1209): the undirected edges of `N⁻` on the cycle.

The paper prints no proof. The edges of `N⁻` on the cycle of `h` are as many as its size (`GB.ncard_edges_cycle`), and
two of them are hybrid (`card_cycle_directed`). -/
theorem card_cycle_undirected (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : Nontrivial X)
    {h : V} (hC : IsMinusCycle N h) :
    {e : SemidirectedArc hN hBin hX | e.1.1 ∈ N.graph.blobArcs h ∧
      ¬ (N.semidirected hN hBin hX).IsDirected e}.ncard = minusCycleSize N h - 2 := by
  obtain ⟨a₁, a₂, hne, hdir⟩ := GB.directed_edges_cycle hN hBin hLevel hX hC
  have hsplit : {e : SemidirectedArc hN hBin hX | e.1.1 ∈ N.graph.blobArcs h} =
      {e | e.1.1 ∈ N.graph.blobArcs h ∧ ¬ (N.semidirected hN hBin hX).IsDirected e} ∪
        {e | e.1.1 ∈ N.graph.blobArcs h ∧ (N.semidirected hN hBin hX).IsDirected e} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hcard := GB.ncard_edges_cycle hN hBin hLevel hX hC
  rw [hsplit, Set.ncard_union_eq (by rw [Set.disjoint_left]; rintro e ⟨-, he⟩ ⟨-, he'⟩; exact he he') (Set.toFinite _)
    (Set.toFinite _), hdir, Set.ncard_pair hne] at hcard
  omega

omit [DecidableEq X] in
/-- **The hybrid edges of a cycle** (`cl:cycle-edges`, line 1209): the two arcs into `h`, the only hybrid node of its
cycle (`PhyloNetwork.Level1.reticulation_unique`). -/
theorem card_cycle_directed (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : Nontrivial X)
    {h : V} (hC : IsMinusCycle N h) :
    {e : SemidirectedArc hN hBin hX | e.1.1 ∈ N.graph.blobArcs h ∧
      (N.semidirected hN hBin hX).IsDirected e}.ncard = 2 := by
  obtain ⟨a₁, a₂, hne, hdir⟩ := GB.directed_edges_cycle hN hBin hLevel hX hC
  rw [hdir, Set.ncard_pair hne]

end Nanuq
