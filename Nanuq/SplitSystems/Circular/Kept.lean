module

public import Nanuq.QuartetDistance.Contract

/-!
# Definition 5 at all the taxa keeps every arc below `LSA(X)`

On a binary level-1 network, every arc below `LSA(X)` lies on a wedge path between two taxa, so on a simple trek of
`N⁻` (`mem_trekArcs_univ`): `Nanuq.Quartet.tildeGraph` at the set of all taxa contracts the 2- and 3-cycles of all of
`N⁻`. A cut edge has taxa on both sides, since otherwise its target would be a stable ancestor of the taxa below
`LSA(X)`; an arc of a cycle has a taxon below the hybrid node and one not below it, for the same reason at the arc below
the hybrid node (`exists_isQuartetCycle`).

Helper declarations of `Nanuq/SplitSystems/Circular.lean`, in the namespace `Nanuq.CC`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.CC

variable {V E X : Type*} {N : RootedNetwork V E X}

/-- **The target of a cut edge with all the taxa below it is a stable ancestor of the taxa**: a path from the root to a
taxon crosses the cut edge. -/
theorem isStableAncestor_of_isBridge (hN : N.IsPhylogenetic) {g : E} (hg : N.graph.underlying.IsBridge g)
    (hall : ∀ x, N.graph.Reaches (N.graph.target g) (N.leaf x)) :
    N.IsStableAncestor Set.univ (N.graph.target g) := by
  obtain ⟨S, hS, ht, hs⟩ := DirectedMultigraph.exists_oriented_cut hg
  have hroot : N.root ∉ S := fun h =>
    hs (DirectedMultigraph.mem_of_reaches_of_cut hS hs (hN.root_reaches _) h)
  rintro x - ⟨-, -, hp⟩
  have key : ∀ u, Relation.ReflTransGen (fun a b => N.graph.Adj a b ∧ a ≠ N.graph.target g ∧
      b ≠ N.graph.target g) N.root u → u ∉ S := by
    intro u hu
    induction hu with
    | refl => exact hroot
    | @tail a b _ hab ih =>
      obtain ⟨⟨f, rfl, rfl⟩, -, hb⟩ := hab
      intro hbS
      have hfg := (hS f).1 (Or.inr ⟨hbS, ih⟩)
      exact hb (hfg ▸ rfl)
  exact key _ hp (DirectedMultigraph.mem_of_reaches_of_cut hS hs (hall x) ht)

variable [Fintype V] [Fintype E] [Fintype X] [Nonempty X]

/-- **Every arc below `LSA(X)` is kept by Definition 5 at all the taxa.** -/
theorem mem_trekArcs_univ (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N) {e : E}
    (he : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source e)) :
    e ∈ Quartet.trekArcs N univ := by
  have hA := hN.acyclic
  set l := lsa hN Set.univ Set.univ_nonempty
  obtain ⟨hst, hleast⟩ := lsa_spec hN Set.univ Set.univ_nonempty
  rw [Quartet.trekArcs_eq_wedgeArcs hN]
  by_cases hb : N.graph.underlying.IsBridge e
  · -- a taxon not below the target
    obtain ⟨y, hy⟩ : ∃ y, ¬ N.graph.Reaches (N.graph.target e) (N.leaf y) := by
      by_contra hall
      push Not at hall
      have hst' := isStableAncestor_of_isBridge hN hb hall
      have h₁ : N.graph.Reaches (N.graph.target e) l := hleast _ hst'
      exact hA _ (Relation.TransGen.head' ⟨e, rfl, rfl⟩ (h₁.trans he))
    obtain ⟨x, hx⟩ := exists_reaches_leaf hN (N.graph.target e)
    obtain ⟨P₀, hP₀⟩ := exists_isDirPath (hN.root_reaches (N.graph.source e))
    obtain ⟨P₁, hP₁⟩ := exists_isDirPath hx
    have hP : N.IsDirPath N.root (P₀ ++ e :: P₁) (N.leaf x) := hP₀.append ⟨rfl, hP₁⟩
    obtain ⟨Q, hQ⟩ := exists_isDirPath (hN.root_reaches (N.leaf y))
    obtain ⟨u, Pa, Pb, Qb, hPeq, hPa, -, hw⟩ := exists_isWedgePath hA hP hQ
    have hxy : x ≠ y := by
      rintro rfl
      exact hy hx
    refine ⟨x, Finset.mem_coe.2 (mem_univ _), y, Finset.mem_coe.2 (mem_univ _), hxy, u, Pb, Qb, hw, Or.inl ?_⟩
    have hmem : e ∈ Pa ++ Pb := by
      rw [← hPeq]
      simp
    rcases List.mem_append.1 hmem with hea | heb
    · exact absurd ((hPa.reaches_of_mem hea).2.trans hw.right.reaches) hy
    · exact heb
  · obtain ⟨h, hh₂, heh⟩ := Quartet.exists_reticulation_of_not_isBridge hN hb
    obtain ⟨a, ha⟩ := exists_reaches_leaf hN h
    -- a taxon not below the hybrid node
    obtain ⟨c, hc⟩ : ∃ c, ¬ N.graph.Reaches h (N.leaf c) := by
      by_contra hall
      push Not at hall
      obtain ⟨g, hgs, hgu, hgb⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hh₂
      have hleaf : ∀ x, N.leaf x ≠ h := by
        intro x hx
        have := hN.leaf_indegree x
        rw [hx] at this
        omega
      have hst' := isStableAncestor_of_isBridge hN hgb fun x =>
        reaches_target_of_unique_out hgu (hall x) (hleaf x)
      have h₁ : N.graph.Reaches (N.graph.target g) l := hleast _ hst'
      -- the source of `e` is on the side of `g` below it, and `h` is not
      obtain ⟨S, hS, ht, hs⟩ := DirectedMultigraph.exists_oriented_cut hgb
      have hsrc : N.graph.source e ∈ S := DirectedMultigraph.mem_of_reaches_of_cut hS hs (h₁.trans he) ht
      have hhS : h ∉ S := hgs ▸ hs
      exact hhS ((DirectedMultigraph.mem_iff_of_blobSetoid N.graph hS
        (Quotient.sound (sameBlob_symm (mem_blobArcs_iff.1 heh).1))).1 hsrc)
    exact Quartet.blobArcs_subset_wedgeArcs hN hBin hLevel hh₂ (Finset.mem_coe.2 (mem_univ a))
      (Finset.mem_coe.2 (mem_univ c)) ha hc e heh

/-- **An arc below `LSA(X)` that is not a bridge is on a cycle of `N⁻`**: a taxon is below its hybrid node `h`, and one
is not, since otherwise the bridge out of `h` would make a stable ancestor of the taxa strictly below `LSA(X)`, above
the source of the arc. -/
theorem exists_isQuartetCycle (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N) {e : E}
    (hb : ¬ N.graph.underlying.IsBridge e)
    (he : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source e)) :
    ∃ h, Quartet.IsQuartetCycle N univ h ∧ e ∈ N.graph.blobArcs h := by
  set l := lsa hN Set.univ Set.univ_nonempty
  obtain ⟨-, hleast⟩ := lsa_spec hN Set.univ Set.univ_nonempty
  obtain ⟨h, hh₂, heh⟩ := Quartet.exists_reticulation_of_not_isBridge hN hb
  obtain ⟨a, ha⟩ := exists_reaches_leaf hN h
  obtain ⟨c, hc⟩ : ∃ c, ¬ N.graph.Reaches h (N.leaf c) := by
    by_contra hall
    push Not at hall
    obtain ⟨g, hgs, hgu, hgb⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hh₂
    have hleaf : ∀ x, N.leaf x ≠ h := by
      intro x hx
      have := hN.leaf_indegree x
      rw [hx] at this
      omega
    have hst' := isStableAncestor_of_isBridge hN hgb fun x =>
      reaches_target_of_unique_out hgu (hall x) (hleaf x)
    have h₁ : N.graph.Reaches (N.graph.target g) l := hleast _ hst'
    obtain ⟨S, hS, ht, hs⟩ := DirectedMultigraph.exists_oriented_cut hgb
    have hsrc : N.graph.source e ∈ S := DirectedMultigraph.mem_of_reaches_of_cut hS hs (h₁.trans he) ht
    have hhS : h ∉ S := hgs ▸ hs
    exact hhS ((DirectedMultigraph.mem_iff_of_blobSetoid N.graph hS
      (Quotient.sound (sameBlob_symm (mem_blobArcs_iff.1 heh).1))).1 hsrc)
  refine ⟨h, ⟨hh₂, fun f hf => ?_⟩, heh⟩
  rw [Quartet.trekArcs_eq_wedgeArcs hN]
  exact Quartet.blobArcs_subset_wedgeArcs hN hBin hLevel hh₂ (Finset.mem_coe.2 (mem_univ a))
    (Finset.mem_coe.2 (mem_univ c)) ha hc f hf

end Nanuq.CC
