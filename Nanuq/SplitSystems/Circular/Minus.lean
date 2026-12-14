module

public import Nanuq.SplitSystems.Circular.Contained
public import Nanuq.Networks.Semidirected
public import Allman2023.Networks.TreeBlobs

/-!
# The degrees of the vertices of `N⁻`

A vertex of `N⁻` has its degree in `N` (`nodeDegree_semidirected`): the merged edge at the child of the tree arc
leaving `LSA(X)` takes the place of that arc. So the vertices of `N⁻` have degree three, or one at the taxa
(`nodeDegree_semidirected_cases`).

Helper declarations of `Nanuq/SplitSystems/Circular.lean`, in the namespace `Nanuq.CC`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork
open Allman2023 (nodeDegree IsBinaryNetwork semidirected lsaNode)
open scoped Classical

namespace Nanuq.CC

variable {V E X : Type*} {N : RootedNetwork V E X} (hN : IsBinaryNetwork N) (hX : Nontrivial X)

/-- The arc of `N⁻` of an arc of `N` below `LSA(X)` other than the tree arc merged at `LSA(X)`. -/
def semiArcOf {e : E} (he : e ∈ N.belowArcs (lsaNode hN hX) Set.univ)
    (he₀ : e ≠ (rootTreeArc hN.isPhylogenetic hN.isBinary hX).1) :
    SemidirectedArc hN.isPhylogenetic hN.isBinary hX :=
  ⟨⟨e, he⟩, fun h => he₀ (congrArg Subtype.val h)⟩

/-- **A vertex of `N⁻` has its degree in `N`.** At the child of the tree arc merged at `LSA(X)`, the merged edge leaves
it in place of that arc entering it. -/
theorem nodeDegree_semidirected (v : SemidirectedVertex hN.isPhylogenetic hX) :
    nodeDegree (semidirected hN hX).graph v = nodeDegree N.graph v.1.1 := by
  have hP := hN.isPhylogenetic
  have : Finite E := hN.finite_arcs
  set l := lsaNode hN hX with hl
  set e₀ := (rootTreeArc hP hN.isBinary hX).1 with he₀def
  have he₀ : N.graph.source e₀ = l := Quartet.source_rootTreeArc hN hX
  have hvl : v.1.1 ≠ l := Quartet.semiV_ne_lsa hN hX v
  have hlv : N.graph.Reaches l v.1.1 := v.1.2.1
  have hvnl : ¬ N.graph.Reaches v.1.1 l := fun h => hvl (eq_of_reaches_of_reaches hP.acyclic h hlv)
  have hbelow : ∀ e, (N.graph.source e = v.1.1 ∨ N.graph.target e = v.1.1) → e ∈ N.belowArcs l Set.univ := by
    intro e he
    refine (External.Allman2023.mem_belowArcs_univ_iff hN hX e).2 fun h => hvnl ?_
    rcases he with he | he
    · rw [← he]
      exact (Relation.ReflTransGen.single ⟨e, rfl, rfl⟩).trans h
    · rw [← he]
      exact h
  -- `e₀` is the only arc into its child
  have hT : N.IsTreeArc e₀ :=
    Quartet.isTreeArc_of_lsaPlus hN hX (rootTreeArc_spec hP hN.isBinary hX).2
  have hin₀ : ∀ e, N.graph.target e = N.graph.target e₀ → e = e₀ := fun e he =>
    PhyloNetwork.Level1.eq_of_indegree_le_one hP (le_of_eq hT) he
  have hψ : Function.Injective fun k : SemidirectedArc hP hN.isBinary hX => k.1.1 :=
    fun a b h => Subtype.ext (Subtype.ext h)
  have hval : ∀ u w : SemidirectedVertex hP hX, u = w ↔ u.1.1 = w.1.1 :=
    fun u w => ⟨fun h => h ▸ rfl, fun h => Subtype.ext (Subtype.ext h)⟩
  -- the arcs entering `v`
  have hin : (semidirected hN hX).graph.indegree v + (if v.1.1 = N.graph.target e₀ then 1 else 0) =
      N.graph.indegree v.1.1 := by
    have himg : (fun k : SemidirectedArc hP hN.isBinary hX => k.1.1) ''
        {k | (semidirected hN hX).graph.target k = v} = {e | N.graph.target e = v.1.1 ∧ e ≠ e₀} := by
      ext e
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨(hval _ _).1 hk, fun h => k.2 (Subtype.ext h)⟩
      · rintro ⟨he, hne⟩
        exact ⟨semiArcOf hN hX (hbelow e (Or.inr he)) hne, (hval _ _).2 he, rfl⟩
    have h₀ : (semidirected hN hX).graph.indegree v = {e | N.graph.target e = v.1.1 ∧ e ≠ e₀}.ncard := by
      rw [DirectedMultigraph.indegree, ← Set.ncard_image_of_injective _ hψ, himg]
    rw [h₀]
    split_ifs with hc
    · have h₁ : {e | N.graph.target e = v.1.1 ∧ e ≠ e₀} = ∅ :=
        Set.eq_empty_of_forall_notMem fun e ⟨he, hne⟩ => hne (hin₀ e (he.trans hc))
      have h₂ : {e | N.graph.target e = v.1.1} = {e₀} := by
        ext e
        exact ⟨fun he => hin₀ e (he.trans hc), fun he => he ▸ hc.symm⟩
      rw [h₁, DirectedMultigraph.indegree, h₂, Set.ncard_empty, Set.ncard_singleton]
    · have : {e | N.graph.target e = v.1.1 ∧ e ≠ e₀} = {e | N.graph.target e = v.1.1} := by
        ext e
        exact ⟨fun h => h.1, fun he => ⟨he, fun h => hc (h ▸ he).symm⟩⟩
      rw [this, add_zero]
      rfl
  -- the arcs leaving `v`
  have hout : (semidirected hN hX).graph.outdegree v =
      N.graph.outdegree v.1.1 + (if v.1.1 = N.graph.target e₀ then 1 else 0) := by
    have himg : (fun k : SemidirectedArc hP hN.isBinary hX => k.1.1) ''
        {k | (semidirected hN hX).graph.source k = v} =
        {e | N.graph.source e = v.1.1} ∪ {e | N.graph.source e = l ∧ e ≠ e₀ ∧ v.1.1 = N.graph.target e₀} := by
      ext e
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk' := (hval _ _).1 hk
        by_cases hs : N.graph.source k.1.1 = l
        · rw [Quartet.semidirected_source_val_of_eq hN hX k hs] at hk'
          exact Or.inr ⟨hs, fun h => k.2 (Subtype.ext h), hk'.symm⟩
        · rw [Quartet.semidirected_source_val_of_ne hN hX k hs] at hk'
          exact Or.inl hk'
      · rintro (he | ⟨he, hne, hc⟩)
        · have hne : e ≠ e₀ := fun h => hvl (he ▸ h ▸ he₀)
          have hs : N.graph.source e ≠ l := he ▸ hvl
          refine ⟨semiArcOf hN hX (hbelow e (Or.inl he)) hne, (hval _ _).2 ?_, rfl⟩
          rw [Quartet.semidirected_source_val_of_ne hN hX _ hs]
          exact he
        · have hb : e ∈ N.belowArcs l Set.univ := Quartet.mem_belowArcs_of_reaches hN hX (he ▸ .refl)
          refine ⟨semiArcOf hN hX hb hne, (hval _ _).2 ?_, rfl⟩
          rw [Quartet.semidirected_source_val_of_eq hN hX _ he]
          exact hc.symm
    have hdisj : Disjoint {e | N.graph.source e = v.1.1}
        {e | N.graph.source e = l ∧ e ≠ e₀ ∧ v.1.1 = N.graph.target e₀} :=
      Set.disjoint_left.2 fun e h₁ h₂ => hvl (h₁.symm.trans h₂.1)
    rw [DirectedMultigraph.outdegree, ← Set.ncard_image_of_injective _ hψ, himg,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), DirectedMultigraph.outdegree]
    congr 1
    split_ifs with hc
    · -- the other arc leaving `LSA(X)`
      have hout2 := lsaPlus_outdegree_root hP hN.isBinary hX
      obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.1 hout2
      have hsrc : ∀ f : N.belowArcs l Set.univ, (lsaPlus hP hX).graph.source f = (lsaPlus hP hX).root ↔
          N.graph.source f.1 = l := fun f => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      have hma : a ∈ {e | (lsaPlus hP hX).graph.source e = (lsaPlus hP hX).root} := by
        rw [hset]
        exact Set.mem_insert _ _
      have hmb : b ∈ {e | (lsaPlus hP hX).graph.source e = (lsaPlus hP hX).root} := by
        rw [hset]
        exact Set.mem_insert_of_mem _ rfl
      obtain ⟨e₁, he₁s, he₁⟩ : ∃ e₁ : E, N.graph.source e₁ = l ∧ e₁ ≠ e₀ := by
        by_cases ha : a.1 = e₀
        · refine ⟨b.1, (hsrc b).1 hmb, fun hb => hab ?_⟩
          exact Subtype.ext (ha.trans hb.symm)
        · exact ⟨a.1, (hsrc a).1 hma, ha⟩
      rw [Set.ncard_eq_one]
      refine ⟨e₁, Set.ext fun e => ⟨fun h => ?_, fun he => ?_⟩⟩
      · exact Quartet.eq_of_source_eq_lsa hN hX h.1 he₁s h.2.1 he₁
      · rw [Set.mem_singleton_iff] at he
        subst he
        exact ⟨he₁s, he₁, hc⟩
    · rw [Set.ncard_eq_zero]
      exact Set.eq_empty_of_forall_notMem fun e h => hc h.2.2
  unfold nodeDegree
  split_ifs at hin hout <;> omega

/-- **The vertices of `N⁻` have degree three, or one at the taxa.** -/
theorem nodeDegree_semidirected_cases (v : SemidirectedVertex hN.isPhylogenetic hX) :
    (nodeDegree (semidirected hN hX).graph v = 1 ∧ ∃ x, (semidirected hN hX).leaf x = v) ∨
      (nodeDegree (semidirected hN hX).graph v = 3 ∧ ∀ x, (semidirected hN hX).leaf x ≠ v) := by
  have hP := hN.isPhylogenetic
  rw [nodeDegree_semidirected hN hX v]
  by_cases h : ∃ x, N.leaf x = v.1.1
  · obtain ⟨x, hx⟩ := h
    refine Or.inl ⟨by rw [← hx]; exact Allman2023.BlobStructure.nodeDegree_leaf_eq_one hN x, x, Subtype.ext (Subtype.ext hx)⟩
  · push Not at h
    have hvr : v.1.1 ≠ N.root := by
      intro hr
      have hl := Quartet.semiV_ne_lsa hN hX v
      exact hl (eq_of_reaches_of_reaches hP.acyclic (hr ▸ hP.root_reaches _) v.1.2.1)
    refine Or.inr ⟨?_, fun x hx => h x (congrArg (fun w : SemidirectedVertex hP hX => w.1.1) hx)⟩
    rw [Allman2023.BlobStructure.nodeDegree_of_ne_leaf hN h, ite_eq_right hvr]

end Nanuq.CC
