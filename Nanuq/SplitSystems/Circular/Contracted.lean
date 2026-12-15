module

public import Nanuq.QuartetDistance.Cycle
public import Allman2023.Networks.TreeBlobs

/-!
# The degrees of the vertices of `N_c⁻`

`N_c⁻` contracts the 2- and 3-cycles of `N⁻` (`Nanuq.Quartet.tildeGraph` at the set of all taxa). A vertex of it has
degree at most three (`nodeDegree_tildeGraph_le`): a vertex of `N` in no contracted cycle keeps its arcs, and a
contracted cycle keeps one arc at each of its vertices of degree three, of which it has at most three.

Helper declarations of `Nanuq/SplitSystems/Circular.lean`, in the namespace `Nanuq.CC`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open Allman2023 (nodeDegree)
open scoped Classical

namespace Nanuq.CC

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] {N : RootedNetwork V E X}

open Quartet in
/-- **A vertex of `N_c⁻` has degree at most three.** -/
theorem nodeDegree_tildeGraph_le (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (w : TildeV N univ) : nodeDegree (tildeGraph N univ) w ≤ 3 := by
  have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
  obtain ⟨v, hv, rfl⟩ := exists_toV w
  -- the arcs at the class of `v`, and their ends there
  set A : Set (TildeE N univ) := {f | (tildeGraph N univ).target f = toV hv} ∪
    {f | (tildeGraph N univ).source f = toV hv}
  -- each arc at the class has exactly one end in it
  have hcls : ∀ (S : Set V), v ∈ S → (∀ f ∈ contractedArcs N univ, ¬ N.graph.Crosses f S) →
      (∀ f : TildeE N univ, ¬ (N.graph.source f.1 ∈ S ∧ N.graph.target f.1 ∈ S)) →
      nodeDegree (tildeGraph N univ) (toV hv) = A.ncard ∧
        ∀ f ∈ A, (N.graph.target f.1 ∈ S ∨ N.graph.source f.1 ∈ S) := by
    intro S hvS hS hno
    have hmem : ∀ {u : V} (hu : IsKept N univ u), toV hu = toV hv → u ∈ S := fun hu h =>
      (mem_iff_of_toV_eq hS h).2 hvS
    have hdisj : Disjoint {f | (tildeGraph N univ).target f = toV hv} {f | (tildeGraph N univ).source f = toV hv} :=
      Set.disjoint_left.2 fun f h₁ h₂ => hno f ⟨hmem (isKept_source f.2.1) h₂, hmem (isKept_target f.2.1) h₁⟩
    refine ⟨?_, fun f hf => ?_⟩
    · rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      rfl
    · rcases hf with hf | hf
      · exact Or.inl (hmem (isKept_target f.2.1) hf)
      · exact Or.inr (hmem (isKept_source f.2.1) hf)
  by_cases hsmall : ∃ h, IsQuartetCycle N univ h ∧ cycleSize N univ h ≤ 3 ∧ N.graph.blobSetoid h v
  · -- `v` is on a contracted cycle
    obtain ⟨h, hQ, h3, hvh⟩ := hsmall
    set B : Set V := {u | N.graph.blobSetoid h u}
    have hS : ∀ f ∈ contractedArcs N univ, ¬ N.graph.Crosses f B := by
      rintro f ⟨h', -, -, hf⟩ hc
      obtain ⟨h₁, h₂⟩ := mem_blobArcs_iff.1 hf
      rcases hc with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · exact ht (sameBlob_trans hs (sameBlob_trans (sameBlob_symm h₁) h₂))
      · exact hs (sameBlob_trans ht (sameBlob_trans (sameBlob_symm h₂) h₁))
    have hno : ∀ f : TildeE N univ, ¬ (N.graph.source f.1 ∈ B ∧ N.graph.target f.1 ∈ B) := by
      rintro f ⟨hs, ht⟩
      exact f.2.2 ⟨h, hQ, h3, mem_blobArcs_iff.2 ⟨hs, ht⟩⟩
    obtain ⟨hnd, hend⟩ := hcls B hvh hS hno
    rw [hnd]
    -- the end in the class
    let g : TildeE N univ → V := fun f => if N.graph.target f.1 ∈ B then N.graph.target f.1 else N.graph.source f.1
    have hgB : ∀ f ∈ A, g f ∈ B := fun f hf => by
      simp only [g]
      split_ifs with ht
      · exact ht
      · exact (hend f hf).resolve_left ht
    have hgat : ∀ f, N.graph.source f.1 = g f ∨ N.graph.target f.1 = g f := fun f => by
      simp only [g]
      split_ifs <;> simp
    -- the arc is not on the cycle
    have hnb : ∀ f : TildeE N univ, f.1 ∉ N.graph.blobArcs h := fun f hf => f.2.2 ⟨h, hQ, h3, hf⟩
    have hinj : Set.InjOn g A := by
      intro f₁ hf₁ f₂ hf₂ heq
      by_contra hne
      obtain ⟨b₁, b₂, hb, hb₁, hb₂, hb₁u, hb₂u⟩ := exists_two_blobArcs hN hBin hLevel hQ.1 (hgB f₁ hf₁)
      have hne' : f₁.1 ≠ f₂.1 := fun h' => hne (Subtype.ext h')
      have h4 : ({f₁.1, f₂.1, b₁, b₂} : Set E).ncard ≤ nodeDegree N.graph (g f₁) := by
        refine Quartet.ncard_le_nodeDegree fun e he => ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact (hgat f₁).symm
        · rw [heq]
          exact (hgat f₂).symm
        · exact hb₁u.symm
        · exact hb₂u.symm
      have hc : ({f₁.1, f₂.1, b₁, b₂} : Set E).ncard = 4 := by
        have h₁ : f₁.1 ≠ b₁ := fun h' => hnb f₁ (h' ▸ hb₁)
        have h₂ : f₁.1 ≠ b₂ := fun h' => hnb f₁ (h' ▸ hb₂)
        have h₃ : f₂.1 ≠ b₁ := fun h' => hnb f₂ (h' ▸ hb₁)
        have h₄ : f₂.1 ≠ b₂ := fun h' => hnb f₂ (h' ▸ hb₂)
        rw [Set.ncard_insert_of_notMem (by simp [hne', h₁, h₂]), Set.ncard_insert_of_notMem (by simp [h₃, h₄]),
          Set.ncard_pair hb]
      have := Allman2023.BlobStructure.nodeDegree_le_three hNB (g f₁)
      omega
    -- the ends are vertices of the cycle with three kept arcs
    have himg : g '' A ⊆ {u | N.graph.blobSetoid h u ∧ keptDegree N univ u ≠ 2} := by
      rintro _ ⟨f, hf, rfl⟩
      refine ⟨hgB f hf, fun h2 => ?_⟩
      obtain ⟨b₁, b₂, hb, hb₁, hb₂, hb₁u, hb₂u⟩ := exists_two_blobArcs hN hBin hLevel hQ.1 (hgB f hf)
      have h₁ : f.1 ≠ b₁ := fun h' => hnb f (h' ▸ hb₁)
      have h₂ : f.1 ≠ b₂ := fun h' => hnb f (h' ▸ hb₂)
      have hle : ({f.1, b₁, b₂} : Set E).ncard ≤ keptDegree N univ (g f) := by
        rw [keptDegree]
        have hsub : ({f.1, b₁, b₂} : Set E) ⊆ {e | e ∈ trekArcs N univ ∧ N.graph.target e = g f} ∪
            {e | e ∈ trekArcs N univ ∧ N.graph.source e = g f} := by
          intro e he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          have hK : e ∈ trekArcs N univ := by
            rcases he with rfl | rfl | rfl
            · exact f.2.1
            · exact hQ.2 _ hb₁
            · exact hQ.2 _ hb₂
          have hat : N.graph.source e = g f ∨ N.graph.target e = g f := by
            rcases he with rfl | rfl | rfl
            · exact hgat f
            · exact hb₁u
            · exact hb₂u
          rcases hat with h' | h'
          · exact Or.inr ⟨hK, h'⟩
          · exact Or.inl ⟨hK, h'⟩
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_insert_of_notMem (by simp [h₁, h₂]), Set.ncard_pair hb] at hle
      omega
    calc A.ncard ≤ cycleSize N univ h :=
          Set.ncard_le_ncard_of_injOn g (fun f hf => himg ⟨f, hf, rfl⟩) hinj (Set.toFinite _)
      _ ≤ 3 := h3
  · -- `v` is alone in its class
    push Not at hsmall
    have hS : ∀ f ∈ contractedArcs N univ, ¬ N.graph.Crosses f {v} := by
      rintro f ⟨h', hQ, h3, hf⟩ hc
      obtain ⟨h₁, h₂⟩ := mem_blobArcs_iff.1 hf
      rcases hc with ⟨hs, -⟩ | ⟨ht, -⟩
      · exact hsmall h' hQ h3 (by rw [← show N.graph.source f = v from hs]; exact h₁)
      · exact hsmall h' hQ h3 (by rw [← show N.graph.target f = v from ht]; exact h₂)
    have hno : ∀ f : TildeE N univ, ¬ (N.graph.source f.1 ∈ ({v} : Set V) ∧ N.graph.target f.1 ∈ ({v} : Set V)) := by
      rintro f ⟨hs, ht⟩
      exact (hN.source_ne_target f.1).symm ((Set.mem_singleton_iff.1 ht).trans (Set.mem_singleton_iff.1 hs).symm)
    obtain ⟨hnd, hend⟩ := hcls {v} rfl hS hno
    rw [hnd]
    calc A.ncard = ((fun f : TildeE N univ => f.1) '' A).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ nodeDegree N.graph v := by
          refine Quartet.ncard_le_nodeDegree ?_
          rintro _ ⟨f, hf, rfl⟩
          rcases hend f hf with h' | h'
          · exact Or.inl (Set.mem_singleton_iff.1 h')
          · exact Or.inr (Set.mem_singleton_iff.1 h')
      _ ≤ 3 := Allman2023.BlobStructure.nodeDegree_le_three hNB v

end Nanuq.CC
