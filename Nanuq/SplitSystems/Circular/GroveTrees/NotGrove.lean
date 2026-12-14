module

public import Nanuq.SplitSystems.GroveStructure

/-!
# Families of sides that are no tree of the grove

On a cycle of `N⁻` of size `m ≥ 5` with blocks `X_0, …, X_{m-1}` in their order around it, a family of sides holding
`X_0 ∪ X_1 ∪ X_2` (or its complement) and `X_0 ∪ X_3 ∪ ⋯ ∪ X_{m-1}` (or its complement) is no tree of the grove: a
parent choice that deletes `t (-1)` gives on the cycle the splits (eq:s1), none of which is `X_1 ∪ X_2 | …`, and one
that keeps it gives the splits (eq:s2), none of which is `X_0 ∪ X_1 ∪ X_2 | …`; the cut splits and the splits of the
other cycles have a side in one block (`GS.CycleOrder.notMem_splitsOf_treeOfBlobs`, `GS.CycleOrder.false_of_two_two`).

Helper declarations of `Nanuq/SplitSystems/Circular/GroveTrees.lean`, in the namespace `Nanuq.GT`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.GT

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
include hN hBin hLevel

/-- **A split with two blocks of a cycle on each side, which no arc of the cycle gives, is no split of a tree of the
grove**: it is no cut split, and no split of another cycle. -/
theorem notMem_splitsOf {h : V} (hC : Quartet.IsQuartetCycle N univ h) {m : ℕ} [NeZero m] {b : Fin m → V}
    {P : Fin m → List (E × V)} {t : Fin m → E} (hO : GS.CycleOrder N h m b P t) (c : N.ParentChoice)
    (φ : Fin m → Prop) {A : Finset X} (hA : ∀ x, x ∈ A ↔ ∃ l, φ l ∧ IsAttachment N h x (b l))
    (h₁ : ∃ l₁ l₂, l₁ ≠ l₂ ∧ φ l₁ ∧ φ l₂) (h₂ : ∃ l₃ l₄, l₃ ≠ l₄ ∧ ¬ φ l₃ ∧ ¬ φ l₄) {s : Split X}
    (hAs : A ∈ s.val) (hcyc : ¬ ∃ e ∈ N.graph.blobArcs h, GS.CycleEdge N c e s) :
    s ∉ splitsOf (N.displayedSides c) := by
  have hh₂ := hC.1
  rw [GS.mem_splitsOf_displayedSides_iff hN hBin hLevel]
  rintro (hs | ⟨h', hbig', e', he'b, hce'⟩)
  · exact hO.notMem_splitsOf_treeOfBlobs hN hh₂ c φ hA h₁ h₂ hAs hs
  by_cases hh' : h' = h
  · subst hh'
    exact hcyc ⟨e', he'b, hce'⟩
  · have hnot : ¬ N.graph.blobSetoid h (N.graph.target e') := by
      intro hb
      have hb' : N.graph.blobSetoid h' (N.graph.target e') := (mem_blobArcs_iff.1 he'b).2
      exact hh' (reticulation_unique hN hLevel (sameBlob_trans hb (sameBlob_symm hb')) hbig'.1.1 .refl hh₂)
    obtain ⟨T, hT, hTall⟩ := exists_top hN h
    exact hO.false_of_two_two hN hh₂ hT hTall φ hA h₁ h₂ c (Or.inl hnot) hAs hce'.2.2.2.2.1

/-- **A family of sides holding `X_0 ∪ X_1 ∪ X_2` and `X_0 ∪ X_3 ∪ ⋯ ∪ X_{m-1}`, or their complements, on a cycle of
size `m ≥ 5`, is no tree of the grove.** When `c` deletes `t (-1)`, the cycle splits of `T_c` are (eq:s1),
`X_0 ∪ ⋯ ∪ X_i`, `1 ≤ i ≤ m - 3`, none of which is `X_0 ∪ X_3 ∪ ⋯ ∪ X_{m-1}` (which misses `X_1`) or its complement
(which misses `X_0`); when `c` keeps it, they are (eq:s2), `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}`, `2 ≤ j ≤ m - 2`, none of
which is `X_0 ∪ X_1 ∪ X_2` (`X_1` is missing) or its complement (`X_0` is missing). -/
theorem notMem_grove {h : V} (hC : Quartet.IsQuartetCycle N univ h) {m : ℕ} [NeZero m] (h5 : 5 ≤ m)
    {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : GS.CycleOrder N h m b P t)
    {T : Finset (Finset X)}
    (hL : GS.lowerSide N h b 2 ∈ T ∨ (GS.lowerSide N h b 2)ᶜ ∈ T)
    (hU : GS.upperSide N h b 2 ∈ T ∨ (GS.upperSide N h b 2)ᶜ ∈ T) : T ∉ grove N := by
  have hh₂ := hC.1
  set L := GS.lowerSide N h b 2 with hLdef
  set U := GS.upperSide N h b 2 with hUdef
  have hmemL : ∀ {x : X} {l : Fin m}, IsAttachment N h x (b l) → (x ∈ L ↔ l.val ≤ 2) := fun hx => by
    rw [hLdef, GS.mem_lowerSide]
    exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val ≤ 2) hx
  have hmemU : ∀ {x : X} {l : Fin m}, IsAttachment N h x (b l) → (x ∈ U ↔ (l.val = 0 ∨ 2 < l.val)) := fun hx => by
    rw [hUdef, GS.mem_upperSide]
    exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val = 0 ∨ 2 < l.val) hx
  obtain ⟨x₀, hx₀⟩ := hO.exists_attachment ⟨0, by omega⟩
  obtain ⟨x₁, hx₁⟩ := hO.exists_attachment ⟨1, by omega⟩
  obtain ⟨x₃, hx₃⟩ := hO.exists_attachment ⟨3, by omega⟩
  have hx₀L : x₀ ∈ L := (hmemL hx₀).2 (by simp)
  have hx₁L : x₁ ∈ L := (hmemL hx₁).2 (by simp)
  have hx₃L : x₃ ∉ L := fun h' => by simpa using (hmemL hx₃).1 h'
  have hx₀U : x₀ ∈ U := (hmemU hx₀).2 (Or.inl rfl)
  have hx₁U : x₁ ∉ U := fun h' => by simpa using (hmemU hx₁).1 h'
  let sL : Split X := ⟨{L, Lᶜ}, L, ⟨x₀, hx₀L⟩, ⟨x₃, mem_compl.2 hx₃L⟩, rfl⟩
  let sU : Split X := ⟨{U, Uᶜ}, U, ⟨x₀, hx₀U⟩, ⟨x₁, mem_compl.2 hx₁U⟩, rfl⟩
  have hLs : L ∈ sL.val := by simp [sL]
  have hUs : U ∈ sU.val := by simp [sU]
  have hsplit : ∀ {s : Split X} {A : Finset X}, s.val = {A, Aᶜ} → (A ∈ T ∨ Aᶜ ∈ T) → s ∈ splitsOf T := by
    intro s A hs hA
    simp only [splitsOf, mem_filter, mem_univ, true_and, hs]
    rcases hA with hA | hA
    · exact ⟨A, by simp, hA⟩
    · exact ⟨Aᶜ, by simp, hA⟩
  intro hT
  obtain ⟨c, -, rfl⟩ := mem_image.1 hT
  have hm4 : 4 ≤ m := by omega
  by_cases hd : t (-1) ∈ N.deletedArcs c
  · -- the split of `X_0 ∪ X_3 ∪ ⋯ ∪ X_{m-1}` is no split of `T_c`
    refine notMem_splitsOf hN hBin hLevel hC hO c (fun l => l.val = 0 ∨ 2 < l.val) (fun _ => GS.mem_upperSide)
      ⟨⟨0, by omega⟩, ⟨3, by omega⟩, by simp [Fin.ext_iff], by simp, by simp⟩
      ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp, by simp⟩ hUs ?_ (hsplit rfl hU)
    rintro ⟨e, heb, hce⟩
    rcases (GS.exists_cycleEdge_iff hN hBin hLevel hC hm4 hO c sU).1 ⟨e, heb, hce⟩ with
      ⟨-, i, hi1, -, hLi⟩ | ⟨hd', -⟩
    · have hmemLi : ∀ {x : X} {l : Fin m}, IsAttachment N h x (b l) → (x ∈ GS.lowerSide N h b i ↔ l.val ≤ i) :=
        fun hx => by
          rw [GS.mem_lowerSide]
          exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val ≤ i) hx
      rcases (GS.mem_split_iff hUs).1 hLi with hUL | hUL
      · exact hx₁U (hUL ▸ (hmemLi hx₁).2 (by simp; omega))
      · have := (hmemLi hx₀).2 (by simp)
        rw [hUL, mem_compl] at this
        exact this hx₀U
    · exact hd' hd
  · -- the split of `X_0 ∪ X_1 ∪ X_2` is no split of `T_c`
    refine notMem_splitsOf hN hBin hLevel hC hO c (fun l => l.val ≤ 2) (fun _ => GS.mem_lowerSide)
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], by simp, by simp⟩
      ⟨⟨3, by omega⟩, ⟨4, by omega⟩, by simp [Fin.ext_iff], by simp, by simp⟩ hLs ?_ (hsplit rfl hL)
    rintro ⟨e, heb, hce⟩
    rcases (GS.exists_cycleEdge_iff hN hBin hLevel hC hm4 hO c sL).1 ⟨e, heb, hce⟩ with
      ⟨hd', -⟩ | ⟨-, j, hj2, -, hUj⟩
    · exact hd hd'
    · have hmemUj : ∀ {x : X} {l : Fin m}, IsAttachment N h x (b l) →
          (x ∈ GS.upperSide N h b j ↔ (l.val = 0 ∨ j < l.val)) := fun hx => by
        rw [GS.mem_upperSide]
        exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val = 0 ∨ j < l.val) hx
      rcases (GS.mem_split_iff hLs).1 hUj with hUL | hUL
      · have := (hmemUj hx₁).1 (hUL ▸ hx₁L)
        simp only at this
        omega
      · have := (hmemUj hx₀).2 (Or.inl rfl)
        rw [hUL, mem_compl] at this
        exact this hx₀L

end Nanuq.GT
