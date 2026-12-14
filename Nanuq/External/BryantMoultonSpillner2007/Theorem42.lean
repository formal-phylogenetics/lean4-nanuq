module

public import Nanuq.External.BryantMoultonSpillner2007.Selection
public import Nanuq.External.BryantMoultonSpillner2007.Proposition410

/-!
# Bryant, Moulton, Spillner 2007: the induction of Theorem 4.2

* `BMS.findOrdering_lcompat`: **Theorem 4.2** for orderings compatible with a distance: if some ordering of the nodes
  is compatible with the clusters and with `d`, every ordering that FINDORDERING returns is compatible with `d`. The
  source's induction, here on the derivation of `External.BryantMoulton2004.FindOrdering`: the base case (at most
  three nodes, where every split is compatible with every ordering), the reduction case (Propositions 4.3 and 4.4)
  and the selection case (Proposition 4.6, Corollary 4.9 and Proposition 4.10).
-/

@[expose] public noncomputable section

open Finset
open External.BryantMoulton2004

namespace BMS

variable {X : Type*} [DecidableEq X]

/-! ### Clusters in the reduction and selection cases -/

/-- An infix avoiding `b` stays an infix when `b` is erased. -/
theorem infix_erase_of_not_mem {l Θ : List X} {b : X} (h : l <:+: Θ) (hb : b ∉ l) : l <:+: Θ.erase b := by
  obtain ⟨s, t, rfl⟩ := h
  by_cases hs : b ∈ s
  · rw [List.append_assoc, List.erase_append_left _ hs]
    exact ⟨s.erase b, t, by simp⟩
  · rw [List.append_assoc, List.erase_append_right _ hs, List.erase_append_right _ hb]
    exact ⟨s, t.erase b, by simp⟩

/-- The collection of clusters after a reduction is a collection of clusters. -/
theorem isClusterSet_reduce {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {x y z : X} {rest : List X}
    (hC : x :: y :: z :: rest ∈ 𝒞) : IsClusterSet (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))) := by
  have hnd := (h𝒞.1 _ hC).2
  have hsub : (x :: z :: rest).Sublist (x :: y :: z :: rest) :=
    List.Sublist.cons_cons x (List.sublist_cons_self y _)
  refine ⟨fun C hC' => ?_, fun C hC' D hD hCD w hw => ?_⟩
  · rcases Finset.mem_insert.1 hC' with rfl | hC'
    · exact ⟨by simp, hnd.sublist hsub⟩
    · exact h𝒞.1 C (Finset.mem_of_mem_erase hC')
  · rcases Finset.mem_insert.1 hC' with rfl | hC' <;> rcases Finset.mem_insert.1 hD with rfl | hD
    · exact absurd rfl hCD
    · exact h𝒞.2 _ hC D (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hD).symm w (hsub.subset hw)
    · intro hw'
      exact h𝒞.2 C (Finset.mem_of_mem_erase hC') _ hC (Finset.ne_of_mem_erase hC') w hw (hsub.subset hw')
    · exact h𝒞.2 C (Finset.mem_of_mem_erase hC') D (Finset.mem_of_mem_erase hD) hCD w hw

/-- The nodes after a reduction: `y` removed. -/
theorem clusterSet_reduce {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {x y z : X} {rest : List X}
    (hC : x :: y :: z :: rest ∈ 𝒞) :
    clusterSet (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))) = (clusterSet 𝒞).erase y := by
  have hnd := (h𝒞.1 _ hC).2
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  ext w
  simp only [clusterSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
  constructor
  · rintro ⟨C, hC' | hC', hw⟩
    · subst hC'
      refine ⟨?_, x :: y :: z :: rest, hC, by simp at hw ⊢; tauto⟩
      rintro rfl
      simp only [List.mem_cons] at hw
      rcases hw with h | h | h
      · exact hnd.1.1 h.symm
      · exact hnd.2.1.1 h
      · exact hnd.2.1.2 h
    · refine ⟨?_, C, hC'.2, hw⟩
      rintro rfl
      exact h𝒞.2 _ hC C hC'.2 (Ne.symm hC'.1) _ (by simp) hw
  · rintro ⟨hwy, C, hC', hw⟩
    by_cases e : C = x :: y :: z :: rest
    · subst e
      refine ⟨x :: z :: rest, Or.inl rfl, ?_⟩
      simp only [List.mem_cons] at hw ⊢
      tauto
    · exact ⟨C, Or.inr ⟨e, hC'⟩, hw⟩

/-- **The reduced ordering** (Proposition 4.3, the clusters): `Θ₀` without `y` is an ordering of the reduced nodes
compatible with the reduced clusters. -/
theorem compat_reduce {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {x y z : X} {rest : List X}
    (hC : x :: y :: z :: rest ∈ 𝒞) {Θ₀ : List X} (h₀ : IsOrdering (clusterSet 𝒞) Θ₀)
    (h₀c : IsCompatibleWithClusters 𝒞 Θ₀) :
    IsOrdering (clusterSet (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest)))) (Θ₀.erase y) ∧
      IsCompatibleWithClusters (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))) (Θ₀.erase y) := by
  have hnd := (h𝒞.1 _ hC).2
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  refine ⟨⟨h₀.1.erase y, fun w => ?_⟩, fun C hC' => ?_⟩
  · rw [clusterSet_reduce h𝒞 hC, h₀.1.mem_erase_iff, Finset.mem_erase, h₀.2]
  · rcases Finset.mem_insert.1 hC' with rfl | hC'
    · rcases h₀c _ hC with ⟨s, t, rfl⟩ | ⟨s, t, rfl⟩
      · have hys : y ∉ s := fun h => (List.nodup_append.1 (List.nodup_append.1 h₀.1).1).2.2 y h y (by simp) rfl
        left
        refine ⟨s, t, ?_⟩
        rw [eq_comm, List.append_assoc, List.erase_append_right _ hys]
        simp [hnd.1.1]
      · have hys : y ∉ s := fun h => (List.nodup_append.1 (List.nodup_append.1 h₀.1).1).2.2 y h y (by simp) rfl
        have hyr : y ∉ rest.reverse := by simpa using hnd.2.1.2
        right
        refine ⟨s, t, ?_⟩
        rw [eq_comm]
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        rw [List.erase_append_right _ hys, List.erase_append_right _ hyr]
        simp [Ne.symm hnd.2.1.1]
    · have hyC : y ∉ C := fun h => h𝒞.2 _ hC C (Finset.mem_of_mem_erase hC') (Finset.ne_of_mem_erase hC').symm y
        (by simp) h
      rcases h₀c C (Finset.mem_of_mem_erase hC') with h | h
      · exact Or.inl (infix_erase_of_not_mem h hyC)
      · exact Or.inr (infix_erase_of_not_mem h (by simpa using hyC))

/-- The collection of clusters after a selection is a collection of clusters on the same nodes. -/
theorem isClusterSet_select {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {C₁ C₂ C' : List X} {x₁ x₂ : X}
    (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hC' : IsMergedCluster C₁ C₂ x₁ x₂ C') :
    IsClusterSet (insert C' ((𝒞.erase C₁).erase C₂)) ∧
      clusterSet (insert C' ((𝒞.erase C₁).erase C₂)) = clusterSet 𝒞 := by
  obtain ⟨hnd, hmem, hadj, -, -⟩ := hC'
  have hne : C' ≠ [] := by
    rintro rfl
    rcases hadj with ⟨s, t, h⟩ | ⟨s, t, h⟩ <;> simp at h
  refine ⟨⟨fun C hC => ?_, fun C hC D hD hCD w hw => ?_⟩, ?_⟩
  · rcases Finset.mem_insert.1 hC with rfl | hC
    · exact ⟨hne, hnd⟩
    · exact h𝒞.1 C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))
  · have out : ∀ D ∈ (𝒞.erase C₁).erase C₂, ∀ w ∈ C', w ∉ D := by
      intro D hD w hw hwD
      have hD' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD)
      rcases (hmem w).1 hw with h | h
      · exact h𝒞.2 C₁ h₁ D hD' (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hD)).symm w h hwD
      · exact h𝒞.2 C₂ h₂ D hD' (Finset.ne_of_mem_erase hD).symm w h hwD
    rcases Finset.mem_insert.1 hC with hC1 | hC1 <;> rcases Finset.mem_insert.1 hD with hD1 | hD1
    · exact absurd (hC1.trans hD1.symm) hCD
    · rw [hC1] at hw; exact out D hD1 w hw
    · rw [hD1]; exact fun h => out C hC1 w h hw
    · exact h𝒞.2 C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC1)) D
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD1)) hCD w hw
  · ext w
    simp only [clusterSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
    constructor
    · rintro ⟨C, rfl | ⟨-, -, hC⟩, hw⟩
      · rcases (hmem w).1 hw with h | h
        exacts [⟨C₁, h₁, h⟩, ⟨C₂, h₂, h⟩]
      · exact ⟨C, hC, hw⟩
    · rintro ⟨C, hC, hw⟩
      by_cases e₁ : C = C₁
      · subst e₁; exact ⟨C', Or.inl rfl, (hmem w).2 (Or.inl hw)⟩
      by_cases e₂ : C = C₂
      · subst e₂; exact ⟨C', Or.inl rfl, (hmem w).2 (Or.inr hw)⟩
      exact ⟨C, Or.inr ⟨e₂, e₁, hC⟩, hw⟩

/-! ### The base case -/

/-- **The base case** ("the set of splits `𝒮_Θ` equals `𝒮(Y)` for every ordering of `Y`", `|Y| ≤ 3`): every ordering
of at most three nodes is compatible with a distance compatible with one of them, each split having a side of one
node. -/
theorem lcompat_of_card_le_three {Θ₀ Θ : List X} (h₀ : Θ₀.Nodup) (hΘ : Θ.Nodup) (hm : ∀ w, w ∈ Θ₀ ↔ w ∈ Θ)
    (hn : Θ₀.length ≤ 3) {d : X → X → ℝ} (h : LCompat Θ₀ d) : LCompat Θ d := by
  refine lcompat_of_isRun' h₀ hΘ hm h fun p hp _ => ?_
  have sing : ∀ w ∈ Θ, IsRun Θ {w} := fun w hw => by
    simpa using isRun_of_infix hΘ ((List.singleton_infix_iff w Θ).2 hw) (by simp)
  obtain ⟨i, j⟩ := p
  rw [mem_arcs] at hp
  simp only at hp
  rcases Nat.lt_or_ge i j with hij | hij
  · -- `n = 3`, the side `{Θ₀[1], Θ₀[2]}`: its complement is `{Θ₀[0]}`
    right
    have hi : i = 1 := by omega
    have hj : j = 2 := by omega
    subst hi hj
    have e : Θ₀.toFinset \ side Θ₀ (1, 2) = {Θ₀[0]'(by omega)} := by
      ext w
      simp only [Finset.mem_sdiff, List.mem_toFinset, mem_side, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hw'⟩
        have := List.idxOf_lt_length_iff.2 hw
        have h0 : Θ₀.idxOf w = 0 := by
          by_contra h0
          exact hw' ⟨hw, by omega, by omega⟩
        have e := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hw)
        simp only [h0] at e
        exact e.symm
      · rintro rfl
        refine ⟨List.getElem_mem _, fun h' => ?_⟩
        rw [h₀.idxOf_getElem] at h'
        omega
    rw [e]
    exact sing _ ((hm _).1 (List.getElem_mem _))
  · left
    have e : side Θ₀ (i, j) = {Θ₀[i]'(by omega)} := by
      ext w
      simp only [mem_side, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, h1, h2⟩
        have hk : Θ₀.idxOf w = i := by omega
        have e := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hw)
        simp only [hk] at e
        exact e.symm
      · rintro rfl
        rw [h₀.idxOf_getElem]
        exact ⟨List.getElem_mem _, le_rfl, by omega⟩
    rw [e]
    exact sing _ ((hm _).1 (List.getElem_mem _))

/-! ### Theorem 4.2 -/

/-- **Theorem 4.2** for orderings compatible with a distance: "Then FINDORDERING(`𝒞`, `d`) will compute an ordering
that is compatible with the collection of clusters `𝒞` and with the split weight function `ω`", for a distance with an
ordering compatible with the clusters and with it. The source's induction ("first on `|Y|` [...] and then on `|𝒞|`"),
on the derivation of FINDORDERING: the base case (`lcompat_of_card_le_three`), the reduction case (Proposition 4.3,
`prop4_3`, gives the hypothesis for the recursive call, and Proposition 4.4, `prop4_4`, the conclusion), and the
selection case (Corollary 4.9 and Proposition 4.6, `exists_adjacent_clusters`, and Proposition 4.10, `prop4_10`, give
the hypothesis for the recursive call). -/
theorem findOrdering_lcompat (c : ReductionCoeffs) {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞)
    {d : X → X → ℝ} {Θ : List X} (hΘ : FindOrdering c 𝒞 d Θ)
    (h₀ : ∃ Θ₀, IsOrdering (clusterSet 𝒞) Θ₀ ∧ IsCompatibleWithClusters 𝒞 Θ₀ ∧ LCompat Θ₀ d) : LCompat Θ d := by
  induction hΘ with
  | base hcard hΘ' _ =>
    obtain ⟨Θ₀, h₀, -, hd⟩ := h₀
    have hlen : Θ₀.length ≤ 3 := by
      rw [← List.toFinset_card_of_nodup h₀.1]
      convert hcard using 2
      ext w; rw [List.mem_toFinset, h₀.2]
    exact lcompat_of_card_le_three h₀.1 hΘ'.1 (fun w => by rw [h₀.2, hΘ'.2]) hlen hd
  | @reduction 𝒞 d Θ Θ' x y z rest hcard hC hrec hexp ih =>
    obtain ⟨Θ₀, h₀, h₀c, hd⟩ := h₀
    have h𝒞' := isClusterSet_reduce h𝒞 hC
    obtain ⟨h₀', h₀c'⟩ := compat_reduce h𝒞 hC h₀ h₀c
    have hxyz : [x, y, z] <:+: Θ₀ ∨ [z, y, x] <:+: Θ₀ := by
      rcases h₀c _ hC with h | h
      · exact Or.inl ((List.prefix_append [x, y, z] rest).isInfix.trans h)
      · refine Or.inr ((List.suffix_append rest.reverse [z, y, x]).isInfix.trans ?_)
        simpa using h
    have hd' := prop4_3 c h₀.1 hxyz hd
    have hΘ' := ih h𝒞' ⟨_, h₀', h₀c', hd'⟩
    obtain ⟨hord, -⟩ := FindOrdering.isOrdering h𝒞' hrec
    refine prop4_4 c h₀.1 hxyz hd hord.1 (fun w => ?_) hΘ' hexp
    rw [hord.2, clusterSet_reduce h𝒞 hC, Finset.mem_erase, h₀.2, and_comm]
  | @selection 𝒞 d Θ C₁ C₂ C' x₁ x₂ hcard h2 h₁ h₂ hne hmin hx₁ hx₂ hmin' hC' hrec ih =>
    obtain ⟨Θ₀, h₀, h₀c, hd⟩ := h₀
    obtain ⟨Θ₁, h₁o, h₁c, h₁d, hadj⟩ := exists_adjacent_clusters h𝒞 h2 h₀ h₀c hd h₁ h₂ hne hmin
    obtain ⟨Θ₂, h₂o, h₂c, h₂d⟩ := prop4_10 h𝒞 h2 hcard h₁o h₁c h₁d h₁ h₂ hne hadj hx₁ hx₂ hmin' hC'
    obtain ⟨h𝒞', hY⟩ := isClusterSet_select h𝒞 h₁ h₂ hC'
    exact ih h𝒞' ⟨Θ₂, hY ▸ h₂o, h₂c, h₂d⟩

end BMS
