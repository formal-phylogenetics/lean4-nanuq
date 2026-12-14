module

public import Nanuq.SplitsGraphs.Theorem34.Corners

/-!
# Theorem 34: the vertices of a splits graph at its bridges

Facts on a frontier-minimal splits graph `G` for `𝒮(N⁻)` used to match its frontier with `dartGraph` in the proof of
Theorem 34 (lines 1577-1613): a vertex of `G` is read off its sides of the splits
(`Nanuq.T34.eq_of_forall_reachable_colour`), and the sides of a vertex at a bridge are read off the bridge.

* `Nanuq.T34.reachable_colour_of_subset`: a vertex on the side `X ∖ A` of the bridge of a cut split `A | X ∖ A` is on
  the side away from `R` of every split with a side `R ⊆ A`: the edges of such a split lie on the side of `A`.
* `Nanuq.T34.eq_of_forall_away`: two vertices on the side away from `R` of every split `r`, for a side `R` of `r`, are
  equal.
* `Nanuq.T34.exists_bridge_ends_of_isCutSplit`: the bridge of a cut split `A | X ∖ A` joins a vertex on the side of `A`
  and a vertex on the other side.
* `Nanuq.T34.exists_common_end`: **the bridges of a star of cut splits meet**: for cut splits `A_j | X ∖ A_j` with
  disjoint sides `A_j`, such that every split of `𝒮(N⁻)` has a side inside some `A_j`, the bridges of the splits have
  a common end, on the sides `X ∖ A_j`. This is the vertex of `G` matching a vertex of `N_c^u` off the cycles, with the
  far sides `A_j` of its edges ("the tree of blobs of `N⁻` and the tree of blobs of `G` are isomorphic", line 1584).
* `Nanuq.T34.exists_eq_of_adj_common_end`: the edges at the common end are the bridges of the star.
-/

public section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.T34

open External.HusonRuppScornavacca2010 (IsSplitNetwork)

/-! ### Sides of a splits graph -/

section Sides

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
  {σ : Sym2 W → Split X} {lab : X → W}

/-- **A vertex on the side `X ∖ A` of a bridge is on the side away from `R` of every split with a side `R ⊆ A`**: a
walk from it to a taxon `y ∉ A` without the bridge `b` of `A | X ∖ A` avoids the edges of such a split, which lie on
the side of `A` (`Nanuq.T34.exists_reachable_of_subset`). -/
theorem reachable_colour_of_subset (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {b : Sym2 W}
    (hbG : b ∈ G.edgeSet) (hbS : ∀ e ∈ G.edgeSet, σ e = σ b → e = b) {A : Finset X} (hA : A ∈ (σ b).val) {z : W}
    {y : X} (hy : y ∉ A) (hz : (G.deleteEdges {b}).Reachable z (lab y)) {r : Split X} (hr : r ∈ S)
    {R : Finset X} (hR : R ∈ r.val) (hRA : R ⊆ A) : (G.deleteEdges {e | σ e = r}).Reachable z (lab y) := by
  by_cases hrb : r = σ b
  · rw [hrb, deleteEdges_eq_of_unique hbS]
    exact hz
  have sep := reachable_iff hG (color_mem hG hbG) hA
  rw [deleteEdges_eq_of_unique hbS] at sep
  obtain ⟨w⟩ := hz
  refine ⟨w.transfer _ fun e he => ?_⟩
  have he' := w.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_deleteEdges] at he' ⊢
  refine ⟨he'.1, fun hσr => ?_⟩
  rw [Set.mem_ofPred_eq] at hσr
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u ∈ w.support := w.fst_mem_support_of_mem_edges he
    obtain ⟨a, ha, hra⟩ := exists_reachable_of_subset hG hbG hbS hr (hσr ▸ hrb) hA hR hRA he'.1 hσr
    have := (sep a y).1 (hra.trans ⟨w.dropUntil u hu⟩)
    exact hy (this.1 ha)

/-- **A vertex is determined by its sides**: two vertices on the side away from `R` of every split `r ∈ S`, for some
side `R` of `r`, are joined after deleting any colour (`Nanuq.T34.reachable_iff`), so equal
(`Nanuq.T34.eq_of_forall_reachable_colour`). -/
theorem eq_of_forall_away (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {z₁ z₂ : W}
    (h : ∀ r ∈ S, ∃ R ∈ r.val, (∃ y ∉ R, (G.deleteEdges {e | σ e = r}).Reachable z₁ (lab y)) ∧
      ∃ y ∉ R, (G.deleteEdges {e | σ e = r}).Reachable z₂ (lab y)) : z₁ = z₂ := by
  refine eq_of_forall_reachable_colour hG fun r hr => ?_
  obtain ⟨R, hR, ⟨y₁, hy₁, h₁⟩, y₂, hy₂, h₂⟩ := h r hr
  exact (h₁.trans ((reachable_iff hG hr hR y₁ y₂).2 (iff_of_false hy₁ hy₂))).trans h₂.symm

/-- **The far end of a bridge is on the other side**: if `p` is joined to the taxa of a side `A` of the colour `s` of
the edge `pz` without the edges of that colour, then `z` is joined to the taxa of `X ∖ A` without them: `z` is joined
to some taxon (`Nanuq.T34.exists_reachable_lab`), not in `A` since the edge joins two parts
(`Nanuq.T34.not_reachable_colour`). -/
theorem reachable_compl_of_bridge (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {p z : W}
    (hpz : G.Adj p z) {A : Finset X} (hA : A ∈ (σ s(p, z)).val)
    (hp : ∀ x ∈ A, (G.deleteEdges {e | σ e = σ s(p, z)}).Reachable p (lab x)) :
    ∀ y ∉ A, (G.deleteEdges {e | σ e = σ s(p, z)}).Reachable z (lab y) := by
  have hs := color_mem hG (G.mem_edgeSet.2 hpz)
  obtain ⟨x', hx'⟩ := exists_reachable_lab hG hs z
  have hx'A : x' ∉ A := fun hx'A => not_reachable_colour hG hpz ((hp x' hx'A).trans hx'.symm)
  intro y hy
  exact hx'.trans ((reachable_iff hG hs hA x' y).2 (iff_of_false hx'A hy))

end Sides

/-! ### The bridges of `G` -/

section Bridges

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
  {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}
  (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D)
include hN hBin hLevel hmin

/-- **The ends of the bridge of a cut split**: the bridge of `A | X ∖ A`, the only edge of its colour
(`Nanuq.T34.exists_frontier_of_isCutSplit`), joins a vertex `p` joined to the taxa of `A` and a vertex `q` joined to
the other taxa, without the bridge (`Nanuq.T34.reachable_colour_or`). -/
theorem exists_bridge_ends_of_isCutSplit {s : Split X} (hs : IsCutSplit N s) {A : Finset X} (hA : A ∈ s.val) :
    ∃ p q, G.Adj p q ∧ σ s(p, q) = s ∧ (∀ e ∈ G.edgeSet, σ e = s → e = s(p, q)) ∧
      (∀ x ∈ A, (G.deleteEdges {e | σ e = s}).Reachable p (lab x)) ∧
      ∀ y ∉ A, (G.deleteEdges {e | σ e = s}).Reachable q (lab y) := by
  have hnet := hmin.1.splitNetwork
  obtain ⟨eb, -, -, hcls⟩ := exists_frontier_of_isCutSplit hN hBin hLevel hmin hs
  have hebm : eb ∈ G.edgeSet ∧ σ eb = s := by
    have : eb ∈ ({eb} : Set (Sym2 W)) := rfl
    rw [← hcls] at this
    exact this
  have hbS : ∀ e ∈ G.edgeSet, σ e = s → e = eb := fun e he hσ => by
    have : e ∈ {f | f ∈ G.edgeSet ∧ σ f = s} := ⟨he, hσ⟩
    rwa [hcls] at this
  have hsS := color_mem hnet hebm.1
  rw [hebm.2] at hsS
  obtain ⟨x₀, hx₀⟩ := (nonempty_of_mem hA).1
  obtain ⟨y₀, hy₀⟩ := (nonempty_of_mem hA).2
  have sep := reachable_iff hnet hsS hA
  have hxy : ¬ (G.deleteEdges {e | σ e = s}).Reachable (lab x₀) (lab y₀) := fun hr =>
    mem_compl.1 hy₀ (((sep x₀ y₀).1 hr).1 hx₀)
  have hX : ∀ x ∈ A, (G.deleteEdges {e | σ e = s}).Reachable (lab x₀) (lab x) :=
    fun x hx => (sep x₀ x).2 (iff_of_true hx₀ hx)
  have hY : ∀ y ∉ A, (G.deleteEdges {e | σ e = s}).Reachable (lab y₀) (lab y) :=
    fun y hy => (sep y₀ y).2 (iff_of_false (mem_compl.1 hy₀) hy)
  induction eb using Sym2.ind with
  | _ p₀ q₀ =>
    have hadj : G.Adj p₀ q₀ := hebm.1
    have hor := reachable_colour_or hnet hadj
    rw [hebm.2] at hor
    rcases hor (lab x₀) with hx | hx <;> rcases hor (lab y₀) with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · exact ⟨p₀, q₀, hadj, hebm.2, hbS, fun x hx' => hx.symm.trans (hX x hx'), fun y hy' => hy.symm.trans (hY y hy')⟩
    · refine ⟨q₀, p₀, hadj.symm, by rw [Sym2.eq_swap]; exact hebm.2, fun e he hσ => ?_,
        fun x hx' => hx.symm.trans (hX x hx'), fun y hy' => hy.symm.trans (hY y hy')⟩
      rw [Sym2.eq_swap]
      exact hbS e he hσ
    · exact absurd (hx.trans hy.symm) hxy

section Star

variable {ι : Type*} (A : ι → Finset X) (sA : ι → Split X) (hA : ∀ j, A j ∈ (sA j).val)
  (hcut : ∀ j, IsCutSplit N (sA j)) (hsub : ∀ r ∈ (minusSplits N : Set (Split X)), ∃ j, ∃ R ∈ r.val, R ⊆ A j)

include hA hcut hsub in
/-- **Two vertices away from the sides of a star are equal**: a vertex joined, for each `j`, to a taxon outside `A_j`
without the bridge of `A_j | X ∖ A_j`, is on the side away from `R` of every split with a side `R ⊆ A_j`
(`reachable_colour_of_subset`); every split has such a side, so two such vertices are equal (`eq_of_forall_away`). -/
theorem eq_of_away {z₁ z₂ : W}
    (h₁ : ∀ j, ∃ y ∉ A j, (G.deleteEdges {e | σ e = sA j}).Reachable z₁ (lab y))
    (h₂ : ∀ j, ∃ y ∉ A j, (G.deleteEdges {e | σ e = sA j}).Reachable z₂ (lab y)) : z₁ = z₂ := by
  have hnet := hmin.1.splitNetwork
  refine eq_of_forall_away hnet fun r hr => ?_
  obtain ⟨j, R, hR, hRA⟩ := hsub r hr
  obtain ⟨p, q, hpq, hσ, hbS, -, -⟩ := exists_bridge_ends_of_isCutSplit hN hBin hLevel hmin (hcut j) (hA j)
  have hbS' : ∀ e ∈ G.edgeSet, σ e = σ s(p, q) → e = s(p, q) := fun e he he' => hbS e he (he'.trans hσ)
  have hdel : G.deleteEdges {e | σ e = sA j} = G.deleteEdges {s(p, q)} := by
    rw [← hσ]
    exact deleteEdges_eq_of_unique hbS'
  have hAb : A j ∈ (σ s(p, q)).val := hσ ▸ hA j
  obtain ⟨y₁, hy₁, hr₁⟩ := h₁ j
  obtain ⟨y₂, hy₂, hr₂⟩ := h₂ j
  rw [hdel] at hr₁ hr₂
  exact ⟨R, hR, ⟨y₁, fun h => hy₁ (hRA h),
    reachable_colour_of_subset hnet (G.mem_edgeSet.2 hpq) hbS' hAb hy₁ hr₁ hr hR hRA⟩,
    y₂, fun h => hy₂ (hRA h), reachable_colour_of_subset hnet (G.mem_edgeSet.2 hpq) hbS' hAb hy₂ hr₂ hr hR hRA⟩

include hA hcut hsub in
/-- **The bridges of a star of cut splits meet** (the argument is the formalization's; the paper identifies the trees
of blobs): the bridges of cut splits `A_j | X ∖ A_j` with disjoint sides `A_j`, such that every split has a side
inside some `A_j`, have a common end `z`, the end on the side `X ∖ A_j`. The end `q_j` of the bridge of `A_j` on the
side `X ∖ A_j` is joined to the taxa outside `A_j` without it; and for `j' ≠ j`, across the bridge of `A_j` to its
other end, joined to the taxa of `A_j` without the colour of `A_{j'}`, whose edges lie on the side of
`A_{j'} ⊆ X ∖ A_j` (`reachable_colour_of_subset`). So the ends `q_j` are away from every `A_{j'}`, and equal
(`eq_of_away`). -/
theorem exists_common_end (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (hne : ∀ j j', j ≠ j' → sA j ≠ sA j')
    (j₀ : ι) : ∃ z, ∀ j, ∃ p, G.Adj p z ∧ σ s(p, z) = sA j ∧ (∀ e ∈ G.edgeSet, σ e = sA j → e = s(p, z)) ∧
      ∀ x ∈ A j, (G.deleteEdges {e | σ e = sA j}).Reachable p (lab x) := by
  have hnet := hmin.1.splitNetwork
  choose p q hpq hσ hbS hp hq using fun j => exists_bridge_ends_of_isCutSplit hN hBin hLevel hmin (hcut j) (hA j)
  -- the end `q j` is away from every `A j'`
  have haway : ∀ j j', ∃ y ∉ A j', (G.deleteEdges {e | σ e = sA j'}).Reachable (q j) (lab y) := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      obtain ⟨y, hy⟩ := (nonempty_of_mem (hA j)).2
      exact ⟨y, mem_compl.1 hy, hq j y (mem_compl.1 hy)⟩
    · obtain ⟨a, ha⟩ := (nonempty_of_mem (hA j)).1
      have hbS' : ∀ e ∈ G.edgeSet, σ e = σ s(p j, q j) → e = s(p j, q j) :=
        fun e he he' => hbS j e he (he'.trans (hσ j))
      have hdel : G.deleteEdges {e | σ e = sA j} = G.deleteEdges {s(p j, q j)} := by
        rw [← hσ j]
        exact deleteEdges_eq_of_unique hbS'
      have hpa := hp j a ha
      rw [hdel] at hpa
      have hAc : (A j)ᶜ ∈ (σ s(p j, q j)).val := hσ j ▸ compl_mem_val (hA j)
      have hsub' : A j' ⊆ (A j)ᶜ := fun x hx => mem_compl.2 fun hx' => disjoint_left.1 (hdisj j j' hjj) hx' hx
      have hsj' : sA j' ∈ (minusSplits N : Set (Split X)) := hσ j' ▸ color_mem hnet (G.mem_edgeSet.2 (hpq j'))
      have h₁ := reachable_colour_of_subset hnet (G.mem_edgeSet.2 (hpq j)) hbS' hAc
        (by rw [mem_compl, not_not]; exact ha) hpa hsj' (hA j') hsub'
      have hcross : (G.deleteEdges {e | σ e = sA j'}).Adj (q j) (p j) := by
        refine SimpleGraph.deleteEdges_adj.2 ⟨(hpq j).symm, ?_⟩
        rw [Set.mem_ofPred_eq, Sym2.eq_swap, hσ j]
        exact hne j j' hjj
      exact ⟨a, fun h => disjoint_left.1 (hdisj j j' hjj) ha h, hcross.reachable.trans h₁⟩
  have heq : ∀ j, q j = q j₀ := fun j =>
    eq_of_away hN hBin hLevel hmin A sA hA hcut hsub (haway j) (haway j₀)
  exact ⟨q j₀, fun j => ⟨p j, heq j ▸ hpq j, heq j ▸ hσ j, heq j ▸ hbS j, hp j⟩⟩

omit hN hBin hLevel in
include hA hsub in
/-- **The edges at the common end of a star are its bridges**: the colour `r` of an edge at it has a side inside some
`A_j`; were `r` not the split of `A_j`, the edge would lie on the side of `A_j` of its bridge
(`Nanuq.T34.exists_reachable_of_subset`), and the common end is on the other side. -/
theorem exists_eq_of_adj_common_end {z : W}
    (hz : ∀ j, ∃ p, G.Adj p z ∧ σ s(p, z) = sA j ∧ (∀ e ∈ G.edgeSet, σ e = sA j → e = s(p, z)) ∧
      ∀ x ∈ A j, (G.deleteEdges {e | σ e = sA j}).Reachable p (lab x))
    {z' : W} (hzz' : G.Adj z z') : ∃ j, σ s(z, z') = sA j := by
  have hnet := hmin.1.splitNetwork
  have hr := color_mem hnet (G.mem_edgeSet.2 hzz')
  obtain ⟨j, C, hC, hCA⟩ := hsub _ hr
  by_contra hall
  push Not at hall
  obtain ⟨p, hpz, hσ, hbS, hp⟩ := hz j
  have hbS' : ∀ e ∈ G.edgeSet, σ e = σ s(p, z) → e = s(p, z) := fun e he he' => hbS e he (he'.trans hσ)
  have hAb : A j ∈ (σ s(p, z)).val := hσ ▸ hA j
  obtain ⟨a, ha, hra⟩ := exists_reachable_of_subset hnet (G.mem_edgeSet.2 hpz) hbS' hr (hσ ▸ hall j) hAb hC hCA
    hzz' rfl
  have hzA := reachable_compl_of_bridge hnet hpz hAb (fun x hx => hσ ▸ hp x hx)
  obtain ⟨y, hy⟩ := (nonempty_of_mem (hA j)).2
  have hzy := hzA y (mem_compl.1 hy)
  rw [deleteEdges_eq_of_unique hbS'] at hzy
  have sep := reachable_iff hnet (color_mem hnet (G.mem_edgeSet.2 hpz)) hAb
  rw [deleteEdges_eq_of_unique hbS'] at sep
  exact mem_compl.1 hy (((sep a y).1 (hra.trans hzy)).1 ha)

end Star

end Bridges

end Nanuq.T34
