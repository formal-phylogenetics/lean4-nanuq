module

public import Nanuq.SplitSystems.GroveBridge
public import Nanuq.SplitSystems.Circular.Contained
public import Nanuq.SplitSystems.Circular.GroveTrees.Exchange

/-!
# A tree of `N^u` that deletes an undirected edge of a cycle

On a cycle of `N⁻` of size `m ≥ 5` with blocks `X_0, …, X_{m-1}` in their order around it, keeping both hybrid edges
into its reticulation `h` and deleting an edge `g` between `X_2` and `X_3` leaves a tree whose splits include
`X_0 ∪ X_1 ∪ X_2 | …` and `X_1 ∪ X_2 | …`.

Its kept edges are those of a parent choice `c` that deletes the hybrid edge `t` into `h`, with `t` kept and `g`
deleted (`GT.exchange`). A second parent choice `c'` deletes the other hybrid edge `k` into `h` in place of `t`. The
cluster of `g` is `X_0 ∪ X_1 ∪ X_2` or its complement under `c` (`GS.CycleOrder.displayedCluster_eq_lower`), and
`X_0 ∪ X_3 ∪ ⋯ ∪ X_{m-1}` or its complement under `c'` (`GS.CycleOrder.displayedCluster_eq_upper`). These differ, so
`g` separates the ends of `t` in the tree of `c` and those of `k` in the tree of `c'` (`GT.not_walks_of_exchange`),
and the clusters of `g` are sides of `t` and of `k` in the tree read after the exchange (`GT.exchange_sides`).

* `GT.exists_deletion`: the edges deleted, and the two sides of the tree they leave.

Helper declarations of `Nanuq/SplitSystems/Circular/GroveTrees.lean`, in the namespace `Nanuq.GT`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.GT

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}

section Exchange

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hX : Nontrivial X)
include hN hBin hX

omit [Fintype V] [Fintype E] in
/-- **Exchanging a deleted hybrid edge for a kept one.** Let the parent choice `c'` delete the edge `k` in place of the
edge `t` that `c` deletes, and let `g` be kept by both with different clusters. Then `g` separates the ends of `t` in
the tree of `c`, and the cluster of `g` under `c` is a side of the tree read after keeping `t` and deleting `g`: the
side of `t` at its end joined to the target of `g` (`walks_target_iff_or`). -/
theorem exchange_sides (c c' : N.ParentChoice) {t k g : SemidirectedArc hN hBin hX}
    (hc' : GB.delSet hN hBin hX c' = insert k (GB.delSet hN hBin hX c \ {t}))
    (ht : t ∈ GB.delSet hN hBin hX c) (hk : k ∉ GB.delSet hN hBin hX c) (hg : g ∉ GB.delSet hN hBin hX c)
    (hgk : g ≠ k) {x : X}
    (hx : ¬ (x ∈ N.displayedCluster c (N.graph.target g.1.1) ↔
      x ∈ N.displayedCluster c' (N.graph.target g.1.1))) :
    ¬ (N.semidirected hN hBin hX).graph.Walks ((GB.delSet hN hBin hX c)ᶜ \ {g})
        ((N.semidirected hN hBin hX).graph.source t) ((N.semidirected hN hBin hX).graph.target t) ∧
      ((N.displayedCluster c (N.graph.target g.1.1)).Nonempty →
        (N.displayedCluster c (N.graph.target g.1.1))ᶜ.Nonempty →
        N.displayedCluster c (N.graph.target g.1.1) ∈
          minusTreeSides (N.semidirected hN hBin hX) (insert g (GB.delSet hN hBin hX c \ {t}))) := by
  set S := N.semidirected hN hBin hX
  have htk : t ≠ k := fun h => hk (h ▸ ht)
  have hg' : g ∉ GB.delSet hN hBin hX c' := by
    rw [hc']
    rintro (h | ⟨h, -⟩)
    · exact hgk h
    · exact hg h
  have ht' : t ∉ GB.delSet hN hBin hX c' := by
    rw [hc']
    rintro (h | ⟨-, h⟩)
    · exact htk h
    · exact h rfl
  have hkt : ¬ S.graph.Walks ((insert k (GB.delSet hN hBin hX c \ {t}))ᶜ \ {t}) (S.graph.source t)
      (S.graph.target t) := by
    rw [← hc']
    exact GB.not_walks_of_notMem hN hBin hX c' ht'
  have hsep := not_walks_of_exchange ht hk hg hgk hkt (u := S.graph.target g) (w := S.leaf x) (by
    rw [← hc', GB.walks_target_iff hN hBin hX c hg x, GB.walks_target_iff hN hBin hX c' hg' x]
    exact hx)
  refine ⟨hsep, fun hne hcne => ?_⟩
  have hconn : ∀ u v, S.graph.Walks (GB.delSet hN hBin hX c)ᶜ u v := fun u v =>
    (S.graph.walks_symm (GB.walks_rootChild hN hBin hX c u)).trans (GB.walks_rootChild hN hBin hX c v)
  have htD : t ∉ insert g (GB.delSet hN hBin hX c \ {t}) := by
    rintro (h | ⟨-, h⟩)
    · exact hg (h ▸ ht)
    · exact h rfl
  simp only [minusTreeSides, mem_filter, mem_univ, true_and]
  refine ⟨hne, hcne, t, htD, ?_⟩
  rw [compl_insert_sdiff ht]
  rcases walks_target_iff_or hconn hsep with h | h
  · exact Or.inr fun y => (GB.walks_target_iff hN hBin hX c hg y).symm.trans (h _)
  · exact Or.inl fun y => (GB.walks_target_iff hN hBin hX c hg y).symm.trans (h _)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **Two parent choices that differ only at `h` delete the same edges, but for the two arcs into `h`.** -/
theorem delSet_eq_insert {h : V} (hr : h ≠ N.root) {c c' : N.ParentChoice}
    (hcc' : ∀ v : {v : V // v ≠ N.root}, v.val ≠ h → c v = c' v) {t k : SemidirectedArc hN hBin hX}
    (hkt : k ≠ t) (hc : (c ⟨h, hr⟩).val = k.1.1) (hc' : (c' ⟨h, hr⟩).val = t.1.1) :
    GB.delSet hN hBin hX c' = insert k (GB.delSet hN hBin hX c \ {t}) := by
  have hkt' : k.1.1 ≠ t.1.1 := fun h => hkt (GB.semiA_ext hN hBin hX h)
  ext f
  have hfk : f = k ↔ f.1.1 = k.1.1 := ⟨fun h => h ▸ rfl, GB.semiA_ext hN hBin hX⟩
  have hft : f = t ↔ f.1.1 = t.1.1 := ⟨fun h => h ▸ rfl, GB.semiA_ext hN hBin hX⟩
  change f.1.1 ∈ N.deletedArcs c' ↔ f = k ∨ (f.1.1 ∈ N.deletedArcs c ∧ f ∉ ({t} : Set _))
  rw [Set.mem_singleton_iff, hfk, hft]
  by_cases hf : N.graph.target f.1.1 = h
  · rw [GS.mem_deletedArcs_iff (v := ⟨h, hr⟩) hf, GS.mem_deletedArcs_iff (v := ⟨h, hr⟩) hf, hc, hc']
    constructor
    · intro hne
      by_cases hfk' : f.1.1 = k.1.1
      · exact Or.inl hfk'
      · exact Or.inr ⟨fun h => hfk' h.symm, fun h => hne h.symm⟩
    · rintro (h | ⟨-, h⟩)
      · rw [h]
        exact hkt'.symm
      · exact fun h' => h h'.symm
  · have hv := PhyloNetwork.Level1.target_ne_root hN f.1.1
    rw [← GS.mem_deletedArcs_congr (v := ⟨_, hv⟩) (hcc' ⟨_, hv⟩ hf) rfl]
    have hk' : f.1.1 ≠ k.1.1 := fun h' => hf (h' ▸ hc ▸ (c ⟨h, hr⟩).property)
    have ht' : f.1.1 ≠ t.1.1 := fun h' => hf (h' ▸ hc' ▸ (c' ⟨h, hr⟩).property)
    exact ⟨fun h' => Or.inr ⟨h', ht'⟩, fun h' => h'.elim (fun h'' => absurd h'' hk') And.left⟩

end Exchange

section Cycle

omit [Fintype X] [DecidableEq X] in
/-- An arc of a cycle that does not enter its reticulation is a tree arc. -/
theorem isTreeArc_of_target_ne (hN : N.IsPhylogenetic) (hLevel : N.IsLevelOne) {h : V}
    (hh₂ : 2 ≤ N.graph.indegree h) {f : E} (hf : f ∈ N.graph.blobArcs h) (hfh : N.graph.target f ≠ h) :
    N.IsTreeArc f := by
  have hbt := (mem_blobArcs_iff.1 hf).2
  have hin : N.graph.indegree (N.graph.target f) ≤ 1 := by
    by_contra hc
    exact hfh (reticulation_unique hN hLevel hbt (by omega) .refl hh₂)
  exact le_antisymm hin (hN.nonroot_indegree _ (PhyloNetwork.Level1.target_ne_root hN _))

omit [DecidableEq X] in
/-- A vertex of a cycle of `N⁻` at which a taxon attaches is not `LSA(X)`. -/
theorem ne_lsa_of_isAttachment (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : Nontrivial X) {h u : V} (hC : IsMinusCycle N h) {x : X} (hx : IsAttachment N h x u) :
    u ≠ lsa hN Set.univ Set.univ_nonempty :=
  (GB.keptDegree_ne_two_iff hN hBin hLevel hX hC hx.1).1
    ((Quartet.keptDegree_ne_two_iff hN hBin hLevel hC hx.1).2 ⟨x, mem_univ x, hx⟩)

/-- **The tree of `N^u` that keeps both hybrid edges of a cycle of size `m ≥ 5` and deletes an edge between `X_2` and
`X_3`.** The deletions are those of a parent choice `c₁` deleting the arc `t (-1)` into `h`, with `t (-1)` kept and an
arc `g` of the segment from `b 2` to `b 3` deleted; `c₂` deletes the other arc `k` into `h` instead. The cluster of
`g` is `X_0 ∪ X_1 ∪ X_2` or its complement under `c₁`, and `X_0 ∪ X_3 ∪ ⋯ ∪ X_{m-1}` or its complement under `c₂`;
these differ at a taxon of `X_0` or `X_1`, so the exchange keeps the conditions of Definition 13 (`exchange`), and
both clusters are sides of the tree it leaves (`exchange_sides`). -/
theorem exists_deletion (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : Nontrivial X)
    {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (h5 : 5 ≤ m) {b : Fin m → V}
    {P : Fin m → List (E × V)} {t : Fin m → E} (hO : GS.CycleOrder N h m b P t) :
    ∃ D, CC.Good (N.semidirected hN hBin hX).graph (N.semidirected hN hBin hX).leaf D ∧
      (GS.lowerSide N h b 2 ∈ minusTreeSides (N.semidirected hN hBin hX) D ∨
        (GS.lowerSide N h b 2)ᶜ ∈ minusTreeSides (N.semidirected hN hBin hX) D) ∧
      (GS.upperSide N h b 2 ∈ minusTreeSides (N.semidirected hN hBin hX) D ∨
        (GS.upperSide N h b 2)ᶜ ∈ minusTreeSides (N.semidirected hN hBin hX) D) := by
  have hh₂ := hC.1
  set S := N.semidirected hN hBin hX
  set L := GS.lowerSide N h b 2 with hLdef
  set U := GS.upperSide N h b 2 with hUdef
  have hr : h ≠ N.root := reticulation_ne_root hN hh₂
  have hrt := GB.isTreeArc_rootTreeArc hN hBin hX
  have hnr : ∀ {f : E}, N.graph.target f = h → f ≠ (rootTreeArc hN hBin hX).1 := by
    rintro f hf rfl
    unfold IsTreeArc at hrt
    rw [hf] at hrt
    omega
  -- the two arcs `t (-1)` and `k` into `h`
  have hlast := hO.target_last hN hBin hLevel hh₂
  have hlb : t (-1) ∈ N.graph.blobArcs h := hO.arc_last _
  obtain ⟨k, hkh, hkb, hkt⟩ : ∃ k, N.graph.target k = h ∧ k ∈ N.graph.blobArcs h ∧ k ≠ t (-1) := by
    obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
    have hk₁ : k₁ ∈ N.graph.blobArcs h :=
      mem_blobArcs_iff.2 ⟨C.source₁_sameBlob hN, C.target₁ ▸ C.reticulation⟩
    have hk₂ : k₂ ∈ N.graph.blobArcs h :=
      mem_blobArcs_iff.2 ⟨C.swap.source₁_sameBlob hN, C.target₂ ▸ C.reticulation⟩
    rcases C.arcs _ hlast with h' | h'
    · exact ⟨k₂, C.target₂, hk₂, fun h'' => C.ne (h'.symm.trans h''.symm)⟩
    · exact ⟨k₁, C.target₁, hk₁, fun h'' => C.ne (h''.trans h')⟩
  -- an arc `g` of the segment from `b 2` to `b 3`, an edge of `N⁻`
  let i : Fin m := ⟨2, by omega⟩
  have hi1 : (i + 1).val = i.val + 1 := by
    rcases GS.fin_add_one_cases i with ⟨-, h'⟩ | ⟨h', -⟩
    · exact h'
    · simp only [i] at h'
      omega
  have hbh : ∀ {l : Fin m}, b l = h → l.val = 0 := fun hl => by
    rw [← hO.base] at hl
    rw [hO.inj hl]
    simp
  have hbne : ∀ l : Fin m, b l ≠ lsa hN Set.univ Set.univ_nonempty := fun l => by
    obtain ⟨x, hx⟩ := hO.exists_attachment l
    exact ne_lsa_of_isAttachment hN hBin hLevel hX hC hx
  obtain ⟨g, hgb, hgtree, hgi, hgr⟩ : ∃ g, g ∈ N.graph.blobArcs h ∧ N.IsTreeArc g ∧
      (g = t i ∨ g ∈ (P i).map Prod.fst) ∧ g ≠ (rootTreeArc hN hBin hX).1 := by
    by_cases htr : t i = (rootTreeArc hN hBin hX).1
    · have hs : N.graph.source (t i) = lsa hN Set.univ Set.univ_nonempty :=
        htr ▸ GB.source_rootTreeArc hN hBin hX
      rcases hO.segment hN hBin hLevel hh₂ i with ⟨-, hj⟩ | ⟨g, z, hP, hjg, hjt⟩
      · exfalso
        rcases hj with ⟨h₁, -⟩ | ⟨h₁, -⟩
        · exact hbne i (h₁.symm.trans hs)
        · exact hbne (i + 1) (h₁.symm.trans hs)
      · have hne := hO.ne_of_segment hi1 hP hjg hjt
        have hgb : g ∈ N.graph.blobArcs h := hO.arc_mem i g (by rw [hP]; simp)
        have hzh : z ≠ h := fun hz => hO.ne_of_mem i 0 z (by rw [hP]; simp) (hz.trans hO.base.symm)
        have hgh : N.graph.target g ≠ h := by
          rcases hjg with ⟨-, h₁⟩ | ⟨-, h₁⟩
          · exact h₁ ▸ hzh
          · intro h₂
            have := hbh (h₁.symm.trans h₂)
            simp [i] at this
        exact ⟨g, hgb, isTreeArc_of_target_ne hN hLevel hh₂ hgb hgh, Or.inr (by rw [hP]; simp),
          fun h' => hne (h'.trans htr.symm)⟩
    · exact ⟨t i, hO.arc_last i, hO.isTreeArc_t hN hBin hLevel hh₂ (by simp [i]) (by simp [i]; omega),
        Or.inl rfl, htr⟩
  have hgk : g ≠ k := fun h' => by
    unfold IsTreeArc at hgtree
    rw [h', hkh] at hgtree
    omega
  have hgt : g ≠ t (-1) := fun h' => by
    unfold IsTreeArc at hgtree
    rw [h', hlast] at hgtree
    omega
  obtain ⟨gS, hgS⟩ := GB.exists_semiArc hN hBin hX (GB.reaches_source_of_mem_blobArcs hN hBin hX hC hgb) hgr
  obtain ⟨kS, hkS⟩ := GB.exists_semiArc hN hBin hX (GB.reaches_source_of_mem_blobArcs hN hBin hX hC hkb)
    (hnr hkh)
  obtain ⟨tS, htS⟩ := GB.exists_semiArc hN hBin hX (GB.reaches_source_of_mem_blobArcs hN hBin hX hC hlb)
    (hnr hlast)
  -- the parent choices `c₁`, keeping `k`, and `c₂`, keeping `t (-1)`
  obtain ⟨c₀⟩ := Nanuq.nonempty_parentChoice hN
  let c₁ : N.ParentChoice := fun v => if hv : v.val = h then ⟨k, hkh.trans hv.symm⟩ else c₀ v
  let c₂ : N.ParentChoice := fun v => if hv : v.val = h then ⟨t (-1), hlast.trans hv.symm⟩ else c₀ v
  have hc₁ : (c₁ ⟨h, hr⟩).val = kS.1.1 := by simp [c₁, hkS]
  have hc₂ : (c₂ ⟨h, hr⟩).val = tS.1.1 := by simp [c₂, htS]
  have hcc : ∀ v : {v : V // v ≠ N.root}, v.val ≠ h → c₁ v = c₂ v := fun v hv => by simp [c₁, c₂, hv]
  have hkt' : kS ≠ tS := fun h' => hkt (by rw [← hkS, ← htS, h'])
  have hD₂ := delSet_eq_insert hN hBin hX hr hcc hkt' hc₁ hc₂
  have hD₁ := delSet_eq_insert hN hBin hX hr (fun v hv => (hcc v hv).symm) hkt'.symm hc₂ hc₁
  have hkh' : N.graph.target kS.1.1 = (⟨h, hr⟩ : {v : V // v ≠ N.root}).val := hkS ▸ hkh
  have hth' : N.graph.target tS.1.1 = (⟨h, hr⟩ : {v : V // v ≠ N.root}).val := htS ▸ hlast
  have hkt'' : kS.1.1 ≠ tS.1.1 := by rw [hkS, htS]; exact hkt
  have htd₁ : tS ∈ GB.delSet hN hBin hX c₁ := by
    change tS.1.1 ∈ N.deletedArcs c₁
    rw [GS.mem_deletedArcs_iff hth', hc₁]
    exact hkt''
  have hkd₁ : kS ∉ GB.delSet hN hBin hX c₁ := by
    change kS.1.1 ∉ N.deletedArcs c₁
    rw [GS.mem_deletedArcs_iff hkh', hc₁]
    exact fun h' => h' rfl
  have hkd₂ : kS ∈ GB.delSet hN hBin hX c₂ := by
    change kS.1.1 ∈ N.deletedArcs c₂
    rw [GS.mem_deletedArcs_iff hkh', hc₂]
    exact hkt''.symm
  have htd₂ : tS ∉ GB.delSet hN hBin hX c₂ := by
    change tS.1.1 ∉ N.deletedArcs c₂
    rw [GS.mem_deletedArcs_iff hth', hc₂]
    exact fun h' => h' rfl
  have hgd₁ : gS ∉ GB.delSet hN hBin hX c₁ := by
    change gS.1.1 ∉ N.deletedArcs c₁
    rw [hgS]
    exact GS.notMem_deletedArcs_of_indegree hN c₁ hgtree.le
  have hgd₂ : gS ∉ GB.delSet hN hBin hX c₂ := by
    change gS.1.1 ∉ N.deletedArcs c₂
    rw [hgS]
    exact GS.notMem_deletedArcs_of_indegree hN c₂ hgtree.le
  have hgkS : gS ≠ kS := fun h' => hgk (by rw [← hgS, ← hkS, h'])
  have hgtS : gS ≠ tS := fun h' => hgt (by rw [← hgS, ← htS, h'])
  -- the clusters of `g`
  have hd₁ : t (-1) ∈ N.deletedArcs c₁ := htS ▸ htd₁
  have hd₂ : t (-1) ∉ N.deletedArcs c₂ := htS ▸ htd₂
  have hA₁ := hO.displayedCluster_eq_lower hN hBin hLevel hh₂ c₁ hgb hgtree hgi hd₁
  have hA₂ := hO.displayedCluster_eq_upper hN hBin hLevel hh₂ c₂ hgb hgtree hgi hd₂
  rw [← hgS] at hA₁ hA₂
  change _ = L ∨ _ = Lᶜ at hA₁
  change _ = U ∨ _ = Uᶜ at hA₂
  have hmemL : ∀ {x : X} {l : Fin m}, IsAttachment N h x (b l) → (x ∈ L ↔ l.val ≤ 2) := fun hx => by
    rw [hLdef, GS.mem_lowerSide]
    exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val ≤ 2) hx
  have hmemU : ∀ {x : X} {l : Fin m}, IsAttachment N h x (b l) → (x ∈ U ↔ (l.val = 0 ∨ 2 < l.val)) :=
    fun hx => by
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
  have hL : L.Nonempty ∧ Lᶜ.Nonempty := ⟨⟨x₀, hx₀L⟩, ⟨x₃, mem_compl.2 hx₃L⟩⟩
  have hU : U.Nonempty ∧ Uᶜ.Nonempty := ⟨⟨x₀, hx₀U⟩, ⟨x₁, mem_compl.2 hx₁U⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ N.displayedCluster c₁ (N.graph.target gS.1.1) ↔
      x ∈ N.displayedCluster c₂ (N.graph.target gS.1.1)) := by
    rcases hA₁ with h₁ | h₁ <;> rcases hA₂ with h₂ | h₂ <;> rw [h₁, h₂]
    · exact ⟨x₁, by simp [hx₁L, hx₁U]⟩
    · exact ⟨x₀, by simp [hx₀L, hx₀U]⟩
    · exact ⟨x₀, by simp [hx₀L, hx₀U]⟩
    · exact ⟨x₁, by simp [hx₁L, hx₁U]⟩
  -- the exchange
  obtain ⟨hsep₁, hside₁⟩ := exchange_sides hN hBin hX c₁ c₂ hD₂ htd₁ hkd₁ hgd₁ hgkS hx
  obtain ⟨-, hside₂⟩ := exchange_sides hN hBin hX c₂ c₁ hD₁ hkd₂ htd₂ hgd₂ hgtS (x := x) fun h' => hx h'.symm
  have hDeq : insert gS (GB.delSet hN hBin hX c₂ \ {kS}) = insert gS (GB.delSet hN hBin hX c₁ \ {tS}) := by
    rw [hD₂, Set.insert_sdiff_self_of_notMem fun h' : kS ∈ GB.delSet hN hBin hX c₁ \ {tS} => hkd₁ h'.1]
  rw [hDeq] at hside₂
  have hconn₁ : ∀ u v, S.graph.Walks (GB.delSet hN hBin hX c₁)ᶜ u v := fun u v =>
    (S.graph.walks_symm (GB.walks_rootChild hN hBin hX c₁ u)).trans (GB.walks_rootChild hN hBin hX c₁ v)
  obtain ⟨hc, hb⟩ := exchange hconn₁ (fun e he => GB.not_walks_of_notMem hN hBin hX c₁ he) htd₁ hgd₁ hsep₁
  refine ⟨_, ⟨fun x y => hc _ _, fun e he _ => hb e he⟩, ?_, ?_⟩
  · rcases hA₁ with h₁ | h₁
    · rw [h₁] at hside₁
      exact Or.inl (hside₁ hL.1 hL.2)
    · rw [h₁] at hside₁
      exact Or.inr (hside₁ hL.2 (by rw [compl_compl]; exact hL.1))
  · rcases hA₂ with h₂ | h₂
    · rw [h₂] at hside₂
      exact Or.inl (hside₂ hU.1 hU.2)
    · rw [h₂] at hside₂
      exact Or.inr (hside₂ hU.2 (by rw [compl_compl]; exact hU.1))

end Cycle

end Nanuq.GT
