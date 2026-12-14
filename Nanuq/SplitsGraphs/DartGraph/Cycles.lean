module

public import Nanuq.SplitSystems.Circular

/-!
# The cycles of `N_c^u`

`N_c^u` (`Nanuq.contractedUnderlying`) is `Allman2023.suppressDegreeTwo` of `N_c⁻` (`Nanuq.Quartet.tildeGraph` at the
set of all taxa); its edges that are not bridges are those of `Nanuq.LO.chainGraph` (`deleteBridges_eq`). On a cycle of
`N⁻` of size `m ≥ 4`, with its attachments `b 0 = h, b 1, …, b (m - 1)` in their order around it (`CycleOrder`):

* `exists_vertex`: each attachment `b i` is alone in its class of `N_c⁻`, of degree three there, so a vertex of `N_c^u`.
* `adj_succ`, `chainAdj_succ`: `b i` and `b (i + 1)` are adjacent in `N_c^u`, through the top of the cycle when it lies
  between them, by an edge that is not a bridge: the chain of a bridge stays on the far side of it, which the path of
  the cycle from `b i` to `b (i + 1)` does not cross.
* `chainAdj_iff`: the edges of `N_c^u` at `b i` that are not bridges go to `b (i + 1)` and `b (i - 1)`, a vertex of
  `N_c⁻` having two arcs off bridges at most (`Nanuq.LO.nbAt_tilde`).
* `reachable_iff`, `ncard_reachable`: the blob of `b i` in `N_c^u` is the set of the attachments, `m` vertices.
* `exists_cycleOrder_of_chainAdj`: a vertex of `N_c^u` with an edge that is not a bridge is an attachment of a cycle of
  `N⁻` of size at least `4` (`Nanuq.LO.exists_big_of_mem_nbAt`).
* `cycleOrder_unique`: **the two orders around a cycle from its hybrid node are equal or reverse to each other**: from
  `b 0 = h`, each `b (k + 1)` is the neighbour of `b k` off bridges other than `b (k - 1)`.
* `eq_zero_of_mk_eq`: the only hybrid node of a cycle of `N⁻` among the attachments of a cycle is its own, `b 0`.

Helper declarations of `Nanuq/SplitsGraphs/DartGraph.lean`, in the namespace `Nanuq.DG`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open Allman2023 (nodeDegree suppressDegreeTwo)
open Nanuq.Quartet
open scoped Classical Fin.NatCast

namespace Nanuq.DG

/-! ### Arithmetic of `Fin m` -/

section Fin

variable {m : ℕ} [NeZero m]

/-- The successor in `Fin m`. -/
theorem fin_val_add_one (i : Fin m) : (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := by
  rw [Fin.val_add, Fin.val_one']
  have := i.isLt
  rcases Nat.lt_or_ge 1 m with hm | hm
  · rw [Nat.mod_eq_of_lt hm]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1
    simp

/-- The predecessor in `Fin m`. -/
theorem fin_val_sub_one (i : Fin m) : (i - 1).val = if i.val = 0 then m - 1 else i.val - 1 := by
  have h := fin_val_add_one (i - 1)
  rw [sub_add_cancel] at h
  have := (i - 1).isLt
  have := i.isLt
  split_ifs at h ⊢ with h₁ h₂ h₂ <;> omega

/-- The opposite in `Fin m`. -/
theorem fin_val_neg (i : Fin m) : (-i).val = if i.val = 0 then 0 else m - i.val := by
  rw [Fin.val_neg]
  simp only [Fin.ext_iff, Fin.val_zero]

/-- Two indices that differ by `1` or `2` are distinct when `m ≥ 3`. -/
theorem fin_ne_of_three_le (h3 : 3 ≤ m) {i j : Fin m}
    (h : i + 1 = j ∨ i + 1 + 1 = j ∨ j + 1 = i ∨ j + 1 + 1 = i) : i ≠ j := by
  rintro rfl
  have h₁ := fin_val_add_one i
  have h₂ := fin_val_add_one (i + 1)
  have := i.isLt
  rcases h with h | h | h | h <;> rw [Fin.ext_iff] at h <;> split_ifs at h₁ h₂ <;> omega

end Fin

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}

/-- The vertices of `N_c^u`: the vertices of `N_c⁻` of degree other than two. -/
abbrev CV (N : RootedNetwork V E X) := {w : TildeV N univ // nodeDegree (tildeGraph N univ) w ≠ 2}

/-- The graph of `N_c^u`. -/
abbrev CG (N : RootedNetwork V E X) : SimpleGraph (CV N) := suppressDegreeTwo (tildeGraph N univ)

/-- The edges of `N_c^u` whose chains in `N_c⁻` are not bridges. -/
abbrev CB (N : RootedNetwork V E X) : SimpleGraph (CV N) := LO.chainGraph (tildeGraph N univ)

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- Two vertices of `N_c^u` with the same class are equal. -/
theorem eq_of_val_eq {u w : CV N} (h : u.1.1 = w.1.1) : u = w := Subtype.ext (Subtype.ext h)

section Network

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)

/-! ### The hypotheses of `Nanuq/SplitSystems/Circular/LevelOne/Suppressed.lean` on `N_c⁻` -/

omit [DecidableEq X] in
include hN hBin hLevel in
/-- A vertex of `N_c⁻` with an arc off bridges has at least three vertices of degree other than two in its blob
(`Nanuq.LO.four_le_ncard_blob_tilde`). -/
theorem hbig_tilde (hX : Nontrivial X) : ∀ w : TildeV N univ, nodeDegree (tildeGraph N univ) w ≠ 2 →
    (LO.nbAt (tildeGraph N univ) w).Nonempty →
      3 ≤ {w' | (tildeGraph N univ).blobSetoid w w' ∧ nodeDegree (tildeGraph N univ) w' ≠ 2}.ncard :=
  fun w _ hne => le_trans (by norm_num) (LO.four_le_ncard_blob_tilde hN hBin hLevel hX w hne)

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **The edges of `N_c^u` that are not bridges are those of `chainGraph`.** -/
theorem deleteBridges_eq (hX : Nontrivial X) : (CG N).deleteEdges {e | (CG N).IsBridge e} = CB N := by
  ext a b
  exact LO.deleteBridges_adj_iff (LO.source_ne_target_tilde hN) (LO.nbAt_tilde hN hBin hLevel hX)
    (hbig_tilde hN hBin hLevel hX)

omit [DecidableEq X] in
include hN hBin hLevel in
/-- A vertex of `N_c^u` has two neighbours off bridges at most. -/
theorem ncard_neighborSet_cb_le (hX : Nontrivial X) (u : CV N) : ((CB N).neighborSet u).ncard ≤ 2 := by
  rw [LO.ncard_neighborSet_chainGraph (LO.source_ne_target_tilde hN) (LO.nbAt_tilde hN hBin hLevel hX)
    (hbig_tilde hN hBin hLevel hX)]
  exact (LO.nbAt_tilde hN hBin hLevel hX u.1).1

/-! ### The attachments of a cycle -/

section Cycle

variable {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m)
  {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t)

omit [DecidableEq X] in
include hN hBin hLevel hC in
/-- A cycle of `N⁻` has two taxa: its arcs are in simple treks between two taxa. -/
theorem nontrivial_of_isMinusCycle : Nontrivial X := by
  obtain ⟨f, -, -, hf, -⟩ := exists_two_blobArcs hN hBin hLevel hC.1 (Relation.ReflTransGen.refl (a := h))
  obtain ⟨x, -, y, -, hxy, -⟩ := hC.2 f hf
  exact ⟨x, y, hxy⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The order of the attachments, read on `Nanuq.GS.CycleOrder`. -/
theorem cycleOrder_toGS (hO : CycleOrder N h m b P t) : GS.CycleOrder N h m b P t :=
  ⟨hO.base, hO.walk, hO.cover, hO.arc_last, hO.arc_mem, hO.ne_of_mem, hO.eq_of_mem, hO.inj, hO.attach⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
include hO in
/-- The attachments are vertices of the cycle. -/
theorem blob_b (i : Fin m) : N.graph.blobSetoid h (b i) := by
  obtain ⟨x, hx⟩ := (hO.attach (b i)).2 ⟨i, rfl⟩
  exact hx.1

omit [DecidableEq X] in
include hN hBin hLevel hC in
/-- A vertex of a cycle of `N⁻` is a vertex of `N⁻`. -/
theorem isKept_of_blob {v : V} (hv : N.graph.blobSetoid h v) : IsKept N univ v := by
  obtain ⟨f, -, -, hf, -, hfv, -⟩ := exists_two_blobArcs hN hBin hLevel hC.1 hv
  exact ⟨f, hC.2 f hf, hfv⟩

omit [Fintype V] [Fintype E] [DecidableEq X] [NeZero m] in
include hm h4 in
/-- A cycle of size `m ≥ 4` has more than three vertices of degree three. -/
theorem three_lt_cycleSize : 3 < cycleSize N univ h := by
  unfold minusCycleSize at hm
  omega

omit [Fintype V] [Fintype E] [DecidableEq X] [NeZero m] in
include hm h4 in
/-- **A vertex of a cycle of size at least `4` is alone in its class of `N_c⁻`.** -/
theorem eq_of_mk_eq {v w : V} (hv : N.graph.blobSetoid h v) (hvk : IsKept N univ v) (hwk : IsKept N univ w)
    (he : Quot.mk (contractRel N univ) w = Quot.mk _ v) : w = v :=
  LO.eq_of_toV_eq (hv := hvk) (hw := hwk) (LO.not_isSmall_of_big (three_lt_cycleSize hm h4) hv) (Subtype.ext he)

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **An attachment of the cycle is a vertex of `N_c^u`**: its degree in `N_c⁻` is its degree in `N⁻`, three, since a
taxon attaches there (`Nanuq.Quartet.keptDegree_ne_two_iff`). -/
theorem exists_vertex (i : Fin m) : ∃ u : CV N, u.1.1 = Quot.mk _ (b i) := by
  have hk := isKept_of_blob hN hBin hLevel hC (blob_b hO i)
  refine ⟨⟨toV hk, ?_⟩, rfl⟩
  rw [LO.nodeDegree_toV hk (LO.not_isSmall_of_big (three_lt_cycleSize hm h4) (blob_b hO i))]
  obtain ⟨x, hx⟩ := (hO.attach (b i)).2 ⟨i, rfl⟩
  exact (keptDegree_ne_two_iff hN hBin hLevel hC (blob_b hO i)).2 ⟨x, mem_univ x, hx⟩

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- The vertex of `N_c^u` of an attachment determines its index. -/
theorem index_eq {u : CV N} {i j : Fin m} (hi : u.1.1 = Quot.mk _ (b i)) (hj : u.1.1 = Quot.mk _ (b j)) : i = j :=
  (hO.inj (eq_of_mk_eq hm h4 (blob_b hO i) (isKept_of_blob hN hBin hLevel hC (blob_b hO i))
    (isKept_of_blob hN hBin hLevel hC (blob_b hO j)) (hj.symm.trans hi))).symm

omit [Fintype V] [Fintype E] [DecidableEq X] [NeZero m] in
include hC hm h4 in
/-- An arc of the cycle joins the classes of its ends in `N_c⁻`. -/
theorem adjOn_of_joins {f : E} (hf : f ∈ N.graph.blobArcs h) {a c : V} (hj : N.Joins f a c) {x y : TildeV N univ}
    (hx : x.1 = Quot.mk _ a) (hy : y.1 = Quot.mk _ c) : (tildeGraph N univ).AdjOn Set.univ x y := by
  refine ⟨⟨f, hC.2 f hf, LO.notMem_contractedArcs_of_big (three_lt_cycleSize hm h4) hf⟩, Set.mem_univ _, ?_⟩
  rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · show Quot.mk _ (N.graph.source f) = x.1
      rw [hx, h₁]
    · show Quot.mk _ (N.graph.target f) = y.1
      rw [hy, h₂]
  · refine Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · show Quot.mk _ (N.graph.source f) = y.1
      rw [hy, h₁]
    · show Quot.mk _ (N.graph.target f) = x.1
      rw [hx, h₂]

omit [Fintype V] [Fintype E] [DecidableEq X] [NeZero m] in
include hC hm h4 in
/-- The classes of the ends of an arc of the cycle are on one side of a set that the arc does not cross. -/
theorem mem_iff_of_joins {f : E} (hf : f ∈ N.graph.blobArcs h) {a c : V} (hj : N.Joins f a c)
    {S : Set (TildeV N univ)}
    (hS : ¬ (tildeGraph N univ).Crosses ⟨f, hC.2 f hf, LO.notMem_contractedArcs_of_big (three_lt_cycleSize hm h4) hf⟩ S)
    {x y : TildeV N univ} (hx : x.1 = Quot.mk _ a) (hy : y.1 = Quot.mk _ c) : x ∈ S ↔ y ∈ S := by
  unfold DirectedMultigraph.Crosses at hS
  have hs : ∀ v, Quot.mk (contractRel N univ) v = Quot.mk _ (N.graph.source f) →
      ∀ z : TildeV N univ, z.1 = Quot.mk _ v → z = (tildeGraph N univ).source ⟨f, hC.2 f hf,
        LO.notMem_contractedArcs_of_big (three_lt_cycleSize hm h4) hf⟩ := fun v hv z hz => Subtype.ext (hz.trans hv)
  have ht : ∀ v, Quot.mk (contractRel N univ) v = Quot.mk _ (N.graph.target f) →
      ∀ z : TildeV N univ, z.1 = Quot.mk _ v → z = (tildeGraph N univ).target ⟨f, hC.2 f hf,
        LO.notMem_contractedArcs_of_big (three_lt_cycleSize hm h4) hf⟩ := fun v hv z hz => Subtype.ext (hz.trans hv)
  rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [hs a (by rw [h₁]) x hx, ht c (by rw [h₂]) y hy]
    tauto
  · rw [ht a (by rw [h₂]) x hx, hs c (by rw [h₁]) y hy]
    tauto

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **Consecutive attachments are adjacent in `N_c^u`**: by an arc of the cycle, or through its top, a vertex of degree
two of `N_c⁻` (`Nanuq.GS.CycleOrder.segment`). -/
theorem adj_succ (i : Fin m) {u w : CV N} (hu : u.1.1 = Quot.mk _ (b i)) (hw : w.1.1 = Quot.mk _ (b (i + 1))) :
    (CG N).Adj u w := by
  have hne : u ≠ w := fun he =>
    fin_ne_of_three_le (by omega) (Or.inl rfl) (index_eq hN hBin hLevel hC hm h4 hO hu (he ▸ hw))
  show (suppressDegreeTwo (tildeGraph N univ)).Adj u w
  rw [suppressDegreeTwo, SimpleGraph.fromRel_adj]
  refine ⟨hne, Or.inl ?_⟩
  rcases (cycleOrder_toGS hO).segment hN hBin hLevel hC.1 i with ⟨-, hj⟩ | ⟨g, z, hP, hjg, hjt⟩
  · exact ⟨u.1, .refl, adjOn_of_joins hC hm h4 (hO.arc_last i) hj hu hw⟩
  · have hg : g ∈ N.graph.blobArcs h := hO.arc_mem i g (by rw [hP]; simp)
    have hzP : z ∈ (P i).map Prod.snd := by rw [hP]; simp
    have hzb : N.graph.blobSetoid h z := (GS.sameBlob_of_joins hg hjg).2
    have hzk := isKept_of_blob hN hBin hLevel hC hzb
    have hz2 : nodeDegree (tildeGraph N univ) (toV hzk) = 2 := by
      rw [LO.nodeDegree_toV hzk (LO.not_isSmall_of_big (three_lt_cycleSize hm h4) hzb)]
      by_contra hne2
      obtain ⟨x, -, hx⟩ := (keptDegree_ne_two_iff hN hBin hLevel hC hzb).1 hne2
      exact (cycleOrder_toGS hO).not_isAttachment_of_mem hzP ⟨x, hx⟩
    exact ⟨toV hzk, .single ⟨adjOn_of_joins hC hm h4 hg hjg hu rfl, hz2⟩,
      adjOn_of_joins hC hm h4 (hO.arc_last i) hjt rfl hw⟩

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **The edge of `N_c^u` between consecutive attachments is not a bridge**: the chain of a bridge of `N_c⁻` stays on
the side of the bridge that it enters (`Nanuq.LO.hd_it_mem`), and the path of the cycle between the two attachments
crosses no bridge. -/
theorem chainAdj_succ (i : Fin m) {u w : CV N} (hu : u.1.1 = Quot.mk _ (b i))
    (hw : w.1.1 = Quot.mk _ (b (i + 1))) : (CB N).Adj u w := by
  have hX := nontrivial_of_isMinusCycle hN hBin hLevel hC
  have hloop := LO.source_ne_target_tilde (N := N) hN
  have hnb := LO.nbAt_tilde hN hBin hLevel hX
  have hbig := hbig_tilde hN hBin hLevel hX
  obtain ⟨d, hd₁, hd₂⟩ := LO.exists_dart_of_adj hloop hnb hbig (adj_succ hN hBin hLevel hC hm h4 hO i hu hw)
  show (LO.chainGraph (tildeGraph N univ)).Adj u w
  rw [LO.chainGraph_adj_iff hloop hnb hbig]
  refine ⟨d, hd₁, hd₂, fun hb => ?_⟩
  obtain ⟨S, hS, hdS, htS⟩ := LO.exists_side hb
  have hd2 : nodeDegree (tildeGraph N univ) (LO.tl (tildeGraph N univ) d) ≠ 2 := hd₁ ▸ u.2
  have hend : LO.chainEnd (tildeGraph N univ) d ∈ S := LO.hd_it_mem hd2 hS hdS le_rfl
  rw [hd₂] at hend
  rw [hd₁] at htS
  have hnc : ∀ (f : E) (hf : f ∈ N.graph.blobArcs h), ¬ (tildeGraph N univ).Crosses
      ⟨f, hC.2 f hf, LO.notMem_contractedArcs_of_big (three_lt_cycleSize hm h4) hf⟩ S := by
    intro f hf hc
    have he := (hS _).1 hc
    rw [← he] at hb
    exact hf.1 ((LO.isBridge_tilde_iff hN hBin hLevel hX _).1 hb)
  apply htS
  rcases (cycleOrder_toGS hO).segment hN hBin hLevel hC.1 i with ⟨-, hj⟩ | ⟨g, z, hP, hjg, hjt⟩
  · exact (mem_iff_of_joins hC hm h4 (hO.arc_last i) hj (hnc _ (hO.arc_last i)) hu hw).2 hend
  · have hg : g ∈ N.graph.blobArcs h := hO.arc_mem i g (by rw [hP]; simp)
    have hzk := isKept_of_blob hN hBin hLevel hC (GS.sameBlob_of_joins hg hjg).2
    exact (mem_iff_of_joins hC hm h4 hg hjg (hnc _ hg) hu (x := u.1) (y := toV hzk) rfl).2
      ((mem_iff_of_joins hC hm h4 (hO.arc_last i) hjt (hnc _ (hO.arc_last i)) rfl hw).2 hend)

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **The neighbours of an attachment off bridges in `N_c^u` are the next attachment and the previous one**: they are
two (`chainAdj_succ`), and a vertex has two at most. -/
theorem chainAdj_iff (i : Fin m) {u : CV N} (hu : u.1.1 = Quot.mk _ (b i)) (w : CV N) :
    (CB N).Adj u w ↔ w.1.1 = Quot.mk _ (b (i + 1)) ∨ w.1.1 = Quot.mk _ (b (i - 1)) := by
  have hX := nontrivial_of_isMinusCycle hN hBin hLevel hC
  have hu' : u.1.1 = Quot.mk _ (b (i - 1 + 1)) := by rw [sub_add_cancel]; exact hu
  constructor
  · intro hw
    obtain ⟨w₁, hw₁⟩ := exists_vertex hN hBin hLevel hC hm h4 hO (i + 1)
    obtain ⟨w₂, hw₂⟩ := exists_vertex hN hBin hLevel hC hm h4 hO (i - 1)
    have h₁ : (CB N).Adj u w₁ := chainAdj_succ hN hBin hLevel hC hm h4 hO i hu hw₁
    have h₂ : (CB N).Adj u w₂ := (chainAdj_succ hN hBin hLevel hC hm h4 hO (i - 1) hw₂ hu').symm
    have h12 : w₁ ≠ w₂ := fun he => fin_ne_of_three_le (i := i + 1) (j := i - 1) (by omega)
      (Or.inr (Or.inr (Or.inr (by abel))))
      (index_eq hN hBin hLevel hC hm h4 hO hw₁ (he ▸ hw₂))
    by_contra hc
    push Not at hc
    have h1w : w₁ ≠ w := fun he => hc.1 (he ▸ hw₁)
    have h2w : w₂ ≠ w := fun he => hc.2 (he ▸ hw₂)
    have hsub : ({w₁, w₂, w} : Set (CV N)) ⊆ (CB N).neighborSet u := by
      rintro x (rfl | rfl | rfl)
      · exact h₁
      · exact h₂
      · exact hw
    have hcard : ({w₁, w₂, w} : Set (CV N)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h1w]), Set.ncard_pair h2w]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    have := ncard_neighborSet_cb_le hN hBin hLevel hX u
    omega
  · rintro (hw | hw)
    · exact chainAdj_succ hN hBin hLevel hC hm h4 hO i hu hw
    · exact (chainAdj_succ hN hBin hLevel hC hm h4 hO (i - 1) hw hu').symm

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **The blob of an attachment in `N_c^u` is the set of the attachments.** -/
theorem reachable_iff (i : Fin m) {u : CV N} (hu : u.1.1 = Quot.mk _ (b i)) (w : CV N) :
    (CB N).Reachable u w ↔ ∃ j, w.1.1 = Quot.mk _ (b j) := by
  constructor
  · intro hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact ⟨i, hu⟩
    | tail _ hab ih =>
      obtain ⟨j, hj⟩ := ih
      rcases (chainAdj_iff hN hBin hLevel hC hm h4 hO j hj _).1 hab with h' | h'
      · exact ⟨_, h'⟩
      · exact ⟨_, h'⟩
  · rintro ⟨j, hj⟩
    have key : ∀ (n : ℕ) (x : CV N), x.1.1 = Quot.mk _ (b (i + (n : Fin m))) → (CB N).Reachable u x := by
      intro n
      induction n with
      | zero =>
        intro x hx
        rw [Nat.cast_zero, add_zero] at hx
        rw [eq_of_val_eq (hx.trans hu.symm)]
      | succ n ih =>
        intro x hx
        obtain ⟨y, hy⟩ := exists_vertex hN hBin hLevel hC hm h4 hO (i + (n : Fin m))
        refine (ih y hy).trans (chainAdj_succ hN hBin hLevel hC hm h4 hO (i + (n : Fin m)) hy ?_).reachable
        rw [hx, Nat.cast_succ, add_assoc]
    refine key (j - i).val w ?_
    rw [hj, Fin.cast_val_eq_self, add_sub_cancel]

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **The blob of an attachment in `N_c^u` has `m` vertices.** -/
theorem ncard_reachable (i : Fin m) {u : CV N} (hu : u.1.1 = Quot.mk _ (b i)) :
    {w | (CB N).Reachable u w}.ncard = m := by
  choose c hc using exists_vertex hN hBin hLevel hC hm h4 hO
  have : {w | (CB N).Reachable u w} = Set.range c := by
    ext w
    rw [Set.mem_ofPred_eq, reachable_iff hN hBin hLevel hC hm h4 hO i hu]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, eq_of_val_eq ((hc j).trans hj.symm)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, hc j⟩
  rw [this, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro j k hjk
  exact index_eq hN hBin hLevel hC hm h4 hO (hc j) (hjk ▸ hc k)

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **The only hybrid node of a cycle of `N⁻` at an attachment of the cycle is its own, `b 0`.** -/
theorem eq_zero_of_mk_eq {u : CV N} {i : Fin m} (hu : u.1.1 = Quot.mk _ (b i)) {h' : V} (hC' : IsMinusCycle N h')
    (hh' : u.1.1 = Quot.mk _ h') : i = 0 ∧ h' = h := by
  have e₁ : h' = b i := eq_of_mk_eq hm h4 (blob_b hO i) (isKept_of_blob hN hBin hLevel hC (blob_b hO i))
    (isKept_of_blob hN hBin hLevel hC' .refl) (hh'.symm.trans hu)
  have e₂ : h = h' := reticulation_unique hN hLevel (v := h) .refl hC.1 (e₁ ▸ blob_b hO i) hC'.1
  refine ⟨hO.inj ?_, e₂.symm⟩
  rw [hO.base, e₂, e₁]

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **The two orders around a cycle from its hybrid node are equal or reverse to each other.** From
`b 0 = b' 0 = h`, the second attachment `b' 1` is a neighbour of `h` off bridges, `b 1` or `b (-1)`; then each
`b' (k + 1)` is the neighbour of `b' k` off bridges other than `b' (k - 1)` (`chainAdj_iff`). -/
theorem cycleOrder_unique {b' : Fin m → V} {P' : Fin m → List (E × V)} {t' : Fin m → E}
    (hO' : CycleOrder N h m b' P' t') : (∀ k, b' k = b k) ∨ ∀ k, b' k = b (-k) := by
  choose c hc using exists_vertex hN hBin hLevel hC hm h4 hO
  choose c' hc' using exists_vertex hN hBin hLevel hC hm h4 hO'
  have h0 : c' 0 = c 0 := eq_of_val_eq (by rw [hc', hc, hO.base, hO'.base])
  have hadj' : ∀ k : Fin m, (CB N).Adj (c' k) (c' (k + 1)) := fun k =>
    chainAdj_succ hN hBin hLevel hC hm h4 hO' k (hc' k) (hc' (k + 1))
  have hinj' : ∀ {j k : Fin m}, c' j = c' k → j = k := fun {j k} he =>
    index_eq hN hBin hLevel hC hm h4 hO' (hc' j) (he ▸ hc' k)
  have hnb : ∀ (k : Fin m) (w : CV N), (CB N).Adj (c k) w → w = c (k + 1) ∨ w = c (k - 1) := fun k w hw => by
    rcases (chainAdj_iff hN hBin hLevel hC hm h4 hO k (hc k) w).1 hw with h' | h'
    · exact Or.inl (eq_of_val_eq (h'.trans (hc _).symm))
    · exact Or.inr (eq_of_val_eq (h'.trans (hc _).symm))
  have hconv : ∀ {k l : Fin m}, c' k = c l → b' k = b l := fun {k l} he =>
    eq_of_mk_eq hm h4 (blob_b hO l) (isKept_of_blob hN hBin hLevel hC (blob_b hO l))
      (isKept_of_blob hN hBin hLevel hC (blob_b hO' k))
      ((hc' k).symm.trans ((congrArg (fun x => x.1.1) he).trans (hc l)))
  have h3 : 3 ≤ m := by omega
  have ha0 : (CB N).Adj (c 0) (c' 1) := by
    have := hadj' 0
    rwa [h0, zero_add] at this
  rcases hnb 0 (c' 1) ha0 with h1 | h1
  · left
    have key : ∀ n : ℕ, c' (n : Fin m) = c n ∧ c' ((n : Fin m) + 1) = c ((n : Fin m) + 1) := by
      intro n
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_add]
        exact ⟨h0, h1.trans (by rw [zero_add])⟩
      | succ n ih =>
        rw [Nat.cast_succ]
        refine ⟨ih.2, ?_⟩
        have ha := hadj' ((n : Fin m) + 1)
        rw [ih.2] at ha
        rcases hnb _ _ ha with h' | h'
        · exact h'
        · exfalso
          rw [add_sub_cancel_right, ← ih.1] at h'
          exact fin_ne_of_three_le h3 (Or.inr (Or.inl rfl)) (hinj' h').symm
    intro k
    have := (key k.val).1
    rw [Fin.cast_val_eq_self] at this
    exact hconv this
  · right
    have key : ∀ n : ℕ, c' (n : Fin m) = c (-(n : Fin m)) ∧ c' ((n : Fin m) + 1) = c (-((n : Fin m) + 1)) := by
      intro n
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_add, neg_zero]
        exact ⟨h0, h1.trans (by rw [zero_sub])⟩
      | succ n ih =>
        rw [Nat.cast_succ]
        refine ⟨ih.2, ?_⟩
        have ha := hadj' ((n : Fin m) + 1)
        rw [ih.2] at ha
        rcases hnb _ _ ha with h' | h'
        · exfalso
          rw [show -((n : Fin m) + 1) + 1 = -(n : Fin m) by abel, ← ih.1] at h'
          exact fin_ne_of_three_le h3 (Or.inr (Or.inl rfl)) (hinj' h').symm
        · rw [h']
          congr 1
          abel
    intro k
    have := (key k.val).1
    rw [Fin.cast_val_eq_self] at this
    exact hconv this

end Cycle

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **A vertex of `N_c^u` with an edge that is not a bridge is an attachment of a cycle of `N⁻` of size at least
`4`**: it has an arc off bridges in `N_c⁻` (`Nanuq.LO.ncard_neighborSet_chainGraph`), so it is a vertex of such a cycle
(`Nanuq.LO.exists_big_of_mem_nbAt`), of degree three, where a taxon attaches. -/
theorem exists_cycleOrder_of_chainAdj (hX : Nontrivial X) {u w : CV N} (hab : (CB N).Adj u w) :
    ∃ h, IsMinusCycle N h ∧ 4 ≤ minusCycleSize N h ∧ ∃ (m : ℕ) (_ : NeZero m) (b : Fin m → V)
      (P : Fin m → List (E × V)) (t : Fin m → E), minusCycleSize N h = m ∧ CycleOrder N h m b P t ∧
        ∃ i, u.1.1 = Quot.mk _ (b i) := by
  have hloop := LO.source_ne_target_tilde (N := N) hN
  have hnb := LO.nbAt_tilde hN hBin hLevel hX
  have hbig := hbig_tilde hN hBin hLevel hX
  have hne : (LO.nbAt (tildeGraph N univ) u.1).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), ← LO.ncard_neighborSet_chainGraph hloop hnb hbig]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨w, hab⟩
  obtain ⟨g₀, hg₀⟩ := hne
  obtain ⟨h, v, hv, hQ, h3, hvb, hvu, -⟩ := LO.exists_big_of_mem_nbAt hN hBin hLevel hX hg₀
  have hdeg : keptDegree N univ v ≠ 2 := by
    rw [← LO.nodeDegree_toV hv (LO.not_isSmall_of_big h3 hvb), hvu]
    exact u.2
  obtain ⟨x, -, hx⟩ := (keptDegree_ne_two_iff hN hBin hLevel hQ hvb).1 hdeg
  obtain ⟨m, hm0, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hQ
  obtain ⟨i, hi⟩ := (hO.attach v).1 ⟨x, hx⟩
  refine ⟨h, hQ, h3, m, hm0, b, P, t, hm, hO, i, ?_⟩
  rw [hi, ← hvu]
  rfl

end Network

end Nanuq.DG
