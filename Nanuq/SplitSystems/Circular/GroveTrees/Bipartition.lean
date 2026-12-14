module

public import Nanuq.SplitSystems.GroveBridge
public import Nanuq.SplitSystems.Circular.Contained
public import Nanuq.SplitSystems.Circular.Kept
public import Nanuq.SplitSystems.Circular.Defs
public import Nanuq.SplitSystems.Circular.GroveTrees.Proper

/-!
# The connected bipartitions of `N^u`

A side of a split of a tree contained in `N^u` is the set of taxa of a set `P` of vertices of `N^u` such that `P` and
its complement are connected (`External.Gambette2012.exists_isConnSet_of_mem_networkSplits`). When the cycles of `N⁻`
have size at most `4`, the split of such a set is a cut split of `N⁻`, or a cycle split of a cycle of size `4`
(`GT.cut_or_cycle_of_isConnSet`).

An edge of `N⁻` crosses `P`. If its arc is a bridge of `N`, the cut of the bridge is crossed by no other edge of `N⁻`,
so `P` is a side of the cut, and its taxa are the cluster of the bridge. Otherwise the edge is on a cycle of `N⁻`. A
vertex off the cycle is on the side of `P` of the vertex of the cycle at which it attaches: the edges leaving the set of
vertices attached at `b l` leave from `b l` (`GT.gate`), so a walk inside `P` or its complement from there to the other
end of the crossing edge passes through `b l`. The taxa in `P` are those attached at the vertices of the cycle in `P`.
On a cycle of size at most `3`, one side has a single block, a cut split; on a cycle of size `4`, a side with two
blocks has them adjacent, since `b 1` and `b 3` separate `b 0` from `b 2` (`GT.sep`): the edges leaving the vertices
attached at `h = b 0` are the two hybrid edges into `h`, from `b 1` and `b 3` in `N⁻`.

Helper declarations of `Nanuq/SplitSystems/Circular/GroveTrees.lean`, in the namespace `Nanuq.GT`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open External.Gambette2012
open scoped Classical

namespace Nanuq.GT

/-! ### Leaving a set through a gate -/

section Gate

variable {W : Type*} {G : SimpleGraph W}

/-- **A connected set that leaves a set `R` through a gate `g` holds the gate**: if every edge from `R` to its
complement leaves from `g`, a connected set with a vertex in `R` and one out of it holds `g`. -/
theorem gate {R P : Set W} {g : W} (hR : ∀ r r', G.Adj r r' → r ∈ R → r' ∉ R → r = g) (hP : IsConnSet G P)
    {z p : W} (hzP : z ∈ P) (hzR : z ∈ R) (hpP : p ∈ P) (hpR : p ∉ R) : g ∈ P := by
  obtain ⟨c, d, ⟨hcd, hc, -⟩, hcR, hdR⟩ := CC.exists_step_out (hP z hzP p hpP) hzR hpR
  rw [← hR c d hcd hcR hdR]
  exact hc

end Gate

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}

/-! ### The vertices of the edges of `N⁻` -/

section Ends

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hX : Nontrivial X)
include hN hBin hX

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A vertex strictly below `LSA(X)` is its own vertex of `N⁻`. -/
theorem proj_val_of {v : V} (hv : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) v)
    (hne : v ≠ lsa hN Set.univ Set.univ_nonempty) : (GB.proj hN hBin hX v).1.1 = v := by
  unfold GB.proj
  rw [dite_eq_left_of_eq_true (eq_true ⟨hv, hne⟩)]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The source in `N⁻` of an edge whose arc does not leave `LSA(X)` is the source of the arc. -/
theorem source_val_of_ne {e : SemidirectedArc hN hBin hX}
    (he : N.graph.source e.1.1 ≠ lsa hN Set.univ Set.univ_nonempty) :
    ((N.semidirected hN hBin hX).graph.source e).1.1 = N.graph.source e.1.1 := by
  rw [GB.source_eq_proj]
  exact proj_val_of hN hBin hX e.1.2.1 he

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The source in `N⁻` of an edge whose arc leaves `LSA(X)` is the child of `rootTreeArc`. -/
theorem source_val_of_eq {e : SemidirectedArc hN hBin hX}
    (he : N.graph.source e.1.1 = lsa hN Set.univ Set.univ_nonempty) :
    ((N.semidirected hN hBin hX).graph.source e).1.1 = N.graph.target (rootTreeArc hN hBin hX).1 := by
  rw [GB.source_eq_proj, he, GB.proj_lsa]
  rfl

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The target in `N⁻` of an edge is the target of its arc. -/
theorem target_val (e : SemidirectedArc hN hBin hX) :
    ((N.semidirected hN hBin hX).graph.target e).1.1 = N.graph.target e.1.1 := rfl

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The leaf of a taxon in `N⁻` is its leaf in `N`. -/
theorem leaf_val (x : X) : ((N.semidirected hN hBin hX).leaf x).1.1 = N.leaf x := rfl

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **An edge of `N⁻` crossing the vertices of `N⁻` in a set `S` of vertices of `N`**: its arc crosses `S`, or it
leaves `LSA(X)` and `rootTreeArc` crosses `S`. -/
theorem crosses_lift {S : Set V} {e : SemidirectedArc hN hBin hX}
    (h : (N.semidirected hN hBin hX).graph.Crosses e {a | a.1.1 ∈ S}) :
    N.graph.Crosses e.1.1 S ∨ (N.graph.source e.1.1 = lsa hN Set.univ Set.univ_nonempty ∧
      N.graph.Crosses (rootTreeArc hN hBin hX).1 S) := by
  unfold DirectedMultigraph.Crosses at h ⊢
  simp only [Set.mem_ofPred_eq, target_val] at h
  by_cases hs : N.graph.source e.1.1 = lsa hN Set.univ Set.univ_nonempty
  · rw [source_val_of_eq hN hBin hX hs] at h
    have hrs : N.graph.source (rootTreeArc hN hBin hX).1 = N.graph.source e.1.1 :=
      (GB.source_rootTreeArc hN hBin hX).trans hs.symm
    rw [hrs]
    by_cases h1 : N.graph.source e.1.1 ∈ S <;> tauto
  · rw [source_val_of_ne hN hBin hX hs] at h
    exact Or.inl h

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- An edge of `N⁻` crosses the vertices of `N⁻` in `S` exactly when its arc crosses `S`, if `rootTreeArc` does not. -/
theorem crosses_lift_iff {S : Set V} (hr : ¬ N.graph.Crosses (rootTreeArc hN hBin hX).1 S)
    (e : SemidirectedArc hN hBin hX) :
    (N.semidirected hN hBin hX).graph.Crosses e {a | a.1.1 ∈ S} ↔ N.graph.Crosses e.1.1 S := by
  refine ⟨fun h => (crosses_lift hN hBin hX h).resolve_right fun h' => hr h'.2, fun h => ?_⟩
  unfold DirectedMultigraph.Crosses at h hr ⊢
  simp only [Set.mem_ofPred_eq, target_val]
  by_cases hs : N.graph.source e.1.1 = lsa hN Set.univ Set.univ_nonempty
  · rw [source_val_of_eq hN hBin hX hs]
    have hrs : N.graph.source (rootTreeArc hN hBin hX).1 = N.graph.source e.1.1 :=
      (GB.source_rootTreeArc hN hBin hX).trans hs.symm
    rw [hrs] at hr
    by_cases h1 : N.graph.source e.1.1 ∈ S <;> tauto
  · rw [source_val_of_ne hN hBin hX hs]
    exact h

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Two vertices adjacent in `N^u` are the ends of an edge of `N⁻`. -/
theorem exists_edge_of_adj {a b : SemidirectedVertex hN hX} (h : (minusUnderlying hN hBin hX).graph.Adj a b) :
    ∃ e : SemidirectedArc hN hBin hX,
      ((N.semidirected hN hBin hX).graph.source e = a ∧ (N.semidirected hN hBin hX).graph.target e = b) ∨
        ((N.semidirected hN hBin hX).graph.source e = b ∧ (N.semidirected hN hBin hX).graph.target e = a) := by
  change (SimpleGraph.fromRel _).Adj a b at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩
  · exact ⟨e, Or.inl ⟨h₁, h₂⟩⟩
  · exact ⟨e, Or.inr ⟨h₁, h₂⟩⟩

end Ends

/-! ### The vertices attached at a set of vertices of a cycle -/

section Attach

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The vertices of the cycle of `h` where `Q` holds, and the vertices off the cycle attached at one of them. -/
def attachSet (N : RootedNetwork V E X) (h : V) (Q : V → Prop) : Set V :=
  {z | (N.graph.blobSetoid h z ∧ Q z) ∨ (¬ N.graph.blobSetoid h z ∧ ∃ w, Q w ∧ GS.IsVAtt N h z w)}

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A vertex of the cycle is in `attachSet N h Q` when `Q` holds at it. -/
theorem mem_attachSet_of_blob {h z : V} {Q : V → Prop} (hz : N.graph.blobSetoid h z) :
    z ∈ attachSet N h Q ↔ Q z := by
  simp only [attachSet, Set.mem_ofPred_eq]
  tauto

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A vertex off the cycle is in `attachSet N h Q` when it attaches where `Q` holds. -/
theorem mem_attachSet_of_not_blob {h z : V} {Q : V → Prop} (hz : ¬ N.graph.blobSetoid h z) :
    z ∈ attachSet N h Q ↔ ∃ w, Q w ∧ GS.IsVAtt N h z w := by
  simp only [attachSet, Set.mem_ofPred_eq]
  tauto

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **An arc crossing `attachSet N h Q` is an arc of the cycle with `Q` at one end only**: an arc leaving the cycle
attaches its other end at its end on the cycle, and an arc off the cycle joins two vertices with the same attachment
(the argument of `GS.mem_displayedCluster_of_side`). -/
theorem crosses_attachSet (hN : N.IsPhylogenetic) {h : V} {Q : V → Prop} {f : E}
    (hc : N.graph.Crosses f (attachSet N h Q)) :
    f ∈ N.graph.blobArcs h ∧ ¬ (Q (N.graph.source f) ↔ Q (N.graph.target f)) := by
  have hnc : (N.graph.source f ∈ attachSet N h Q ↔ N.graph.target f ∈ attachSet N h Q) → False := by
    intro hf
    unfold DirectedMultigraph.Crosses at hc
    tauto
  by_cases hsb : N.graph.blobSetoid h (N.graph.source f) <;>
    by_cases htb : N.graph.blobSetoid h (N.graph.target f)
  · refine ⟨mem_blobArcs_iff.2 ⟨hsb, htb⟩, fun hq => hnc ?_⟩
    rw [mem_attachSet_of_blob hsb, mem_attachSet_of_blob htb]
    exact hq
  · exfalso
    have hv := GS.isVAtt_target hN hsb htb
    refine hnc ?_
    rw [mem_attachSet_of_blob hsb, mem_attachSet_of_not_blob htb]
    exact ⟨fun hq => ⟨_, hq, hv⟩, fun ⟨w, hq, hw⟩ => (hv.eq htb hw) ▸ hq⟩
  · exfalso
    have hv := GS.isVAtt_source hN htb hsb
    refine hnc ?_
    rw [mem_attachSet_of_blob htb, mem_attachSet_of_not_blob hsb]
    exact ⟨fun ⟨w, hq, hw⟩ => (hv.eq hsb hw) ▸ hq, fun hq => ⟨_, hq, hv⟩⟩
  · exfalso
    have hst : BlockWalk N h (N.graph.source f) (N.graph.target f) :=
      .single ⟨hsb, htb, f, Or.inl ⟨rfl, rfl⟩⟩
    refine hnc ?_
    rw [mem_attachSet_of_not_blob hsb, mem_attachSet_of_not_blob htb]
    exact ⟨fun ⟨w, hq, hw⟩ => ⟨w, hq, hw.of_blockWalk hst⟩,
      fun ⟨w, hq, hw⟩ => ⟨w, hq, hw.of_blockWalk (blockWalk_symm hst)⟩⟩

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hX : Nontrivial X)
include hN hBin hX

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **An edge of `N⁻` crossing the vertices of `N⁻` attached where `Q` holds has an end where `Q` holds**, when `Q`
fails at `LSA(X)`: its arc is an arc of the cycle with `Q` at one end; if the arc leaves `LSA(X)`, `Q` holds at its
target, or `rootTreeArc` crosses and `Q` holds at the child of `rootTreeArc`, the source of the edge in `N⁻`. -/
theorem end_of_crosses {h : V} {Q : V → Prop} (hQ : ¬ Q (lsa hN Set.univ Set.univ_nonempty))
    {e : SemidirectedArc hN hBin hX}
    (hc : (N.semidirected hN hBin hX).graph.Crosses e {a | a.1.1 ∈ attachSet N h Q}) :
    Q ((N.semidirected hN hBin hX).graph.source e).1.1 ∨ Q ((N.semidirected hN hBin hX).graph.target e).1.1 := by
  rw [target_val]
  rcases crosses_lift hN hBin hX hc with hc' | ⟨hs, hc'⟩
  · have hq := (crosses_attachSet hN hc').2
    by_cases hs : N.graph.source e.1.1 = lsa hN Set.univ Set.univ_nonempty
    · rw [hs] at hq
      exact Or.inr (by tauto)
    · rw [source_val_of_ne hN hBin hX hs]
      tauto
  · have hq := (crosses_attachSet hN hc').2
    rw [GB.source_rootTreeArc] at hq
    rw [source_val_of_eq hN hBin hX hs]
    exact Or.inl (by tauto)

end Attach

/-! ### A cycle of `N⁻` -/

section Cycle

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : Nontrivial X)
include hN hBin hLevel hX

omit [DecidableEq X] in
/-- A vertex of a cycle of `N⁻` is below `LSA(X)`. -/
theorem reaches_of_blob {h u : V} (hC : IsMinusCycle N h) (hu : N.graph.blobSetoid h u) :
    N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) u := by
  obtain ⟨f, -, -, hf, -, hfu, -⟩ := Quartet.exists_two_blobArcs hN hBin hLevel hC.1 hu
  have hfl := GB.reaches_source_of_mem_blobArcs hN hBin hX hC hf
  rcases hfu with h' | h'
  · exact h' ▸ hfl
  · exact h' ▸ hfl.tail ⟨f, rfl, rfl⟩

omit [DecidableEq X] in
/-- A vertex of a cycle of `N⁻` at which no taxon attaches is `LSA(X)`. -/
theorem eq_lsa_of_not_attach {h u : V} (hC : IsMinusCycle N h) (hu : N.graph.blobSetoid h u)
    (hna : ¬ ∃ x, IsAttachment N h x u) : u = lsa hN Set.univ Set.univ_nonempty := by
  by_contra hne
  exact hna (GB.exists_isAttachment_of_ne_lsa hN hBin hLevel hX hC hu hne)

omit [DecidableEq X] in
/-- The vertex of `N⁻` at a vertex of the order of a cycle. -/
theorem proj_b_val {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] {b : Fin m → V}
    {P : Fin m → List (E × V)} {t : Fin m → E} (hO : GS.CycleOrder N h m b P t) (l : Fin m) :
    (GB.proj hN hBin hX (b l)).1.1 = b l := by
  obtain ⟨x, hx⟩ := hO.exists_attachment l
  exact proj_val_of hN hBin hX (reaches_of_blob hN hBin hLevel hX hC hx.1)
    (ne_lsa_of_isAttachment hN hBin hLevel hX hC hx)

omit [Fintype V] [Fintype E] [DecidableEq X] hLevel in
/-- An arc into the hybrid node `h` of a cycle is not `rootTreeArc`, a tree arc. -/
theorem ne_rootTreeArc_of_target {h : V} (hC : IsMinusCycle N h) {f : E} (hf : N.graph.target f = h) :
    f ≠ (rootTreeArc hN hBin hX).1 := by
  rintro rfl
  have hrt := GB.isTreeArc_rootTreeArc hN hBin hX
  unfold IsTreeArc at hrt
  rw [hf] at hrt
  have := hC.1
  omega

omit [DecidableEq X] in
/-- **The hybrid edge `t (-1)` comes from `b (-1)` in `N⁻`.** The segment from `b (-1)` to `h` is the arc `t (-1)`,
or passes through a vertex at which no taxon attaches, `LSA(X)`; then `rootTreeArc` is its other arc, which enters
`b (-1)`, and the edge of `N⁻` of `t (-1)` leaves the child of `rootTreeArc`. -/
theorem source_last_val {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : 2 ≤ m) {b : Fin m → V}
    {P : Fin m → List (E × V)} {t : Fin m → E} (hO : GS.CycleOrder N h m b P t) {e : SemidirectedArc hN hBin hX}
    (he : e.1.1 = t (-1)) : ((N.semidirected hN hBin hX).graph.source e).1.1 = b (-1) := by
  have hh₂ := hC.1
  have hlast := hO.target_last hN hBin hLevel hh₂
  have hne0 : b (-1) ≠ h := by
    intro h'
    rw [← hO.base] at h'
    have := congrArg Fin.val (hO.inj h')
    rw [GS.fin_val_neg_one] at this
    simp at this
    omega
  have h0 : b (-1 + 1) = h := by rw [neg_add_cancel, hO.base]
  obtain ⟨x, hx⟩ := hO.exists_attachment (-1)
  have hbl := ne_lsa_of_isAttachment hN hBin hLevel hX hC hx
  have hbr := reaches_of_blob hN hBin hLevel hX hC hx.1
  rcases hO.segment hN hBin hLevel hh₂ (-1) with ⟨-, hj⟩ | ⟨g, z, hP, hjg, hjt⟩
  · rw [h0] at hj
    have hs : N.graph.source (t (-1)) = b (-1) := by
      rcases hj with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · exact absurd (h2.symm.trans hlast) hne0
    rw [source_val_of_ne hN hBin hX (by rw [he, hs]; exact hbl), he, hs]
  · rw [h0] at hjt
    have hzP : z ∈ (P (-1)).map Prod.snd := by rw [hP]; simp
    have hzb := (GS.sameBlob_of_joins (hO.arc_last (-1)) hjt).1
    have hz := eq_lsa_of_not_attach hN hBin hLevel hX hC hzb (hO.not_isAttachment_of_mem hzP)
    have hzh : z ≠ h := fun h' => hO.ne_of_mem (-1) 0 z hzP (h'.trans hO.base.symm)
    have hs : N.graph.source (t (-1)) = z := by
      rcases hjt with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · exact absurd (h2.symm.trans hlast) hzh
    have hgt : N.graph.source g = z ∧ N.graph.target g = b (-1) := by
      rcases hjg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine absurd ?_ (not_reaches_target_source hN.acyclic g)
        rw [h1, h2, hz]
        exact hbr
      · exact ⟨h1, h2⟩
    have hgr : g = (rootTreeArc hN hBin hX).1 := by
      by_contra hgr
      have := Quartet.eq_of_source_eq_lsa (Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩) hX (hgt.1.trans hz)
        (hs.trans hz) hgr (ne_rootTreeArc_of_target hN hBin hX hC hlast)
      rw [this] at hgt
      exact hne0 (hgt.2.symm.trans hlast)
    rw [source_val_of_eq hN hBin hX (by rw [he, hs, hz]), ← hgr, hgt.2]

omit [DecidableEq X] in
/-- **The other hybrid edge into `h` comes from `b 1` in `N⁻`.** It is the first arc of the segment from `h` to `b 1`:
that arc alone, or one into `h` from a vertex at which no taxon attaches, `LSA(X)`, whose other arc `t 0`, entering
`b 1`, is then `rootTreeArc`. -/
theorem source_first_val {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : 2 ≤ m) {b : Fin m → V}
    {P : Fin m → List (E × V)} {t : Fin m → E} (hO : GS.CycleOrder N h m b P t) {k : E}
    (hkb : k ∈ N.graph.blobArcs h) (hkh : N.graph.target k = h) (hkt : k ≠ t (-1)) {e : SemidirectedArc hN hBin hX}
    (he : e.1.1 = k) : ((N.semidirected hN hBin hX).graph.source e).1.1 = b 1 := by
  have hh₂ := hC.1
  have hne1 : b 1 ≠ h := by
    intro h'
    rw [← hO.base] at h'
    have := congrArg Fin.val (hO.inj h')
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  obtain ⟨x, hx⟩ := hO.exists_attachment 1
  have hbl := ne_lsa_of_isAttachment hN hBin hLevel hX hC hx
  have hbr := reaches_of_blob hN hBin hLevel hX hC hx.1
  rcases hO.eq_of_target_eq hN hBin hLevel hh₂ hkb hkh with h1 | ⟨hP, hk0⟩ | ⟨z, hP⟩
  · exact absurd h1 hkt
  · rcases hO.segment hN hBin hLevel hh₂ 0 with ⟨-, hj⟩ | ⟨g, z, hP', -, -⟩
    · rw [zero_add, hO.base, ← hk0] at hj
      have hs : N.graph.source k = b 1 := by
        rcases hj with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact absurd (h2.symm.trans hkh) hne1
        · exact h1
      rw [source_val_of_ne hN hBin hX (by rw [he, hs]; exact hbl), he, hs]
    · rw [hP] at hP'
      simp at hP'
  · rcases hO.segment hN hBin hLevel hh₂ 0 with ⟨hP', -⟩ | ⟨g, z', hP', hjg, hjt⟩
    · rw [hP] at hP'
      simp at hP'
    · rw [hP] at hP'
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hP'
      obtain ⟨rfl, rfl⟩ := hP'
      rw [hO.base] at hjg
      rw [zero_add] at hjt
      have hzP : z ∈ (P 0).map Prod.snd := by rw [hP]; simp
      have hzb := (GS.sameBlob_of_joins hkb hjg).2
      have hz := eq_lsa_of_not_attach hN hBin hLevel hX hC hzb (hO.not_isAttachment_of_mem hzP)
      have hzh : z ≠ h := fun h' => hO.ne_of_mem 0 0 z hzP (h'.trans hO.base.symm)
      have hs : N.graph.source k = z := by
        rcases hjg with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact absurd (h2.symm.trans hkh) hzh
        · exact h1
      have ht0 : N.graph.source (t 0) = z ∧ N.graph.target (t 0) = b 1 := by
        rcases hjt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · refine absurd ?_ (not_reaches_target_source hN.acyclic (t 0))
          rw [h1, h2, hz]
          exact hbr
      have hr : t 0 = (rootTreeArc hN hBin hX).1 := by
        by_contra hr
        have := Quartet.eq_of_source_eq_lsa (Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩) hX (ht0.1.trans hz)
          (hs.trans hz) hr (ne_rootTreeArc_of_target hN hBin hX hC hkh)
        rw [this] at ht0
        exact hne1 (ht0.2.symm.trans hkh)
      rw [source_val_of_eq hN hBin hX (by rw [he, hs, hz]), ← hr, ht0.2]

omit [DecidableEq X] in
/-- **`b 1` and `b (-1)` separate `h` from the other vertices of the cycle in `N^u`**: a connected set holding `h` and
another `b l` holds `b 1` or `b (-1)`. The edges of `N⁻` leaving the vertices attached at `h` are the two hybrid edges
into `h` (its arc out is a bridge, and `rootTreeArc` a tree arc), from `b 1` and `b (-1)`. -/
theorem sep {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : 2 ≤ m) {b : Fin m → V}
    {P : Fin m → List (E × V)} {t : Fin m → E} (hO : GS.CycleOrder N h m b P t) {Z : Set (SemidirectedVertex hN hX)}
    (hZ : IsConnSet (minusUnderlying hN hBin hX).graph Z) (h0 : GB.proj hN hBin hX (b 0) ∈ Z) {l : Fin m}
    (hl : l ≠ 0) (hlZ : GB.proj hN hBin hX (b l) ∈ Z) :
    GB.proj hN hBin hX (b 1) ∈ Z ∨ GB.proj hN hBin hX (b (-1)) ∈ Z := by
  have hh₂ := hC.1
  set S := N.semidirected hN hBin hX
  set R : Set (SemidirectedVertex hN hX) := {a | a.1.1 ∈ attachSet N h (· = h)} with hRdef
  have hbv := proj_b_val hN hBin hLevel hX hC hO
  have hbb : ∀ l, N.graph.blobSetoid h (b l) := fun l => (hO.exists_attachment l).choose_spec.1
  have hmemR : ∀ l, GB.proj hN hBin hX (b l) ∈ R ↔ b l = h := fun l => by
    change (GB.proj hN hBin hX (b l)).1.1 ∈ attachSet N h (· = h) ↔ _
    rw [hbv, mem_attachSet_of_blob (hbb l)]
  have h0R : GB.proj hN hBin hX (b 0) ∈ R := (hmemR 0).2 hO.base
  have hlR : GB.proj hN hBin hX (b l) ∉ R := fun h' => hl (hO.inj (((hmemR l).1 h').trans hO.base.symm))
  obtain ⟨c, d, ⟨hcd, -, hdZ⟩, hcR, hdR⟩ := CC.exists_step_out (hZ _ h0 _ hlZ) h0R hlR
  obtain ⟨e, he⟩ := exists_edge_of_adj hN hBin hX hcd
  have hcross : S.graph.Crosses e R := by
    unfold DirectedMultigraph.Crosses
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact Or.inl ⟨hcR, hdR⟩
    · rw [h1, h2]
      exact Or.inr ⟨hcR, hdR⟩
  have hhl : h ≠ lsa hN Set.univ Set.univ_nonempty := by
    obtain ⟨x, hx⟩ := hO.exists_attachment 0
    rw [hO.base] at hx
    exact ne_lsa_of_isAttachment hN hBin hLevel hX hC hx
  rcases crosses_lift hN hBin hX hcross with hc' | ⟨-, hc'⟩
  · obtain ⟨heb, hq⟩ := crosses_attachSet hN hc'
    have hth : N.graph.target e.1.1 = h := by
      by_contra hth
      have hsh : N.graph.source e.1.1 = h := by tauto
      obtain ⟨eh, -, hehu, hehb⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hh₂
      exact heb.1 (hehu _ hsh ▸ hehb)
    have hsrc : (S.graph.source e).1.1 = b 1 ∨ (S.graph.source e).1.1 = b (-1) := by
      by_cases hel : e.1.1 = t (-1)
      · exact Or.inr (source_last_val hN hBin hLevel hX hC hm hO hel)
      · exact Or.inl (source_first_val hN hBin hLevel hX hC hm hO heb hth hel rfl)
    have htR : S.graph.target e ∈ R := by
      change (S.graph.target e).1.1 ∈ attachSet N h (· = h)
      rw [target_val, mem_attachSet_of_blob (hth ▸ (mem_blobArcs_iff.1 heb).2)]
      exact hth
    have hd : S.graph.source e = d := by
      rcases he with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact absurd (h2 ▸ htR) hdR
      · exact h1
    rw [← hd] at hdZ
    rcases hsrc with h' | h'
    · left
      rwa [show S.graph.source e = GB.proj hN hBin hX (b 1) from GB.semiV_ext hN hX (h'.trans (hbv 1).symm)]
        at hdZ
    · right
      rwa [show S.graph.source e = GB.proj hN hBin hX (b (-1)) from
        GB.semiV_ext hN hX (h'.trans (hbv (-1)).symm)] at hdZ
  · exfalso
    obtain ⟨-, hq⟩ := crosses_attachSet hN hc'
    rw [GB.source_rootTreeArc] at hq
    have hrt : N.graph.target (rootTreeArc hN hBin hX).1 = h := by tauto
    exact ne_rootTreeArc_of_target hN hBin hX hC hrt rfl

omit [DecidableEq X] in
/-- **The vertices attached at `b l` are on the side of `b l`**, for a set `P` of vertices of `N^u` that is connected
with its complement, and that holds one vertex of the cycle but not another. The edges of `N⁻` leaving the vertices
attached at `b l` leave from `b l` (`end_of_crosses`), so a walk inside `P`, or inside its complement, from such a
vertex to a vertex of the cycle other than `b l` passes through `b l` (`gate`). -/
theorem mem_iff_of_attach {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] {b : Fin m → V}
    {P : Fin m → List (E × V)} {t : Fin m → E} (hO : GS.CycleOrder N h m b P t)
    {Pv : Set (SemidirectedVertex hN hX)} (hP : IsConnSet (minusUnderlying hN hBin hX).graph Pv)
    (hP' : IsConnSet (minusUnderlying hN hBin hX).graph Pvᶜ) {u v : SemidirectedVertex hN hX} (hu : u ∈ Pv)
    (hv : v ∉ Pv) (hub : N.graph.blobSetoid h u.1.1) (hvb : N.graph.blobSetoid h v.1.1) (l : Fin m)
    {z : SemidirectedVertex hN hX} (hz : z.1.1 ∈ attachSet N h (· = b l)) :
    z ∈ Pv ↔ GB.proj hN hBin hX (b l) ∈ Pv := by
  set S := N.semidirected hN hBin hX
  set R : Set (SemidirectedVertex hN hX) := {a | a.1.1 ∈ attachSet N h (· = b l)} with hRdef
  have hbv := proj_b_val hN hBin hLevel hX hC hO l
  obtain ⟨x, hx⟩ := hO.exists_attachment l
  have hbl := ne_lsa_of_isAttachment hN hBin hLevel hX hC hx
  have hblob : ∀ w : SemidirectedVertex hN hX, N.graph.blobSetoid h w.1.1 → w ∈ R → w = GB.proj hN hBin hX (b l) :=
    fun w hw hwR => GB.semiV_ext hN hX
      ((show w.1.1 = b l from (mem_attachSet_of_blob (Q := (· = b l)) hw).1 hwR).trans hbv.symm)
  have hgate : ∀ r r', (minusUnderlying hN hBin hX).graph.Adj r r' → r ∈ R → r' ∉ R →
      r = GB.proj hN hBin hX (b l) := by
    intro r r' hrr hr hr'
    obtain ⟨e, he⟩ := exists_edge_of_adj hN hBin hX hrr
    have hcross : S.graph.Crosses e R := by
      unfold DirectedMultigraph.Crosses
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact Or.inl ⟨hr, hr'⟩
      · rw [h1, h2]
        exact Or.inr ⟨hr, hr'⟩
    have hend := end_of_crosses hN hBin hX (Q := (· = b l)) (fun h' => hbl h'.symm) hcross
    have hmem : ∀ w : SemidirectedVertex hN hX, w.1.1 = b l → w ∈ R := fun w hw => by
      change w.1.1 ∈ attachSet N h (· = b l)
      rw [hw, mem_attachSet_of_blob hx.1]
    have key : ∀ w : SemidirectedVertex hN hX, w.1.1 = b l → (w = r ∨ w = r') → r = GB.proj hN hBin hX (b l) := by
      rintro w hw (rfl | rfl)
      · exact GB.semiV_ext hN hX (hw.trans hbv.symm)
      · exact absurd (hmem _ hw) hr'
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hend with h' | h'
    · exact key _ h' (Or.inl h1)
    · exact key _ h' (Or.inr h2)
    · exact key _ h' (Or.inr h1)
    · exact key _ h' (Or.inl h2)
  constructor
  · intro hzP
    by_cases huR : u ∈ R
    · rw [← hblob u hub huR]
      exact hu
    · exact gate hgate hP hzP hz hu huR
  · intro hbP
    by_contra hzP
    by_cases hvR : v ∈ R
    · exact hv (hblob v hvb hvR ▸ hbP)
    · exact gate hgate hP' hzP hz hv hvR hbP

end Cycle

/-! ### The classification -/

section Classify

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hX : Nontrivial X)
include hN hBin hX

omit [Fintype V] [Fintype E] in
/-- **A connected bipartition crossed by an edge of `N⁻` whose arc is a bridge of `N` gives a cut split.** The cut of
the bridge is crossed by no other edge of `N⁻` (`crosses_lift_iff`), so a walk inside `P`, or inside its complement,
stays on one side of it: `P` is the side of the cut at its end of the edge, and its taxa are the cluster of the bridge
or the complement (`GS.displayedCluster_eq_of_crosses`). -/
theorem cut_of_isBridge {Pv : Set (SemidirectedVertex hN hX)} (hP : IsConnSet (minusUnderlying hN hBin hX).graph Pv)
    (hP' : IsConnSet (minusUnderlying hN hBin hX).graph Pvᶜ) {f : SemidirectedArc hN hBin hX}
    (hf : (N.semidirected hN hBin hX).graph.Crosses f Pv) (hb : N.graph.underlying.IsBridge f.1.1) {s : Split X}
    {A : Finset X} (hAs : A ∈ s.val) (hA : ∀ x, x ∈ A ↔ (N.semidirected hN hBin hX).leaf x ∈ Pv) :
    s ∈ splitsOf (treeOfBlobs N) := by
  set S := N.semidirected hN hBin hX
  obtain ⟨Sb, hSb⟩ := (N.graph.isBridge_iff f.1.1).1 hb
  have hr : ¬ N.graph.Crosses (rootTreeArc hN hBin hX).1 Sb := fun hc => f.2 (Subtype.ext ((hSb _).1 hc).symm)
  set Sh : Set (SemidirectedVertex hN hX) := {a | a.1.1 ∈ Sb} with hShdef
  have hfS : S.graph.Crosses f Sh := (crosses_lift_iff hN hBin hX hr f).2 ((hSb _).2 rfl)
  -- an edge of `N^u` with both ends on one side of `P` keeps the side of the cut
  have hstep : ∀ c d, (minusUnderlying hN hBin hX).graph.Adj c d → (c ∈ Pv ↔ d ∈ Pv) → (c ∈ Sh ↔ d ∈ Sh) := by
    intro c d hcd hcdP
    obtain ⟨e, he⟩ := exists_edge_of_adj hN hBin hX hcd
    have hef : e ≠ f := by
      rintro rfl
      unfold DirectedMultigraph.Crosses at hf
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hf <;> tauto
    have hnc : ¬ S.graph.Crosses e Sh := fun hc =>
      hef (GB.semiA_ext hN hBin hX ((hSb _).1 ((crosses_lift_iff hN hBin hX hr e).1 hc)))
    unfold DirectedMultigraph.Crosses at hnc
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hnc <;> tauto
  have hkeep : ∀ {Z : Set (SemidirectedVertex hN hX)}, (∀ c d, c ∈ Z → d ∈ Z → (c ∈ Pv ↔ d ∈ Pv)) →
      IsConnSet (minusUnderlying hN hBin hX).graph Z → ∀ a ∈ Z, ∀ b ∈ Z, (a ∈ Sh ↔ b ∈ Sh) := by
    intro Z hZP hZ a ha b hb'
    have hw := hZ a ha b hb'
    clear hb'
    induction hw with
    | refl => exact Iff.rfl
    | tail _ hcd ih => exact ih.trans (hstep _ _ hcd.1 (hZP _ _ hcd.2.1 hcd.2.2))
  -- the ends `p ∈ P` and `q ∉ P` of `f`, on the two sides of the cut
  obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q, p ∈ Pv ∧ q ∉ Pv ∧ (p ∈ Sh ↔ q ∉ Sh) := by
    unfold DirectedMultigraph.Crosses at hf hfS
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, h1, h2, by tauto⟩
    · exact ⟨_, _, h1, h2, by tauto⟩
  have hside : ∀ z, z ∈ Pv ↔ (z ∈ Sh ↔ p ∈ Sh) := by
    intro z
    constructor
    · intro hz
      exact hkeep (fun _ _ hc hd => iff_of_true hc hd) hP z hz p hp
    · intro hz
      by_contra hzP
      have := hkeep (Z := Pvᶜ) (fun _ _ hc hd => iff_of_false hc hd) hP' z hzP q hq
      tauto
  have hAS : ∀ x, x ∈ A ↔ (N.leaf x ∈ Sb ↔ p.1.1 ∈ Sb) := fun x => (hA x).trans (hside _)
  -- the cluster of the bridge
  obtain ⟨c₀⟩ := Nanuq.nonempty_parentChoice hN
  have hin := GS.indegree_target_le_one_of_isBridge hN hb
  have hkept := GS.notMem_deletedArcs_of_indegree hN c₀ hin
  have hcl : N.displayedCluster c₀ (N.graph.target f.1.1) ∈ s.val := by
    rw [GS.mem_split_iff hAs]
    have hfc := (hSb f.1.1).2 rfl
    by_cases ht : N.graph.target f.1.1 ∈ Sb
    · have hs : N.graph.source f.1.1 ∉ Sb := by
        unfold DirectedMultigraph.Crosses at hfc
        tauto
      rw [GS.displayedCluster_eq_of_crosses hN c₀ hkept (fun g hg => Or.inl ((hSb g).1 hg)) ht hs]
      by_cases hpS : p.1.1 ∈ Sb
      · left
        ext x
        simp [hAS, hpS]
      · right
        ext x
        simp [hAS, hpS]
    · have hs : N.graph.source f.1.1 ∈ Sb := by
        unfold DirectedMultigraph.Crosses at hfc
        tauto
      rw [GS.displayedCluster_eq_of_crosses hN c₀ hkept
        (fun g hg => Or.inl ((hSb g).1 ((N.graph.crosses_compl g Sb).1 hg))) ht (fun h' => h' hs)]
      by_cases hpS : p.1.1 ∈ Sb
      · right
        ext x
        simp [hAS, hpS]
      · left
        ext x
        simp [hAS, hpS]
  obtain ⟨x, y, hx, hy⟩ := GS.exists_mem_notMem_of_mem_split hcl
  exact (GS.mem_splitsOf_treeOfBlobs_iff hN c₀ s).2
    ⟨f.1.1, hkept, GS.isMinusArc_of_mem_of_notMem hN c₀ hin hx hy, hb, hcl⟩

omit [DecidableEq X] in
/-- **An arc below `LSA(X)` that is not a bridge is on a cycle of `N⁻`**: a taxon is below its hybrid node `h`, and one
is not, since otherwise the bridge out of `h` would make a stable ancestor of the taxa strictly below `LSA(X)`, above
the source of the arc. -/
theorem exists_minusCycle (hLevel : N.IsLevelOne) {e : E} (hb : ¬ N.graph.underlying.IsBridge e)
    (he : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source e)) :
    ∃ h, IsMinusCycle N h ∧ e ∈ N.graph.blobArcs h := by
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
    have hst' := CC.isStableAncestor_of_isBridge hN hgb fun x =>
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

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hBin hX in
/-- A parent choice keeping a given arc into a reticulation. -/
theorem exists_choice_eq {h : V} (hr : h ≠ N.root) {k : E} (hk : N.graph.target k = h) :
    ∃ c : N.ParentChoice, (c ⟨h, hr⟩).val = k := by
  obtain ⟨c₀⟩ := Nanuq.nonempty_parentChoice hN
  exact ⟨fun v => if hv : v.val = h then ⟨k, hk.trans hv.symm⟩ else c₀ v, by simp⟩

omit [Fintype X] [DecidableEq X] hX in
/-- **Parent choices deleting, and keeping, the arc `t (-1)` into the hybrid node of a cycle.** -/
theorem exists_choice_last (hLevel : N.IsLevelOne) {h : V} (hh₂ : 2 ≤ N.graph.indegree h) {m : ℕ} [NeZero m]
    {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : GS.CycleOrder N h m b P t) :
    (∃ c : N.ParentChoice, t (-1) ∈ N.deletedArcs c) ∧ ∃ c : N.ParentChoice, t (-1) ∉ N.deletedArcs c := by
  have hr : h ≠ N.root := reticulation_ne_root hN hh₂
  have hlast := hO.target_last hN hBin hLevel hh₂
  have hv : N.graph.target (t (-1)) = (⟨h, hr⟩ : {v : V // v ≠ N.root}).val := hlast
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  obtain ⟨k, hkh, hkt⟩ : ∃ k, N.graph.target k = h ∧ k ≠ t (-1) := by
    rcases C.arcs _ hlast with h' | h'
    · exact ⟨k₂, C.target₂, fun h'' => C.ne (h'.symm.trans h''.symm)⟩
    · exact ⟨k₁, C.target₁, fun h'' => C.ne (h''.trans h')⟩
  obtain ⟨c₁, hc₁⟩ := exists_choice_eq hN hr hkh
  obtain ⟨c₂, hc₂⟩ := exists_choice_eq hN hr hlast
  refine ⟨⟨c₁, ?_⟩, ⟨c₂, ?_⟩⟩
  · rw [GS.mem_deletedArcs_iff hv, hc₁]
    exact hkt
  · rw [GS.mem_deletedArcs_iff hv, hc₂, not_not]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hN hBin hX in
/-- On four indices, a boolean that is true at two and false at two is true at a pair of them. -/
theorem fin4_cases_bool : ∀ β : Fin 4 → Bool,
    ¬ ((∀ l l', β l = true → β l' = true → l = l') ∨ ∀ l l', β l = false → β l' = false → l = l') →
    (β 0 = true ∧ β 1 = true ∧ β 2 = false ∧ β 3 = false) ∨ (β 0 = false ∧ β 1 = false ∧ β 2 = true ∧ β 3 = true) ∨
      (β 0 = true ∧ β 1 = false ∧ β 2 = false ∧ β 3 = true) ∨ (β 0 = false ∧ β 1 = true ∧ β 2 = true ∧ β 3 = false) ∨
      (β 0 = true ∧ β 1 = false ∧ β 2 = true ∧ β 3 = false) ∨
      (β 0 = false ∧ β 1 = true ∧ β 2 = false ∧ β 3 = true) := by
  decide

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] hN hBin hX in
/-- On four indices, a property that holds at two and fails at two holds at a pair of them. -/
theorem fin4_cases (φ : Fin 4 → Prop)
    (h : ¬ ((∀ l l', φ l → φ l' → l = l') ∨ ∀ l l', ¬ φ l → ¬ φ l' → l = l')) :
    (φ 0 ∧ φ 1 ∧ ¬ φ 2 ∧ ¬ φ 3) ∨ (¬ φ 0 ∧ ¬ φ 1 ∧ φ 2 ∧ φ 3) ∨ (φ 0 ∧ ¬ φ 1 ∧ ¬ φ 2 ∧ φ 3) ∨
      (¬ φ 0 ∧ φ 1 ∧ φ 2 ∧ ¬ φ 3) ∨ (φ 0 ∧ ¬ φ 1 ∧ φ 2 ∧ ¬ φ 3) ∨ (¬ φ 0 ∧ φ 1 ∧ ¬ φ 2 ∧ φ 3) := by
  have := fin4_cases_bool (fun l => decide (φ l)) (by simpa only [decide_eq_true_iff, decide_eq_false_iff_not] using h)
  simpa only [decide_eq_true_iff, decide_eq_false_iff_not] using this

/-- **The split of a connected bipartition of `N^u`, when the cycles of `N⁻` have size at most `4`, is a cut split or
a cycle split of a cycle of size `4`.** An edge of `N⁻` crosses the bipartition. If its arc is a bridge, the split is
its cut split (`cut_of_isBridge`). Otherwise the edge is on a cycle (`exists_minusCycle`), and the taxa on the side `P`
are those attached at the vertices `b l` of the cycle in `P` (`mem_iff_of_attach`). A side with at most one block is a
cut split (`GS.CycleOrder.mem_splitsOf_treeOfBlobs_of_side`); otherwise the cycle has size `4` and each side two blocks,
`X_0 ∪ X_1` or `X_0 ∪ X_3` or a complement, the cycle splits (eq:s1) and (eq:s2) of the cycle
(`GS.exists_cycleEdge_iff`), since the blocks `X_0` and `X_2` on one side would need `b 1` or `b 3` with them
(`sep`). -/
theorem cut_or_cycle_of_isConnSet (hLevel : N.IsLevelOne)
    (h4 : ∀ h, IsMinusCycle N h → minusCycleSize N h ≤ 4) {Pv : Set (SemidirectedVertex hN hX)}
    (hP : IsConnSet (minusUnderlying hN hBin hX).graph Pv) (hP' : IsConnSet (minusUnderlying hN hBin hX).graph Pvᶜ)
    {s : Split X} {A : Finset X} (hAs : A ∈ s.val) (hA : ∀ x, x ∈ A ↔ (N.semidirected hN hBin hX).leaf x ∈ Pv) :
    s ∈ splitsOf (treeOfBlobs N) ∨
      ∃ h, GS.IsBig N h ∧ ∃ c : N.ParentChoice, ∃ e ∈ N.graph.blobArcs h, GS.CycleEdge N c e s := by
  set S := N.semidirected hN hBin hX
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := GS.nonempty_of_mem_split hAs
  rw [mem_compl] at hx₂
  obtain ⟨c₀⟩ := Nanuq.nonempty_parentChoice hN
  -- an edge of `N⁻` crossing `P`
  obtain ⟨f, hf⟩ : ∃ f, S.graph.Crosses f Pv := by
    by_contra hno
    push Not at hno
    have := S.graph.mem_iff_mem_of_walks (fun e _ => hno e) (GB.walks_leaf hN hBin hX c₀ x₁ x₂)
    exact hx₂ ((hA x₂).2 (this.1 ((hA x₁).1 hx₁)))
  by_cases hb : N.graph.underlying.IsBridge f.1.1
  · exact Or.inl (cut_of_isBridge hN hBin hX hP hP' hf hb hAs hA)
  obtain ⟨h, hC, hfb⟩ := exists_minusCycle hN hBin hX hLevel hb f.1.2.1
  have hh₂ := hC.1
  obtain ⟨m, _, b, P, t, hsize, hO⟩ := GS.exists_cycleOrder hN hBin hLevel hC
  have hm4 : m ≤ 4 := hsize ▸ h4 h hC
  -- the ends of `f` are vertices of the cycle
  have hends : N.graph.blobSetoid h (S.graph.source f).1.1 ∧ N.graph.blobSetoid h (S.graph.target f).1.1 := by
    obtain ⟨hs, ht⟩ := mem_blobArcs_iff.1 hfb
    refine ⟨?_, by rw [target_val]; exact ht⟩
    by_cases hsl : N.graph.source f.1.1 = lsa hN Set.univ Set.univ_nonempty
    · rw [source_val_of_eq hN hBin hX hsl]
      have hl : N.graph.blobSetoid h (lsa hN Set.univ Set.univ_nonempty) := hsl ▸ hs
      exact (mem_blobArcs_iff.1 ((GB.rootTreeArc_mem_blobArcs_iff hN hBin hLevel hX hC).2 hl)).2
    · rw [source_val_of_ne hN hBin hX hsl]
      exact hs
  obtain ⟨u, v, hu, hv, hub, hvb⟩ : ∃ u v, u ∈ Pv ∧ v ∉ Pv ∧ N.graph.blobSetoid h u.1.1 ∧
      N.graph.blobSetoid h v.1.1 := by
    unfold DirectedMultigraph.Crosses at hf
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, h1, h2, hends.1, hends.2⟩
    · exact ⟨_, _, h1, h2, hends.2, hends.1⟩
  -- the taxa of `P` are those attached at the vertices of the cycle in `P`
  set φ : Fin m → Prop := fun l => GB.proj hN hBin hX (b l) ∈ Pv with hφdef
  have hAφ : ∀ {x l}, IsAttachment N h x (b l) → (x ∈ A ↔ φ l) := by
    intro x l hw
    have hxb := leaf_not_sameBlob hN .refl hh₂ x
    rw [hA x]
    exact mem_iff_of_attach hN hBin hLevel hX hC hO hP hP' hu hv hub hvb l
      ((mem_attachSet_of_not_blob hxb).2 ⟨b l, rfl, hw⟩)
  have hA' : ∀ x, x ∈ A ↔ ∃ l, φ l ∧ IsAttachment N h x (b l) := by
    intro x
    obtain ⟨w, hw⟩ := exists_isAttachment hN (leaf_not_sameBlob hN .refl hh₂ x)
    obtain ⟨l, rfl⟩ := (hO.attach w).1 ⟨x, hw⟩
    rw [hO.exists_iff_of_attachment hN hh₂ φ hw]
    exact hAφ hw
  by_cases hsub : (∀ l l', φ l → φ l' → l = l') ∨ ∀ l l', ¬ φ l → ¬ φ l' → l = l'
  · exact Or.inl (hO.mem_splitsOf_treeOfBlobs_of_side hN hBin hLevel hh₂ φ hA' hAs hsub)
  right
  have hm : m = 4 := by
    by_contra hne
    exact hsub (GS.subsingleton_or_of_le_three (by omega) φ)
  subst hm
  have hbig : GS.IsBig N h := ⟨hC, le_of_eq hsize.symm⟩
  obtain ⟨⟨c₁, hd₁⟩, ⟨c₂, hd₂⟩⟩ := exists_choice_last hN hBin hLevel hh₂ hO
  -- a side made of the blocks where `ψ` holds, if `φ` is `ψ` or its negation
  have hside : ∀ (ψ : Fin 4 → Prop) (B : Finset X), (∀ x l, IsAttachment N h x (b l) → (x ∈ B ↔ ψ l)) →
      ((∀ l, φ l ↔ ψ l) ∨ ∀ l, φ l ↔ ¬ ψ l) → B ∈ s.val := by
    intro ψ B hB hφψ
    rw [GS.mem_split_iff hAs]
    have hatt : ∀ x, ∃ l, IsAttachment N h x (b l) := fun x => by
      obtain ⟨w, hw⟩ := exists_isAttachment hN (leaf_not_sameBlob hN .refl hh₂ x)
      obtain ⟨l, rfl⟩ := (hO.attach w).1 ⟨x, hw⟩
      exact ⟨l, hw⟩
    rcases hφψ with hφψ | hφψ
    · left
      ext x
      obtain ⟨l, hl⟩ := hatt x
      rw [hB x l hl, hAφ hl, hφψ]
    · right
      ext x
      obtain ⟨l, hl⟩ := hatt x
      rw [hB x l hl, mem_compl, hAφ hl, hφψ, not_not]
  have hL : ∀ x l, IsAttachment N h x (b l) → (x ∈ GS.lowerSide N h b 1 ↔ l.val ≤ 1) := fun x l hx => by
    rw [GS.mem_lowerSide]
    exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val ≤ 1) hx
  have hU : ∀ x l, IsAttachment N h x (b l) → (x ∈ GS.upperSide N h b 2 ↔ (l.val = 0 ∨ 2 < l.val)) :=
    fun x l hx => by
      rw [GS.mem_upperSide]
      exact hO.exists_iff_of_attachment hN hh₂ (fun l => l.val = 0 ∨ 2 < l.val) hx
  have hcycL : GS.lowerSide N h b 1 ∈ s.val → ∃ c : N.ParentChoice, ∃ e ∈ N.graph.blobArcs h, GS.CycleEdge N c e s :=
    fun hLs => ⟨c₁, (GS.exists_cycleEdge_iff hN hBin hLevel hC (le_refl 4) hO c₁ s).2
      (Or.inl ⟨hd₁, 1, le_refl _, by norm_num, hLs⟩)⟩
  have hcycU : GS.upperSide N h b 2 ∈ s.val → ∃ c : N.ParentChoice, ∃ e ∈ N.graph.blobArcs h, GS.CycleEdge N c e s :=
    fun hUs => ⟨c₂, (GS.exists_cycleEdge_iff hN hBin hLevel hC (le_refl 4) hO c₂ s).2
      (Or.inr ⟨hd₂, 2, le_refl _, by norm_num, hUs⟩)⟩
  refine ⟨h, hbig, ?_⟩
  rcases fin4_cases φ hsub with hc | hc | hc | hc | hc | hc
  · exact hcycL (hside _ _ hL (Or.inl fun l => by fin_cases l <;> simp_all))
  · exact hcycL (hside _ _ hL (Or.inr fun l => by fin_cases l <;> simp_all))
  · exact hcycU (hside _ _ hU (Or.inl fun l => by fin_cases l <;> simp_all))
  · exact hcycU (hside _ _ hU (Or.inr fun l => by fin_cases l <;> simp_all))
  · exfalso
    rcases sep hN hBin hLevel hX hC (by norm_num) hO hP hc.1 (l := 2) (by simp [Fin.ext_iff]) hc.2.2.1 with h' | h'
    · exact hc.2.1 h'
    · exact hc.2.2.2 h'
  · exfalso
    rcases sep hN hBin hLevel hX hC (by norm_num) hO hP' hc.1 (l := 2) (by simp [Fin.ext_iff]) hc.2.2.1 with h' | h'
    · exact h' hc.2.1
    · exact h' hc.2.2.2

end Classify

end Nanuq.GT
