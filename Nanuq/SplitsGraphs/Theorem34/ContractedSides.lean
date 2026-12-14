module

public import Nanuq.SplitsGraphs.DartGraph
public import Nanuq.SplitsGraphs.Theorem34.Classes

/-!
# Theorem 34: the sides of the edges of `N_c^u`

The facts on `N_c^u` (`Nanuq.contractedUnderlying`, `Nanuq.DG.CG`) used to match it with the frontier of a
frontier-minimal splits graph for `𝒮(N⁻)` in the proof of Theorem 34 (lines 1577-1613): "the tree of blobs of `N⁻` and
the tree of blobs of `G` are isomorphic, so we identify them".

* `Nanuq.T34.farSide`: the taxa beyond an edge `uv` from `u`, those whose leaves `v` reaches without the edge.
* `Nanuq.T34.exists_isCutSplit_farSide`: **the far side of a bridge of `N_c^u` is a side of a cut split**: the bridge
  is the chain of an arc of `N_c⁻` that is a bridge of `N`, and its far side is the cluster of the arc or its
  complement.
* `Nanuq.T34.farSide_eq_cycleBlock`: **the far side of the edge leaving a cycle of size `m ≥ 4` at its attachment
  `b i` is the block `X_i`**.
* `Nanuq.T34.ncard_neighborSet_CG`, `Nanuq.T34.disjoint_farSide`, `Nanuq.T34.exists_mem_farSide`,
  `Nanuq.T34.notMem_farSide_leaf`: a vertex has three neighbours, or one at a taxon; the far sides of the edges at a
  vertex off the cycles are disjoint, and hold the taxa not at the vertex.
* `Nanuq.T34.exists_isBridge_sep_of_not_reachable`, `Nanuq.T34.exists_exit`, `Nanuq.T34.eq_of_reachable_far`: on a
  connected graph, two vertices in different blobs are separated by a bridge; the far side of a bridge `ab` from a
  vertex `w` lies beyond a bridge leaving the blob of `w`; two bridges leaving one blob have disjoint far sides.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.T34

section Graph

variable {U : Type*} {H : SimpleGraph U}

/-- Without the edge `ab`, every vertex of a connected graph is joined to `a` or to `b`. -/
theorem reachable_or_deleteEdges (hH : H.Connected) (a b w : U) :
    (H.deleteEdges {s(a, b)}).Reachable a w ∨ (H.deleteEdges {s(a, b)}).Reachable b w := by
  obtain ⟨q⟩ := hH.preconnected a w
  suffices ∀ x (p : H.Walk x w), ((H.deleteEdges {s(a, b)}).Reachable a x ∨
      (H.deleteEdges {s(a, b)}).Reachable b x) →
      (H.deleteEdges {s(a, b)}).Reachable a w ∨ (H.deleteEdges {s(a, b)}).Reachable b w from
    this a q (Or.inl .rfl)
  intro x p
  clear q
  induction p with
  | nil => exact id
  | @cons x y z hxy p ih =>
    intro hx
    apply ih
    by_cases he : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have hadj : (H.deleteEdges {s(a, b)}).Adj x y := SimpleGraph.deleteEdges_adj.2 ⟨hxy, he⟩
      exact hx.imp (fun h => h.trans hadj.reachable) (fun h => h.trans hadj.reachable)

/-- No vertex is joined to both ends of a bridge without it. -/
theorem not_reachable_and_reachable {a b w : U} (hb : H.IsBridge s(a, b))
    (ha : (H.deleteEdges {s(a, b)}).Reachable a w) (hb' : (H.deleteEdges {s(a, b)}).Reachable b w) : False :=
  SimpleGraph.isBridge_iff.1 hb (ha.trans hb'.symm)

/-- The graph of the edges that are not bridges. -/
abbrev blobGraph (H : SimpleGraph U) : SimpleGraph U := H.deleteEdges {e | H.IsBridge e}

/-- A walk avoiding the bridges avoids each bridge. -/
theorem reachable_deleteEdges_of_blob {a b u w : U} (hb : H.IsBridge s(a, b)) (h : (blobGraph H).Reachable u w) :
    (H.deleteEdges {s(a, b)}).Reachable u w := by
  refine h.mono fun x y hxy => ?_
  rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
  refine ⟨hxy.1, fun he => hxy.2 ?_⟩
  rw [Set.mem_singleton_iff] at he
  rw [Set.mem_ofPred_eq, he]
  exact hb

/-- On a path to `w` from a vertex not joined to `w` off the bridges, the first bridge splits the path. -/
private theorem exists_isBridge_sep_aux {x w : U} (q : H.Walk x w) (hq : q.IsPath)
    (hr : ¬ (blobGraph H).Reachable x w) :
    ∃ a b, H.Adj a b ∧ H.IsBridge s(a, b) ∧ (H.deleteEdges {s(a, b)}).Reachable x a ∧
      (H.deleteEdges {s(a, b)}).Reachable b w := by
  induction q with
  | nil => exact absurd .rfl hr
  | @cons x y z hxy q ih =>
    have hqp : q.IsPath := hq.of_cons
    have hnot : s(x, y) ∉ q.edges := fun hm =>
      ((SimpleGraph.Walk.cons_isPath_iff hxy q).1 hq).2 (q.fst_mem_support_of_mem_edges hm)
    by_cases hbr : H.IsBridge s(x, y)
    · exact ⟨x, y, hxy, hbr, .rfl, ⟨q.toDeleteEdges _ fun e he hm => hnot (Set.mem_singleton_iff.1 hm ▸ he)⟩⟩
    · have hadj : (blobGraph H).Adj x y := SimpleGraph.deleteEdges_adj.2 ⟨hxy, hbr⟩
      obtain ⟨a, b, hab, hb, h₁, h₂⟩ := ih hqp fun h' => hr (hadj.reachable.trans h')
      refine ⟨a, b, hab, hb, (SimpleGraph.Adj.reachable ?_).trans h₁, h₂⟩
      refine SimpleGraph.deleteEdges_adj.2 ⟨hxy, fun he => hbr ?_⟩
      rw [Set.mem_singleton_iff] at he
      rw [he]
      exact hb

/-- **Two vertices not joined off the bridges are separated by a bridge**: on a path between them, the first bridge
splits the path into a part before it and a part after it. -/
theorem exists_isBridge_sep_of_not_reachable (hH : H.Connected) {u w : U}
    (h : ¬ (blobGraph H).Reachable u w) :
    ∃ a b, H.Adj a b ∧ H.IsBridge s(a, b) ∧ (H.deleteEdges {s(a, b)}).Reachable u a ∧
      (H.deleteEdges {s(a, b)}).Reachable b w := by
  obtain ⟨p⟩ := hH.preconnected u w
  exact exists_isBridge_sep_aux p.bypass p.bypass_isPath h

/-- A walk to `a` from the blob of `w` leaves it for good at some edge `cv`, from a vertex `c` of the blob, the rest of
the walk avoiding the blob; or it never meets the blob. -/
private theorem exists_exit_aux (w : U) {y a : U} (q : H.Walk y a)
    (ha : ¬ (blobGraph H).Reachable w a) :
    (∀ x ∈ q.support, ¬ (blobGraph H).Reachable w x) ∨
      ∃ c v, (blobGraph H).Reachable w c ∧ H.Adj c v ∧ ¬ (blobGraph H).Reachable w v ∧
        ∃ r : H.Walk v a, ∀ x ∈ r.support, ¬ (blobGraph H).Reachable w x := by
  induction q with
  | nil =>
    refine Or.inl fun x hx => ?_
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    rw [hx]
    exact ha
  | @cons y y' z hyy' q ih =>
    rcases ih ha with ih | ih
    · by_cases hy : (blobGraph H).Reachable w y
      · exact Or.inr ⟨y, y', hy, hyy', ih y' q.start_mem_support, q, ih⟩
      · refine Or.inl fun x hx => ?_
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hy
        · exact ih x hx
    · exact Or.inr ih

/-- **The first bridge out of the blob of `w` towards a bridge `ab`**: when `w` is on the side of `b`, a bridge `cv`
leaving the blob of `w`, with `c` in it, has the side of `a` on its far side. On a walk from `w` to `a`, take the last
vertex `c` in the blob of `w`; the rest of the walk joins its successor `v` to `a` off the blob, and the side of `a`
avoids the blob. -/
theorem exists_exit {a b w : U} (hab : H.IsBridge s(a, b)) (hH : H.Connected)
    (hw : (H.deleteEdges {s(a, b)}).Reachable b w) :
    ∃ c v, (blobGraph H).Reachable w c ∧ H.Adj c v ∧ H.IsBridge s(c, v) ∧
      ∀ z, (H.deleteEdges {s(a, b)}).Reachable a z → (H.deleteEdges {s(c, v)}).Reachable v z := by
  -- the blob of `w` is on the side of `b`
  have hside : ∀ x, (blobGraph H).Reachable w x → ¬ (H.deleteEdges {s(a, b)}).Reachable a x := fun x hx ha =>
    not_reachable_and_reachable hab ha (hw.trans (reachable_deleteEdges_of_blob hab hx))
  obtain ⟨p⟩ := hH.preconnected w a
  rcases exists_exit_aux w p (fun h' => hside a h' .rfl) with hp | ⟨c, v, hc, hcv, hv, r, hr⟩
  · exact absurd .rfl (hp w p.start_mem_support)
  have hbr : H.IsBridge s(c, v) := by
    by_contra hnb
    exact hv (hc.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨hcv, hnb⟩)))
  refine ⟨c, v, hc, hcv, hbr, fun z hz => ?_⟩
  have hcr : c ∉ r.support := fun hm => hr c hm hc
  have h₁ : (H.deleteEdges {s(c, v)}).Reachable v a := ⟨r.toDeleteEdges _ fun e he hm => by
    rw [Set.mem_singleton_iff] at hm
    subst hm
    exact hcr (r.fst_mem_support_of_mem_edges he)⟩
  obtain ⟨q⟩ := hz
  have hcq : c ∉ (q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).support := by
    intro hm
    rw [SimpleGraph.Walk.support_map] at hm
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hm
    exact hside c' hc ⟨q.takeUntil c' hc'⟩
  refine h₁.trans ⟨(q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).toDeleteEdges _ fun e he hm => ?_⟩
  rw [Set.mem_singleton_iff] at hm
  subst hm
  exact hcq ((q.map _).fst_mem_support_of_mem_edges he)

/-- **Two bridges leaving one blob have no common vertex on their far sides**: a vertex `z` on the far side of the
bridge `cv` and on the far side of the bridge `c'v'`, with `c` and `c'` in one blob, gives a walk from `v` to `v'`
avoiding `c'`, and so a walk from `v'` back to `c'` without `c'v'`. -/
theorem eq_of_reachable_far {c v c' v' z : U} (hcv : H.Adj c v) (hb : H.IsBridge s(c, v))
    (hb' : H.IsBridge s(c', v')) (hcc : (blobGraph H).Reachable c c')
    (hz : (H.deleteEdges {s(c, v)}).Reachable v z) (hz' : (H.deleteEdges {s(c', v')}).Reachable v' z) :
    s(c, v) = s(c', v') := by
  by_contra hne
  -- the far side of `cv` avoids `c'`
  have hc' : ¬ (H.deleteEdges {s(c, v)}).Reachable v c' := fun h =>
    SimpleGraph.isBridge_iff.1 hb (h.trans (reachable_deleteEdges_of_blob hb hcc).symm).symm
  obtain ⟨p⟩ := hz
  have hcp : c' ∉ (p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).support := by
    intro hm
    rw [SimpleGraph.Walk.support_map] at hm
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hm
    exact hc' ⟨p.takeUntil c₀ hc₀⟩
  have hvz : (H.deleteEdges {s(c', v')}).Reachable v z :=
    ⟨(p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).toDeleteEdges _ fun e he hm => by
      rw [Set.mem_singleton_iff] at hm
      subst hm
      exact hcp ((p.map _).fst_mem_support_of_mem_edges he)⟩
  have hcv' : (H.deleteEdges {s(c', v')}).Adj c v := SimpleGraph.deleteEdges_adj.2 ⟨hcv, hne⟩
  exact SimpleGraph.isBridge_iff.1 hb' ((reachable_deleteEdges_of_blob hb' hcc).symm.trans
    (hcv'.reachable.trans (hvz.trans hz'.symm)))

/-- **Every other vertex is beyond some edge at `u`**: the first edge of a path from `u`. -/
theorem exists_adj_reachable (hH : H.Connected) {u w : U} (hw : w ≠ u) :
    ∃ v, H.Adj u v ∧ (H.deleteEdges {s(u, v)}).Reachable v w := by
  obtain ⟨p⟩ := hH.preconnected u w
  have hp := p.bypass_isPath
  cases h : p.bypass with
  | nil => exact absurd rfl hw
  | @cons _ v _ huv q =>
    rw [h] at hp
    have hnot : s(u, v) ∉ q.edges := fun hm =>
      ((SimpleGraph.Walk.cons_isPath_iff huv q).1 hp).2 (q.fst_mem_support_of_mem_edges hm)
    exact ⟨v, huv, ⟨q.toDeleteEdges _ fun e he hm => hnot (Set.mem_singleton_iff.1 hm ▸ he)⟩⟩

/-- **An edge at a vertex with one neighbour is a bridge.** -/
theorem isBridge_of_ncard_eq_one {u v : U} (huv : H.Adj u v) (h1 : (H.neighborSet u).ncard = 1) :
    H.IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h1
  have hva : v = a := by
    have : v ∈ H.neighborSet u := huv
    rwa [ha] at this
  cases p with
  | nil => exact huv.ne rfl
  | @cons _ w _ hadj q =>
    rw [SimpleGraph.deleteEdges_adj] at hadj
    have : w ∈ H.neighborSet u := hadj.1
    rw [ha, Set.mem_singleton_iff, ← hva] at this
    exact hadj.2 (by rw [this]; rfl)

end Graph

/-! ### The far side of an edge of `N_c^u` -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The taxa beyond the edge `uv` from `u`: those whose leaves `v` reaches without the edge. -/
def farSide {U : Type*} (H : SimpleGraph U) (ℓ : X → U) (u v : U) : Finset X :=
  univ.filter fun x => (H.deleteEdges {s(u, v)}).Reachable v (ℓ x)

omit [DecidableEq X] in
/-- A taxon is beyond the edge `uv` from `u` when `v` reaches its leaf without the edge. -/
theorem mem_farSide {U : Type*} {H : SimpleGraph U} {ℓ : X → U} {u v : U} {x : X} :
    x ∈ farSide H ℓ u v ↔ (H.deleteEdges {s(u, v)}).Reachable v (ℓ x) := by
  simp [farSide]

/-! ### `N_c^u` -/

section Network

open Allman2023 (nodeDegree suppressDegreeTwo)
open Quartet

variable {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)

omit [DecidableEq X] in
include hN hBin hLevel in
/-- `N_c^u` is connected: deleting some of its edges leaves a tree. -/
theorem connected_CG (hX : 2 ≤ Fintype.card X) : (DG.CG N).Connected := by
  obtain ⟨R, -, hT, -⟩ := (isLevelOneNetwork_contractedUnderlying hN hBin hLevel hX).level
  exact hT.1.mono (SimpleGraph.deleteEdges_le _)

omit [DecidableEq X] in
include hN hBin hLevel in
/-- The edges of `N_c^u` that are not bridges are those of `chainGraph`. -/
theorem blobGraph_CG (hX : 2 ≤ Fintype.card X) : blobGraph (DG.CG N) = DG.CB N :=
  DG.deleteBridges_eq hN hBin hLevel (Fintype.one_lt_card_iff_nontrivial.1 (by omega))

omit [DecidableEq X] in
include hN hBin hLevel in
/-- An edge of `N_c^u` is a bridge exactly when it is not an edge of `chainGraph`. -/
theorem isBridge_iff_not_chainAdj (hX : 2 ≤ Fintype.card X) {u v : DG.CV N} (huv : (DG.CG N).Adj u v) :
    (DG.CG N).IsBridge s(u, v) ↔ ¬ (DG.CB N).Adj u v := by
  rw [← blobGraph_CG hN hBin hLevel hX, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq]
  tauto

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **The side of the edge of a dart whose arc is a bridge**: the vertices that the end of its chain reaches without
the edge are those in a set crossed by the arc only, and holding its head. A walk of the suppressed graph without the
edge crosses no such set: a chain crossing it is the chain of the dart, or the chain of the dart read backwards
(`Nanuq.LO.bridge_cases`). -/
theorem reachable_iff_mem_of_dart (hX : 2 ≤ Fintype.card X) {d : TildeE N univ × Bool} {u v : DG.CV N}
    (h₁ : LO.tl (tildeGraph N univ) d = u.1) (h₂ : LO.chainEnd (tildeGraph N univ) d = v.1)
    {S : Set (TildeV N univ)} (hS : ∀ f, (tildeGraph N univ).Crosses f S ↔ f = d.1)
    (hhd : LO.hd (tildeGraph N univ) d ∈ S) (w : DG.CV N) :
    ((DG.CG N).deleteEdges {s(u, v)}).Reachable v w ↔ w.1 ∈ S := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hloop := LO.source_ne_target_tilde (N := N) hN
  have hnb := LO.nbAt_tilde hN hBin hLevel hX'
  have hbig := DG.hbig_tilde hN hBin hLevel hX'
  have hd : nodeDegree (tildeGraph N univ) (LO.tl (tildeGraph N univ) d) ≠ 2 := h₁ ▸ u.2
  have htS : u.1 ∉ S := fun h =>
    (LO.crosses_iff_dart.1 ((hS d.1).2 rfl)) (iff_of_true (h₁ ▸ h) hhd)
  have key : ∀ x y, ((DG.CG N).deleteEdges {s(u, v)}).Adj x y →
      (x ∈ {w : DG.CV N | w.1 ∈ S} ↔ y ∈ {w : DG.CV N | w.1 ∈ S}) := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    obtain ⟨hadj, hne⟩ := hxy
    obtain ⟨d₀, h₃, h₄⟩ := LO.exists_dart_of_adj hloop hnb hbig hadj
    by_contra hx
    have h₀ : nodeDegree (tildeGraph N univ) (LO.tl (tildeGraph N univ) d₀) ≠ 2 := h₃ ▸ x.2
    apply hne
    rw [Set.mem_singleton_iff]
    rcases LO.bridge_cases hd h₀ hS (by rw [h₃, h₄]; exact hx) with rfl | ⟨h₅, h₆⟩
    · rw [show x = u from Subtype.ext (h₃.symm.trans h₁), show y = v from Subtype.ext (h₄.symm.trans h₂)]
    · rw [show x = v from Subtype.ext (h₃.symm.trans (h₆.symm.trans h₂)),
        show y = u from Subtype.ext (h₄.symm.trans (h₅.trans h₁)), Sym2.eq_swap]
  have hcS : v.1 ∈ S := h₂ ▸ LO.hd_it_mem hd hS hhd le_rfl
  constructor
  · intro h
    exact (LO.mem_iff_of_reachable key h).1 hcS
  · intro hw
    rcases reachable_or_deleteEdges (connected_CG hN hBin hLevel hX) u v w with h | h
    · exact absurd ((LO.mem_iff_of_reachable key h).2 hw) htS
    · exact h

include hN hBin hLevel in
/-- **The far side of a bridge of `N_c^u` is a side of a cut split.** The bridge is the chain of a dart whose arc is a
bridge of `N_c⁻`, so of `N` (`Nanuq.LO.isBridge_tilde_iff`); the descendants of its target are crossed by it only
(`isBridge_crosses_iff`), and the far side of the edge is the cluster of the arc or its complement
(`reachable_iff_mem_of_dart`). The cluster has a taxon, and misses one, since otherwise the target of the arc, below
`LSA(X)`, would be a stable ancestor of the taxa (`Nanuq.CC.isStableAncestor_of_isBridge`). -/
theorem exists_isCutSplit_farSide (hX : 2 ≤ Fintype.card X) {u v : DG.CV N} (huv : (DG.CG N).Adj u v)
    (hnb : ¬ (DG.CB N).Adj u v) :
    ∃ s, IsCutSplit N s ∧ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v ∈ s.val := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hloop := LO.source_ne_target_tilde (N := N) hN
  have hnb' := LO.nbAt_tilde hN hBin hLevel hX'
  have hbig := DG.hbig_tilde hN hBin hLevel hX'
  obtain ⟨d, h₁, h₂⟩ := LO.exists_dart_of_adj hloop hnb' hbig huv
  have hd : nodeDegree (tildeGraph N univ) (LO.tl (tildeGraph N univ) d) ≠ 2 := h₁ ▸ u.2
  -- the arc of `d` is a bridge
  have hdb : (tildeGraph N univ).underlying.IsBridge d.1 := by
    by_contra hn
    exact hnb ((LO.chainGraph_adj_iff hloop hnb' hbig).2 ⟨d, h₁, h₂, hn⟩)
  have heb : N.graph.underlying.IsBridge d.1.1 := (LO.isBridge_tilde_iff hN hBin hLevel hX' d.1).1 hdb
  -- the descendants of its target, crossed by it only
  set D : Set V := {w | N.graph.Reaches (N.graph.target d.1.1) w} with hDdef
  have hD : ∀ f, N.graph.Crosses f D ↔ f = d.1.1 := isBridge_crosses_iff hN heb
  have hDc : ∀ f ∈ contractedArcs N univ, ¬ N.graph.Crosses f D := fun f hf hcr =>
    d.1.2.2 ((hD f).1 hcr ▸ hf)
  have hT : ∀ f, (tildeGraph N univ).Crosses f (tildeSide N univ D) ↔ f = d.1 := fun f => by
    rw [crosses_tildeSide hDc, hD]
    exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  -- the cluster of the arc
  set A : Finset X := univ.filter fun x => N.graph.Reaches (N.graph.target d.1.1) (N.leaf x) with hAdef
  have hA : ∀ x, ((contractedUnderlying hN hX).leaf x).1 ∈ tildeSide N univ D ↔ x ∈ A := fun x => by
    rw [hAdef, mem_filter]
    exact (toV_mem_tildeSide hDc (isKept_leaf' hN (by rw [card_univ]; omega) (mem_univ x))).trans
      (and_iff_right (mem_univ x)).symm
  have hside : farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v = A ∨
      farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v = Aᶜ := by
    by_cases hhd : LO.hd (tildeGraph N univ) d ∈ tildeSide N univ D
    · left
      ext x
      rw [mem_farSide, reachable_iff_mem_of_dart hN hBin hLevel hX h₁ h₂ hT hhd]
      exact hA x
    · right
      have hT' : ∀ f, (tildeGraph N univ).Crosses f (tildeSide N univ D)ᶜ ↔ f = d.1 := fun f =>
        ((tildeGraph N univ).crosses_compl f _).trans (hT f)
      ext x
      rw [mem_farSide, reachable_iff_mem_of_dart hN hBin hLevel hX h₁ h₂ hT' hhd, mem_compl, ← hA x]
      rfl
  -- the cluster has a taxon and misses one
  have hne : A.Nonempty := by
    obtain ⟨x, hx⟩ := exists_reaches_leaf hN (N.graph.target d.1.1)
    exact ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have hcne : Aᶜ.Nonempty := by
    by_contra hall
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hall
    have hst := CC.isStableAncestor_of_isBridge hN heb fun x =>
      (mem_filter.1 (show x ∈ A from hall ▸ mem_univ x)).2
    have h₁ : N.graph.Reaches (N.graph.target d.1.1) (lsa hN Set.univ Set.univ_nonempty) :=
      (lsa_spec hN Set.univ Set.univ_nonempty).2 _ hst
    have h₂ := LO.reaches_of_isKept hN hBin hX' (isKept_source d.1.2.1)
    exact hN.acyclic _ (Relation.TransGen.head' ⟨d.1.1, rfl, rfl⟩ (h₁.trans h₂))
  refine ⟨T34.mkSplit A hne hcne, (isCutSplit_iff hN hBin hLevel _).2
    (GS.mem_splitsOf_iff.2 ⟨A, T34.mem_mkSplit _ _, ?_⟩), ?_⟩
  · simp only [treeOfBlobs, mem_filter, mem_univ, true_and]
    refine ⟨hne, hcne, d.1.1, D, hD, ?_⟩
    ext x
    simp [hAdef, hDdef]
  · rcases hside with h | h <;> rw [h]
    · exact T34.mem_mkSplit _ _
    · exact T34.compl_mem_mkSplit _ _

/-! ### The vertices of `N_c^u` -/

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **A vertex of `N_c^u` has three neighbours, or one at a taxon.** -/
theorem ncard_neighborSet_CG (hX : 2 ≤ Fintype.card X) (u : DG.CV N) :
    (((DG.CG N).neighborSet u).ncard = 3 ∧ ∀ x, (contractedUnderlying hN hX).leaf x ≠ u) ∨
      (((DG.CG N).neighborSet u).ncard = 1 ∧ ∃ x, (contractedUnderlying hN hX).leaf x = u) := by
  have hP := (isLevelOneNetwork_contractedUnderlying hN hBin hLevel hX).phylogenetic
  have hdeg := hP.degree u
  have hleaf := hP.leaves u
  rw [External.Gambette2012.degree_eq_ncard] at hdeg hleaf
  change ((DG.CG N).neighborSet u).ncard = 3 ∨ ((DG.CG N).neighborSet u).ncard = 1 at hdeg
  change ((DG.CG N).neighborSet u).ncard = 1 ↔ _ at hleaf
  rcases hdeg with h | h
  · exact Or.inl ⟨h, fun x hx => by have := hleaf.2 ⟨x, hx⟩; omega⟩
  · exact Or.inr ⟨h, hleaf.1 h⟩

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **The far sides of two edges at a vertex off the cycles are disjoint**: the two edges are bridges
(`eq_of_reachable_far`). -/
theorem disjoint_farSide (hX : 2 ≤ Fintype.card X) {u v v' : DG.CV N} (hu : ∀ w, ¬ (DG.CB N).Adj u w)
    (hv : (DG.CG N).Adj u v) (hv' : (DG.CG N).Adj u v') (hne : v ≠ v') :
    Disjoint (farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v)
      (farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v') := by
  refine disjoint_left.2 fun x hx hx' => ?_
  have he := eq_of_reachable_far hv ((isBridge_iff_not_chainAdj hN hBin hLevel hX hv).2 (hu v))
    ((isBridge_iff_not_chainAdj hN hBin hLevel hX hv').2 (hu v')) .rfl (mem_farSide.1 hx) (mem_farSide.1 hx')
  rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨-, h⟩
  · exact hne h
  · exact hv.ne h.symm

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **A taxon not at a vertex is beyond one of its edges** (`exists_adj_reachable`). -/
theorem exists_mem_farSide (hX : 2 ≤ Fintype.card X) {u : DG.CV N} {x : X}
    (hx : (contractedUnderlying hN hX).leaf x ≠ u) :
    ∃ v, (DG.CG N).Adj u v ∧ x ∈ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v := by
  obtain ⟨v, huv, hr⟩ := exists_adj_reachable (connected_CG hN hBin hLevel hX) hx
  exact ⟨v, huv, mem_farSide.2 hr⟩

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **The taxon at a leaf is not beyond its edge**: an edge at a vertex with one neighbour is a bridge. -/
theorem notMem_farSide_leaf (hX : 2 ≤ Fintype.card X) {x : X} {v : DG.CV N}
    (hv : (DG.CG N).Adj ((contractedUnderlying hN hX).leaf x) v) :
    x ∉ farSide (DG.CG N) (contractedUnderlying hN hX).leaf ((contractedUnderlying hN hX).leaf x) v := by
  intro hx
  have h1 : ((DG.CG N).neighborSet ((contractedUnderlying hN hX).leaf x)).ncard = 1 := by
    rcases ncard_neighborSet_CG hN hBin hLevel hX ((contractedUnderlying hN hX).leaf x) with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd rfl (h x)
    · exact h
  exact isBridge_of_ncard_eq_one hv h1 (mem_farSide.1 hx).symm

/-! ### The attachments of a cycle -/

section Cycle

variable {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m)
  {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t)

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- The neighbours of an attachment off bridges, the next attachment and the previous one, are distinct. -/
private theorem exists_two_chainAdj (i : Fin m) {u : DG.CV N} (hu : u.1.1 = Quot.mk _ (b i)) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ (DG.CB N).Adj u w₁ ∧ (DG.CB N).Adj u w₂ := by
  obtain ⟨w₁, hw₁⟩ := DG.exists_vertex hN hBin hLevel hC hm h4 hO (i + 1)
  obtain ⟨w₂, hw₂⟩ := DG.exists_vertex hN hBin hLevel hC hm h4 hO (i - 1)
  have hu' : u.1.1 = Quot.mk _ (b (i - 1 + 1)) := by rw [sub_add_cancel]; exact hu
  refine ⟨w₁, w₂, fun he => DG.fin_ne_of_three_le (i := i + 1) (j := i - 1) (by omega)
    (Or.inr (Or.inr (Or.inr (by abel)))) (DG.index_eq hN hBin hLevel hC hm h4 hO hw₁ (he ▸ hw₂)),
    DG.chainAdj_succ hN hBin hLevel hC hm h4 hO i hu hw₁,
    (DG.chainAdj_succ hN hBin hLevel hC hm h4 hO (i - 1) hw₂ hu').symm⟩

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **An attachment of a cycle has three neighbours in `N_c^u`**: two off bridges, and no attachment is a leaf. -/
theorem ncard_neighborSet_attachment (hX : 2 ≤ Fintype.card X) (i : Fin m) {u : DG.CV N}
    (hu : u.1.1 = Quot.mk _ (b i)) : ((DG.CG N).neighborSet u).ncard = 3 := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨w₁, w₂, h12, h₁, h₂⟩ := exists_two_chainAdj hN hBin hLevel hC hm h4 hO i hu
  have hle := LO.chainGraph_le (LO.source_ne_target_tilde (N := N) hN) (LO.nbAt_tilde hN hBin hLevel hX')
    (DG.hbig_tilde hN hBin hLevel hX')
  have hsub : ({w₁, w₂} : Set (DG.CV N)) ⊆ (DG.CG N).neighborSet u := by
    rintro x (rfl | rfl)
    · exact hle h₁
    · exact hle h₂
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair h12] at h2
  rcases ncard_neighborSet_CG hN hBin hLevel hX u with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **An attachment of a cycle has one neighbour off it**: its two neighbours off bridges are two of its three
neighbours. -/
theorem eq_of_not_chainAdj (hX : 2 ≤ Fintype.card X) (i : Fin m) {u v v' : DG.CV N}
    (hu : u.1.1 = Quot.mk _ (b i)) (hv : (DG.CG N).Adj u v) (hvb : ¬ (DG.CB N).Adj u v)
    (hv' : (DG.CG N).Adj u v') (hvb' : ¬ (DG.CB N).Adj u v') : v = v' := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨w₁, w₂, h12, h₁, h₂⟩ := exists_two_chainAdj hN hBin hLevel hC hm h4 hO i hu
  have hle := LO.chainGraph_le (LO.source_ne_target_tilde (N := N) hN) (LO.nbAt_tilde hN hBin hLevel hX')
    (DG.hbig_tilde hN hBin hLevel hX')
  by_contra hne
  have hsub : ({w₁, w₂, v, v'} : Set (DG.CV N)) ⊆ (DG.CG N).neighborSet u := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact hle h₁
    · exact hle h₂
    · exact hv
    · exact hv'
  have hcard : ({w₁, w₂, v, v'} : Set (DG.CV N)).ncard = 4 := by
    have h1v : w₁ ≠ v := fun he => hvb (he ▸ h₁)
    have h1v' : w₁ ≠ v' := fun he => hvb' (he ▸ h₁)
    have h2v : w₂ ≠ v := fun he => hvb (he ▸ h₂)
    have h2v' : w₂ ≠ v' := fun he => hvb' (he ▸ h₂)
    rw [Set.ncard_insert_of_notMem (by simp [h12, h1v, h1v']), Set.ncard_insert_of_notMem (by simp [h2v, h2v']),
      Set.ncard_pair hne]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hcard, ncard_neighborSet_attachment hN hBin hLevel hC hm h4 hO hX i hu] at this
  omega

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **An attachment of a cycle has a neighbour off it**: it has three neighbours, two of them off bridges
(`Nanuq.DG.ncard_neighborSet_cb_le`). -/
theorem exists_pendant (hX : 2 ≤ Fintype.card X) (i : Fin m) {u : DG.CV N} (hu : u.1.1 = Quot.mk _ (b i)) :
    ∃ v, (DG.CG N).Adj u v ∧ ¬ (DG.CB N).Adj u v := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  by_contra hall
  push Not at hall
  have hsub : (DG.CG N).neighborSet u ⊆ (DG.CB N).neighborSet u := fun v hv => hall v hv
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [ncard_neighborSet_attachment hN hBin hLevel hC hm h4 hO hX i hu] at this
  have := DG.ncard_neighborSet_cb_le hN hBin hLevel hX' u
  omega

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **The taxa attached at `b i` are beyond the edge of `N_c^u` leaving the cycle there.** A taxon `x` attached at
`b i` is joined to it by a bridge `k` of `N`, the only arc crossing the vertices that `x` reaches off the cycle
(`IsAttachment`); `k` is an arc of `N_c⁻` (`Nanuq.Quartet.IsAttachment.exists_arc_mem_wedgeArcs`, the arc off the
cycle at `b i` being unique, `Nanuq.GS.eq_of_notMem_blobArcs`), the edge of its chain from `b i` is the edge leaving
the cycle, and `x` is on its far side (`reachable_iff_mem_of_dart`). -/
theorem subset_farSide (hX : 2 ≤ Fintype.card X) (i : Fin m) {u v : DG.CV N} (hu : u.1.1 = Quot.mk _ (b i))
    (huv : (DG.CG N).Adj u v) (hnb : ¬ (DG.CB N).Adj u v) :
    cycleBlock N h (b i) ⊆ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hloop := LO.source_ne_target_tilde (N := N) hN
  have hnb' := LO.nbAt_tilde hN hBin hLevel hX'
  have hbig := DG.hbig_tilde hN hBin hLevel hX'
  have hh₂ := hC.1
  intro x hx
  have hxa : IsAttachment N h x (b i) := (mem_filter.1 hx).2
  obtain ⟨-, k, hk, hS, hcase⟩ := hxa
  -- `k` is an arc of `N_c⁻`
  obtain ⟨k', hk'w, hk'b, hk'at⟩ := Quartet.IsAttachment.exists_arc_mem_wedgeArcs hN hBin hLevel hh₂
    ((isQuartetCycle_iff hN hBin hLevel hh₂).1 hC) (mem_univ x) (mem_filter.1 hx).2
  have hkat : N.graph.source k = b i ∨ N.graph.target k = b i := by
    rcases hcase with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact Or.inl h₁
    · exact Or.inr h₁
  have hkk : k = k' := GS.eq_of_notMem_blobArcs hN hBin hLevel hh₂ (DG.blob_b hO i) hkat hk'at
    (fun hm => hm.1 hk) (fun hm => hm.1 hk'b)
  subst hkk
  have hkt : k ∈ trekArcs N univ := by
    rw [trekArcs_eq_wedgeArcs hN]
    exact hk'w
  have hkc : k ∉ contractedArcs N univ := fun ⟨_, _, _, hf⟩ => hf.1 hk
  set kt : TildeE N univ := ⟨k, hkt, hkc⟩
  set T : Set V := {w | BlockWalk N h (N.leaf x) w}
  have hTc : ∀ f ∈ contractedArcs N univ, ¬ N.graph.Crosses f T := fun f hf hcr => hkc ((hS f).1 hcr ▸ hf)
  have hT : ∀ f, (tildeGraph N univ).Crosses f (tildeSide N univ T) ↔ f = kt := fun f => by
    rw [crosses_tildeSide hTc, hS]
    exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  have hktb : (tildeGraph N univ).underlying.IsBridge kt := (LO.isBridge_tilde_iff hN hBin hLevel hX' kt).2 hk
  -- the dart of `k` leaving `b i`
  have cont : ∀ d₀ : TildeE N univ × Bool, d₀.1 = kt → LO.tl (tildeGraph N univ) d₀ = u.1 →
      LO.hd (tildeGraph N univ) d₀ ∈ tildeSide N univ T →
      x ∈ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v := by
    intro d₀ hd₀k htl hhd
    have hd₀ : nodeDegree (tildeGraph N univ) (LO.tl (tildeGraph N univ) d₀) ≠ 2 := htl ▸ u.2
    have hu₀ : (⟨LO.tl (tildeGraph N univ) d₀, hd₀⟩ : DG.CV N) = u := Subtype.ext htl
    set v₀ : DG.CV N := ⟨LO.chainEnd (tildeGraph N univ) d₀, LO.chainEnd_ne_two hd₀⟩
    have hadj : (DG.CG N).Adj u v₀ := by
      have := LO.adj_of_dart hloop hnb' hbig hd₀
      rwa [hu₀] at this
    have hbr : (DG.CG N).IsBridge s(u, v₀) := by
      have := LO.isBridge_of_isBridge hloop hnb' hbig hd₀ (hd₀k ▸ hktb)
      rwa [hu₀] at this
    have hv₀ : v₀ = v := eq_of_not_chainAdj hN hBin hLevel hC hm h4 hO hX i hu hadj
      ((isBridge_iff_not_chainAdj hN hBin hLevel hX hadj).1 hbr) huv hnb
    have hS' : ∀ f, (tildeGraph N univ).Crosses f (tildeSide N univ T) ↔ f = d₀.1 := hd₀k ▸ hT
    rw [← hv₀]
    exact mem_farSide.2 ((reachable_iff_mem_of_dart hN hBin hLevel hX htl rfl hS' hhd
      ((contractedUnderlying hN hX).leaf x)).2
      ((toV_mem_tildeSide hTc (isKept_leaf' hN (by rw [card_univ]; omega) (mem_univ x))).2 .refl))
  have hub : ∀ {a : V} (ha : IsKept N univ a), a = b i → toV ha = u.1 := fun ha he =>
    Subtype.ext (by rw [hu, ← he]; rfl)
  rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact cont (kt, true) rfl (hub (isKept_source hkt) h₁) ((toV_mem_tildeSide hTc (isKept_target hkt)).2 h₂)
  · exact cont (kt, false) rfl (hub (isKept_target hkt) h₁) ((toV_mem_tildeSide hTc (isKept_source hkt)).2 h₂)

include hN hBin hLevel hC hm h4 hO in
omit [DecidableEq X] in
/-- **The far side of the edge leaving the cycle at `b i` is the block `X_i`**: it holds `X_i` (`subset_farSide`), and
the far sides of the edges leaving the cycle at distinct attachments are disjoint (`eq_of_reachable_far`), while the
blocks cover the taxa (Lemma 32). -/
theorem farSide_eq_cycleBlock (hX : 2 ≤ Fintype.card X) (i : Fin m) {u v : DG.CV N}
    (hu : u.1.1 = Quot.mk _ (b i)) (huv : (DG.CG N).Adj u v) (hnb : ¬ (DG.CB N).Adj u v) :
    farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v = cycleBlock N h (b i) := by
  refine Finset.Subset.antisymm (fun x hx => ?_) (subset_farSide hN hBin hLevel hC hm h4 hO hX i hu huv hnb)
  obtain ⟨j, hj⟩ := (lemma32_blocks hN hBin hLevel hC hO).2.2.1 x
  obtain ⟨uj, huj⟩ := DG.exists_vertex hN hBin hLevel hC hm h4 hO j
  obtain ⟨vj, hvj, hvj'⟩ := exists_pendant hN hBin hLevel hC hm h4 hO hX j huj
  have hxj := subset_farSide hN hBin hLevel hC hm h4 hO hX j huj hvj hvj' hj
  have hblob : (blobGraph (DG.CG N)).Reachable u uj := by
    rw [blobGraph_CG hN hBin hLevel hX]
    exact (DG.reachable_iff hN hBin hLevel hC hm h4 hO i hu uj).2 ⟨j, huj⟩
  have he := eq_of_reachable_far huv ((isBridge_iff_not_chainAdj hN hBin hLevel hX huv).2 hnb)
    ((isBridge_iff_not_chainAdj hN hBin hLevel hX hvj).2 hvj') hblob (mem_farSide.1 hx) (mem_farSide.1 hxj)
  have hij : i = j := by
    rcases Sym2.eq_iff.1 he with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
    · exact DG.index_eq hN hBin hLevel hC hm h4 hO hu (h₁ ▸ huj)
    · -- `v` would be an attachment, joined to `u` off bridges
      exfalso
      have hvb : (blobGraph (DG.CG N)).Reachable u v := by
        rw [blobGraph_CG hN hBin hLevel hX]
        exact (DG.reachable_iff hN hBin hLevel hC hm h4 hO i hu v).2 ⟨j, h₂ ▸ huj⟩
      exact SimpleGraph.isBridge_iff.1 ((isBridge_iff_not_chainAdj hN hBin hLevel hX huv).2 hnb)
        (reachable_deleteEdges_of_blob ((isBridge_iff_not_chainAdj hN hBin hLevel hX huv).2 hnb) hvb)
  exact hij ▸ hj

end Cycle

end Network

end Nanuq.T34
