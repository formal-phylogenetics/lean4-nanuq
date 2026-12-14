module

public import Nanuq.SplitsGraphs.Theorem34.Frontier
public import Nanuq.SplitsGraphs.Contraction

/-!
# Theorem 34: the corners of the frontier of the blob of a cycle

The step of the proof of Theorem 34 (lines 1602-1610): "Fixing a cycle `C` on `N⁻`, and contracting all edges of `G`
not labeled by splits associated to `C` preserves the frontier of the blob of `G` corresponding to `C`. By Lemma 33, this
frontier is either a 4-cycle (if `m = 4`) or an `m`-dart (if `m ≥ 5`). Moreover, the partition of `X` according to the
connected components of `N⁻` with `C` deleted is the same as that from the labeled corners of the 4-cycle or `m`-dart,
with the same circular ordering, and in the case `m ≥ 5` the descendants of the hybrid node of `C` label the dart's
point."

* `Nanuq.T34.exists_adj_not_reachable`, `Nanuq.T34.eq_of_forall_reachable_colour`, `Nanuq.T34.exists_reachable_lab`:
  in a splits graph two distinct vertices are separated by the colour of the first edge of a shortest walk between
  them, so a vertex is determined by its sides of the splits; and every vertex is joined to a labelled vertex once a
  colour is deleted.
* `Nanuq.T34.IsDartFrontier.injective`: the corners of the frontier of an `m`-dart are distinct.
* `Nanuq.T34.exists_bridge_ends`: the bridge of the cut split `X_k | X ∖ X_k` of a block `X_k` of `C` has an end on the
  side of `X_k` and an end on the other side.
* `Nanuq.T34.eq_of_forall_reachable`: **a vertex is determined by its sides**: two vertices that are, for each block
  `X_k`, on the side of the bridge of `X_k` away from `X_k`, and on the same side of every split of `C`, are equal. The
  colour of an edge at the first on a shortest walk to the second separates them; it is no split of `C`, so it has a
  side inside a block `X_k` (Lemma 32, `Nanuq.T34.exists_subset_block`), and its edges lie on the side of the bridge of
  `X_k` that holds `X_k` (`Nanuq.T34.exists_reachable_of_subset`), or it is the colour of that bridge.
* `Nanuq.T34.exists_lift`: a cycle of a contraction whose edges come from the edges of a cycle `Z` lifts to `Z`, when
  the contraction is injective on `Z`.
* `Nanuq.T34.exists_isDartFrontier`: **the frontier of the blob of `C` is an `m`-dart** (a 4-cycle for `m = 4`), the
  cycle `Z_C` of `Nanuq.T34.exists_isCycle_frontier`, with the corner `κ i` on the side of `X_i` of every split of `C`
  and joined to the vertex on the side of `X_i` of the bridge of `X_i | X ∖ X_i`; the edges at the vertices of `Z_C`
  not coloured by splits of `C` are these bridges, at the corners.

## The argument

The contraction of the splits not of `C` (`Nanuq.SGC.exists_contract_refines`, with the map `π` of the vertices and the
edges `ι` the new edges come from) is a splits graph `G'` for `𝒮(C)`. Its frontier edges come from frontier edges of
`G` coloured by the splits of `C`, the edges of `Z_C`, so it has at most `4(m - 3)` of them, the least possible
(`Nanuq.le_ncard_frontierEdges`): it is frontier-minimal, and its frontier is an `m`-dart (`Nanuq.lemma33_isDartFrontier`)
with the corner `κ' i` labelled by `X_i`. The contraction keeps the sides of the splits of `C`, so two vertices of
`Z_C` with the same image are on the same side of every split of `C`, and equal (`eq_of_forall_reachable`): the dart
lifts to `Z_C` (`exists_lift`).
-/

public section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.T34

open External.HusonRuppScornavacca2010 (IsSplitNetwork walkColors)

/-! ### Separating the vertices of a splits graph -/

section Separation

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
  {σ : Sym2 W → Split X} {lab : X → W}

omit [Finite W] in
/-- The colour class of a split, read on the splits of Huson, Rupp and Scornavacca. -/
private theorem setOf_comp (r : Split X) : {e | (splitToHRS ∘ σ) e = splitToHRS r} = {e | σ e = r} := by
  ext e
  simp

/-- An edge `uv` of a splits graph joins the two parts left by deleting its colour class
(`Nanuq.T34.not_reachable_deleteEdges`). -/
theorem not_reachable_colour (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {u v : W}
    (huv : G.Adj u v) : ¬ (G.deleteEdges {e | σ e = σ s(u, v)}).Reachable u v := by
  have := not_reachable_deleteEdges hG.connected hG.bipartite hG.isometric huv
  rwa [Function.comp_apply, setOf_comp] at this

/-- Every vertex is joined to an end of an edge `uv` after deleting the colour class of `uv`
(`Nanuq.T34.reachable_deleteEdges_or`). -/
theorem reachable_colour_or (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {u v : W}
    (huv : G.Adj u v) (z : W) :
    (G.deleteEdges {e | σ e = σ s(u, v)}).Reachable z u ∨ (G.deleteEdges {e | σ e = σ s(u, v)}).Reachable z v := by
  have := reachable_deleteEdges_or hG.connected hG.bipartite hG.isometric huv z
  rwa [Function.comp_apply, setOf_comp] at this

/-- **Two distinct vertices of a splits graph are separated by a colour of an edge at the first**: the first edge of a
shortest walk from `z₁` to `z₂`; the rest of the walk avoids its colour, the colours of a shortest walk being distinct
(isometry), and the edge joins the two parts of its colour class (`not_reachable_colour`). -/
theorem exists_adj_not_reachable (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {z₁ z₂ : W}
    (hne : z₁ ≠ z₂) : ∃ v, G.Adj z₁ v ∧ ¬ (G.deleteEdges {e | σ e = σ s(z₁, v)}).Reachable z₁ z₂ := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist z₁ z₂
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ v _ hadj q =>
    refine ⟨v, hadj, fun hr => not_reachable_colour hG hadj (hr.trans ?_)⟩
    have hW := (hG.isometric _ _ (.cons hadj q) (.cons hadj q) hp hp).1
    simp only [walkColors, SimpleGraph.Walk.edges_cons, List.map_cons, List.nodup_cons] at hW
    refine ⟨(q.toDeleteEdges _ fun e he hσ => hW.1 (List.mem_map.2 ⟨e, he, ?_⟩)).reverse⟩
    rw [Set.mem_ofPred_eq] at hσ
    simp [hσ]

/-- **A vertex of a splits graph is determined by its sides**: two vertices joined to each other after deleting the
edges of any colour are equal (`exists_adj_not_reachable`). -/
theorem eq_of_forall_reachable_colour (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {z₁ z₂ : W}
    (h : ∀ r ∈ S, (G.deleteEdges {e | σ e = r}).Reachable z₁ z₂) : z₁ = z₂ := by
  by_contra hne
  obtain ⟨v, hadj, hnr⟩ := exists_adj_not_reachable hG hne
  exact hnr (h _ (color_mem hG (G.mem_edgeSet.2 hadj)))

/-- **Every vertex is joined to a labelled vertex** after deleting the edges of a colour `r ∈ S`: it is joined to an end
of an edge of the colour (`reachable_colour_or`), and the two ends are joined to the taxa of the two sides of `r`. -/
theorem exists_reachable_lab (hG : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {r : Split X}
    (hr : r ∈ S) (z : W) : ∃ x, (G.deleteEdges {e | σ e = r}).Reachable z (lab x) := by
  obtain ⟨e, he, hσ⟩ := hG.onto _ ⟨r, hr, rfl⟩
  have hσ' : σ e = r := splitToHRS.injective hσ
  obtain ⟨A, -, -, hA⟩ := r.property
  have hAm : A ∈ r.val := by rw [hA]; exact mem_insert_self _ _
  obtain ⟨a, ha⟩ := (nonempty_of_mem hAm).1
  obtain ⟨a', ha'⟩ := (nonempty_of_mem hAm).2
  have hsep : ¬ (G.deleteEdges {e | σ e = r}).Reachable (lab a) (lab a') := fun hr' =>
    mem_compl.1 ha' (((reachable_iff hG hr hAm a a').1 hr').1 ha)
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    have hor := reachable_colour_or hG hadj
    rw [hσ'] at hor
    rcases hor z with hz | hz <;> rcases hor (lab a) with hu | hu <;> rcases hor (lab a') with hv | hv
    · exact absurd (hu.trans hv.symm) hsep
    · exact ⟨a, hz.trans hu.symm⟩
    · exact ⟨a', hz.trans hv.symm⟩
    · exact absurd (hu.trans hv.symm) hsep
    · exact absurd (hu.trans hv.symm) hsep
    · exact ⟨a', hz.trans hv.symm⟩
    · exact ⟨a, hz.trans hu.symm⟩
    · exact absurd (hu.trans hv.symm) hsep

end Separation

/-! ### Lifting a cycle -/

section Lift

variable {W W' : Type*} {G : SimpleGraph W} {G' : SimpleGraph W'}

/-- An end of an edge of a walk is on the walk. -/
private theorem mem_support_of_mem {u v z : W} {p : G.Walk u v} {e : Sym2 W} (he : e ∈ p.edges) (hz : z ∈ e) :
    z ∈ p.support := by
  rw [← Sym2.other_spec hz] at he
  exact p.fst_mem_support_of_mem_edges he

/-- **Lifting a cycle along a map injective on a cycle**: for a cycle `Z` of `G` and a map `π` of the vertices
injective on `Z`, a cycle `c'` of `G'` each of whose edges is the image of an edge of `Z` lifts to a cycle `c` of `G`
through the vertices of `Z`, along the edges of `Z`, with `π (c.getVert j) = c'.getVert j`. The inverse of `π` on `Z`
maps the subgraph of `c'` into `G` (`SimpleGraph.Walk.mapToSubgraph`), injectively. -/
theorem exists_lift {π : W → W'} {z₀ : W} {Z : G.Walk z₀ z₀} (hinj : Set.InjOn π {z | z ∈ Z.support}) {u' : W'}
    {c' : G'.Walk u' u'} (hc' : c'.IsCycle) (hedge : ∀ e' ∈ c'.edges, ∃ e ∈ Z.edges, Sym2.map π e = e') :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = c'.length ∧ (∀ j, π (c.getVert j) = c'.getVert j) ∧
      (∀ j, c.getVert j ∈ Z.support) ∧ ∀ e ∈ c.edges, e ∈ Z.edges := by
  have : Nonempty W := ⟨z₀⟩
  set ψ := Function.invFunOn π {z | z ∈ Z.support}
  -- the vertices of `c'` are images of vertices of `Z`
  have hsupp : ∀ v' ∈ c'.support, ∃ z ∈ {z | z ∈ Z.support}, π z = v' := by
    intro v' hv'
    obtain ⟨e', he', hve'⟩ := SimpleGraph.PlaneDrawing.Blocks.exists_mem_edges_of_mem_support c' hc'.not_nil hv'
    obtain ⟨e, he, rfl⟩ := hedge e' he'
    obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.1 hve'
    exact ⟨z, mem_support_of_mem he hz, rfl⟩
  have hψ : ∀ v' ∈ c'.support, ψ v' ∈ Z.support ∧ π (ψ v') = v' := fun v' hv' =>
    ⟨Function.invFunOn_mem (hsupp v' hv'), Function.invFunOn_eq (hsupp v' hv')⟩
  have hψπ : ∀ z ∈ Z.support, ψ (π z) = z := fun z hz =>
    hinj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  -- an edge of `c'` lifts to an edge of `Z`
  have hlift : ∀ a b, s(a, b) ∈ c'.edges → s(ψ a, ψ b) ∈ Z.edges := by
    intro a b hab
    obtain ⟨e, he, hee⟩ := hedge _ hab
    induction e using Sym2.ind with
    | _ z₁ z₂ =>
      have hz₁ := mem_support_of_mem he (Sym2.mem_mk_left z₁ z₂)
      have hz₂ := mem_support_of_mem he (Sym2.mem_mk_right z₁ z₂)
      rw [Sym2.map_mk, Sym2.eq_iff] at hee
      rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [hψπ z₁ hz₁, hψπ z₂ hz₂]
      · rw [hψπ z₁ hz₁, hψπ z₂ hz₂, Sym2.eq_swap]
        exact he
  -- the lift as a map of the subgraph of `c'`
  let φ : c'.toSubgraph.coe →g G :=
    { toFun := fun v => ψ v.1
      map_rel' := fun {a b} hab => Z.adj_of_mem_edges (hlift a.1 b.1
        (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.1 hab)) }
  have hmemc : ∀ v : c'.toSubgraph.verts, v.1 ∈ c'.support := fun v =>
    (SimpleGraph.Walk.mem_verts_toSubgraph c').1 v.2
  have hφinj : Function.Injective φ := fun a b hab => by
    have hab' : ψ a.1 = ψ b.1 := hab
    have := congrArg π hab'
    rw [(hψ _ (hmemc a)).2, (hψ _ (hmemc b)).2] at this
    exact Subtype.ext this
  have hget : ∀ j, (c'.mapToSubgraph.getVert j).1 = c'.getVert j := fun j => by
    have := congrArg (fun w => w.getVert j) (SimpleGraph.Walk.map_mapToSubgraph_hom c')
    simp only [SimpleGraph.Walk.getVert_map] at this
    exact this
  have hlen : c'.mapToSubgraph.length = c'.length := by
    have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.map_mapToSubgraph_hom c')
    rwa [SimpleGraph.Walk.length_map] at this
  refine ⟨_, c'.mapToSubgraph.map φ,
    (SimpleGraph.Walk.isCycle_map_iff_of_injective hφinj).2 (SimpleGraph.Walk.isCycle_mapToSubgraph.2 hc'), ?_,
    fun j => ?_, fun j => ?_, fun e he => ?_⟩
  · rw [SimpleGraph.Walk.length_map, hlen]
  · rw [SimpleGraph.Walk.getVert_map]
    show π (ψ (c'.mapToSubgraph.getVert j).1) = _
    rw [hget]
    exact (hψ _ (c'.getVert_mem_support j)).2
  · rw [SimpleGraph.Walk.getVert_map]
    show ψ (c'.mapToSubgraph.getVert j).1 ∈ _
    rw [hget]
    exact (hψ _ (c'.getVert_mem_support j)).1
  · rw [SimpleGraph.Walk.edges_map] at he
    obtain ⟨e'', he'', rfl⟩ := List.mem_map.1 he
    induction e'' using Sym2.ind with
    | _ a b =>
      have hab := c'.mapToSubgraph.adj_of_mem_edges he''
      exact hlift a.1 b.1 (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.1 hab)

end Lift

/-! ### The corners of a dart -/

/-- The gaps of an `m`-dart, `m ≥ 4`, are positive. -/
private theorem one_le_dartGap {m : ℕ} (h4 : 4 ≤ m) (i : ℕ) : 1 ≤ dartGap m i := by
  unfold dartGap
  split_ifs <;> omega

/-- The corners of an `m`-dart, `m ≥ 4`, are at increasing positions along its frontier. -/
theorem dartPos_lt_dartPos {m : ℕ} (h4 : 4 ≤ m) {i j : ℕ} (hij : i < j) : dartPos m i < dartPos m j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs : dartPos m (j + 1) = dartPos m j + dartGap m j := Finset.sum_range_succ _ _
    have := one_le_dartGap h4 j
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · have := ih h
      omega
    · omega

/-- **The corners of the frontier of an `m`-dart are distinct**, `m ≥ 4`: they are at distinct positions of the cycle
before its end, the point at its start. -/
theorem IsDartFrontier.injective {W : Type*} {G : SimpleGraph W} {u : W} {c : G.Walk u u} {m : ℕ} (h4 : 4 ≤ m)
    {κ : Fin m → W} (hd : IsDartFrontier c m κ) : Function.Injective κ := by
  have h0 : dartPos m 0 = 0 := by simp [dartPos]
  -- the position of a corner in `(0, length]`
  let pos : Fin m → ℕ := fun i => if i.val = 0 then c.length else dartPos m i
  have hpos : ∀ i, c.getVert (pos i) = κ i := fun i => by
    by_cases hi : i.val = 0
    · simp only [pos, hi, ite_true, SimpleGraph.Walk.getVert_length]
      rw [← hd.2.2 i, hi, h0, SimpleGraph.Walk.getVert_zero]
    · simp only [pos, hi, ite_false]
      exact hd.2.2 i
  have hlt : ∀ i : Fin m, dartPos m i < c.length := fun i => by
    rw [hd.2.1]
    exact dartPos_lt_dartPos h4 i.isLt
  have hmem : ∀ i, pos i ∈ Set.Ioc 0 c.length := fun i => by
    by_cases hi : i.val = 0
    · simp only [pos, hi, ite_true]
      exact ⟨by have := hd.1.three_le_length; omega, le_rfl⟩
    · simp only [pos, hi, ite_false]
      have := dartPos_lt_dartPos h4 (Nat.pos_of_ne_zero hi)
      rw [h0] at this
      exact ⟨this, (hlt i).le⟩
  intro i j hij
  have hp := hd.1.getVert_injOn (hmem i) (hmem j) (by rw [hpos, hpos, hij])
  simp only [pos] at hp
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ite_true, ite_false] at hp
  · exact Fin.ext (hi.trans hj.symm)
  · exact absurd hp (hlt j).ne'
  · exact absurd hp (hlt i).ne
  · rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hp (dartPos_lt_dartPos h4 h).ne
    · exact Fin.ext h
    · exact absurd hp (dartPos_lt_dartPos h4 h).ne'

/-! ### The sides of the vertices around the blob of a cycle -/

section Cycle

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
  {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}
  (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D)
  {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m)
  {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t)
include hN hBin hLevel hmin hC hm h4 hO

/-- **The bridge of a block**: the split with the side `X_k` is a cut split, the colour of a single edge, a bridge, and
every split of the cycle has a side outside `X_k` (`Nanuq.T34.exists_isCutSplit_block`,
`Nanuq.T34.exists_frontier_of_isCutSplit`). -/
theorem block_bridge (k : Fin m) {sc : Split X} (hkc : cycleBlock N h (b k) ∈ sc.val) :
    sc ∈ (minusSplits N : Set (Split X)) ∧ IsCutSplit N sc ∧
      (∀ s, IsCycleSplitAt N h s → ∃ A ∈ s.val, A ⊆ (cycleBlock N h (b k))ᶜ) ∧
      ∃ eb, eb ∈ G.edgeSet ∧ σ eb = sc ∧ G.IsBridge eb ∧ ∀ e ∈ G.edgeSet, σ e = sc → e = eb := by
  obtain ⟨sc', hkc', hsc', hside⟩ := exists_isCutSplit_block hN hBin hLevel hC hm h4 hO k
  obtain rfl : sc' = sc := eq_of_mem_of_mem hkc' hkc
  obtain ⟨eb, -, hbr, hcls⟩ := exists_frontier_of_isCutSplit hN hBin hLevel hmin hsc'
  have hebm : eb ∈ G.edgeSet ∧ σ eb = sc' := by
    have : eb ∈ ({eb} : Set (Sym2 W)) := rfl
    rw [← hcls] at this
    exact this
  refine ⟨mem_coe.2 (mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inr hsc')), hsc', hside, eb, hebm.1, hebm.2,
    hbr, fun e he hσ => ?_⟩
  have : e ∈ {f | f ∈ G.edgeSet ∧ σ f = sc'} := ⟨he, hσ⟩
  rwa [hcls] at this

omit [Finite W] hmin hC [NeZero m] hm h4 hO in
/-- A split of a cycle is in `𝒮(N⁻)` and is no cut split. -/
private theorem mem_and_not_isCutSplit {s : Split X} (hs : IsCycleSplitAt N h s) :
    s ∈ (minusSplits N : Set (Split X)) ∧ ¬ IsCutSplit N s := by
  obtain ⟨c, e, -, hI⟩ := hs
  have hsm := mem_minusSplits_of_isCycleSplit_or_isCutSplit (N := N) (Or.inl ⟨c, e, hI⟩)
  exact ⟨hsm, (isCycleSplit_iff_not_isCutSplit hN hBin hLevel hsm).1 ⟨c, e, hI⟩⟩

/-- **The ends of an edge coloured by a split of the cycle are away from each block**: for every block `X_k`, they are
joined, without the bridge of `X_k`, to a taxon outside `X_k`: the split has a side outside `X_k`, and the edges of
such a colour lie on that side of the bridge (`Nanuq.T34.exists_reachable_of_subset`). -/
theorem exists_reachable_of_isCycleSplitAt {u v : W} (huv : G.Adj u v) (hs : IsCycleSplitAt N h (σ s(u, v)))
    (k : Fin m) {sc : Split X} (hkc : cycleBlock N h (b k) ∈ sc.val) :
    ∃ y ∉ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable u (lab y) := by
  have hnet := hmin.1.splitNetwork
  obtain ⟨-, hsc, hside, eb, hebG, hebσ, -, hbS⟩ := block_bridge hN hBin hLevel hmin hC hm h4 hO k hkc
  obtain ⟨A, hA, hAk⟩ := hside _ hs
  have hbS' : ∀ e' ∈ G.edgeSet, σ e' = σ eb → e' = eb := fun e' he' hσ => hbS e' he' (hσ.trans hebσ)
  have hne : σ s(u, v) ≠ σ eb := fun he =>
    (mem_and_not_isCutSplit hN hBin hLevel hs).2 (he ▸ hebσ ▸ hsc)
  obtain ⟨a, ha, hra⟩ := exists_reachable_of_subset hnet hebG hbS' (color_mem hnet (G.mem_edgeSet.2 huv)) hne
    (by rw [hebσ]; exact compl_mem_val hkc) hA hAk huv rfl
  refine ⟨a, mem_compl.1 ha, ?_⟩
  rw [← hebσ, deleteEdges_eq_of_unique hbS']
  exact hra.symm

/-- **The side of the bridge of a block holds no edge of a colour with a side away from the block**: a vertex joined to a
taxon of `X_k` without the bridge of `X_k` is joined to it without the colour `r`, for a split `r` other than the
colour of the bridge with a side outside `X_k`: the edges of the colour `r` lie on the other side of the bridge
(`Nanuq.T34.exists_reachable_of_subset`). -/
theorem reachable_deleteEdges_of_block (k : Fin m) {sc : Split X} (hkc : cycleBlock N h (b k) ∈ sc.val) {z : W}
    {x : X} (hx : x ∈ cycleBlock N h (b k)) (hz : (G.deleteEdges {e | σ e = sc}).Reachable z (lab x))
    {r : Split X} (hr : r ∈ (minusSplits N : Set (Split X))) (hrsc : r ≠ sc) {B : Finset X} (hB : B ∈ r.val)
    (hBk : B ⊆ (cycleBlock N h (b k))ᶜ) : (G.deleteEdges {e | σ e = r}).Reachable z (lab x) := by
  have hnet := hmin.1.splitNetwork
  obtain ⟨hscS, -, -, eb, hebG, hebσ, -, hbS⟩ := block_bridge hN hBin hLevel hmin hC hm h4 hO k hkc
  have hbS' : ∀ e' ∈ G.edgeSet, σ e' = σ eb → e' = eb := fun e' he' hσ => hbS e' he' (hσ.trans hebσ)
  have hdel : G.deleteEdges {e | σ e = sc} = G.deleteEdges {eb} := by
    rw [← hebσ]
    exact deleteEdges_eq_of_unique hbS'
  have sep := reachable_iff hnet hscS hkc
  rw [hdel] at hz sep
  obtain ⟨w⟩ := hz
  refine ⟨w.transfer _ fun e he => ?_⟩
  have he' := w.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_deleteEdges] at he' ⊢
  refine ⟨he'.1, fun hσr => ?_⟩
  rw [Set.mem_ofPred_eq] at hσr
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u ∈ w.support := w.fst_mem_support_of_mem_edges he
    obtain ⟨a, ha, hra⟩ := exists_reachable_of_subset hnet hebG hbS' hr (hebσ ▸ hrsc)
      (by rw [hebσ]; exact compl_mem_val hkc) hB hBk he'.1 hσr
    have := (sep a x).1 (hra.trans ⟨w.dropUntil u hu⟩)
    exact mem_compl.1 ha (this.2 hx)

/-- **The ends of the bridge of a block**: the bridge of `X_k | X ∖ X_k` joins a vertex `p` joined to the taxa of `X_k`
and a vertex `q` joined to the other taxa, without the bridge (`reachable_colour_or`). -/
theorem exists_bridge_ends (k : Fin m) {sc : Split X} (hkc : cycleBlock N h (b k) ∈ sc.val) :
    ∃ p q, G.Adj p q ∧ σ s(p, q) = sc ∧
      (∀ x ∈ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable p (lab x)) ∧
      ∀ y ∉ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable q (lab y) := by
  have hnet := hmin.1.splitNetwork
  obtain ⟨hscS, -, -, eb, hebG, hebσ, -, -⟩ := block_bridge hN hBin hLevel hmin hC hm h4 hO k hkc
  obtain ⟨hne, -, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  obtain ⟨x₀, hx₀⟩ := hne k
  obtain ⟨y₀, hy₀⟩ := (nonempty_of_mem hkc).2
  have sep := reachable_iff hnet hscS hkc
  have hxy : ¬ (G.deleteEdges {e | σ e = sc}).Reachable (lab x₀) (lab y₀) := fun hr =>
    mem_compl.1 hy₀ (((sep x₀ y₀).1 hr).1 hx₀)
  have hX : ∀ x ∈ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable (lab x₀) (lab x) :=
    fun x hx => (sep x₀ x).2 (iff_of_true hx₀ hx)
  have hY : ∀ y ∉ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable (lab y₀) (lab y) :=
    fun y hy => (sep y₀ y).2 (iff_of_false (mem_compl.1 hy₀) hy)
  induction eb using Sym2.ind with
  | _ p₀ q₀ =>
    have hadj : G.Adj p₀ q₀ := hebG
    have hor := reachable_colour_or hnet hadj
    rw [hebσ] at hor
    rcases hor (lab x₀) with hx | hx <;> rcases hor (lab y₀) with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · exact ⟨p₀, q₀, hadj, hebσ, fun x hx' => hx.symm.trans (hX x hx'), fun y hy' => hy.symm.trans (hY y hy')⟩
    · refine ⟨q₀, p₀, hadj.symm, by rw [Sym2.eq_swap]; exact hebσ, fun x hx' => hx.symm.trans (hX x hx'),
        fun y hy' => hy.symm.trans (hY y hy')⟩
    · exact absurd (hx.trans hy.symm) hxy

omit [Finite W] hmin in
/-- The complement of a block of a cycle of size at least `4` is no block: it holds the other blocks. -/
private theorem ne_compl_block {k k' : Fin m} :
    cycleBlock N h (b k') ≠ (cycleBlock N h (b k))ᶜ := by
  obtain ⟨hne, hdisj, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  obtain ⟨k'', h₁, h₂⟩ : ∃ k'' : Fin m, k'' ≠ k ∧ k'' ≠ k' := by
    by_contra hall
    push Not at hall
    have h0 := hall ⟨0, by omega⟩
    have h1 := hall ⟨1, by omega⟩
    have h2 := hall ⟨2, by omega⟩
    by_cases e0 : (⟨0, by omega⟩ : Fin m) = k <;> by_cases e1 : (⟨1, by omega⟩ : Fin m) = k <;>
      by_cases e2 : (⟨2, by omega⟩ : Fin m) = k
    all_goals first
      | (have := congrArg Fin.val (e0.trans e1.symm); simp at this)
      | (have := congrArg Fin.val (e0.trans e2.symm); simp at this)
      | (have := congrArg Fin.val (e1.trans e2.symm); simp at this)
      | (have := congrArg Fin.val ((h0 e0).trans (h1 e1).symm); simp at this)
      | (have := congrArg Fin.val ((h0 e0).trans (h2 e2).symm); simp at this)
      | (have := congrArg Fin.val ((h1 e1).trans (h2 e2).symm); simp at this)
  intro heq
  obtain ⟨z, hz⟩ := hne k''
  have hzk : z ∈ (cycleBlock N h (b k))ᶜ := mem_compl.2 fun hz' => disjoint_left.1 (hdisj _ _ h₁) hz hz'
  rw [← heq] at hzk
  exact disjoint_left.1 (hdisj _ _ h₂) hz hzk

/-- **The end of the bridge of a block away from it**: the end `q` of the bridge of `X_k` joined to the taxa outside
`X_k` is, for every block `X_{k'}`, joined to a taxon outside `X_{k'}` without the bridge of `X_{k'}`, and it is on the
side of `X_k` of every split of the cycle: across the bridge, the end `p` is joined to the taxa of `X_k` without the
colours with a side outside `X_k` (`reachable_deleteEdges_of_block`), among them the splits of the cycle and the cut
splits of the other blocks. -/
theorem bridge_end_sides (k : Fin m) {sc : Split X} (hkc : cycleBlock N h (b k) ∈ sc.val) {p q : W} (hpq : G.Adj p q)
    (hσ : σ s(p, q) = sc) (hp : ∀ x ∈ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable p (lab x))
    (hq : ∀ y ∉ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable q (lab y)) :
    (∀ (k' : Fin m) (sc' : Split X), cycleBlock N h (b k') ∈ sc'.val →
      ∃ y ∉ cycleBlock N h (b k'), (G.deleteEdges {e | σ e = sc'}).Reachable q (lab y)) ∧
    ∀ s, IsCycleSplitAt N h s → ∀ x ∈ cycleBlock N h (b k), (G.deleteEdges {e | σ e = s}).Reachable q (lab x) := by
  obtain ⟨hscS, hsc, hside, -⟩ := block_bridge hN hBin hLevel hmin hC hm h4 hO k hkc
  obtain ⟨hne, hdisj, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  obtain ⟨x₀, hx₀⟩ := hne k
  -- across the bridge, without a colour other than the bridge's
  have hcross : ∀ r : Split X, r ≠ sc → (G.deleteEdges {e | σ e = r}).Reachable q p := fun r hr =>
    SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨hpq.symm, by
      rw [Sym2.eq_swap, Set.mem_ofPred_eq, hσ]
      exact fun h' => hr h'.symm⟩)
  refine ⟨fun k' sc' hkc' => ?_, fun s hs x hx => ?_⟩
  · by_cases hkk : k' = k
    · subst hkk
      obtain rfl : sc' = sc := eq_of_mem_of_mem hkc' hkc
      obtain ⟨y₀, hy₀⟩ := (nonempty_of_mem hkc).2
      exact ⟨y₀, mem_compl.1 hy₀, hq y₀ (mem_compl.1 hy₀)⟩
    · obtain ⟨hsc'S, -, -⟩ := block_bridge hN hBin hLevel hmin hC hm h4 hO k' hkc'
      have hne' : sc' ≠ sc := by
        rintro rfl
        rcases (mem_val_iff hkc).1 hkc' with heq | heq
        · obtain ⟨z, hz⟩ := hne k
          exact disjoint_left.1 (hdisj _ _ hkk) (heq ▸ hz) hz
        · exact ne_compl_block hN hBin hLevel hC hm h4 hO heq
      have hBk : cycleBlock N h (b k') ⊆ (cycleBlock N h (b k))ᶜ := fun z hz =>
        mem_compl.2 fun hz' => disjoint_left.1 (hdisj _ _ hkk) hz hz'
      refine ⟨x₀, fun hx₀' => disjoint_left.1 (hdisj _ _ hkk) hx₀' hx₀, (hcross sc' hne').trans ?_⟩
      exact reachable_deleteEdges_of_block hN hBin hLevel hmin hC hm h4 hO k hkc hx₀ (hp x₀ hx₀) hsc'S hne' hkc' hBk
  · obtain ⟨hsS, hscut⟩ := mem_and_not_isCutSplit hN hBin hLevel hs
    have hne' : s ≠ sc := fun he => hscut (he ▸ hsc)
    obtain ⟨A, hA, hAk⟩ := hside s hs
    exact (hcross s hne').trans
      (reachable_deleteEdges_of_block hN hBin hLevel hmin hC hm h4 hO k hkc hx (hp x hx) hsS hne' hA hAk)

/-- **A vertex is determined by its sides** (the argument is ours; the paper reads the corners off the picture): two
vertices `z₁`, `z₂` that are, for each block `X_k`, joined to a taxon outside `X_k` without the bridge of `X_k`, and
that no split of the cycle separates, are equal. Otherwise the colour `r` of an edge `z₁v` separating them
(`exists_adj_not_reachable`) is no split of the cycle, so it has a side inside a block `X_k` (Lemma 32,
`Nanuq.T34.exists_subset_block`). If `r` is the colour of the bridge of `X_k`, both are on its side away from `X_k`;
otherwise the edges of the colour `r` are on the side of the bridge holding `X_k` (`Nanuq.T34.exists_reachable_of_subset`),
and `z₁` with them. -/
theorem eq_of_forall_reachable {z₁ z₂ : W}
    (hz₁ : ∀ (k : Fin m) (sc : Split X), cycleBlock N h (b k) ∈ sc.val →
      ∃ y ∉ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable z₁ (lab y))
    (hz₂ : ∀ (k : Fin m) (sc : Split X), cycleBlock N h (b k) ∈ sc.val →
      ∃ y ∉ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable z₂ (lab y))
    (hs : ∀ s, IsCycleSplitAt N h s → (G.deleteEdges {e | σ e = s}).Reachable z₁ z₂) : z₁ = z₂ := by
  have hnet := hmin.1.splitNetwork
  by_contra hne
  obtain ⟨v, hadj, hnr⟩ := exists_adj_not_reachable hnet hne
  have hrS := color_mem hnet (G.mem_edgeSet.2 hadj)
  have hrC : ¬ IsCycleSplitAt N h (σ s(z₁, v)) := fun hr => hnr (hs _ hr)
  obtain ⟨k, B, hB, hBk⟩ := exists_subset_block hN hBin hLevel hC hm h4 hO (s' := σ s(z₁, v))
    fun s hs' => (lemma32_compatible hN hBin hLevel hC hm h4 hO).2.2.2 s _ hs' hrS hrC
  obtain ⟨sc, hkc, -, -⟩ := exists_isCutSplit_block hN hBin hLevel hC hm h4 hO k
  obtain ⟨hscS, -, -, eb, hebG, hebσ, -, hbS⟩ := block_bridge hN hBin hLevel hmin hC hm h4 hO k hkc
  have hbS' : ∀ e' ∈ G.edgeSet, σ e' = σ eb → e' = eb := fun e' he' hσ => hbS e' he' (hσ.trans hebσ)
  have sep := reachable_iff hnet hscS hkc
  obtain ⟨y₁, hy₁, hr₁⟩ := hz₁ k sc hkc
  by_cases hrsc : σ s(z₁, v) = sc
  · obtain ⟨y₂, hy₂, hr₂⟩ := hz₂ k sc hkc
    rw [hrsc] at hnr
    exact hnr ((hr₁.trans ((sep y₁ y₂).2 (iff_of_false hy₁ hy₂))).trans hr₂.symm)
  · obtain ⟨a, ha, hra⟩ := exists_reachable_of_subset hnet hebG hbS' hrS (hebσ ▸ hrsc)
      (by rw [hebσ]; exact hkc) hB hBk hadj rfl
    rw [← deleteEdges_eq_of_unique hbS', hebσ] at hra
    exact hy₁ (((sep a y₁).1 (hra.trans hr₁)).1 ha)

end Cycle

/-! ### The dart -/

section Dart

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
  {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}
  (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D)
  {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m)
  {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t)
include hN hBin hLevel hmin hC hm h4 hO

omit hC [NeZero m] hm h4 hO in
/-- **The contraction keeps the sides of the splits of the cycle**: after contracting the splits not of the cycle, two
vertices with the same image are on the same side of every split of the cycle. A walk without the colour `s` maps to a
walk without it (the contracted edges collapse, the others keep their colours), and the labels go to the labels; the
contraction separates the taxa of the two sides of `s` (`Nanuq.T34.reachable_iff`), and so does `G`. -/
theorem reachable_of_map_eq {n : ℕ} {G' : SimpleGraph (Fin n)} {σ' : Sym2 (Fin n) → Split X} {lab' : X → Fin n}
    {D' : G'.PlaneDrawing} {π : W → Fin n} {ι : Sym2 (Fin n) → Sym2 W}
    (hout : IsOuterLabelledPlanarSplitsGraph ((minusSplits N : Set (Split X)) \ {s | ¬ IsCycleSplitAt N h s})
      G' σ' lab' D')
    (href : SGC.Refines {s | ¬ IsCycleSplitAt N h s} G σ lab D G' σ' lab' D' π ι) {z₁ z₂ : W} (hz : π z₁ = π z₂)
    {s : Split X} (hs : IsCycleSplitAt N h s) : (G.deleteEdges {e | σ e = s}).Reachable z₁ z₂ := by
  have hnet := hmin.1.splitNetwork
  have hsS := (mem_and_not_isCutSplit hN hBin hLevel hs).1
  -- walks without the colour `s` map to walks without it
  have hmap : ∀ {u v : W}, (G.deleteEdges {e | σ e = s}).Reachable u v →
      (G'.deleteEdges {e | σ' e = s}).Reachable (π u) (π v) := by
    rintro u v ⟨w⟩
    induction w with
    | nil => rfl
    | @cons u v w hadj w' ih =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq] at hadj
      by_cases hT : σ s(u, v) ∈ {s | ¬ IsCycleSplitAt N h s}
      · rw [href.map_eq_of_mem _ _ hadj.1 hT]
        exact ih
      · obtain ⟨hadj', hσ'⟩ := href.adj_of_notMem _ _ hadj.1 hT
        refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨hadj', ?_⟩) |>.trans ih
        rw [Set.mem_ofPred_eq, hσ']
        exact hadj.2
  obtain ⟨a, ha⟩ := exists_reachable_lab hnet hsS z₁
  obtain ⟨a', ha'⟩ := exists_reachable_lab hnet hsS z₂
  have h' : (G'.deleteEdges {e | σ' e = s}).Reachable (lab' a) (lab' a') := by
    rw [href.lab_eq, href.lab_eq]
    have h1 := hmap ha
    rw [hz] at h1
    exact h1.symm.trans (hmap ha')
  obtain ⟨A, -, -, hA⟩ := s.property
  have hAm : A ∈ s.val := by rw [hA]; exact mem_insert_self _ _
  have hside := (reachable_iff hout.splitNetwork ⟨hsS, not_not.2 hs⟩ hAm a a').1 h'
  exact (ha.trans ((reachable_iff hnet hsS hAm a a').2 hside)).trans ha'.symm

/-- **The frontier of the blob of a cycle is an `m`-dart** (lines 1602-1610), a 4-cycle for `m = 4`: the cycle `Z_C` of
`exists_isCycle_frontier`, whose edges are the frontier edges coloured by the splits of the cycle `C`, is the frontier of
an `m`-dart with the corners `κ 0, …, κ (m - 1)` in the order of `C` from the point `κ 0` (`Nanuq.IsDartFrontier`). The
corner `κ i` is on the side of `X_i` of every split of `C`, and it is the end, away from `X_i`, of the bridge coloured by
`X_i | X ∖ X_i`, whose other end is joined to the taxa of `X_i` without it; an edge at a vertex of `Z_C` coloured by a
split not of `C` is such a bridge, at its corner: "the partition of `X` according to the
connected components of `N⁻` with `C` deleted is the same as that from the labeled corners of the 4-cycle or `m`-dart,
with the same circular ordering, and in the case `m ≥ 5` the descendants of the hybrid node of `C` label the dart's
point" (`X_0`, `Nanuq.lemma32_blocks`).

The paper's argument: "contracting all edges of `G` not labeled by splits associated to `C` preserves the frontier of
the blob of `G` corresponding to `C`" (`Nanuq.SGC.exists_contract_refines`); the contraction is a splits graph for
`𝒮(C)` whose frontier edges come from the edges of `Z_C`, so it is frontier-minimal (`Nanuq.le_ncard_frontierEdges`),
and "by Lemma 33, this frontier is either a 4-cycle (if `m = 4`) or an `m`-dart (if `m ≥ 5`)"
(`Nanuq.lemma33_isDartFrontier`), with the corners labelled by the `X_i`. The contraction is injective on `Z_C`
(`reachable_of_map_eq`, `eq_of_forall_reachable`), so the dart lifts to `Z_C` (`exists_lift`); the corners keep their
sides, and the end of the bridge of `X_i` away from `X_i` has the sides of the corner `κ i` (`bridge_end_sides`). A
colour of an edge at a vertex of `Z_C` that is no split of `C` has a side inside a block `X_k` (Lemma 32); its edges
are on the side of the bridge of `X_k` holding `X_k`, which `Z_C` is not, unless it is the colour of that bridge. -/
theorem exists_isDartFrontier :
    ∃ u, ∃ c : G.Walk u u, ∃ κ : Fin m → W, IsDartFrontier c m κ ∧
      (∀ e, e ∈ c.edges ↔ e ∈ D.frontierEdges ∧ IsCycleSplitAt N h (σ e)) ∧
      (∀ i, ∀ x ∈ cycleBlock N h (b i), ∀ s, IsCycleSplitAt N h s →
        (G.deleteEdges {e | σ e = s}).Reachable (κ i) (lab x)) ∧
      (∀ (i : Fin m) (sc : Split X), cycleBlock N h (b i) ∈ sc.val → ∃ p, G.Adj p (κ i) ∧ σ s(p, κ i) = sc ∧
        ∀ x ∈ cycleBlock N h (b i), (G.deleteEdges {e | σ e = sc}).Reachable p (lab x)) ∧
      ∀ z ∈ c.support, ∀ v, G.Adj z v → ¬ IsCycleSplitAt N h (σ s(z, v)) →
        ∃ i, z = κ i ∧ cycleBlock N h (b i) ∈ (σ s(z, v)).val := by
  have hnet := hmin.1.splitNetwork
  have hh : h ∈ bigCycles N := mem_filter.2 ⟨mem_univ _, hC, hm ▸ h4⟩
  -- the cycle `Z_C`
  obtain ⟨z₀, Z, hZ, hZe, hZlen⟩ := exists_isCycle_frontier hN hBin hLevel hmin hh
  rw [hm] at hZlen
  -- the vertices of `Z_C` are away from each block
  have hZaway : ∀ z ∈ Z.support, ∀ (k : Fin m) (sc : Split X), cycleBlock N h (b k) ∈ sc.val →
      ∃ y ∉ cycleBlock N h (b k), (G.deleteEdges {e | σ e = sc}).Reachable z (lab y) := by
    intro z hz k sc hkc
    obtain ⟨e, he, hze⟩ := SimpleGraph.PlaneDrawing.Blocks.exists_mem_edges_of_mem_support Z hZ.not_nil hz
    have hes := ((hZe e).1 he).2
    induction e using Sym2.ind with
    | _ u v =>
      rcases Sym2.mem_iff.1 hze with rfl | rfl
      · exact exists_reachable_of_isCycleSplitAt hN hBin hLevel hmin hC hm h4 hO (Z.adj_of_mem_edges he) hes k hkc
      · rw [Sym2.eq_swap] at he hes
        exact exists_reachable_of_isCycleSplitAt hN hBin hLevel hmin hC hm h4 hO (Z.adj_of_mem_edges he) hes k hkc
  -- the contraction of the splits not of the cycle
  obtain ⟨n, G', σ', lab', D', π, ι, hout, href⟩ :=
    SGC.exists_contract_refines hmin.1 {s | ¬ IsCycleSplitAt N h s}
  have hST : (minusSplits N : Set (Split X)) \ {s | ¬ IsCycleSplitAt N h s} = {s | IsCycleSplitAt N h s} := by
    ext s
    exact ⟨fun hs => not_not.1 hs.2, fun hs => ⟨(mem_and_not_isCutSplit hN hBin hLevel hs).1, not_not.2 hs⟩⟩
  have hout' : IsOuterLabelledPlanarSplitsGraph {s | IsCycleSplitAt N h s} G' σ' lab' D' := hST ▸ hout
  -- its frontier edges come from the edges of `Z_C`
  have hfr : ∀ e' ∈ D'.frontierEdges, ι e' ∈ Z.edges ∧ Sym2.map π (ι e') = e' := by
    intro e' he'
    obtain ⟨-, hσι, hmapι⟩ := href.edge e' he'.1
    refine ⟨(hZe _).2 ⟨href.frontier e' he', ?_⟩, hmapι⟩
    rw [hσι]
    exact color_mem hout'.splitNetwork he'.1
  -- so it is frontier-minimal
  have hcountZ : {e | e ∈ Z.edges}.ncard = 4 * (m - 3) := by
    have hset : {e | e ∈ Z.edges} = ↑Z.edges.toFinset := by
      ext e
      rw [List.coe_toFinset]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hZ.edges_nodup, SimpleGraph.Walk.length_edges,
      hZlen]
  have hmin' : IsFrontierMinimal {s | IsCycleSplitAt N h s} G' σ' lab' D' := by
    refine ⟨hout', fun n'' G'' σ'' lab'' D'' h'' => ?_⟩
    have hlow := le_ncard_frontierEdges h''
    rw [compatibleSplits_setOf_isCycleSplitAt hN hBin hLevel hh,
      incompatibleSplits_setOf_isCycleSplitAt hN hBin hLevel hh, Set.ncard_empty, zero_add,
      ncard_setOf_isCycleSplitAt hN hBin hLevel hC hm h4 hO] at hlow
    have hsub : D'.frontierEdges ⊆ Sym2.map π '' {e | e ∈ Z.edges} := fun e' he' =>
      ⟨ι e', (hfr e' he').1, (hfr e' he').2⟩
    calc D'.frontierEdges.ncard ≤ (Sym2.map π '' {e | e ∈ Z.edges}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ {e | e ∈ Z.edges}.ncard := Set.ncard_image_le (Set.toFinite _)
      _ = 4 * (m - 3) := hcountZ
      _ ≤ D''.frontierEdges.ncard := by omega
  -- by Lemma 33 its frontier is an `m`-dart
  obtain ⟨u', c', κ', hdart, hc'e, hκ'⟩ := lemma33_isDartFrontier hN hBin hLevel hC hm h4 hO hmin'
  -- the contraction is injective on `Z_C`, and the dart lifts to `Z_C`
  have hinj : Set.InjOn π {z | z ∈ Z.support} := fun z₁ hz₁ z₂ hz₂ hz =>
    eq_of_forall_reachable hN hBin hLevel hmin hC hm h4 hO (hZaway z₁ hz₁) (hZaway z₂ hz₂)
      fun s hs => reachable_of_map_eq hN hBin hLevel hmin hout href hz hs
  obtain ⟨u, c, hc, hlen, hπc, hcZ, hce⟩ := exists_lift hinj hdart.1 fun e' he' =>
    ⟨ι e', (hfr e' ((hc'e e').1 he')).1, (hfr e' ((hc'e e').1 he')).2⟩
  have hclen : c.length = 4 * (m - 3) := by rw [hlen, hdart.2.1, sum_dartGap h4]
  have hcZe : ∀ e, e ∈ c.edges ↔ e ∈ Z.edges := by
    have hfin : c.edges.toFinset = Z.edges.toFinset := Finset.eq_of_subset_of_card_le
      (fun e he => List.mem_toFinset.2 (hce e (List.mem_toFinset.1 he)))
      (by rw [List.toFinset_card_of_nodup hZ.edges_nodup, List.toFinset_card_of_nodup hc.edges_nodup,
        SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_edges, hZlen, hclen])
    intro e
    rw [← List.mem_toFinset, hfin, List.mem_toFinset]
  -- the corners keep their sides
  have hκπ : ∀ i, ∀ x ∈ cycleBlock N h (b i), π (c.getVert (dartPos m i)) = π (lab x) := fun i x hx => by
    rw [hπc, hdart.2.2 i, hκ' i x hx, href.lab_eq]
  have hκside : ∀ i, ∀ x ∈ cycleBlock N h (b i), ∀ s, IsCycleSplitAt N h s →
      (G.deleteEdges {e | σ e = s}).Reachable (c.getVert (dartPos m i)) (lab x) :=
    fun i x hx s hs => reachable_of_map_eq hN hBin hLevel hmin hout href (hκπ i x hx) hs
  -- the bridge of `X_i` ends at the corner `κ i`
  have hbridge : ∀ (i : Fin m) (sc : Split X), cycleBlock N h (b i) ∈ sc.val →
      ∃ p, G.Adj p (c.getVert (dartPos m i)) ∧ σ s(p, c.getVert (dartPos m i)) = sc ∧
        ∀ x ∈ cycleBlock N h (b i), (G.deleteEdges {e | σ e = sc}).Reachable p (lab x) := by
    intro i sc hic
    obtain ⟨p, q, hpq, hσ, hp, hq⟩ := exists_bridge_ends hN hBin hLevel hmin hC hm h4 hO i hic
    obtain ⟨hqaway, hqside⟩ := bridge_end_sides hN hBin hLevel hmin hC hm h4 hO i hic hpq hσ hp hq
    obtain ⟨x₀, hx₀⟩ := (lemma32_blocks hN hBin hLevel hC hm h4 hO).1 i
    have hqκ : q = c.getVert (dartPos m i) := eq_of_forall_reachable hN hBin hLevel hmin hC hm h4 hO hqaway
      (hZaway _ (hcZ _)) fun s hs => (hqside s hs x₀ hx₀).trans (hκside i x₀ hx₀ s hs).symm
    rw [← hqκ]
    exact ⟨p, hpq, hσ, hp⟩
  -- an edge at a vertex of `Z_C` coloured by a split not of the cycle is the bridge of a block, at its corner
  have hedge : ∀ z ∈ c.support, ∀ v, G.Adj z v → ¬ IsCycleSplitAt N h (σ s(z, v)) →
      ∃ i : Fin m, z = c.getVert (dartPos m i) ∧ cycleBlock N h (b i) ∈ (σ s(z, v)).val := by
    intro z hz v hadj hr
    obtain ⟨e, he, hze⟩ := SimpleGraph.PlaneDrawing.Blocks.exists_mem_edges_of_mem_support c hc.not_nil hz
    have hzaway := hZaway z (mem_support_of_mem ((hcZe e).1 he) hze)
    have hrS := color_mem hnet (G.mem_edgeSet.2 hadj)
    obtain ⟨k, B, hB, hBk⟩ := exists_subset_block hN hBin hLevel hC hm h4 hO (s' := σ s(z, v))
      fun s hs' => (lemma32_compatible hN hBin hLevel hC hm h4 hO).2.2.2 s _ hs' hrS hr
    obtain ⟨sc, hkc, -, -⟩ := exists_isCutSplit_block hN hBin hLevel hC hm h4 hO k
    obtain ⟨hscS, -, -, eb, hebG, hebσ, -, hbS⟩ := block_bridge hN hBin hLevel hmin hC hm h4 hO k hkc
    have hbS' : ∀ e' ∈ G.edgeSet, σ e' = σ eb → e' = eb := fun e' he' hσ => hbS e' he' (hσ.trans hebσ)
    have sep := reachable_iff hnet hscS hkc
    obtain ⟨y₁, hy₁, hr₁⟩ := hzaway k sc hkc
    by_cases hrsc : σ s(z, v) = sc
    · obtain ⟨p, hpκ, hσp, hp⟩ := hbridge k sc hkc
      have h1 : s(z, v) = s(p, c.getVert (dartPos m k)) :=
        (hbS _ (G.mem_edgeSet.2 hadj) hrsc).trans (hbS _ (G.mem_edgeSet.2 hpκ) hσp).symm
      rcases Sym2.eq_iff.1 h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · obtain ⟨x₀, hx₀⟩ := (lemma32_blocks hN hBin hLevel hC hm h4 hO).1 k
        exact absurd (((sep x₀ y₁).1 ((hp x₀ hx₀).symm.trans hr₁)).1 hx₀) hy₁
      · exact ⟨k, rfl, hrsc ▸ hkc⟩
    · obtain ⟨a, ha, hra⟩ := exists_reachable_of_subset hnet hebG hbS' hrS (hebσ ▸ hrsc)
        (by rw [hebσ]; exact hkc) hB hBk hadj rfl
      rw [← deleteEdges_eq_of_unique hbS', hebσ] at hra
      exact absurd (((sep a y₁).1 (hra.trans hr₁)).1 ha) hy₁
  exact ⟨u, c, fun i => c.getVert (dartPos m i), ⟨hc, by rw [hlen, hdart.2.1], fun i => rfl⟩,
    fun e => (hcZe e).trans (hZe e), hκside, hbridge, hedge⟩

end Dart

end Nanuq.T34
