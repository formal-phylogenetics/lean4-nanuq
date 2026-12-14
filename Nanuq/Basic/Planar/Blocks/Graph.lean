module

public import Nanuq.Basic.Planar.Connectivity
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Order.Preorder.Finite

/-!
# Ears and blocks

Diestel, *Graph Theory* (GTM 173), Section 3.1. A 2-connected graph is built from a cycle by adding ears, paths whose
ends lie in the graph built so far and whose other vertices and edges do not (**Proposition 3.1.1**, the direction from
2-connected to built from a cycle, which Proposition 4.2.6 uses). A cycle that meets a maximal 2-connected subgraph in
two vertices lies in it.

## Main definitions

* `SimpleGraph.Blocks.EarBuilt`: the subgraphs built from a cycle by adding ears.

## Main results

* `SimpleGraph.Blocks.earBuilt_top`: **Proposition 3.1.1** (Diestel), the direction used: a 2-connected graph is built
  from a cycle by adding ears.
* `SimpleGraph.Blocks.toSubgraph_le_of_isMaximalTwoConnected`: a cycle with two vertices in a maximal 2-connected
  subgraph lies in it.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace Blocks

/-- A 2-connected graph has no bridge: for an edge `uw` and a third vertex `t`, a path from `u` to `t` avoiding `w`
and a path from `t` to `w` avoiding `u` do not use `uw`. -/
theorem not_isBridge_of_isTwoConnected (hG : G.IsTwoConnected) (u w : V) : ¬ G.IsBridge s(u, w) := by
  obtain ⟨⟨a, b, c, hab, hac, hbc⟩, -, hcut⟩ := hG
  intro hb
  rw [isBridge_iff] at hb
  by_cases huw : u = w
  · subst huw
    exact hb (Reachable.refl _)
  obtain ⟨t, htu, htw⟩ : ∃ t, t ≠ u ∧ t ≠ w := by
    by_contra! h
    have h' : ∀ t, t = u ∨ t = w := fun t => (eq_or_ne t u).elim Or.inl fun ht => Or.inr (h t ht)
    rcases h' a with h1 | h1 <;> rcases h' b with h2 | h2 <;> rcases h' c with h3 | h3 <;> simp_all
  have hadj : ∀ x, x = u ∨ x = w → ∀ {p q : V}, p ≠ x → q ≠ x → G.Adj p q →
      (G.deleteEdges {s(u, w)}).Adj p q := by
    intro x hx p q hp hq hpq
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hpq, ?_⟩
    rcases hx with rfl | rfl <;> tauto
  let f (x : V) (hx : x = u ∨ x = w) : G.induce {x}ᶜ →g G.deleteEdges {s(u, w)} :=
    ⟨Subtype.val, fun {p q} h => hadj x hx p.2 q.2 h⟩
  have r₁ : (G.deleteEdges {s(u, w)}).Reachable u t :=
    ((hcut w).preconnected ⟨u, huw⟩ ⟨t, htw⟩).map (f w (Or.inr rfl))
  have r₂ : (G.deleteEdges {s(u, w)}).Reachable t w :=
    ((hcut u).preconnected ⟨t, htu⟩ ⟨w, Ne.symm huw⟩).map (f u (Or.inl rfl))
  exact hb (r₁.trans r₂)

/-- A 2-connected graph contains a cycle: it has an edge, and no edge is a bridge. -/
private theorem exists_isCycle_of_isTwoConnected (hG : G.IsTwoConnected) : ∃ u, ∃ c : G.Walk u u, c.IsCycle := by
  obtain ⟨a, b, -, hab, -, -⟩ := hG.1
  obtain ⟨p⟩ := hG.2.1.preconnected a b
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ w _ h p =>
    have hb := not_isBridge_of_isTwoConnected hG a w
    rw [isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.2 h)] at hb
    push Not at hb
    obtain ⟨u, c, hc, -⟩ := hb
    exact ⟨u, c, hc⟩

/-- For a vertex `v` of a subgraph `K`, the graph `K - v` is connected iff the subgraph `K.deleteVerts {v}` is. -/
theorem connected_induce_compl_iff {K : G.Subgraph} (v : K.verts) :
    (K.coe.induce {v}ᶜ).Connected ↔ (K.deleteVerts {(v : V)}).Connected := by
  rw [Subgraph.connected_iff']
  let e : K.coe.induce {v}ᶜ ≃g (K.deleteVerts {(v : V)}).coe :=
    { toFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, fun h => y.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, Subgraph.coe_adj, Subgraph.deleteVerts_adj, comap_adj,
          Function.Embedding.subtype_apply]
        exact ⟨fun h => h.2.2.2.2, fun h => ⟨x.1.2, fun hx => x.2 (Subtype.ext hx), y.1.2,
          fun hy => y.2 (Subtype.ext hy), h⟩⟩ }
  exact e.connected_iff

/-- Removing a vertex from the subgraph of a cycle leaves a connected subgraph. -/
theorem connected_deleteVerts_toSubgraph {u : V} {c : G.Walk u u} (hc : c.IsCycle) (v : V) :
    (c.toSubgraph.deleteVerts {v}).Connected := by
  classical
  by_cases hv : v ∈ c.support
  · have key : ∀ c' : G.Walk v v, c'.IsCycle → (c'.toSubgraph.deleteVerts {v}).Connected := by
      intro c' hc'c
      cases c' with
      | nil => exact absurd hc'c Walk.not_isCycle_nil
      | @cons _ w _ h p =>
        have hp : p.IsPath := ((Walk.cons_isCycle_iff p h).1 hc'c).1
        have hpr : p.reverse.IsPath := hp.reverse
        generalize hr : p.reverse = r at hpr
        cases r with
        | nil => exact absurd rfl h.ne
        | @cons _ z _ h' q =>
          have hvq : v ∉ q.support := ((Walk.cons_isPath_iff h' q).1 hpr).2
          have hcs : (Walk.cons h p).toSubgraph =
              G.subgraphOfAdj h ⊔ (G.subgraphOfAdj h' ⊔ q.toSubgraph) := by
            show G.subgraphOfAdj h ⊔ p.toSubgraph = _
            rw [← Walk.toSubgraph_reverse p, hr]
            rfl
          have hverts : ∀ x, x ∈ (Walk.cons h p).toSubgraph.verts ↔ x = v ∨ x ∈ q.support := by
            intro x
            rw [hcs]
            simp only [Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union, Set.mem_insert_iff,
              Set.mem_singleton_iff, Walk.mem_verts_toSubgraph]
            have hwq : w ∈ q.support := q.end_mem_support
            have hzq : z ∈ q.support := q.start_mem_support
            constructor
            · rintro ((h | h) | (h | h) | h)
              · exact Or.inl h
              · exact Or.inr (h ▸ hwq)
              · exact Or.inl h
              · exact Or.inr (h ▸ hzq)
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inr h)
          refine q.toSubgraph_connected.mono ⟨fun x hx => ?_, fun a b hab => ?_⟩ ?_
          · have hx' := (Walk.mem_verts_toSubgraph q).1 hx
            exact ⟨(hverts x).2 (Or.inr hx'), fun h => hvq (Set.mem_singleton_iff.1 h ▸ hx')⟩
          · rw [Subgraph.deleteVerts_adj]
            have ha := (Walk.mem_verts_toSubgraph q).1 (q.toSubgraph.edge_vert hab)
            have hb := (Walk.mem_verts_toSubgraph q).1 (q.toSubgraph.edge_vert hab.symm)
            refine ⟨(hverts a).2 (Or.inr ha), fun h => hvq (Set.mem_singleton_iff.1 h ▸ ha),
              (hverts b).2 (Or.inr hb), fun h => hvq (Set.mem_singleton_iff.1 h ▸ hb), ?_⟩
            rw [hcs]
            exact Or.inr (Or.inr hab)
          · ext x
            rw [Subgraph.deleteVerts_verts, Set.mem_sdiff, hverts, Walk.mem_verts_toSubgraph,
              Set.mem_singleton_iff]
            constructor
            · intro hx
              exact ⟨Or.inr hx, fun h => hvq (h ▸ hx)⟩
            · rintro ⟨h | h, hne⟩
              · exact absurd h hne
              · exact h
    rw [← Walk.toSubgraph_rotate c hv]
    exact key _ (hc.rotate hv)
  · have : c.toSubgraph.deleteVerts {v} = c.toSubgraph := by
      rw [← Subgraph.deleteVerts_inter_verts_left_eq]
      convert Subgraph.deleteVerts_empty
      ext x
      simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx rfl
      exact hv hx
    rw [this]
    exact c.toSubgraph_connected

end Blocks

/-- Removing a vertex from a 2-connected subgraph leaves a connected subgraph. -/
theorem Subgraph.connected_deleteVerts_of_isTwoConnected {B : G.Subgraph} (hB : B.coe.IsTwoConnected) (v : V) :
    (B.deleteVerts {v}).Connected := by
  by_cases hv : v ∈ B.verts
  · exact (Blocks.connected_induce_compl_iff ⟨v, hv⟩).1 (hB.2.2 ⟨v, hv⟩)
  · have : B.deleteVerts {v} = B := by
      rw [← Subgraph.deleteVerts_inter_verts_left_eq]
      convert Subgraph.deleteVerts_empty
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx rfl
      exact hv hx
    rw [this]
    exact Subgraph.connected_iff'.2 hB.2.1

namespace Blocks

/-- Deleting vertices from a union of subgraphs deletes them from each. -/
private theorem deleteVerts_sup (H K : G.Subgraph) (s : Set V) :
    (H ⊔ K).deleteVerts s = H.deleteVerts s ⊔ K.deleteVerts s := by
  ext
  · simp [Set.union_sdiff_distrib]
  · simp only [Subgraph.deleteVerts_adj, Subgraph.sup_adj, Subgraph.verts_sup, Set.mem_union]
    constructor
    · rintro ⟨-, hu, -, hv, h | h⟩
      · exact Or.inl ⟨H.edge_vert h, hu, H.edge_vert h.symm, hv, h⟩
      · exact Or.inr ⟨K.edge_vert h, hu, K.edge_vert h.symm, hv, h⟩
    · rintro (⟨h1, hu, h2, hv, h⟩ | ⟨h1, hu, h2, hv, h⟩)
      · exact ⟨Or.inl h1, hu, Or.inl h2, hv, Or.inl h⟩
      · exact ⟨Or.inr h1, hu, Or.inr h2, hv, Or.inr h⟩

/-- A cycle that meets a maximal 2-connected subgraph `B` in two vertices lies in `B`: with the cycle, `B` stays
2-connected, since removing a vertex leaves `B` and the cycle connected and meeting in one of the two vertices. -/
theorem toSubgraph_le_of_isMaximalTwoConnected {B : G.Subgraph} (hB : B.IsMaximalTwoConnected) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (haB : a ∈ B.verts)
    (hbB : b ∈ B.verts) (hab : a ≠ b) : c.toSubgraph ≤ B := by
  classical
  set B' := B ⊔ c.toSubgraph
  have hle : B ≤ B' := le_sup_left
  suffices h2 : B'.coe.IsTwoConnected by
    rw [← hB.2 B' hle h2]
    exact le_sup_right
  obtain ⟨⟨x, y, z, hxy, hxz, hyz⟩, hconn, -⟩ := hB.1
  refine ⟨⟨⟨x, hle.1 x.2⟩, ⟨y, hle.1 y.2⟩, ⟨z, hle.1 z.2⟩, fun h => hxy (Subtype.ext (Subtype.mk.inj h)),
    fun h => hxz (Subtype.ext (Subtype.mk.inj h)), fun h => hyz (Subtype.ext (Subtype.mk.inj h))⟩, ?_, ?_⟩
  · refine Subgraph.connected_iff'.1 (Subgraph.connected_sup (Subgraph.connected_iff'.2 hconn).preconnected
      c.toSubgraph_connected.preconnected ⟨a, haB, (Walk.mem_verts_toSubgraph c).2 ha⟩)
  · intro v
    rw [connected_induce_compl_iff, deleteVerts_sup]
    have h₁ := Subgraph.connected_deleteVerts_of_isTwoConnected hB.1 v
    have h₂ := connected_deleteVerts_toSubgraph hc v
    have key : ∀ w, w ∈ c.support → w ∈ B.verts → w ≠ v →
        ((B.deleteVerts {(v : V)}) ⊔ (c.toSubgraph.deleteVerts {(v : V)})).Connected := fun w hw hwB hwv =>
      Subgraph.connected_sup h₁.preconnected h₂.preconnected
        ⟨w, ⟨hwB, hwv⟩, (Walk.mem_verts_toSubgraph c).2 hw, hwv⟩
    by_cases hav : a = v
    · exact key b hb hbB (fun h => hab (hav.trans h.symm))
    · exact key a ha haB hav

/-! ### Ear decompositions -/

/-- The subgraphs of `G` built from a cycle by adding ears (Diestel, Proposition 3.1.1): an ear of `H` is a path
between two distinct vertices of `H` whose other vertices and whose edges are not in `H`. -/
inductive EarBuilt : G.Subgraph → Prop
  | cycle {u : V} (c : G.Walk u u) : c.IsCycle → EarBuilt c.toSubgraph
  | ear {H : G.Subgraph} {x y : V} (P : G.Walk x y) : EarBuilt H → P.IsPath → x ≠ y → x ∈ H.verts →
      y ∈ H.verts → (∀ v ∈ P.support, v ∈ H.verts → v = x ∨ v = y) → (∀ e ∈ P.edges, e ∉ H.edgeSet) →
      EarBuilt (H ⊔ P.toSubgraph)

/-- A subgraph built from a cycle has two distinct vertices. -/
private theorem EarBuilt.exists_ne {H : G.Subgraph} (hH : EarBuilt H) : ∃ a ∈ H.verts, ∃ b ∈ H.verts, a ≠ b := by
  induction hH with
  | cycle c hc =>
    cases c with
    | nil => exact absurd hc Walk.not_isCycle_nil
    | @cons _ w _ h p =>
      exact ⟨_, Walk.start_mem_verts_toSubgraph _, w, (Walk.mem_verts_toSubgraph _).2 (by simp), h.ne⟩
  | ear P _ _ _ _ _ _ _ ih =>
    obtain ⟨a, ha, b, hb, hab⟩ := ih
    exact ⟨a, Or.inl ha, b, Or.inl hb, hab⟩

/-- Along a path to a vertex of `S`, the first vertex of `S`: a path from the start to a vertex `c` of `S`, through
vertices of the given one, meeting `S` only in `c`. -/
private theorem exists_isPath_first (S : Set V) {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hb : b ∈ S) :
    ∃ c ∈ S, ∃ q : G.Walk a c, q.IsPath ∧ q.support ⊆ p.support ∧ ∀ v ∈ q.support, v ∈ S → v = c := by
  induction p with
  | nil =>
    exact ⟨_, hb, Walk.nil, Walk.IsPath.nil, List.Subset.refl _, fun v hv _ => by simpa using hv⟩
  | @cons a a' b h p ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, Walk.nil, Walk.IsPath.nil, by simp, fun v hv _ => by simpa using hv⟩
    obtain ⟨c, hc, q, hq, hqp, hqS⟩ := ih hp.of_cons hb
    have hap : a ∉ p.support := ((Walk.cons_isPath_iff h p).1 hp).2
    refine ⟨c, hc, Walk.cons h q, (Walk.cons_isPath_iff h q).2 ⟨hq, fun h' => hap (hqp h')⟩, ?_, ?_⟩
    · rw [Walk.support_cons, Walk.support_cons]
      exact List.cons_subset_cons _ hqp
    · intro v hv hvS
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact absurd hvS ha
      · exact hqS v hv hvS

/-- A walk from a vertex outside `S` to a vertex of `S` has an edge from outside `S` into `S`. -/
private theorem exists_adj_of_walk (S : Set V) {a b : V} (p : G.Walk a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ x ∉ S, ∃ y ∈ S, G.Adj x y := by
  induction p with
  | nil => exact absurd hb ha
  | @cons a a' b h p ih =>
    by_cases ha' : a' ∈ S
    · exact ⟨a, ha, a', ha', h⟩
    · exact ih ha' hb

/-- If only the end `c` of a walk `q` is a vertex of `H`, no edge of `q` is an edge of `H`. -/
private theorem notMem_edgeSet_of_support {H : G.Subgraph} {a c : V} (q : G.Walk a c)
    (hq : ∀ v ∈ q.support, v ∈ H.verts → v = c) : ∀ e ∈ q.edges, e ∉ H.edgeSet := by
  intro e he heH
  induction e using Sym2.ind with
  | _ x y =>
    have hx := q.fst_mem_support_of_mem_edges he
    have hy := q.snd_mem_support_of_mem_edges he
    have hxy : x ≠ y := (q.adj_of_mem_edges he).ne
    have hxc := hq x hx (H.edge_vert heH)
    have hyc := hq y hy (H.edge_vert (H.adj_symm heH))
    exact hxy (hxc.trans hyc.symm)

/-- **Proposition 3.1.1** (Diestel), the direction used: a 2-connected graph is built from a cycle by adding ears.
Diestel's proposition is an equivalence; Proposition 4.2.6 uses this direction only.

Diestel's proof: `G` contains a cycle, so it has a maximal subgraph `H` built from a cycle by adding ears. An edge of
`G` between two vertices of `H` that is not in `H` would be an ear, so `H` is induced. If `H ≠ G`, then by the
connectedness of `G` there is an edge `vw` with `v ∉ H` and `w ∈ H`; as `G` is 2-connected, `G - w` contains a path
`P` from `v` to `H`, and `wvP` is an ear of `H`, contradicting the maximality of `H`. -/
theorem earBuilt_top [Finite V] (hG : G.IsTwoConnected) : EarBuilt (⊤ : G.Subgraph) := by
  classical
  obtain ⟨u, c, hc⟩ := exists_isCycle_of_isTwoConnected hG
  obtain ⟨H, hH, hmax⟩ := Set.Finite.exists_maximal (s := {H : G.Subgraph | EarBuilt H}) (Set.toFinite _)
    ⟨_, EarBuilt.cycle c hc⟩
  have hH : EarBuilt H := hH
  -- an ear of `H` contradicts maximality
  have hno : ∀ {x y : V} (P : G.Walk x y), P.IsPath → x ≠ y → x ∈ H.verts → y ∈ H.verts →
      (∀ v ∈ P.support, v ∈ H.verts → v = x ∨ v = y) → (∀ e ∈ P.edges, e ∉ H.edgeSet) → False := by
    intro x y P hP hxy hx hy hs he
    have h1 := hmax (EarBuilt.ear P hH hP hxy hx hy hs he) le_sup_left
    cases P with
    | nil => exact hxy rfl
    | @cons _ w _ h p =>
      have : s(x, w) ∈ (H ⊔ (Walk.cons h p).toSubgraph).edgeSet := by
        rw [Subgraph.edgeSet_sup]
        exact Or.inr ((Walk.mem_edges_toSubgraph _).2 (by simp))
      exact he _ (by simp) (Subgraph.edgeSet_mono h1 this)
  -- `H` is induced
  have hind : ∀ {x y : V}, x ∈ H.verts → y ∈ H.verts → G.Adj x y → H.Adj x y := by
    intro x y hx hy hxy
    by_contra hn
    refine hno (Walk.cons hxy Walk.nil) ?_ hxy.ne hx hy ?_ ?_
    · simp [hxy.ne]
    · intro v hv _
      simpa using hv
    · intro e he
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact hn
  -- `H` contains every vertex
  have hall : ∀ v, v ∈ H.verts := by
    by_contra! hv
    obtain ⟨v₀, hv₀⟩ := hv
    obtain ⟨h₀, hh₀, -⟩ := hH.exists_ne
    obtain ⟨p⟩ := hG.2.1.preconnected v₀ h₀
    obtain ⟨v, hv, w, hw, hvw⟩ := exists_adj_of_walk H.verts p hv₀ hh₀
    obtain ⟨a, ha, b, hb, hab⟩ := hH.exists_ne
    obtain ⟨t, ht, htw⟩ : ∃ t ∈ H.verts, t ≠ w := by
      by_cases haw : a = w
      · exact ⟨b, hb, fun h => hab (haw.trans h.symm)⟩
      · exact ⟨a, ha, haw⟩
    obtain ⟨r⟩ := (hG.2.2 w).preconnected ⟨v, hvw.ne⟩ ⟨t, htw⟩
    obtain ⟨r', hr'w⟩ : ∃ r' : G.Walk v t, w ∉ r'.support := by
      have h1 : w ∉ (r.map (Embedding.induce {w}ᶜ).toHom).support := by
        rw [Walk.support_map, List.mem_map]
        rintro ⟨x, -, hx⟩
        exact x.2 hx
      exact ⟨_, h1⟩
    obtain ⟨c', hc', q, hq, hqs, hqS⟩ := exists_isPath_first H.verts r'.bypass r'.bypass_isPath ht
    have hwq : w ∉ q.support := fun h => hr'w (r'.support_bypass_subset_support (hqs h))
    refine hno (Walk.cons hvw.symm q) ((Walk.cons_isPath_iff _ q).2 ⟨hq, hwq⟩)
      (fun h => hwq (h ▸ q.end_mem_support)) hw hc' ?_ ?_
    · intro x hx hxH
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (hqS x hx hxH)
    · intro e he
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact fun h => hv (H.edge_vert (H.adj_symm h))
      · exact notMem_edgeSet_of_support q hqS e he
  have htop : H = ⊤ := by
    ext x y
    · simp [hall x]
    · simp only [Subgraph.top_adj]
      exact ⟨H.adj_sub, hind (hall x) (hall y)⟩
  rw [← htop]
  exact hH

/-! ### Cycles and paths -/

/-- The start of a path is not among its later vertices. -/
private theorem notMem_support_tail {a b : V} {p : G.Walk a b} (hp : p.IsPath) : a ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← Walk.cons_tail_support, List.nodup_cons] at h
  exact h.1

/-- Two paths from `x` to `y` that meet only in `x` and `y`, the second with an edge that the first lacks, form a
cycle. -/
theorem isCycle_append_reverse {x y : V} (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath)
    (hpq : ∀ w ∈ p.support, w ∈ q.support → w = x ∨ w = y) (he : ∃ e ∈ q.edges, e ∉ p.edges) :
    (p.append q.reverse).IsCycle := by
  refine hp.isCycle_append hq.reverse ?_ ?_
  · intro w hw₁ hw₂
    have hw₁' : w ∈ p.support := List.mem_of_mem_tail hw₁
    have hw₂' : w ∈ q.support := by
      have := List.mem_of_mem_tail hw₂
      rwa [Walk.support_reverse, List.mem_reverse] at this
    rcases hpq w hw₁' hw₂' with rfl | rfl
    · exact notMem_support_tail hp hw₁
    · exact notMem_support_tail hq.reverse hw₂
  · by_contra h
    push Not at h
    rw [Walk.length_reverse] at h
    have h1 : ∀ r : G.Walk x y, r.length ≤ 1 → r.edges ⊆ [s(x, y)] := by
      intro r hr
      cases r with
      | nil => simp
      | cons h r' =>
        cases r' with
        | nil => simp
        | cons _ _ => simp at hr
    obtain ⟨e, he, hep⟩ := he
    have hep' : e ∈ p.edges := by
      have h2 := h1 q h.2 he
      rw [List.mem_singleton] at h2
      subst h2
      cases p with
      | nil => exact absurd (q.adj_of_mem_edges he) G.irrefl
      | cons h' p' =>
        cases p' with
        | nil => simp
        | cons _ _ => simp at h
    exact hep hep'

end Blocks

/-- A cycle through two distinct vertices `x` and `y` is the union of two paths from `x` to `y` that meet only in `x`
and `y` and have no common edge. -/
theorem exists_split_cycle {u : V} {C : G.Walk u u} (hC : C.IsCycle) {x y : V} (hx : x ∈ C.support)
    (hy : y ∈ C.support) (hxy : x ≠ y) :
    ∃ C₁ C₂ : G.Walk x y, C₁.IsPath ∧ C₂.IsPath ∧ C₁.toSubgraph ⊔ C₂.toSubgraph = C.toSubgraph ∧
      (∀ w ∈ C₁.support, w ∈ C₂.support → w = x ∨ w = y) ∧ ∀ e ∈ C₁.edges, e ∉ C₂.edges := by
  classical
  set c' := C.rotate x hx
  have hc' : c'.IsCycle := hC.rotate hx
  have hsub : c'.toSubgraph = C.toSubgraph := Walk.toSubgraph_rotate C hx
  have hy' : y ∈ c'.support := by
    rw [← Walk.mem_verts_toSubgraph, hsub, Walk.mem_verts_toSubgraph]
    exact hy
  set C₁ := c'.takeUntil y hy'
  set C₂' := c'.dropUntil y hy'
  have hspec : C₁.append C₂' = c' := c'.take_spec hy'
  have hC₁ : C₁.IsPath := hc'.isPath_takeUntil hy'
  have hC₁n : ¬ C₁.Nil := Walk.not_nil_of_ne hxy
  have hcyc : (C₁.append C₂').IsCycle := hspec ▸ hc'
  have hC₂' : C₂'.IsPath := hcyc.isPath_of_append_right hC₁n
  refine ⟨C₁, C₂'.reverse, hC₁, hC₂'.reverse, ?_, ?_, ?_⟩
  · rw [Walk.toSubgraph_reverse, ← Walk.toSubgraph_append, hspec, hsub]
  · intro w hw₁ hw₂
    rw [Walk.support_reverse, List.mem_reverse] at hw₂
    by_contra hne
    push Not at hne
    have hnd := hcyc.support_nodup
    rw [Walk.tail_support_append, List.nodup_append'] at hnd
    have h₁ : w ∈ C₁.support.tail := by
      rw [← Walk.cons_tail_support, List.mem_cons] at hw₁
      exact hw₁.resolve_left hne.1
    have h₂ : w ∈ C₂'.support.tail := by
      rw [← Walk.cons_tail_support, List.mem_cons] at hw₂
      exact hw₂.resolve_left hne.2
    exact hnd.2.2 h₁ h₂
  · intro e he₁ he₂
    rw [Walk.edges_reverse, List.mem_reverse] at he₂
    have hnd := hcyc.edges_nodup
    rw [Walk.edges_append, List.nodup_append'] at hnd
    exact hnd.2.2 he₁ he₂

end SimpleGraph
