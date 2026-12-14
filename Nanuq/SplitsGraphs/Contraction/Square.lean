module

public import Nanuq.SplitsGraphs.PlaneSplitsGraph
public import Nanuq.Basic.Planar.Bridge
public import Nanuq.SplitsGraphs.Contraction.Isometric

/-!
# A square of two colours bounds a face

In an outer-labelled planar splits graph, a square `a-b-b'-a'` whose edges `aa'` and `bb'` have one colour and whose
edges `ab` and `a'b'` have another bounds a face: the bounded region of its polygon (the Jordan curve theorem,
`Polygon.IsSimple.regions_compl`) holds no vertex and no edge. This is what makes the parallel edges that contracting a
colour creates bound digons (`CombinatorialMap.sameFace_delete_of_digon`).

## The argument

The argument is ours. Suppose a vertex lies inside the square. A walk from it to the square reaches the square along an
edge `z'q` from a vertex `z'` inside to a vertex `q` of the square, since an edge from an inner vertex to a vertex off
the square is drawn inside (its arc is connected and misses the square). The colour `r` of `z'q` is neither colour of
the square, because a colour class is a matching (`Nanuq.SGC.color_ne_of_adj_adj`). Deleting the edges of colour `r`
separates `z'` from `q` (`Nanuq.SGC.not_reachable`) and leaves every vertex with one of them
(`Nanuq.SGC.reachable_or`); the split `r` has taxa on both sides, so a labelled vertex stays with `z'`. A walk from
`z'` to it without the colour `r` stays inside the square until it meets the square, which stays with `q`; and a
labelled vertex lies on the frontier of the outer face, outside the square. Either way `z'` would be joined to `q`.

With no vertex inside, no edge is inside either (the square has no chord, the graph being bipartite), so the inside is
a face, the face on the right of one dart of each edge of the square (`SimpleGraph.PlaneDrawing.arc_subset_frontier_iff`)
and of no other dart; it is bounded, so it is not the outer face.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace Nanuq.SGC

open SimpleGraph External.HusonRuppScornavacca2010 PlaneGraphAux

variable {W : Type*} {G : SimpleGraph W} (D : G.PlaneDrawing)

/-! ### The point set of a walk -/

/-- A vertex whose point lies on the arc of an edge is an end of the edge. -/
theorem mem_of_pos_mem_carrier {e : Sym2 W} (he : e ∈ G.edgeSet) {v : W} (hv : D.pos v ∈ (D.arc e).carrier) :
    v ∈ e := by
  have hse : D.pos v ∈ ({(D.arc e).start, (D.arc e).finish} : Set ℂ) := by
    by_contra h
    exact D.pos_notMem_inner e he v ⟨hv, h⟩
  have hm : D.pos v ∈ e.map D.pos := by
    rw [D.map_eq e he, Sym2.mem_iff]
    simpa using hse
  obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.1 hm
  rwa [← D.pos_injective hwv]

/-- The arc of an edge is its interior and the points of its ends. -/
theorem carrier_subset_inner_union {u v : W} (he : G.Adj u v) :
    (D.arc s(u, v)).carrier ⊆ (D.arc s(u, v)).inner ∪ {D.pos u, D.pos v} := by
  intro y hy
  by_cases hi : y ∈ (D.arc s(u, v)).inner
  · exact Or.inl hi
  · right
    have hse : y ∈ ({(D.arc s(u, v)).start, (D.arc s(u, v)).finish} : Set ℂ) := by
      by_contra h
      exact hi ⟨hy, h⟩
    have hm := D.map_eq s(u, v) (G.mem_edgeSet.2 he)
    simp only [Sym2.map_mk] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hse ⊢
    rcases Sym2.eq_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto

variable {a₀ a₁ : W} (c : G.Walk a₀ a₁)

/-- The point set of a walk is closed. -/
theorem isClosed_walkPoints [Finite W] : IsClosed (D.subgraphPoints c.toSubgraph) := by
  refine IsClosed.union ?_ ?_
  · exact (Set.toFinite _).image _ |>.isClosed
  · exact (Set.toFinite _).isClosed_biUnion fun e _ => (D.arc e).isCompact_carrier.isClosed

/-- The point set of a walk lies in the drawing. -/
theorem walkPoints_subset : D.subgraphPoints c.toSubgraph ⊆ D.points := by
  rintro y (⟨v, -, rfl⟩ | hy)
  · exact Or.inl ⟨v, rfl⟩
  · obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
    exact Or.inr (mem_iUnion₂.2 ⟨e, c.toSubgraph.edgeSet_subset he, hy⟩)

/-- The point of a vertex lies on a walk iff the vertex does. -/
theorem pos_mem_walkPoints_iff {v : W} : D.pos v ∈ D.subgraphPoints c.toSubgraph ↔ v ∈ c.support := by
  constructor
  · rintro (⟨w, hw, hwv⟩ | hy)
    · rw [← D.pos_injective hwv]
      exact (Walk.mem_verts_toSubgraph c).1 hw
    · obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
      rw [Walk.mem_edges_toSubgraph] at he
      exact Walk.mem_support_of_mem_edges he (mem_of_pos_mem_carrier D (c.edges_subset_edgeSet he) hy)
  · intro hv
    exact Or.inl ⟨v, (Walk.mem_verts_toSubgraph c).2 hv, rfl⟩

/-- The arc of an edge of a walk lies in its point set. -/
theorem carrier_subset_walkPoints {e : Sym2 W} (he : e ∈ c.edges) :
    (D.arc e).carrier ⊆ D.subgraphPoints c.toSubgraph :=
  fun _ hy => Or.inr (mem_iUnion₂.2 ⟨e, (Walk.mem_edges_toSubgraph _).2 he, hy⟩)

/-- The interior of an edge off a walk misses the point set of the walk. -/
theorem disjoint_inner_walkPoints {e : Sym2 W} (he : e ∈ G.edgeSet) (hec : e ∉ c.edges) :
    Disjoint (D.arc e).inner (D.subgraphPoints c.toSubgraph) := by
  rw [Set.disjoint_left]
  rintro y hy (⟨v, -, rfl⟩ | hy')
  · exact D.pos_notMem_inner e he v hy
  · obtain ⟨e', he', hy'⟩ := mem_iUnion₂.1 hy'
    rw [Walk.mem_edges_toSubgraph] at he'
    exact (D.disjoint_inner e he e' (c.edges_subset_edgeSet he') (fun h => hec (h ▸ he'))).le_bot ⟨hy, hy'⟩

/-- The arc of an edge with no end on a walk misses the point set of the walk. -/
theorem disjoint_carrier_walkPoints {u v : W} (huv : G.Adj u v) (hu : u ∉ c.support) (hv : v ∉ c.support) :
    Disjoint (D.arc s(u, v)).carrier (D.subgraphPoints c.toSubgraph) := by
  rw [Set.disjoint_left]
  intro y hy hyC
  rcases carrier_subset_inner_union D huv hy with hi | hy
  · refine (disjoint_inner_walkPoints D c huv fun h => hu ?_).le_bot ⟨hi, hyC⟩
    exact Walk.mem_support_of_mem_edges h (Sym2.mem_mk_left u v)
  · rcases hy with rfl | rfl
    · exact hu ((pos_mem_walkPoints_iff D c).1 hyC)
    · exact hv ((pos_mem_walkPoints_iff D c).1 hyC)

variable {R : Set ℂ}

/-- An edge from a vertex in a region of the complement of a walk to a vertex off the walk is drawn in the region. -/
theorem pos_mem_of_adj (hR : R ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions) {u v : W} (huv : G.Adj u v)
    (hu : D.pos u ∈ R) (hv : v ∉ c.support) : D.pos v ∈ R := by
  have hu' : u ∉ c.support := fun h => subset_compl_of_mem_regions hR hu ((pos_mem_walkPoints_iff D c).2 h)
  have hsub := subset_of_mem_regions hR (D.arc s(u, v)).isPathConnected_carrier.isConnected.isPreconnected
    (Set.disjoint_left.1 (disjoint_carrier_walkPoints D c huv hu' hv))
    ⟨D.pos u, D.pos_mem_carrier (G.mem_edgeSet.2 huv) (Sym2.mem_mk_left u v), hu⟩
  exact hsub (D.pos_mem_carrier (G.mem_edgeSet.2 huv) (Sym2.mem_mk_right u v))

/-- A walk of a subgraph from a vertex in a region of the complement of a walk `c` either ends in the region or leaves
it along an edge to a vertex of `c`. -/
theorem escape (hR : R ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions) {H : SimpleGraph W} (hH : H ≤ G) {u v : W}
    (p : H.Walk u v) (hu : D.pos u ∈ R) :
    D.pos v ∈ R ∨ ∃ z q, D.pos z ∈ R ∧ q ∈ c.support ∧ H.Adj z q ∧ H.Reachable u z := by
  induction p with
  | nil => exact Or.inl hu
  | @cons u w v hadj p ih =>
    by_cases hw : w ∈ c.support
    · exact Or.inr ⟨u, w, hu, hw, hadj, Reachable.refl _⟩
    · rcases ih (pos_mem_of_adj D c hR (hH hadj) hu hw) with h | ⟨z, q, hz, hq, hzq, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, q, hz, hq, hzq, hadj.reachable.trans hr⟩

variable [Finite W]

/-- A bounded region of the complement of a walk misses the frontier vertices. -/
theorem pos_notMem_of_frontierVerts (hR : R ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions) (hRb : Bornology.IsBounded R)
    {v : W} (hv : v ∈ D.frontierVerts) : D.pos v ∉ R := by
  set C := D.subgraphPoints c.toSubgraph
  have hO := D.outerFace_mem_faces
  have hOC : D.outerFace ⊆ Cᶜ := fun y hy hyC =>
    subset_compl_of_mem_regions hO hy (walkPoints_subset D c hyC)
  have hdis : Disjoint D.outerFace R := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    exact D.not_isBounded_outerFace (hRb.subset (subset_of_mem_regions hR (isPreconnected_of_mem_regions hO)
      hOC hne))
  have hcl := hdis.closure_left (isOpen_of_mem_regions (isClosed_walkPoints D c) hR)
  exact fun h => Set.disjoint_left.1 hcl (frontier_subset_closure hv) h

/-- A region of the complement of a walk without chords, with no vertex in it, is a face. -/
theorem mem_faces_of_forall (hR : R ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions) (hv : ∀ v, D.pos v ∉ R)
    (hchord : ∀ u v, u ∈ c.support → v ∈ c.support → G.Adj u v → s(u, v) ∈ c.edges) : R ∈ D.faces := by
  set C := D.subgraphPoints c.toSubgraph
  have hCc := isClosed_walkPoints D c
  have hRC : R ⊆ Cᶜ := subset_compl_of_mem_regions hR
  -- no point of the drawing lies in `R`
  have hRP : R ⊆ D.pointsᶜ := by
    rintro y hyR (⟨v, rfl⟩ | hy)
    · exact hv v hyR
    obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
    induction e using Sym2.ind with
    | h u w =>
    by_cases hec : s(u, w) ∈ c.edges
    · exact hRC hyR (carrier_subset_walkPoints D c hec hy)
    rcases carrier_subset_inner_union D he hy with hi | hy'
    · have hsub := subset_of_mem_regions hR (isPreconnected_inner _)
        (Set.disjoint_left.1 (disjoint_inner_walkPoints D c he hec)) ⟨y, hi, hyR⟩
      have hcl : (D.arc s(u, w)).carrier ⊆ closure R :=
        (carrier_subset_closure_inner _).trans (closure_mono hsub)
      have hend : ∀ x ∈ s(u, w), x ∈ c.support := by
        intro x hx
        have hxc := hcl (D.pos_mem_carrier he hx)
        by_contra hxs
        have hxC : D.pos x ∉ C := fun h => hxs ((pos_mem_walkPoints_iff D c).1 h)
        exact hv x (closure_inter_compl_subset hCc hR ⟨hxc, hxC⟩)
      exact hec (hchord u w (hend u (Sym2.mem_mk_left u w)) (hend w (Sym2.mem_mk_right u w)) he)
    · rcases hy' with rfl | rfl
      · exact hv u hyR
      · exact hv w hyR
  obtain ⟨y, hy⟩ := nonempty_of_mem_regions hR
  have hF : connectedComponentIn D.pointsᶜ y ∈ D.faces := connectedComponentIn_mem_regions (hRP hy)
  have h1 : R ⊆ connectedComponentIn D.pointsᶜ y :=
    (isPreconnected_of_mem_regions hR).subset_connectedComponentIn hy hRP
  have h2 : connectedComponentIn D.pointsᶜ y ⊆ R := by
    refine subset_of_mem_regions hR isPreconnected_connectedComponentIn ?_ ⟨y, mem_connectedComponentIn (hRP hy), hy⟩
    intro z hz hzC
    exact connectedComponentIn_subset _ _ hz (walkPoints_subset D c hzC)
  rw [h1.antisymm h2]
  exact hF

/-- The darts with a face `F` bounded by the point set of a walk on their right are darts of edges of the walk. -/
theorem mem_edges_of_dartFace_eq {F : Set ℂ} (hF : F ∈ D.faces) (hfr : frontier F = D.subgraphPoints c.toSubgraph)
    {d : G.Dart} (hd : D.dartFace d = F) : d.edge ∈ c.edges := by
  by_contra hdc
  have hsub := (D.arc_subset_frontier_iff hF d).2 (Or.inl hd)
  rw [hfr] at hsub
  obtain ⟨y, hy⟩ := inner_nonempty (D.arc d.edge)
  exact (disjoint_inner_walkPoints D c d.edge_mem hdc).le_bot ⟨hy, hsub (inner_subset_carrier _ hy)⟩

/-- Each edge of a walk bounding a face `F` has a dart with `F` on its right. -/
theorem exists_dartFace_eq_of_mem_edges {F : Set ℂ} (hF : F ∈ D.faces)
    (hfr : frontier F = D.subgraphPoints c.toSubgraph) {e : Sym2 W} (he : e ∈ c.edges) :
    ∃ d : G.Dart, d.edge = e ∧ D.dartFace d = F := by
  have he' := c.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | h u v =>
  set d : G.Dart := ⟨(u, v), he'⟩
  have hsub : (D.arc d.edge).carrier ⊆ frontier F := by
    rw [hfr]
    exact carrier_subset_walkPoints D c he
  rcases (D.arc_subset_frontier_iff hF d).1 hsub with h | h
  · exact ⟨d, rfl, h⟩
  · exact ⟨d.symm, by rw [Dart.edge_symm]; rfl, h⟩

/-- The two darts of an edge of a cycle of a connected plane graph have different faces on their right. -/
theorem dartFace_ne_symm (hG : G.Connected) {u : W} {c : G.Walk u u} (hc : c.IsCycle) {d : G.Dart}
    (hd : d.edge ∈ c.edges) : D.dartFace d ≠ D.dartFace d.symm := by
  intro h
  have hsf := (D.dartFace_eq_dartFace_iff hG d d.symm).1 h
  have hbr := (D.rotationSystem.isBridge_iff_sameFace D.isPlanar_rotationSystem d).2 hsf
  exact (isBridge_iff_forall_cycle_notMem d.edge_mem).1 hbr c hc hd

/-! ### The square -/

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Nanuq.Split X)} {σ : Sym2 W → Nanuq.Split X}
  {lab : X → W}

/-- The sides of a split of Huson, Rupp and Scornavacca are nonempty: a side and the other side. -/
theorem exists_mem_notMem_of_mem {r : External.HusonRuppScornavacca2010.Split X} {A : Finset X} (hA : A ∈ r.val) :
    (∃ x, x ∈ A) ∧ ∃ y, y ∉ A := by
  obtain ⟨A₀, h1, h2, h3⟩ := r.property
  rw [h3, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h2
    exact ⟨⟨x, hx⟩, y, Finset.mem_compl.1 hy⟩
  · obtain ⟨x, hx⟩ := h2
    obtain ⟨y, hy⟩ := h1
    exact ⟨⟨x, hx⟩, y, by simpa using hy⟩

variable {D}

/-- **No vertex lies inside a square of two colours** of an outer-labelled planar splits graph: the argument of the
module docstring. -/
theorem pos_notMem_inside (h : Nanuq.IsOuterLabelledPlanarSplitsGraph S G σ lab D) {a b a' b' : W}
    (hab : G.Adj a b) (haa : G.Adj a a') (hbb : G.Adj b b') (hab' : G.Adj a' b')
    (hs : σ s(a, a') = σ s(b, b')) (hne : σ s(a, b) ≠ σ s(a, a')) {c : G.Walk a a}
    (hcs : ∀ v, v ∈ c.support ↔ v = a ∨ v = b ∨ v = b' ∨ v = a')
    (hce : ∀ e, e ∈ c.edges ↔ e = s(a, b) ∨ e = s(b, b') ∨ e = s(b', a') ∨ e = s(a', a))
    (hR : R ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions) (hRb : Bornology.IsBounded R) (z : W) : D.pos z ∉ R := by
  intro hz
  set κ := Nanuq.splitToHRS ∘ σ
  have hN := h.splitNetwork
  have hc := hN.connected
  have hb := hN.bipartite
  have hi : IsIsometricColoring G κ := hN.isometric
  have hκ : ∀ e e', κ e = κ e' ↔ σ e = σ e' := fun e e' => Nanuq.splitToHRS.injective.eq_iff
  set C := D.subgraphPoints c.toSubgraph
  have hnotC : ∀ v, D.pos v ∈ R → v ∉ c.support := fun v hv hvs =>
    subset_compl_of_mem_regions hR hv ((pos_mem_walkPoints_iff D c).2 hvs)
  -- the edge `z'q` along which a walk from `z` to `a` reaches the square
  obtain ⟨p⟩ := hc.preconnected z a
  rcases escape D c hR le_rfl p hz with ha | ⟨z', q, hz', hq, hzq, -⟩
  · exact hnotC a ha ((hcs a).2 (Or.inl rfl))
  have hz's := hnotC z' hz'
  set r := κ s(z', q)
  -- the colour `r` is neither colour of the square
  have htc : σ s(a', b') = σ s(a, b) := by
    have := color_eq_of_square hb hc hi hab haa hbb hab' (fun h' => hne ((hκ _ _).1 h')) ((hκ _ _).2 hs)
    exact ((hκ _ _).1 this).symm
  have hr : ∀ e ∈ c.edges, κ e ≠ r := by
    have hne' : ∀ w, G.Adj q w → w ∈ c.support → κ s(q, w) ≠ r := by
      intro w hw hws h'
      have hzw : z' ≠ w := fun h'' => hz's (h'' ▸ hws)
      refine color_ne_of_adj_adj hb hc hi hw hzq.symm (Ne.symm hzw) ?_
      rw [h', Sym2.eq_swap]
    have hsq : κ s(a, a') ≠ r ∧ κ s(a, b) ≠ r := by
      have hqs := (hcs q).1 hq
      rcases hqs with rfl | rfl | rfl | rfl
      · exact ⟨hne' _ haa ((hcs _).2 (by tauto)), hne' _ hab ((hcs _).2 (by tauto))⟩
      · refine ⟨?_, ?_⟩
        · rw [show κ s(a, a') = κ s(q, b') from (hκ _ _).2 hs]
          exact hne' _ hbb ((hcs _).2 (by tauto))
        · rw [Sym2.eq_swap]
          exact hne' _ hab.symm ((hcs _).2 (by tauto))
      · refine ⟨?_, ?_⟩
        · rw [show κ s(a, a') = κ s(q, b) from (hκ _ _).2 (by rw [hs, Sym2.eq_swap])]
          exact hne' _ hbb.symm ((hcs _).2 (by tauto))
        · rw [show κ s(a, b) = κ s(q, a') from (hκ _ _).2 (by rw [← htc, Sym2.eq_swap])]
          exact hne' _ hab'.symm ((hcs _).2 (by tauto))
      · refine ⟨?_, ?_⟩
        · rw [Sym2.eq_swap]
          exact hne' _ haa.symm ((hcs _).2 (by tauto))
        · rw [show κ s(a, b) = κ s(q, b') from (hκ _ _).2 htc.symm]
          exact hne' _ hab' ((hcs _).2 (by tauto))
    intro e he
    rcases (hce e).1 he with rfl | rfl | rfl | rfl
    · exact hsq.2
    · rw [show κ s(b, b') = κ s(a, a') from (hκ _ _).2 hs.symm]
      exact hsq.1
    · rw [show κ s(b', a') = κ s(a, b) from (hκ _ _).2 (by rw [Sym2.eq_swap, htc])]
      exact hsq.2
    · rw [Sym2.eq_swap]
      exact hsq.1
  set H := G.deleteEdges {e | κ e = r}
  -- the square stays together without the colour `r`
  have hadjH : ∀ e ∈ c.edges, ∀ u v, e = s(u, v) → H.Reachable u v := by
    intro e he u v huv
    refine Adj.reachable ?_
    rw [deleteEdges_adj]
    refine ⟨?_, fun h' => hr e he (by rw [huv]; exact h')⟩
    have := c.edges_subset_edgeSet he
    rw [huv] at this
    exact this
  have hQa : ∀ w ∈ c.support, H.Reachable a w := by
    intro w hw
    have h1 := hadjH _ ((hce _).2 (Or.inl rfl)) a b rfl
    have h2 := hadjH _ ((hce _).2 (Or.inr (Or.inl rfl))) b b' rfl
    have h3 := hadjH _ ((hce _).2 (Or.inr (Or.inr (Or.inl rfl)))) b' a' rfl
    rcases (hcs w).1 hw with rfl | rfl | rfl | rfl
    · exact Reachable.refl _
    · exact h1
    · exact h1.trans h2
    · exact h1.trans (h2.trans h3)
  have hQ : ∀ w ∈ c.support, H.Reachable q w := fun w hw => (hQa q hq).symm.trans (hQa w hw)
  -- a labelled vertex stays with `z'`
  have hrS : r ∈ Nanuq.splitToHRS '' S := hN.colors _ hzq
  obtain ⟨A, hA, hsep⟩ := hN.separates r hrS
  obtain ⟨⟨x₁, hx₁⟩, x₂, hx₂⟩ := exists_mem_notMem_of_mem hA
  have hnr : ¬ H.Reachable (lab x₁) (lab x₂) := fun h' => hx₂ (((hsep x₁ x₂).1 h').1 hx₁)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, H.Reachable z' (lab ℓ) := by
    rcases reachable_or hb hc hi hzq (lab x₁) with h1 | h1
    · exact ⟨x₁, h1.symm⟩
    rcases reachable_or hb hc hi hzq (lab x₂) with h2 | h2
    · exact ⟨x₂, h2.symm⟩
    · exact absurd (h1.trans h2.symm) hnr
  -- a walk from `z'` to it without the colour `r` meets the square
  obtain ⟨p'⟩ := hℓ
  rcases escape D c hR (deleteEdges_le _) p' hz' with hℓR | ⟨z'', q', -, hq', hzq', hr'⟩
  · exact pos_notMem_of_frontierVerts D c hR hRb (h.outerLabelled ℓ) hℓR
  · exact not_reachable hb hc hi hzq ((hr'.trans hzq'.reachable).trans (hQ q' hq').symm)

/-- **A square of two colours bounds a face** of an outer-labelled planar splits graph: of the darts of its two edges
of the second colour, one dart `x` of `ab` and one dart `y` of `a'b'` have that face on their right, and every other
dart with that face on its right is a dart of `aa'` or `bb'`; the face is not the outer face. -/
theorem exists_square_face (h : Nanuq.IsOuterLabelledPlanarSplitsGraph S G σ lab D) {a b a' b' : W}
    (hab : G.Adj a b) (haa : G.Adj a a') (hbb : G.Adj b b') (hab' : G.Adj a' b')
    (hs : σ s(a, a') = σ s(b, b')) (hne : σ s(a, b) ≠ σ s(a, a')) :
    ∃ x y : G.Dart, x.edge = s(a, b) ∧ y.edge = s(a', b') ∧ D.dartFace y = D.dartFace x ∧
      D.dartFace x ≠ D.outerFace ∧
      ∀ z : G.Dart, D.dartFace z = D.dartFace x → z = x ∨ z = y ∨ z.edge = s(a, a') ∨ z.edge = s(b, b') := by
  have hN := h.splitNetwork
  have hc := hN.connected
  have hb := hN.bipartite
  -- the vertices of the square are distinct
  have hba' : b ≠ a' := by
    rintro rfl
    exact hne rfl
  have hab'' : a ≠ b' := by
    rintro rfl
    exact hne (by rw [Sym2.eq_swap]; exact hs.symm)
  have h1 := hab.ne
  have h2 := haa.ne
  have h3 := hbb.ne
  have h4 := hab'.ne
  -- the square as a cycle
  set c : G.Walk a a := .cons hab (.cons hbb (.cons hab'.symm (.cons haa.symm .nil)))
  have hcs : ∀ v, v ∈ c.support ↔ v = a ∨ v = b ∨ v = b' ∨ v = a' := by
    intro v
    simp only [c, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hce : ∀ e, e ∈ c.edges ↔ e = s(a, b) ∨ e = s(b, b') ∨ e = s(b', a') ∨ e = s(a', a) := by
    intro e
    simp only [c, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  have hcyc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, and_true, not_or]
      have := h1.symm
      have := h2.symm
      have := h3.symm
      have := h4.symm
      have := hba'.symm
      have := hab''.symm
      tauto
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff,
        not_or, not_and]
      have := h1.symm
      have := h2.symm
      have := h3.symm
      have := h4.symm
      have := hba'.symm
      have := hab''.symm
      tauto
  have hchord : ∀ u v, u ∈ c.support → v ∈ c.support → G.Adj u v → s(u, v) ∈ c.edges := by
    have hn1 : ¬ G.Adj a b' := not_adj_of_adj_adj hb hab hbb
    have hn2 : ¬ G.Adj b a' := not_adj_of_adj_adj hb hab.symm haa
    intro u v hu hv huv
    rw [hce]
    rcases (hcs u).1 hu with rfl | rfl | rfl | rfl <;> rcases (hcs v).1 hv with rfl | rfl | rfl | rfl <;>
      first
      | exact (huv.ne rfl).elim
      | exact (hn1 huv).elim | exact (hn1 huv.symm).elim | exact (hn2 huv).elim | exact (hn2 huv.symm).elim
      | simp [Sym2.eq_swap]
  -- the inside of the square
  obtain ⟨n, P, hP, hPC⟩ := D.exists_isSimple_cycle hcyc
  obtain ⟨I, O, hIO, hIb, -, hIf, -⟩ := hP.regions_compl
  rw [hPC] at hIO hIf
  have hI : I ∈ (D.subgraphPoints c.toSubgraph)ᶜ.regions := by rw [hIO]; exact Or.inl rfl
  have hIF : I ∈ D.faces := mem_faces_of_forall D c hI
    (pos_notMem_inside h hab haa hbb hab' hs hne hcs hce hI hIb) hchord
  obtain ⟨x, hx, hxI⟩ := exists_dartFace_eq_of_mem_edges D c hIF hIf ((hce _).2 (Or.inl rfl))
  obtain ⟨y, hy, hyI⟩ := exists_dartFace_eq_of_mem_edges D c hIF hIf
    ((hce _).2 (Or.inr (Or.inr (Or.inl (Sym2.eq_swap)))))
  refine ⟨x, y, hx, hy, hyI.trans hxI.symm, ?_, ?_⟩
  · rw [hxI]
    intro hIO'
    exact D.not_isBounded_outerFace (hIO' ▸ hIb)
  · intro z hz
    rw [hxI] at hz
    have hze := mem_edges_of_dartFace_eq D c hIF hIf hz
    have hsymm : ∀ w : G.Dart, D.dartFace w = I → w.edge ∈ c.edges → D.dartFace w.symm ≠ I := by
      intro w hw hwe hws
      exact dartFace_ne_symm D hc hcyc hwe (hw.trans hws.symm)
    rcases (hce _).1 hze with h' | h' | h' | h'
    · rcases (dart_edge_eq_iff z x).1 (h'.trans hx.symm) with rfl | rfl
      · exact Or.inl rfl
      · exact absurd hz (hsymm x hxI ((hce _).2 (Or.inl hx)))
    · exact Or.inr (Or.inr (Or.inr h'))
    · rw [Sym2.eq_swap] at h'
      rcases (dart_edge_eq_iff z y).1 (h'.trans hy.symm) with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hz (hsymm y hyI ((hce _).2 (Or.inr (Or.inr (Or.inl (hy.trans Sym2.eq_swap))))))
    · rw [Sym2.eq_swap] at h'
      exact Or.inr (Or.inr (Or.inl h'))

end Nanuq.SGC
