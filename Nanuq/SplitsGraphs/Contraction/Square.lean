module

public import Nanuq.SplitsGraphs.PlaneSplitsGraph
public import Nanuq.Basic.Planar.Bridge
public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork

/-!
# A square of two colours bounds a face

In an outer-labelled planar splits graph, a square `a-b-b'-a'` whose edges `aa'` and `bb'` have one colour and whose
edges `ab` and `a'b'` have another bounds a face: the bounded region of its polygon (the Jordan curve theorem,
`Polygon.IsSimple.regions_compl`) holds no vertex and no edge. This is what makes the parallel edges that contracting a
colour creates bound digons (`CombinatorialMap.sameFace_delete_of_digon`).

## The argument

The argument is the formalization's. Suppose a vertex lies inside the square. A walk from it to the square reaches the
square along an edge `z'q` from a vertex `z'` inside to a vertex `q` of the square, since an edge from an inner vertex
to a vertex off the square is drawn inside (its arc is connected and misses the square,
`SimpleGraph.PlaneDrawing.pos_mem_or_exists_adj_of_walk`). The colour `r` of `z'q` is neither colour of the square,
because a colour class is a matching (`External.HusonRuppScornavacca2010.color_ne_of_adj_adj`). Deleting the edges of
colour `r` separates `z'` from `q` (`External.HusonRuppScornavacca2010.not_reachable_of_adj`) and leaves every vertex
with one of them (`External.HusonRuppScornavacca2010.reachable_or_reachable`); the split `r` has taxa on both sides, so
a labelled vertex stays with `z'`. A walk from `z'` to it without the colour `r` stays inside the square until it meets
the square, which stays with `q`; and a labelled vertex lies on the frontier of the outer face, outside the square
(`SimpleGraph.PlaneDrawing.pos_notMem_of_mem_frontierVerts`). Either way `z'` would be joined to `q`.

With no vertex inside, no edge is inside either (the square has no chord, the graph being bipartite), so the inside is
a face (`SimpleGraph.PlaneDrawing.mem_faces_of_mem_regions`), the face on the right of one dart of each edge of the
square (`SimpleGraph.PlaneDrawing.exists_dartFace_eq_of_mem_edgeSet`) and of no other dart; it is bounded, so it is not
the outer face.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace Nanuq.SGC

open SimpleGraph SimpleGraph.PlaneDrawing External.HusonRuppScornavacca2010

variable {W : Type*} [Finite W] {G : SimpleGraph W} {D : G.PlaneDrawing} {R : Set ℂ} {X : Type*} [Fintype X]
  [DecidableEq X] {S : Set (Nanuq.Split X)} {σ : Sym2 W → Nanuq.Split X} {lab : X → W}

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
    Set.subset_of_mem_regions hR hv ((D.pos_mem_subgraphPoints_iff _).2 ((Walk.mem_verts_toSubgraph c).2 hvs))
  -- the edge `z'q` along which a walk from `z` to `a` reaches the square
  obtain ⟨p⟩ := hc.preconnected z a
  rcases pos_mem_or_exists_adj_of_walk hR le_rfl p hz with ha | ⟨z', q, hz', hq, hzq, -⟩
  · exact hnotC a ha ((hcs a).2 (Or.inl rfl))
  have hz's := hnotC z' hz'
  replace hq : q ∈ c.support := (Walk.mem_verts_toSubgraph c).1 hq
  set r := κ s(z', q)
  -- the colour `r` is neither colour of the square
  have htc : σ s(a', b') = σ s(a, b) := by
    have := color_eq_of_square hb hi hab haa hbb hab' (fun h' => hne ((hκ _ _).1 h')) ((hκ _ _).2 hs)
    exact ((hκ _ _).1 this).symm
  have hr : ∀ e ∈ c.edges, κ e ≠ r := by
    have hne' : ∀ w, G.Adj q w → w ∈ c.support → κ s(q, w) ≠ r := by
      intro w hw hws h'
      have hzw : z' ≠ w := fun h'' => hz's (h'' ▸ hws)
      refine color_ne_of_adj_adj hb hi hw hzq.symm (Ne.symm hzw) ?_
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
  obtain ⟨⟨x₁, hx₁⟩, x₂, hx₂⟩ := Split.exists_mem_notMem_of_mem hA
  have hnr : ¬ H.Reachable (lab x₁) (lab x₂) := fun h' => hx₂ (((hsep x₁ x₂).1 h').1 hx₁)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, H.Reachable z' (lab ℓ) := by
    rcases reachable_or_reachable hc hb hi hzq (lab x₁) with h1 | h1
    · exact ⟨x₁, h1.symm⟩
    rcases reachable_or_reachable hc hb hi hzq (lab x₂) with h2 | h2
    · exact ⟨x₂, h2.symm⟩
    · exact absurd (h1.trans h2.symm) hnr
  -- a walk from `z'` to it without the colour `r` meets the square
  obtain ⟨p'⟩ := hℓ
  rcases pos_mem_or_exists_adj_of_walk hR (deleteEdges_le _) p' hz' with hℓR | ⟨z'', q', -, hq', hzq', hr'⟩
  · exact pos_notMem_of_mem_frontierVerts hR hRb (h.outerLabelled ℓ) hℓR
  · exact not_reachable_of_adj hb hi hzq
      ((hr'.trans hzq'.reachable).trans (hQ q' ((Walk.mem_verts_toSubgraph c).1 hq')).symm)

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
  have hIF : I ∈ D.faces := mem_faces_of_mem_regions hI
    (pos_notMem_inside h hab haa hbb hab' hs hne hcs hce hI hIb) fun u v hu hv huv =>
      (Walk.mem_edges_toSubgraph c).2 (hchord u v ((Walk.mem_verts_toSubgraph c).1 hu)
        ((Walk.mem_verts_toSubgraph c).1 hv) huv)
  obtain ⟨x, hx, hxI⟩ := D.exists_dartFace_eq_of_mem_edgeSet hIF hIf
    ((Walk.mem_edges_toSubgraph c).2 ((hce _).2 (Or.inl rfl)))
  obtain ⟨y, hy, hyI⟩ := D.exists_dartFace_eq_of_mem_edgeSet hIF hIf
    ((Walk.mem_edges_toSubgraph c).2 ((hce _).2 (Or.inr (Or.inr (Or.inl (Sym2.eq_swap))))))
  refine ⟨x, y, hx, hy, hyI.trans hxI.symm, ?_, ?_⟩
  · rw [hxI]
    intro hIO'
    exact D.not_isBounded_outerFace (hIO' ▸ hIb)
  · intro z hz
    rw [hxI] at hz
    have hze := (Walk.mem_edges_toSubgraph c).1 (D.mem_edgeSet_of_dartFace_eq hIF hIf hz)
    have hsymm : ∀ w : G.Dart, D.dartFace w = I → w.edge ∈ c.edges → D.dartFace w.symm ≠ I := by
      intro w hw hwe hws
      exact D.dartFace_ne_symm hc hcyc hwe (hw.trans hws.symm)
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
