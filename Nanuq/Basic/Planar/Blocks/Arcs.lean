module

public import Nanuq.Basic.Planar.Blocks.Points

/-!
# The arc of a path of a plane graph

Two arcs of Diestel's that meet only in a common end form an arc; so the point set of a path of a plane graph, the
union of the arcs of its edges, is an arc between the points of its ends (`exists_polygonalArc_of_isPath`). Two
subgraphs with no common edge, whose common vertices are among `x` and `y`, meet only in the points of `x` and `y`.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace Set.Blocks

/-- Two arcs of Diestel's, from `a` to `b` and from `b` to `c`, that meet only in `b`, form an arc from `a` to `c`:
the concatenation of their parametrizations is a continuous injection of `[0, 1]`, so a homeomorphism onto its
image. -/
theorem isPolygonalArc_union {A B : Set ℂ} {a b c : ℂ} (hA : A.IsPolygonalArc a b) (hB : B.IsPolygonalArc b c)
    (hAB : A ∩ B ⊆ {b}) : (A ∪ B).IsPolygonalArc a c := by
  obtain ⟨⟨S, hS⟩, fA, hA0, hA1⟩ := hA
  obtain ⟨⟨T, hT⟩, fB, hB0, hB1⟩ := hB
  refine ⟨⟨S ∪ T, by rw [hS, hT, Finset.set_biUnion_union]⟩, ?_⟩
  let γA : Path a b := ⟨⟨fun t => (fA t : ℂ), continuous_subtypeVal.comp fA.continuous⟩, hA0, hA1⟩
  let γB : Path b c := ⟨⟨fun t => (fB t : ℂ), continuous_subtypeVal.comp fB.continuous⟩, hB0, hB1⟩
  have hAi : ∀ s t : unitInterval, (fA s : ℂ) = fA t → s = t := fun s t h => fA.injective (Subtype.ext h)
  have hBi : ∀ s t : unitInterval, (fB s : ℂ) = fB t → s = t := fun s t h => fB.injective (Subtype.ext h)
  have hγA : ∀ t, γA t = fA t := fun _ => rfl
  have hγB : ∀ t, γB t = fB t := fun _ => rfl
  set γ := γA.trans γB
  have hinj : Function.Injective γ := by
    intro s t hst
    simp only [γ, Path.trans_apply, hγA, hγB] at hst
    split_ifs at hst with h₁ h₂ h₂
    · have := congrArg Subtype.val (hAi _ _ hst)
      exact Subtype.ext (by simpa using this)
    · exfalso
      have hb : (fA ⟨2 * (s : ℝ), _⟩ : ℂ) = b := hAB ⟨(fA _).2, hst ▸ (fB _).2⟩
      have hb' : (fB ⟨2 * (t : ℝ) - 1, _⟩ : ℂ) = b := hst ▸ hb
      rw [← hB0] at hb'
      have := congrArg Subtype.val (hBi _ _ hb')
      simp only [Set.Icc.coe_zero] at this
      linarith [not_le.1 h₂]
    · exfalso
      have hb : (fB ⟨2 * (s : ℝ) - 1, _⟩ : ℂ) = b := hAB ⟨hst ▸ (fA _).2, (fB _).2⟩
      rw [← hB0] at hb
      have := congrArg Subtype.val (hBi _ _ hb)
      simp only [Set.Icc.coe_zero] at this
      linarith [not_le.1 h₁]
    · have := congrArg Subtype.val (hBi _ _ hst)
      exact Subtype.ext (by simp only at this; linarith)
  have hrange : range γ = A ∪ B := by
    rw [Path.trans_range]
    congr 1
    · ext z
      exact ⟨fun ⟨t, ht⟩ => ht ▸ (fA t).2, fun hz => ⟨fA.symm ⟨z, hz⟩, by simp [hγA]⟩⟩
    · ext z
      exact ⟨fun ⟨t, ht⟩ => ht ▸ (fB t).2, fun hz => ⟨fB.symm ⟨z, hz⟩, by simp [hγB]⟩⟩
  have he : Topology.IsEmbedding γ := (γ.continuous.isClosedEmbedding hinj).isEmbedding
  refine ⟨he.toHomeomorph.trans (Homeomorph.setCongr hrange), ?_, ?_⟩
  · show γ 0 = a
    exact γ.source
  · show γ 1 = c
    exact γ.target

end Set.Blocks

namespace SimpleGraph.PlaneDrawing.Blocks

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing)

/-- The arc of an edge, between the points of its ends in either order. -/
theorem isPolygonalArc_carrier {u v : V} (h : G.Adj u v) :
    (D.arc s(u, v)).carrier.IsPolygonalArc (D.pos u) (D.pos v) := by
  have hm := D.map_eq s(u, v) (G.mem_edgeSet.2 h)
  simp only [Sym2.map_mk, Sym2.eq_iff] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact (D.arc s(u, v)).isPolygonalArc
  · have := (D.arc s(u, v)).reverse.isPolygonalArc
    rwa [PolygonalArc.carrier_reverse, PolygonalArc.start_reverse, PolygonalArc.finish_reverse, ← h1, ← h2] at this

/-- Two subgraphs with no common edge, whose common vertices are among `x` and `y`, meet only in the points of `x`
and `y`. -/
theorem subgraphPoints_inter_subset_pair {K₁ K₂ : G.Subgraph} {x y : V}
    (hv : ∀ w, w ∈ K₁.verts → w ∈ K₂.verts → w = x ∨ w = y) (he : ∀ e ∈ K₁.edgeSet, e ∉ K₂.edgeSet) :
    D.subgraphPoints K₁ ∩ D.subgraphPoints K₂ ⊆ {D.pos x, D.pos y} := by
  intro z hz
  rcases subgraphPoints_inter_subset D K₁ K₂ hz with ⟨w, ⟨h₁, h₂⟩, rfl⟩ | hz
  · rcases hv w h₁ h₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [mem_iUnion] at hz
    obtain ⟨e, ⟨h₁, h₂⟩, -⟩ := hz
    exact absurd h₂ (he e h₁)

/-- The point set of a path between distinct vertices is an arc between the points of its ends. -/
theorem isPolygonalArc_subgraphPoints {u v : V} (p : G.Walk u v) (hp : p.IsPath) (huv : u ≠ v) :
    (D.subgraphPoints p.toSubgraph).IsPolygonalArc (D.pos u) (D.pos v) := by
  induction p with
  | nil => exact absurd rfl huv
  | @cons u x v h q ih =>
    have hsplit : (Walk.cons h q).toSubgraph = (Walk.cons h Walk.nil).toSubgraph ⊔ q.toSubgraph := by
      rw [← Walk.toSubgraph_append]
      rfl
    have hedge : D.subgraphPoints (Walk.cons h Walk.nil).toSubgraph = (D.arc s(u, x)).carrier := by
      rw [subgraphPoints_toSubgraph_eq D _ (by simp)]
      simp [Walk.edgeSet]
    have huq : u ∉ q.support := ((Walk.cons_isPath_iff h q).1 hp).2
    by_cases hq : q.Nil
    · obtain rfl := hq.eq
      have : q = Walk.nil := by cases q with
        | nil => rfl
        | cons _ _ => simp at hq
      subst this
      rw [hedge]
      exact isPolygonalArc_carrier D h
    · rw [hsplit, subgraphPoints_sup, hedge]
      have hxv : x ≠ v := by
        rintro rfl
        exact hq (Walk.isPath_iff_nil.1 hp.of_cons)
      refine Set.Blocks.isPolygonalArc_union (isPolygonalArc_carrier D h) (ih hp.of_cons hxv) ?_
      have hsub := subgraphPoints_inter_subset_pair D (K₁ := (Walk.cons h Walk.nil).toSubgraph)
        (K₂ := q.toSubgraph) (x := x) (y := x) ?_ ?_
      · rw [hedge] at hsub
        intro z hz
        rcases hsub hz with h' | h' <;> exact h'
      · intro w hw hwq
        rw [Walk.mem_verts_toSubgraph] at hw hwq
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact absurd hwq huq
        · exact Or.inl rfl
      · intro e he heq
        rw [Walk.edgeSet_toSubgraph] at he heq
        simp only [Walk.edgeSet, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
          Set.mem_ofPred_eq] at he
        subst he
        exact huq (q.fst_mem_support_of_mem_edges heq)

/-- The point set of a path between distinct vertices is the carrier of a polygonal arc between the points of its
ends. -/
theorem exists_polygonalArc_of_isPath {u v : V} (p : G.Walk u v) (hp : p.IsPath) (huv : u ≠ v) :
    ∃ γ : PolygonalArc, γ.start = D.pos u ∧ γ.finish = D.pos v ∧ γ.carrier = D.subgraphPoints p.toSubgraph := by
  obtain ⟨γ, h1, h2, h3⟩ := (isPolygonalArc_subgraphPoints D p hp huv).exists_polygonalArc
  exact ⟨γ, h2, h3, h1⟩

end SimpleGraph.PlaneDrawing.Blocks
