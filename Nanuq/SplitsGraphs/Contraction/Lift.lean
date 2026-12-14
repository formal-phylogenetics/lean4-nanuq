module

public import Nanuq.SplitsGraphs.PlaneSplitsGraph

/-!
# Lifting cycles through a contraction

A contraction identifies the two ends of each contracted edge; when these edges form a matching, each class is a vertex
or a contracted edge. A cycle of the contracted graph lifts to a cycle of the graph: each of its edges to an edge it
comes from, joined inside each class by the contracted edge of the class when the two edges reach the class at
different vertices. Since the cycle visits each class once, the lift visits each vertex once.

* `Nanuq.SGC.onCommonCycle_lift`, `Nanuq.SGC.inSameBlob_lift`: two edges on a common cycle, or in one blob, of the
  contracted graph come from two edges on a common cycle, or in one blob.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Nanuq.SGC

open SimpleGraph Nanuq

variable {W Q : Type*} {G : SimpleGraph W} {GQ : SimpleGraph Q} {cls : W → Q} {ι : Sym2 Q → Sym2 W}
  {Con : Sym2 W → Prop}

/-- A walk of the contracted graph from the class of `u` lifts to a walk from `u`: it uses the edges the edges of the
walk come from, and contracted edges; it stays in the classes of the walk; a path lifts to a path that meets the class
of its end only at its end. -/
theorem exists_lift
    (hι : ∀ A B, GQ.Adj A B → ∃ x y, G.Adj x y ∧ cls x = A ∧ cls y = B ∧ ι s(A, B) = s(x, y) ∧ ¬ Con s(x, y))
    (hcls : ∀ u w, cls u = cls w → u = w ∨ (G.Adj u w ∧ Con s(u, w))) {A B : Q} (p : GQ.Walk A B) :
    ∀ u, cls u = A → ∃ w, cls w = B ∧ ∃ q : G.Walk u w,
      (∀ e ∈ p.edges, ι e ∈ q.edges) ∧ (p.IsPath → q.IsPath) ∧ (∀ v ∈ q.support, cls v ∈ p.support) ∧
      (∀ e ∈ q.edges, ¬ Con e → ∃ e' ∈ p.edges, e = ι e') ∧ (p.IsPath → ∀ v ∈ q.support, cls v = B → v = w) := by
  induction p with
  | nil =>
    intro u hu
    refine ⟨u, hu, .nil, by simp, fun _ => Walk.IsPath.nil, ?_, by simp, ?_⟩
    · intro v hv
      rw [Walk.support_nil, List.mem_singleton] at hv
      rw [hv, hu]
      exact Walk.start_mem_support _
    · intro _ v hv _
      simpa using hv
  | @cons A A₁ B hA p ih =>
    intro u hu
    obtain ⟨x, y, hxy, hx, hy, hιe, hc⟩ := hι A A₁ hA
    obtain ⟨w, hw, q₁, h1, h2, h3, h4, h5⟩ := ih y hy
    -- the lift from `x`
    have key : ∃ q : G.Walk u w, (∀ e ∈ (Walk.cons hA p).edges, ι e ∈ q.edges) ∧
        ((Walk.cons hA p).IsPath → q.IsPath) ∧ (∀ v ∈ q.support, cls v ∈ (Walk.cons hA p).support) ∧
        (∀ e ∈ q.edges, ¬ Con e → ∃ e' ∈ (Walk.cons hA p).edges, e = ι e') ∧
        ((Walk.cons hA p).IsPath → ∀ v ∈ q.support, cls v = B → v = w) := by
      have hAB : (Walk.cons hA p).IsPath → A ∉ p.support := fun hp => ((Walk.cons_isPath_iff _ _).1 hp).2
      have hq1A : (Walk.cons hA p).IsPath → ∀ v ∈ q₁.support, cls v ≠ A := fun hp v hv hvA =>
        hAB hp (hvA ▸ h3 v hv)
      have hAneB : (Walk.cons hA p).IsPath → A ≠ B := fun hp hAB' => hAB hp (hAB' ▸ p.end_mem_support)
      rcases hcls u x (hu.trans hx.symm) with rfl | ⟨hux, hcon⟩
      · refine ⟨.cons hxy q₁, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          rw [Walk.edges_cons, List.mem_cons] at he ⊢
          rcases he with rfl | he
          · exact Or.inl hιe
          · exact Or.inr (h1 e he)
        · intro hp
          rw [Walk.cons_isPath_iff]
          exact ⟨h2 ((Walk.cons_isPath_iff _ _).1 hp).1, fun hm => hq1A hp _ hm hx⟩
        · intro v hv
          rw [Walk.support_cons, List.mem_cons] at hv
          rw [Walk.support_cons, List.mem_cons]
          rcases hv with rfl | hv
          · exact Or.inl hx
          · exact Or.inr (h3 v hv)
        · intro e he hce
          rw [Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨s(A, A₁), by simp, hιe.symm⟩
          · obtain ⟨e', he', rfl⟩ := h4 e he hce
            exact ⟨e', by simp [he'], rfl⟩
        · intro hp v hv hvB
          rw [Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact absurd (hx.symm.trans hvB) (hAneB hp)
          · exact h5 ((Walk.cons_isPath_iff _ _).1 hp).1 v hv hvB
      · refine ⟨.cons hux (.cons hxy q₁), ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          rw [Walk.edges_cons, List.mem_cons] at he
          simp only [Walk.edges_cons, List.mem_cons]
          rcases he with rfl | he
          · exact Or.inr (Or.inl hιe)
          · exact Or.inr (Or.inr (h1 e he))
        · intro hp
          have hux' : u ≠ x := hux.ne
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.support_cons, List.mem_cons]
          refine ⟨⟨h2 ((Walk.cons_isPath_iff _ _).1 hp).1, fun hm => hq1A hp _ hm hx⟩, ?_⟩
          rintro (h' | h')
          · exact hux' h'
          · exact hq1A hp _ h' hu
        · intro v hv
          simp only [Walk.support_cons, List.mem_cons] at hv ⊢
          rcases hv with rfl | rfl | hv
          · exact Or.inl hu
          · exact Or.inl hx
          · exact Or.inr (h3 v hv)
        · intro e he hce
          simp only [Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | rfl | he
          · exact absurd hcon hce
          · exact ⟨s(A, A₁), by simp, hιe.symm⟩
          · obtain ⟨e', he', rfl⟩ := h4 e he hce
            exact ⟨e', by simp [he'], rfl⟩
        · intro hp v hv hvB
          simp only [Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | rfl | hv
          · exact absurd (hu.symm.trans hvB) (hAneB hp)
          · exact absurd (hx.symm.trans hvB) (hAneB hp)
          · exact h5 ((Walk.cons_isPath_iff _ _).1 hp).1 v hv hvB
    exact ⟨w, hw, key⟩

/-- **Two edges on a common cycle of the contracted graph come from two edges on a common cycle.** -/
theorem onCommonCycle_lift
    (hι : ∀ A B, GQ.Adj A B → ∃ x y, G.Adj x y ∧ cls x = A ∧ cls y = B ∧ ι s(A, B) = s(x, y) ∧ ¬ Con s(x, y))
    (hcls : ∀ u w, cls u = cls w → u = w ∨ (G.Adj u w ∧ Con s(u, w)))
    (hmap : ∀ e ∈ GQ.edgeSet, Sym2.map cls (ι e) = e) {e f : Sym2 Q} (h : OnCommonCycle GQ e f) :
    OnCommonCycle G (ι e) (ι f) := by
  obtain ⟨A, c, hc, he, hf⟩ := h
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | @cons _ B _ hAB p =>
    rw [Walk.cons_isCycle_iff] at hc
    obtain ⟨hp, hnot⟩ := hc
    obtain ⟨x, y, hxy, hx, hy, hιe, hcon⟩ := hι A B hAB
    obtain ⟨w, hw, q, h1, h2, -, h4, h5⟩ := exists_lift hι hcls p y hy
    have hq := h2 hp
    -- the edge `xy` is not on the lift of `p`
    have hxyq : s(x, y) ∉ q.edges := by
      intro hm
      obtain ⟨e', he', heq⟩ := h4 _ hm hcon
      have hmem : e' ∈ GQ.edgeSet := p.edges_subset_edgeSet he'
      have := hmap e' hmem
      rw [← heq, Sym2.map_mk, hx, hy] at this
      exact hnot (this ▸ he')
    have hmem : ∀ g ∈ (Walk.cons hAB p).edges, ∀ (r : G.Walk x x), s(x, y) ∈ r.edges → (∀ g ∈ q.edges, g ∈ r.edges) →
        ι g ∈ r.edges := by
      intro g hg r hr hqr
      rw [Walk.edges_cons, List.mem_cons] at hg
      rcases hg with rfl | hg
      · rw [hιe]
        exact hr
      · exact hqr _ (h1 g hg)
    rcases hcls w x (hw.trans hx.symm) with rfl | ⟨hwx, hcw⟩
    · refine ⟨w, .cons hxy q, ?_, ?_, ?_⟩
      · rw [Walk.cons_isCycle_iff]
        exact ⟨hq, hxyq⟩
      · exact hmem e he _ (by simp) (fun g hg => by simp [hg])
      · exact hmem f hf _ (by simp) (fun g hg => by simp [hg])
    · have hxq : x ∉ q.support := by
        intro hm
        exact hwx.ne (h5 hp x hm hx).symm
      refine ⟨x, .cons hxy (q.concat hwx), ?_, ?_, ?_⟩
      · rw [Walk.cons_isCycle_iff, Walk.edges_concat]
        refine ⟨hq.concat hxq hwx, ?_⟩
        rw [List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (h' | h')
        · exact hxyq h'
        · exact hcon (h' ▸ hcw)
      · exact hmem e he _ (by simp) (fun g hg => by simp [Walk.edges_concat, hg])
      · exact hmem f hf _ (by simp) (fun g hg => by simp [Walk.edges_concat, hg])

/-- **Two edges in one blob of the contracted graph come from two edges in one blob.** -/
theorem inSameBlob_lift
    (hι : ∀ A B, GQ.Adj A B → ∃ x y, G.Adj x y ∧ cls x = A ∧ cls y = B ∧ ι s(A, B) = s(x, y) ∧ ¬ Con s(x, y))
    (hcls : ∀ u w, cls u = cls w → u = w ∨ (G.Adj u w ∧ Con s(u, w)))
    (hmap : ∀ e ∈ GQ.edgeSet, Sym2.map cls (ι e) = e) {e f : Sym2 Q} (h : InSameBlob GQ e f) :
    InSameBlob G (ι e) (ι f) :=
  Relation.TransGen.lift ι (fun _ _ hab => onCommonCycle_lift hι hcls hmap hab) _ _ h

end Nanuq.SGC
