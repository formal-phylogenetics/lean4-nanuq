module

public import Nanuq.SplitsGraphs.PlaneSplitsGraph

/-!
# Theorem 34: colour classes and bridges of a splits graph

Facts on splits graphs used by the proof of Theorem 34 (`Nanuq/SplitsGraphs/Theorem34.lean`): the blobs of a splits
graph lie on one side of each bridge, and the edges of a colour lie on the side of the bridge that holds a side of the
colour.

* `Nanuq.T34.exists_reachable_of_subset`: in a splits graph, the edges of a colour `s` with a side `B` inside a side `A`
  of the colour of a bridge `b`, the only edge of its colour, are on the side of `b` that holds the taxa of `A`.
* `Nanuq.T34.reachable_of_inSameBlob`: two edges in one blob are on the same side of a bridge, which lies on no cycle.
-/

public section

open Finset
open scoped Classical

namespace Nanuq.T34

open External.HusonRuppScornavacca2010 (IsSplitNetwork)

/-! ### Bridges -/

section Bridges

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
  {σ : Sym2 W → Split X} {lab : X → W}

/-- Two sides of one split are equal or complementary. -/
theorem eq_or_eq_compl_of_mem {s : Split X} {A A' : Finset X} (hA : A ∈ s.val) (hA' : A' ∈ s.val) :
    A = A' ∨ A = A'ᶜ := by
  obtain ⟨C, -, -, hC⟩ := s.2
  rw [hC, mem_insert, mem_singleton] at hA hA'
  rcases hA with rfl | rfl <;> rcases hA' with rfl | rfl <;> simp

/-- A split with a given side is determined by it. -/
theorem eq_of_mem_of_mem {s t : Split X} {A : Finset X} (hs : A ∈ s.val) (ht : A ∈ t.val) : s = t := by
  have key : ∀ {s : Split X}, A ∈ s.val → s.val = {A, Aᶜ} := by
    intro s hs
    obtain ⟨C, -, -, hC⟩ := s.2
    rw [hC] at hs ⊢
    rw [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · rfl
    · rw [compl_compl, pair_comm]
  exact Subtype.ext ((key hs).trans (key ht).symm)

/-- The sides of a split are nonempty. -/
theorem nonempty_of_mem {s : Split X} {A : Finset X} (hA : A ∈ s.val) : A.Nonempty ∧ Aᶜ.Nonempty := by
  obtain ⟨C, hC, hCc, hs⟩ := s.2
  rw [hs, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl
  · exact ⟨hC, hCc⟩
  · rw [compl_compl]
    exact ⟨hCc, hC⟩

/-- The colours of a splits graph read as splits of `X`: deleting the edges of a colour `t ∈ S` joins two labelled
vertices exactly when their taxa are on the same side of `t`, for either side. -/
theorem reachable_iff (h : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {t : Split X} (ht : t ∈ S)
    {A : Finset X} (hA : A ∈ t.val) (x y : X) :
    (G.deleteEdges {e | σ e = t}).Reachable (lab x) (lab y) ↔ (x ∈ A ↔ y ∈ A) := by
  obtain ⟨A', hA', hsep⟩ := h.separates _ ⟨t, ht, rfl⟩
  have hset : {e | (splitToHRS ∘ σ) e = splitToHRS t} = {e | σ e = t} := by
    ext e
    simp
  rw [hset] at hsep
  rw [hsep]
  rcases eq_or_eq_compl_of_mem hA hA' with rfl | rfl
  · rfl
  · simp only [mem_compl, not_iff_not]

/-- The colour of an edge of a splits graph is in `S`. -/
theorem color_mem (h : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {e : Sym2 W} (he : e ∈ G.edgeSet) :
    σ e ∈ S := by
  obtain ⟨t, ht, hte⟩ := h.colors e he
  rw [splitToHRS.injective hte] at ht
  exact ht

omit [Finite W] in
/-- Deleting the colour class of an edge that is the only edge of its colour deletes that edge. -/
theorem deleteEdges_eq_of_unique {b : Sym2 W} (hbS : ∀ e ∈ G.edgeSet, σ e = σ b → e = b) :
    G.deleteEdges {e | σ e = σ b} = G.deleteEdges {b} := by
  ext a c
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine and_congr_right fun hac => ⟨fun hne heq => hne (heq ▸ rfl), fun hne hσ => hne (hbS _ hac hσ)⟩

omit [Finite W] in
/-- A walk avoiding the edges `F` from a vertex on the side of the bridge `b` holding a given vertex `r` to a vertex
off it crosses `b`: both ends of `b` are then joined to its start without `F`. -/
theorem forall_mem_reachable_of_cross {b : Sym2 W} {F : Set (Sym2 W)} {r p q : W}
    (hp : (G.deleteEdges {b}).Reachable r p) (hq : ¬ (G.deleteEdges {b}).Reachable r q)
    (hpq : (G.deleteEdges F).Reachable p q) : ∀ z ∈ b, (G.deleteEdges F).Reachable p z := by
  obtain ⟨w⟩ := hpq
  obtain ⟨d, hdw, hd₁, hd₂⟩ := w.exists_boundary_dart {z | (G.deleteEdges {b}).Reachable r z} hp hq
  have hadj := d.adj
  rw [SimpleGraph.deleteEdges_adj] at hadj
  have hb : s(d.fst, d.snd) = b := by
    by_contra hne
    exact hd₂ (hd₁.trans (SimpleGraph.Adj.reachable
      (SimpleGraph.deleteEdges_adj.2 ⟨hadj.1, by simpa using hne⟩)))
  have h₁ : d.fst ∈ w.support := w.dart_fst_mem_support_of_mem_darts hdw
  have h₂ : d.snd ∈ w.support := w.dart_snd_mem_support_of_mem_darts hdw
  intro z hz
  rw [← hb, Sym2.mem_iff] at hz
  rcases hz with rfl | rfl
  · exact ⟨w.takeUntil _ h₁⟩
  · exact ⟨w.takeUntil _ h₂⟩

/-- **The edges of a colour lie on one side of a bridge**: in a splits graph, let `b` be a bridge, the only edge of its
colour, with a side `A`; the ends of an edge of another colour `s` with a side `B ⊆ A` are joined, without `b`, to the
vertices of the taxa of `A`. Otherwise one end `w` of the edge is joined without `s` to a vertex of a taxon of `B`
(`Nanuq.reachable_colour_or`), across `b`; and a taxon of `A ∖ B` and one of `Aᶜ`, on the other side of `s`, are also
joined without `s` across `b`, so the two sides of `s` would meet. -/
theorem exists_reachable_of_subset (h : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {b : Sym2 W}
    (hbm : b ∈ G.edgeSet) (hbS : ∀ e ∈ G.edgeSet, σ e = σ b → e = b) {s : Split X} (hs : s ∈ S) (hsb : s ≠ σ b)
    {A B : Finset X} (hA : A ∈ (σ b).val) (hB : B ∈ s.val) (hBA : B ⊆ A) {u v : W} (huv : G.Adj u v)
    (hσ : σ s(u, v) = s) : ∃ a ∈ A, (G.deleteEdges {b}).Reachable (lab a) u := by
  have hbS' := color_mem h hbm
  have sepb : ∀ x y, (G.deleteEdges {b}).Reachable (lab x) (lab y) ↔ (x ∈ A ↔ y ∈ A) := by
    intro x y
    rw [← deleteEdges_eq_of_unique hbS]
    exact reachable_iff h hbS' hA x y
  have seps := reachable_iff h hs hB
  have huvb : s(u, v) ≠ b := fun he => hsb (hσ ▸ he ▸ rfl)
  by_contra hno
  push Not at hno
  -- the end of the edge joined to the taxa of `B` without the colour `s`
  obtain ⟨a₁, ha₁⟩ := (nonempty_of_mem hB).1
  have hor := reachable_colour_or h huv (lab a₁)
  rw [hσ] at hor
  have hnv : ¬ (G.deleteEdges {b}).Reachable (lab a₁) v := by
    intro hv
    refine hno a₁ (hBA ha₁) (hv.trans (SimpleGraph.Adj.reachable ?_))
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨huv.symm, by rw [Sym2.eq_swap]; simpa using huvb⟩
  have hcross₁ : ∀ z ∈ b, (G.deleteEdges {e | σ e = s}).Reachable (lab a₁) z := by
    rcases hor with hu | hv
    · exact forall_mem_reachable_of_cross .rfl (hno a₁ (hBA ha₁)) hu
    · exact forall_mem_reachable_of_cross .rfl hnv hv
  -- a taxon of `A ∖ B` and one of `Aᶜ`
  obtain ⟨a₂, ha₂A, ha₂B⟩ : ∃ a₂ ∈ A, a₂ ∉ B := by
    by_contra hall
    push Not at hall
    have hAB : A = B := Finset.Subset.antisymm hall hBA
    exact hsb (eq_of_mem_of_mem hB (hAB ▸ hA))
  obtain ⟨z₀, hz₀⟩ := (nonempty_of_mem hA).2
  have hz₀A : z₀ ∉ A := mem_compl.1 hz₀
  have hcross₂ : ∀ z ∈ b, (G.deleteEdges {e | σ e = s}).Reachable (lab a₂) z := by
    refine forall_mem_reachable_of_cross .rfl
      (fun hr => hz₀A (((sepb a₂ z₀).1 hr).1 ha₂A)) ((seps a₂ z₀).2 ?_)
    exact ⟨fun h' => absurd h' ha₂B, fun h' => absurd (hBA h') hz₀A⟩
  obtain ⟨x₀, y₀⟩ := b
  have hj := (hcross₁ x₀ (Sym2.mem_mk_left _ _)).trans (hcross₂ x₀ (Sym2.mem_mk_left _ _)).symm
  exact ha₂B (((seps a₁ a₂).1 hj).1 ha₁)

end Bridges

/-! ### Blobs and bridges -/

section Blobs

variable {W : Type*} {G : SimpleGraph W}

/-- The vertices of a cycle avoiding `b` are joined to each other without `b`. -/
private theorem reachable_of_mem_support {b : Sym2 W} {w : W} {c : G.Walk w w} (hb : b ∉ c.edges) {z : W}
    (hz : z ∈ c.support) : (G.deleteEdges {b}).Reachable w z :=
  ⟨(c.takeUntil z hz).toDeleteEdges {b} fun e he hm => hb (by
    rw [Set.mem_singleton_iff] at hm
    exact hm ▸ c.edges_takeUntil_subset_edges hz he)⟩

/-- An end of an edge of a walk is on the walk. -/
private theorem mem_support_of_mem_edges {u v z : W} {c : G.Walk u v} {e : Sym2 W} (he : e ∈ c.edges) (hz : z ∈ e) :
    z ∈ c.support := by
  rw [← Sym2.other_spec hz] at he
  exact c.fst_mem_support_of_mem_edges he

/-- **Edges in one blob are on the same side of a bridge**: a bridge lies on no cycle, so the vertices of a cycle are
joined to each other without it, and a chain of cycles sharing edges stays on one side. -/
theorem reachable_of_inSameBlob {b : Sym2 W} (hb : G.IsBridge b) {r : W} {e f : Sym2 W} (hef : InSameBlob G e f)
    (he : ∃ z ∈ e, (G.deleteEdges {b}).Reachable r z) : ∀ z ∈ f, (G.deleteEdges {b}).Reachable r z := by
  have step : ∀ {e f : Sym2 W}, OnCommonCycle G e f → (∃ z ∈ e, (G.deleteEdges {b}).Reachable r z) →
      ∀ z ∈ f, (G.deleteEdges {b}).Reachable r z := by
    rintro e f ⟨w, c, hc, hec, hfc⟩ ⟨z, hze, hz⟩ z' hz'
    have hbc : b ∉ c.edges := SimpleGraph.IsBridge.notMem_edges_of_isCycle hb hc
    exact hz.trans ((reachable_of_mem_support hbc (mem_support_of_mem_edges hec hze)).symm.trans
      (reachable_of_mem_support hbc (mem_support_of_mem_edges hfc hz')))
  induction hef with
  | single hef => exact step hef he
  | @tail g f' _ hgf ih =>
    induction g using Sym2.ind with
    | _ g₁ g₂ => exact step hgf ⟨g₁, Sym2.mem_mk_left _ _, ih g₁ (Sym2.mem_mk_left _ _)⟩

end Blobs

end Nanuq.T34
