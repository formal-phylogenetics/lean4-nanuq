module

public import Nanuq.SplitsGraphs.PlaneSplitsGraph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Contractions of outer-labelled planar splits graphs, and their composition

* `Nanuq.SGC.Refines`: the properties of a contraction of the colours `T` of an outer-labelled planar splits graph,
  with its map `π` of the vertices and a map `ι` sending each new edge to an edge it comes from: the ends of an edge
  coloured by `T` are identified, the other edges keep their colours and their being frontier edges, every new edge
  comes from an edge of the same colour, a new frontier edge from a frontier edge, and two new edges in one blob from
  two edges in one blob.
* `Nanuq.SGC.Refines.refl`, `Nanuq.SGC.Refines.trans`, `Nanuq.SGC.Refines.congr`: contracting nothing; contracting in
  two steps; contracting colours that colour the same edges.
* `Nanuq.SGC.exists_fin`: an outer-labelled planar splits graph moves to the vertices `Fin n` along a bijection.
* `Nanuq.SGC.exists_planeDrawing_of_subsingleton`: a graph on at most one vertex has a drawing whose vertex lies on the
  frontier.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace Nanuq.SGC

open SimpleGraph Nanuq External.HusonRuppScornavacca2010

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The properties of a contraction of the colours `T`: `(G', σ', lab', D')` comes from `(G, σ, lab, D)` along the
map `π` of the vertices, onto, with a map `ι` of the new edges to the edges they come from. -/
structure Refines {W W' : Type*} (T : Set (Split X)) (G : SimpleGraph W) (σ : Sym2 W → Split X) (lab : X → W)
    (D : G.PlaneDrawing) (G' : SimpleGraph W') (σ' : Sym2 W' → Split X) (lab' : X → W') (D' : G'.PlaneDrawing)
    (π : W → W') (ι : Sym2 W' → Sym2 W) : Prop where
  surj : Function.Surjective π
  lab_eq : ∀ x, lab' x = π (lab x)
  map_eq_of_mem : ∀ u v, G.Adj u v → σ s(u, v) ∈ T → π u = π v
  adj_of_notMem : ∀ u v, G.Adj u v → σ s(u, v) ∉ T → G'.Adj (π u) (π v) ∧ σ' s(π u, π v) = σ s(u, v)
  frontier_of_notMem : ∀ u v, G.Adj u v → σ s(u, v) ∉ T → s(u, v) ∈ D.frontierEdges →
    s(π u, π v) ∈ D'.frontierEdges
  edge : ∀ e ∈ G'.edgeSet, ι e ∈ G.edgeSet ∧ σ (ι e) = σ' e ∧ Sym2.map π (ι e) = e
  frontier : ∀ e ∈ D'.frontierEdges, ι e ∈ D.frontierEdges
  blob : ∀ e ∈ G'.edgeSet, ∀ f ∈ G'.edgeSet, InSameBlob G' e f → InSameBlob G (ι e) (ι f)

variable {W W₁ W₂ : Type*} {T T₁ T₂ : Set (Split X)} {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
  {D : G.PlaneDrawing} {G₁ : SimpleGraph W₁} {σ₁ : Sym2 W₁ → Split X} {lab₁ : X → W₁} {D₁ : G₁.PlaneDrawing}
  {G₂ : SimpleGraph W₂} {σ₂ : Sym2 W₂ → Split X} {lab₂ : X → W₂} {D₂ : G₂.PlaneDrawing}

/-- Contracting nothing. -/
theorem Refines.refl : Refines ∅ G σ lab D G σ lab D id id where
  surj := Function.surjective_id
  lab_eq _ := rfl
  map_eq_of_mem _ _ _ h := absurd h (Set.notMem_empty _)
  adj_of_notMem _ _ h _ := ⟨h, rfl⟩
  frontier_of_notMem _ _ _ _ h := h
  edge e he := ⟨he, rfl, by rw [Sym2.map_id]; rfl⟩
  frontier _ h := h
  blob _ _ _ _ h := h

/-- Contracting colours that colour the same edges. -/
theorem Refines.congr {π : W → W₁} {ι : Sym2 W₁ → Sym2 W} (h : Refines T G σ lab D G₁ σ₁ lab₁ D₁ π ι)
    (hT : ∀ e ∈ G.edgeSet, σ e ∈ T ↔ σ e ∈ T₁) : Refines T₁ G σ lab D G₁ σ₁ lab₁ D₁ π ι where
  surj := h.surj
  lab_eq := h.lab_eq
  map_eq_of_mem u v huv hT' := h.map_eq_of_mem u v huv ((hT _ huv).2 hT')
  adj_of_notMem u v huv hT' := h.adj_of_notMem u v huv fun h' => hT' ((hT _ huv).1 h')
  frontier_of_notMem u v huv hT' := h.frontier_of_notMem u v huv fun h' => hT' ((hT _ huv).1 h')
  edge := h.edge
  frontier := h.frontier
  blob := h.blob

/-- **Contracting in two steps**: the colours `T₁`, then the colours `T₂`. -/
theorem Refines.trans {π₁ : W → W₁} {ι₁ : Sym2 W₁ → Sym2 W} {π₂ : W₁ → W₂} {ι₂ : Sym2 W₂ → Sym2 W₁}
    (h₁ : Refines T₁ G σ lab D G₁ σ₁ lab₁ D₁ π₁ ι₁) (h₂ : Refines T₂ G₁ σ₁ lab₁ D₁ G₂ σ₂ lab₂ D₂ π₂ ι₂)
    (hT : ∀ e ∈ G.edgeSet, σ e ∈ T ↔ σ e ∈ T₁ ∨ σ e ∈ T₂) :
    Refines T G σ lab D G₂ σ₂ lab₂ D₂ (π₂ ∘ π₁) (ι₁ ∘ ι₂) where
  surj := h₂.surj.comp h₁.surj
  lab_eq x := by rw [h₂.lab_eq, h₁.lab_eq]; rfl
  map_eq_of_mem u v huv hT' := by
    show π₂ (π₁ u) = π₂ (π₁ v)
    by_cases h1 : σ s(u, v) ∈ T₁
    · rw [h₁.map_eq_of_mem u v huv h1]
    · obtain ⟨ha, hc⟩ := h₁.adj_of_notMem u v huv h1
      refine h₂.map_eq_of_mem _ _ ha ?_
      rw [hc]
      exact ((hT _ huv).1 hT').resolve_left h1
  adj_of_notMem u v huv hT' := by
    have h1 : σ s(u, v) ∉ T₁ := fun h' => hT' ((hT _ huv).2 (Or.inl h'))
    have h2 : σ s(u, v) ∉ T₂ := fun h' => hT' ((hT _ huv).2 (Or.inr h'))
    obtain ⟨ha, hc⟩ := h₁.adj_of_notMem u v huv h1
    obtain ⟨ha', hc'⟩ := h₂.adj_of_notMem _ _ ha (by rwa [hc])
    exact ⟨ha', hc'.trans hc⟩
  frontier_of_notMem u v huv hT' hf := by
    have h1 : σ s(u, v) ∉ T₁ := fun h' => hT' ((hT _ huv).2 (Or.inl h'))
    have h2 : σ s(u, v) ∉ T₂ := fun h' => hT' ((hT _ huv).2 (Or.inr h'))
    obtain ⟨ha, hc⟩ := h₁.adj_of_notMem u v huv h1
    exact h₂.frontier_of_notMem _ _ ha (by rwa [hc]) (h₁.frontier_of_notMem u v huv h1 hf)
  edge e he := by
    obtain ⟨h1, h2, h3⟩ := h₂.edge e he
    obtain ⟨h4, h5, h6⟩ := h₁.edge _ h1
    refine ⟨h4, h5.trans h2, ?_⟩
    show Sym2.map (π₂ ∘ π₁) (ι₁ (ι₂ e)) = e
    rw [← Sym2.map_map, h6, h3]
  frontier e he := h₁.frontier _ (h₂.frontier e he)
  blob e he f hf hb := h₁.blob _ (h₂.edge e he).1 _ (h₂.edge f hf).1 (h₂.blob e he f hf hb)

/-- The new edges come from different edges. -/
theorem Refines.injOn {π : W → W₁} {ι : Sym2 W₁ → Sym2 W} (h : Refines T G σ lab D G₁ σ₁ lab₁ D₁ π ι) :
    Set.InjOn ι G₁.edgeSet := fun e he f hf hef => by
  rw [← (h.edge e he).2.2, ← (h.edge f hf).2.2, hef]

/-- Every new edge comes from an edge. -/
theorem Refines.exists_adj {π : W → W₁} {ι : Sym2 W₁ → Sym2 W} (h : Refines T G σ lab D G₁ σ₁ lab₁ D₁ π ι)
    {u' v' : W₁} (huv : G₁.Adj u' v') : ∃ u v, G.Adj u v ∧ π u = u' ∧ π v = v' := by
  obtain ⟨h1, -, h3⟩ := h.edge s(u', v') huv
  revert h1 h3
  induction ι s(u', v') using Sym2.ind with
  | h u v =>
    intro h1 h3
    rw [Sym2.map_mk] at h3
    rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u, v, h1, rfl, rfl⟩
    · exact ⟨v, u, G.adj_symm h1, rfl, rfl⟩

/-! ### Moving a graph along a bijection -/

section Iso

variable {K : Type*} {G' : SimpleGraph W₁} (φ : G ≃g G')

/-- Reachability without a set of edges moves along an isomorphism. -/
theorem reachable_deleteEdges_iso (A : Set (Sym2 W)) {u v : W} :
    (G'.deleteEdges {e | Sym2.map φ.symm e ∈ A}).Reachable (φ u) (φ v) ↔ (G.deleteEdges A).Reachable u v := by
  constructor
  · intro h
    let f : G'.deleteEdges {e | Sym2.map φ.symm e ∈ A} →g G.deleteEdges A :=
      ⟨φ.symm, fun {a b} hab => by
        rw [deleteEdges_adj] at hab ⊢
        exact ⟨φ.symm.map_adj_iff.2 hab.1, hab.2⟩⟩
    have := h.map f
    simpa [f] using this
  · intro h
    let f : G.deleteEdges A →g G'.deleteEdges {e | Sym2.map φ.symm e ∈ A} :=
      ⟨φ, fun {a b} hab => by
        rw [deleteEdges_adj] at hab ⊢
        refine ⟨φ.map_adj_iff.2 hab.1, ?_⟩
        simpa using hab.2⟩
    exact h.map f

/-- A split network moves along an isomorphism. -/
theorem isSplitNetwork_iso [Finite W] [Finite W₁] {τ : Sym2 W → External.HusonRuppScornavacca2010.Split X}
    {S : Set (External.HusonRuppScornavacca2010.Split X)} (h : IsSplitNetwork G τ lab S) :
    IsSplitNetwork G' (τ ∘ Sym2.map φ.symm) (φ ∘ lab) S where
  connected := φ.connected_iff.1 h.connected
  bipartite := h.bipartite.of_hom φ.symm.toHom
  isometric u v p q hp hq := by
    have hd : G.dist (φ.symm u) (φ.symm v) = G'.dist u v := by
      rw [← Iso.dist_eq φ.symm]
    have h1 : (p.map φ.symm.toHom).length = G.dist (φ.symm u) (φ.symm v) := by
      rw [Walk.length_map, hd, hp]
    have h2 : (q.map φ.symm.toHom).length = G.dist (φ.symm u) (φ.symm v) := by
      rw [Walk.length_map, hd, hq]
    have := h.isometric _ _ _ _ h1 h2
    simpa [walkColors, Walk.edges_map, List.map_map] using this
  colors e he := h.colors _ (φ.symm.toHom.map_mem_edgeSet he)
  onto s hs := by
    obtain ⟨e, he, hes⟩ := h.onto s hs
    refine ⟨Sym2.map φ e, φ.toHom.map_mem_edgeSet he, ?_⟩
    simp [Sym2.map_map, hes]
  separates s hs := by
    obtain ⟨A, hA, hsep⟩ := h.separates s hs
    refine ⟨A, hA, fun x y => ?_⟩
    rw [← hsep]
    exact reachable_deleteEdges_iso φ {e | τ e = s}

/-- Two edges in one blob move along an isomorphism. -/
theorem inSameBlob_iso {e f : Sym2 W₁} (h : InSameBlob G' e f) :
    InSameBlob G (Sym2.map φ.symm e) (Sym2.map φ.symm f) := by
  refine Relation.TransGen.lift (Sym2.map φ.symm) (fun a b hab => ?_) _ _ h
  obtain ⟨u, c, hc, ha, hb⟩ := hab
  refine ⟨φ.symm u, c.map φ.symm.toHom, hc.map φ.symm.injective, ?_, ?_⟩
  · rw [Walk.edges_map]
    exact List.mem_map_of_mem ha
  · rw [Walk.edges_map]
    exact List.mem_map_of_mem hb

end Iso

variable [Finite W] {S : Set (Split X)}

/-- **An outer-labelled planar splits graph moves to the vertices `Fin n`** along a bijection, which contracts
nothing. -/
theorem exists_fin (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing)
      (π : W → Fin n) (ι : Sym2 (Fin n) → Sym2 W),
      IsOuterLabelledPlanarSplitsGraph S G' σ' lab' D' ∧ Refines ∅ G σ lab D G' σ' lab' D' π ι := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  set φ := Iso.map e G
  refine ⟨n, G.map e.toEmbedding, σ ∘ Sym2.map φ.symm, e ∘ lab, D.map φ, e, Sym2.map φ.symm, ⟨?_, ?_⟩, ?_⟩
  · have := isSplitNetwork_iso φ h.splitNetwork
    exact this
  · intro x
    rw [D.frontierVerts_map φ]
    exact ⟨lab x, h.outerLabelled x, rfl⟩
  · refine ⟨e.surjective, fun _ => rfl, fun _ _ _ h' => absurd h' (Set.notMem_empty _), fun u v huv _ => ?_,
      fun u v huv _ hf => ?_, fun f hf => ?_, fun f hf => ?_, fun f _ g _ hb => inSameBlob_iso φ hb⟩
    · refine ⟨φ.map_adj_iff.2 huv, ?_⟩
      show σ (Sym2.map φ.symm s(φ u, φ v)) = _
      simp
    · rw [D.frontierEdges_map φ]
      exact ⟨s(u, v), hf, rfl⟩
    · refine ⟨φ.symm.toHom.map_mem_edgeSet hf, rfl, ?_⟩
      show Sym2.map φ (Sym2.map φ.symm f) = f
      simp [Sym2.map_map]
    · rw [D.frontierEdges_map φ] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      simpa [Sym2.map_map] using hg

/-! ### A graph on one vertex -/

omit [Finite W] in
/-- A graph on at most one vertex has a drawing, in which its vertex lies on the frontier: the complement of a point of
the plane is connected and unbounded, and its frontier is the point. -/
theorem exists_planeDrawing_of_subsingleton [Subsingleton W] (G : SimpleGraph W) :
    ∃ D : G.PlaneDrawing, ∀ v, v ∈ D.frontierVerts := by
  have hno : ∀ u v, ¬ G.Adj u v := fun u v huv => huv.ne (Subsingleton.elim u v)
  let D : G.PlaneDrawing :=
    { pos := fun _ => 0
      pos_injective := fun u v _ => Subsingleton.elim u v
      arc := fun _ => PolygonalArc.ofSegment 0 1 zero_ne_one
      map_eq := fun e he => by
        induction e using Sym2.ind with
        | h u v => exact absurd he (hno u v)
      pos_notMem_inner := fun e he => by
        induction e using Sym2.ind with
        | h u v => exact absurd he (hno u v)
      disjoint_inner := fun e he => by
        induction e using Sym2.ind with
        | h u v => exact absurd he (hno u v) }
  refine ⟨D, fun v => ?_⟩
  have hpts : D.points = {0} := by
    ext y
    simp only [SimpleGraph.PlaneDrawing.points, Set.mem_union, Set.mem_range, Set.mem_iUnion,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨e, he, -⟩)
      · rfl
      · induction e using Sym2.ind with
        | h u w => exact absurd he (hno u w)
    · rintro rfl
      exact Or.inl ⟨v, rfl⟩
  have hconn : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _
  have hO : D.outerFace = {0}ᶜ := by
    ext y
    simp only [SimpleGraph.PlaneDrawing.outerFace, hpts, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · exact fun h => h.1
    · intro hy
      refine ⟨hy, ?_⟩
      rw [hconn.isPreconnected.connectedComponentIn hy]
      intro hb
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
      have h1 : ((|C| + 1 : ℝ) : ℂ) ∈ ({0}ᶜ : Set ℂ) := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
      have := hC _ h1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
      linarith [le_abs_self C]
  show D.pos v ∈ frontier D.outerFace
  rw [hO, frontier_compl, frontier, closure_singleton, interior_singleton, Set.sdiff_empty]
  rfl

end Nanuq.SGC
