module

public import Nanuq.SplitsGraphs.Lemma28
public import Nanuq.SplitsGraphs.Contraction
public import Nanuq.Basic.Planar.Bridge

/-!
# Frontier-minimal splits graphs: Proposition 30

* `exists_mem_frontierEdges`, `isBridge_of_frontier_eq_singleton`, `mem_compatibleSplits_of_isBridge`,
  `two_le_ncard_frontier`, `le_ncard_frontierEdges`: the first part of the proof of Proposition 30 (lines 1391-1414):
  each split colours a frontier edge; a split with a single frontier edge colours only that edge, a bridge; the colour
  of a bridge is compatible with every split; an incompatible split colours two frontier edges; so there are at least
  `|S_c| + 2|S_i|` frontier edges.
* `isFourCycle_of_incompatible`: "By considering all possible such graphs, these edges must form a 4-cycle with edges
  labelled in order `s, s', s, s'`" (lines 1427-1429).
* `exists_isFrontierMinimal`, `ncard_frontierEdges_of_isFrontierMinimal`: a frontier-minimal splits graph exists for
  every circular split system, with `|S_c| + 2|S_i|` frontier edges.
* `proposition30`, `proposition30_cna`: **Proposition 30** (`prop:minsplitgraph`).
* `cna_min_edges`: the remark `cl:cna-min-edges` (lines 1434-1441), Lemma 3 of Dress and Huson.

## The argument and what it needs

The paper's proof uses the plane graphs of `Nanuq/Basic/Planar/` through rotation systems: the frontier is a face of the
rotation system of the drawing (`SimpleGraph.PlaneDrawing.exists_dartFace_eq_outerFace`), whose boundary is connected
(`SimpleGraph.PlaneDrawing.boundary_connected`) and holds the labels, so a colour class, which separates labels, has an
edge on it. The face crosses a colour class in pairs of darts
(`SimpleGraph.RotationSystem.exists_sameFace_fst_mem_snd_notMem`,
`SimpleGraph.RotationSystem.ncard_sameFace_out_eq_in`), so a single frontier edge of the class has both darts on the
outer face and is a bridge (`SimpleGraph.RotationSystem.isBridge_iff_sameFace`); a colour class is a bond (two
components, `External.HusonRuppScornavacca2010.theorem5_5_2`, which each edge of the class joins, the colouring being
isometric), so a bridge in it is all of it. Contracting splits is `exists_contract`
(`Nanuq/SplitsGraphs/Contraction.lean`).

"By considering all possible such graphs" (line 1428) is the argument of `isFourCycle_of_incompatible`: in a splits
graph on two incompatible splits, a vertex is determined by its sides of the two splits, and two vertices are adjacent
when they differ in one side, since a shortest walk uses each colour at most once and crosses a colour class an odd
number of times exactly when its ends are on different sides of it; the labels give the four pairs of sides. The
4-cycle has two faces (Euler's formula, `SimpleGraph.PlaneDrawing.euler`), and each of its edges is on the frontier of
both (`SimpleGraph.PlaneDrawing.exists_two_faces_of_mem_cycle`).

The count "achieved by the splits graph output from the CNA" (line 1412) is that of a split system with the trivial
splits (`External.DressHuson2004.ncard_frontierEdges_of_isDrawing`). For a circular system without them, as the cycle
splits of Lemma 33, the output of the algorithm on the system with the trivial splits added has its trivial splits not
in the system contracted (`exists_contract`), which leaves `|S_c| + 2|S_i|` frontier edges. Departure from the paper:
the paper applies the count to such systems without this step. The algorithm of Dress and Huson starts from a star on
at least three taxa; on two taxa the splits graph is a single vertex or a single edge.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq

open External.HusonRuppScornavacca2010 (IsSplitNetwork)
open External.DressHuson2004 (IsTrivialSplit IsProcessingOrder IsDrawing run HasParallelogramFaces outputSplits)

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
  {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}

open SimpleGraph

/-! ### Splits graphs: sides, colour classes and their components -/

/-- A side `A` of a split is nonempty, so is its complement, and the split is `{A, Aᶜ}`. -/
private theorem side_spec {s : Split X} {A : Finset X} (hA : A ∈ s.val) :
    A.Nonempty ∧ Aᶜ.Nonempty ∧ s.val = {A, Aᶜ} := by
  obtain ⟨B, hB, hBc, hs⟩ := s.property
  rw [hs] at hA ⊢
  rcases mem_insert.1 hA with rfl | h
  · exact ⟨hB, hBc, rfl⟩
  · rw [mem_singleton.1 h, compl_compl]
    exact ⟨hBc, hB, pair_comm _ _⟩

/-- The complement of a side of a split is a side of it. -/
private theorem compl_mem_of_mem {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val := by
  rw [(side_spec hA).2.2]
  exact mem_insert_of_mem (mem_singleton_self _)

/-- A split is compatible with itself. -/
private theorem compatible_self (s : Split X) : s.Compatible s := by
  obtain ⟨A, -, -, hs⟩ := s.property
  exact ⟨A, by rw [hs]; exact mem_insert_self _ _, Aᶜ, by rw [hs]; exact mem_insert_of_mem (mem_singleton_self _),
    disjoint_compl_right⟩

/-- Two incompatible splits cut the taxa into four nonempty classes. -/
private theorem inter_nonempty_of_not_compatible {s t : Split X} (h : ¬ s.Compatible t) {A B : Finset X}
    (hA : A ∈ s.val) (hB : B ∈ t.val) : (A ∩ B).Nonempty :=
  not_disjoint_iff_nonempty_inter.1 fun hd => h ⟨A, hA, B, hB, hd⟩

omit [Finite W] in
/-- The edges of the colour `s` of a splits graph, read through `splitToHRS`. -/
private theorem setOf_comp_splitToHRS (s : Split X) :
    {e | (splitToHRS ∘ σ) e = splitToHRS s} = {e | σ e = s} := by
  ext e
  simp [splitToHRS.apply_eq_iff_eq]

/-- The colours of the edges of a splits graph on `S` are in `S`. -/
private theorem color_mem (h : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {e : Sym2 W}
    (he : e ∈ G.edgeSet) : σ e ∈ S :=
  splitToHRS.injective.mem_set_image.1 (h.colors e he)

/-- Deleting the edges of the colour `s ∈ S` separates the labels by a side `A` of `s`. -/
private theorem separates_of (h : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {s : Split X}
    (hs : s ∈ S) : ∃ A ∈ s.val, ∀ x y,
      (G.deleteEdges {e | σ e = s}).Reachable (lab x) (lab y) ↔ (x ∈ A ↔ y ∈ A) := by
  obtain ⟨A, hA, hsep⟩ := h.separates (splitToHRS s) ⟨s, hs, rfl⟩
  rw [setOf_comp_splitToHRS] at hsep
  exact ⟨A, hA, hsep⟩

/-- **A colour class leaves two components** (`External.HusonRuppScornavacca2010.theorem5_5_2`, Theorem 5.5.2 of Huson,
Rupp and Scornavacca), for the splits graph coloured by the splits of `S`. -/
private theorem twoComponents (h : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {s : Split X}
    (hs : s ∈ S) : ∃ v w, ¬ (G.deleteEdges {e | σ e = s}).Reachable v w ∧
      ∀ u, (G.deleteEdges {e | σ e = s}).Reachable u v ∨ (G.deleteEdges {e | σ e = s}).Reachable u w := by
  let := Fintype.ofFinite W
  let κ : Sym2 W → {t // t ∈ S} := fun e => if h : σ e ∈ S then ⟨σ e, h⟩ else ⟨s, hs⟩
  let g : {t // t ∈ S} → External.HusonRuppScornavacca2010.Split X := fun t => splitToHRS t.1
  have hg : Function.Injective g := fun a b hab => Subtype.ext (splitToHRS.injective hab)
  have hκ : ∀ e (he : e ∈ G.edgeSet), κ e = ⟨σ e, color_mem h he⟩ := fun e he => dite_eq_left_of_eq_true
    (eq_true (color_mem h he))
  have hmap : ∀ {u v : W} (p : G.Walk u v),
      (External.HusonRuppScornavacca2010.walkColors κ p).map g =
        External.HusonRuppScornavacca2010.walkColors (splitToHRS ∘ σ) p := by
    intro u v p
    unfold External.HusonRuppScornavacca2010.walkColors
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_apply, hκ e (p.edges_subset_edgeSet he), g]
  have hG : External.HusonRuppScornavacca2010.IsSplitGraph G κ :=
    { connected := h.connected
      bipartite := h.bipartite
      surjective := by
        rintro ⟨t, ht⟩
        obtain ⟨e, he, het⟩ := h.onto (splitToHRS t) ⟨t, ht, rfl⟩
        have : σ e = t := splitToHRS.injective het
        exact ⟨e, he, by rw [hκ e he]; exact Subtype.ext this⟩
      isometric := by
        intro u v p q hp hq
        obtain ⟨hnd, hfs⟩ := h.isometric u v p q hp hq
        rw [← hmap p, ← hmap q] at hfs
        rw [← hmap p] at hnd
        refine ⟨(List.nodup_map_iff hg).1 hnd, Finset.ext fun k => ?_⟩
        have := Finset.ext_iff.1 hfs (g k)
        simp only [List.mem_toFinset, List.mem_map_of_injective hg] at this ⊢
        exact this }
  obtain ⟨v, w, h1, h2⟩ := External.HusonRuppScornavacca2010.theorem5_5_2 hG ⟨s, hs⟩
  have heq : G.deleteEdges {e | κ e = ⟨s, hs⟩} = G.deleteEdges {e | σ e = s} := by
    ext a b
    simp only [deleteEdges_adj, Set.mem_ofPred_eq]
    refine and_congr_right fun hab => ?_
    rw [hκ _ hab, Subtype.mk.injEq]
  rw [heq] at h1 h2
  exact ⟨v, w, h1, h2⟩

omit [Finite W] in
/-- With two components, three vertices pairwise apart are impossible. -/
private theorem not_three {H : SimpleGraph W}
    (h2 : ∃ v w, ¬ H.Reachable v w ∧ ∀ u, H.Reachable u v ∨ H.Reachable u w) {x y z : W}
    (hxy : ¬ H.Reachable x y) (hxz : ¬ H.Reachable x z) (hyz : ¬ H.Reachable y z) : False := by
  obtain ⟨v, w, -, hall⟩ := h2
  rcases hall x with hx | hx <;> rcases hall y with hy | hy <;> rcases hall z with hz | hz
  all_goals first
    | exact hxy (hx.trans hy.symm)
    | exact hxz (hx.trans hz.symm)
    | exact hyz (hy.trans hz.symm)

omit [Finite W] in
/-- With two components and `u`, `v` apart, every vertex reaches `u` or `v`. -/
private theorem reachable_or_of_two {H : SimpleGraph W}
    (h2 : ∃ v w, ¬ H.Reachable v w ∧ ∀ u, H.Reachable u v ∨ H.Reachable u w) {u v : W}
    (huv : ¬ H.Reachable u v) (x : W) : H.Reachable x u ∨ H.Reachable x v := by
  by_contra hc
  push Not at hc
  exact not_three h2 huv (fun h => hc.1 h.symm) (fun h => hc.2 h.symm)

omit [Finite W] in
/-- A walk in a graph coloured by `Bool` has even length exactly when its ends have the same colour. -/
private theorem even_length_iff_congr (c : G.Coloring Bool) {u v : W} (p : G.Walk u v) :
    Even p.length ↔ (c u ↔ c v) := by
  induction p <;> grind [c.valid, Walk.length_cons]

omit [Finite W] in
/-- **The ends of an edge are apart once its colour class is deleted**, in a connected bipartite graph with an
isometric colouring: the shortest walks from `u` to a vertex all use the colour `k` of `uv` or none does, this does not
change along an edge of another colour (the distances from `u` of its ends differ by one, by bipartiteness), and the
shortest walk from `u` to `v` is the edge `uv`. -/
private theorem not_reachable_deleteEdges_color {K : Type*} {κ : Sym2 W → K} (hc : G.Connected)
    (hb : G.IsBipartite) (hi : External.HusonRuppScornavacca2010.IsIsometricColoring G κ) {u v : W}
    (huv : G.Adj u v) : ¬ (G.deleteEdges {e | κ e = κ s(u, v)}).Reachable u v := by
  set k := κ s(u, v)
  obtain ⟨c₀⟩ := hb
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c₀
  have key : ∀ w (p q : G.Walk u w), p.length = G.dist u w → q.length = G.dist u w →
      (k ∈ p.edges.map κ ↔ k ∈ q.edges.map κ) := by
    intro w p q hp hq
    have := (hi u w p q hp hq).2
    unfold External.HusonRuppScornavacca2010.walkColors at this
    rw [← List.mem_toFinset, ← List.mem_toFinset, this]
  have step : ∀ w w', G.Adj w w' → κ s(w, w') ≠ k → ∀ (p : G.Walk u w) (p' : G.Walk u w'),
      p.length = G.dist u w → p'.length = G.dist u w' → (k ∈ p.edges.map κ ↔ k ∈ p'.edges.map κ) := by
    intro w w' hww' hk p p' hp hp'
    have hpar : Even (G.dist u w) ↔ ¬ Even (G.dist u w') := by
      rw [← hp, ← hp', even_length_iff_congr c p, even_length_iff_congr c p']
      have hb : ∀ a b d : Bool, b ≠ d → (((a = true) ↔ (b = true)) ↔ ¬ ((a = true) ↔ (d = true))) := by
        decide
      exact hb _ _ _ (Coloring.valid c hww')
    rcases hww'.diff_dist_adj (u := u) with h | h | h
    · exact absurd (h ▸ hpar) (by tauto)
    · have hq : (p.concat hww').length = G.dist u w' := by rw [Walk.length_concat, hp, h]
      rw [key w' p' (p.concat hww') hp' hq, Walk.edges_concat, List.concat_eq_append, List.map_append,
        List.mem_append]
      exact ⟨Or.inl, fun h' => h'.resolve_right (by simpa [eq_comm] using hk)⟩
    · have h' : G.dist u w = G.dist u w' + 1 := by
        rcases Nat.eq_zero_or_pos (G.dist u w) with h0 | h0
        · rw [h0] at h hpar
          rw [h] at hpar
          exact absurd hpar (by simp)
        · omega
      have hq : (p'.concat hww'.symm).length = G.dist u w := by rw [Walk.length_concat, hp', h']
      rw [key w p (p'.concat hww'.symm) hp hq, Walk.edges_concat, List.concat_eq_append, List.map_append,
        List.mem_append, Sym2.eq_swap]
      exact ⟨fun h' => h'.resolve_right (by simpa [eq_comm] using hk), Or.inl⟩
  have hinv : ∀ a b (r : (G.deleteEdges {e | κ e = k}).Walk a b), b = u → ∀ p : G.Walk u a,
      p.length = G.dist u a → k ∉ p.edges.map κ := by
    intro a b r
    induction r with
    | nil =>
      intro hb p hp
      subst hb
      rw [SimpleGraph.dist_self] at hp
      cases p with
      | nil => simp
      | cons _ _ => simp at hp
    | @cons a b _ hab r ih =>
      intro hb p hp
      rw [deleteEdges_adj] at hab
      obtain ⟨pb, hpb⟩ := hc.exists_walk_length_eq_dist u b
      rw [step a b hab.1 hab.2 p pb hp hpb]
      exact ih hb pb hpb
  intro hr
  obtain ⟨r⟩ := hr.symm
  have h1 : (Walk.cons huv Walk.nil : G.Walk u v).length = G.dist u v := by
    rw [Walk.length_cons, Walk.length_nil, dist_eq_one_iff_adj.2 huv]
  exact hinv v u r rfl _ h1 (by simp [k])

omit [Finite W] in
/-- Adding an edge `uv` back joins at most the two components of its ends: a walk of `H` is a walk of `H - uv`, or
passes through `uv`. -/
private theorem reachable_or_of_reachable {H : SimpleGraph W} {u v a b : W} (h : H.Reachable a b) :
    (H.deleteEdges {s(u, v)}).Reachable a b ∨
      ((H.deleteEdges {s(u, v)}).Reachable a u ∧ (H.deleteEdges {s(u, v)}).Reachable v b) ∨
      ((H.deleteEdges {s(u, v)}).Reachable a v ∧ (H.deleteEdges {s(u, v)}).Reachable u b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl Reachable.rfl
  | @cons a c b hac p ih =>
    by_cases he : s(a, c) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inr (Or.inl ⟨Reachable.rfl, h⟩)
        · exact Or.inr (Or.inl ⟨Reachable.rfl, h⟩)
        · exact Or.inl h
      · rcases ih with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inr (Or.inr ⟨Reachable.rfl, h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨Reachable.rfl, h⟩)
    · have hadj : (H.deleteEdges {s(u, v)}).Adj a c := (deleteEdges_adj ..).2 ⟨hac, he⟩
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hadj.reachable.trans h)
      · exact Or.inr (Or.inl ⟨hadj.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hadj.reachable.trans h1, h2⟩)

omit [Finite W] in
/-- **The three components** of the proof of `mem_compatibleSplits_of_isBridge`. The bridge `uv` of `G` separates
`p₁, p₂` (on the side of `u`) from `p₃, p₄` (on the side of `v`), and the subgraph `H` separates `p₁` from `p₂` and
`p₃` from `p₄`. Then `H` has three components: one of `p₁, p₂` is apart from `u` in `H - uv`, and so from `p₃` and
`p₄` in `H`, as the edge `uv` joins at most the components of its ends. -/
private theorem bridge_three {H : SimpleGraph W} (hHG : H ≤ G) {u v : W}
    (hb : ¬ (G.deleteEdges {s(u, v)}).Reachable u v)
    (h2 : ∃ v w, ¬ H.Reachable v w ∧ ∀ u, H.Reachable u v ∨ H.Reachable u w)
    {p₁ p₂ p₃ p₄ : W} (h12 : ¬ H.Reachable p₁ p₂) (h34 : ¬ H.Reachable p₃ p₄)
    (h1 : (G.deleteEdges {s(u, v)}).Reachable p₁ u) (h2' : (G.deleteEdges {s(u, v)}).Reachable p₂ u)
    (h3 : (G.deleteEdges {s(u, v)}).Reachable p₃ v) (h4 : (G.deleteEdges {s(u, v)}).Reachable p₄ v) : False := by
  have hle : H.deleteEdges {s(u, v)} ≤ G.deleteEdges {s(u, v)} := deleteEdges_mono hHG
  have key : ∀ p, (G.deleteEdges {s(u, v)}).Reachable p u → ¬ (H.deleteEdges {s(u, v)}).Reachable p u →
      ¬ H.Reachable p p₃ ∧ ¬ H.Reachable p p₄ := by
    intro p hpu hpu'
    have aux : ∀ q, (G.deleteEdges {s(u, v)}).Reachable q v → ¬ H.Reachable p q := by
      intro q hq hpq
      rcases reachable_or_of_reachable (u := u) (v := v) hpq with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact hb (hpu.symm.trans ((h.mono hle).trans hq))
      · exact hpu' h
      · exact hb (hpu.symm.trans (h.mono hle))
    exact ⟨aux p₃ h3, aux p₄ h4⟩
  by_cases hp₁ : (H.deleteEdges {s(u, v)}).Reachable p₁ u
  · have hp₂ : ¬ (H.deleteEdges {s(u, v)}).Reachable p₂ u := fun hp₂ =>
      h12 ((hp₁.trans hp₂.symm).mono (deleteEdges_le _))
    obtain ⟨h23, h24⟩ := key p₂ h2' hp₂
    exact not_three h2 h23 h24 h34
  · obtain ⟨h13, h14⟩ := key p₁ h1 hp₁
    exact not_three h2 h13 h14 h34

/-- The frontier edges are the disjoint union of the frontier edges of the colours of `S`. -/
private theorem ncard_frontierEdges_eq_sum (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) :
    D.frontierEdges.ncard = ∑ s ∈ S.toFinset, {f | f ∈ D.frontierEdges ∧ σ f = s}.ncard := by
  let := Fintype.ofFinite W
  rw [Set.ncard_eq_toFinset_card' D.frontierEdges,
    Finset.card_eq_sum_card_fiberwise (f := σ) (t := S.toFinset) fun f hf => by
      simp only [Finset.mem_coe, Set.mem_toFinset] at hf ⊢
      exact color_mem h.splitNetwork hf.1]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext f
  simp

/-- `|S_c| + 2|S_i|`, as a sum over the splits of `S`. -/
private theorem count_eq_sum (S : Set (Split X)) :
    (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard =
      ∑ s ∈ S.toFinset, if s ∈ incompatibleSplits S then 2 else 1 := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, add_comm, mul_comm]
  congr 2
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp [incompatibleSplits]
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp only [compatibleSplits, incompatibleSplits]
    simp
    tauto

omit [Finite W] in
/-- Along a walk, a property of the vertices that changes across the edges of the colour `k` and only across them
changes exactly when the walk has an odd number of edges of the colour `k`. -/
private theorem iff_iff_even_count (k : Split X) (P : W → Prop)
    (hflip : ∀ a b, G.Adj a b → σ s(a, b) = k → (P a ↔ ¬ P b))
    (hkeep : ∀ a b, G.Adj a b → σ s(a, b) ≠ k → (P a ↔ P b)) {a b : W} (p : G.Walk a b) :
    (P a ↔ P b) ↔ Even ((p.edges.map σ).count k) := by
  induction p with
  | nil => simp
  | @cons a c b hac p ih =>
    rw [Walk.edges_cons, List.map_cons, List.count_cons]
    by_cases hk : σ s(a, c) = k
    · rw [hflip a c hac hk]
      simp only [hk, beq_self_eq_true, ite_true, Nat.even_add_one, ← ih]
      tauto
    · rw [hkeep a c hac hk]
      simp [Subtype.val_inj, hk, ih]

/-- A list of two values has the length of its two counts. -/
private theorem length_eq_count_add_count {k k' : Split X} (hkk : k ≠ k') (l : List (Split X))
    (hl : ∀ x ∈ l, x = k ∨ x = k') : l.length = l.count k + l.count k' := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, List.count_cons, List.count_cons, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    rcases hl x List.mem_cons_self with rfl | rfl
    · simp [Subtype.val_inj, hkk]
      omega
    · simp [Subtype.val_inj, Ne.symm hkk]
      omega

/-- **The side of `k`** of a vertex in a splits graph, for `k ∈ S`: a property of the vertices that holds on the labels
of a side `A` of `k` and only there, and changes across the edges of the colour `k` and only across them (the ends of
an edge of the colour `k` are apart in `G - k`, `not_reachable_deleteEdges_color`, which has two components,
`twoComponents`). -/
private theorem exists_side (h : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' S)) {k : Split X}
    (hk : k ∈ S) : ∃ A ∈ k.val, ∃ P : W → Prop, (∀ x, P (lab x) ↔ x ∈ A) ∧
      (∀ a b, G.Adj a b → σ s(a, b) = k → (P a ↔ ¬ P b)) ∧
      (∀ a b, G.Adj a b → σ s(a, b) ≠ k → (P a ↔ P b)) := by
  obtain ⟨A, hA, hsep⟩ := separates_of h hk
  obtain ⟨x₀, hx₀⟩ := (side_spec hA).1
  refine ⟨A, hA, fun w => (G.deleteEdges {e | σ e = k}).Reachable (lab x₀) w,
    fun x => (hsep x₀ x).trans (iff_true_left hx₀), fun a b hab habk => ?_, fun a b hab habk => ?_⟩
  · have hapart := not_reachable_deleteEdges_color (κ := splitToHRS ∘ σ) h.connected h.bipartite h.isometric hab
    rw [Function.comp_apply, setOf_comp_splitToHRS, habk] at hapart
    have h2 := reachable_or_of_two (twoComponents h hk) hapart (lab x₀)
    exact ⟨fun ha hb => hapart (ha.symm.trans hb), h2.resolve_right⟩
  · have hadj : (G.deleteEdges {e | σ e = k}).Adj a b := (deleteEdges_adj ..).2 ⟨hab, habk⟩
    exact ⟨fun ha => ha.trans hadj.reachable, fun hb => hb.trans hadj.symm.reachable⟩

/-- In a splits graph on two splits `s ≠ s'`, with the sides `α` of `s` and `β` of `s'`: a vertex is determined by its
sides, and two vertices differing in one side are adjacent. A shortest walk uses each colour at most once (the
colouring is isometric), and crosses the edges of a colour an odd number of times exactly when its ends are on
different sides of it (`iff_iff_even_count`). -/
private theorem sides_two {s s' : Split X} (h : IsSplitNetwork G (splitToHRS ∘ σ) lab (splitToHRS '' {s, s'}))
    (hne : s ≠ s') (α β : W → Prop) (hαf : ∀ a b, G.Adj a b → σ s(a, b) = s → (α a ↔ ¬ α b))
    (hαk : ∀ a b, G.Adj a b → σ s(a, b) ≠ s → (α a ↔ α b))
    (hβf : ∀ a b, G.Adj a b → σ s(a, b) = s' → (β a ↔ ¬ β b))
    (hβk : ∀ a b, G.Adj a b → σ s(a, b) ≠ s' → (β a ↔ β b)) :
    (∀ a b, (α a ↔ α b) → (β a ↔ β b) → a = b) ∧
      ∀ a b, ((α a ↔ α b) ↔ ¬ (β a ↔ β b)) → G.Adj a b := by
  have hshort : ∀ a b, ∃ p : G.Walk a b, p.length = (p.edges.map σ).count s + (p.edges.map σ).count s' ∧
      (p.edges.map σ).count s ≤ 1 ∧ (p.edges.map σ).count s' ≤ 1 := by
    intro a b
    obtain ⟨p, hp⟩ := h.connected.exists_walk_length_eq_dist a b
    have hnd : (p.edges.map σ).Nodup := by
      have := (h.isometric a b p p hp hp).1
      unfold External.HusonRuppScornavacca2010.walkColors at this
      rw [← List.map_map] at this
      exact this.of_map _
    refine ⟨p, ?_, List.nodup_iff_count_le_one.1 hnd s, List.nodup_iff_count_le_one.1 hnd s'⟩
    rw [← Walk.length_edges, ← List.length_map (f := σ)]
    refine length_eq_count_add_count hne _ fun k hk => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
    exact color_mem h (p.edges_subset_edgeSet he)
  refine ⟨fun a b ha hb => ?_, fun a b hab => ?_⟩
  · obtain ⟨p, hl, h1, h2⟩ := hshort a b
    have e1 := (iff_iff_even_count s α hαf hαk p).1 ha
    have e2 := (iff_iff_even_count s' β hβf hβk p).1 hb
    rw [Nat.even_iff] at e1 e2
    exact Walk.eq_of_length_eq_zero (p := p) (by omega)
  · obtain ⟨p, hl, h1, h2⟩ := hshort a b
    have e1 := iff_iff_even_count s α hαf hαk p
    have e2 := iff_iff_even_count s' β hβf hβk p
    rw [Nat.even_iff] at e1 e2
    refine Walk.adj_of_length_eq_one (p := p) ?_
    by_cases ha : α a ↔ α b
    · have hb := hab.1 ha
      rw [e1] at ha
      rw [e2] at hb
      omega
    · have hb : β a ↔ β b := by
        by_contra hc
        exact ha (hab.2 hc)
      rw [e1] at ha
      rw [e2] at hb
      omega

/-- **The graph of two incompatible splits is a 4-cycle**: with the sides `α`, `β` of the two splits as in
`sides_two`, and vertices `a₁, a₂, a₃, a₄` on the four pairs of sides, the graph is the 4-cycle `a₁ a₂ a₃ a₄`, its
edges coloured `s, s', s, s'`. -/
private theorem fourCycle_of_sides {s s' : Split X} (α β : W → Prop)
    (hαk : ∀ a b, G.Adj a b → σ s(a, b) ≠ s → (α a ↔ α b))
    (hβk : ∀ a b, G.Adj a b → σ s(a, b) ≠ s' → (β a ↔ β b))
    (hone : ∀ a b, G.Adj a b → ((α a ↔ α b) ↔ ¬ (β a ↔ β b)))
    (heq : ∀ a b, (α a ↔ α b) → (β a ↔ β b) → a = b)
    (hadj : ∀ a b, ((α a ↔ α b) ↔ ¬ (β a ↔ β b)) → G.Adj a b) {a₁ a₂ a₃ a₄ : W}
    (hα₁ : α a₁) (hβ₁ : β a₁) (hα₂ : ¬ α a₂) (hβ₂ : β a₂) (hα₃ : ¬ α a₃) (hβ₃ : ¬ β a₃) (hα₄ : α a₄)
    (hβ₄ : ¬ β a₄) :
    Nat.card W = 4 ∧ ∃ c : G.Walk a₁ a₁, c.IsCycle ∧ c.length = 4 ∧ (∀ e, e ∈ c.edges ↔ e ∈ G.edgeSet) ∧
      c.edges.map σ = [s, s', s, s'] := by
  have hall : ∀ w, w = a₁ ∨ w = a₂ ∨ w = a₃ ∨ w = a₄ := by
    intro w
    by_cases ha : α w <;> by_cases hb : β w
    · exact Or.inl (heq _ _ (by tauto) (by tauto))
    · exact Or.inr (Or.inr (Or.inr (heq _ _ (by tauto) (by tauto))))
    · exact Or.inr (Or.inl (heq _ _ (by tauto) (by tauto)))
    · exact Or.inr (Or.inr (Or.inl (heq _ _ (by tauto) (by tauto))))
  have h12 : G.Adj a₁ a₂ := hadj _ _ (by tauto)
  have h23 : G.Adj a₂ a₃ := hadj _ _ (by tauto)
  have h34 : G.Adj a₃ a₄ := hadj _ _ (by tauto)
  have h41 : G.Adj a₄ a₁ := hadj _ _ (by tauto)
  have hcolα : ∀ a b, G.Adj a b → ¬ (α a ↔ α b) → σ s(a, b) = s := fun a b hab hd => by
    by_contra hc
    exact hd (hαk a b hab hc)
  have hcolβ : ∀ a b, G.Adj a b → ¬ (β a ↔ β b) → σ s(a, b) = s' := fun a b hab hd => by
    by_contra hc
    exact hd (hβk a b hab hc)
  have hd12 : a₁ ≠ a₂ := fun h' => hα₂ (h' ▸ hα₁)
  have hd13 : a₁ ≠ a₃ := fun h' => hα₃ (h' ▸ hα₁)
  have hd14 : a₁ ≠ a₄ := fun h' => hβ₄ (h' ▸ hβ₁)
  have hd23 : a₂ ≠ a₃ := fun h' => hβ₃ (h' ▸ hβ₂)
  have hd24 : a₂ ≠ a₄ := fun h' => hβ₄ (h' ▸ hβ₂)
  have hd34 : a₃ ≠ a₄ := fun h' => hα₃ (h' ▸ hα₄)
  have hcyc : (Walk.cons h12 (.cons h23 (.cons h34 (.cons h41 .nil)))).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    simp [hd12, hd13, hd14, hd23, hd24, hd34, hd12.symm, hd13.symm, hd14.symm]
  refine ⟨?_, _, hcyc, rfl, fun e => ⟨fun he => Walk.edges_subset_edgeSet _ he, fun he => ?_⟩, ?_⟩
  · have : (Set.univ : Set W) = {a₁, a₂, a₃, a₄} := by
      ext w
      simpa using hall w
    rw [← Set.ncard_univ, this, Set.ncard_insert_of_notMem (by simp [hd12, hd13, hd14]),
      Set.ncard_insert_of_notMem (by simp [hd23, hd24]), Set.ncard_pair hd34]
  · induction e using Sym2.ind with | h x y => ?_
    have hxy : G.Adj x y := he
    have hxy' := hone x y hxy
    rcases hall x with rfl | rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl | rfl
    all_goals first
      | (simp; done)
      | (exfalso; simp only [hα₁, hβ₁, hα₂, hβ₂, hα₃, hβ₃, hα₄, hβ₄] at hxy'; simp at hxy')
  · simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil]
    rw [hcolα _ _ h12 (by tauto), hcolβ _ _ h23 (by tauto), hcolα _ _ h34 (by tauto), hcolβ _ _ h41 (by tauto)]

/-- A connected plane graph on four vertices that is a 4-cycle has all its edges on the frontier: it has two faces
(Euler's formula), and an edge, on a cycle, is on the frontier of two faces (Lemma 4.2.2 of Diestel), so of both, the
outer face among them. -/
private theorem frontierEdges_eq_of_fourCycle (hG : G.Connected) {u : W} {c : G.Walk u u} (hcyc : c.IsCycle)
    (hlen : c.length = 4) (hedges : ∀ e, e ∈ c.edges ↔ e ∈ G.edgeSet) (hW : Nat.card W = 4) :
    D.frontierEdges = G.edgeSet := by
  refine Set.Subset.antisymm (fun e he => he.1) fun e he => ⟨he, ?_⟩
  have hcardE : G.edgeSet.ncard = 4 := by
    have : G.edgeSet = (c.edges.toFinset : Set (Sym2 W)) := by
      ext e
      rw [Finset.mem_coe, List.mem_toFinset, hedges]
    rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hcyc.edges_nodup, Walk.length_edges, hlen]
  have hfaces : D.faces.ncard = 2 := by
    have := D.euler hG
    rw [hW, hcardE] at this
    omega
  obtain ⟨F₁, hF₁, F₂, hF₂, hF12, hiff, -⟩ := D.exists_two_faces_of_mem_cycle hcyc ((hedges e).2 he)
  have hF : {F₁, F₂} = D.faces := Set.eq_of_subset_of_ncard_le (by
    rintro F (rfl | rfl)
    exacts [hF₁, hF₂]) (by rw [hfaces, Set.ncard_pair hF12]) D.faces_finite
  have hO := D.outerFace_mem_faces
  rw [← hF] at hO
  exact (hiff _ D.outerFace_mem_faces).2 hO

/-! ### The lower bound -/

/-- "Each split in `S` must label at least one frontier edge, else deletion of edges labelled by that split would not
disconnect `N_S`" (lines 1392-1393). -/
theorem exists_mem_frontierEdges (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {s : Split X} (hs : s ∈ S) :
    ∃ e ∈ D.frontierEdges, σ e = s := by
  obtain ⟨A, hA, hsep⟩ := separates_of h.splitNetwork hs
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, -⟩ := side_spec hA
  rw [mem_compl] at hy
  by_contra hne
  push Not at hne
  -- the boundary of the outer face is connected and holds the labelled vertices
  have hB := D.boundary_connected h.splitNetwork.connected D.outerFace_mem_faces
  have hr := hB.coe ⟨lab x, h.outerLabelled x⟩ ⟨lab y, h.outerLabelled y⟩
  -- its edges are frontier edges, none of the colour `s`
  let φ : (D.boundary D.outerFace).coe →g G.deleteEdges {e | σ e = s} :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab => (deleteEdges_adj ..).2 ⟨hab.1, hne _ hab⟩ }
  exact hy (((hsep x y).1 (hr.map φ)).1 hx)

/-- A split colouring a single frontier edge colours no other edge, and that edge is a bridge: the outer face crosses
the colour class in pairs of darts, so both darts of the edge are on it, and a colour class is a bond ("if it were the
case that only one frontier edge in this splits graph were labelled by `s`, deletion of that edge must separate the
graph", lines 1402-1404). -/
theorem isBridge_of_frontier_eq_singleton (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {s : Split X}
    (hs : s ∈ S) {e : Sym2 W} (he : {f | f ∈ D.frontierEdges ∧ σ f = s} = {e}) :
    G.IsBridge e ∧ {f | f ∈ G.edgeSet ∧ σ f = s} = {e} := by
  have heF : e ∈ D.frontierEdges ∧ σ e = s := by
    have : e ∈ ({e} : Set (Sym2 W)) := rfl
    rw [← he] at this
    exact this
  have hmemF : ∀ f ∈ D.frontierEdges, σ f = s → f = e := fun f h1 h2 => by
    have : f ∈ {f | f ∈ D.frontierEdges ∧ σ f = s} := ⟨h1, h2⟩
    rw [he] at this
    exact this
  obtain ⟨A, hA, hsep⟩ := separates_of h.splitNetwork hs
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, -⟩ := side_spec hA
  rw [mem_compl] at hy
  set H := G.deleteEdges {e | σ e = s} with hH
  -- `C`: the component of `G - s` holding the labels of `A`
  set C : Set W := {w | H.Reachable (lab x) w} with hC
  have hxC : lab x ∈ C := Reachable.rfl
  have hyC : lab y ∉ C := fun h' => hy (((hsep x y).1 h').1 hx)
  have : Nontrivial W := ⟨⟨lab x, lab y, fun h' => hyC (h' ▸ hxC)⟩⟩
  obtain ⟨d₀, -, hfr, hfv⟩ := D.exists_dartFace_eq_outerFace h.splitNetwork.connected
  set R := D.rotationSystem
  -- a dart crossing `C` has the colour `s`
  have hcross : ∀ z : G.Dart, z.fst ∈ C → z.snd ∉ C → σ z.edge = s := fun z hz hz' => by
    by_contra hne
    exact hz' (Reachable.trans hz ((deleteEdges_adj ..).2 ⟨z.adj, hne⟩).reachable)
  have hcross' : ∀ z : G.Dart, z.fst ∉ C → z.snd ∈ C → σ z.edge = s := fun z hz hz' => by
    by_contra hne
    exact hz (Reachable.trans hz' ((deleteEdges_adj ..).2 ⟨z.adj.symm, by rwa [Sym2.eq_swap]⟩).reachable)
  -- the outer face leaves `C` along a dart of `e`
  obtain ⟨dx, hdx, hdx'⟩ := (hfv (lab x)).1 (h.outerLabelled x)
  obtain ⟨dy, hdy, hdy'⟩ := (hfv (lab y)).1 (h.outerLabelled y)
  obtain ⟨z, hz, hzC, hzC'⟩ :=
    R.exists_sameFace_fst_mem_snd_notMem C hdx' hdy' (by rw [hdx]; exact hxC) (by rw [hdy]; exact hyC)
  have hze : z.edge = e := hmemF _ ((hfr _).2 ⟨z, rfl, hz⟩) (hcross z hzC hzC')
  -- and enters it again, along a dart of `e`
  obtain ⟨z', hz', hz'C, hz'C'⟩ : ∃ z', R.toMap.SameFace d₀ z' ∧ z'.fst ∉ C ∧ z'.snd ∈ C := by
    have hpos : 0 < {z | R.toMap.SameFace d₀ z ∧ z.fst ∈ C ∧ z.snd ∉ C}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨z, hz, hzC, hzC'⟩
    rw [R.ncard_sameFace_out_eq_in C d₀] at hpos
    exact Set.nonempty_of_ncard_ne_zero hpos.ne'
  have hz'e : z'.edge = e := hmemF _ ((hfr _).2 ⟨z', rfl, hz'⟩) (hcross' z' hz'C hz'C')
  have hz'z : z' = z.symm := by
    rcases (dart_edge_eq_iff z' z).1 (hz'e.trans hze.symm) with h' | h'
    · exact absurd (h' ▸ hzC) hz'C
    · exact h'
  -- both darts of `e` are on the outer face: `e` is a bridge
  have hbr : G.IsBridge e := by
    rw [← hze, R.isBridge_iff_sameFace D.isPlanar_rotationSystem z]
    exact hz.symm.trans (hz'z ▸ hz')
  refine ⟨hbr, Set.Subset.antisymm ?_ fun f hf => ?_⟩
  · -- the colour class is a bond, so the bridge is all of it
    rintro f ⟨hf, hfs⟩
    by_contra hfe
    have h2 := twoComponents h.splitNetwork hs
    induction e using Sym2.ind with | h u v => ?_
    induction f using Sym2.ind with | h a b => ?_
    have hHe : H ≤ G.deleteEdges {s(u, v)} := deleteEdges_anti (by
      rintro _ rfl
      exact heF.2)
    have huv : ¬ H.Reachable u v := by
      have := not_reachable_deleteEdges_color (κ := splitToHRS ∘ σ) h.splitNetwork.connected
        h.splitNetwork.bipartite h.splitNetwork.isometric (G.mem_edgeSet.1 heF.1.1)
      rwa [Function.comp_apply, setOf_comp_splitToHRS, heF.2] at this
    have hab : ¬ H.Reachable a b := by
      have := not_reachable_deleteEdges_color (κ := splitToHRS ∘ σ) h.splitNetwork.connected
        h.splitNetwork.bipartite h.splitNetwork.isometric (G.mem_edgeSet.1 hf)
      rwa [Function.comp_apply, setOf_comp_splitToHRS, hfs] at this
    have hab' : (G.deleteEdges {s(u, v)}).Adj a b := (deleteEdges_adj ..).2 ⟨hf, hfe⟩
    rw [isBridge_iff] at hbr
    rcases reachable_or_of_two h2 huv a with ha | ha <;>
      rcases reachable_or_of_two h2 huv b with hb | hb
    · exact hab (ha.trans hb.symm)
    · exact hbr ((ha.mono hHe).symm.trans (hab'.reachable.trans (hb.mono hHe)))
    · exact hbr ((hb.mono hHe).symm.trans (hab'.symm.reachable.trans (ha.mono hHe)))
    · exact hab (ha.trans hb.symm)
  · rw [Set.mem_singleton_iff.1 hf]
    exact ⟨heF.1.1, heF.2⟩

/-- The colour of a bridge is compatible with every split: if `s'` were incompatible with it, deleting the edges of the
colour `s'` would disconnect each side of the bridge and leave at least three components ("this implies that deleting
only the `s'` edges in `N_S` separates the graph into at least 3 components, which contradicts that it is a splits
graph", lines 1406-1408). -/
theorem mem_compatibleSplits_of_isBridge (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {e : Sym2 W}
    (he : e ∈ G.edgeSet) (hb : G.IsBridge e) : σ e ∈ compatibleSplits S := by
  induction e using Sym2.ind with | h u v => ?_
  have hsS := color_mem h.splitNetwork he
  refine ⟨hsS, fun t ht => ?_⟩
  by_contra hst
  obtain ⟨A, hA, hsepA⟩ := separates_of h.splitNetwork hsS
  obtain ⟨B, hB, hsepB⟩ := separates_of h.splitNetwork ht
  -- the four classes of taxa cut by `s = σ(uv)` and `t`
  obtain ⟨x₁, hx₁⟩ := inter_nonempty_of_not_compatible hst hA hB
  obtain ⟨x₂, hx₂⟩ := inter_nonempty_of_not_compatible hst hA (compl_mem_of_mem hB)
  obtain ⟨x₃, hx₃⟩ := inter_nonempty_of_not_compatible hst (compl_mem_of_mem hA) hB
  obtain ⟨x₄, hx₄⟩ := inter_nonempty_of_not_compatible hst (compl_mem_of_mem hA) (compl_mem_of_mem hB)
  simp only [mem_inter, mem_compl] at hx₁ hx₂ hx₃ hx₄
  set Hs := G.deleteEdges {f | σ f = σ s(u, v)}
  set Ht := G.deleteEdges {f | σ f = t}
  have h2t := twoComponents h.splitNetwork ht
  -- in `G - s`, every vertex reaches the labels of `A` or those of `Aᶜ`
  have h13 : ¬ Hs.Reachable (lab x₁) (lab x₃) := fun h' => hx₃.1 (((hsepA x₁ x₃).1 h').1 hx₁.1)
  have hall := reachable_or_of_two (twoComponents h.splitNetwork hsS) h13
  have hA' : ∀ x ∈ A, Hs.Reachable (lab x) (lab x₁) := fun x hx => (hsepA x x₁).2 (iff_of_true hx hx₁.1)
  have hAc' : ∀ x ∉ A, Hs.Reachable (lab x) (lab x₃) := fun x hx => (hsepA x x₃).2 (iff_of_false hx hx₃.1)
  -- in `G - t`, the labels on either side of the bridge are cut in two
  have h12 : ¬ Ht.Reachable (lab x₁) (lab x₂) := fun h' => hx₂.2 (((hsepB x₁ x₂).1 h').1 hx₁.2)
  have h34 : ¬ Ht.Reachable (lab x₃) (lab x₄) := fun h' => hx₄.2 (((hsepB x₃ x₄).1 h').1 hx₃.2)
  have hHs : Hs ≤ G.deleteEdges {s(u, v)} := deleteEdges_anti (by rintro _ rfl; exact rfl)
  have hHs' : Hs ≤ G.deleteEdges {s(v, u)} := by rw [Sym2.eq_swap]; exact hHs
  rw [isBridge_iff] at hb
  have hb' : ¬ (G.deleteEdges {s(v, u)}).Reachable v u := by
    rw [Sym2.eq_swap]
    exact fun h' => hb h'.symm
  rcases hall u with hu | hu <;> rcases hall v with hv | hv
  · exact hb ((hu.trans hv.symm).mono hHs)
  · exact bridge_three (deleteEdges_le _) hb h2t h12 h34 (((hA' x₁ hx₁.1).trans hu.symm).mono hHs)
      (((hA' x₂ hx₂.1).trans hu.symm).mono hHs) (((hAc' x₃ hx₃.1).trans hv.symm).mono hHs)
      (((hAc' x₄ hx₄.1).trans hv.symm).mono hHs)
  · exact bridge_three (deleteEdges_le _) hb' h2t h12 h34 (((hA' x₁ hx₁.1).trans hv.symm).mono hHs')
      (((hA' x₂ hx₂.1).trans hv.symm).mono hHs') (((hAc' x₃ hx₃.1).trans hu.symm).mono hHs')
      (((hAc' x₄ hx₄.1).trans hu.symm).mono hHs')
  · exact hb ((hu.trans hv.symm).mono hHs)

/-- "Thus `s` labels at least 2 frontier edges" (lines 1408-1409): a split incompatible with another of `S` colours at
least two frontier edges. -/
theorem two_le_ncard_frontier (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {s : Split X}
    (hs : s ∈ incompatibleSplits S) : 2 ≤ {f | f ∈ D.frontierEdges ∧ σ f = s}.ncard := by
  obtain ⟨hsS, s', hs'S, hss'⟩ := hs
  -- "by contracting all other splits we obtain a split network depicting only these two"
  obtain ⟨n, G', σ', lab', D', ι, h', hcol, hfr, hinj, -⟩ := exists_contract h (S \ {s, s'})
  rw [Set.sdiff_sdiff_cancel_left (Set.insert_subset hsS (Set.singleton_subset_iff.2 hs'S))] at h'
  have hsmem : s ∈ ({s, s'} : Set (Split X)) := Set.mem_insert _ _
  -- there, a single frontier edge of the colour `s` would be a bridge, of a colour compatible with `s'`
  obtain ⟨e₁, he₁, he₁s⟩ := exists_mem_frontierEdges h' hsmem
  obtain ⟨e₂, he₂, he₂s, h21⟩ : ∃ e₂ ∈ D'.frontierEdges, σ' e₂ = s ∧ e₂ ≠ e₁ := by
    by_contra hcon
    push Not at hcon
    have hsing : {f | f ∈ D'.frontierEdges ∧ σ' f = s} = {e₁} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨he₁, he₁s⟩, fun f hf => hcon f hf.1 hf.2⟩
    have := mem_compatibleSplits_of_isBridge h' he₁.1 (isBridge_of_frontier_eq_singleton h' hsmem hsing).1
    rw [he₁s] at this
    exact hss' (this.2 s' (Set.mem_insert_of_mem _ rfl))
  -- "frontier edges resulting from contraction must arise from frontier edges in the original splits graph"
  have hsub : {ι e₁, ι e₂} ⊆ {f | f ∈ D.frontierEdges ∧ σ f = s} := by
    rintro f (rfl | rfl)
    · exact ⟨hfr e₁ he₁, (hcol e₁ he₁.1).2.trans he₁s⟩
    · exact ⟨hfr e₂ he₂, (hcol e₂ he₂.1).2.trans he₂s⟩
  have hne : ι e₁ ≠ ι e₂ := fun heq => h21 (hinj he₂.1 he₁.1 heq.symm)
  calc 2 = ({ι e₁, ι e₂} : Set (Sym2 W)).ncard := (Set.ncard_pair hne).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- "It follows that any splits graph has at least `|S_c| + 2|S_i|` frontier edges" (lines 1411-1412). -/
theorem le_ncard_frontierEdges (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) :
    (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard ≤ D.frontierEdges.ncard := by
  rw [count_eq_sum, ncard_frontierEdges_eq_sum h]
  refine Finset.sum_le_sum fun s hs => ?_
  split_ifs with hi
  · exact two_le_ncard_frontier h hi
  · obtain ⟨e, he, hes⟩ := exists_mem_frontierEdges h (Set.mem_toFinset.1 hs)
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨e, he, hes⟩


/-- **Two incompatible splits** (lines 1425-1429): an outer-labelled planar splits graph on two incompatible splits is
a 4-cycle, all of whose edges are frontier edges, "with edges labelled in order `s, s', s, s'`" from a suitable start:
its vertices are the four classes of taxa cut by both splits.

"By considering all possible such graphs" (line 1428): a vertex is determined by its sides of `s` and `s'`, two
vertices are adjacent when they differ in one side (`sides_two`), and the four pairs of sides hold labels, as the
splits are incompatible; so the graph is the 4-cycle coloured `s, s', s, s'` (`fourCycle_of_sides`). It has no vertex
inside: its edges are frontier edges (`frontierEdges_eq_of_fourCycle`). -/
theorem isFourCycle_of_incompatible {s s' : Split X} (h : IsOuterLabelledPlanarSplitsGraph {s, s'} G σ lab D)
    (hss : ¬ s.Compatible s') :
    D.frontierEdges = G.edgeSet ∧
      ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = 4 ∧ (∀ e, e ∈ c.edges ↔ e ∈ G.edgeSet) ∧
        c.edges.map σ = [s, s', s, s'] := by
  have hN := h.splitNetwork
  have hne : s ≠ s' := fun heq => hss (heq ▸ compatible_self s)
  have hcol : ∀ a b, G.Adj a b → σ s(a, b) = s ∨ σ s(a, b) = s' := fun a b hab => color_mem hN hab
  obtain ⟨A, hA, α, hα, hαf, hαk⟩ := exists_side hN (Set.mem_insert s {s'})
  obtain ⟨B, hB, β, hβ, hβf, hβk⟩ := exists_side hN (Set.mem_insert_of_mem s rfl)
  obtain ⟨heq, hadj⟩ := sides_two hN hne α β hαf hαk hβf hβk
  have hone : ∀ a b, G.Adj a b → ((α a ↔ α b) ↔ ¬ (β a ↔ β b)) := by
    intro a b hab
    rcases hcol a b hab with hc | hc
    · rw [hαf a b hab hc, hβk a b hab (hc ▸ hne)]
      tauto
    · rw [hαk a b hab (hc ▸ hne.symm), hβf a b hab hc]
      tauto
  -- the four classes of taxa cut by `s` and `s'`
  obtain ⟨x₁, hx₁⟩ := inter_nonempty_of_not_compatible hss hA hB
  obtain ⟨x₂, hx₂⟩ := inter_nonempty_of_not_compatible hss (compl_mem_of_mem hA) hB
  obtain ⟨x₃, hx₃⟩ := inter_nonempty_of_not_compatible hss (compl_mem_of_mem hA) (compl_mem_of_mem hB)
  obtain ⟨x₄, hx₄⟩ := inter_nonempty_of_not_compatible hss hA (compl_mem_of_mem hB)
  simp only [mem_inter, mem_compl] at hx₁ hx₂ hx₃ hx₄
  obtain ⟨hW, c, hcyc, hlen, hedges, hcolc⟩ := fourCycle_of_sides α β hαk hβk hone heq hadj
    ((hα x₁).2 hx₁.1) ((hβ x₁).2 hx₁.2) (fun h' => hx₂.1 ((hα x₂).1 h')) ((hβ x₂).2 hx₂.2)
    (fun h' => hx₃.1 ((hα x₃).1 h')) (fun h' => hx₃.2 ((hβ x₃).1 h')) ((hα x₄).2 hx₄.1)
    (fun h' => hx₄.2 ((hβ x₄).1 h'))
  exact ⟨frontierEdges_eq_of_fourCycle hN.connected hcyc hlen hedges hW, _, c, hcyc, hlen, hedges, hcolc⟩

/-! ### Existence and the count -/

/-- In a splits graph with `|S_c| + 2|S_i|` frontier edges, a split of `S_c` colours one of them and a split of `S_i`
two: the lower bounds of `le_ncard_frontierEdges` add up to the count. -/
private theorem ncard_color_eq (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D)
    (hcount : D.frontierEdges.ncard = (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard) {s : Split X}
    (hs : s ∈ S) : {f | f ∈ D.frontierEdges ∧ σ f = s}.ncard = if s ∈ incompatibleSplits S then 2 else 1 := by
  rw [count_eq_sum, ncard_frontierEdges_eq_sum h] at hcount
  have hle : ∀ t ∈ S.toFinset,
      (if t ∈ incompatibleSplits S then 2 else 1) ≤ {f | f ∈ D.frontierEdges ∧ σ f = t}.ncard := by
    intro t ht
    split_ifs with hi
    · exact two_le_ncard_frontier h hi
    · obtain ⟨e, he, het⟩ := exists_mem_frontierEdges h (Set.mem_toFinset.1 ht)
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨e, he, het⟩
  exact ((Finset.sum_eq_sum_iff_of_le hle).1 hcount.symm s (Set.mem_toFinset.2 hs)).symm

/-- A split compatible with all the others is not among those incompatible with one. -/
private theorem notMem_incompatibleSplits {s : Split X} (hs : s ∈ compatibleSplits S) :
    s ∉ incompatibleSplits S := fun ⟨_, t, ht, hst⟩ => hst (hs.2 t ht)

/-- Compatibility of splits is symmetric. -/
private theorem compatible_comm {s t : Split X} (h : s.Compatible t) : t.Compatible s := by
  obtain ⟨A, hA, B, hB, hd⟩ := h
  exact ⟨B, hB, A, hA, hd.symm⟩

/-- A trivial split is compatible with every split. -/
private theorem compatible_of_isTrivialSplit {t : Split X} (ht : IsTrivialSplit (splitToHRS t)) (s : Split X) :
    s.Compatible t := by
  obtain ⟨A, hA, hA1⟩ := ht
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hA1
  obtain ⟨C, -, -, hs⟩ := s.property
  by_cases hx : x ∈ C
  · exact ⟨Cᶜ, by rw [hs]; simp, {x}, hA, by simpa using hx⟩
  · exact ⟨C, by rw [hs]; simp, {x}, hA, by simpa using hx⟩

/-- A trivial split is circular for every ordering of at least two taxa: `{x_p}` is an interval, and so is the
complement of `{x_n}`. -/
private theorem isCircularOrdering_trivial (σ₀ : Fin (Fintype.card X) ≃ X) (h2 : 2 ≤ Fintype.card X) :
    IsCircularOrdering σ₀ {s | IsTrivialSplit (splitToHRS s)} := by
  intro t ht
  obtain ⟨A, hA, hA1⟩ := ht
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hA1
  have hx := (σ₀.symm x).isLt
  by_cases hi : (σ₀.symm x : ℕ) + 1 < Fintype.card X
  · refine ⟨σ₀.symm x, σ₀.symm x, le_rfl, hi, ?_⟩
    have : orderInterval σ₀ (σ₀.symm x) (σ₀.symm x) = {x} := by
      ext y
      simp only [orderInterval, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        exact σ₀.symm.injective (Fin.ext (le_antisymm h.2 h.1))
      · rintro rfl
        exact ⟨le_rfl, le_rfl⟩
    rw [this]
    exact hA
  · refine ⟨0, Fintype.card X - 2, Nat.zero_le _, by omega, ?_⟩
    have : orderInterval σ₀ 0 (Fintype.card X - 2) = {x}ᶜ := by
      ext y
      simp only [orderInterval, mem_filter, mem_univ, true_and, mem_compl, mem_singleton, Nat.zero_le]
      constructor
      · rintro h rfl
        omega
      · intro hy
        have hne : (σ₀.symm y : ℕ) ≠ σ₀.symm x := fun h' => hy (σ₀.symm.injective (Fin.ext h'))
        have := (σ₀.symm y).isLt
        omega
    rw [this]
    exact compl_mem_of_mem hA

/-- The splits of `S`, read as those of Huson, Rupp and Scornavacca, are those that the output of the Circular
Network Algorithm represents when `S` holds the trivial splits. -/
private theorem outputSplits_image {S : Set (Split X)} (hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S) :
    outputSplits (splitToHRS '' S) = splitToHRS '' S := by
  refine Set.union_eq_left.2 fun k hk => ⟨splitToHRS.symm k, hO _ ?_, Equiv.apply_symm_apply _ _⟩
  rw [Equiv.apply_symm_apply]
  exact hk

/-- **The output of the Circular Network Algorithm**, for a circular `S` holding the trivial splits on at least three
taxa: an outer-labelled planar splits graph on `S`
(`External.DressHuson2004.isOuterLabeledPlaneSplitsGraph_of_isDrawing`,
`isOuterLabelledPlanarSplitsGraph_of_isOuterLabeled`) with `|S_c| + 2|S_i|` frontier edges
(`External.DressHuson2004.ncard_frontierEdges_of_isDrawing`). -/
private theorem cna_spec {σ₀ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)} (hσ : IsCircularOrdering σ₀ S)
    (hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S) (h3 : 3 ≤ Fintype.card X) {L : List (Split X)}
    (hL : IsProcessingOrder σ₀ (splitToHRS '' S) (L.map splitToHRS)) {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing}
    (hD : IsDrawing (run σ₀ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D) :
    IsOuterLabelledPlanarSplitsGraph S G col lab D ∧
      D.frontierEdges.ncard = (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard := by
  have hσ' := isCircularFor_iff.2 hσ
  have hout := External.DressHuson2004.isOuterLabeledPlaneSplitsGraph_of_isDrawing h3 hσ' hL hD
  rw [outputSplits_image hO] at hout
  refine ⟨isOuterLabelledPlanarSplitsGraph_of_isOuterLabeled hout, ?_⟩
  rw [External.DressHuson2004.ncard_frontierEdges_of_isDrawing h3 hσ' hL hD, outputSplits_image hO]
  have hc : {k | k ∈ splitToHRS '' S ∧ ∀ t ∈ splitToHRS '' S, k.Compatible t} =
      splitToHRS '' compatibleSplits S := by
    ext k
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hall⟩
      exact ⟨s, ⟨hs, fun t ht => hall _ ⟨t, ht, rfl⟩⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hall⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact hall t ht⟩
  have hi : {k | k ∈ splitToHRS '' S ∧ ∃ t ∈ splitToHRS '' S, ¬ k.Compatible t} =
      splitToHRS '' incompatibleSplits S := by
    ext k
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, hst⟩
      exact ⟨s, ⟨hs, t, ht, hst⟩, rfl⟩
    · rintro ⟨s, ⟨hs, t, ht, hst⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, hst⟩
  rw [hc, hi, Set.ncard_image_of_injective _ splitToHRS.injective,
    Set.ncard_image_of_injective _ splitToHRS.injective]

/-- On at least three taxa, a circular `S` has an outer-labelled planar splits graph with at most `|S_c| + 2|S_i|`
frontier edges: the output of the Circular Network Algorithm on `S` with the trivial splits added (`cna_spec`) has one
or two frontier edges of each colour (`ncard_color_eq`), and contracting its trivial splits not in `S`
(`exists_contract`) leaves at most as many frontier edges of each colour of `S`, which has the same compatible splits,
the trivial splits being compatible with every split. -/
private theorem exists_le_of_three (hS : IsCircular S) (h3 : 3 ≤ Fintype.card X) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing),
      IsOuterLabelledPlanarSplitsGraph S G' σ' lab' D' ∧
        D'.frontierEdges.ncard ≤ (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard := by
  obtain ⟨σ₀, hσ⟩ := hS
  set S' := S ∪ {s | IsTrivialSplit (splitToHRS s)} with hS'
  have hσ' : IsCircularOrdering σ₀ S' := fun s hs =>
    hs.elim (hσ s) (isCircularOrdering_trivial σ₀ (by omega) s)
  have hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S' := fun s hs => Or.inr hs
  obtain ⟨L', hL'⟩ := External.DressHuson2004.exists_isProcessingOrder σ₀ (splitToHRS '' S')
  have hLL : (L'.map splitToHRS.symm).map splitToHRS = L' := by simp [List.map_map]
  rw [← hLL] at hL'
  obtain ⟨n, G, col, lab, D, hD⟩ := External.DressHuson2004.exists_isDrawing h3 (isCircularFor_iff.2 hσ') hL'
  have hD' : IsDrawing (run σ₀ ((L'.map splitToHRS.symm).map splitToHRS)) G
      (splitToHRS ∘ (splitToHRS.symm ∘ col)) lab D := by
    have : splitToHRS ∘ (splitToHRS.symm ∘ col) = col := by
      funext e
      simp
    rwa [this]
  obtain ⟨hG, hcount⟩ := cna_spec hσ' hO h3 hL' hD'
  obtain ⟨m, G₂, σ₂, lab₂, D₂, ι, h₂, hι, hfr, hinj, -⟩ := exists_contract hG (S' \ S)
  rw [Set.sdiff_sdiff_cancel_left Set.subset_union_left] at h₂
  refine ⟨m, G₂, σ₂, lab₂, D₂, h₂, ?_⟩
  rw [ncard_frontierEdges_eq_sum h₂, count_eq_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hsS := Set.mem_toFinset.1 hs
  have hiff : s ∈ incompatibleSplits S' ↔ s ∈ incompatibleSplits S := by
    constructor
    · rintro ⟨-, t, ht, hst⟩
      rcases ht with ht | ht
      · exact ⟨hsS, t, ht, hst⟩
      · exact absurd (compatible_of_isTrivialSplit ht s) hst
    · rintro ⟨-, t, ht, hst⟩
      exact ⟨Or.inl hsS, t, Or.inl ht, hst⟩
  calc {f | f ∈ D₂.frontierEdges ∧ σ₂ f = s}.ncard
      ≤ {f | f ∈ D.frontierEdges ∧ (splitToHRS.symm ∘ col) f = s}.ncard :=
        Set.ncard_le_ncard_of_injOn ι (fun f hf => ⟨hfr f hf.1, (hι f hf.1.1).2.trans hf.2⟩)
          (hinj.mono fun f hf => hf.1.1) (Set.toFinite _)
    _ = if s ∈ incompatibleSplits S' then 2 else 1 := ncard_color_eq hG hcount (Or.inl hsS)
    _ = if s ∈ incompatibleSplits S then 2 else 1 := by rw [if_congr hiff rfl rfl]

/-- On at most two taxa, there is at most one split: each side has a single taxon. -/
private theorem split_eq_of_card_le_two (h2 : Fintype.card X ≤ 2) (s t : Split X) : s = t := by
  have hside : ∀ (u : Split X) {A : Finset X}, A ∈ u.val → A.card = 1 := by
    intro u A hA
    obtain ⟨B, hB, hBc, hu⟩ := u.property
    have hc : B.card + Bᶜ.card = Fintype.card X := by rw [Finset.card_compl]; have := B.card_le_univ; omega
    have h1 := hB.card_pos
    have h2' := hBc.card_pos
    rw [hu] at hA
    rcases mem_insert.1 hA with rfl | h
    · omega
    · rw [mem_singleton.1 h]
      omega
  obtain ⟨A, hA, -, hs⟩ := s.property
  obtain ⟨B, hB, -, ht⟩ := t.property
  have hAs : A ∈ s.val := by rw [hs]; exact mem_insert_self _ _
  have hBt : B ∈ t.val := by rw [ht]; exact mem_insert_self _ _
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (hside t hBt)
  apply Subtype.ext
  rw [hs, ht]
  by_cases hbA : b ∈ A
  · have : B = A := Finset.eq_of_subset_of_card_le (by rw [hb]; simpa using hbA)
      (by rw [hside s hAs, hside t hBt])
    rw [this]
  · have hAc : Aᶜ ∈ s.val := by rw [hs]; exact mem_insert_of_mem (mem_singleton_self _)
    have : B = Aᶜ := Finset.eq_of_subset_of_card_le (by rw [hb]; simpa using hbA)
      (by rw [hside s hAc, hside t hBt])
    rw [this, compl_compl, pair_comm]

/-- The drawing of a single vertex. -/
private def pointDrawing : (⊥ : SimpleGraph (Fin 1)).PlaneDrawing where
  pos _ := 0
  pos_injective a b _ := Subsingleton.elim a b
  arc _ := default
  map_eq _ he := absurd he (by simp)
  pos_notMem_inner _ he := absurd he (by simp)
  disjoint_inner _ he := absurd he (by simp)

/-- The single vertex is on the frontier of its drawing: the outer face, a nonempty proper subset of the plane, has a
nonempty frontier, which lies in the drawing. -/
private theorem mem_frontierVerts_pointDrawing (v : Fin 1) : v ∈ pointDrawing.frontierVerts := by
  set D := pointDrawing
  have hO := D.outerFace_mem_faces
  have hOc : D.outerFace ⊆ D.pointsᶜ := PlaneGraphAux.subset_compl_of_mem_regions hO
  have hpts : D.points = {0} := by
    ext z
    simp [SimpleGraph.PlaneDrawing.points, D, pointDrawing]
  obtain ⟨p, hp⟩ : (frontier D.outerFace).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hc
    rcases hc with hc | hc
    · exact (D.isConnected_of_mem_faces hO).nonempty.ne_empty hc
    · have := hOc (hc ▸ Set.mem_univ (0 : ℂ))
      rw [hpts] at this
      exact this rfl
  have := D.frontier_subset_points hO hp
  rw [hpts] at this
  show D.pos v ∈ frontier D.outerFace
  rw [Set.mem_singleton_iff.1 this] at hp
  exact hp

/-- The drawing of a single edge, a segment. -/
private def edgeDrawing : (⊤ : SimpleGraph (Fin 2)).PlaneDrawing where
  pos i := ((i : ℕ) : ℂ)
  pos_injective a b h := Fin.ext (by simpa using h)
  arc _ := PolygonalArc.ofSegment 0 1 zero_ne_one
  map_eq e he := by
    induction e using Sym2.ind with | h a b => ?_
    have hab : a ≠ b := he
    simp only [PolygonalArc.start, PolygonalArc.finish, PolygonalArc.ofSegment, Sym2.map_mk]
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
  pos_notMem_inner _ _ v := by
    simp only [PolygonalArc.inner, PolygonalArc.start, PolygonalArc.finish, PolygonalArc.ofSegment]
    fin_cases v <;> simp
  disjoint_inner e he e' he' hne := by
    exfalso
    induction e using Sym2.ind with | h a b => ?_
    induction e' using Sym2.ind with | h a' b' => ?_
    have hab : a ≠ b := he
    have hab' : a' ≠ b' := he'
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp_all [Sym2.eq_swap]

/-- `⊤` on two vertices has no cycle. -/
private theorem isAcyclic_top_two : (⊤ : SimpleGraph (Fin 2)).IsAcyclic := by
  intro v c hc
  have h3 := hc.three_le_length
  have hnd := hc.support_nodup
  have := hnd.length_le_card
  rw [List.length_tail, Walk.length_support, Fintype.card_fin] at this
  omega

/-- Both vertices of the single edge are on the frontier: the drawing has one face (Proposition 4.2.4 of Diestel), on
the right of each dart. -/
private theorem mem_frontierVerts_edgeDrawing (v : Fin 2) : v ∈ edgeDrawing.frontierVerts := by
  set D := edgeDrawing
  have hO := D.outerFace_mem_faces
  have hfaces := D.faces_eq_of_isAcyclic isAcyclic_top_two
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj v (if v = 0 then 1 else 0) := by
    fin_cases v <;> simp
  show D.pos v ∈ frontier D.outerFace
  rw [D.pos_mem_frontier_iff hO ⟨_, hadj⟩]
  refine ⟨⟨(v, _), hadj⟩, rfl, ?_⟩
  have := D.dartFace_mem_faces ⟨(v, _), hadj⟩
  rwa [hfaces] at this

/-- On two taxa, a splits graph with at most `|S_c| + 2|S_i|` frontier edges: a single vertex if `S` is empty, a single
edge otherwise, `S` then being the one split of the two taxa. -/
private theorem exists_le_of_two (hX : Fintype.card X = 2) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing),
      IsOuterLabelledPlanarSplitsGraph S G' σ' lab' D' ∧
        D'.frontierEdges.ncard ≤ (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard := by
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card X by omega)
  let s₀ : Split X := ⟨{{x}, {x}ᶜ}, {x}, singleton_nonempty x, ⟨y, by simp [hxy.symm]⟩, rfl⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₁, hs₁⟩
  · -- a single vertex
    have hnil : ∀ {u v : Fin 1} (p : (⊥ : SimpleGraph (Fin 1)).Walk u v), p.edges = [] := fun p =>
      List.eq_nil_iff_forall_not_mem.2 fun e he => by simpa using p.edges_subset_edgeSet he
    refine ⟨1, ⊥, fun _ => s₀, fun _ => 0, pointDrawing,
      ⟨⟨connected_bot_iff.2 ⟨inferInstance, inferInstance⟩, IsBipartite.bot _, fun u v p q _ _ => ?_,
        fun e he => absurd he (by simp), fun s hs => absurd hs (by simp),
        fun s hs => absurd hs (by simp)⟩, fun x => mem_frontierVerts_pointDrawing _⟩, ?_⟩
    · simp [External.HusonRuppScornavacca2010.walkColors, hnil]
    · calc pointDrawing.frontierEdges.ncard ≤ (⊥ : SimpleGraph (Fin 1)).edgeSet.ncard :=
            Set.ncard_le_ncard (fun e he => he.1) (Set.toFinite _)
        _ = 0 := by simp
        _ ≤ _ := Nat.zero_le _
  · -- a single edge
    obtain rfl : S = {s₁} := Set.eq_singleton_iff_unique_mem.2
      ⟨hs₁, fun t _ => split_eq_of_card_le_two (by omega) t s₁⟩
    obtain ⟨A, -, -, hs₁A⟩ := s₁.property
    have hA : A ∈ s₁.val := by rw [hs₁A]; exact mem_insert_self _ _
    have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
    have hedge : ∀ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet, e = s(0, 1) := by
      intro e he
      induction e using Sym2.ind with | h a b => ?_
      have hab : a ≠ b := he
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    have hdist : ∀ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).dist u v ≤ 1 := by
      intro u v
      by_cases huv : u = v
      · rw [huv, SimpleGraph.dist_self]
        exact Nat.zero_le _
      · rw [dist_eq_one_iff_adj.2 huv]
    refine ⟨2, ⊤, fun _ => s₁, fun z => if z ∈ A then 0 else 1, edgeDrawing,
      ⟨⟨connected_top, ⟨Coloring.mk (fun v => v) fun h => h⟩, fun u v p q hp hq => ?_, fun e _ => ⟨s₁, rfl, rfl⟩,
        fun s hs => ⟨s(0, 1), h01, by
          obtain ⟨t, ht, rfl⟩ := hs
          rw [Set.mem_singleton_iff.1 ht]
          rfl⟩, fun s hs => ?_⟩,
        fun z => mem_frontierVerts_edgeDrawing _⟩, ?_⟩
    · have hw : ∀ (r : (⊤ : SimpleGraph (Fin 2)).Walk u v),
          External.HusonRuppScornavacca2010.walkColors (splitToHRS ∘ fun _ => s₁) r =
            List.replicate r.length (splitToHRS s₁) := fun r => by
        rw [External.HusonRuppScornavacca2010.walkColors, List.eq_replicate_iff]
        refine ⟨by simp, fun b hb => ?_⟩
        obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb
        rfl
      rw [hw, hw, hp, hq, List.nodup_replicate]
      exact ⟨hdist u v, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hs
      rw [Set.mem_singleton_iff.1 ht]
      refine ⟨A, hA, fun a b => ?_⟩
      have : {e : Sym2 (Fin 2) | (splitToHRS ∘ fun _ => s₁) e = splitToHRS s₁} = Set.univ := by
        ext e
        simp
      rw [this, deleteEdges_univ, reachable_bot]
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]
    · have hc : compatibleSplits {s₁} = {s₁} := by
        ext t
        simp only [compatibleSplits, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · exact fun h' => h'.1
        · rintro rfl
          exact ⟨rfl, fun t ht => by rw [Set.mem_singleton_iff.1 ht]; exact compatible_self _⟩
      have hi : incompatibleSplits {s₁} = ∅ := by
        ext t
        simp only [incompatibleSplits, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and, not_exists]
        rintro rfl t rfl
        exact not_not.2 (compatible_self _)
      rw [hc, hi, Set.ncard_singleton, Set.ncard_empty]
      calc edgeDrawing.frontierEdges.ncard ≤ ({s(0, 1)} : Set (Sym2 (Fin 2))).ncard :=
            Set.ncard_le_ncard (fun e he => hedge e he.1) (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _

/-- On at least two taxa, a circular `S` has an outer-labelled planar splits graph with at most `|S_c| + 2|S_i|`
frontier edges. -/
private theorem exists_le (hS : IsCircular S) (h2 : 2 ≤ Fintype.card X) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing),
      IsOuterLabelledPlanarSplitsGraph S G' σ' lab' D' ∧
        D'.frontierEdges.ncard ≤ (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard := by
  rcases lt_or_ge 2 (Fintype.card X) with h3 | h3
  · exact exists_le_of_three hS (by omega)
  · exact exists_le_of_two (by omega)

/-- A splits graph has a vertex, and its colouring takes values in the splits of `X`: so `X` has a split, and two
taxa. -/
private theorem two_le_card (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) : 2 ≤ Fintype.card X := by
  obtain ⟨w⟩ := h.splitNetwork.connected.nonempty
  obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := (σ s(w, w)).property
  rw [mem_compl] at hb
  exact Fintype.one_lt_card_iff.2 ⟨a, b, fun hab => hb (hab ▸ ha)⟩

/-- **A frontier-minimal splits graph exists** for every circular split system: the Circular Network Algorithm draws
one with `|S_c| + 2|S_i|` frontier edges when `S` holds the trivial splits, the least possible
(`le_ncard_frontierEdges`); otherwise its trivial splits not in `S` are contracted (`exists_contract`). On two taxa
there is a single vertex or a single edge. On fewer than two taxa there is no split, and no splits graph: a splits graph
is connected, so it has a vertex, and it colours every edge by a split; hence `hX`. -/
theorem exists_isFrontierMinimal (hX : 2 ≤ Fintype.card X) (hS : IsCircular S) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Split X) (lab' : X → Fin n) (D' : G'.PlaneDrawing),
      IsFrontierMinimal S G' σ' lab' D' := by
  obtain ⟨n, G', σ', lab', D', h', hle⟩ := exists_le hS hX
  exact ⟨n, G', σ', lab', D', h', fun m G'' σ'' lab'' D'' h'' => hle.trans (le_ncard_frontierEdges h'')⟩

/-- "a frontier-minimal splits graph has `|S_c| + 2|S_i|` frontier edges" (lines 1413-1414): it has at least as many
(`le_ncard_frontierEdges`), and at most as many as the output of the Circular Network Algorithm with its trivial splits
not in `S` contracted (`exists_le`). -/
theorem ncard_frontierEdges_of_isFrontierMinimal (hS : IsCircular S) (hmin : IsFrontierMinimal S G σ lab D) :
    D.frontierEdges.ncard = (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard := by
  obtain ⟨n, G', σ', lab', D', h', hle⟩ := exists_le hS (two_le_card hmin.1)
  exact le_antisymm ((hmin.2 n G' σ' lab' D' h').trans hle) (le_ncard_frontierEdges hmin.1)

/-! ### Proposition 30 -/

/-- **Proposition 30** (`prop:minsplitgraph`), first part: "Any frontier-minimal splits graph `N_S` for a circular
split system `S` has properties (1), (2), and (3) of Lemma 28" (lines 1386-1388).

The paper's proof (lines 1391-1431): each split colours a frontier edge, an incompatible one at least two
(`le_ncard_frontierEdges`); the count `|S_c| + 2|S_i|` is reached (`ncard_frontierEdges_of_isFrontierMinimal`), so the
splits of `S_i` colour exactly two frontier edges and those of `S_c` exactly one, which is in no blob, "since otherwise
deleting it would not disconnect the graph" (`isBridge_of_frontier_eq_singleton`). For incompatible `s, s' ∈ S_i`,
"contracting all splits but `s, s'` in a frontier-minimal splits graph must give a splits graph with four frontier
edges" (`exists_contract`), a 4-cycle (`isFourCycle_of_incompatible`), whose edges are in one blob, so their edges of
origin are in one blob. -/
theorem proposition30 (hS : IsCircular S) (hmin : IsFrontierMinimal S G σ lab D) : HasFrontierProperties S G σ D := by
  have h := hmin.1
  have hcard := fun {s : Split X} (hs : s ∈ S) =>
    ncard_color_eq h (ncard_frontierEdges_of_isFrontierMinimal hS hmin) hs
  -- contracting all splits but two incompatible ones
  have hblob : ∀ s ∈ incompatibleSplits S, ∀ s' ∈ S, ¬ s.Compatible s' →
      ∀ e ∈ D.frontierEdges, σ e = s ∨ σ e = s' → ∀ f ∈ D.frontierEdges, σ f = s ∨ σ f = s' →
        InSameBlob G e f := by
    intro s hs s' hs' hss
    have hs'i : s' ∈ incompatibleSplits S := ⟨hs', s, hs.1, fun hc => hss (compatible_comm hc)⟩
    obtain ⟨n, G', σ', lab', D', ι, h', hcol, hfr, hinj, hblob'⟩ := exists_contract h (S \ {s, s'})
    rw [Set.sdiff_sdiff_cancel_left (Set.insert_subset hs.1 (Set.singleton_subset_iff.2 hs'))] at h'
    obtain ⟨hfe, u, c, hcyc, hlen, hedges, hcolc⟩ := isFourCycle_of_incompatible h' hss
    -- the four edges of the 4-cycle, in one blob, come from edges in one blob
    have hon : ∀ a ∈ c.edges, ∀ b ∈ c.edges, InSameBlob G (ι a) (ι b) := fun a ha b hb =>
      hblob' a ((hedges a).1 ha) b ((hedges b).1 hb) (Relation.TransGen.single ⟨u, c, hcyc, ha, hb⟩)
    obtain ⟨e₁, e₂, e₃, e₄, hc4⟩ : ∃ e₁ e₂ e₃ e₄, c.edges = [e₁, e₂, e₃, e₄] := by
      rw [← Walk.length_edges] at hlen
      match hm : c.edges, hlen with
      | [e₁, e₂, e₃, e₄], _ => exact ⟨e₁, e₂, e₃, e₄, rfl⟩
    have hnd := hcyc.edges_nodup
    rw [hc4] at hcolc hnd
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcolc
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      not_or] at hnd
    have hmem : ∀ a ∈ c.edges, ι a ∈ D.frontierEdges ∧ σ (ι a) = σ' a := fun a ha =>
      ⟨hfr a (hfe ▸ (hedges a).1 ha), (hcol a ((hedges a).1 ha)).2⟩
    rw [hc4] at hmem hon
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmem
    -- the frontier edges of the colours `s` and `s'` are those of the 4-cycle
    have hpair : ∀ k ∈ incompatibleSplits S, ∀ a b, a ∈ c.edges → b ∈ c.edges → a ≠ b →
        ι a ∈ D.frontierEdges → σ (ι a) = k → ι b ∈ D.frontierEdges → σ (ι b) = k →
        ∀ g ∈ D.frontierEdges, σ g = k → g = ι a ∨ g = ι b := by
      intro k hk a b ha hb hab hfa hca hfb hcb g hg hgk
      have hne : ι a ≠ ι b := fun heq =>
        hab (hinj ((hedges a).1 ha) ((hedges b).1 hb) heq)
      have heq := Set.eq_of_subset_of_ncard_le (s := {ι a, ι b}) (t := {g | g ∈ D.frontierEdges ∧ σ g = k})
        (by rintro g (rfl | rfl); exacts [⟨hfa, hca⟩, ⟨hfb, hcb⟩])
        (by rw [hcard hk.1, ite_eq_left hk, Set.ncard_pair hne]) (Set.toFinite _)
      have : g ∈ ({ι a, ι b} : Set (Sym2 W)) := heq ▸ ⟨hg, hgk⟩
      simpa using this
    have h1 : e₁ ∈ c.edges := by rw [hc4]; simp
    have h2 : e₂ ∈ c.edges := by rw [hc4]; simp
    have h3 : e₃ ∈ c.edges := by rw [hc4]; simp
    have h4 : e₄ ∈ c.edges := by rw [hc4]; simp
    have hfrom : ∀ g ∈ D.frontierEdges, σ g = s ∨ σ g = s' → g = ι e₁ ∨ g = ι e₂ ∨ g = ι e₃ ∨ g = ι e₄ := by
      rintro g hg (hgs | hgs)
      · rcases hpair s hs e₁ e₃ h1 h3 hnd.1.2.1 hmem.1.1 (hmem.1.2.trans hcolc.1) hmem.2.2.1.1
          (hmem.2.2.1.2.trans hcolc.2.2.1) g hg hgs with rfl | rfl <;> simp
      · rcases hpair s' hs'i e₂ e₄ h2 h4 hnd.2.1.2 hmem.2.1.1 (hmem.2.1.2.trans hcolc.2.1) hmem.2.2.2.1
          (hmem.2.2.2.2.trans hcolc.2.2.2) g hg hgs with rfl | rfl <;> simp
    intro e he hes f hf hfs
    rcases hfrom e he hes with rfl | rfl | rfl | rfl <;> rcases hfrom f hf hfs with rfl | rfl | rfl | rfl <;>
      exact hon _ (by simp) _ (by simp)
  refine ⟨fun s hs => ?_, fun s hs => ⟨?_, ?_⟩, fun s hs s' hs' hss e he hes f hf hfs => ?_⟩
  · -- (1): a single frontier edge, a bridge, on no cycle
    have h1 := hcard hs.1
    rw [ite_eq_right (notMem_incompatibleSplits hs)] at h1
    obtain ⟨e, he⟩ := Set.ncard_eq_one.1 h1
    refine ⟨e, he, fun hblob => ?_⟩
    obtain ⟨u, c, hc, he1, -⟩ := hblob
    exact (isBridge_of_frontier_eq_singleton h hs.1 he).1.notMem_edges_of_isCycle hc he1
  · have := hcard hs.1
    rwa [ite_eq_left hs] at this
  · intro e he hes f hf hfs
    obtain ⟨s', hs', hss⟩ := hs.2
    exact hblob s hs s' hs' hss e he (Or.inl hes) f hf (Or.inl hfs)
  · exact hblob s hs s' hs'.1 hss e he (Or.inl hes) f hf (Or.inr hfs)

/-- **Proposition 30** (`prop:minsplitgraph`), second part: "Moreover, the CNA produces a frontier-minimal splits graph"
(lines 1388-1389): its frontier has `|S_c| + 2|S_i|` edges (`External.DressHuson2004.ncard_frontierEdges_of_isDrawing`),
the least possible (`le_ncard_frontierEdges`). The algorithm runs on the splits read as those of Huson, Rupp and
Scornavacca (`splitToHRS`).

Correction of the statement, as in `lemma28`: the hypothesis `hO`, the trivial splits are in `S`. The printed statement
is false without it: for `S = {ab|cd}` on `X = {a, b, c, d}` the output colours edges with the trivial splits, which
are not in `S`, so it is not a splits graph on `S`. The hypothesis is the "We may assume the trivial splits are in the
system" of the proof of Lemma 28 (line 1358). The hypothesis `h3`, `3 ≤ |X|`: the algorithm's star needs three taxa. -/
theorem proposition30_cna {σ₀ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)} (hσ : IsCircularOrdering σ₀ S)
    (hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S) (h3 : 3 ≤ Fintype.card X) {L : List (Split X)}
    (hL : IsProcessingOrder σ₀ (splitToHRS '' S) (L.map splitToHRS)) {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing}
    (hD : IsDrawing (run σ₀ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D) : IsFrontierMinimal S G col lab D := by
  obtain ⟨h, hcount⟩ := cna_spec hσ hO h3 hL hD
  exact ⟨h, fun m G' σ' lab' D' h' => hcount ▸ le_ncard_frontierEdges h'⟩

/-- **The minimality of Dress and Huson** (`cl:cna-min-edges`): "In [Dress2004] it is shown that the CNA produces a
splits graph minimal in a different sense: It has the smallest number of edges among all splits graphs whose bounded
faces are parallelograms (i.e., quadrilaterals with opposite sides sharing colors)" (lines 1434-1437). This is
`External.DressHuson2004.lemma3`, the splits read as those of Huson, Rupp and Scornavacca (`splitToHRS`).

Correction of the statement, as in `lemma28`: the hypothesis `hO`, the trivial splits are in `S`, without which the
output is not a splits graph on `S` (for `S = {ab|cd}` on `X = {a, b, c, d}` it colours edges with the trivial splits).
The hypothesis `h3`, `3 ≤ |X|`: the algorithm's star needs three taxa. -/
theorem cna_min_edges {σ₀ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)} (hσ : IsCircularOrdering σ₀ S)
    (hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S) (h3 : 3 ≤ Fintype.card X) {L : List (Split X)}
    (hL : IsProcessingOrder σ₀ (splitToHRS '' S) (L.map splitToHRS)) {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing}
    (hD : IsDrawing (run σ₀ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D) {m : ℕ} {G' : SimpleGraph (Fin m)}
    {col' : Sym2 (Fin m) → Split X} {lab' : X → Fin m} {D' : G'.PlaneDrawing}
    (hS' : IsSplitNetwork G' (splitToHRS ∘ col') lab' (splitToHRS '' S))
    (hP' : HasParallelogramFaces G' (splitToHRS ∘ col') D') : G.edgeSet.ncard ≤ G'.edgeSet.ncard := by
  rw [← outputSplits_image hO] at hS'
  exact External.DressHuson2004.lemma3 h3 (isCircularFor_iff.2 hσ) hL hD hS' hP'

end Nanuq
