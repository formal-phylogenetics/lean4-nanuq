module

public import Nanuq.External.DressHuson2004.Correctness.Basic
public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork
public import Nanuq.Basic.Planar.Bridge
public import Nanuq.Basic.Planar.Jordan
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Lemma 3: the lower bound on the edges

The source's Lemma 3, "Any splits graph produced by Algorithm 4 has the minimum number of edges among all splits graphs
whose bounded faces are parallelograms", is proved there by counting the edges of the output only. This module gives
the lower bound for the other plane splits graphs, which the source does not argue: a plane split network representing
`K` whose bounded faces are parallelograms has at least `|K| + |incPairs K|` edges, one per split and two per pair of
incompatible splits. The argument is ours.

## The argument

Let `c ∈ K`, and `A` one of the two sides that deleting the edges of colour `c` leaves
(`External.HusonRuppScornavacca2010.theorem5_5_2`). The edges of colour `c` form a matching (a path `v-u-w` with two
edges of one colour is a shortest path that is not properly coloured), so they have as many ends in `A` as there are of
them.

* `reachable_colorEnds`: the ends in `A` of the edges of colour `c` are joined by walks through such ends, without the
  colour `c`. This is where the parallelograms and the plane are used. Let `T` be the class of an end `a`, the ends in
  `A` joined to `a` in this way, and suppose an end `a'` in `A` is not in `T`; let `b, b'` be the partners of `a, a'`
  across `c`. A path from `a'` to `a` inside `A`, a path from `b` to `b'` inside the other side, and the two edges `ab`,
  `a'b'` form a cycle whose only edges of colour `c` are `ab` and `a'b'`. It is a polygon of the drawing
  (`SimpleGraph.PlaneDrawing.exists_isSimple_cycle`), whose bounded region (`Polygon.IsSimple.regions_compl`) holds only
  bounded faces, parallelograms. Count the pairs of an edge of colour `c` with an end in `T` and a face inside the
  polygon with that edge on its frontier. Face by face the count is even: the two edges of colour `c` of a
  parallelogram are opposite, their ends joined by edges of another colour, so both have an end in `T` or neither has.
  Edge by edge it is odd: `ab` lies on the frontier of exactly one face inside (Diestel's Lemma 4.2.2 (ii),
  `SimpleGraph.PlaneDrawing.exists_two_faces_of_mem_cycle`); `a'b'` has no end in `T`; every other such edge is off the
  polygon, so its interior lies in one region of the complement of the polygon, and so do the faces with the edge on
  their frontier, which are none inside or the two faces of the edge, those of the cycle of a parallelogram through it.
  This is the handshake form of following the faces inside from `ab`, from edge of colour `c` to the opposite one, to
  `a'b'`.
* `card_colorClass_ge`: a split `c'` incompatible with `c` has labelled vertices in the four classes of the sides of
  `c` and `c'`. A walk without the colour `c'` from a labelled vertex in `A` to one outside `A`, both on one side of
  `c'`, leaves `A` along an edge of colour `c`, whose end in `A` lies on that side of `c'`: the ends in `A` of the edges
  of colour `c` lie on both sides of `c'`. These ends form a connected graph (`reachable_colorEnds`) in which each edge
  changes the side of one split, its colour; a spanning tree has one edge fewer than vertices, and changes the side of
  every split incompatible with `c`. So `c` colours at least `1 + |{c' ∈ K | c' incompatible with c}|` edges.
* `ncard_add_ncard_incPairs_le`: summing over the colours.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split IsSplitNetwork)

variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W]

/-- Every bounded face is a parallelogram: its boundary is a cycle `a b c d` of four edges, the opposite edges of the
same colour (`External.DressHuson2004.HasParallelogramFaces`, of `Correctness.lean`, which imports this module). -/
def ParallelogramFaces (G : SimpleGraph W) (col : Sym2 W → Split X) (D : G.PlaneDrawing) : Prop :=
  ∀ F ∈ D.faces, F ≠ D.outerFace → ∃ a b c d : W, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d ∧
    (∀ u v, (D.boundary F).Adj u v ↔ s(u, v) = s(a, b) ∨ s(u, v) = s(b, c) ∨ s(u, v) = s(c, d) ∨ s(u, v) = s(d, a)) ∧
    col s(a, b) = col s(c, d) ∧ col s(b, c) = col s(d, a)

/-- The ends of the edges of colour `c`. -/
def colorEnds (G : SimpleGraph W) (col : Sym2 W → Split X) (c : Split X) : Set W :=
  {v | ∃ w, G.Adj v w ∧ col s(v, w) = c}

variable {G : SimpleGraph W} {col : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing} {K : Set (Split X)}

/-! ### Colour classes of a split network -/

section Helpers

open SimpleGraph

/-- The edges of one colour form a matching (`External.HusonRuppScornavacca2010.color_ne_of_adj_adj`). -/
private theorem eb_color_ne (hS : IsSplitNetwork G col lab K) {u v w : W} (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) : col s(u, v) ≠ col s(u, w) :=
  External.HusonRuppScornavacca2010.color_ne_of_adj_adj hS.bipartite hS.isometric huv huw hvw

/-- Deleting the edges of colour `c` separates the ends of an edge of colour `c`
(`External.HusonRuppScornavacca2010.not_reachable_of_adj`). -/
private theorem eb_not_reachable (hS : IsSplitNetwork G col lab K) {c : Split X} {u v : W} (huv : G.Adj u v)
    (hc : col s(u, v) = c) : ¬ (G.deleteEdges {e | col e = c}).Reachable u v := by
  subst hc
  exact External.HusonRuppScornavacca2010.not_reachable_of_adj hS.bipartite hS.isometric huv

/-- Deleting the edges of colour `c` leaves every vertex with one end of an edge of colour `c`
(`External.HusonRuppScornavacca2010.reachable_or_reachable`). -/
private theorem eb_reachable_or (hS : IsSplitNetwork G col lab K) {c : Split X} {u v : W} (huv : G.Adj u v)
    (hc : col s(u, v) = c) (w : W) :
    (G.deleteEdges {e | col e = c}).Reachable w u ∨ (G.deleteEdges {e | col e = c}).Reachable w v := by
  subst hc
  exact External.HusonRuppScornavacca2010.reachable_or_reachable hS.connected hS.bipartite hS.isometric huv w

omit [Fintype W] in
/-- An edge of another colour than `c` stays when the edges of colour `c` are deleted. -/
private theorem eb_adj_delete {c : Split X} {u v : W} (h : G.Adj u v) (hc : col s(u, v) ≠ c) :
    (G.deleteEdges {e | col e = c}).Adj u v := by
  rw [deleteEdges_adj]
  exact ⟨h, hc⟩

omit [Fintype W] in
/-- The edges of a walk without the colour `c` are edges of other colours. -/
private theorem eb_mem_edges {c : Split X} {u v : W} (p : (G.deleteEdges {e | col e = c}).Walk u v) {e : Sym2 W}
    (he : e ∈ p.edges) : e ∈ G.edgeSet ∧ col e ≠ c := by
  have := p.edges_subset_edgeSet he
  rw [edgeSet_deleteEdges] at this
  exact ⟨this.1, this.2⟩

omit [Fintype W] in
/-- A vertex of a walk is reachable from its start. -/
private theorem eb_reachable_of_mem_support {H : SimpleGraph W} {u v w : W} (p : H.Walk u v)
    (hw : w ∈ p.support) : H.Reachable u w := by
  obtain ⟨q, -, -⟩ := p.mem_support_iff_exists_append.1 hw
  exact ⟨q⟩

/-- The complement of a side of a split is its other side. -/
private theorem eb_compl_mem {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val := by
  obtain ⟨A₀, -, -, h⟩ := s.property
  rw [h, Finset.mem_insert, Finset.mem_singleton] at hA ⊢
  rcases hA with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (compl_compl A₀)

/-! ### The cycle through two edges of colour `c` -/

/-- Two edges `uu'`, `vv'` of colour `c` with `u ≠ v` on one side of `c` lie on a cycle whose other edges have other
colours: a path from `u'` to `v'` on the other side, the edge `v'v`, a path from `v` to `u`, and the edge `uu'`. -/
private theorem eb_exists_cycle (hS : IsSplitNetwork G col lab K) {c : Split X} {u u' v v' : W}
    (huu : G.Adj u u') (hcu : col s(u, u') = c) (hvv : G.Adj v v') (hcv : col s(v, v') = c)
    (huv : (G.deleteEdges {e | col e = c}).Reachable u v) (hne : u ≠ v) :
    ∃ C : G.Walk u u, C.IsCycle ∧ s(u, u') ∈ C.edges ∧
      ∀ e ∈ C.edges, col e = c → e = s(u, u') ∨ e = s(v, v') := by
  set G' := G.deleteEdges {e | col e = c}
  have hu'v' : G'.Reachable u' v' := by
    rcases eb_reachable_or hS huu hcu v' with h | h
    · exact absurd (huv.symm.trans h.symm) (eb_not_reachable hS hvv hcv)
    · exact h.symm
  obtain ⟨p₀⟩ := huv.symm
  obtain ⟨q₀⟩ := hu'v'
  set p := p₀.bypass
  set q := q₀.bypass
  have hp : p.IsPath := p₀.bypass_isPath
  have hq : q.IsPath := q₀.bypass_isPath
  set P : G.Walk u' u := (q.mapLe (G.deleteEdges_le _)).append (.cons hvv.symm (p.mapLe (G.deleteEdges_le _)))
  have hPe : ∀ e, e ∈ P.edges ↔ e ∈ q.edges ∨ e = s(v', v) ∨ e ∈ p.edges := by
    intro e
    simp [P, Walk.edges_append, Walk.edges_cons]
  refine ⟨.cons huu P, ?_, by simp [Walk.edges_cons], ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨?_, fun h => ?_⟩
    · rw [Walk.isPath_def]
      simp only [P, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_mapLe_eq_support]
      rw [List.nodup_append]
      refine ⟨hq.support_nodup, hp.support_nodup, ?_⟩
      intro a ha b hb hab
      subst hab
      have h1 := eb_reachable_of_mem_support q ha
      have h2 := eb_reachable_of_mem_support p hb
      exact eb_not_reachable hS huu hcu ((huv.trans h2).trans h1.symm)
    · rcases (hPe _).1 h with h | h | h
      · exact (eb_mem_edges q h).2 (by rw [hcu])
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact eb_not_reachable hS hvv hcv huv.symm
        · exact hne rfl
      · exact (eb_mem_edges p h).2 (by rw [hcu])
  · intro e he hec
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · exact Or.inl he
    rcases (hPe e).1 he with h | h | h
    · exact absurd hec (eb_mem_edges q h).2
    · exact Or.inr (h.trans Sym2.eq_swap)
    · exact absurd hec (eb_mem_edges p h).2

/-! ### Faces inside a cycle -/

omit [Fintype W] in
/-- A face with a point of a region `R` of the complement of a closed part `C` of the drawing on its frontier lies in
`R`. -/
private theorem eb_face_subset_region {C R F : Set ℂ} (hCc : IsClosed C) (hCP : C ⊆ D.points)
    (hR : R ∈ Cᶜ.regions) (hF : F ∈ D.faces) {x : ℂ} (hxF : x ∈ frontier F) (hxR : x ∈ R) : F ⊆ R := by
  obtain ⟨z, hzR, hzF⟩ :=
    mem_closure_iff.1 (frontier_subset_closure hxF) R (Set.isOpen_of_mem_regions hCc.isOpen_compl hR) hxR
  exact (D.isConnected_of_mem_faces hF).isPreconnected.subset_of_mem_regions hR
    (fun y hy hyC => Set.subset_of_mem_regions hF hy (hCP hyC)) ⟨z, hzF, hzR⟩

omit [Fintype W] in
/-- The parallelogram of a bounded face: four edges `ab`, `bc`, `cd`, `da`, the edges whose arcs lie on its frontier,
with opposite edges of one colour. -/
private theorem eb_quad (hP : ParallelogramFaces G col D) {F : Set ℂ} (hF : F ∈ D.faces)
    (hFo : F ≠ D.outerFace) :
    ∃ a b c d : W, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d ∧
      (∀ e ∈ G.edgeSet, (D.arc e).carrier ⊆ frontier F ↔
        e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a)) ∧
      col s(a, b) = col s(c, d) ∧ col s(b, c) = col s(d, a) := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4, hac, hbd, hadj, hc1, hc2⟩ := hP F hF hFo
  refine ⟨a, b, c, d, h1, h2, h3, h4, hac, hbd, fun e he => ?_, hc1, hc2⟩
  induction e using Sym2.ind with
  | h x y =>
    have hb : (D.boundary F).Adj x y ↔ G.Adj x y ∧ (D.arc s(x, y)).carrier ⊆ frontier F := Iff.rfl
    rw [← hadj x y, hb]
    exact ⟨fun h => ⟨he, h⟩, fun h => h.2⟩

omit [Fintype W] in
/-- The four edges of a parallelogram form a cycle. -/
private theorem eb_quad_cycle {a b c d : W} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ Q : G.Walk a a, Q.IsCycle ∧ ∀ e, e ∈ Q.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a) := by
  refine ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), ?_, ?_⟩
  · have := h1.ne
    have := h2.ne
    have := h3.ne
    have := h4.ne
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, and_true, not_or]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> grind
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff,
        not_or, not_and]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  · intro e
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]

variable {c : Split X} {T : Set W} {S : Finset (Sym2 W)}

/-- The edges of colour `c` with an end in a set `T` closed under the edges of other colours between ends, on a
parallelogram whose edges `ab` and `cd` have colour `c`: none or both of these. -/
private theorem eb_even_quad_aux (hS : IsSplitNetwork G col lab K)
    (hTc : ∀ w z, w ∈ T → z ∈ colorEnds G col c → G.Adj w z → col s(w, z) ≠ c → z ∈ T)
    (hSm : ∀ e, e ∈ S ↔ e ∈ G.edgeSet ∧ col e = c ∧ ∃ w ∈ e, w ∈ T)
    {a b c' d : W} (h1 : G.Adj a b) (h2 : G.Adj b c') (h3 : G.Adj c' d) (h4 : G.Adj d a) (hac : a ≠ c')
    (hc1 : col s(a, b) = col s(c', d)) (hc2 : col s(b, c') = col s(d, a)) (hab : col s(a, b) = c) :
    Even (S.filter fun e => e = s(a, b) ∨ e = s(b, c') ∨ e = s(c', d) ∨ e = s(d, a)).card := by
  have hbc : col s(b, c') ≠ c := by
    have := eb_color_ne hS h1.symm h2 hac
    rw [Sym2.eq_swap, hab] at this
    exact fun h => this h.symm
  have hda : col s(d, a) ≠ c := hc2 ▸ hbc
  have hcd : col s(c', d) = c := hc1 ▸ hab
  have hmem : ∀ x y, s(x, y) ∈ S → x ∈ T ∨ y ∈ T := by
    intro x y h
    obtain ⟨-, -, w, hw, hwT⟩ := (hSm _).1 h
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact Or.inl hwT
    · exact Or.inr hwT
  have hiff : s(a, b) ∈ S ↔ s(c', d) ∈ S := by
    constructor
    · intro h
      refine (hSm _).2 ⟨h3, hcd, ?_⟩
      rcases hmem a b h with haT | hbT
      · refine ⟨d, Sym2.mem_mk_right _ _, hTc a d haT ⟨c', h3.symm, by rw [Sym2.eq_swap]; exact hcd⟩ h4.symm ?_⟩
        rw [Sym2.eq_swap]
        exact hda
      · exact ⟨c', Sym2.mem_mk_left _ _, hTc b c' hbT ⟨d, h3, hcd⟩ h2 hbc⟩
    · intro h
      refine (hSm _).2 ⟨h1, hab, ?_⟩
      rcases hmem c' d h with hcT | hdT
      · refine ⟨b, Sym2.mem_mk_right _ _, hTc c' b hcT ⟨a, h1.symm, by rw [Sym2.eq_swap]; exact hab⟩ h2.symm ?_⟩
        rw [Sym2.eq_swap]
        exact hbc
      · exact ⟨a, Sym2.mem_mk_left _ _, hTc d a hdT ⟨b, h1, hab⟩ h4 hda⟩
  have hcolS : ∀ e ∈ S, col e = c := fun e he => ((hSm e).1 he).2.1
  by_cases hm : s(a, b) ∈ S
  · have hne : s(a, b) ≠ s(c', d) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨h', -⟩
      · exact hac h'
      · exact h4.ne h'.symm
    have : (S.filter fun e => e = s(a, b) ∨ e = s(b, c') ∨ e = s(c', d) ∨ e = s(d, a)) = {s(a, b), s(c', d)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, h | h | h | h⟩
        · exact Or.inl h
        · exact absurd (hcolS e he) (by rw [h]; exact hbc)
        · exact Or.inr h
        · exact absurd (hcolS e he) (by rw [h]; exact hda)
      · rintro (rfl | rfl)
        · exact ⟨hm, Or.inl rfl⟩
        · exact ⟨hiff.1 hm, Or.inr (Or.inr (Or.inl rfl))⟩
    rw [this, Finset.card_pair hne]
    exact even_two
  · have : (S.filter fun e => e = s(a, b) ∨ e = s(b, c') ∨ e = s(c', d) ∨ e = s(d, a)) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro he (h | h | h | h)
      · exact hm (h ▸ he)
      · exact (by rw [h]; exact hbc : col e ≠ c) (hcolS e he)
      · exact hm (hiff.2 (h ▸ he))
      · exact (by rw [h]; exact hda : col e ≠ c) (hcolS e he)
    rw [this]
    simp

/-- On a parallelogram, the edges of colour `c` with an end in a set `T` closed under the edges of other colours
between ends are even in number: the two opposite edges of colour `c`, if any, are both such edges or neither. -/
private theorem eb_even_quad (hS : IsSplitNetwork G col lab K)
    (hTc : ∀ w z, w ∈ T → z ∈ colorEnds G col c → G.Adj w z → col s(w, z) ≠ c → z ∈ T)
    (hSm : ∀ e, e ∈ S ↔ e ∈ G.edgeSet ∧ col e = c ∧ ∃ w ∈ e, w ∈ T)
    {a b c' d : W} (h1 : G.Adj a b) (h2 : G.Adj b c') (h3 : G.Adj c' d) (h4 : G.Adj d a) (hac : a ≠ c')
    (hbd : b ≠ d) (hc1 : col s(a, b) = col s(c', d)) (hc2 : col s(b, c') = col s(d, a)) :
    Even (S.filter fun e => e = s(a, b) ∨ e = s(b, c') ∨ e = s(c', d) ∨ e = s(d, a)).card := by
  by_cases hab : col s(a, b) = c
  · exact eb_even_quad_aux hS hTc hSm h1 h2 h3 h4 hac hc1 hc2 hab
  by_cases hbc : col s(b, c') = c
  · have := eb_even_quad_aux hS hTc hSm h2 h3 h4 h1 hbd hc2 hc1.symm hbc
    convert this using 2
    ext e
    simp only [Finset.mem_filter]
    tauto
  · have : (S.filter fun e => e = s(a, b) ∨ e = s(b, c') ∨ e = s(c', d) ∨ e = s(d, a)) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro he h
      have hce := ((hSm e).1 he).2.1
      rcases h with rfl | rfl | rfl | rfl
      · exact hab hce
      · exact hbc hce
      · exact hab (hc1.trans hce)
      · exact hbc (hc2.trans hce)
    rw [this]
    simp

/-! ### The core: a parity count over the faces inside a cycle -/

/-- The topological core of `reachable_colorEnds`. Let `T` be a set of ends of the edges of colour `c`, closed under
the edges of other colours between ends, holding `u` but neither `v` nor `v'`, where `uu'` and `vv'` are edges of colour
`c` and `u`, `v` lie on one side of `c`. The cycle `C` through `uu'` and `vv'` of `eb_exists_cycle` bounds a polygon;
every face inside is bounded, a parallelogram. Count the pairs of an edge of colour `c` with an end in `T` and a face
inside with that edge on its frontier. By faces, the count is even (`eb_even_quad`). By edges: `uu'` lies on the cycle,
on the frontier of one face inside and one face outside (`exists_two_faces_of_mem_cycle`); every other such edge is
off the cycle, so its interior lies in one region of the complement of the cycle and so do its faces, which are none
inside or the two faces of the parallelogram's cycle through the edge. The count is odd: a contradiction. -/
private theorem eb_core (hS : IsSplitNetwork G col lab K) (hP : ParallelogramFaces G col D)
    (hTc : ∀ w z, w ∈ T → z ∈ colorEnds G col c → G.Adj w z → col s(w, z) ≠ c → z ∈ T)
    {u u' v v' : W} (hu : u ∈ T) (huu : G.Adj u u') (hcu : col s(u, u') = c)
    (hv : v ∉ T) (hv' : v' ∉ T) (hvv : G.Adj v v') (hcv : col s(v, v') = c)
    (huv : (G.deleteEdges {e | col e = c}).Reachable u v) : False := by
  have hne : u ≠ v := fun h => hv (h ▸ hu)
  obtain ⟨C, hC, hCu, hCc⟩ := eb_exists_cycle hS huu hcu hvv hcv huv hne
  set Cp := D.subgraphPoints C.toSubgraph
  have hCcl : IsClosed Cp := D.isClosed_subgraphPoints C.toSubgraph
  have hCP : Cp ⊆ D.points := D.subgraphPoints_subset_points C.toSubgraph
  obtain ⟨n, Pg, hPs, hPb⟩ := D.exists_isSimple_cycle hC
  obtain ⟨I, O, hIO, hIb, hOb, -, -⟩ := hPs.regions_compl
  rw [hPb] at hIO
  have hI : I ∈ Cpᶜ.regions := by rw [hIO]; exact Or.inl rfl
  have hO : O ∈ Cpᶜ.regions := by rw [hIO]; exact Or.inr rfl
  have hreg : ∀ R ∈ Cpᶜ.regions, R = I ∨ R = O := fun R hR => by rw [hIO] at hR; exact hR
  have hIO' : ∀ F ∈ D.faces, F ⊆ I → F ⊆ O → False := by
    intro F hF hFI hFO
    obtain ⟨y, hy⟩ := Set.nonempty_of_mem_regions hF
    exact hOb ((Set.eq_of_mem_regions hI hO ⟨y, hFI hy, hFO hy⟩) ▸ hIb)
  have hfin : {F | F ∈ D.faces ∧ F ⊆ I}.Finite := D.faces_finite.subset fun F hF => hF.1
  set Ff := hfin.toFinset
  set Sf : Finset (Sym2 W) := Finset.univ.filter fun e => e ∈ G.edgeSet ∧ col e = c ∧ ∃ w ∈ e, w ∈ T
  have hSm : ∀ e, e ∈ Sf ↔ e ∈ G.edgeSet ∧ col e = c ∧ ∃ w ∈ e, w ∈ T := by
    intro e
    simp [Sf]
  set r : Sym2 W → Set ℂ → Prop := fun e F => (D.arc e).carrier ⊆ frontier F
  have hmemFf : ∀ F, F ∈ Ff ↔ F ∈ D.faces ∧ F ⊆ I := fun F => by simp [Ff]
  -- the edge `uu'` has one face inside
  have hone : (Ff.bipartiteAbove r s(u, u')).card = 1 := by
    obtain ⟨F₁, hF₁, F₂, hF₂, hF12, hiff, R₁, hR₁, R₂, hR₂, hR12, hFR₁, hFR₂⟩ :=
      D.exists_two_faces_of_mem_cycle hC hCu
    rw [Finset.card_eq_one]
    rcases hreg R₁ hR₁ with h1 | h1 <;> rcases hreg R₂ hR₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) hR12
    · rw [h1] at hFR₁
      rw [h2] at hFR₂
      refine ⟨F₁, ?_⟩
      ext F
      rw [Finset.mem_bipartiteAbove, hmemFf, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hF, hFI⟩, hrF⟩
        rcases (hiff F hF).1 hrF with h | h
        · exact h
        · subst h
          exact (hIO' F hF hFI hFR₂).elim
      · rintro rfl
        exact ⟨⟨hF₁, hFR₁⟩, (hiff F hF₁).2 (Or.inl rfl)⟩
    · rw [h1] at hFR₁
      rw [h2] at hFR₂
      refine ⟨F₂, ?_⟩
      ext F
      rw [Finset.mem_bipartiteAbove, hmemFf, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hF, hFI⟩, hrF⟩
        rcases (hiff F hF).1 hrF with h | h
        · subst h
          exact (hIO' F hF hFI hFR₁).elim
        · exact h
      · rintro rfl
        exact ⟨⟨hF₂, hFR₂⟩, (hiff F hF₂).2 (Or.inr rfl)⟩
    · exact absurd (h1.trans h2.symm) hR12
  -- every other edge of colour `c` with an end in `T` has none or two faces inside
  have hother : ∀ e ∈ Sf, e ≠ s(u, u') → Even (Ff.bipartiteAbove r e).card := by
    intro e he heu
    obtain ⟨heG, hec, w, hwe, hwT⟩ := (hSm e).1 he
    have heC : e ∉ C.edges := by
      intro h
      rcases hCc e h hec with h' | h'
      · exact heu h'
      · subst h'
        rcases Sym2.mem_iff.1 hwe with rfl | rfl
        · exact hv hwT
        · exact hv' hwT
    obtain ⟨x, hx⟩ := (D.arc e).inner_nonempty
    have hxC : x ∉ Cp := fun h => (SimpleGraph.PlaneDrawing.disjoint_inner_subgraphPoints (D := D) C.toSubgraph heG
      fun h' => heC ((SimpleGraph.Walk.mem_edges_toSubgraph C).1 h')).le_bot ⟨hx, h⟩
    have hR : connectedComponentIn Cpᶜ x ∈ Cpᶜ.regions := Set.connectedComponentIn_mem_regions hxC
    have hsub : ∀ F ∈ D.faces, r e F → F ⊆ connectedComponentIn Cpᶜ x := fun F hF hrF =>
      eb_face_subset_region hCcl hCP hR hF (hrF ((D.arc e).inner_subset_carrier hx)) (mem_connectedComponentIn hxC)
    rcases hreg _ hR with hRI | hRO
    · by_cases hemp : Ff.bipartiteAbove r e = ∅
      · rw [hemp]
        simp
      obtain ⟨F₀, hF₀⟩ := Finset.nonempty_of_ne_empty hemp
      rw [Finset.mem_bipartiteAbove, hmemFf] at hF₀
      obtain ⟨⟨hF₀f, hF₀I⟩, hrF₀⟩ := hF₀
      have hF₀o : F₀ ≠ D.outerFace := fun h => D.not_isBounded_outerFace (hIb.subset (h ▸ hF₀I))
      obtain ⟨a, b, c', d, h1, h2, h3, h4, hac, hbd, hinc, -, -⟩ := eb_quad hP hF₀f hF₀o
      obtain ⟨Q, hQ, hQe⟩ := eb_quad_cycle h1 h2 h3 h4 hac hbd
      obtain ⟨F₁, hF₁, F₂, hF₂, hF12, hiff, -⟩ :=
        D.exists_two_faces_of_mem_cycle hQ ((hQe e).2 ((hinc e heG).1 hrF₀))
      have : Ff.bipartiteAbove r e = {F₁, F₂} := by
        ext F
        rw [Finset.mem_bipartiteAbove, hmemFf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hF, -⟩, hrF⟩
          exact (hiff F hF).1 hrF
        · rintro (rfl | rfl)
          · have hrF := (hiff F hF₁).2 (Or.inl rfl)
            exact ⟨⟨hF₁, hRI ▸ hsub F hF₁ hrF⟩, hrF⟩
          · have hrF := (hiff F hF₂).2 (Or.inr rfl)
            exact ⟨⟨hF₂, hRI ▸ hsub F hF₂ hrF⟩, hrF⟩
      rw [this, Finset.card_pair hF12]
      exact even_two
    · have : Ff.bipartiteAbove r e = ∅ := by
        ext F
        rw [Finset.mem_bipartiteAbove, hmemFf]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro ⟨hF, hFI⟩ hrF
        exact hIO' F hF hFI (hRO ▸ hsub F hF hrF)
      rw [this]
      simp
  -- every face inside has an even number of such edges
  have hfaces : ∀ F ∈ Ff, Even (Sf.bipartiteBelow r F).card := by
    intro F hF
    obtain ⟨hFf, hFI⟩ := (hmemFf F).1 hF
    have hFo : F ≠ D.outerFace := fun h => D.not_isBounded_outerFace (hIb.subset (h ▸ hFI))
    obtain ⟨a, b, c', d, h1, h2, h3, h4, hac, hbd, hinc, hc1, hc2⟩ := eb_quad hP hFf hFo
    have : Sf.bipartiteBelow r F =
        Sf.filter fun e => e = s(a, b) ∨ e = s(b, c') ∨ e = s(c', d) ∨ e = s(d, a) := by
      ext e
      simp only [Finset.mem_bipartiteBelow, Finset.mem_filter]
      constructor
      · rintro ⟨he, hrF⟩
        exact ⟨he, (hinc e ((hSm e).1 he).1).1 hrF⟩
      · rintro ⟨he, h⟩
        exact ⟨he, (hinc e ((hSm e).1 he).1).2 h⟩
    rw [this]
    exact eb_even_quad hS hTc hSm h1 h2 h3 h4 hac hbd hc1 hc2
  -- the double count
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Sf) (t := Ff) r
  have huS : s(u, u') ∈ Sf := (hSm _).2 ⟨huu, hcu, u, Sym2.mem_mk_left _ _, hu⟩
  rw [← Finset.add_sum_erase Sf _ huS, hone] at hdc
  obtain ⟨k, hk⟩ := Finset.even_sum _ fun e he => hother e (Finset.mem_of_mem_erase he)
    (Finset.ne_of_mem_erase he)
  obtain ⟨m, hm⟩ := Finset.even_sum _ hfaces
  omega

/-! ### Lifting walks -/

omit [Fintype W] in
/-- A walk of the graph induced on `s`, from a vertex of `t ⊆ s` that is closed under the edges into `s`, is a walk of
the graph induced on `t`. -/
private theorem eb_reachable_induce {H : SimpleGraph W} {s t : Set W}
    (hts : ∀ w z, w ∈ t → z ∈ s → H.Adj w z → z ∈ t) {x y : s} (h : (H.induce s).Reachable x y)
    (hx : x.1 ∈ t) : ∃ hy : y.1 ∈ t, (H.induce t).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨hx, Reachable.refl _⟩
  | @cons a b y' hadj p ih =>
    have hb : b.1 ∈ t := hts _ _ hx b.2 hadj
    obtain ⟨hy, hr⟩ := ih hb
    exact ⟨hy, (Adj.reachable (show (H.induce t).Adj ⟨a.1, hx⟩ ⟨b.1, hb⟩ from hadj)).trans hr⟩

omit [Fintype W] in
/-- A walk of a graph on a set of vertices, whose edges are edges of `G` of colours other than `c'`, joins its ends
without the colour `c'`. -/
private theorem eb_reachable_of_walk {t : Set W} {c' : Split X} {Tr : SimpleGraph t}
    (hTr : ∀ x y, Tr.Adj x y → G.Adj x.1 y.1) (hno : ∀ x y, Tr.Adj x y → col s(x.1, y.1) ≠ c') {x y : t}
    (p : Tr.Walk x y) : (G.deleteEdges {e | col e = c'}).Reachable x.1 y.1 := by
  induction p with
  | nil => exact Reachable.refl _
  | cons h p ih => exact (eb_adj_delete (hTr _ _ h) (hno _ _ h)).reachable.trans ih

/-! ### The ends on one side of a colour class -/

/-- The ends on one side of `c` are at most the edges of colour `c`: each is the end of one of them, and no two ends on
one side are joined by an edge of colour `c`. -/
private theorem eb_ncard_ends_le (hS : IsSplitNetwork G col lab K) (c : Split X) (r : W) :
    {w | w ∈ colorEnds G col c ∧ (G.deleteEdges {e | col e = c}).Reachable r w}.ncard ≤
      {e | e ∈ G.edgeSet ∧ col e = c}.ncard := by
  refine Set.ncard_le_ncard_of_injOn
    (fun w => if h : w ∈ colorEnds G col c then s(w, h.choose) else s(w, w)) ?_ ?_
  · rintro w ⟨hw, -⟩
    simp only [hw, ↓reduceDIte]
    exact ⟨hw.choose_spec.1, hw.choose_spec.2⟩
  · rintro w₁ ⟨hw₁, hr₁⟩ w₂ ⟨hw₂, hr₂⟩ h
    simp only [hw₁, hw₂, ↓reduceDIte] at h
    rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨h', -⟩
    · exact h'
    · exfalso
      have hadj := hw₂.choose_spec.1
      have hcol := hw₂.choose_spec.2
      rw [← h'] at hadj hcol
      exact eb_not_reachable hS hadj hcol (hr₂.symm.trans hr₁)

/-- A split `c'` incompatible with `c` has ends of the edges of colour `c` on one side of `c` (that of `λ(x₀)`) on both
of its sides: walks without the colour `c'` from `λ(x₁)` to `λ(y₁)` and from `λ(x₂)` to `λ(y₂)`, for taxa in the four
classes of the sides of `c` and `c'`, cross `c`, and the edges where they first leave the side of `λ(x₀)` have colour
`c`. -/
private theorem eb_exists_sides (hS : IsSplitNetwork G col lab K) {c' : Split X} (hc' : c' ∈ K)
    (hinc : ¬ c.Compatible c') {A : Finset X} (hA : A ∈ c.val)
    (hsep : ∀ x y, (G.deleteEdges {e | col e = c}).Reachable (lab x) (lab y) ↔ (x ∈ A ↔ y ∈ A))
    {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∃ t₁ t₂, (t₁ ∈ colorEnds G col c ∧ (G.deleteEdges {e | col e = c}).Reachable (lab x₀) t₁) ∧
      (t₂ ∈ colorEnds G col c ∧ (G.deleteEdges {e | col e = c}).Reachable (lab x₀) t₂) ∧
      ¬ (G.deleteEdges {e | col e = c'}).Reachable t₁ t₂ := by
  obtain ⟨A', hA', hsep'⟩ := hS.separates c' hc'
  have hnd : ∀ B ∈ c.val, ∀ B' ∈ c'.val, ∃ x, x ∈ B ∧ x ∈ B' := by
    intro B hB B' hB'
    by_contra h
    exact hinc ⟨B, hB, B', hB', Finset.disjoint_left.2 fun x hx hx' => h ⟨x, hx, hx'⟩⟩
  obtain ⟨x₁, hx₁A, hx₁A'⟩ := hnd A hA A' hA'
  obtain ⟨x₂, hx₂A, hx₂A'⟩ := hnd A hA A'ᶜ (eb_compl_mem hA')
  obtain ⟨y₁, hy₁A, hy₁A'⟩ := hnd Aᶜ (eb_compl_mem hA) A' hA'
  obtain ⟨y₂, hy₂A, hy₂A'⟩ := hnd Aᶜ (eb_compl_mem hA) A'ᶜ (eb_compl_mem hA')
  rw [Finset.mem_compl] at hx₂A' hy₁A hy₂A hy₂A'
  have cross : ∀ x y, x ∈ A → y ∉ A → (G.deleteEdges {e | col e = c'}).Reachable (lab x) (lab y) →
      ∃ t, t ∈ colorEnds G col c ∧ (G.deleteEdges {e | col e = c}).Reachable (lab x) t ∧
        (G.deleteEdges {e | col e = c'}).Reachable (lab x) t := by
    rintro x y hx hy ⟨w⟩
    obtain ⟨d, hd, hd1, hd2⟩ := w.exists_boundary_dart {z | (G.deleteEdges {e | col e = c}).Reachable (lab x) z}
      (Reachable.refl _) (fun h => hy (((hsep x y).1 h).1 hx))
    have hadj := d.adj
    rw [deleteEdges_adj] at hadj
    have hcol : col s(d.fst, d.snd) = c := by
      by_contra hne
      exact hd2 (Reachable.trans hd1 (eb_adj_delete hadj.1 hne).reachable)
    exact ⟨d.fst, ⟨d.snd, hadj.1, hcol⟩, hd1,
      eb_reachable_of_mem_support w (w.dart_fst_mem_support_of_mem_darts hd)⟩
  obtain ⟨t₁, ht₁, hr₁, hr₁'⟩ := cross x₁ y₁ hx₁A hy₁A ((hsep' x₁ y₁).2 (iff_of_true hx₁A' hy₁A'))
  obtain ⟨t₂, ht₂, hr₂, hr₂'⟩ := cross x₂ y₂ hx₂A hy₂A ((hsep' x₂ y₂).2 (iff_of_false hx₂A' hy₂A'))
  refine ⟨t₁, t₂, ⟨ht₁, ((hsep x₀ x₁).2 (iff_of_true hx₀ hx₁A)).trans hr₁⟩,
    ⟨ht₂, ((hsep x₀ x₂).2 (iff_of_true hx₀ hx₂A)).trans hr₂⟩, fun h => ?_⟩
  exact hx₂A' (((hsep' x₁ x₂).1 (hr₁'.trans (h.trans hr₂'.symm))).1 hx₁A')

end Helpers

set_option linter.unusedVariables false in
/-- **The ends on one side of a colour class are connected through such ends**, in a plane split network whose bounded
faces are parallelograms. The argument is ours (module docstring): a parity count over the faces inside a cycle
through two edges of colour `c`. -/
theorem reachable_colorEnds (hS : IsSplitNetwork G col lab K) (hP : ParallelogramFaces G col D) {c : Split X}
    (hc : c ∈ K) {u v : W} (hu : u ∈ colorEnds G col c) (hv : v ∈ colorEnds G col c)
    (huv : (G.deleteEdges {e | col e = c}).Reachable u v) :
    ((G.deleteEdges {e | col e = c}).induce (colorEnds G col c)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  by_contra hnr
  -- the class of `u`: the ends joined to `u` through ends
  set T : Set W := {w | ∃ hw : w ∈ colorEnds G col c,
    ((G.deleteEdges {e | col e = c}).induce (colorEnds G col c)).Reachable ⟨u, hu⟩ ⟨w, hw⟩}
  have hTc : ∀ w z, w ∈ T → z ∈ colorEnds G col c → G.Adj w z → col s(w, z) ≠ c → z ∈ T := by
    rintro w z ⟨hw, hr⟩ hz hadj hcol
    exact ⟨hz, hr.trans (SimpleGraph.Adj.reachable
      (show ((G.deleteEdges {e | col e = c}).induce (colorEnds G col c)).Adj ⟨w, hw⟩ ⟨z, hz⟩ from
        eb_adj_delete hadj hcol))⟩
  have hTr : ∀ w ∈ T, (G.deleteEdges {e | col e = c}).Reachable u w := by
    rintro w ⟨hw, hr⟩
    exact hr.map (SimpleGraph.Embedding.induce _).toHom
  obtain ⟨u', huu, hcu⟩ := id hu
  obtain ⟨v', hvv, hcv⟩ := id hv
  have huT : u ∈ T := ⟨hu, SimpleGraph.Reachable.refl _⟩
  have hvT : v ∉ T := fun ⟨_, hr⟩ => hnr hr
  have hv'T : v' ∉ T := fun h => eb_not_reachable hS hvv hcv (huv.symm.trans (hTr v' h))
  exact eb_core hS hP hTc huT huu hcu hvT hv'T hvv hcv huv

/-- **A split colours at least one edge more than the splits incompatible with it.** The argument is ours (module
docstring): the ends on one side of `c` are connected (`reachable_colorEnds`), and a spanning tree of them has an edge
of each split incompatible with `c`. -/
theorem card_colorClass_ge (hS : IsSplitNetwork G col lab K) (hP : ParallelogramFaces G col D) {c : Split X}
    (hc : c ∈ K) : 1 + {c' | c' ∈ K ∧ ¬ c.Compatible c'}.ncard ≤ {e | e ∈ G.edgeSet ∧ col e = c}.ncard := by
  obtain ⟨A, hA, hsep⟩ := hS.separates c hc
  obtain ⟨⟨x₀, hx₀⟩, -⟩ := External.HusonRuppScornavacca2010.Split.exists_mem_notMem_of_mem hA
  -- the ends on the side of `λ(x₀)`
  set T : Set W := {w | w ∈ colorEnds G col c ∧ (G.deleteEdges {e | col e = c}).Reachable (lab x₀) w}
  refine le_trans ?_ (eb_ncard_ends_le hS c (lab x₀))
  obtain ⟨e₀, he₀, hce₀⟩ := hS.onto c hc
  induction e₀ using Sym2.ind with
  | h a b =>
  have hTne : T.Nonempty := by
    rcases eb_reachable_or hS he₀ hce₀ (lab x₀) with h | h
    · exact ⟨a, ⟨b, he₀, hce₀⟩, h⟩
    · exact ⟨b, ⟨a, he₀.symm, by rw [Sym2.eq_swap]; exact hce₀⟩, h⟩
  -- the ends on that side are connected through such ends
  have hconn : ((G.deleteEdges {e | col e = c}).induce T).Connected := by
    have : Nonempty T := hTne.to_subtype
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have hr := reachable_colorEnds hS hP hc ht₁.1 ht₂.1 (ht₁.2.symm.trans ht₂.2)
    obtain ⟨_, hr'⟩ := eb_reachable_induce (t := T)
      (fun w z hw hz hadj => ⟨hz, hw.2.trans hadj.reachable⟩) hr ht₁
    exact hr'
  obtain ⟨Tr, hTrle, hTree⟩ := hconn.exists_isTree_le
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.1 hTree).2
  -- every split incompatible with `c` colours an edge of the spanning tree
  have hsub : {c' | c' ∈ K ∧ ¬ c.Compatible c'} ⊆ (fun e : Sym2 T => col (e.map Subtype.val)) '' Tr.edgeSet := by
    rintro c' ⟨hc', hinc⟩
    obtain ⟨t₁, t₂, ht₁, ht₂, hnr⟩ := eb_exists_sides hS hc' hinc hA hsep hx₀
    by_contra hno
    obtain ⟨w⟩ := hTree.connected.preconnected ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    refine hnr (eb_reachable_of_walk (Tr := Tr) (fun x y h => ?_) (fun x y h hcol => hno ⟨s(x, y), h, hcol⟩) w)
    have := hTrle h
    rw [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj] at this
    exact this.1
  calc 1 + {c' | c' ∈ K ∧ ¬ c.Compatible c'}.ncard
      ≤ 1 + ((fun e : Sym2 T => col (e.map Subtype.val)) '' Tr.edgeSet).ncard := by
        have := Set.ncard_le_ncard hsub
        omega
    _ ≤ 1 + Tr.edgeSet.ncard := by
        have := Set.ncard_image_le (f := fun e : Sym2 T => col (e.map Subtype.val)) (s := Tr.edgeSet)
        omega
    _ = T.ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq T, ← hcard, add_comm]

/-- **The lower bound of Lemma 3**: a plane split network representing `K` whose bounded faces are parallelograms has
at least `|K| + |incPairs K|` edges. -/
theorem ncard_add_ncard_incPairs_le (hS : IsSplitNetwork G col lab K) (hP : ParallelogramFaces G col D) :
    K.ncard + (incPairs K).ncard ≤ G.edgeSet.ncard := by
  set Kf : Finset (Split X) := Finset.univ.filter (· ∈ K)
  have hK : K = ↑Kf := by
    ext c
    simp [Kf]
  -- the pairs of incompatible splits, by their first split
  have hinc : (incPairs K).ncard = ∑ c ∈ Kf, (Kf.filter fun c' => ¬ c.Compatible c').card := by
    have : incPairs K = ↑((Kf ×ˢ Kf).filter fun p => ¬ p.1.Compatible p.2) := by
      ext p
      simp [incPairs, Kf, and_assoc]
    rw [this, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.card_filter]
  -- the edges, by their colours
  have hedges : G.edgeSet.ncard = ∑ c ∈ Kf, {e | e ∈ G.edgeSet ∧ col e = c}.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      Finset.card_eq_sum_card_fiberwise (f := col) (t := Kf) fun e he => by
        simpa [Kf] using hS.colors e (SimpleGraph.mem_edgeFinset.1 he)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp
  have hQ : ∀ c ∈ Kf, (Kf.filter fun c' => ¬ c.Compatible c').card = {c' | c' ∈ K ∧ ¬ c.Compatible c'}.ncard := by
    intro c _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext c'
    simp [Kf]
  rw [hinc, hedges, hK, Set.ncard_coe_finset, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [hQ c hc]
  exact card_colorClass_ge hS hP (by simpa [Kf] using hc)

end External.DressHuson2004.CNA
