module

public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork

/-!
# Isometric colourings of connected bipartite graphs

Facts on the split graphs of Huson, Rupp and Scornavacca 2010 (Definition 5.5.1) that the contraction of a split uses:
a connected bipartite graph with an isometric edge colouring.

* `Nanuq.SGC.color_ne_of_adj_adj`: a colour class is a matching, since a path `v-u-w` with two edges of one colour is
  a shortest path that is not properly coloured.
* `Nanuq.SGC.reachable_or`, `Nanuq.SGC.not_reachable`: deleting the edges of the colour of an edge `uv` leaves every
  vertex joined to `u` or to `v`, and separates `u` from `v`. A shortest path to the nearer end avoids the colour; an
  edge from a vertex nearer to `u` to a vertex nearer to `v` has the colour of `uv`.
* `Nanuq.SGC.color_eq_of_square`: the opposite edges of a square with two edges of one colour have equal colours.
* `Nanuq.SGC.contractRel_iff`: the vertices identified by the contraction of a colour are those joined by an edge of
  that colour.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Nanuq.SGC

open SimpleGraph External.HusonRuppScornavacca2010

variable {W K : Type*} {G : SimpleGraph W} {κ : Sym2 W → K}

/-- In a graph coloured with two colours, the ends of a walk have the same colour iff its length is even. -/
theorem color_eq_iff_even (C : G.Coloring (Fin 2)) {u v : W} (p : G.Walk u v) : C u = C v ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hab := C.valid h
    rw [Walk.length_cons, Nat.even_add_one, ← ih]
    have key : ∀ x y z : Fin 2, x ≠ y → (x = z ↔ ¬ y = z) := by decide
    exact key _ _ _ hab

/-- In a bipartite graph, the two neighbours of a vertex are not adjacent. -/
theorem not_adj_of_adj_adj (hb : G.IsBipartite) {u v w : W} (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj u w := by
  obtain ⟨C⟩ := hb
  intro huw
  have key : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x ≠ z → False := by decide
  exact key _ _ _ (C.valid huv) (C.valid hvw) (C.valid huw)

/-- In a connected bipartite graph, a vertex is not at the same distance from the two ends of an edge. -/
theorem dist_ne_of_adj (hb : G.IsBipartite) (hc : G.Connected) {u v : W} (huv : G.Adj u v) (w : W) :
    G.dist w u ≠ G.dist w v := by
  obtain ⟨C⟩ := hb
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist w u
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist w v
  intro h
  have h1 := color_eq_iff_even C p
  have h2 := color_eq_iff_even C q
  rw [hp, h] at h1
  rw [hq] at h2
  have key : ∀ x y z : Fin 2, y ≠ z → (x = y ↔ x = z) → False := by decide
  exact key _ _ _ (C.valid huv) (h1.trans h2.symm)

/-- In a connected bipartite graph, the distances from a vertex to the two ends of an edge differ by one. -/
theorem dist_adj_cases (hb : G.IsBipartite) (hc : G.Connected) {u v : W} (huv : G.Adj u v) (w : W) :
    G.dist w v = G.dist w u + 1 ∨ G.dist w u = G.dist w v + 1 := by
  have h := huv.diff_dist_adj (u := w)
  have hne := dist_ne_of_adj hb hc huv w
  omega

/-- **A colour class is a matching**: two edges at a vertex have different colours, since the path through the vertex
is a shortest path. -/
theorem color_ne_of_adj_adj (hb : G.IsBipartite) (hc : G.Connected) (hi : IsIsometricColoring G κ) {u v w : W}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) : κ s(u, v) ≠ κ s(u, w) := by
  let p : G.Walk v w := .cons huv.symm (.cons huw .nil)
  have hnadj : ¬ G.Adj v w := not_adj_of_adj_adj hb huv.symm huw
  have h1 := hc.one_lt_dist_of_ne_of_not_adj hvw hnadj
  have h2 : G.dist v w ≤ 2 := dist_le p
  have hp : p.length = G.dist v w := by
    show 2 = G.dist v w
    omega
  have hnd := (hi v w p p hp hp).1
  simp only [walkColors, p, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true] at hnd
  rw [Sym2.eq_swap] at hnd
  exact hnd.1

/-- A shortest walk to the nearer end of an edge avoids the colour of the edge. -/
theorem reachable_of_dist_eq (hc : G.Connected) (hi : IsIsometricColoring G κ) {u v w : W} (huv : G.Adj u v)
    (h : G.dist w v = G.dist w u + 1) : (G.deleteEdges {e | κ e = κ s(u, v)}).Reachable w u := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist w u
  have hq : (p.concat huv).length = G.dist w v := by rw [Walk.length_concat, hp, h]
  have hnd := (hi w v _ _ hq hq).1
  simp only [walkColors, Walk.edges_concat, List.concat_eq_append, List.map_append, List.map_cons,
    List.map_nil] at hnd
  have hnot : κ s(u, v) ∉ p.edges.map κ := fun hm => (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_singleton_self _)
    rfl
  refine ⟨p.toDeleteEdges _ fun e he hmem => hnot ?_⟩
  exact List.mem_map.2 ⟨e, he, hmem⟩

/-- Deleting the edges of the colour of an edge `uv` leaves every vertex joined to `u` or to `v`. -/
theorem reachable_or (hb : G.IsBipartite) (hc : G.Connected) (hi : IsIsometricColoring G κ) {u v : W}
    (huv : G.Adj u v) (w : W) :
    (G.deleteEdges {e | κ e = κ s(u, v)}).Reachable w u ∨ (G.deleteEdges {e | κ e = κ s(u, v)}).Reachable w v := by
  rcases dist_adj_cases hb hc huv w with h | h
  · exact Or.inl (reachable_of_dist_eq hc hi huv h)
  · have := reachable_of_dist_eq hc hi huv.symm h
    rw [Sym2.eq_swap] at this
    exact Or.inr this

/-- An edge from a vertex nearer to `u` to a vertex nearer to `v` has the colour of the edge `uv`. -/
theorem color_eq_of_cross (hb : G.IsBipartite) (hc : G.Connected) (hi : IsIsometricColoring G κ) {u v x y : W}
    (huv : G.Adj u v) (hxy : G.Adj x y) (hx : G.dist x u < G.dist x v) (hy : G.dist y v < G.dist y u) :
    κ s(x, y) = κ s(u, v) := by
  have hxv : G.dist x v = G.dist x u + 1 := by
    rcases dist_adj_cases hb hc huv x with h | h <;> omega
  have hyu : G.dist y u = G.dist y v + 1 := by
    rcases dist_adj_cases hb hc huv y with h | h <;> omega
  have h1 := hxy.diff_dist_adj (u := u)
  have h2 := hxy.diff_dist_adj (u := v)
  rw [dist_comm (u := u), dist_comm (u := u)] at h1
  rw [dist_comm (u := v), dist_comm (u := v)] at h2
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist y v
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x u
  have hl1 : (Walk.cons hxy q).length = G.dist x v := by rw [Walk.length_cons]; omega
  have hl2 : (p.concat huv).length = G.dist x v := by rw [Walk.length_concat]; omega
  have hset := (hi x v _ _ hl2 hl1).2
  have hmem : κ s(u, v) ∈ (walkColors κ (p.concat huv)).toFinset := by
    simp [walkColors, Walk.edges_concat]
  rw [hset] at hmem
  simp only [walkColors, Walk.edges_cons, List.map_cons, List.toFinset_cons, Finset.mem_insert,
    List.mem_toFinset] at hmem
  have hl3 : (q.concat huv.symm).length = G.dist y u := by rw [Walk.length_concat]; omega
  have hnd := (hi y u _ _ hl3 hl3).1
  simp only [walkColors, Walk.edges_concat, List.concat_eq_append, List.map_append, List.map_cons,
    List.map_nil] at hnd
  rcases hmem with h | h
  · exact h.symm
  · exact ((List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) (by rw [Sym2.eq_swap])).elim

/-- **Deleting the edges of the colour of an edge `uv` separates `u` from `v`**: along a walk avoiding the colour, the
vertices stay nearer to `u` than to `v` (`color_eq_of_cross`). -/
theorem not_reachable (hb : G.IsBipartite) (hc : G.Connected) (hi : IsIsometricColoring G κ) {u v : W}
    (huv : G.Adj u v) : ¬ (G.deleteEdges {e | κ e = κ s(u, v)}).Reachable u v := by
  rintro ⟨p⟩
  have key : ∀ {a b : W} (p : (G.deleteEdges {e | κ e = κ s(u, v)}).Walk a b),
      G.dist a u < G.dist a v → G.dist b u < G.dist b v := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a c b h p ih =>
      intro ha
      apply ih
      rw [deleteEdges_adj] at h
      by_contra hc'
      have hne := dist_ne_of_adj hb hc huv c
      exact h.2 (color_eq_of_cross hb hc hi huv h.1 ha (by omega))
  have := key p (by rw [dist_self, dist_eq_one_iff_adj.2 huv]; omega)
  rw [dist_self] at this
  omega

/-- **Opposite edges of a square** `a-b-b'-a'` whose edges `aa'` and `bb'` have one colour, different from that of
`ab`, have equal colours: the two paths from `a` to `b'` are shortest and use the same colours. -/
theorem color_eq_of_square (hb : G.IsBipartite) (hc : G.Connected) (hi : IsIsometricColoring G κ) {a b a' b' : W}
    (hab : G.Adj a b) (haa : G.Adj a a') (hbb : G.Adj b b') (hab' : G.Adj a' b') (hne : κ s(a, b) ≠ κ s(a, a'))
    (hcol : κ s(a, a') = κ s(b, b')) : κ s(a, b) = κ s(a', b') := by
  have hab'ne : a ≠ b' := by
    rintro rfl
    rw [hcol, Sym2.eq_swap] at hne
    exact hne rfl
  have hnadj : ¬ G.Adj a b' := not_adj_of_adj_adj hb hab hbb
  have h1 := hc.one_lt_dist_of_ne_of_not_adj hab'ne hnadj
  let p : G.Walk a b' := .cons hab (.cons hbb .nil)
  let q : G.Walk a b' := .cons haa (.cons hab' .nil)
  have h2 : G.dist a b' ≤ 2 := dist_le p
  have hp : p.length = G.dist a b' := by show 2 = _; omega
  have hq : q.length = G.dist a b' := by show 2 = _; omega
  have hset := (hi a b' p q hp hq).2
  have hmem : κ s(a, b) ∈ (walkColors κ p).toFinset := by simp [walkColors, p]
  rw [hset] at hmem
  simp only [walkColors, q, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_insert, Finset.mem_singleton, insert_empty_eq] at hmem
  rcases hmem with h | h
  · exact absurd h hne
  · exact h

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Sym2 W → Split X}

/-- **The classes of the contraction of a colour** `s`: since the colour class of `s` is a matching, two vertices are
identified iff they are equal or joined by an edge of colour `s`. -/
theorem contractRel_iff (hb : G.IsBipartite) (hc : G.Connected) (hi : IsIsometricColoring G σ) {s : Split X}
    {u w : W} : contractRel G σ s u w ↔ u = w ∨ (G.Adj u w ∧ σ s(u, w) = s) := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact Or.inr hxy
    | refl => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      rcases ih2 with rfl | ⟨h3, h4⟩
      · exact Or.inr ⟨h1, h2⟩
      by_cases hxz : x = z
      · exact Or.inl hxz
      · refine absurd ?_ (color_ne_of_adj_adj hb hc hi h1.symm h3 hxz)
        rw [Sym2.eq_swap, h2, h4]
  · rintro (rfl | h)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h

end Nanuq.SGC
