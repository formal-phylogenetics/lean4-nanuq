module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Phylogenetics.Tree.XTree

/-!
# Rooted trees

A tree with a root, given by its parent map and its depth function (`RootedTree`), the one of a Mathlib tree at a
vertex (`RootedTree.ofIsTree`), the ancestor relation (`RootedTree.Anc`), the subtree below a vertex, and the two sides
of the edge from a vertex to its parent (`RootedTree.reachable_deleteEdges_iff`). The proof of the converse of
Theorem 2 of Gambette, Berry, Paul 2012 orders the taxa by a traversal of a spanning tree of the network, rooted here.
-/

@[expose] public noncomputable section

open scoped Classical

namespace External.Gambette2012

/-- A tree with a root, given by the parent of each vertex other than the root and the depth of each vertex: every edge
joins a vertex to its parent. -/
structure RootedTree (V : Type*) where
  graph : SimpleGraph V
  root : V
  parent : V → V
  depth : V → ℕ
  parent_root : parent root = root
  depth_root : depth root = 0
  depth_parent : ∀ w, w ≠ root → depth (parent w) + 1 = depth w
  adj_parent : ∀ w, w ≠ root → graph.Adj w (parent w)
  eq_parent_of_adj : ∀ a b, graph.Adj a b → (a ≠ root ∧ b = parent a) ∨ (b ≠ root ∧ a = parent b)

namespace RootedTree

variable {V : Type*}

/-! ### A Mathlib tree rooted at a vertex -/

section OfIsTree

variable {G : SimpleGraph V}

/-- In a tree, a vertex other than the root has a neighbour one step closer to the root. -/
theorem exists_parent (hG : G.IsTree) (ρ w : V) (hw : w ≠ ρ) :
    ∃ x, G.Adj w x ∧ G.dist ρ x + 1 = G.dist ρ w := by
  obtain ⟨p, -, hlen⟩ := hG.connected.exists_path_of_dist ρ w
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hw)
  refine ⟨p.penultimate, (SimpleGraph.Walk.adj_penultimate hnil).symm, ?_⟩
  have h1 : G.dist ρ p.penultimate ≤ p.dropLast.length := SimpleGraph.dist_le _
  rw [SimpleGraph.Walk.length_dropLast] at h1
  have h2 := (SimpleGraph.Walk.adj_penultimate hnil).diff_dist_adj (u := ρ)
  have h3 : 0 < p.length := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff] at hnil
    omega
  omega

/-- In a tree, a vertex has at most one neighbour one step closer to the root. -/
theorem eq_of_adj_of_dist (hG : G.IsTree) (ρ : V) {w x y : V} (hx : G.Adj x w) (hy : G.Adj y w)
    (hdx : G.dist ρ x + 1 = G.dist ρ w) (hdy : G.dist ρ y + 1 = G.dist ρ w) : x = y := by
  obtain ⟨p, -, hp⟩ := hG.connected.exists_path_of_dist ρ x
  obtain ⟨q, -, hq⟩ := hG.connected.exists_path_of_dist ρ y
  have hp' : (p.concat hx).IsPath :=
    (p.concat hx).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_concat]; omega)
  have hq' : (q.concat hy).IsPath :=
    (q.concat hy).isPath_of_length_eq_dist (by rw [SimpleGraph.Walk.length_concat]; omega)
  have h := (hG.isAcyclic.subsingleton_path ρ w).elim ⟨_, hp'⟩ ⟨_, hq'⟩
  have h' : p.concat hx = q.concat hy := congrArg Subtype.val h
  have := congrArg SimpleGraph.Walk.penultimate h'
  simpa using this

/-- The parent of a vertex in a tree rooted at `ρ`. -/
def treeParent (hG : G.IsTree) (ρ w : V) : V :=
  if h : w = ρ then ρ else (exists_parent hG ρ w h).choose

/-- The parent of a vertex other than the root is a neighbour one step closer to the root. -/
theorem treeParent_spec (hG : G.IsTree) (ρ w : V) (h : w ≠ ρ) :
    G.Adj w (treeParent hG ρ w) ∧ G.dist ρ (treeParent hG ρ w) + 1 = G.dist ρ w := by
  unfold treeParent
  simp only [h, ↓reduceDIte]
  exact (exists_parent hG ρ w h).choose_spec

/-- A Mathlib tree rooted at a vertex: the parent of a vertex is its neighbour one step closer to the root, and its
depth is its distance to the root. -/
def ofIsTree (hG : G.IsTree) (ρ : V) : RootedTree V where
  graph := G
  root := ρ
  parent := treeParent hG ρ
  depth := G.dist ρ
  parent_root := by simp [treeParent]
  depth_root := SimpleGraph.dist_self
  depth_parent w hw := (treeParent_spec hG ρ w hw).2
  adj_parent w hw := (treeParent_spec hG ρ w hw).1
  eq_parent_of_adj a b hab := by
    rcases hG.dist_eq_dist_add_one_of_adj ρ hab with h | h
    · have ha : a ≠ ρ := by
        rintro rfl
        simp at h
      exact Or.inl ⟨ha, eq_of_adj_of_dist hG ρ hab.symm (treeParent_spec hG ρ a ha).1.symm h.symm
        (treeParent_spec hG ρ a ha).2⟩
    · have hb : b ≠ ρ := by
        rintro rfl
        simp at h
      exact Or.inr ⟨hb, eq_of_adj_of_dist hG ρ hab (treeParent_spec hG ρ b hb).1.symm h.symm
        (treeParent_spec hG ρ b hb).2⟩

@[simp] theorem ofIsTree_graph (hG : G.IsTree) (ρ : V) : (ofIsTree hG ρ).graph = G := rfl

@[simp] theorem ofIsTree_root (hG : G.IsTree) (ρ : V) : (ofIsTree hG ρ).root = ρ := rfl

end OfIsTree

variable (τ : RootedTree V)

/-! ### Depths and ancestors -/

/-- A vertex other than the root has a positive depth. -/
theorem depth_pos {w : V} (hw : w ≠ τ.root) : 0 < τ.depth w := by
  have := τ.depth_parent w hw
  omega

/-- The root is the vertex of depth `0`. -/
theorem eq_root_of_depth_eq_zero {w : V} (h : τ.depth w = 0) : w = τ.root := by
  by_contra hw
  have := τ.depth_pos hw
  omega

/-- Going up `k` steps lowers the depth by `k`. -/
theorem depth_iterate (k : ℕ) (w : V) (hk : k ≤ τ.depth w) :
    τ.depth (τ.parent^[k] w) + k = τ.depth w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hne : τ.parent^[k] w ≠ τ.root := by
      intro he
      rw [he, τ.depth_root] at h
      omega
    have := τ.depth_parent _ hne
    omega

/-- The parent of the root is the root. -/
theorem iterate_root (k : ℕ) : τ.parent^[k] τ.root = τ.root := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, τ.parent_root]

/-- Going up as many steps as the depth reaches the root. -/
theorem iterate_depth (w : V) : τ.parent^[τ.depth w] w = τ.root :=
  τ.eq_root_of_depth_eq_zero (by have := τ.depth_iterate (τ.depth w) w le_rfl; omega)

/-- Going up at least as many steps as the depth reaches the root. -/
theorem iterate_of_depth_le (w : V) {k : ℕ} (hk : τ.depth w ≤ k) : τ.parent^[k] w = τ.root := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, τ.iterate_depth, τ.iterate_root]

/-- `u` is an ancestor of `w`, or `w` is in the subtree below `u`: `u` is on the way from `w` to the root. -/
def Anc (u w : V) : Prop := ∃ k, τ.parent^[k] w = u

/-- A vertex is an ancestor of itself. -/
theorem anc_refl (w : V) : τ.Anc w w := ⟨0, rfl⟩

/-- The root is an ancestor of every vertex. -/
theorem anc_root (w : V) : τ.Anc τ.root w := ⟨τ.depth w, τ.iterate_depth w⟩

/-- The parent of a vertex is an ancestor of it. -/
theorem anc_parent (w : V) : τ.Anc (τ.parent w) w := ⟨1, rfl⟩

variable {τ} in
/-- An ancestor is not deeper. -/
theorem Anc.depth_le {u w : V} (h : τ.Anc u w) : τ.depth u ≤ τ.depth w := by
  obtain ⟨k, rfl⟩ := h
  by_cases hk : k ≤ τ.depth w
  · have := τ.depth_iterate k w hk
    omega
  · rw [τ.iterate_of_depth_le w (by omega), τ.depth_root]
    omega

variable {τ} in
/-- An ancestor is reached by going up the difference of the depths. -/
theorem Anc.eq_iterate {u w : V} (h : τ.Anc u w) : τ.parent^[τ.depth w - τ.depth u] w = u := by
  obtain ⟨k, rfl⟩ := h
  by_cases hk : k ≤ τ.depth w
  · have := τ.depth_iterate k w hk
    rw [show τ.depth w - τ.depth (τ.parent^[k] w) = k by omega]
  · rw [τ.iterate_of_depth_le w (show τ.depth w ≤ k by omega), τ.depth_root, Nat.sub_zero,
      τ.iterate_depth]

variable {τ} in
/-- The ancestor relation is transitive. -/
theorem Anc.trans {u v w : V} (h₁ : τ.Anc u v) (h₂ : τ.Anc v w) : τ.Anc u w := by
  obtain ⟨j, rfl⟩ := h₁
  obtain ⟨k, rfl⟩ := h₂
  exact ⟨j + k, by rw [Function.iterate_add_apply]⟩

variable {τ} in
/-- An ancestor at the same depth is the vertex itself. -/
theorem Anc.eq_of_depth_eq {u w : V} (h : τ.Anc u w) (hd : τ.depth u = τ.depth w) : u = w := by
  have := h.eq_iterate
  rw [hd, Nat.sub_self] at this
  exact this.symm

variable {τ} in
/-- The ancestor relation is antisymmetric. -/
theorem Anc.antisymm {u w : V} (h₁ : τ.Anc u w) (h₂ : τ.Anc w u) : u = w :=
  h₁.eq_of_depth_eq (le_antisymm h₁.depth_le h₂.depth_le)

variable {τ} in
/-- Two ancestors of a vertex are comparable. -/
theorem Anc.total {u u' w : V} (h : τ.Anc u w) (h' : τ.Anc u' w) : τ.Anc u u' ∨ τ.Anc u' u := by
  have e := h.eq_iterate
  have e' := h'.eq_iterate
  have hd := h.depth_le
  have hd' := h'.depth_le
  rcases le_total (τ.depth u) (τ.depth u') with hle | hle
  · refine Or.inl ⟨τ.depth u' - τ.depth u, ?_⟩
    calc τ.parent^[τ.depth u' - τ.depth u] u'
        = τ.parent^[τ.depth u' - τ.depth u] (τ.parent^[τ.depth w - τ.depth u'] w) := by rw [e']
      _ = τ.parent^[(τ.depth u' - τ.depth u) + (τ.depth w - τ.depth u')] w := by
        rw [Function.iterate_add_apply]
      _ = τ.parent^[τ.depth w - τ.depth u] w := by congr 1; omega
      _ = u := e
  · refine Or.inr ⟨τ.depth u - τ.depth u', ?_⟩
    calc τ.parent^[τ.depth u - τ.depth u'] u
        = τ.parent^[τ.depth u - τ.depth u'] (τ.parent^[τ.depth w - τ.depth u] w) := by rw [e]
      _ = τ.parent^[(τ.depth u - τ.depth u') + (τ.depth w - τ.depth u)] w := by
        rw [Function.iterate_add_apply]
      _ = τ.parent^[τ.depth w - τ.depth u'] w := by congr 1; omega
      _ = u' := e'

/-- The ancestors of a vertex are itself and the ancestors of its parent. -/
theorem anc_iff {v w : V} : τ.Anc v w ↔ w = v ∨ (w ≠ τ.root ∧ τ.Anc v (τ.parent w)) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl hk
    | succ k =>
      by_cases hw : w = τ.root
      · subst hw
        rw [τ.iterate_root] at hk
        exact Or.inl hk
      · exact Or.inr ⟨hw, ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩⟩
  · rintro (rfl | ⟨-, h⟩)
    · exact τ.anc_refl w
    · exact h.trans (τ.anc_parent w)

variable {τ} in
/-- An ancestor of the parent is an ancestor. -/
theorem Anc.of_parent {v w : V} (h : τ.Anc v (τ.parent w)) : τ.Anc v w := h.trans (τ.anc_parent w)

variable {τ} in
/-- A proper ancestor is an ancestor of the parent. -/
theorem Anc.parent_of_ne {v w : V} (h : τ.Anc v w) (hne : w ≠ v) : τ.Anc v (τ.parent w) := by
  rcases τ.anc_iff.1 h with h | ⟨-, h⟩
  · exact absurd h hne
  · exact h

/-- The only ancestor of the root is the root. -/
theorem eq_root_of_anc_root {w : V} (h : τ.Anc w τ.root) : w = τ.root :=
  h.antisymm (τ.anc_root w)

/-- A vertex other than the root is not an ancestor of its parent. -/
theorem not_anc_parent_self {v : V} (hv : v ≠ τ.root) : ¬ τ.Anc v (τ.parent v) := fun h => by
  have := h.depth_le
  have := τ.depth_parent v hv
  omega

/-! ### The two sides of the edge to the parent -/

/-- An edge of the tree other than the edge from `v` to its parent has both ends below `v` or neither. -/
theorem anc_iff_of_adj {v a b : V} (h : τ.graph.Adj a b) (he : s(a, b) ≠ s(v, τ.parent v)) :
    τ.Anc v a ↔ τ.Anc v b := by
  rcases τ.eq_parent_of_adj a b h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · have hav : a ≠ v := by
      rintro rfl
      exact he rfl
    rw [τ.anc_iff (w := a)]
    simp [hav, ha]
  · have hbv : b ≠ v := by
      rintro rfl
      exact he Sym2.eq_swap
    rw [τ.anc_iff (w := b)]
    simp [hbv, hb]

/-- Going up from `w` to its ancestor `v`, without the edge from `v` to its parent. -/
theorem reachable_of_anc {v w : V} (h : τ.Anc v w) :
    (τ.graph.deleteEdges {s(v, τ.parent v)}).Reachable v w := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing w with
  | zero => subst hk; rfl
  | succ k ih =>
    by_cases hwv : w = v
    · subst hwv; rfl
    have hwr : w ≠ τ.root := by
      rintro rfl
      rw [τ.iterate_root] at hk
      exact hwv hk
    rw [Function.iterate_succ_apply] at hk
    refine (ih hk).trans (SimpleGraph.Adj.reachable ?_).symm
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨τ.adj_parent w hwr, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
    · exact hwv h1
    · have e1 := τ.depth_parent w hwr
      rw [h2] at e1
      have hvr : v ≠ τ.root := by
        rintro rfl
        rw [τ.parent_root] at h1
        exact hwr h1
      have e2 := τ.depth_parent v hvr
      rw [← h1] at e2
      omega

/-- Every vertex is joined to the root. -/
theorem reachable_root (w : V) : τ.graph.Reachable τ.root w := by
  induction h : τ.depth w generalizing w with
  | zero => rw [τ.eq_root_of_depth_eq_zero h]
  | succ k ih =>
    have hw : w ≠ τ.root := fun hw => by rw [hw, τ.depth_root] at h; omega
    have := τ.depth_parent w hw
    exact (ih (τ.parent w) (by omega)).trans (τ.adj_parent w hw).symm.reachable

/-- A rooted tree is connected. -/
theorem connected : τ.graph.Connected :=
  { preconnected := fun u w => (τ.reachable_root u).symm.trans (τ.reachable_root w)
    nonempty := ⟨τ.root⟩ }

/-- Without the edge from `v` to its parent, what is reached from `v` is the subtree below `v`. -/
theorem reachable_deleteEdges_iff {v w : V} :
    (τ.graph.deleteEdges {s(v, τ.parent v)}).Reachable v w ↔ τ.Anc v w := by
  refine ⟨fun h => ?_, τ.reachable_of_anc⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact τ.anc_refl v
  | tail _ hab ih =>
    rw [SimpleGraph.deleteEdges_adj] at hab
    exact (τ.anc_iff_of_adj hab.1 hab.2).1 ih

/-- Without the edge from `v` to its parent, what is outside the subtree below `v` is reached from the parent. -/
theorem reachable_parent_of_not_anc {v w : V} (h : ¬ τ.Anc v w) :
    (τ.graph.deleteEdges {s(v, τ.parent v)}).Reachable (τ.parent v) w :=
  (SimpleGraph.Connected.reachable_or_reachable_deleteEdges τ.connected v (τ.parent v) w).resolve_left
    fun h' => h (τ.reachable_deleteEdges_iff.1 h')

/-! ### Children and common ancestors -/

/-- Below a proper ancestor `t` of `u`, there is a child of `t` on the way to `u`. -/
theorem exists_child_of_anc {t u : V} (h : τ.Anc t u) (hne : u ≠ t) :
    ∃ c, c ≠ τ.root ∧ τ.parent c = t ∧ τ.Anc c u := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing u with
  | zero => exact absurd hk hne
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hu : u ≠ τ.root := by
      rintro rfl
      rw [τ.parent_root, τ.iterate_root] at hk
      exact hne hk
    by_cases hp : τ.parent u = t
    · exact ⟨u, hu, hp, τ.anc_refl u⟩
    · obtain ⟨c, hc, hct, hcu⟩ := ih hp hk
      exact ⟨c, hc, hct, hcu.of_parent⟩

/-- Two children of a vertex with a common descendant are equal. -/
theorem eq_of_parent_eq_of_anc {c c' w : V} (hc : c ≠ τ.root) (hc' : c' ≠ τ.root)
    (hp : τ.parent c = τ.parent c') (h : τ.Anc c w) (h' : τ.Anc c' w) : c = c' := by
  have hd : τ.depth c = τ.depth c' := by
    have := τ.depth_parent c hc
    have := τ.depth_parent c' hc'
    rw [hp] at *
    omega
  rcases h.total h' with h₁ | h₁
  · exact h₁.eq_of_depth_eq hd
  · exact (h₁.eq_of_depth_eq hd.symm).symm

/-- Two vertices have a deepest common ancestor. -/
theorem exists_lca (u w : V) :
    ∃ t, τ.Anc t u ∧ τ.Anc t w ∧ ∀ z, τ.Anc z u → τ.Anc z w → τ.Anc z t := by
  have hex : ∃ k, τ.Anc (τ.parent^[k] u) w := ⟨τ.depth u, by rw [τ.iterate_depth]; exact τ.anc_root w⟩
  refine ⟨τ.parent^[Nat.find hex] u, ⟨_, rfl⟩, Nat.find_spec hex, fun z hzu hzw => ?_⟩
  have e := hzu.eq_iterate
  have hle : Nat.find hex ≤ τ.depth u - τ.depth z := Nat.find_min' hex (by rw [e]; exact hzw)
  refine ⟨τ.depth u - τ.depth z - Nat.find hex, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, e]


end RootedTree

end External.Gambette2012
