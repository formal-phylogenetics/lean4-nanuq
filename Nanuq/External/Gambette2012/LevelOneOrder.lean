module

public import Nanuq.External.Gambette2012.RootedTree
public import Nanuq.External.Gambette2012.Lex
public import Phylogenetics.Network.Level1.CyclicOrder
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max

/-!
# An order of the taxa of a level-1 graph in which its connected bipartitions are intervals

The converse of Theorem 2 of Gambette, Berry, Paul 2012, in graph terms (`Frame.exists_order`). A graph `G` with a set
`R` of edges whose removal leaves a spanning tree, with at most one edge of `R` in each blob, is given with this tree,
rooted (`Frame`). The two ends of an edge of `R` are joined by a path of the tree, and with it the edge makes a cycle of
`G`. No two of these cycles meet (`Frame.uniqueCrossing_of_blob`): a vertex on both would put the two edges in one blob.

Let `P | Q` be a bipartition of the vertices into two connected sets, the root in `Q`, and `u₁` the deepest vertex whose
edge to its parent it cuts (`Frame.classify`). Then `P` is the subtree below `u₁`; or the union of it and a disjoint
subtree below a vertex `u₂`, both `u₁` and `u₂` on the cycle of an edge of `R` that crosses their edges to their
parents; or the subtree below such a vertex `u₂` above `u₁`, without the subtree below `u₁`. The taxa are ordered by a
traversal of the tree that goes around each cycle: below the top of a cycle, the side towards one end of its edge of `R`
first and the side towards the other end next; on the first side, the child on the cycle last; on the second side, the
child on the cycle first (`Frame.rank`). This is the lexicographic order of the lists of the ranks met on the way down
from the root (`Frame.key`), in which the three kinds of sets are intervals (`Lex.lean`,
`Frame.keyConvex_of_isConnSet`).
-/

@[expose] public noncomputable section

open scoped Classical

namespace External.Gambette2012

variable {V : Type*}

/-! ### Connected sets -/

/-- The set `S` is connected in `G`: two of its vertices are joined by a walk of `G` inside `S`. -/
def IsConnSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S) u w

/-- A connected set that meets `U`, with no edge inside it leaving `U`, is inside `U`. -/
theorem IsConnSet.subset {G : SimpleGraph V} {S U : Set V} (hS : IsConnSet G S) {a : V} (ha : a ∈ S)
    (haU : a ∈ U) (h : ∀ x y, x ∈ S → y ∈ S → G.Adj x y → x ∈ U → y ∈ U) : S ⊆ U := by
  intro w hw
  induction hS a ha w hw with
  | refl => exact haU
  | tail _ hbc ih => exact h _ _ hbc.2.1 hbc.2.2 hbc.1 (ih hbc.2.1)

/-- Two vertices in the same blob of `G`: joined after the removal of every bridge. -/
def SameBlobG (G : SimpleGraph V) (u v : V) : Prop := (G.deleteEdges {e | G.IsBridge e}).Reachable u v

/-- The two ends of an edge that is not a bridge are in one blob. -/
theorem sameBlobG_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) (hb : ¬ G.IsBridge s(u, v)) :
    SameBlobG G u v :=
  SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨h, hb⟩)

/-! ### A graph with a rooted spanning tree -/

/-- A graph with a set of edges whose removal leaves a tree, rooted. -/
structure Frame (V : Type*) where
  graph : SimpleGraph V
  removed : Set (Sym2 V)
  tree : RootedTree V
  tree_graph : tree.graph = graph.deleteEdges removed

namespace Frame

variable (F : Frame V)

/-- The edge `r` crosses the edge from `c` to its parent: exactly one of its ends is below `c`. -/
def Crosses (r : Sym2 V) (c : V) : Prop :=
  c ≠ F.tree.root ∧ ∃ a b, r = s(a, b) ∧ F.tree.Anc c a ∧ ¬ F.tree.Anc c b

/-- Two edges of `R` that cross edges of the tree with an end in common are equal: the cycles of the edges of `R` have
no vertex in common. -/
def UniqueCrossing : Prop :=
  ∀ r ∈ F.removed, ∀ r' ∈ F.removed, ∀ c c', F.Crosses r c → F.Crosses r' c' →
    (c = c' ∨ c = F.tree.parent c' ∨ F.tree.parent c = c' ∨ F.tree.parent c = F.tree.parent c') → r = r'

/-- An edge of `G` is an edge of the tree or an edge of `R`. -/
theorem adj_cases {x y : V} (h : F.graph.Adj x y) : F.tree.graph.Adj x y ∨ s(x, y) ∈ F.removed := by
  by_cases hr : s(x, y) ∈ F.removed
  · exact Or.inr hr
  · left
    rw [F.tree_graph, SimpleGraph.deleteEdges_adj]
    exact ⟨h, hr⟩

/-- An edge of the tree is an edge of `G` outside `R`. -/
theorem graph_adj_of_tree_adj {x y : V} (h : F.tree.graph.Adj x y) :
    F.graph.Adj x y ∧ s(x, y) ∉ F.removed := by
  rw [F.tree_graph, SimpleGraph.deleteEdges_adj] at h
  exact h

/-- Without an edge `g`, the tree is a subgraph of `G` without `g`. -/
theorem tree_le_deleteEdges (g : Sym2 V) :
    F.tree.graph.deleteEdges {g} ≤ F.graph.deleteEdges {g} := by
  intro x y h
  rw [SimpleGraph.deleteEdges_adj] at h ⊢
  exact ⟨(F.graph_adj_of_tree_adj h.1).1, h.2⟩

/-- The tree is a subgraph of `G`. -/
theorem tree_le : F.tree.graph ≤ F.graph := fun _ _ h => (F.graph_adj_of_tree_adj h).1

/-- An edge of `G` with one end below `u` and the other not is the edge from `u` to its parent, or an edge of `R`
crossing it. -/
theorem adj_out {u x y : V} (hu : u ≠ F.tree.root) (h : F.graph.Adj x y) (hx : F.tree.Anc u x)
    (hy : ¬ F.tree.Anc u y) :
    (x = u ∧ y = F.tree.parent u) ∨ (s(x, y) ∈ F.removed ∧ F.Crosses s(x, y) u) := by
  rcases F.adj_cases h with h | h
  · left
    by_contra hne
    have he : s(x, y) ≠ s(u, F.tree.parent u) := by
      intro he
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ⟨rfl, rfl⟩
      · exact F.tree.not_anc_parent_self hu hx
    exact hy ((F.tree.anc_iff_of_adj h he).1 hx)
  · exact Or.inr ⟨h, hu, x, y, rfl, hx, hy⟩

/-- An edge `ab` crosses the edge from `c` to its parent when exactly one of `a, b` is below `c`. -/
theorem crosses_symm_iff {r : Sym2 V} {c a b : V} (hr : r = s(a, b)) :
    F.Crosses r c ↔ c ≠ F.tree.root ∧ (F.tree.Anc c a ↔ ¬ F.tree.Anc c b) := by
  subst hr
  constructor
  · rintro ⟨hc, a', b', he, ha, hb⟩
    refine ⟨hc, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · tauto
    · tauto
  · rintro ⟨hc, h⟩
    by_cases ha : F.tree.Anc c a
    · exact ⟨hc, a, b, rfl, ha, h.1 ha⟩
    · exact ⟨hc, b, a, Sym2.eq_swap, by tauto, ha⟩

/-- An edge with both ends below `c` does not cross the edge from `c` to its parent. -/
theorem not_crosses_of_anc {r : Sym2 V} {c a b : V} (hr : r = s(a, b)) (ha : F.tree.Anc c a)
    (hb : F.tree.Anc c b) : ¬ F.Crosses r c := by
  rw [F.crosses_symm_iff hr]
  tauto

/-! ### No two cycles meet -/

section Blob

variable {F}

/-- The edge from `c` to its parent, crossed by an edge of `R`, is not a bridge. -/
theorem not_isBridge_parent (hR : F.removed ⊆ F.graph.edgeSet) {r : Sym2 V} (hr : r ∈ F.removed) {c : V}
    (hc : F.Crosses r c) : ¬ F.graph.IsBridge s(c, F.tree.parent c) := by
  obtain ⟨hc, a, b, rfl, ha, hb⟩ := hc
  rw [SimpleGraph.isBridge_iff, not_not]
  have h₁ := (F.tree.reachable_of_anc ha).mono (F.tree_le_deleteEdges _)
  have h₃ := (F.tree.reachable_parent_of_not_anc hb).mono (F.tree_le_deleteEdges _)
  have h₂ : (F.graph.deleteEdges {s(c, F.tree.parent c)}).Adj a b := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hR hr, ?_⟩
    intro he
    rw [Set.mem_singleton_iff] at he
    have := (F.graph_adj_of_tree_adj (F.tree.adj_parent c hc)).2
    rw [← he] at this
    exact this hr
  exact h₁.trans (h₂.reachable.trans h₃.symm)

/-- An edge of `R` is not a bridge. -/
theorem not_isBridge_removed {a b : V} (hr : s(a, b) ∈ F.removed) : ¬ F.graph.IsBridge s(a, b) := by
  rw [SimpleGraph.isBridge_iff, not_not]
  refine (F.tree.connected.preconnected a b).mono ?_
  intro x y h
  have := F.graph_adj_of_tree_adj h
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨this.1, fun he => this.2 (he ▸ hr)⟩

/-- The two ends of an edge of `R` are in one blob. -/
theorem sameBlobG_removed (hR : F.removed ⊆ F.graph.edgeSet) {a b : V} (hr : s(a, b) ∈ F.removed) :
    SameBlobG F.graph a b :=
  sameBlobG_of_adj (hR hr) (not_isBridge_removed hr)

/-- Going up from an end of an edge of `R` to a vertex whose edge to its parent the edge crosses stays in one blob. -/
theorem sameBlobG_of_crosses (hR : F.removed ⊆ F.graph.edgeSet) {c a b : V} (hr : s(a, b) ∈ F.removed)
    (hc : c ≠ F.tree.root) (ha : F.tree.Anc c a) (hb : ¬ F.tree.Anc c b) : SameBlobG F.graph a c := by
  suffices h : ∀ k x, F.tree.parent^[k] a = x → F.tree.Anc c x → SameBlobG F.graph a x from
    h _ c ha.choose_spec (F.tree.anc_refl c)
  intro k
  induction k with
  | zero => intro x hx _; subst hx; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro x hx hcx
    rw [Function.iterate_succ_apply'] at hx
    set y := F.tree.parent^[k] a
    have hya : F.tree.Anc y a := ⟨k, rfl⟩
    have hcy : F.tree.Anc c y := by
      rcases ha.total hya with h | h
      · exact h
      · by_cases hyr : y = F.tree.root
        · rw [hyr, F.tree.parent_root] at hx
          subst hx
          exact absurd (F.tree.eq_root_of_anc_root hcx) hc
        · have h1 := h.depth_le
          have h2 := hcx.depth_le
          have h3 := F.tree.depth_parent y hyr
          rw [hx] at h3
          omega
    have hyr : y ≠ F.tree.root := by
      intro hyr
      rw [hyr] at hcy
      exact hc (F.tree.eq_root_of_anc_root hcy)
    have hyb : ¬ F.tree.Anc y b := fun h => hb (hcy.trans h)
    have hcr : F.Crosses s(a, b) y := ⟨hyr, a, b, rfl, hya, hyb⟩
    have h₁ := ih y rfl hcy
    have h₂ := sameBlobG_of_adj (F.tree_le (F.tree.adj_parent y hyr)) (not_isBridge_parent hR hr hcr)
    rw [hx] at h₂
    exact h₁.trans h₂

/-- The ends of an edge of `R` crossing the edge from `c` to its parent, `c` and its parent, are in one blob. -/
theorem sameBlobG_ends (hR : F.removed ⊆ F.graph.edgeSet) {r : Sym2 V} (hr : r ∈ F.removed) {c : V}
    (hc : F.Crosses r c) :
    (∀ w ∈ r, SameBlobG F.graph c w) ∧ SameBlobG F.graph c (F.tree.parent c) := by
  obtain ⟨hcr, a, b, rfl, ha, hb⟩ := hc
  have hac := sameBlobG_of_crosses hR hr hcr ha hb
  have hab := sameBlobG_removed hR hr
  refine ⟨fun w hw => ?_, sameBlobG_of_adj (F.tree_le (F.tree.adj_parent c hcr))
    (not_isBridge_parent hR hr ⟨hcr, a, b, rfl, ha, hb⟩)⟩
  rcases Sym2.mem_iff.1 hw with rfl | rfl
  · exact hac.symm
  · exact hac.symm.trans hab

/-- **No two cycles meet**: with at most one edge of `R` in each blob, two edges of `R` crossing edges of the tree with
a common end are equal. -/
theorem uniqueCrossing_of_blob [Finite V] (hR : F.removed ⊆ F.graph.edgeSet)
    (hblob : ∀ v, {e ∈ F.removed | ∀ w ∈ e, SameBlobG F.graph v w}.ncard ≤ 1) : F.UniqueCrossing := by
  intro r hr r' hr' c c' hc hc' hshare
  by_contra hne
  have h₁ := sameBlobG_ends hR hr hc
  have h₂ := sameBlobG_ends hR hr' hc'
  -- a common vertex `z` of the two edges of the tree
  obtain ⟨z, hz, hz'⟩ : ∃ z, SameBlobG F.graph z c ∧ SameBlobG F.graph z c' := by
    rcases hshare with rfl | rfl | h | h
    · exact ⟨c, .refl _, .refl _⟩
    · exact ⟨F.tree.parent c', .refl _, h₂.2.symm⟩
    · exact ⟨c', by rw [← h]; exact h₁.2.symm, .refl _⟩
    · exact ⟨F.tree.parent c, h₁.2.symm, by rw [h]; exact h₂.2.symm⟩
  have hsub : ({r, r'} : Set (Sym2 V)) ⊆ {e ∈ F.removed | ∀ w ∈ e, SameBlobG F.graph z w} := by
    intro e he
    rcases he with rfl | he
    · exact ⟨hr, fun w hw => hz.trans (h₁.1 w hw)⟩
    · rw [Set.mem_singleton_iff] at he
      subst he
      exact ⟨hr', fun w hw => hz'.trans (h₂.1 w hw)⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne] at this
  exact absurd (hblob z) (by omega)

end Blob

/-! ### Connected bipartitions -/

/-- Going up from a vertex of `S` to an ancestor outside `S`, the last vertex in `S`. -/
theorem _root_.External.Gambette2012.RootedTree.exists_exit (τ : RootedTree V) (S : Set V) {w z : V}
    (hw : w ∈ S) (hz : z ∉ S) (hzw : τ.Anc z w) :
    ∃ u, u ∈ S ∧ τ.parent u ∉ S ∧ u ≠ τ.root ∧ τ.Anc u w ∧ τ.Anc z u ∧ u ≠ z := by
  obtain ⟨k, hk⟩ := hzw
  have hex : ∃ k, τ.parent^[k] w ∉ S := ⟨k, hk ▸ hz⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this hw
  have hle : Nat.find hex ≤ k := Nat.find_min' hex (hk ▸ hz)
  set j := Nat.find hex - 1
  have hj : Nat.find hex = j + 1 := by omega
  have huS : τ.parent^[j] w ∈ S := by
    by_contra h
    exact Nat.find_min hex (show j < Nat.find hex by omega) h
  have hpu : τ.parent (τ.parent^[j] w) ∉ S := by
    have := Nat.find_spec hex
    rw [hj, Function.iterate_succ_apply'] at this
    exact this
  refine ⟨τ.parent^[j] w, huS, hpu, ?_, ⟨j, rfl⟩, ⟨k - j, ?_⟩, ?_⟩
  · intro h
    rw [h, τ.parent_root] at hpu
    rw [h] at huS
    exact hpu huS
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hk]
  · rintro rfl
    exact hz huS

variable {F}

/-- At most one edge of `R` crosses the edge from a vertex to its parent. -/
theorem eq_of_crosses (hU : F.UniqueCrossing) {r r' : Sym2 V} (hr : r ∈ F.removed) (hr' : r' ∈ F.removed)
    {c : V} (hc : F.Crosses r c) (hc' : F.Crosses r' c) : r' = r :=
  (hU r hr r' hr' c c hc hc' (Or.inl rfl)).symm

/-- **The connected bipartitions**: if `S` and its complement are connected, and `S` holds the subtree below `u₁` but
not the parent of `u₁`, then `S` is the subtree below `u₁`, or the union of it and a disjoint subtree below `u₂` on the
cycle of an edge `r` of `R` that crosses the edges from `u₁` and from `u₂` to their parents; or else the complement of
`S` is the subtree below an ancestor `u₂` of `u₁` on such a cycle without the subtree below `u₁`. -/
theorem classify (hU : F.UniqueCrossing) {S : Set V} (hS : IsConnSet F.graph S) (hS' : IsConnSet F.graph Sᶜ)
    {u₁ : V} (hu₁ : u₁ ≠ F.tree.root) (h₁ : u₁ ∈ S) (hp₁ : F.tree.parent u₁ ∉ S)
    (hmono : ∀ x, F.tree.Anc u₁ x → x ∈ S) :
    S = {x | F.tree.Anc u₁ x} ∨
    (∃ r ∈ F.removed, ∃ u₂, F.Crosses r u₁ ∧ F.Crosses r u₂ ∧ ¬ F.tree.Anc u₁ u₂ ∧ ¬ F.tree.Anc u₂ u₁ ∧
      S = {x | F.tree.Anc u₁ x ∨ F.tree.Anc u₂ x}) ∨
    (∃ r ∈ F.removed, ∃ u₂, F.Crosses r u₁ ∧ F.Crosses r u₂ ∧ F.tree.Anc u₂ u₁ ∧ u₂ ≠ u₁ ∧
      Sᶜ = {x | F.tree.Anc u₂ x ∧ ¬ F.tree.Anc u₁ x}) := by
  set τ := F.tree
  by_cases hβ : ∃ r ∈ F.removed, ∃ e₁ e₂, r = s(e₁, e₂) ∧ τ.Anc u₁ e₁ ∧ ¬ τ.Anc u₁ e₂ ∧ e₁ ∈ S ∧ e₂ ∈ S
  swap
  · -- no edge of `R` crossing the edge from `u₁` to its parent lies in `S`
    left
    refine Set.Subset.antisymm ?_ hmono
    refine hS.subset h₁ (τ.anc_refl u₁) fun x y hx hy hxy hxu => ?_
    by_contra hyu
    rcases F.adj_out hu₁ hxy hxu hyu with ⟨-, rfl⟩ | ⟨hr, -⟩
    · exact hp₁ hy
    · exact hβ ⟨_, hr, x, y, rfl, hxu, hyu, hx, hy⟩
  obtain ⟨r, hr, e₁, e₂, rfl, ha, hb, he₁, he₂⟩ := hβ
  have hc₁ : F.Crosses s(e₁, e₂) u₁ := ⟨hu₁, e₁, e₂, rfl, ha, hb⟩
  -- an edge of `R` crossing the edge from `u₁` or from a vertex crossed by `r` is `r`
  have hr_eq : ∀ {x y u}, F.Crosses s(e₁, e₂) u → s(x, y) ∈ F.removed → F.Crosses s(x, y) u →
      (x = e₁ ∧ y = e₂) ∨ (x = e₂ ∧ y = e₁) := fun hu hxy hxyu =>
    Sym2.eq_iff.1 (eq_of_crosses hU hr hxy hu hxyu)
  obtain ⟨t, ht₁, ht₂, htmax⟩ := τ.exists_lca e₁ e₂
  have htu₁ : τ.Anc t u₁ := by
    rcases ha.total ht₁ with h | h
    · exact absurd (h.trans ht₂) hb
    · exact h
  have htne : t ≠ u₁ := by
    rintro rfl
    exact hb ht₂
  -- below `t`, a vertex above `e₂` is not above `e₁`, and conversely
  have hbranch : ∀ {y e e'}, τ.Anc t e → τ.Anc t e' → (∀ z, τ.Anc z e → τ.Anc z e' → τ.Anc z t) →
      τ.Anc y e → τ.Anc t y → y ≠ t → ¬ τ.Anc y e' := by
    intro y e e' _ _ hmax hy hty hne hy'
    exact hne ((hmax y hy hy').antisymm hty)
  have htmax' : ∀ z, τ.Anc z e₂ → τ.Anc z e₁ → τ.Anc z t := fun z h h' => htmax z h' h
  by_cases hβ₁ : ∃ z, z ∉ S ∧ τ.Anc z e₂ ∧ τ.Anc t z
  · -- `S` is the union of the subtrees below `u₁` and `u₂`
    obtain ⟨z, hz, hze, htz⟩ := hβ₁
    obtain ⟨u₂, hu₂S, hp₂, hu₂, hu₂e, hzu₂, hu₂z⟩ := τ.exists_exit S he₂ hz hze
    have htu₂ : τ.Anc t u₂ := htz.trans hzu₂
    have hu₂t : u₂ ≠ t := by
      rintro rfl
      exact hu₂z (hzu₂.antisymm htz).symm
    have hu₂e₁ : ¬ τ.Anc u₂ e₁ := hbranch ht₂ ht₁ htmax' hu₂e htu₂ hu₂t
    have hc₂ : F.Crosses s(e₁, e₂) u₂ := ⟨hu₂, e₂, e₁, Sym2.eq_swap, hu₂e, hu₂e₁⟩
    have h12 : ¬ τ.Anc u₁ u₂ := fun h => hb (h.trans hu₂e)
    have h21 : ¬ τ.Anc u₂ u₁ := fun h => hu₂e₁ (h.trans ha)
    refine Or.inr (Or.inl ⟨_, hr, u₂, hc₁, hc₂, h12, h21, ?_⟩)
    set U : Set V := {x | τ.Anc u₁ x ∨ τ.Anc u₂ x}
    have hleave : ∀ x y, F.graph.Adj x y → x ∈ U → y ∉ U →
        (x = u₁ ∧ y = τ.parent u₁) ∨ (x = u₂ ∧ y = τ.parent u₂) := by
      intro x y hxy hx hy
      simp only [U, Set.mem_ofPred_eq, not_or] at hx hy
      rcases hx with hx | hx
      · rcases F.adj_out hu₁ hxy hx hy.1 with h | ⟨hxr, hxc⟩
        · exact Or.inl h
        · rcases hr_eq hc₁ hxr hxc with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact absurd hu₂e hy.2
          · exact absurd ha hy.1
      · rcases F.adj_out hu₂ hxy hx hy.2 with h | ⟨hxr, hxc⟩
        · exact Or.inr h
        · rcases hr_eq hc₂ hxr hxc with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact absurd hu₂e hy.2
          · exact absurd ha hy.1
    have hSU : S ⊆ U := hS.subset h₁ (Or.inl (τ.anc_refl u₁)) fun x y _ hy hxy hx => by
      by_contra hyU
      rcases hleave x y hxy hx hyU with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hp₁ hy
      · exact hp₂ hy
    have hpU : τ.parent u₁ ∉ U := by
      simp only [U, Set.mem_ofPred_eq, not_or]
      exact ⟨τ.not_anc_parent_self hu₁, fun h => h21 h.of_parent⟩
    have hSU' : Sᶜ ⊆ Uᶜ := hS'.subset hp₁ hpU fun x y hx hy hxy hxU => by
      by_contra hyU
      rw [Set.notMem_compl_iff] at hyU
      rcases hleave y x hxy.symm hyU hxU with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hy h₁
      · exact hy hu₂S
    ext x
    refine ⟨fun h => hSU h, fun h => ?_⟩
    by_contra hx
    exact hSU' hx h
  · -- the complement of `S` is the subtree below `u₂` without the subtree below `u₁`
    have htS : t ∈ S := by
      by_contra h
      exact hβ₁ ⟨t, h, ht₂, τ.anc_refl t⟩
    have htp : τ.Anc t (τ.parent u₁) := htu₁.parent_of_ne htne.symm
    obtain ⟨u₂, hu₂S, hp₂, hu₂, hu₂p, htu₂, hu₂t⟩ :=
      τ.exists_exit Sᶜ (w := τ.parent u₁) (z := t) hp₁ (by simpa using htS) htp
    have hu₂u₁ : τ.Anc u₂ u₁ := hu₂p.of_parent
    have hu₂e₁ : τ.Anc u₂ e₁ := hu₂u₁.trans ha
    have hu₂e₂ : ¬ τ.Anc u₂ e₂ := hbranch ht₁ ht₂ htmax hu₂e₁ htu₂ hu₂t
    have hc₂ : F.Crosses s(e₁, e₂) u₂ := ⟨hu₂, e₁, e₂, rfl, hu₂e₁, hu₂e₂⟩
    have hne : u₂ ≠ u₁ := by
      rintro rfl
      exact hu₂S h₁
    refine Or.inr (Or.inr ⟨_, hr, u₂, hc₁, hc₂, hu₂u₁, hne, ?_⟩)
    set U : Set V := {x | τ.Anc u₂ x ∧ ¬ τ.Anc u₁ x}
    have hleave : ∀ x y, F.graph.Adj x y → x ∈ U → y ∉ U →
        (x = u₂ ∧ y = τ.parent u₂) ∨ (x = τ.parent u₁ ∧ y = u₁) := by
      intro x y hxy hx hy
      simp only [U, Set.mem_ofPred_eq, not_and, not_not] at hx hy
      by_cases hy₂ : τ.Anc u₂ y
      · have hy₁ := hy hy₂
        rcases F.adj_out hu₁ hxy.symm hy₁ hx.2 with ⟨rfl, rfl⟩ | ⟨hxr, hxc⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · rcases hr_eq hc₁ hxr hxc with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact absurd hx.1 hu₂e₂
          · exact absurd ha hx.2
      · rcases F.adj_out hu₂ hxy hx.1 hy₂ with h | ⟨hxr, hxc⟩
        · exact Or.inl h
        · rcases hr_eq hc₂ hxr hxc with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact absurd ha hx.2
          · exact absurd hx.1 hu₂e₂
    have hpU : τ.parent u₁ ∈ U := ⟨hu₂p, τ.not_anc_parent_self hu₁⟩
    have hSU : Sᶜ ⊆ U := hS'.subset hp₁ hpU fun x y _ hy hxy hx => by
      by_contra hyU
      rcases hleave x y hxy hx hyU with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hp₂ hy
      · exact hy h₁
    have hu₁U : u₁ ∉ U := fun h => h.2 (τ.anc_refl u₁)
    have hSU' : S ⊆ Uᶜ := hS.subset h₁ hu₁U fun x y hx hy hxy hxU => by
      by_contra hyU
      rw [Set.notMem_compl_iff] at hyU
      rcases hleave y x hxy.symm hyU hxU with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hu₂S hy
      · exact hp₁ hy
    ext x
    refine ⟨fun h => hSU h, fun h hx => ?_⟩
    exact hSU' hx h


/-! ### The order of the traversal -/

section Order

variable [Fintype V]

variable (F) in
/-- The rank of a vertex `c` among the children of its parent, in the traversal: an edge `r` of `R` crossing the edge
from `c` to its parent puts `c` on the cycle of `r`. Below the top of the cycle (the parent of `c` not crossed), the
child towards the first end of `r` has rank `0` and the other `1`; further down, the child on the cycle has the largest
rank on the side of the first end, and rank `0` on the side of the second end. The other children have distinct ranks in
between. -/
def rank (c : V) : ℕ :=
  if h : ∃ r ∈ F.removed, F.Crosses r c then
    if ∃ r ∈ F.removed, F.Crosses r (F.tree.parent c) then
      (if F.tree.Anc c (Quot.out h.choose).1 then Fintype.card V + 2 else 0)
    else (if F.tree.Anc c (Quot.out h.choose).1 then 0 else 1)
  else (Fintype.equivFin V c : ℕ) + 2

/-- The ranks are at most the rank of the child on the cycle on the side of the first end. -/
theorem rank_le (c : V) : F.rank c ≤ Fintype.card V + 2 := by
  unfold rank
  have := (Fintype.equivFin V c).isLt
  split_ifs <;> omega

omit [Fintype V] in
/-- The edge of `R` that the rank of a vertex reads is the one crossing the edge to its parent. -/
theorem choose_eq (hU : F.UniqueCrossing) {r : Sym2 V} (hr : r ∈ F.removed) {c : V} (hc : F.Crosses r c)
    (h : ∃ r ∈ F.removed, F.Crosses r c) : h.choose = r :=
  eq_of_crosses hU hr h.choose_spec.1 hc h.choose_spec.2

/-- The rank of a vertex on a cycle. -/
theorem rank_of_crosses (hU : F.UniqueCrossing) {r : Sym2 V} (hr : r ∈ F.removed) {c : V}
    (hc : F.Crosses r c) :
    F.rank c = if ∃ r ∈ F.removed, F.Crosses r (F.tree.parent c) then
      (if F.tree.Anc c (Quot.out r).1 then Fintype.card V + 2 else 0)
      else (if F.tree.Anc c (Quot.out r).1 then 0 else 1) := by
  have h : ∃ r ∈ F.removed, F.Crosses r c := ⟨r, hr, hc⟩
  unfold rank
  rw [dite_eq_left h, choose_eq hU hr hc h]

/-- The rank of a vertex on no cycle. -/
theorem rank_of_not_crosses {c : V} (h : ¬ ∃ r ∈ F.removed, F.Crosses r c) :
    F.rank c = (Fintype.equivFin V c : ℕ) + 2 := by
  unfold rank
  rw [dite_eq_right h]

/-- The rank of a vertex on a cycle below its top. -/
theorem rank_branch (hU : F.UniqueCrossing) {r : Sym2 V} (hr : r ∈ F.removed) {c : V} (hc : F.Crosses r c)
    (hp : F.Crosses r (F.tree.parent c)) :
    F.rank c = if F.tree.Anc c (Quot.out r).1 then Fintype.card V + 2 else 0 := by
  rw [rank_of_crosses hU hr hc, ite_eq_left ⟨r, hr, hp⟩]

/-- The rank of a child of the top of a cycle. -/
theorem rank_top (hU : F.UniqueCrossing) {r : Sym2 V} (hr : r ∈ F.removed) {c : V} (hc : F.Crosses r c)
    (hp : ¬ ∃ r ∈ F.removed, F.Crosses r (F.tree.parent c)) :
    F.rank c = if F.tree.Anc c (Quot.out r).1 then 0 else 1 := by
  rw [rank_of_crosses hU hr hc, ite_eq_right hp]

omit [Fintype V] in
/-- An edge is the pair of its chosen first and second ends. -/
theorem out_eq (r : Sym2 V) : r = s((Quot.out r).1, (Quot.out r).2) := (Quot.out_eq r).symm

/-- Two children of a vertex have distinct ranks. -/
theorem rank_injective (hU : F.UniqueCrossing) {c c' : V} (hc : c ≠ F.tree.root) (hc' : c' ≠ F.tree.root)
    (hp : F.tree.parent c = F.tree.parent c') (h : F.rank c = F.rank c') : c = c' := by
  by_contra hne
  have hdisj : ∀ w, F.tree.Anc c w → F.tree.Anc c' w → False := fun w hw hw' =>
    hne (F.tree.eq_of_parent_eq_of_anc hc hc' hp hw hw')
  have hidx : (Fintype.equivFin V c : ℕ) ≠ Fintype.equivFin V c' := fun h =>
    hne ((Fintype.equivFin V).injective (Fin.ext h))
  have hlt := (Fintype.equivFin V c).isLt
  have hlt' := (Fintype.equivFin V c').isLt
  by_cases h₁ : ∃ r ∈ F.removed, F.Crosses r c <;> by_cases h₂ : ∃ r ∈ F.removed, F.Crosses r c'
  · obtain ⟨r, hr, hcr⟩ := h₁
    obtain ⟨r', hr', hcr'⟩ := h₂
    obtain rfl : r = r' := hU r hr r' hr' c c' hcr hcr' (Or.inr (Or.inr (Or.inr hp)))
    have e₁ := ((F.crosses_symm_iff (out_eq r)).1 hcr).2
    have e₂ := ((F.crosses_symm_iff (out_eq r)).1 hcr').2
    have hx : F.tree.Anc c (Quot.out r).1 ↔ ¬ F.tree.Anc c' (Quot.out r).1 := by
      constructor
      · exact fun ha ha' => hdisj _ ha ha'
      · intro ha'
        by_contra ha
        exact hdisj _ (by tauto) (by tauto)
    rw [rank_of_crosses hU hr hcr, rank_of_crosses hU hr hcr', hp] at h
    split_ifs at h <;> tauto
  · rw [rank_of_crosses hU h₁.choose_spec.1 h₁.choose_spec.2, rank_of_not_crosses h₂] at h
    split_ifs at h <;> omega
  · rw [rank_of_crosses hU h₂.choose_spec.1 h₂.choose_spec.2, rank_of_not_crosses h₁] at h
    split_ifs at h <;> omega
  · rw [rank_of_not_crosses h₁, rank_of_not_crosses h₂] at h
    omega

variable (F) in
/-- The ranks met on the way down from the root to a vertex, in `k` steps. -/
def keyAux : ℕ → V → List ℕ
  | 0, _ => []
  | k + 1, w => keyAux k (F.tree.parent w) ++ [F.rank w]

variable (F) in
/-- The ranks met on the way down from the root to a vertex: the traversal visits the vertices in the lexicographic
order of these lists. -/
def key (w : V) : List ℕ := F.keyAux (F.tree.depth w) w

/-- The list of the root is empty. -/
theorem key_root : F.key F.tree.root = [] := by
  simp [key, F.tree.depth_root, keyAux]

/-- The list of a vertex extends that of its parent by its rank. -/
theorem key_of_ne_root {w : V} (hw : w ≠ F.tree.root) :
    F.key w = F.key (F.tree.parent w) ++ [F.rank w] := by
  unfold key
  rw [← F.tree.depth_parent w hw]
  rfl

/-- The list of a vertex has the length of its depth. -/
theorem length_key (w : V) : (F.key w).length = F.tree.depth w := by
  suffices h : ∀ k w, (F.keyAux k w).length = k from h _ w
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih => intro w; simp [keyAux, ih]

/-- The entries of the lists are at most the largest rank. -/
theorem key_le (w : V) : ∀ a ∈ F.key w, a ≤ Fintype.card V + 2 := by
  suffices h : ∀ k w, ∀ a ∈ F.keyAux k w, a ≤ Fintype.card V + 2 from h _ w
  intro k
  induction k with
  | zero => intro w a ha; simp [keyAux] at ha
  | succ k ih =>
    intro w a ha
    simp only [keyAux, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih _ a ha
    · exact F.rank_le w

/-- The list of an ancestor is a prefix. -/
theorem key_prefix_of_anc {v w : V} (h : F.tree.Anc v w) : F.key v <+: F.key w := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing w with
  | zero => subst hk; exact List.prefix_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    by_cases hw : w = F.tree.root
    · subst hw
      rw [F.tree.parent_root] at hk
      exact ih hk
    · rw [F.key_of_ne_root hw]
      exact (ih hk).trans (List.prefix_append _ _)

/-- A vertex whose list is a prefix of that of `w` is an ancestor of `w`: the ranks of the children of a vertex are
distinct. -/
theorem anc_of_key_prefix (hU : F.UniqueCrossing) {v w : V} (h : F.key v <+: F.key w) : F.tree.Anc v w := by
  induction hd : F.tree.depth w generalizing v w with
  | zero =>
    have hw := F.tree.eq_root_of_depth_eq_zero hd
    subst hw
    rw [F.key_root, List.prefix_nil] at h
    have hv := F.length_key v
    rw [h, List.length_nil] at hv
    rw [F.tree.eq_root_of_depth_eq_zero hv.symm]
    exact F.tree.anc_refl _
  | succ n ih =>
    have hw : w ≠ F.tree.root := fun hw => by rw [hw, F.tree.depth_root] at hd; omega
    have hpd : F.tree.depth (F.tree.parent w) = n := by
      have := F.tree.depth_parent w hw
      omega
    rw [F.key_of_ne_root hw] at h
    by_cases hl : (F.key v).length ≤ n
    · have hp : F.key v <+: F.key (F.tree.parent w) :=
        List.prefix_of_prefix_length_le h (List.prefix_append _ _) (by simp only [F.length_key] at hl ⊢; omega)
      exact (ih hp hpd).of_parent
    · have hlen := h.length_le
      simp only [List.length_append, List.length_singleton, F.length_key, hpd] at hlen
      rw [F.length_key] at hl
      have hv : v ≠ F.tree.root := fun hv => by rw [hv, F.tree.depth_root] at hl; omega
      have heq := h.eq_of_length (by simp [F.length_key, hpd]; omega)
      rw [F.key_of_ne_root hv] at heq
      have hvd : F.tree.depth (F.tree.parent v) = n := by
        have := F.tree.depth_parent v hv
        omega
      obtain ⟨h1, h2⟩ := List.append_inj heq (by rw [F.length_key, F.length_key, hpd, hvd])
      have hpv : F.tree.parent v = F.tree.parent w :=
        (ih (h1 ▸ List.prefix_refl _) hpd).eq_of_depth_eq (by rw [hvd, hpd])
      have := F.rank_injective hU hv hw hpv (List.singleton_inj.1 h2)
      subst this
      exact F.tree.anc_refl _

/-- With the same rank `c` at each step from `v` down to `w`, the list of `w` extends that of `v` by copies of `c`. -/
theorem key_replicate {v w : V} (h : F.tree.Anc v w) {c : ℕ}
    (hc : ∀ x, F.tree.Anc v x → F.tree.Anc x w → x ≠ v → F.rank x = c) :
    F.key w = F.key v ++ List.replicate (F.tree.depth w - F.tree.depth v) c := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing w with
  | zero => subst hk; simp
  | succ k ih =>
    by_cases hwv : w = v
    · subst hwv; simp
    have hw : w ≠ F.tree.root := by
      rintro rfl
      rw [F.tree.iterate_root] at hk
      exact hwv hk
    rw [Function.iterate_succ_apply] at hk
    have hvp : F.tree.Anc v (F.tree.parent w) := ⟨k, hk⟩
    have ih' := ih (fun x h1 h2 h3 => hc x h1 (h2.trans (F.tree.anc_parent w)) h3) hk
    rw [F.key_of_ne_root hw, ih', hc w (hvp.of_parent) (F.tree.anc_refl w) hwv]
    have h1 := F.tree.depth_parent w hw
    have h2 := hvp.depth_le
    rw [List.append_assoc, ← List.replicate_succ']
    congr 2
    omega

omit [Fintype V] in
/-- Between two vertices crossed by `r`, one below the other, every vertex is crossed by `r`, with the same end of `r`
below it. -/
theorem crosses_between {r : Sym2 V} {v w x : V} (hv : F.Crosses r v) (hw : F.Crosses r w)
    (hvx : F.tree.Anc v x) (hxw : F.tree.Anc x w) :
    F.Crosses r x ∧ (F.tree.Anc x (Quot.out r).1 ↔ F.tree.Anc w (Quot.out r).1) := by
  rw [F.crosses_symm_iff (out_eq r)] at hv hw ⊢
  have hx : x ≠ F.tree.root := fun hx => hv.1 (F.tree.eq_root_of_anc_root (hx ▸ hvx))
  by_cases ha : F.tree.Anc w (Quot.out r).1
  · have h1 : F.tree.Anc x (Quot.out r).1 := hxw.trans ha
    have h2 : ¬ F.tree.Anc x (Quot.out r).2 := fun h => (hv.2.1 (hvx.trans h1)) (hvx.trans h)
    exact ⟨⟨hx, by tauto⟩, by tauto⟩
  · have hb : F.tree.Anc w (Quot.out r).2 := by tauto
    have h1 : F.tree.Anc x (Quot.out r).2 := hxw.trans hb
    have h2 : ¬ F.tree.Anc x (Quot.out r).1 := fun h => (hv.2.1 (hvx.trans h)) (hvx.trans h1)
    exact ⟨⟨hx, by tauto⟩, by tauto⟩

/-- Down a cycle, the list of a vertex extends that of an ancestor on the cycle by copies of the largest rank, on the
side of the first end of the edge of the cycle, or by copies of `0`, on the side of the second end. -/
theorem key_branch (hU : F.UniqueCrossing) {r : Sym2 V} (hr : r ∈ F.removed) {v w : V} (hv : F.Crosses r v)
    (hw : F.Crosses r w) (hvw : F.tree.Anc v w) :
    F.key w = F.key v ++ List.replicate (F.tree.depth w - F.tree.depth v)
      (if F.tree.Anc w (Quot.out r).1 then Fintype.card V + 2 else 0) := by
  refine F.key_replicate hvw fun x hvx hxw hxv => ?_
  have hx := F.crosses_between hv hw hvx hxw
  have hp := F.crosses_between hv hw (hvx.parent_of_ne hxv) ((F.tree.anc_parent x).trans hxw)
  rw [F.rank_branch hU hr hx.1 hp.1]
  by_cases ha : F.tree.Anc w (Quot.out r).1 <;> simp [ha, hx.2]

/-- A vertex with no child: the vertices whose lists its list is a prefix of are itself. -/
theorem eq_of_key_prefix_of_leaf (hU : F.UniqueCrossing) {ℓ v : V}
    (hℓ : ∀ c, c ≠ F.tree.root → F.tree.parent c ≠ ℓ) (h : F.key ℓ <+: F.key v) : v = ℓ := by
  have ha := F.anc_of_key_prefix hU h
  by_contra hne
  obtain ⟨c, hc, hcp, -⟩ := F.tree.exists_child_of_anc ha hne
  exact hℓ c hc hcp

/-! ### The three kinds of connected bipartitions are intervals -/

section Convex

variable {X : Type*} (L : X → V)

/-- The taxa at the vertices of `P` form an interval of the order of the lists. -/
def KeyConvex (P : Set V) : Prop :=
  ∀ x y z, L x ∈ P → L z ∈ P → F.key (L x) < F.key (L y) → F.key (L y) < F.key (L z) → L y ∈ P

variable {L}

/-- The taxa below a vertex are consecutive. -/
theorem keyConvex_sub (hU : F.UniqueCrossing) {P : Set V} {u : V} (hP : ∀ w, w ∈ P ↔ F.tree.Anc u w) :
    F.KeyConvex L P := by
  intro x y z hx hz hxy hyz
  rw [hP] at hx hz ⊢
  exact F.anc_of_key_prefix hU (prefix_of_lt_of_lt (F.key_prefix_of_anc hx) (F.key_prefix_of_anc hz) hxy hyz)

/-- The taxa below a vertex `u₂` of a cycle and not below a vertex `u₁` of the same cycle below `u₂` are consecutive:
the subtree below `u₁` comes last or first among those below `u₂`. -/
theorem keyConvex_diff (hU : F.UniqueCrossing) (hleaf : ∀ x, L x ≠ F.tree.root →
      ∀ c, c ≠ F.tree.root → F.tree.parent c ≠ L x)
    {P : Set V} (hroot : F.tree.root ∉ P) {r : Sym2 V} (hr : r ∈ F.removed) {u₁ u₂ : V}
    (hc₁ : F.Crosses r u₁) (hc₂ : F.Crosses r u₂) (h21 : F.tree.Anc u₂ u₁)
    (hP : ∀ w, w ∈ P ↔ F.tree.Anc u₂ w ∧ ¬ F.tree.Anc u₁ w) : F.KeyConvex L P := by
  intro x y z hx hz hxy hyz
  have hxr : L x ≠ F.tree.root := fun h => hroot (h ▸ hx)
  have hzr : L z ≠ F.tree.root := fun h => hroot (h ▸ hz)
  rw [hP] at hx hz ⊢
  have hy₂ : F.tree.Anc u₂ (L y) := F.anc_of_key_prefix hU
    (prefix_of_lt_of_lt (F.key_prefix_of_anc hx.1) (F.key_prefix_of_anc hz.1) hxy hyz)
  refine ⟨hy₂, fun hy₁ => ?_⟩
  have hk := F.key_branch hU hr hc₂ hc₁ h21
  have hpy := F.key_prefix_of_anc hy₁
  by_cases ha : F.tree.Anc u₁ (Quot.out r).1
  · rw [ite_eq_left ha] at hk
    rw [hk] at hpy
    have := lt_of_prefix_replicate_max (F.key_prefix_of_anc hz.1)
      (fun h => hz.2 (F.anc_of_key_prefix hU (hk ▸ h)))
      (fun h => hz.2 ((F.eq_of_key_prefix_of_leaf hU (hleaf z hzr) (hk ▸ h)) ▸ F.tree.anc_refl _))
      hpy (F.key_le _)
    exact lt_asymm this hyz
  · rw [ite_eq_right ha] at hk
    rw [hk] at hpy
    have := lt_of_prefix_replicate_zero (F.key_prefix_of_anc hx.1)
      (fun h => hx.2 (F.anc_of_key_prefix hU (hk ▸ h)))
      (fun h => hx.2 ((F.eq_of_key_prefix_of_leaf hU (hleaf x hxr) (hk ▸ h)) ▸ F.tree.anc_refl _))
      hpy
    exact lt_asymm this hxy

/-- The taxa below two vertices on the two sides of a cycle are consecutive: the subtree below `u₁`, on the side of
the first end, comes last on its side, and the subtree below `u₂` first on the other side, which comes next. -/
theorem keyConvex_union_aux (hU : F.UniqueCrossing) (hleaf : ∀ x, L x ≠ F.tree.root →
      ∀ c, c ≠ F.tree.root → F.tree.parent c ≠ L x)
    {P : Set V} {r : Sym2 V} (hr : r ∈ F.removed) {u₁ u₂ : V}
    (hc₁ : F.Crosses r u₁) (hc₂ : F.Crosses r u₂) (h12 : ¬ F.tree.Anc u₁ u₂) (h21 : ¬ F.tree.Anc u₂ u₁)
    (ha : F.tree.Anc u₁ (Quot.out r).1)
    (hP : ∀ w, w ∈ P ↔ F.tree.Anc u₁ w ∨ F.tree.Anc u₂ w) : F.KeyConvex L P := by
  set a := (Quot.out r).1
  set b := (Quot.out r).2
  have e₁ := ((F.crosses_symm_iff (out_eq r)).1 hc₁).2
  have e₂ := ((F.crosses_symm_iff (out_eq r)).1 hc₂).2
  have hdisj : ∀ w, F.tree.Anc u₁ w → F.tree.Anc u₂ w → False := fun w h h' => by
    rcases h.total h' with h'' | h''
    · exact h12 h''
    · exact h21 h''
  have hb₁ : ¬ F.tree.Anc u₁ b := by tauto
  have ha₂ : ¬ F.tree.Anc u₂ a := fun h => hdisj a ha h
  have hb₂ : F.tree.Anc u₂ b := by tauto
  obtain ⟨t, htu₁, htu₂, htmax⟩ := F.tree.exists_lca u₁ u₂
  have ht₁ : u₁ ≠ t := by rintro rfl; exact h12 htu₂
  have ht₂ : u₂ ≠ t := by rintro rfl; exact h21 htu₁
  obtain ⟨c₁, hc₁r, hc₁p, hc₁u⟩ := F.tree.exists_child_of_anc htu₁ ht₁
  obtain ⟨c₂, hc₂r, hc₂p, hc₂u⟩ := F.tree.exists_child_of_anc htu₂ ht₂
  have hnc : ∀ c u u', F.tree.parent c = t → c ≠ F.tree.root → F.tree.Anc c u → (¬ F.tree.Anc u' u) →
      (F.tree.Anc t u') → (∀ z, F.tree.Anc z u → F.tree.Anc z u' → F.tree.Anc z t) →
      ∀ e, F.tree.Anc u' e → ¬ F.tree.Anc c e := by
    intro c u u' hcp hcr hcu hu'u htu' hmax e hu'e hce
    rcases hce.total hu'e with h | h
    · have := hmax c hcu h
      rw [← hcp] at this
      exact F.tree.not_anc_parent_self hcr this
    · exact hu'u (h.trans hcu)
  have hc₁b : ¬ F.tree.Anc c₁ b := hnc c₁ u₁ u₂ hc₁p hc₁r hc₁u h21 htu₂ htmax b hb₂
  have hc₂a : ¬ F.tree.Anc c₂ a := hnc c₂ u₂ u₁ hc₂p hc₂r hc₂u h12 htu₁ (fun z h h' => htmax z h' h) a ha
  have hcr₁ : F.Crosses r c₁ := (F.crosses_symm_iff (out_eq r)).2 ⟨hc₁r, by
    have : F.tree.Anc c₁ a := hc₁u.trans ha
    tauto⟩
  have hcr₂ : F.Crosses r c₂ := (F.crosses_symm_iff (out_eq r)).2 ⟨hc₂r, by
    have : F.tree.Anc c₂ b := hc₂u.trans hb₂
    tauto⟩
  have htop : ¬ ∃ r' ∈ F.removed, F.Crosses r' t := by
    rintro ⟨r', hr', hcr'⟩
    have := hU r' hr' r hr t c₁ hcr' hcr₁ (Or.inr (Or.inl hc₁p.symm))
    subst this
    exact F.not_crosses_of_anc (out_eq r') (htu₁.trans ha) (htu₂.trans hb₂) hcr'
  have hrk₁ : F.rank c₁ = 0 := by
    rw [F.rank_top hU hr hcr₁ (hc₁p ▸ htop), ite_eq_left (hc₁u.trans ha)]
  have hrk₂ : F.rank c₂ = 1 := by
    rw [F.rank_top hU hr hcr₂ (hc₂p ▸ htop), ite_eq_right hc₂a]
  have hk₁ : F.key u₁ = F.key t ++ 0 :: List.replicate (F.tree.depth u₁ - F.tree.depth c₁)
      (Fintype.card V + 2) := by
    rw [F.key_branch hU hr hcr₁ hc₁ hc₁u, ite_eq_left ha, F.key_of_ne_root hc₁r, hc₁p, hrk₁]
    simp
  have hk₂ : F.key u₂ = F.key t ++ 1 :: List.replicate (F.tree.depth u₂ - F.tree.depth c₂) 0 := by
    rw [F.key_branch hU hr hcr₂ hc₂ hc₂u, ite_eq_right ha₂, F.key_of_ne_root hc₂r, hc₂p, hrk₂]
    simp
  intro x y z hx hz hxy hyz
  rw [hP] at hx hz ⊢
  by_contra hy
  have hyr : L y ≠ F.tree.root := by
    intro h
    rw [h, F.key_root] at hxy
    exact List.not_lt_nil _ hxy
  have hpre := prefix_union_of_lt_of_lt (c := Fintype.card V + 2)
    (hk₁ ▸ hk₂ ▸ hx.imp F.key_prefix_of_anc F.key_prefix_of_anc)
    (hk₁ ▸ hk₂ ▸ hz.imp F.key_prefix_of_anc F.key_prefix_of_anc) hxy hyz
    (fun h => hy (Or.inl ((F.eq_of_key_prefix_of_leaf hU (hleaf y hyr) (hk₁ ▸ h)) ▸ F.tree.anc_refl _)))
    (fun h => hy (Or.inr ((F.eq_of_key_prefix_of_leaf hU (hleaf y hyr) (hk₂ ▸ h)) ▸ F.tree.anc_refl _)))
    (F.key_le _)
  exact hy (hpre.imp (fun h => F.anc_of_key_prefix hU (hk₁ ▸ h)) (fun h => F.anc_of_key_prefix hU (hk₂ ▸ h)))

/-- **The connected bipartitions are intervals**: if `P` and its complement are connected and the root is not in `P`,
the taxa at the vertices of `P` form an interval of the order of the lists. -/
theorem keyConvex_of_isConnSet (hU : F.UniqueCrossing) (hleaf : ∀ x, L x ≠ F.tree.root →
      ∀ c, c ≠ F.tree.root → F.tree.parent c ≠ L x)
    {P : Set V} (hP : IsConnSet F.graph P) (hP' : IsConnSet F.graph Pᶜ) (hroot : F.tree.root ∉ P) :
    F.KeyConvex L P := by
  intro x y z hx hz hxy hyz
  set τ := F.tree with hτ
  -- the deepest edge of the tree that the bipartition cuts
  let C : Finset V := Finset.univ.filter fun u => u ≠ τ.root ∧ (u ∈ P ↔ τ.parent u ∉ P)
  have hC : C.Nonempty := by
    obtain ⟨u, huP, hpu, hur, -⟩ := τ.exists_exit P hx hroot (τ.anc_root _)
    exact ⟨u, by simp [C, hur, huP, hpu]⟩
  obtain ⟨u₁, hu₁C, hmax⟩ := C.exists_max_image τ.depth hC
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁C
  obtain ⟨hu₁, hcr⟩ := hu₁C
  have hmono : ∀ w, τ.Anc u₁ w → (w ∈ P ↔ u₁ ∈ P) := by
    intro w ⟨k, hk⟩
    induction k generalizing w with
    | zero => subst hk; rfl
    | succ k ih =>
      by_cases hwu : w = u₁
      · subst hwu; rfl
      have h1 : τ.Anc u₁ w := ⟨k + 1, hk⟩
      rw [Function.iterate_succ_apply] at hk
      have hw : w ≠ τ.root := by
        rintro rfl
        exact hu₁ (τ.eq_root_of_anc_root h1)
      have hd : τ.depth u₁ < τ.depth w := by
        rcases h1.depth_le.lt_or_eq with h | h
        · exact h
        · exact absurd (h1.eq_of_depth_eq h).symm hwu
      have hnc : ¬ (w ∈ P ↔ τ.parent w ∉ P) := fun h => by
        have := hmax w (by simp [C, hw, h])
        omega
      have := ih (τ.parent w) hk
      tauto
  by_cases hu₁P : u₁ ∈ P
  · have hp₁ : τ.parent u₁ ∉ P := hcr.1 hu₁P
    rcases F.classify hU hP hP' hu₁ hu₁P hp₁ (fun w hw => (hmono w hw).2 hu₁P) with
      h | ⟨r, hr, u₂, hc₁, hc₂, h12, h21, h⟩ | ⟨r, hr, u₂, -, hc₂, -, -, h⟩
    · exact F.keyConvex_sub hU (fun w => by rw [h]; rfl) x y z hx hz hxy hyz
    · by_cases ha : τ.Anc u₁ (Quot.out r).1
      · exact F.keyConvex_union_aux hU hleaf hr hc₁ hc₂ h12 h21 ha (fun w => by rw [h]; rfl)
          x y z hx hz hxy hyz
      · have e₁ := ((F.crosses_symm_iff (out_eq r)).1 hc₁).2
        have e₂ := ((F.crosses_symm_iff (out_eq r)).1 hc₂).2
        have hb₁ : τ.Anc u₁ (Quot.out r).2 := by tauto
        have ha₂ : τ.Anc u₂ (Quot.out r).1 := by
          by_contra ha₂
          have hb₂ : τ.Anc u₂ (Quot.out r).2 := by tauto
          rcases hb₁.total hb₂ with h' | h'
          · exact h12 h'
          · exact h21 h'
        exact F.keyConvex_union_aux hU hleaf hr hc₂ hc₁ h21 h12 ha₂
          (fun w => by rw [h]; exact or_comm) x y z hx hz hxy hyz
    · exfalso
      have : τ.root ∈ Pᶜ := hroot
      rw [h] at this
      exact hc₂.1 (τ.eq_root_of_anc_root this.1)
  · have h₁ : u₁ ∈ Pᶜ := hu₁P
    have hp₁ : τ.parent u₁ ∉ Pᶜ := by
      rw [Set.notMem_compl_iff]
      tauto
    have hP'' : IsConnSet F.graph Pᶜᶜ := by rwa [compl_compl]
    rcases F.classify hU hP' hP'' hu₁ h₁ hp₁ (fun w hw => by
        have := hmono w hw
        exact fun h' => hu₁P (this.1 h')) with
      h | ⟨r, hr, u₂, -, hc₂, -, -, h⟩ | ⟨r, hr, u₂, hc₁, hc₂, h21, -, h⟩
    · exfalso
      have : τ.root ∈ Pᶜ := hroot
      rw [h] at this
      exact hu₁ (τ.eq_root_of_anc_root this)
    · exfalso
      have : τ.root ∈ Pᶜ := hroot
      rw [h] at this
      rcases this with h' | h'
      · exact hu₁ (τ.eq_root_of_anc_root h')
      · exact hc₂.1 (τ.eq_root_of_anc_root h')
    · rw [compl_compl] at h
      exact F.keyConvex_diff hU hleaf hroot hr hc₁ hc₂ h21 (fun w => by rw [h]; rfl) x y z hx hz hxy hyz

end Convex

/-- **An order of the taxa in which the connected bipartitions are intervals**: if no two cycles meet, and the taxa
other than at the root are at vertices with no child, there is an order of the taxa in which, for each bipartition of
the vertices into two connected sets, the taxa on one of the two sides are consecutive. -/
theorem exists_order (hU : F.UniqueCrossing) {X : Type*} [Fintype X] (L : X → V) (hL : Function.Injective L)
    (hleaf : ∀ x, L x ≠ F.tree.root → ∀ c, c ≠ F.tree.root → F.tree.parent c ≠ L x) :
    ∃ σ : Fin (Fintype.card X) ≃ X, ∀ P : Set V, IsConnSet F.graph P → IsConnSet F.graph Pᶜ →
      (∀ x y z, L x ∈ P → L z ∈ P → σ.symm x < σ.symm y → σ.symm y < σ.symm z → L y ∈ P) ∨
      (∀ x y z, L x ∉ P → L z ∉ P → σ.symm x < σ.symm y → σ.symm y < σ.symm z → L y ∉ P) := by
  set e := (Fintype.equivFin X).symm
  have hkey : Function.Injective F.key := fun a b h =>
    (F.anc_of_key_prefix hU (by rw [h])).antisymm (F.anc_of_key_prefix hU (by rw [h]))
  have hf : Function.Injective fun k => F.key (L (e k)) := hkey.comp (hL.comp e.injective)
  obtain ⟨π, hπ⟩ := Phylogenetics.exists_perm_strictMono hf
  refine ⟨π.trans e, fun P hP hP' => ?_⟩
  have hlt : ∀ x y, (π.trans e).symm x < (π.trans e).symm y ↔ F.key (L x) < F.key (L y) := by
    intro x y
    rw [← hπ.lt_iff_lt]
    simp
  by_cases hroot : F.tree.root ∈ P
  · right
    have h := F.keyConvex_of_isConnSet hU hleaf hP' (by rwa [compl_compl]) (by simpa using hroot)
    intro x y z hx hz hxy hyz
    exact h x y z hx hz ((hlt x y).1 hxy) ((hlt y z).1 hyz)
  · left
    have h := F.keyConvex_of_isConnSet hU hleaf hP hP' hroot
    intro x y z hx hz hxy hyz
    exact h x y z hx hz ((hlt x y).1 hxy) ((hlt y z).1 hyz)

end Order

end Frame

end External.Gambette2012
