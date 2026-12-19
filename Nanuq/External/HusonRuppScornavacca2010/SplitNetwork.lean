module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Phylogenetics.Tree.Defs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Huson, Rupp, Scornavacca 2010: split graphs and split networks

D. H. Huson, R. Rupp, C. Scornavacca, *Phylogenetic Networks: Concepts, Algorithms and Applications*, Cambridge
University Press, 2010, Sections 5.2, 5.3, 5.5 and 5.10. NANUQ cites the book for splits graphs ("Split networks
[HusonRuppScorn], also known as splits graphs", lines 1313-1322) and for the contraction of a split (line 1397). The
definitions are also those of Dress and Huson 2004, Sections 2 and 3, which NANUQ cites for the Circular Network
Algorithm.

* `IsSplit`, `Split` (Definition 5.2.1): "A split `S = A | B` is a bipartition of a set of taxa `X` into two non-empty
  subsets `A, B` with `A ∩ B = ∅` and `A ∪ B = X`", and "there is no ordering in a split and so `A | B` equals `B | A`":
  the unordered pair `{A, Aᶜ}` of its sides.
* `Split.Compatible` (Definition 5.3.1): "Two splits `S₁ = A₁ | B₁` and `S₂ = A₂ | B₂` on `X` are called compatible, if
  one of the following four possible intersections of their split parts is empty: `A₁ ∩ A₂`, `A₁ ∩ B₂`, `B₁ ∩ A₂` or
  `B₁ ∩ B₂`."
* `IsIsometricColoring` and `IsSplitGraph` (Definition 5.5.1): "A split graph consists of a finite, simple, connected,
  bipartite graph `G = (V, E)`, together with an edge coloring `σ : E → K` that is surjective and isometric", an
  isometric coloring being one for which, "for any two nodes, all shortest paths between them are properly colored and
  use exactly the same set of colors".
* `IsSplitNetwork` (Definition 5.5.3): a split graph coloured by a set of splits `𝒮`, with a labelling of the vertices
  by the taxa such that, for every split `A|B` of `𝒮`, "deletion of all edges of color `S` produces a graph consisting
  of precisely two connected components, one containing all nodes labeled with elements of `A` and the other containing
  all nodes labeled with elements of `B`".
* `theorem5_5_2` (Theorem 5.5.2; Dress-Huson 2004, Theorem 1): in a split graph, deleting the edges of one colour leaves
  exactly two connected components. The proof is the book's; its two parts are `not_reachable_of_adj` (deleting the
  colour of an edge separates its ends) and `reachable_or_reachable` (every vertex stays with one of them).
* `eq_of_adj_adj_color`, `color_ne_of_adj_adj`, `color_eq_of_square`, `contractRel_iff`: in a split graph a colour
  class is a matching, so the classes of the contraction of a colour are its edges and the other vertices; the opposite
  edges of a square with two edges of one colour have one colour. These are steps of the proof of
  `isSplitNetwork_contractSplit`.
* `contractSplit`, `isSplitNetwork_contractSplit` (Section 5.10): "For each edge `e = (v, w)` in `E_S` merge the source
  node `v` and the target node `w` and then delete `e`. We refer to this operation as the contraction of the split `S`.
  It follows from the definition of a split network that `N'` is a split network representing `𝒮 - {S}`." The book
  gives no further argument; the proof, given at the theorem, compares the separations by each colour before and after
  the contraction.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.HusonRuppScornavacca2010

variable {W X : Type*} [Fintype X] [DecidableEq X]

/-! ### Splits -/

/-- **Definition 5.2.1**, a split `A | B` of the taxa `X`, the unordered pair of its sides: a bipartition of `X` into
two non-empty subsets. It is the root library's `Phylogenetics.IsSplit`. -/
abbrev IsSplit (s : Finset (Finset X)) : Prop :=
  Phylogenetics.IsSplit s

/-- The splits of `X`: the root library's `Phylogenetics.Split`. -/
abbrev Split (X : Type*) [Fintype X] [DecidableEq X] := Phylogenetics.Split X

/-- The sides of a split are nonempty: a side has a taxon, and misses one. -/
theorem Split.exists_mem_notMem_of_mem {r : Split X} {A : Finset X} (hA : A ∈ r.val) :
    (∃ x, x ∈ A) ∧ ∃ y, y ∉ A := by
  obtain ⟨A₀, h1, h2, h3⟩ := r.property
  rw [h3, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h2
    exact ⟨⟨x, hx⟩, y, Finset.mem_compl.1 hy⟩
  · obtain ⟨x, hx⟩ := h2
    obtain ⟨y, hy⟩ := h1
    exact ⟨⟨x, hx⟩, y, by simpa using hy⟩

/-- **Definition 5.3.1**, compatible splits: one of the four intersections of their sides is empty. -/
def Split.Compatible (s t : Split X) : Prop := ∃ A ∈ s.val, ∃ B ∈ t.val, Disjoint A B

/-! ### Split graphs and split networks -/

/-- The colours used by a walk, in order. -/
def walkColors {K : Type*} {G : SimpleGraph W} (σ : Sym2 W → K) {u v : W} (p : G.Walk u v) : List K :=
  p.edges.map σ

/-- An isometric colouring of the edges: every shortest walk between two vertices is properly coloured (its colours are
distinct), and all shortest walks between them use the same set of colours. -/
def IsIsometricColoring {K : Type*} (G : SimpleGraph W) (σ : Sym2 W → K) : Prop :=
  ∀ u v (p q : G.Walk u v), p.length = G.dist u v → q.length = G.dist u v →
    (walkColors σ p).Nodup ∧ (walkColors σ p).toFinset = (walkColors σ q).toFinset

/-- **Definition 5.5.1**, a split graph with its colouring: a finite, simple, connected, bipartite graph, with an edge
colouring by `K` that is surjective and isometric. -/
structure IsSplitGraph [Finite W] {K : Type*} (G : SimpleGraph W) (σ : Sym2 W → K) : Prop where
  connected : G.Connected
  bipartite : G.IsBipartite
  surjective : ∀ k, ∃ e ∈ G.edgeSet, σ e = k
  isometric : IsIsometricColoring G σ

/-- **Definition 5.5.3**, a split network representing the set of splits `𝒮`: a split graph (Definition 5.5.1) whose
colours are the splits of `𝒮`, with a labelling `λ : X → V` such that deleting the edges of each colour `A|B` leaves the
vertices labelled by `A` in one component and those labelled by `B` in another. -/
structure IsSplitNetwork [Finite W] (G : SimpleGraph W) (σ : Sym2 W → Split X) (lab : X → W)
    (S : Set (Split X)) : Prop where
  connected : G.Connected
  bipartite : G.IsBipartite
  isometric : IsIsometricColoring G σ
  colors : ∀ e ∈ G.edgeSet, σ e ∈ S
  onto : ∀ s ∈ S, ∃ e ∈ G.edgeSet, σ e = s
  separates : ∀ s ∈ S, ∃ A ∈ s.val, ∀ x y,
    (G.deleteEdges {e | σ e = s}).Reachable (lab x) (lab y) ↔ (x ∈ A ↔ y ∈ A)

/-! ### Theorem 5.5.2 -/

section SplitGraph

variable {K : Type*} {G : SimpleGraph W} {σ : Sym2 W → K}

/-- The colours of a walk with an edge in front. -/
private lemma walkColors_cons {u v w : W} (h : G.Adj u v) (p : G.Walk v w) :
    walkColors σ (SimpleGraph.Walk.cons h p) = σ s(u, v) :: walkColors σ p := by
  simp [walkColors]

/-- The colours of a walk with an edge at its end. -/
private lemma walkColors_concat {u v w : W} (p : G.Walk u v) (h : G.Adj v w) :
    walkColors σ (p.concat h) = walkColors σ p ++ [σ s(v, w)] := by
  simp [walkColors, SimpleGraph.Walk.edges_concat]

/-- A walk has as many colours, counted with repetition, as edges. -/
private lemma length_walkColors {u v : W} (p : G.Walk u v) : (walkColors σ p).length = p.length := by
  simp [walkColors]

/-- Two shortest walks between the same vertices of a graph with an isometric colouring have the same colours. -/
private lemma mem_walkColors_iff (hiso : IsIsometricColoring G σ) {u v : W} {p q : G.Walk u v}
    (hp : p.length = G.dist u v) (hq : q.length = G.dist u v) (c : K) :
    c ∈ walkColors σ p ↔ c ∈ walkColors σ q := by
  rw [← List.mem_toFinset, (hiso u v p q hp hq).2, List.mem_toFinset]

/-- Two lists with the same elements have the same set of elements. -/
private lemma toFinset_eq_of_mem_iff {l l' : List K} (h : ∀ c, c ∈ l ↔ c ∈ l') : l.toFinset = l'.toFinset :=
  Finset.ext fun c => by rw [List.mem_toFinset, List.mem_toFinset, h]

/-- A walk that avoids the colour `c` is a walk of the graph without the edges of colour `c`. -/
private lemma reachable_deleteEdges_of_walk {x y : W} (P : G.Walk x y) {c : K}
    (hP : ∀ c' ∈ walkColors σ P, c' ≠ c) : (G.deleteEdges {e | σ e = c}).Reachable x y :=
  ⟨P.toDeleteEdges _ fun _ he => hP _ (List.mem_map_of_mem he)⟩

/-- A walk of the graph without the edges of colour `c` avoids the colour `c`. -/
private lemma ne_of_mem_walkColors_mapLe {x y : W} {c : K} (R : (G.deleteEdges {e | σ e = c}).Walk x y) :
    ∀ c' ∈ walkColors σ (R.mapLe (G.deleteEdges_le _)), c' ≠ c := by
  intro c' hc'
  simp only [walkColors, SimpleGraph.Walk.edges_mapLe_eq_edges, List.mem_map] at hc'
  obtain ⟨e, he, rfl⟩ := hc'
  have := R.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_deleteEdges] at this
  exact this.2

/-- In a bipartite graph, the two ends of an edge are at distances of different parities from any vertex: the closed
walk made of shortest walks to the two ends and the edge has even length. -/
private lemma dist_ne_of_adj (hbip : G.IsBipartite) {v w w' : W} (hr : G.Reachable v w) (h : G.Adj w w') :
    G.dist v w ≠ G.dist v w' := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hr.trans h.reachable).exists_walk_length_eq_dist
  have := SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hbip v
    (p.append (SimpleGraph.Walk.cons h q.reverse))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_reverse, hp, hq, Nat.even_iff] at this
  omega

/-- In a bipartite graph, the distances from a vertex to the two ends of an edge differ by one (equation (5.7)). -/
private lemma dist_adj_cases (hbip : G.IsBipartite) {v w w' : W} (hr : G.Reachable v w) (h : G.Adj w w') :
    G.dist v w' = G.dist v w + 1 ∨ G.dist v w = G.dist v w' + 1 := by
  have := dist_ne_of_adj hbip hr h
  rcases h.diff_dist_adj (u := v) with h' | h' | h' <;> omega

/-- The first claim of the proof of Theorem 5.5.2: "any path `P` from `v` to `w` uses all colors from `σ(v, w)`", the
colours of a shortest walk `Q` from `v` to `w`. By induction on `P`, removing its last edge `w'w`: if `P` is shortest,
it has the colours of `Q` by isometry; otherwise, as `G` is bipartite, either `d(v, w') = d(v, w) + 1`, and `Q`
followed by the edge `ww'` is a shortest walk to `w'` (equations (5.8), (5.9)), or `d(v, w) = d(v, w') + 1`, and a
shortest walk to `w'` followed by the edge `w'w` is a shortest walk to `w` (equations (5.10)-(5.12)). -/
private lemma colors_subset_of_shortest (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {v w : W}
    (P : G.Walk v w) :
    ∀ Q : G.Walk v w, Q.length = G.dist v w → ∀ c ∈ walkColors σ Q, c ∈ walkColors σ P := by
  induction P using SimpleGraph.Walk.concatRec with
  | Hnil =>
    intro Q hQ c hc
    rw [SimpleGraph.dist_self] at hQ
    rw [List.eq_nil_of_length_eq_zero ((length_walkColors (σ := σ) Q).trans hQ)] at hc
    exact absurd hc List.not_mem_nil
  | @Hconcat u v w p h ih =>
    intro Q hQ c hc
    by_cases hP : (p.concat h).length = G.dist u w
    · -- `P` is a shortest walk: it has the colours of `Q`
      exact (mem_walkColors_iff hiso hP hQ c).mpr hc
    · rw [walkColors_concat, List.mem_append]
      rcases dist_adj_cases hbip p.reachable h with hd | hd
      · -- `d(v, w) = d(v, w') + 1`: a shortest walk `R` to `w'` followed by `w'w` is a shortest walk to `w`
        obtain ⟨R, hR⟩ := p.reachable.exists_walk_length_eq_dist
        have hR' : (R.concat h).length = G.dist u w := by
          rw [SimpleGraph.Walk.length_concat, hR, hd]
        have hc' := (mem_walkColors_iff hiso hR' hQ c).mpr hc
        rw [walkColors_concat, List.mem_append] at hc'
        exact hc'.imp_left (ih R hR c)
      · -- `d(v, w') = d(v, w) + 1`: `Q` followed by `ww'` is a shortest walk to `w'`
        have hQ' : (Q.concat h.symm).length = G.dist u v := by
          rw [SimpleGraph.Walk.length_concat, hQ, hd]
        left
        exact ih (Q.concat h.symm) hQ' c (by rw [walkColors_concat]; exact List.mem_append_left _ hc)

/-- From the first claim of the proof of Theorem 5.5.2: the colours of a shortest walk from `x` to `y` separate `x`
from `y`, since a walk avoiding one of them would not use all colours of `σ(x, y)`. -/
private lemma not_reachable_of_mem (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {x y : W}
    (P : G.Walk x y) (hP : P.length = G.dist x y) {c : K} (hc : c ∈ walkColors σ P) :
    ¬ (G.deleteEdges {e | σ e = c}).Reachable x y := by
  rintro ⟨R⟩
  exact ne_of_mem_walkColors_mapLe R c
    (colors_subset_of_shortest hbip hiso (R.mapLe (G.deleteEdges_le _)) P hP c hc) rfl

/-- The first part of the proof of Theorem 5.5.2: deleting the edges of the colour of an edge `ab` separates `a` from
`b`, the edge being a shortest walk from `a` to `b`. -/
theorem not_reachable_of_adj (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {a b : W}
    (h : G.Adj a b) : ¬ (G.deleteEdges {e | σ e = σ s(a, b)}).Reachable a b :=
  not_reachable_of_mem hbip hiso (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
    (by simp [SimpleGraph.dist_eq_one_iff_adj.mpr h]) (by simp [walkColors])

/-- The second part of the proof of Theorem 5.5.2: after deleting the edges of the colour `c` of an edge `w'w`, every
vertex `v` is joined to `w'` or to `w`. With `P` a shortest walk from `v` to `w'`: (1) if `d(v, w) = d(v, w') + 1`,
`P` followed by `w'w` is a shortest walk, so `P` avoids `c` by isometry; (2) if `d(v, w') = d(v, w) + 1`, a shortest
walk from `v` to `w` followed by `ww'` is a shortest walk, so the former avoids `c`. -/
theorem reachable_or_reachable (hconn : G.Connected) (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ)
    {w' w : W} (h : G.Adj w' w) (v : W) :
    (G.deleteEdges {e | σ e = σ s(w', w)}).Reachable v w' ∨
      (G.deleteEdges {e | σ e = σ s(w', w)}).Reachable v w := by
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist v w'
  rcases dist_adj_cases hbip (hconn v w') h with hd | hd
  · left
    have hPe : (P.concat h).length = G.dist v w := by
      rw [SimpleGraph.Walk.length_concat, hP, hd]
    have hnd := (hiso v w (P.concat h) (P.concat h) hPe hPe).1
    rw [walkColors_concat, List.nodup_append] at hnd
    exact reachable_deleteEdges_of_walk P fun c hc => hnd.2.2 c hc _ (List.mem_singleton_self _)
  · right
    obtain ⟨Q, hQ⟩ := hconn.exists_walk_length_eq_dist v w
    have hQe : (Q.concat h.symm).length = G.dist v w' := by
      rw [SimpleGraph.Walk.length_concat, hQ, hd]
    have hnd := (hiso v w' (Q.concat h.symm) (Q.concat h.symm) hQe hQe).1
    rw [walkColors_concat, List.nodup_append, Sym2.eq_swap] at hnd
    exact reachable_deleteEdges_of_walk Q fun c hc => hnd.2.2 c hc _ (List.mem_singleton_self _)

end SplitGraph

/-- **Theorem 5.5.2** (Deletion of split produces two components; Dress-Huson 2004, Theorem 1): in a split graph,
deleting all edges of one colour leaves exactly two connected components.

The book's proof: every walk from `v` to `w` uses the colours `σ(v, w)` of the shortest walks from `v` to `w`, so the
two ends of an edge of colour `c` are separated; every vertex is joined to one end of such an edge by a shortest walk
that avoids `c`, by isometry. -/
theorem theorem5_5_2 [Fintype W] {K : Type*} {G : SimpleGraph W} {σ : Sym2 W → K} (hG : IsSplitGraph G σ) (k : K) :
    ∃ v w, ¬ (G.deleteEdges {e | σ e = k}).Reachable v w ∧
      ∀ u, (G.deleteEdges {e | σ e = k}).Reachable u v ∨ (G.deleteEdges {e | σ e = k}).Reachable u w := by
  obtain ⟨e, he, hek⟩ := hG.surjective k
  induction e using Sym2.ind with
  | h a b =>
    subst hek
    have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp he
    exact ⟨a, b, not_reachable_of_adj hG.bipartite hG.isometric hab,
      fun u => reachable_or_reachable hG.connected hG.bipartite hG.isometric hab u⟩

/-- The vertices joined by edges of colour `s` are identified by the contraction of `s`. -/
def contractRel (G : SimpleGraph W) (σ : Sym2 W → Split X) (s : Split X) : W → W → Prop :=
  Relation.EqvGen fun v w => G.Adj v w ∧ σ s(v, w) = s

/-- The setoid of the contraction of the split `s`. -/
def contractSetoid (G : SimpleGraph W) (σ : Sym2 W → Split X) (s : Split X) : Setoid W :=
  Relation.EqvGen.setoid fun v w => G.Adj v w ∧ σ s(v, w) = s

/-- **The contraction of the split `s`** (Section 5.10): the vertices are the classes of the ends of the edges of colour
`s`; two classes are adjacent when an edge of another colour joins them, and that edge gives the colour. The book's
"merge [...] and then delete `e`" can leave parallel edges between two classes, and Definition 5.5.1 asks for a simple
graph: parallel edges are identified here, the classes being adjacent once, and in a split network they have one colour
(`isSplitNetwork_contractSplit`). -/
def contractSplit (G : SimpleGraph W) (σ : Sym2 W → Split X) (lab : X → W) (s : Split X) :
    SimpleGraph (Quotient (contractSetoid G σ s)) × (Sym2 (Quotient (contractSetoid G σ s)) → Split X) ×
      (X → Quotient (contractSetoid G σ s)) :=
  (SimpleGraph.fromRel fun a b => ∃ v w, G.Adj v w ∧ σ s(v, w) ≠ s ∧ Quotient.mk _ v = a ∧ Quotient.mk _ w = b,
   fun e => if h : ∃ v w, G.Adj v w ∧ σ s(v, w) ≠ s ∧ Sym2.map (Quotient.mk (contractSetoid G σ s)) s(v, w) = e
     then σ s(h.choose, h.choose_spec.choose) else s,
   fun x => Quotient.mk _ (lab x))

/-! ### The contraction of a split -/

section Contraction

variable {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {s : Split X}

local notation "π" => Quotient.mk (contractSetoid G σ s)

/-- A bipartite graph has no triangle. -/
theorem not_adj_of_adj_adj {V : Type*} {H : SimpleGraph V} (hbip : H.IsBipartite) {a b c : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) : ¬ H.Adj a c := by
  intro hac
  have := SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hbip a
    (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hac.symm SimpleGraph.Walk.nil)))
  simp [Nat.even_iff] at this

/-- In a bipartite graph, two distinct vertices with a common neighbour are at distance two. -/
private lemma dist_eq_two {V : Type*} {H : SimpleGraph V} (hbip : H.IsBipartite) {a b c : V} (hab : H.Adj a b)
    (hbc : H.Adj b c) (hac : a ≠ c) : H.dist a c = 2 := by
  have h1 := (hab.reachable.trans hbc.reachable).one_lt_dist_of_ne_of_not_adj hac
    (not_adj_of_adj_adj hbip hab hbc)
  have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil))
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h2
  omega

/-- In a split graph, two edges of the same colour have no common end: otherwise they would form a shortest walk of
length two that is not properly coloured. -/
theorem eq_of_adj_adj_color {K : Type*} {σ : Sym2 W → K} (hbip : G.IsBipartite)
    (hiso : IsIsometricColoring G σ) {a b c : W} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcol : σ s(a, b) = σ s(b, c)) : a = c := by
  by_contra hac
  have hd := dist_eq_two hbip hab hbc hac
  have := (hiso a c (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil))
    (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil)) (by simp [hd])
    (by simp [hd])).1
  simp [walkColors, hcol] at this

/-- **A colour class is a matching**: in a split graph, two edges at a vertex have different colours
(`eq_of_adj_adj_color`). -/
theorem color_ne_of_adj_adj {K : Type*} {κ : Sym2 W → K} (hbip : G.IsBipartite) (hiso : IsIsometricColoring G κ)
    {u v w : W} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) : κ s(u, v) ≠ κ s(u, w) := fun h =>
  hvw (eq_of_adj_adj_color hbip hiso huv.symm huw (by rwa [Sym2.eq_swap]))

/-- **Opposite edges of a square** `a-b-b'-a'` whose edges `aa'` and `bb'` have one colour, different from that of
`ab`, have equal colours: the two walks from `a` to `b'` are shortest and use the same colours. -/
theorem color_eq_of_square {K : Type*} {κ : Sym2 W → K} (hbip : G.IsBipartite) (hiso : IsIsometricColoring G κ)
    {a b a' b' : W} (hab : G.Adj a b) (haa : G.Adj a a') (hbb : G.Adj b b') (hab' : G.Adj a' b')
    (hne : κ s(a, b) ≠ κ s(a, a')) (hcol : κ s(a, a') = κ s(b, b')) : κ s(a, b) = κ s(a', b') := by
  have hab'ne : a ≠ b' := by
    rintro rfl
    rw [hcol, Sym2.eq_swap] at hne
    exact hne rfl
  have hd := dist_eq_two hbip hab hbb hab'ne
  have hmem := (mem_walkColors_iff hiso
    (p := SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbb SimpleGraph.Walk.nil))
    (q := SimpleGraph.Walk.cons haa (SimpleGraph.Walk.cons hab' SimpleGraph.Walk.nil)) (by simp [hd])
    (by simp [hd]) (κ s(a, b))).mp (by simp [walkColors])
  simp only [walkColors, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  exact hmem.resolve_left hne

/-- The classes of the contraction of `s`: two vertices are identified exactly when they are equal or joined by an edge
of colour `s`, the edges of colour `s` having no common end. -/
private lemma mk_eq_iff (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {v w : W} :
    π v = π w ↔ v = w ∨ (G.Adj v w ∧ σ s(v, w) = s) := by
  rw [Quotient.eq]
  change Relation.EqvGen _ v w ↔ _
  constructor
  · intro h
    induction h with
    | rel a b h => exact Or.inr h
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨h, hc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h.symm, by rw [Sym2.eq_swap]; exact hc⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, hc1⟩
      · exact ih2
      rcases ih2 with rfl | ⟨h2, hc2⟩
      · exact Or.inr ⟨h1, hc1⟩
      exact Or.inl (eq_of_adj_adj_color hbip hiso h1 h2 (hc1.trans hc2.symm))
  · rintro (rfl | h)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h

/-- **The classes of the contraction of `s`**: two vertices are identified exactly when they are equal or joined by an
edge of colour `s`, the colour class of `s` being a matching. -/
theorem contractRel_iff (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {u w : W} :
    contractRel G σ s u w ↔ u = w ∨ (G.Adj u w ∧ σ s(u, w) = s) :=
  (Quotient.eq (r := contractSetoid G σ s)).symm.trans (mk_eq_iff hbip hiso)

/-- Two edges of colours other than `s` whose ends are identified by the contraction of `s` have the same colour: in a
square `v w w' v'` whose edges `vv'` and `ww'` have colour `s`, the walks `v w w'` and `v v' w'` are shortest, so their
colour sets `{σ(vw), s}` and `{s, σ(v'w')}` are equal. -/
private lemma color_eq_of_mk_eq (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {v w v' w' : W}
    (h : G.Adj v w) (hs : σ s(v, w) ≠ s) (h' : G.Adj v' w') (hv : π v = π v') (hw : π w = π w') :
    σ s(v, w) = σ s(v', w') := by
  rw [mk_eq_iff hbip hiso] at hv hw
  rcases hv with rfl | ⟨hvv, hcv⟩ <;> rcases hw with rfl | ⟨hww, hcw⟩
  · rfl
  · exact absurd h' (not_adj_of_adj_adj hbip h hww)
  · exact absurd h'.symm (not_adj_of_adj_adj hbip h.symm hvv)
  · have hvw' : v ≠ w' := by
      rintro rfl
      exact hs (by rw [Sym2.eq_swap]; exact hcw)
    have hd := dist_eq_two hbip h hww hvw'
    have hmem := (mem_walkColors_iff hiso
      (p := SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons hww SimpleGraph.Walk.nil))
      (q := SimpleGraph.Walk.cons hvv (SimpleGraph.Walk.cons h' SimpleGraph.Walk.nil)) (by simp [hd])
      (by simp [hd]) (σ s(v, w))).mp (by simp [walkColors])
    simp only [walkColors, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hcv] at hmem
    exact hmem.resolve_left hs

/-- The colour of an edge of the contraction is the colour of any edge of another colour than `s` that it comes
from. -/
private lemma contract_color (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {v w : W} (h : G.Adj v w)
    (hs : σ s(v, w) ≠ s) : (contractSplit G σ lab s).2.1 s(π v, π w) = σ s(v, w) := by
  have hex : ∃ v' w', G.Adj v' w' ∧ σ s(v', w') ≠ s ∧ Sym2.map π s(v', w') = s(π v, π w) :=
    ⟨v, w, h, hs, rfl⟩
  change (if h : ∃ v' w', G.Adj v' w' ∧ σ s(v', w') ≠ s ∧ Sym2.map π s(v', w') = s(π v, π w)
    then σ s(h.choose, h.choose_spec.choose) else s) = σ s(v, w)
  rw [dite_eq_left hex]
  obtain ⟨h1, -, h3⟩ := hex.choose_spec.choose_spec
  rw [Sym2.map_mk, Sym2.eq_iff] at h3
  rcases h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact (color_eq_of_mk_eq hbip hiso h hs h1 e1.symm e2.symm).symm
  · rw [Sym2.eq_swap]
    exact (color_eq_of_mk_eq hbip hiso h hs h1.symm e2.symm e1.symm).symm

/-- An edge of another colour than `s` gives an edge of the contraction. -/
private lemma contract_adj (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {v w : W} (h : G.Adj v w)
    (hs : σ s(v, w) ≠ s) : (contractSplit G σ lab s).1.Adj (π v) (π w) := by
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun he => ?_, Or.inl ⟨v, w, h, hs, rfl, rfl⟩⟩
  rcases (mk_eq_iff hbip hiso).mp he with rfl | ⟨_, hc⟩
  · exact h.ne rfl
  · exact hs hc

/-- An edge of the contraction comes from an edge of another colour than `s`. -/
private lemma exists_of_contract_adj {α β : Quotient (contractSetoid G σ s)}
    (h : (contractSplit G σ lab s).1.Adj α β) : ∃ v w, G.Adj v w ∧ σ s(v, w) ≠ s ∧ π v = α ∧ π w = β := by
  obtain ⟨-, h | ⟨v, w, h1, h2, h3, h4⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  · exact h
  · exact ⟨w, v, h1.symm, by rwa [Sym2.eq_swap], h4, h3⟩

/-- A walk of `G` gives a walk of the contraction, its edges of colour `s` contracted: its colours are those of the
walk other than `s`. -/
private lemma exists_contract_walk (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {x y : W}
    (P : G.Walk x y) : ∃ P' : (contractSplit G σ lab s).1.Walk (π x) (π y),
      walkColors (contractSplit G σ lab s).2.1 P' = (walkColors σ P).filter (· ≠ s) := by
  induction P with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simp [walkColors]⟩
  | @cons u v w h p ih =>
    obtain ⟨p', hp'⟩ := ih
    by_cases hs : σ s(u, v) = s
    · have huv : π u = π v := (mk_eq_iff hbip hiso).mpr (Or.inr ⟨h, hs⟩)
      refine ⟨p'.copy huv.symm rfl, ?_⟩
      rw [walkColors_cons, List.filter_cons, hs]
      simpa [walkColors] using hp'
    · refine ⟨SimpleGraph.Walk.cons (contract_adj hbip hiso h hs) p', ?_⟩
      rw [walkColors_cons, walkColors_cons, contract_color hbip hiso h hs, hp', List.filter_cons]
      simp [hs]

/-- Two vertices identified by the contraction of `s` are joined after deleting the edges of a colour `c ≠ s`. -/
private lemma reachable_of_mk_eq (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {c : Split X}
    (hc : c ≠ s) {x y : W} (h : π x = π y) : (G.deleteEdges {e | σ e = c}).Reachable x y := by
  rcases (mk_eq_iff hbip hiso).mp h with rfl | ⟨hxy, hs⟩
  · rfl
  · exact (SimpleGraph.deleteEdges_adj.mpr
      ⟨hxy, fun he => hc ((show σ s(x, y) = c from he).symm.trans hs)⟩).reachable

/-- A walk of the contraction that avoids a colour `c ≠ s` lifts to a walk of `G` that avoids `c`, between any
vertices of its end classes: each of its edges comes from an edge of `G` of the same colour, and consecutive edges are
joined by an edge of colour `s`. -/
private lemma reachable_of_contract_walk (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {c : Split X}
    (hc : c ≠ s) {α β : Quotient (contractSetoid G σ s)} (P : (contractSplit G σ lab s).1.Walk α β)
    (hP : ∀ c' ∈ walkColors (contractSplit G σ lab s).2.1 P, c' ≠ c) :
    ∀ x y, π x = α → π y = β → (G.deleteEdges {e | σ e = c}).Reachable x y := by
  induction P with
  | nil =>
    intro x y hx hy
    exact reachable_of_mk_eq hbip hiso hc (hx.trans hy.symm)
  | @cons α γ β h p ih =>
    intro x y hx hy
    obtain ⟨v, w, hvw, hs, rfl, rfl⟩ := exists_of_contract_adj h
    rw [walkColors_cons, contract_color hbip hiso hvw hs] at hP
    have hvw' : (G.deleteEdges {e | σ e = c}).Adj v w :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hvw, hP _ List.mem_cons_self⟩
    exact (reachable_of_mk_eq hbip hiso hc hx).trans (hvw'.reachable.trans
      (ih (fun c' hc' => hP c' (List.mem_cons_of_mem _ hc')) w y rfl hy))

/-- For a colour `c ≠ s`, two vertices are joined after deleting the edges of colour `c` exactly when their classes
are joined in the contraction after deleting the edges of colour `c`. -/
private lemma contract_reachable_iff (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) {c : Split X}
    (hc : c ≠ s) (x y : W) :
    ((contractSplit G σ lab s).1.deleteEdges {e | (contractSplit G σ lab s).2.1 e = c}).Reachable (π x) (π y) ↔
      (G.deleteEdges {e | σ e = c}).Reachable x y := by
  constructor
  · rintro ⟨R⟩
    exact reachable_of_contract_walk hbip hiso hc (R.mapLe (SimpleGraph.deleteEdges_le _))
      (ne_of_mem_walkColors_mapLe R) x y rfl rfl
  · rintro ⟨R⟩
    obtain ⟨P', hP'⟩ := exists_contract_walk (lab := lab) hbip hiso (R.mapLe (G.deleteEdges_le _))
    refine reachable_deleteEdges_of_walk P' fun c' hc' => ?_
    rw [hP', List.mem_filter] at hc'
    exact ne_of_mem_walkColors_mapLe R c' hc'.1

/-- The contraction is connected: a walk of `G` gives a walk of the contraction. -/
private lemma contract_connected (hconn : G.Connected) (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) :
    (contractSplit G σ lab s).1.Connected := by
  have : Nonempty (Quotient (contractSetoid G σ s)) := hconn.nonempty.map π
  refine ⟨fun α β => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep α
  obtain ⟨y, rfl⟩ := Quotient.exists_rep β
  obtain ⟨P', -⟩ := exists_contract_walk (lab := lab) hbip hiso (hconn x y).some
  exact ⟨P'⟩

/-- The contraction is bipartite. With `G_s` the graph without the edges of colour `s`, and `a` a vertex, each edge of
colour `s` has exactly one end joined to `a` in `G_s` (Theorem 5.5.2), and the ends of an edge of another colour are
both joined to `a` or both not. A 2-colouring of `G`, switched on the vertices joined to `a`, is constant on the
classes and is a 2-colouring of the contraction. -/
private lemma contract_bipartite (hconn : G.Connected) (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) :
    (contractSplit G σ lab s).1.IsBipartite := by
  obtain ⟨a⟩ := hconn.nonempty
  let side : W → Bool := fun x => decide ((G.deleteEdges {e | σ e = s}).Reachable x a)
  let c : G.Coloring Bool := SimpleGraph.recolorOfEquiv G finTwoEquiv hbip.some
  have hside : ∀ x y, G.Adj x y → σ s(x, y) = s → side x ≠ side y := by
    intro x y hxy hs
    have hn := not_reachable_of_adj hbip hiso hxy
    have hr := reachable_or_reachable hconn hbip hiso hxy a
    rw [hs] at hn hr
    simp only [side, ne_eq, decide_eq_decide]
    rcases hr with hr | hr
    · exact fun hxy' => hn (hr.symm.trans (hxy'.mp hr.symm).symm)
    · exact fun hxy' => hn ((hxy'.mpr hr.symm).trans hr)
  have hside' : ∀ x y, G.Adj x y → σ s(x, y) ≠ s → side x = side y := by
    intro x y hxy hs
    have : (G.deleteEdges {e | σ e = s}).Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hs⟩
    simp only [side, decide_eq_decide]
    exact ⟨fun h => this.reachable.symm.trans h, fun h => this.reachable.trans h⟩
  let f : W → Bool := fun x => xor (c x) (side x)
  have hf : ∀ x y, π x = π y → f x = f y := by
    intro x y h
    rcases (mk_eq_iff hbip hiso).mp h with rfl | ⟨hxy, hs⟩
    · rfl
    · have h1 := c.valid hxy
      have h2 := hside x y hxy hs
      simp only [f]
      revert h1 h2
      cases c x <;> cases c y <;> cases side x <;> cases side y <;> decide
  let c' : (contractSplit G σ lab s).1.Coloring Bool :=
    SimpleGraph.Coloring.mk (Quotient.lift f fun x y h => hf x y (Quotient.sound h)) fun {α β} h => by
      obtain ⟨v, w, hvw, hs, rfl, rfl⟩ := exists_of_contract_adj h
      have h1 := c.valid hvw
      have h2 := hside' v w hvw hs
      simp only [Quotient.lift_mk, f]
      revert h1 h2
      cases c v <;> cases c w <;> cases side v <;> cases side w <;> decide
  exact ⟨SimpleGraph.recolorOfEquiv _ finTwoEquiv.symm c'⟩

/-- The colouring of the contraction is isometric. Let `N` be the set of colours `c` whose deletion separates two
classes `α` and `β`. Every walk from `α` to `β` uses every colour of `N`. A shortest walk of `G` between vertices of
`α` and `β` has distinct colours, each separating its ends (the first claim of the proof of Theorem 5.5.2), and its
contraction is a walk from `α` to `β` whose colours are its colours other than `s`, which separate `α` and `β`: so
`d(α, β) ≤ |N|`, and a shortest walk from `α` to `β` has exactly the colours of `N`, each once. -/
private lemma contract_isometric (hconn : G.Connected) (hbip : G.IsBipartite) (hiso : IsIsometricColoring G σ) :
    IsIsometricColoring (contractSplit G σ lab s).1 (contractSplit G σ lab s).2.1 := by
  intro α β p q hp hq
  obtain ⟨x, rfl⟩ := Quotient.exists_rep α
  obtain ⟨y, rfl⟩ := Quotient.exists_rep β
  let N : Finset (Split X) := Finset.univ.filter fun c =>
    ¬ ((contractSplit G σ lab s).1.deleteEdges {e | (contractSplit G σ lab s).2.1 e = c}).Reachable ⟦x⟧ ⟦y⟧
  have hsub : ∀ r : (contractSplit G σ lab s).1.Walk ⟦x⟧ ⟦y⟧, ∀ c ∈ N,
      c ∈ walkColors (contractSplit G σ lab s).2.1 r := by
    intro r c hc
    rw [Finset.mem_filter] at hc
    by_contra hnc
    exact hc.2 (reachable_deleteEdges_of_walk r fun c' hc' he => hnc (he ▸ hc'))
  have hle : (contractSplit G σ lab s).1.dist ⟦x⟧ ⟦y⟧ ≤ N.card := by
    obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist x y
    obtain ⟨P', hP'⟩ := exists_contract_walk (lab := lab) hbip hiso P
    have hnd := (hiso x y P P hP hP).1
    calc (contractSplit G σ lab s).1.dist ⟦x⟧ ⟦y⟧ ≤ P'.length := SimpleGraph.dist_le P'
      _ = (walkColors (contractSplit G σ lab s).2.1 P').length := (length_walkColors P').symm
      _ = ((walkColors σ P).filter (· ≠ s)).toFinset.card := by
        rw [hP', List.toFinset_card_of_nodup (hnd.filter _)]
      _ ≤ N.card := by
        refine Finset.card_le_card fun c hc => ?_
        rw [List.mem_toFinset, List.mem_filter] at hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [contract_reachable_iff hbip hiso (by simpa using hc.2)]
        exact not_reachable_of_mem hbip hiso P hP hc.1
  have key : ∀ r : (contractSplit G σ lab s).1.Walk ⟦x⟧ ⟦y⟧,
      r.length = (contractSplit G σ lab s).1.dist ⟦x⟧ ⟦y⟧ →
        (walkColors (contractSplit G σ lab s).2.1 r).Nodup ∧
          ∀ c, c ∈ walkColors (contractSplit G σ lab s).2.1 r ↔ c ∈ N := by
    intro r hr
    have h1 : N ⊆ (walkColors (contractSplit G σ lab s).2.1 r).toFinset :=
      fun c hc => List.mem_toFinset.mpr (hsub r c hc)
    have h2 := Finset.card_le_card h1
    have h3 := List.toFinset_card_le (walkColors (contractSplit G σ lab s).2.1 r)
    rw [length_walkColors] at h3
    have hcard : (walkColors (contractSplit G σ lab s).2.1 r).toFinset.card =
        (walkColors (contractSplit G σ lab s).2.1 r).length := by
      rw [length_walkColors]
      omega
    have heq := Finset.eq_of_subset_of_card_le h1 (by omega)
    refine ⟨List.nodup_iff_length_dedup_eq.mpr ((List.card_toFinset _).symm.trans hcard), fun c => ?_⟩
    rw [← List.mem_toFinset, ← heq]
  exact ⟨(key p hp).1, toFinset_eq_of_mem_iff fun c => ((key p hp).2 c).trans ((key q hq).2 c).symm⟩

end Contraction

/-- **The contraction of a split in a split network** (`ext:hrs_contraction`, Section 5.10): "It follows from the
definition of a split network that `N'` is a split network representing `𝒮 - {S}`". NANUQ cites it as Lemma 5.10.1 of
the book (line 1397); the book states it in the text before that lemma.

The book gives no argument beyond that sentence. The proof here: two edges of colour `s` have no common end, since
they would form a shortest walk that is not properly coloured, so a class of the contraction is a vertex or the two
ends of an edge of colour `s`; and two edges of other colours between the same two classes have the same colour, the
two walks around their square being shortest. For a colour `c ≠ s`, the deletion of `c` separates two vertices
exactly when it separates their classes in the contraction, so the labels are separated as in `G`. Contracting a
shortest walk gives a walk whose colours are its colours other than `s`, each separating its ends: the distance
between two classes is the number of colours that separate them, and the colouring is isometric. A 2-colouring of
`G`, switched on one of the two components left by deleting `s` (Theorem 5.5.2), is a 2-colouring of the contraction.
The statement holds for every split `s`, in `S` or not: without an edge of colour `s` the contraction changes
nothing. -/
theorem isSplitNetwork_contractSplit [Fintype W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    {S : Set (Split X)} (hN : IsSplitNetwork G σ lab S) {s : Split X} :
    IsSplitNetwork (contractSplit G σ lab s).1 (contractSplit G σ lab s).2.1 (contractSplit G σ lab s).2.2
      (S \ {s}) := by
  refine ⟨contract_connected hN.connected hN.bipartite hN.isometric,
    contract_bipartite hN.connected hN.bipartite hN.isometric,
    contract_isometric hN.connected hN.bipartite hN.isometric, ?_, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h α β =>
      obtain ⟨v, w, hvw, hvws, rfl, rfl⟩ :=
        exists_of_contract_adj ((SimpleGraph.mem_edgeSet _).mp he)
      rw [contract_color hN.bipartite hN.isometric hvw hvws]
      exact ⟨hN.colors _ hvw, hvws⟩
  · intro t ht
    obtain ⟨e, he, het⟩ := hN.onto t ht.1
    induction e using Sym2.ind with
    | h v w =>
      have hvw : G.Adj v w := (SimpleGraph.mem_edgeSet G).mp he
      have hvws : σ s(v, w) ≠ s := het ▸ ht.2
      exact ⟨_, contract_adj (lab := lab) hN.bipartite hN.isometric hvw hvws,
        (contract_color hN.bipartite hN.isometric hvw hvws).trans het⟩
  · intro t ht
    obtain ⟨A, hA, hsep⟩ := hN.separates t ht.1
    refine ⟨A, hA, fun x y => ?_⟩
    rw [← hsep x y]
    exact contract_reachable_iff hN.bipartite hN.isometric ht.2 (lab x) (lab y)

end External.HusonRuppScornavacca2010
