module

public import Nanuq.SplitsGraphs.Proposition30
public import Nanuq.SplitsGraphs.CycleSplits
public import Nanuq.Basic.Planar.Blocks
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The splits graph of one cycle: m-darts and Lemma 33

* `dartGap`, `dartPos`, `IsDartFrontier`: **the frontier of an `m`-dart** (`def:m-dart`, lines 1552-1560), a cycle with
  `m` corners at the gaps `m - 3, 1, 2, …, 2, 1, m - 3` from its point.
* `sum_dartGap`: it has `4(m - 3)` edges; `dartGap_point_iff`: for `m ≥ 5` the point is "the unique corner that is
  `m - 3` frontier edges away from its two closest corners".
* `cycleSepCount`, `cycleSepCount_eq_dartGap`: the number of cycle splits separating `X_i` from `X_{i+1}`, the gaps of
  the dart (Lemma 32, `lemma32_count`).
* `isCircular_setOf_isCycleSplitAt`: the cycle splits of one cycle form a circular split system.
* `rel_of_isCycleSplitAt`: **the incompatibility graph on the splits of one cycle is connected**, read on any relation
  that is symmetric, transitive through the splits of the cycle and true of incompatible splits.
* `ncard_setOf_isCycleSplitAt`: a cycle of size `m ≥ 4` has `2(m - 3)` splits (Lemma 32).
* `lemma33`, `lemma33_isDartFrontier`: **Lemma 33** (`lem:4cyclemdart`).

## The proof of Lemma 33

The paper's proof has three steps: the splits graph is one blob with `4(m - 3)` frontier edges (lines 1526-1534), the
blocks `X_i` label distinct vertices of the frontier (lines 1536-1537), and these are in order along the frontier at the
distances claimed (lines 1537-1540).

**One blob.** "Consider two splits associated to the cycle. By Lemma 32, they are either incompatible, or they are both
incompatible with a third split from the same cycle" (lines 1526-1528) is false for `m ≥ 5`: the splits (eq:s1) with
index `i` and (eq:s2) with index `j ≤ i` are compatible (`lemma32_printed_false`), and no split of the cycle is
incompatible with both, since the splits (eq:s1) are pairwise compatible and so are the splits (eq:s2). Departure from
the paper: the conclusion holds since the incompatibility graph on the splits of one cycle is connected
(`rel_of_isCycleSplitAt`): (eq:s1) with index `i` is incompatible with (eq:s2) with index `m - 2`, (eq:s2) with index
`j` with (eq:s1) with index `1`, and these two with each other (`lemma32_compatible`, incompatible exactly when
`i < j`). Proposition 30 (3) then puts all frontier edges in one blob, and every colour class, a bond, lies in the block
of its frontier edges. By Lemma 32 there are `2(m - 3)` splits (`ncard_setOf_isCycleSplitAt`), all in `S_i`, so the
frontier has `|S_c| + 2|S_i| = 4(m - 3)` edges (Proposition 30, `ncard_frontierEdges_of_isFrontierMinimal`).

**Distinct vertices.** Different blocks are separated by a split (Lemma 32), so they label different vertices.

**Two steps the paper leaves implicit**, with arguments that are the formalization's. The frontier is a cycle ("forms
a single blob whose frontier is a cycle", lines 1518-1519): the blob is 2-connected, so the boundary of the outer face
is a cycle (`SimpleGraph.PlaneDrawing.exists_isCycle_boundary_eq`). The taxa of one block label one vertex: they are on
the same sides of all splits, and in a splits graph the ends of an edge are not joined without the edges of its colour,
by the isometry of the colouring (`L33.lab_eq`).

**The order.** "Since any split separating `X_i` and `X_{i+1}` labels at least one edge in any frontier path between
them, the number of edges in a minimal frontier path between `X_i` and `X_{i+1}` is at least the number of splits
separating them. This then implies that the `X_i` must be in order along the frontier, at the distances claimed"
(lines 1537-1540). Departure from the paper: the bounds do not give the order. For `m = 5` the frontier is a cycle of
`8` edges and the bounds are `2, 1, 2, 1, 2`; the positions `0, 2, 7, 4, 6` for `X_0, …, X_4` along it meet every
bound (the minimal frontier paths have `2, 3, 3, 2, 2` edges) and are not in circular order. The formalization gets the
order from the frontier edges of the splits: each split colours exactly two frontier edges (Proposition 30 (2)), which
cut the frontier into two arcs whose blocks are the two sides of the split (`L33.arc`), so the order of the blocks
along the frontier is a circular ordering for `𝒮(C)` (`L33.exists_isBlockCircularOrder`). By the uniqueness clause of
Lemma 32, "`(X_0, X_1, X_2, …, X_{m-1})` is the only circular ordering of the `X_i` consistent with these splits"
(lines 1501-1502, `lemma32_order`), it is `X_0, …, X_{m-1}` up to rotation and reflection. With the order known, the
paper's bounds give the distances: the frontier path from `X_i` to `X_{i+1}` has at least as many edges as there are
splits separating them (`L33.cycleSepCount_le`), these counts sum to the length of the cycle
(`cycleSepCount_eq_dartGap`, `sum_dartGap`), so each path has exactly that many edges.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Sides of splits and ranks -/

/-- A split is the pair of a side and its complement. -/
private theorem L33.val_eq {s : Split X} {A : Finset X} (hA : A ∈ s.val) : s.val = {A, Aᶜ} := by
  obtain ⟨B, -, -, hs⟩ := s.property
  rw [hs] at hA ⊢
  rcases mem_insert.1 hA with rfl | h
  · rfl
  · rw [mem_singleton.1 h, compl_compl, pair_comm]

/-- The complement of a side is a side. -/
private theorem L33.compl_mem {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val := by
  rw [L33.val_eq hA]
  exact mem_insert_of_mem (mem_singleton_self _)

/-- The sides of a split are a side and its complement. -/
private theorem L33.mem_iff {s : Split X} {A C : Finset X} (hA : A ∈ s.val) : C ∈ s.val ↔ C = A ∨ C = Aᶜ := by
  rw [L33.val_eq hA, mem_insert, mem_singleton]

/-- A side of a split is nonempty, and so is its complement. -/
private theorem L33.nonempty_of_mem {s : Split X} {A : Finset X} (hA : A ∈ s.val) : A.Nonempty ∧ Aᶜ.Nonempty := by
  obtain ⟨A₀, h₁, h₂, hs⟩ := s.property
  rw [hs] at hA
  rcases mem_insert.1 hA with rfl | hA
  · exact ⟨h₁, h₂⟩
  · rw [mem_singleton.1 hA, compl_compl]
    exact ⟨h₂, h₁⟩

/-- Two splits are compatible in either order. -/
private theorem L33.compatible_comm {s t : Split X} (h : s.Compatible t) : t.Compatible s := by
  obtain ⟨A, hA, B, hB, hAB⟩ := h
  exact ⟨B, hB, A, hA, hAB.symm⟩

/-- Edges in one blob, in either order. -/
private theorem L33.inSameBlob_symm {W : Type*} {G : SimpleGraph W} {e f : Sym2 W} (h : InSameBlob G e f) :
    InSameBlob G f e := by
  have hsymm : ∀ {e f}, OnCommonCycle G e f → OnCommonCycle G f e := fun ⟨u, c, hc, he, hf⟩ => ⟨u, c, hc, hf, he⟩
  induction h with
  | single h => exact .single (hsymm h)
  | tail _ hgf ih => exact .head (hsymm hgf) ih

/-- The split with the side `A`. -/
private def L33.mk (A : Finset X) (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : Split X := ⟨{A, Aᶜ}, A, h₁, h₂, rfl⟩

/-- `A` is a side of the split with the side `A`. -/
private theorem L33.mem_mk {A : Finset X} (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : A ∈ (L33.mk A h₁ h₂).val :=
  mem_insert_self _ _

/-- A function to `ℕ` ranks the points below a threshold `t`: there are fewer points below `f x` than below `t`
exactly when `f x < t`. -/
private theorem L33.card_lt_card_iff {α : Type*} [Fintype α] (f : α → ℕ) (x : α) (t : ℕ) :
    (univ.filter fun y => f y < f x).card < (univ.filter fun y => f y < t).card ↔ f x < t := by
  constructor
  · intro h
    by_contra ht
    refine absurd (card_le_card fun y hy => ?_) (not_le.2 h)
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    omega
  · intro ht
    refine card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      omega
    · have := hsub (mem_filter.2 ⟨mem_univ x, ht⟩)
      simp at this

/-! ### m-darts -/

/-- The number of frontier edges of an `m`-dart from its `i`-th corner to the next: "in a closed walk around the
frontier of the dart starting at the point, the number of edges between consecutive corners is
`m - 3, 1, 2, 2, …, 2, 2, 1, m - 3`" (lines 1558-1560). For `m = 4` the gaps are `1, 1, 1, 1`. -/
def dartGap (m i : ℕ) : ℕ := if i = 0 ∨ i = m - 1 then m - 3 else if i = 1 ∨ i = m - 2 then 1 else 2

/-- The position of the `i`-th corner of an `m`-dart along its frontier from the point: `∑_{j < i} dartGap m j`. -/
def dartPos (m i : ℕ) : ℕ := ∑ j ∈ range i, dartGap m j

/-- **The frontier of an `m`-dart** (`def:m-dart`, lines 1552-1560), with the corners `κ 0, …, κ (m - 1)` and the point
`κ 0`: the closed walk `c` from the point is a cycle on which the corners lie in order, with `dartGap m i` edges from
`κ i` to the next corner, the last back to the point. "The corners of the `m`-dart are the vertices on the frontier of
the dart that are labeled by sets of taxa `X_i`. The point of the `m`-dart, labelled by `X_0`, is the unique corner that
is `m - 3` frontier edges away from its two closest corners." The interior of an `m`-dart, which the paper describes
only by Figure 4 (a staircase of parallelograms, not a grid), plays no role. -/
def IsDartFrontier {W : Type*} {G : SimpleGraph W} {u : W} (c : G.Walk u u) (m : ℕ) (κ : Fin m → W) : Prop :=
  c.IsCycle ∧ c.length = dartPos m m ∧ ∀ i : Fin m, c.getVert (dartPos m i) = κ i

/-- The three values of `dartGap`. -/
private theorem L33.dartGap_eq_cases (m i : ℕ) :
    (dartGap m i = m - 3 ∧ (i = 0 ∨ i = m - 1)) ∨
    (dartGap m i = 1 ∧ i ≠ 0 ∧ i ≠ m - 1 ∧ (i = 1 ∨ i = m - 2)) ∨
    (dartGap m i = 2 ∧ i ≠ 0 ∧ i ≠ m - 1 ∧ i ≠ 1 ∧ i ≠ m - 2) := by
  unfold dartGap
  by_cases h₁ : i = 0 ∨ i = m - 1
  · exact Or.inl ⟨ite_eq_left h₁, h₁⟩
  by_cases h₂ : i = 1 ∨ i = m - 2
  · exact Or.inr (Or.inl ⟨by rw [ite_eq_right h₁, ite_eq_left h₂], by omega, by omega, h₂⟩)
  · exact Or.inr (Or.inr ⟨by rw [ite_eq_right h₁, ite_eq_right h₂], by omega, by omega, by omega, by omega⟩)

/-- An `m`-dart has `4(m - 3)` frontier edges. -/
theorem sum_dartGap {m : ℕ} (h4 : 4 ≤ m) : dartPos m m = 4 * (m - 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  have hmid : ∀ k ∈ range n, dartGap (n + 4) (k + 1 + 1) = 2 := fun k hk => by
    rw [mem_range] at hk
    rcases L33.dartGap_eq_cases (n + 4) (k + 1 + 1) with h | h | h <;> omega
  simp only [dartPos]
  rw [sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ', sum_congr rfl hmid]
  simp only [sum_const, card_range, smul_eq_mul]
  rcases L33.dartGap_eq_cases (n + 4) 0 with h0 | h0 | h0 <;>
  rcases L33.dartGap_eq_cases (n + 4) (0 + 1) with h1 | h1 | h1 <;>
  rcases L33.dartGap_eq_cases (n + 4) (n + 2) with h2 | h2 | h2 <;>
  rcases L33.dartGap_eq_cases (n + 4) (n + 3) with h3 | h3 | h3 <;> omega

/-- For `m ≥ 5`, the point is the unique corner that is `m - 3` frontier edges away from both neighbouring corners. -/
theorem dartGap_point_iff {m : ℕ} [NeZero m] (h5 : 5 ≤ m) (i : Fin m) :
    dartGap m (i - 1 : Fin m) = m - 3 ∧ dartGap m i = m - 3 ↔ i = 0 := by
  have hm := i.isLt
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hi
    rw [Fin.val_sub_one_of_ne_zero hi] at h1
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    rcases L33.dartGap_eq_cases m i with h | h | h <;>
    rcases L33.dartGap_eq_cases m (i - 1) with h' | h' | h' <;> omega
  · rintro rfl
    have h0 : ((0 - 1 : Fin m) : ℕ) = m - 1 := by
      rw [Fin.val_sub]
      simp only [Fin.val_zero, add_zero]
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    rw [h0, Fin.val_zero]
    rcases L33.dartGap_eq_cases m (m - 1) with h | h | h <;>
    rcases L33.dartGap_eq_cases m 0 with h' | h' | h' <;> omega

/-! ### Splits graphs and their frontier cycles -/

open External.HusonRuppScornavacca2010 (IsIsometricColoring walkColors)

section Graphs

variable {W K : Type*} {G : SimpleGraph W} {τ : Sym2 W → K}

/-- A walk avoiding the colour `k` stays in the graph without the edges of that colour. -/
private theorem L33.reachable_of_walk {k : K} {a b : W} (p : G.Walk a b) (hp : ∀ e ∈ p.edges, τ e ≠ k) :
    (G.deleteEdges {e | τ e = k}).Reachable a b :=
  ⟨p.transfer _ fun e he => by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet he, hp e he⟩⟩

/-- Vertices of a walk joined along it by edges not of the colour `k` are joined without the edges of that
colour. -/
private theorem L33.reachable_getVert {k : K} {u v : W} (c : G.Walk u v) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ c.length) (h : ∀ l, i ≤ l → l < j → τ s(c.getVert l, c.getVert (l + 1)) ≠ k) :
    (G.deleteEdges {e | τ e = k}).Reachable (c.getVert i) (c.getVert j) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    refine (ih (by omega) fun l hl hlj => h l hl (by omega)).trans
      (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨c.adj_getVert_succ (by omega), ?_⟩))
    exact h j hij (by omega)

/-- In a connected bipartite graph, the ends of an edge are at different distances from every vertex. -/
private theorem L33.dist_ne_of_adj (hconn : G.Connected) (hbip : G.IsBipartite) {a a' : W} (hadj : G.Adj a a')
    (w : W) : G.dist w a ≠ G.dist w a' := by
  intro heq
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w a
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w a'
  have := SimpleGraph.isBipartite_iff_forall_walk_even_length.1 hbip w ((p.concat hadj).append q.reverse)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_reverse, hp, hq,
    heq] at this
  exact (Nat.not_even_iff_odd.2 ⟨G.dist w a', by ring⟩) this

/-- **An edge of a colour class joins its two sides**: in a connected bipartite graph with an isometric colouring, the
ends of an edge are not joined without the edges of its colour. A path `P` from `u` to `v` avoiding the colour `k` of
`uv` has consecutive vertices `a`, `a'` with `a` closer to `u` than to `v` and `a'` closer to `v`; then `d(u, a') =
d(v, a) = d(u, a) + 1 = d(v, a') + 1`, a shortest walk `Q` from `v` to `a'` followed by `a'a` and the edge `vu`
followed by a shortest walk from `u` to `a` are shortest walks from `v` to `a` with the same colours, so `Q` has the
colour `k`, and `uv` followed by `Q` is a shortest walk from `u` to `a'` with the colour `k` twice. -/
private theorem L33.not_reachable_of_adj (hconn : G.Connected) (hbip : G.IsBipartite) (hiso : IsIsometricColoring G τ)
    {u v : W} (huv : G.Adj u v) : ¬ (G.deleteEdges {e | τ e = τ s(u, v)}).Reachable u v := by
  have huv1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 huv
  have hvu1 : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.2 huv.symm
  -- a step along an edge not of the colour of `uv` keeps a vertex closer to `u` than to `v`
  have hstep : ∀ a a', G.Adj a a' → τ s(a, a') ≠ τ s(u, v) → G.dist u a < G.dist v a →
      G.dist u a' < G.dist v a' := fun a a' hadj hne ha => by
    have h1 : G.dist v a ≤ G.dist v u + G.dist u a := hconn.dist_triangle
    have h2 := L33.dist_ne_of_adj hconn hbip hadj u
    have h3 := L33.dist_ne_of_adj hconn hbip hadj v
    have h4 : G.dist u a' ≠ G.dist v a' := by
      rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v)]
      exact L33.dist_ne_of_adj hconn hbip huv a'
    have h5 := hadj.diff_dist_adj (u := u)
    have h6 := hadj.diff_dist_adj (u := v)
    by_contra hlt
    -- `d(u, a') = d(u, a) + 1` and `d(v, a') = d(u, a)`
    have hua' : G.dist u a' = G.dist u a + 1 := by omega
    have hva' : G.dist v a' = G.dist u a := by omega
    obtain ⟨R, hR⟩ := hconn.exists_walk_length_eq_dist u a
    obtain ⟨Q, hQ⟩ := hconn.exists_walk_length_eq_dist v a'
    have hW1 : (SimpleGraph.Walk.cons huv.symm R).length = G.dist v a := by
      rw [SimpleGraph.Walk.length_cons]; omega
    have hW2 : (Q.concat hadj.symm).length = G.dist v a := by
      rw [SimpleGraph.Walk.length_concat]; omega
    have hsame := (hiso v a _ _ hW1 hW2).2
    have hkQ : τ s(u, v) ∈ Q.edges.map τ := by
      have hmem : τ s(u, v) ∈ walkColors τ (SimpleGraph.Walk.cons huv.symm R) := by
        simp [walkColors, Sym2.eq_swap]
      rw [← List.mem_toFinset, hsame, List.mem_toFinset] at hmem
      simp only [walkColors, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.map_append,
        List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · exact hmem
      · exact absurd (by rw [Sym2.eq_swap]; exact hmem.symm) hne
    have hW3 : (SimpleGraph.Walk.cons huv Q).length = G.dist u a' := by
      rw [SimpleGraph.Walk.length_cons]; omega
    have hnd := (hiso u a' _ _ hW3 hW3).1
    simp only [walkColors, SimpleGraph.Walk.edges_cons, List.map_cons, List.nodup_cons] at hnd
    exact hnd.1 hkQ
  have hwalk : ∀ a b (p : (G.deleteEdges {e | τ e = τ s(u, v)}).Walk a b), G.dist u a < G.dist v a →
      G.dist u b < G.dist v b := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a a' b hadj p ih =>
      intro ha
      obtain ⟨hadj', hne⟩ := SimpleGraph.deleteEdges_adj.1 hadj
      exact ih (hstep a a' hadj' hne ha)
  rintro ⟨p⟩
  have := hwalk u v p (by rw [SimpleGraph.dist_self, hvu1]; exact Nat.one_pos)
  rw [SimpleGraph.dist_self, huv1] at this
  omega

/-- An end of an edge of a walk is in its support. -/
private theorem L33.mem_support_of_mem_edges {u v : W} {c : G.Walk u v} {e : Sym2 W} (he : e ∈ c.edges) {x : W}
    (hx : x ∈ e) : x ∈ c.support := by
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact c.fst_mem_support_of_mem_edges he
    · exact c.snd_mem_support_of_mem_edges he

/-- Two vertices of a cycle other than `v` are joined in `G - v`: one of the two arcs of the cycle between them
avoids `v`. -/
private theorem L33.reachable_induce_of_isCycle [DecidableEq W] {u : W} {c : G.Walk u u} (hc : c.IsCycle) {v x y : W}
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hxv : x ≠ v) (hyv : y ≠ v) :
    (G.induce {v}ᶜ).Reachable ⟨x, hxv⟩ ⟨y, hyv⟩ := by
  by_cases hxy : x = y
  · subst hxy; rfl
  have hc' := hc.rotate hx
  have hy' : y ∈ (c.rotate x hx).support := (c.mem_support_rotate_iff x hx).2 hy
  set c' := c.rotate x hx
  set p := c'.takeUntil y hy'
  set q := c'.dropUntil y hy'
  have hpq : p.append q = c' := c'.take_spec hy'
  have hnd := hc'.support_nodup
  rw [← hpq, SimpleGraph.Walk.support_append] at hnd
  have hps : p.support = x :: p.support.tail := by cases p <;> rfl
  have hqs : q.support = y :: q.support.tail := by cases q <;> rfl
  rw [hps, List.cons_append, List.tail_cons] at hnd
  have hdisj := (List.nodup_append.1 hnd).2.2
  by_cases hvp : v ∈ p.support
  · have hvp' : v ∈ p.support.tail := by
      rw [hps] at hvp
      rcases List.mem_cons.1 hvp with h | h
      · exact absurd h.symm hxv
      · exact h
    have hvq : v ∉ q.support := fun hvq => by
      rw [hqs] at hvq
      rcases List.mem_cons.1 hvq with h | h
      · exact hyv h.symm
      · exact hdisj _ hvp' _ h rfl
    refine ⟨(q.reverse.induce {v}ᶜ fun z hz => ?_)⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact fun h => hvq (h ▸ hz)
  · exact ⟨p.induce {v}ᶜ fun z hz h => hvp (h ▸ hz)⟩

/-- Two edges in one blob have their ends other than `v` joined in `G - v`. -/
private theorem L33.reachable_induce_of_inSameBlob {e f : Sym2 W} (hef : InSameBlob G e f) {v : W} :
    ∀ x ∈ e, ∀ y ∈ f, ∀ (hxv : x ≠ v) (hyv : y ≠ v), (G.induce {v}ᶜ).Reachable ⟨x, hxv⟩ ⟨y, hyv⟩ := by
  classical
  induction hef with
  | single h =>
    obtain ⟨u, c, hc, he, hf⟩ := h
    exact fun x hx y hy hxv hyv => L33.reachable_induce_of_isCycle hc (L33.mem_support_of_mem_edges he hx)
      (L33.mem_support_of_mem_edges hf hy) hxv hyv
  | @tail g f _ hgf ih =>
    obtain ⟨u, c, hc, hg, hf⟩ := hgf
    intro x hx y hy hxv hyv
    induction g using Sym2.ind with
    | h g₁ g₂ =>
      have hne : g₁ ≠ g₂ := (c.adj_of_mem_edges hg).ne
      by_cases hg₁ : g₁ = v
      · have hg₂ : g₂ ≠ v := fun h => hne (hg₁.trans h.symm)
        exact (ih x hx g₂ (Sym2.mem_mk_right _ _) hxv hg₂).trans (L33.reachable_induce_of_isCycle hc
          (L33.mem_support_of_mem_edges hg (Sym2.mem_mk_right _ _)) (L33.mem_support_of_mem_edges hf hy) hg₂ hyv)
      · exact (ih x hx g₁ (Sym2.mem_mk_left _ _) hxv hg₁).trans (L33.reachable_induce_of_isCycle hc
          (L33.mem_support_of_mem_edges hg (Sym2.mem_mk_left _ _)) (L33.mem_support_of_mem_edges hf hy) hg₁ hyv)

/-- **A single blob is 2-connected**: a connected graph with a cycle, all of whose edges are in one blob, stays
connected when a vertex `v` is removed, since every vertex is on an edge and edges in one blob are joined in `G - v`
(`L33.reachable_induce_of_inSameBlob`). -/
private theorem L33.isTwoConnected (hconn : G.Connected) {u : W} {c : G.Walk u u} (hc : c.IsCycle)
    (hblob : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, InSameBlob G e f) : G.IsTwoConnected := by
  have h3 := hc.three_le_length
  have hinj := hc.getVert_injOn'
  have h01 : c.getVert 0 ≠ c.getVert 1 := fun h => by
    have := hinj (by simp; omega) (by simp; omega) h; omega
  have h02 : c.getVert 0 ≠ c.getVert 2 := fun h => by
    have := hinj (by simp; omega) (by simp; omega) h; omega
  have h12 : c.getVert 1 ≠ c.getVert 2 := fun h => by
    have := hinj (by simp; omega) (by simp; omega) h; omega
  -- every vertex is on an edge
  have hedge : ∀ a : W, ∃ a', G.Adj a a' := fun a => by
    obtain ⟨w, hw⟩ : ∃ w, w ≠ a := by
      by_cases h : c.getVert 0 = a
      · exact ⟨c.getVert 1, fun h' => h01 (h.trans h'.symm)⟩
      · exact ⟨c.getVert 0, h⟩
    obtain ⟨p⟩ := hconn.preconnected a w
    cases p with
    | nil => exact absurd rfl hw
    | cons hadj _ => exact ⟨_, hadj⟩
  refine ⟨⟨_, _, _, h01, h02, h12⟩, hconn, fun v => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
    by_cases h : c.getVert 0 = v
    · exact ⟨c.getVert 1, fun h' => h01 (h.trans h'.symm)⟩
    · exact ⟨c.getVert 0, h⟩
  have : Nonempty ({v}ᶜ : Set W) := ⟨⟨w, hw⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨a', ha'⟩ := hedge a
  obtain ⟨b', hb'⟩ := hedge b
  exact L33.reachable_induce_of_inSameBlob (hblob _ ha' _ hb') a.1 (Sym2.mem_mk_left _ _) b.1
    (Sym2.mem_mk_left _ _) a.2 b.2

end Graphs

/-- Membership in `List.toFinset`, for any decidable equality. -/
private theorem L33.mem_toFinset {α : Type*} {inst : DecidableEq α} {l : List α} {a : α} :
    a ∈ @List.toFinset α inst l ↔ a ∈ l :=
  List.mem_toFinset

section SplitsGraph

variable {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
  {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}

/-- The colours of the edges of an outer-labelled planar splits graph on `S` are in `S`. -/
private theorem L33.color_mem (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {e : Sym2 W}
    (he : e ∈ G.edgeSet) : σ e ∈ S := by
  obtain ⟨s, hs, hse⟩ := h.splitNetwork.colors e he
  rwa [show σ e = s from splitToHRS.injective hse.symm]

/-- Deleting the edges of the colour `s ∈ S` leaves the labels of one side of `s` in one component and those of the
other in another. -/
private theorem L33.separates (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {s : Split X} (hs : s ∈ S) :
    ∃ A ∈ s.val, ∀ x y, (G.deleteEdges {e | σ e = s}).Reachable (lab x) (lab y) ↔ (x ∈ A ↔ y ∈ A) := by
  obtain ⟨A, hA, hsep⟩ := h.splitNetwork.separates (splitToHRS s) ⟨s, hs, rfl⟩
  refine ⟨A, hA, fun x y => ?_⟩
  rw [← hsep x y]
  simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The ends of an edge are not joined without the edges of its colour (`L33.not_reachable_of_adj`). -/
private theorem L33.not_reachable (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {u v : W} (huv : G.Adj u v) :
    ¬ (G.deleteEdges {e | σ e = σ s(u, v)}).Reachable u v := by
  have := L33.not_reachable_of_adj h.splitNetwork.connected h.splitNetwork.bipartite h.splitNetwork.isometric huv
  simpa only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] using this

/-- **Taxa on the same sides of all splits have the same label**: a shortest walk between their labels has the colour
`s` of its first edge once, so without the edges of the colour `s` the first edge would join its ends. -/
private theorem L33.lab_eq (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {x y : X}
    (hxy : ∀ s ∈ S, ∀ A ∈ s.val, (x ∈ A ↔ y ∈ A)) : lab x = lab y := by
  by_contra hne
  obtain ⟨p, hp⟩ := h.splitNetwork.connected.exists_walk_length_eq_dist (lab x) (lab y)
  have hnd := (h.splitNetwork.isometric _ _ p p hp hp).1
  have hnp : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hadj := p.adj_snd hnp
  rw [← p.cons_tail_eq hnp] at hnd
  have hs := L33.color_mem h (e := s(lab x, p.snd)) hadj
  obtain ⟨A, hA, hsep⟩ := L33.separates h hs
  have hreach := (hsep x y).2 (hxy _ hs A hA)
  simp only [walkColors, SimpleGraph.Walk.edges_cons, List.map_cons, List.nodup_cons, List.mem_map,
    Function.comp_apply, not_exists, not_and] at hnd
  have hp' : ∀ e ∈ p.tail.edges, σ e ≠ σ s(lab x, p.snd) := fun e he heq => hnd.1 e he (by rw [heq])
  exact L33.not_reachable h hadj (hreach.trans (L33.reachable_of_walk p.tail hp').symm)

/-- **A colour class is a bond**: without the edges of the colour of an edge `ab`, every vertex is joined to `a` or
to `b` (Huson, Rupp, Scornavacca, Theorem 5.5.2, `External.HusonRuppScornavacca2010.theorem5_5_2`, on the colours
`S`), and not to both (`L33.not_reachable`). -/
private theorem L33.reachable_or (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {a b : W} (hab : G.Adj a b)
    (z : W) : (G.deleteEdges {e | σ e = σ s(a, b)}).Reachable z a ∨
      (G.deleteEdges {e | σ e = σ s(a, b)}).Reachable z b := by
  have := Fintype.ofFinite W
  have hN := h.splitNetwork
  have hs := L33.color_mem h (e := s(a, b)) hab
  set T := splitToHRS '' S
  -- the colouring by the splits of `S`
  let σ' : Sym2 W → T := fun e =>
    if he : splitToHRS (σ e) ∈ T then ⟨_, he⟩ else ⟨splitToHRS (σ s(a, b)), σ s(a, b), hs, rfl⟩
  have hσ' : ∀ e ∈ G.edgeSet, (σ' e).val = splitToHRS (σ e) := fun e he => by
    have hc : splitToHRS (σ e) ∈ T := hN.colors e he
    simp [σ', hc]
  have hwalk : ∀ {u v : W} (p : G.Walk u v), (walkColors σ' p).map Subtype.val =
      walkColors (splitToHRS ∘ σ) p := fun p => by
    simp only [walkColors, List.map_map]
    exact List.map_congr_left fun e he => hσ' e (p.edges_subset_edgeSet he)
  have hmem : ∀ {u v : W} (p : G.Walk u v) (k : T), k ∈ walkColors σ' p ↔
      k.val ∈ walkColors (splitToHRS ∘ σ) p := fun p k => by
    rw [← hwalk, List.mem_map]
    exact ⟨fun hk => ⟨k, hk, rfl⟩, fun ⟨k', hk', hkk'⟩ => Subtype.ext hkk' ▸ hk'⟩
  have hG : External.HusonRuppScornavacca2010.IsSplitGraph G σ' := by
    refine ⟨hN.connected, hN.bipartite, fun ⟨k, hk⟩ => ?_, fun u v p q hp hq => ?_⟩
    · obtain ⟨e, he, hek⟩ := hN.onto k hk
      exact ⟨e, he, Subtype.ext ((hσ' e he).trans hek)⟩
    · obtain ⟨hnd, heq⟩ := hN.isometric u v p q hp hq
      refine ⟨List.Nodup.of_map Subtype.val (by rw [hwalk]; exact hnd), ?_⟩
      ext k
      rw [L33.mem_toFinset, L33.mem_toFinset, hmem, hmem, ← L33.mem_toFinset, heq, L33.mem_toFinset]
  obtain ⟨v₀, w₀, hvw, hall⟩ := External.HusonRuppScornavacca2010.theorem5_5_2 hG ⟨_, σ s(a, b), hs, rfl⟩
  have hdel : G.deleteEdges {e | σ' e = ⟨_, σ s(a, b), hs, rfl⟩} = G.deleteEdges {e | σ e = σ s(a, b)} := by
    rw [SimpleGraph.deleteEdges_eq_inter_edgeSet, SimpleGraph.deleteEdges_eq_inter_edgeSet {e | σ e = _}]
    congr 1
    ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨Subtype.ext ?_, h2⟩⟩
    · have := congrArg Subtype.val h1
      rw [hσ' e h2] at this
      exact splitToHRS.injective this
    · rw [hσ' e h2, h1]
  rw [hdel] at hvw hall
  have hab' := L33.not_reachable h hab
  rcases hall a with ha | ha <;> rcases hall b with hb | hb
  · exact absurd (ha.trans hb.symm) hab'
  · exact (hall z).imp (fun hz => hz.trans ha.symm) (fun hz => hz.trans hb.symm)
  · exact (hall z).imp (fun hz => hz.trans hb.symm) (fun hz => hz.trans ha.symm) |>.symm
  · exact absurd (ha.trans hb.symm) hab'

/-- **Two edges of one colour lie on a common cycle**: the colour class is a bond (`L33.reachable_or`), so the
ends of the two edges on one side are joined by a path avoiding the colour, and so are the ends on the other side;
the two paths and the two edges form a cycle. -/
private theorem L33.onCommonCycle (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) {e f : Sym2 W}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : σ e = σ f) (hne : e ≠ f) : OnCommonCycle G e f := by
  classical
  induction e using Sym2.ind with
  | h a₁ b₁ =>
  induction f using Sym2.ind with
  | h a₂ b₂ =>
  set G' := G.deleteEdges {g | σ g = σ s(a₁, b₁)}
  have hG' : ∀ {x y : W} (p : G'.Walk x y), ∀ g ∈ p.edges, g ∈ G.edgeSet ∧ σ g ≠ σ s(a₁, b₁) := fun p g hg => by
    have := p.edges_subset_edgeSet hg
    rw [SimpleGraph.edgeSet_deleteEdges] at this
    exact this
  -- the cycle through `c₁d₁` and `c₂d₂`, from paths `c₂ ⋯ c₁` and `d₁ ⋯ d₂` avoiding the colour
  have hcyc : ∀ c₁ c₂ d₁ d₂ : W, G.Adj c₁ d₁ → G.Adj c₂ d₂ → σ s(c₁, d₁) = σ s(a₁, b₁) →
      s(c₁, d₁) ≠ s(c₂, d₂) → ¬ G'.Reachable c₁ d₁ → G'.Reachable c₂ c₁ → G'.Reachable d₁ d₂ →
      OnCommonCycle G s(c₁, d₁) s(c₂, d₂) := by
    intro c₁ c₂ d₁ d₂ hcd₁ hcd₂ hσ₁ hne' hnr hc hd
    obtain ⟨P₀⟩ := hc
    obtain ⟨Q₀⟩ := hd
    set P := (P₀.toPath : G'.Walk c₂ c₁)
    set Q := (Q₀.toPath : G'.Walk d₁ d₂)
    have hP : P.IsPath := P₀.toPath.2
    have hQ : Q.IsPath := Q₀.toPath.2
    let P' := P.transfer G fun g hg => (hG' P g hg).1
    let Q' := Q.transfer G fun g hg => (hG' Q g hg).1
    refine ⟨c₁, SimpleGraph.Walk.cons hcd₁ (Q'.append (SimpleGraph.Walk.cons hcd₂.symm P')), ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          List.tail_cons, SimpleGraph.Walk.support_transfer, SimpleGraph.Walk.support_transfer,
          List.nodup_append]
        refine ⟨hQ.support_nodup, hP.support_nodup, fun z hzQ z' hzP hzz => ?_⟩
        subst hzz
        have h₁ : G'.Reachable d₁ z := ⟨Q.takeUntil z hzQ⟩
        have h₂ : G'.Reachable z c₁ := ⟨P.dropUntil z hzP⟩
        exact hnr (h₁.trans h₂).symm
      · rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_transfer,
          SimpleGraph.Walk.edges_transfer, List.mem_append, List.mem_cons]
        rintro (hg | hg | hg)
        · exact (hG' Q _ hg).2 hσ₁
        · exact hne' (hg.trans Sym2.eq_swap)
        · exact (hG' P _ hg).2 hσ₁
    · simp
    · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons]
      simp [Sym2.eq_swap]
  have hσ₂ : σ s(a₂, b₂) = σ s(a₁, b₁) := hef.symm
  have hnr₁ : ¬ G'.Reachable a₁ b₁ := L33.not_reachable h he
  have hnr₂ : ¬ G'.Reachable a₂ b₂ := by
    have := L33.not_reachable h hf
    rwa [hσ₂] at this
  have hor := L33.reachable_or h (a := a₁) (b := b₁) he
  rcases hor a₂ with ha | ha
  · -- `a₂` is on the side of `a₁`, so `b₂` on the side of `b₁`
    have hb : G'.Reachable b₁ b₂ := by
      rcases hor b₂ with hb | hb
      · exact absurd (ha.trans hb.symm) hnr₂
      · exact hb.symm
    exact hcyc a₁ a₂ b₁ b₂ he hf rfl hne hnr₁ ha hb
  · have hb : G'.Reachable b₂ a₁ := by
      rcases hor b₂ with hb | hb
      · exact hb
      · exact absurd (ha.trans hb.symm) hnr₂
    have hswap : s(b₂, a₂) = s(a₂, b₂) := Sym2.eq_swap
    have := hcyc a₁ b₂ b₁ a₂ he (G.adj_symm hf) rfl (hswap ▸ hne) hnr₁ hb ha.symm
    rwa [hswap] at this

end SplitsGraph

section Positions

variable {W : Type*} {G : SimpleGraph W}

/-- The edges of a walk are those between its vertices `k` and `k + 1`. -/
private theorem L33.mem_edges_iff {u v : W} (c : G.Walk u v) (e : Sym2 W) :
    e ∈ c.edges ↔ ∃ k < c.length, s(c.getVert k, c.getVert (k + 1)) = e := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [SimpleGraph.Walk.length_edges] at hk
    exact ⟨k, hk, (SimpleGraph.Walk.getElem_edges _).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by rwa [SimpleGraph.Walk.length_edges], SimpleGraph.Walk.getElem_edges _⟩

/-- **A colour with two edges on a cycle**: if exactly two edges of the cycle `c` have the colour `s`, they are its
edges at two positions `a < b`. -/
private theorem L33.exists_two_positions {K : Type*} {σ : Sym2 W → K} {u : W} {c : G.Walk u u} (hc : c.IsCycle)
    {s : K} (h2 : {f | f ∈ c.edges ∧ σ f = s}.ncard = 2) :
    ∃ a b, a < b ∧ b < c.length ∧
      ∀ k < c.length, σ s(c.getVert k, c.getVert (k + 1)) = s ↔ k = a ∨ k = b := by
  classical
  set T := (range c.length).filter fun k => σ s(c.getVert k, c.getVert (k + 1)) = s
  have hnd := hc.isTrail.edges_nodup
  have hinj : Set.InjOn (fun k => s(c.getVert k, c.getVert (k + 1))) (T : Set ℕ) := fun k hk k' hk' hkk' => by
    have hk := mem_range.1 (mem_filter.1 hk).1
    have hk' := mem_range.1 (mem_filter.1 hk').1
    rw [← SimpleGraph.Walk.length_edges] at hk hk'
    have : c.edges[k] = c.edges[k'] := by
      rw [SimpleGraph.Walk.getElem_edges, SimpleGraph.Walk.getElem_edges]; exact hkk'
    exact (hnd.getElem_inj_iff).1 this
  have hset : {f | f ∈ c.edges ∧ σ f = s} = ↑(T.image fun k => s(c.getVert k, c.getVert (k + 1))) := by
    ext f
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, mem_filter, mem_range, T,
      L33.mem_edges_iff]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hs⟩
      exact ⟨k, ⟨hk, hs⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hs⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, hs⟩
  rw [hset, Set.ncard_coe_finset, card_image_of_injOn hinj, card_eq_two] at h2
  obtain ⟨a, b, hab, hT⟩ := h2
  have hmem : ∀ k, k ∈ T ↔ k = a ∨ k = b := fun k => by rw [hT, mem_insert, mem_singleton]
  have ha := (mem_filter.1 ((hmem a).2 (Or.inl rfl))).1
  have hb := (mem_filter.1 ((hmem b).2 (Or.inr rfl))).1
  have hiff : ∀ k < c.length, σ s(c.getVert k, c.getVert (k + 1)) = s ↔ k = a ∨ k = b := fun k hk => by
    rw [← hmem, mem_filter, mem_range]
    exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨a, b, hlt, mem_range.1 hb, hiff⟩
  · exact ⟨b, a, hlt, mem_range.1 ha, fun k hk => (hiff k hk).trans or_comm⟩

end Positions

section Arcs

variable {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
  {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}

/-- **The arc of a split on the frontier cycle**: if the two edges of the colour `s` on a cycle `c` through all the
labels are at the positions `a < b`, the blocks whose vertices are at the positions `a < k ≤ b` form a side of `s`,
and there is such a block. The vertices between the two edges are joined without the edges of the colour `s`, and so
are the others; the labels are not all joined, since `s` has two sides. -/
private theorem L33.arc {m : ℕ} {B : Fin m → Finset X} (hO : IsOuterLabelledPlanarSplitsGraph S G σ lab D)
    (hcov : ∀ x, ∃ l, x ∈ B l) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {w : W} (c : G.Walk w w)
    (q : Fin m → ℕ) (hqL : ∀ l, q l ≤ c.length) (hv : ∀ l, ∀ x ∈ B l, c.getVert (q l) = lab x) {s : Split X}
    (hs : s ∈ S) {a b : ℕ} (hab : a < b) (hbL : b < c.length)
    (hk : ∀ k < c.length, σ s(c.getVert k, c.getVert (k + 1)) = s ↔ k = a ∨ k = b) :
    (∃ l, a < q l ∧ q l ≤ b) ∧ (univ.filter fun x => ∃ l, a < q l ∧ q l ≤ b ∧ x ∈ B l) ∈ s.val := by
  set G' := G.deleteEdges {e | σ e = s}
  -- the vertices between the two edges are joined, and so are the others
  have hin : ∀ k k', a < k → k ≤ k' → k' ≤ b → G'.Reachable (c.getVert k) (c.getVert k') := fun k k' hk₁ hkk' hk' =>
    L33.reachable_getVert c hkk' (by omega) fun l hl hl' hσ => by
      rcases (hk l (by omega)).1 hσ with rfl | rfl <;> omega
  have hout : ∀ k ≤ c.length, ¬ (a < k ∧ k ≤ b) → G'.Reachable (c.getVert k) (c.getVert 0) := fun k hkL hk' => by
    by_cases hka : k ≤ a
    · exact (L33.reachable_getVert c (Nat.zero_le k) hkL fun l hl hl' hσ => by
        rcases (hk l (by omega)).1 hσ with rfl | rfl <;> omega).symm
    · have := L33.reachable_getVert c (show k ≤ c.length from hkL) le_rfl fun l hl hl' hσ => by
        rcases (hk l (by omega)).1 hσ with rfl | rfl <;> omega
      rw [SimpleGraph.Walk.getVert_length] at this
      rwa [SimpleGraph.Walk.getVert_zero]
  obtain ⟨A, hA, hsep⟩ := L33.separates hO hs
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := L33.nonempty_of_mem hA
  have hnot_all : ¬ ∀ x x', G'.Reachable (lab x) (lab x') := fun hall =>
    mem_compl.1 hz (((hsep y z).1 (hall y z)).1 hy)
  -- the block of each taxon, and the side of its position
  choose blk hblk using hcov
  have huniq : ∀ x l, x ∈ B l → l = blk x := fun x l hl =>
    by_contra fun hne => disjoint_left.1 (hdisj _ _ hne) hl (hblk x)
  have hlab : ∀ x, lab x = c.getVert (q (blk x)) := fun x => (hv _ x (hblk x)).symm
  have hreach_out : ∀ x, ¬ (a < q (blk x) ∧ q (blk x) ≤ b) → G'.Reachable (lab x) (c.getVert 0) := fun x hx => by
    rw [hlab]; exact hout _ (hqL _) hx
  have hreach_in : ∀ x x', (a < q (blk x) ∧ q (blk x) ≤ b) → (a < q (blk x') ∧ q (blk x') ≤ b) →
      G'.Reachable (lab x) (lab x') := fun x x' hx hx' => by
    rw [hlab, hlab]
    rcases le_total (q (blk x)) (q (blk x')) with hle | hle
    · exact hin _ _ hx.1 hle hx'.2
    · exact (hin _ _ hx'.1 hle hx.2).symm
  -- a label between the two edges
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, a < q (blk x₀) ∧ q (blk x₀) ≤ b := by
    by_contra! hno
    exact hnot_all fun x x' => (hreach_out x fun h => by have := hno x h.1; omega).trans
      (hreach_out x' fun h => by have := hno x' h.1; omega).symm
  have hsep_out : ¬ G'.Reachable (lab x₀) (c.getVert 0) := fun hr => hnot_all fun x x' => by
    have hx : G'.Reachable (lab x) (c.getVert 0) := by
      by_cases hxi : a < q (blk x) ∧ q (blk x) ≤ b
      · exact (hreach_in x x₀ hxi hx₀).trans hr
      · exact hreach_out x hxi
    have hx' : G'.Reachable (lab x') (c.getVert 0) := by
      by_cases hxi : a < q (blk x') ∧ q (blk x') ≤ b
      · exact (hreach_in x' x₀ hxi hx₀).trans hr
      · exact hreach_out x' hxi
    exact hx.trans hx'.symm
  have hkey : ∀ x, (a < q (blk x) ∧ q (blk x) ≤ b) ↔ (x ∈ A ↔ x₀ ∈ A) := fun x => by
    rw [← hsep]
    refine ⟨fun hx => hreach_in x x₀ hx hx₀, fun hr => by_contra fun hx => hsep_out ?_⟩
    exact hr.symm.trans (hreach_out x hx)
  have hU : ∀ x, x ∈ (univ.filter fun x => ∃ l, a < q l ∧ q l ≤ b ∧ x ∈ B l) ↔ (x ∈ A ↔ x₀ ∈ A) := fun x => by
    rw [mem_filter, ← hkey]
    exact ⟨fun ⟨_, l, h₁, h₂, hl⟩ => huniq x l hl ▸ ⟨h₁, h₂⟩, fun hx => ⟨mem_univ _, blk x, hx.1, hx.2, hblk x⟩⟩
  refine ⟨⟨blk x₀, hx₀⟩, ?_⟩
  by_cases hx₀A : x₀ ∈ A
  · convert hA using 1
    ext x
    rw [hU]
    simp [hx₀A]
  · convert L33.compl_mem hA using 1
    ext x
    rw [hU, mem_compl]
    simp [hx₀A]

end Arcs

/-! ### Points on a circle -/

/-- The value of `i + 1` in `Fin m`. -/
private theorem L33.val_add_one {m : ℕ} [NeZero m] (i : Fin m) :
    ((i + 1 : Fin m) : ℕ) = if i.val + 1 < m then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one']
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt h]
  · rcases Nat.lt_or_ge 1 m with hm | hm
    · rw [Nat.mod_eq_of_lt hm, show i.val + 1 = m by omega, Nat.mod_self]
    · obtain rfl : m = 1 := by omega
      simp

/-- The sum over the indices before `i` of `Fin m` is a sum over `range i`. -/
private theorem L33.sum_filter_lt {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    ∑ j ∈ univ.filter (· < i), f j = ∑ k ∈ range i, if hk : k < m then f ⟨k, hk⟩ else 0 := by
  refine sum_bij (fun j _ => j.val) (fun j hj => ?_) (fun j _ j' _ h => Fin.ext h) (fun k hk => ?_)
    (fun j _ => ?_)
  · simpa using hj
  · have hk' := mem_range.1 hk
    exact ⟨⟨k, by omega⟩, mem_filter.2 ⟨mem_univ _, Fin.lt_def.2 hk'⟩, rfl⟩
  · rw [dite_eq_left j.isLt]

/-- **Positions at the least gaps**: points `q 0 = 0 < q 1 < ⋯ < q (m - 1) < L` on a circle of length `L`, with at
least `n i` steps from `q i` to the next point (to `L` from the last), where the `n i` sum to `L`, are at the partial
sums of the `n i`. -/
private theorem L33.eq_sum_of_le {m : ℕ} [NeZero m] (n q : Fin m → ℕ) {L : ℕ} (hsum : ∑ i, n i = L)
    (hq : StrictMono q) (hq0 : q 0 = 0) (hqL : ∀ i, q i < L)
    (hle : ∀ i : Fin m, n i ≤ (if i.val + 1 < m then q (i + 1) else L) - q i) (i : Fin m) :
    q i = ∑ j ∈ univ.filter (· < i), n j := by
  -- the positions and the counts indexed by `ℕ`, the positions extended by `L`
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, ∀ k, Q k = if hk : k < m then q ⟨k, hk⟩ else L := ⟨_, fun _ => rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ → ℕ, ∀ k, n' k = if hk : k < m then n ⟨k, hk⟩ else 0 := ⟨_, fun _ => rfl⟩
  have hm0 := NeZero.pos m
  have hQ0 : Q 0 = 0 := by
    rw [hQ, dite_eq_left hm0, show (⟨0, hm0⟩ : Fin m) = 0 from Fin.ext (by simp), hq0]
  have hQm : Monotone Q := by
    intro k k' hkk'
    rw [hQ, hQ]
    by_cases h₁ : k < m
    · by_cases h₂ : k' < m
      · rw [dite_eq_left h₁, dite_eq_left h₂]
        exact hq.monotone (Fin.mk_le_mk.2 hkk')
      · rw [dite_eq_left h₁, dite_eq_right h₂]
        exact (hqL _).le
    · rw [dite_eq_right h₁, dite_eq_right (by omega)]
  have hle' : ∀ k (hk : k < m), n' k ≤ Q (k + 1) - Q k := fun k hk => by
    have := hle ⟨k, hk⟩
    rw [hn', dite_eq_left hk, hQ (k + 1), hQ k, dite_eq_left hk]
    by_cases h₁ : k + 1 < m
    · rw [dite_eq_left h₁]
      rwa [ite_eq_left h₁, show (⟨k, hk⟩ + 1 : Fin m) = ⟨k + 1, h₁⟩ from
        Fin.ext (by rw [L33.val_add_one, ite_eq_left h₁])] at this
    · rw [dite_eq_right h₁]
      rwa [ite_eq_right h₁] at this
  -- the gaps sum to `L`, so each is the count
  have hsumQ : ∑ k ∈ range m, n' k = ∑ k ∈ range m, (Q (k + 1) - Q k) := by
    rw [sum_range_tsub hQm, hQ m, dite_eq_right (lt_irrefl m), hQ0, Nat.sub_zero, ← hsum,
      ← Fin.sum_univ_eq_sum_range n' m]
    refine sum_congr rfl fun j _ => ?_
    rw [hn', dite_eq_left j.isLt]
  have heq : ∀ k ∈ range m, n' k = Q (k + 1) - Q k :=
    (sum_eq_sum_iff_of_le fun k hk => hle' k (mem_range.1 hk)).1 hsumQ
  -- the positions are the partial sums
  have hpos : ∀ k ≤ m, Q k = ∑ j ∈ range k, n' j := by
    intro k hk
    induction k with
    | zero => rw [hQ0, sum_range_zero]
    | succ k ih =>
      rw [sum_range_succ, ← ih (by omega), heq k (mem_range.2 (by omega))]
      have := hQm (Nat.le_add_right k 1)
      omega
  have := hpos i i.isLt.le
  rw [hQ, dite_eq_left i.isLt] at this
  rw [L33.sum_filter_lt, this]
  exact sum_congr rfl fun k _ => hn' k

/-- **The order of the blocks along a circle**: blocks at distinct positions `q l` on a circle, the block `0` at `0`,
each split of `S` having as a side the blocks at the positions of an arc `a < q l ≤ b`, are in a circular order for
`S`: listed by their positions, the block of rank `l` being `τ l`. -/
private theorem L33.exists_isBlockCircularOrder {m : ℕ} [NeZero m] {B : Fin m → Finset X} {S : Set (Split X)}
    (hcov : ∀ x, ∃ l, x ∈ B l) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (q : Fin m → ℕ)
    (hq : Function.Injective q) (hq0 : q 0 = 0)
    (harc : ∀ s ∈ S, ∃ a b : ℕ, (∃ l, a < q l ∧ q l ≤ b) ∧
      (univ.filter fun x => ∃ l, a < q l ∧ q l ≤ b ∧ x ∈ B l) ∈ s.val) :
    ∃ τ : Fin m ≃ Fin m, (∀ l, ((τ.symm l : Fin m) : ℕ) = (univ.filter fun j => q j < q l).card) ∧
      IsBlockCircularOrder B S τ := by
  set rank : Fin m → ℕ := fun l => (univ.filter fun j => q j < q l).card with hrank
  have hrank_lt : ∀ l, rank l < m := fun l => by
    refine lt_of_lt_of_le (card_lt_card ⟨subset_univ _, fun h => by simpa using h (mem_univ l)⟩) ?_
    simp
  have hinj : Function.Injective fun l => (⟨rank l, hrank_lt l⟩ : Fin m) := fun l l' hll' => by
    have h' : rank l = rank l' := congrArg Fin.val hll'
    by_contra hne
    rcases lt_or_gt_of_ne (hq.ne hne) with hlt | hlt
    · exact absurd h' (ne_of_lt ((L33.card_lt_card_iff q l (q l')).2 hlt))
    · exact absurd h' (ne_of_gt ((L33.card_lt_card_iff q l' (q l)).2 hlt))
  set ρ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨ρ.symm, fun l => by rw [Equiv.symm_symm]; rfl, fun s hs => ?_⟩
  obtain ⟨a, b, ⟨l₀, hl₀a, hl₀b⟩, hU⟩ := harc s hs
  -- the ranks below `a`, `b`
  set P := (univ.filter fun j => q j < a + 1).card
  set R := (univ.filter fun j => q j < b + 1).card
  have hP : ∀ l, P ≤ rank l ↔ a < q l := fun l => by
    rw [← not_lt, L33.card_lt_card_iff]; omega
  have hR : ∀ l, rank l < R ↔ q l ≤ b := fun l => by
    rw [L33.card_lt_card_iff]; omega
  have hblk : ∀ x l', x ∈ B (ρ.symm l') ↔ ∃ l, x ∈ B l ∧ rank l = l'.val := fun x l' => by
    constructor
    · intro hx
      exact ⟨_, hx, by rw [show rank (ρ.symm l') = (ρ (ρ.symm l')).val from rfl, Equiv.apply_symm_apply]⟩
    · rintro ⟨l, hx, hl⟩
      rwa [show ρ.symm l' = l from (Equiv.symm_apply_eq ρ).2 (Fin.ext hl.symm)]
  have hRm : R ≤ m := (card_le_univ _).trans (by simp)
  have hR1 : 1 ≤ R := by have := (hR l₀).2 hl₀b; omega
  rcases lt_or_eq_of_le hRm with hRlt | hReq
  · -- the arc avoids some block: the blocks of ranks `P, …, R - 1`
    refine ⟨P, R - 1, ?_, by omega, ?_⟩
    · have h1 := (hP l₀).2 hl₀a
      have h2 := (hR l₀).2 hl₀b
      omega
    · convert hU using 1
      ext x
      simp only [mem_filter, mem_univ, true_and, hblk]
      constructor
      · rintro ⟨l', h1, h2, l, hx, hl⟩
        exact ⟨l, (hP l).1 (hl ▸ h1), (hR l).1 (by omega), hx⟩
      · rintro ⟨l, h1, h2, hx⟩
        have := (hR l).2 h2
        exact ⟨⟨rank l, hrank_lt l⟩, (hP l).2 h1, by simp only; omega, l, hx, rfl⟩
  · -- the arc holds all blocks beyond `a`: the blocks of ranks `0, …, P - 1`, the other side
    have hall : ∀ l, q l ≤ b := fun l => by
      rw [← hR]
      rw [hReq]
      exact hrank_lt l
    have hP0 : 0 < P := card_pos.2 ⟨0, by simp [hq0]⟩
    have hPm : P < m := by
      refine lt_of_lt_of_le (card_lt_card ⟨subset_univ _, fun h => ?_⟩) (by simp)
      have := (mem_filter.1 (h (mem_univ l₀))).2
      omega
    refine ⟨0, P - 1, Nat.zero_le _, by omega, ?_⟩
    convert L33.compl_mem hU using 1
    ext x
    simp only [mem_filter, mem_univ, true_and, hblk, mem_compl]
    obtain ⟨lx, hlx⟩ := hcov x
    have huniq : ∀ l, x ∈ B l → l = lx := fun l hl =>
      by_contra fun hne => disjoint_left.1 (hdisj _ _ hne) hl hlx
    constructor
    · rintro ⟨l', -, h2, l, hx, hl⟩ ⟨l'', h1', -, hx'⟩
      rw [huniq l hx, ← huniq l'' hx'] at hl
      have := (hP l'').2 h1'
      omega
    · intro hno
      have hlx' : q lx ≤ a := by
        by_contra hlt
        exact hno ⟨lx, by omega, hall lx, hlx⟩
      have := (hP lx).not.2 (by omega)
      exact ⟨⟨rank lx, hrank_lt lx⟩, Nat.zero_le _, by simp only; omega, lx, hlx, rfl⟩

/-- **A dihedral order of positions** fixing the block `0`: the positions increase with the index, or decrease from
the block `1` on. -/
private theorem L33.strictMono_or_of_isDihedral {m : ℕ} [NeZero m] (q : Fin m → ℕ) (hq0 : q 0 = 0)
    {τ : Fin m ≃ Fin m} (hτ : ∀ l, ((τ.symm l : Fin m) : ℕ) = (univ.filter fun j => q j < q l).card)
    (hd : IsDihedral τ) : StrictMono q ∨ ∀ l l' : Fin m, l ≠ 0 → l < l' → q l' < q l := by
  have hτ0 : τ.symm 0 = 0 := Fin.ext (by rw [hτ, hq0]; simp)
  have hτ0' : τ 0 = 0 := by
    have := congrArg τ hτ0
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  have hrank : ∀ l l', q l < q l' ↔ (τ.symm l : ℕ) < τ.symm l' := fun l l' => by
    rw [hτ, hτ, L33.card_lt_card_iff]
  obtain ⟨r, hr | hr⟩ := hd
  · have hr0 : r = 0 := by rw [← hτ0', hr, zero_add]
    have hid : ∀ l, τ.symm l = l := fun l => by
      rw [Equiv.symm_apply_eq, hr, hr0, add_zero]
    exact Or.inl fun l l' hll' => (hrank l l').2 (by rw [hid, hid]; exact hll')
  · have hr0 : r = 0 := by rw [← hτ0', hr, sub_zero]
    have hneg : ∀ l, τ.symm l = -l := fun l => by
      rw [Equiv.symm_apply_eq, hr, hr0, zero_sub, neg_neg]
    refine Or.inr fun l l' hl hll' => (hrank l' l).2 ?_
    have hl' : l' ≠ 0 := fun h => by
      rw [h] at hll'
      exact absurd hll' (Fin.not_lt_zero l)
    rw [hneg, hneg, Fin.val_neg, Fin.val_neg, ite_eq_right hl, ite_eq_right hl']
    have := l'.isLt
    rw [Fin.lt_def] at hll'
    omega

/-! ### Lemma 33 -/

variable {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}

/-- The number of cycle splits of the cycle of `h` that separate `X_i = cycleBlock N h (b i)` from `X_{i+1}`, the
quantity of Lemma 32 (`lemma32_count`). -/
def cycleSepCount (N : RootedNetwork V E X) (h : V) {m : ℕ} [NeZero m] (b : Fin m → V) (i : Fin m) : ℕ :=
  (univ.filter fun s : Split X => IsCycleSplitAt N h s ∧
    ∃ A ∈ s.val, cycleBlock N h (b i) ⊆ A ∧ Disjoint (cycleBlock N h (b (i + 1))) A).card

section Lemma33

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V} (hC : IsMinusCycle N h)
  {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m) {b : Fin m → V} {P : Fin m → List (E × V)}
  {t : Fin m → E} (hO : CycleOrder N h m b P t)
include hN hBin hLevel hC hm h4 hO

/-- The separation counts of Lemma 32 are the gaps of an `m`-dart. -/
theorem cycleSepCount_eq_dartGap (i : Fin m) : cycleSepCount N h b i = dartGap m i :=
  lemma32_count hN hBin hLevel hC hm h4 hO i

/-- The cycle splits of one cycle form a circular split system: the taxa listed block by block, `X_0, X_1, …, X_{m-1}`,
are a circular ordering for them (`lemma32_order`). -/
theorem isCircular_setOf_isCycleSplitAt : IsCircular {s | IsCycleSplitAt N h s} := by
  obtain ⟨hne, hdisj, hcov, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  have hord := (lemma32_order hN hBin hLevel hC hm h4 hO).1
  -- the block of each taxon
  choose blk hblk using hcov
  have hblk_iff : ∀ x l, x ∈ cycleBlock N h (b l) ↔ blk x = l := fun x l =>
    ⟨fun hx => by_contra fun hne' => disjoint_left.1 (hdisj _ _ hne') (hblk x) hx, fun h => h ▸ hblk x⟩
  -- the taxa listed block by block
  set n := Fintype.card X
  let e := Fintype.equivFin X
  obtain ⟨f, hf⟩ : ∃ f : X → ℕ, ∀ x, f x = (blk x : ℕ) * n + e x := ⟨_, fun _ => rfl⟩
  have hf_lt : ∀ x (p : ℕ), f x < p * n ↔ (blk x : ℕ) < p := fun x p => by
    have he := (e x).isLt
    rw [hf]
    constructor
    · intro hx
      by_contra hp
      have : p * n ≤ (blk x : ℕ) * n := Nat.mul_le_mul_right n (by omega)
      omega
    · intro hp
      have : ((blk x : ℕ) + 1) * n ≤ p * n := Nat.mul_le_mul_right n hp
      rw [add_mul, one_mul] at this
      omega
  have hf_inj : Function.Injective f := fun x y hxy => by
    have hx := (e x).isLt
    have hy := (e y).isLt
    have hmod : f x % n = f y % n := by rw [hxy]
    rw [hf, hf, Nat.mul_comm _ n, Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy] at hmod
    exact e.injective (Fin.ext hmod)
  let rank : X → ℕ := fun x => (univ.filter fun y => f y < f x).card
  have hrank_lt : ∀ x, rank x < n := fun x =>
    card_lt_card ⟨subset_univ _, fun h => by simpa using h (mem_univ x)⟩
  have hrank_inj : Function.Injective fun x => (⟨rank x, hrank_lt x⟩ : Fin n) := fun x y hxy => by
    have hxy' : rank x = rank y := congrArg Fin.val hxy
    by_contra hne
    rcases lt_or_gt_of_ne (hf_inj.ne hne) with hlt | hlt
    · exact absurd hxy' (ne_of_lt ((L33.card_lt_card_iff f x (f y)).2 hlt))
    · exact absurd hxy' (ne_of_gt ((L33.card_lt_card_iff f y (f x)).2 hlt))
  have hbij : Function.Bijective fun x => (⟨rank x, hrank_lt x⟩ : Fin n) :=
    ⟨hrank_inj, ((Fintype.bijective_iff_injective_and_card _).2 ⟨hrank_inj, by simp [n]⟩).2⟩
  refine ⟨(Equiv.ofBijective _ hbij).symm, fun s hs => ?_⟩
  obtain ⟨p, q, hpq, hq, hside⟩ := hord s hs
  -- the blocks `p, …, q` are the taxa at the ranks `P, …, Q`
  set P := (univ.filter fun y => f y < p * n).card
  set Q := (univ.filter fun y => f y < (q + 1) * n).card
  obtain ⟨xq, hxq⟩ := hne ⟨q, by omega⟩
  obtain ⟨xl, hxl⟩ := hne ⟨m - 1, by omega⟩
  rw [hblk_iff] at hxq hxl
  have hmemP : ∀ x, P ≤ rank x ↔ p ≤ (blk x : ℕ) := fun x => by
    rw [← not_lt, L33.card_lt_card_iff, hf_lt, not_lt]
  have hmemQ : ∀ x, rank x < Q ↔ (blk x : ℕ) ≤ q := fun x => by
    rw [L33.card_lt_card_iff, hf_lt]
    omega
  refine ⟨P, Q - 1, ?_, ?_, ?_⟩
  · have h1 := (hmemP xq).2 (by rw [hxq]; exact hpq)
    have h2 := (hmemQ xq).2 (by rw [hxq])
    omega
  · have h2 := (hmemQ xq).2 (by rw [hxq])
    have : Q < n := by
      refine card_lt_card ⟨subset_univ _, fun hsub => ?_⟩
      have := (mem_filter.1 (hsub (mem_univ xl))).2
      rw [hf_lt, hxl, Fin.val_mk] at this
      omega
    omega
  · convert hside using 1
    ext x
    have h2 := (hmemQ xq).2 (by rw [hxq])
    simp only [orderInterval, mem_filter, mem_univ, true_and, Equiv.symm_symm, Equiv.ofBijective_apply,
      Equiv.refl_apply, hblk_iff]
    constructor
    · rintro ⟨h1, h2'⟩
      exact ⟨blk x, (hmemP x).1 h1, (hmemQ x).1 (by omega), rfl⟩
    · rintro ⟨l, hpl, hlq, rfl⟩
      exact ⟨(hmemP x).2 hpl, by have := (hmemQ x).2 hlq; omega⟩

/-- A taxon of `X_i` is in `X_0 ∪ ⋯ ∪ X_k` exactly when `i ≤ k`. -/
private theorem L33.mem_lowerUnion {i : Fin m} {x : X} (hx : x ∈ cycleBlock N h (b i)) (k : ℕ) :
    x ∈ lowerUnion (fun l => cycleBlock N h (b l)) k ↔ i.val ≤ k := by
  obtain ⟨-, hdisj, -, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  simp only [lowerUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, hxl⟩
    have : l = i := by_contra fun hne => disjoint_left.1 (hdisj _ _ hne) hxl hx
    exact this ▸ hl
  · exact fun hi => ⟨i, hi, hx⟩

/-- A taxon of `X_i` is in `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{k+1}` exactly when `i = 0` or `k < i`. -/
private theorem L33.mem_upperUnion {i : Fin m} {x : X} (hx : x ∈ cycleBlock N h (b i)) (k : ℕ) :
    x ∈ upperUnion (fun l => cycleBlock N h (b l)) k ↔ i.val = 0 ∨ k < i.val := by
  obtain ⟨-, hdisj, -, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  simp only [upperUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, hxl⟩
    have : l = i := by_contra fun hne => disjoint_left.1 (hdisj _ _ hne) hxl hx
    exact this ▸ hl
  · exact fun hi => ⟨i, hi, hx⟩

/-- Taxa of one block `X_l` are on the same side of every cycle split of the cycle. -/
private theorem L33.mem_iff_of_mem_block {l : Fin m} {x y : X} (hx : x ∈ cycleBlock N h (b l))
    (hy : y ∈ cycleBlock N h (b l)) {s : Split X} (hs : IsCycleSplitAt N h s) {A : Finset X} (hA : A ∈ s.val) :
    x ∈ A ↔ y ∈ A := by
  rcases (lemma32_splits hN hBin hLevel hC hm h4 hO s).1 hs with ⟨k, -, -, hk⟩ | ⟨k, -, -, hk⟩
  · rcases (L33.mem_iff hk).1 hA with rfl | rfl
    · rw [L33.mem_lowerUnion hN hBin hLevel hC hm h4 hO hx, L33.mem_lowerUnion hN hBin hLevel hC hm h4 hO hy]
    · rw [mem_compl, mem_compl, L33.mem_lowerUnion hN hBin hLevel hC hm h4 hO hx,
        L33.mem_lowerUnion hN hBin hLevel hC hm h4 hO hy]
  · rcases (L33.mem_iff hk).1 hA with rfl | rfl
    · rw [L33.mem_upperUnion hN hBin hLevel hC hm h4 hO hx, L33.mem_upperUnion hN hBin hLevel hC hm h4 hO hy]
    · rw [mem_compl, mem_compl, L33.mem_upperUnion hN hBin hLevel hC hm h4 hO hx,
        L33.mem_upperUnion hN hBin hLevel hC hm h4 hO hy]

/-- **The incompatibility graph on the cycle splits is connected**: every split (eq:s1) is incompatible with the split
`X_0 ∪ X_{m-1} | X_{m-2} ∪ ⋯ ∪ X_1` (eq:s2), every split (eq:s2) with the split `X_0 ∪ X_1 | X_2 ∪ ⋯ ∪ X_{m-1}`
(eq:s1), and these two with each other (`lemma32_compatible`). -/
private theorem L33.hubs : ∃ s₁ s₂ : Split X, IsCycleSplitAt N h s₁ ∧ IsCycleSplitAt N h s₂ ∧
    ¬ s₁.Compatible s₂ ∧ ∀ s, IsCycleSplitAt N h s → ¬ s.Compatible s₂ ∨ ¬ s.Compatible s₁ := by
  obtain ⟨hne, -, -, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  have hspl := lemma32_splits hN hBin hLevel hC hm h4 hO
  have hcomp := (lemma32_compatible hN hBin hLevel hC hm h4 hO).2.2.1
  obtain ⟨x₀, hx₀⟩ := hne 0
  obtain ⟨x₁, hx₁⟩ := hne ⟨1, by omega⟩
  obtain ⟨xl, hxl⟩ := hne ⟨m - 1, by omega⟩
  have hl₁ := L33.mem_lowerUnion hN hBin hLevel hC hm h4 hO hx₀ 1
  have hl₂ := L33.mem_lowerUnion hN hBin hLevel hC hm h4 hO hxl 1
  have hu₁ := L33.mem_upperUnion hN hBin hLevel hC hm h4 hO hx₀ (m - 2)
  have hu₂ := L33.mem_upperUnion hN hBin hLevel hC hm h4 hO hx₁ (m - 2)
  have h₁ : (lowerUnion (fun l => cycleBlock N h (b l)) 1).Nonempty := ⟨x₀, hl₁.2 (by simp)⟩
  have h₂ : (lowerUnion (fun l => cycleBlock N h (b l)) 1)ᶜ.Nonempty := ⟨xl, mem_compl.2 fun hx => by
    have := hl₂.1 hx; simp at this; omega⟩
  have h₃ : (upperUnion (fun l => cycleBlock N h (b l)) (m - 2)).Nonempty := ⟨x₀, hu₁.2 (Or.inl (by simp))⟩
  have h₄ : (upperUnion (fun l => cycleBlock N h (b l)) (m - 2))ᶜ.Nonempty := ⟨x₁, mem_compl.2 fun hx => by
    have := hu₂.1 hx; simp at this; omega⟩
  refine ⟨L33.mk _ h₁ h₂, L33.mk _ h₃ h₄, (hspl _).2 (Or.inl ⟨1, le_rfl, by omega, L33.mem_mk _ _⟩),
    (hspl _).2 (Or.inr ⟨m - 2, by omega, le_rfl, L33.mem_mk _ _⟩),
    (hcomp 1 (m - 2) le_rfl (by omega) (by omega) le_rfl _ _ (L33.mem_mk _ _) (L33.mem_mk _ _)).2 (by omega),
    fun s hs => ?_⟩
  rcases (hspl s).1 hs with ⟨i, hi, hi', hsi⟩ | ⟨j, hj, hj', hsj⟩
  · exact Or.inl ((hcomp i (m - 2) hi hi' (by omega) le_rfl _ _ hsi (L33.mem_mk _ _)).2 (by omega))
  · exact Or.inr fun hc => (hcomp 1 j le_rfl (by omega) hj hj' _ _ (L33.mem_mk _ _) hsj).2 (by omega)
      (L33.compatible_comm hc)

/-- **The incompatibility graph on the cycle splits is connected**, read on a relation: a relation `R` on splits,
symmetric, transitive through the splits of the cycle, and holding between incompatible splits of the cycle, holds
between any two splits of the cycle. Each split is related to the split (eq:s1) with index `1`, directly or through the
split (eq:s2) with index `m - 2` (`L33.hubs`). -/
theorem rel_of_isCycleSplitAt (R : Split X → Split X → Prop) (hsymm : ∀ s s', R s s' → R s' s)
    (htrans : ∀ s s' s'', IsCycleSplitAt N h s' → R s s' → R s' s'' → R s s'')
    (hinc : ∀ s s', IsCycleSplitAt N h s → IsCycleSplitAt N h s' → ¬ s.Compatible s' → R s s') {s s' : Split X}
    (hs : IsCycleSplitAt N h s) (hs' : IsCycleSplitAt N h s') : R s s' := by
  obtain ⟨s₁, s₂, hs₁, hs₂, h12, hhub⟩ := L33.hubs hN hBin hLevel hC hm h4 hO
  have key : ∀ s, IsCycleSplitAt N h s → R s s₁ := fun s hs => by
    rcases hhub s hs with hc | hc
    · exact htrans s s₂ s₁ hs₂ (hinc s s₂ hs hs₂ hc)
        (hinc s₂ s₁ hs₂ hs₁ fun h' => h12 (L33.compatible_comm h'))
    · exact hinc s s₁ hs hs₁ hc
  exact htrans s s₁ s' hs₁ (key s hs) (hsymm _ _ (key s' hs'))

/-- Every cycle split of the cycle is incompatible with another (`L33.hubs`): `S_c` is empty and `S_i` is all of
`𝒮(C)`. -/
private theorem L33.mem_incompatibleSplits {s : Split X} (hs : IsCycleSplitAt N h s) :
    s ∈ incompatibleSplits {s | IsCycleSplitAt N h s} := by
  obtain ⟨s₁, s₂, hs₁, hs₂, -, hhub⟩ := L33.hubs hN hBin hLevel hC hm h4 hO
  rcases hhub s hs with hc | hc
  · exact ⟨hs, s₂, hs₂, hc⟩
  · exact ⟨hs, s₁, hs₁, hc⟩

/-- **There are `2(m - 3)` splits associated to the cycle**: "by Lemma 32 there are `2(m - 3)` splits associated to
the cycle" (lines 1531-1532). The splits of the cycle are the splits (eq:s1), `1 ≤ i ≤ m - 3`, and (eq:s2),
`2 ≤ j ≤ m - 2` (`lemma32_splits`), which are pairwise distinct. -/
theorem ncard_setOf_isCycleSplitAt : {s | IsCycleSplitAt N h s}.ncard = 2 * (m - 3) := by
  obtain ⟨hne, -, -, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  have hspl := lemma32_splits hN hBin hLevel hC hm h4 hO
  have hlow := fun {i} {x} (hx : x ∈ cycleBlock N h (b i)) => L33.mem_lowerUnion hN hBin hLevel hC hm h4 hO hx
  have hup := fun {i} {x} (hx : x ∈ cycleBlock N h (b i)) => L33.mem_upperUnion hN hBin hLevel hC hm h4 hO hx
  set Lo := lowerUnion (fun l => cycleBlock N h (b l))
  set Up := upperUnion (fun l => cycleBlock N h (b l))
  obtain ⟨x₀, hx₀⟩ := hne 0
  obtain ⟨x₁, hx₁⟩ := hne ⟨1, by omega⟩
  have hx₀L : ∀ k, x₀ ∈ Lo k := fun k => (hlow hx₀ k).2 (by simp)
  have hx₀U : ∀ k, x₀ ∈ Up k := fun k => (hup hx₀ k).2 (Or.inl (by simp))
  -- the sides of the splits, indexed by `ℕ ⊕ ℕ`
  set g : ℕ ⊕ ℕ → Finset (Finset X) := Sum.elim (fun k => {Lo k, (Lo k)ᶜ}) (fun k => {Up k, (Up k)ᶜ})
  have hpair : ∀ {A A' : Finset X}, ({A, Aᶜ} : Finset (Finset X)) = {A', A'ᶜ} → A = A' ∨ A = A'ᶜ := fun h' => by
    have := h' ▸ mem_insert_self _ _
    rwa [mem_insert, mem_singleton] at this
  -- `Lo k` determines `k`, and so does `Up k`
  have hLinj : ∀ k k', k ≤ m - 3 → k' ≤ m - 3 → Lo k = Lo k' → k = k' := fun k k' hk hk' hkk' => by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · obtain ⟨y, hy⟩ := hne ⟨k', by omega⟩
      have h1 := (hlow hy k').2 le_rfl
      rw [← hkk', hlow hy] at h1
      simp at h1; omega
    · obtain ⟨y, hy⟩ := hne ⟨k, by omega⟩
      have h1 := (hlow hy k).2 le_rfl
      rw [hkk', hlow hy] at h1
      simp at h1; omega
  have hUinj : ∀ k k', 1 ≤ k → 1 ≤ k' → k ≤ m - 2 → k' ≤ m - 2 → Up k = Up k' → k = k' :=
    fun k k' hk1 hk1' hk hk' hkk' => by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · obtain ⟨y, hy⟩ := hne ⟨k', by omega⟩
      have h1 := (hup hy k).2 (Or.inr (by simp; omega))
      rw [hkk', hup hy] at h1
      simp at h1; omega
    · obtain ⟨y, hy⟩ := hne ⟨k, by omega⟩
      have h1 := (hup hy k').2 (Or.inr (by simp; omega))
      rw [← hkk', hup hy] at h1
      simp at h1; omega
  have hLU : ∀ k k', 1 ≤ k → 1 ≤ k' → Lo k ≠ Up k' ∧ Lo k ≠ (Up k')ᶜ := fun k k' hk hk' => by
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have h1 := (hlow hx₁ k).2 (by simpa using hk)
      rw [heq, hup hx₁] at h1
      simp at h1; omega
    · have h1 := hx₀L k
      rw [heq, mem_compl] at h1
      exact h1 (hx₀U k')
  have hinj : Set.InjOn g ↑((Icc 1 (m - 3)).disjSum (Icc 2 (m - 2))) := by
    rintro (k | k) hk (k' | k') hk' hkk' <;>
      simp only [mem_coe, inl_mem_disjSum, inr_mem_disjSum, mem_Icc] at hk hk' <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at hkk'
    · rcases hpair hkk' with h' | h'
      · rw [hLinj _ _ hk.2 hk'.2 h']
      · exact absurd (h' ▸ hx₀L _) (by rw [mem_compl]; exact not_not.2 (hx₀L _))
    · rcases hpair hkk' with h' | h'
      · exact absurd h' (hLU k k' hk.1 (by omega)).1
      · exact absurd h' (hLU k k' hk.1 (by omega)).2
    · rcases hpair hkk'.symm with h' | h'
      · exact absurd h' (hLU k' k hk'.1 (by omega)).1
      · exact absurd h' (hLU k' k hk'.1 (by omega)).2
    · rcases hpair hkk' with h' | h'
      · rw [hUinj _ _ (by omega) (by omega) hk.2 hk'.2 h']
      · exact absurd (h' ▸ hx₀U _) (by rw [mem_compl]; exact not_not.2 (hx₀U _))
  have himage : (univ.filter fun s : Split X => IsCycleSplitAt N h s).image Subtype.val =
      ((Icc 1 (m - 3)).disjSum (Icc 2 (m - 2))).image g := by
    ext T
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases (hspl s).1 hs with ⟨i, hi, hi', hsi⟩ | ⟨j, hj, hj', hsj⟩
      · exact ⟨.inl i, inl_mem_disjSum.2 (mem_Icc.2 ⟨hi, hi'⟩), (L33.val_eq hsi).symm⟩
      · exact ⟨.inr j, inr_mem_disjSum.2 (mem_Icc.2 ⟨hj, hj'⟩), (L33.val_eq hsj).symm⟩
    · rintro ⟨k | k, hk, rfl⟩ <;> simp only [inl_mem_disjSum, inr_mem_disjSum, mem_Icc] at hk
      · obtain ⟨y, hy⟩ := hne ⟨m - 1, by omega⟩
        have h₂ : (Lo k)ᶜ.Nonempty := ⟨y, mem_compl.2 fun h' => by
          have := (hlow hy k).1 h'; simp at this; omega⟩
        exact ⟨L33.mk _ ⟨x₀, hx₀L k⟩ h₂, (hspl _).2 (Or.inl ⟨k, hk.1, hk.2, L33.mem_mk _ _⟩), rfl⟩
      · have h₂ : (Up k)ᶜ.Nonempty := ⟨x₁, mem_compl.2 fun h' => by
          have := (hup hx₁ k).1 h'; simp at this; omega⟩
        exact ⟨L33.mk _ ⟨x₀, hx₀U k⟩ h₂, (hspl _).2 (Or.inr ⟨k, hk.1, hk.2, L33.mem_mk _ _⟩), rfl⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← card_image_of_injective _ Subtype.val_injective, himage,
    card_image_of_injOn hinj, card_disjSum, Nat.card_Icc, Nat.card_Icc]
  omega

/-- **Different blocks are separated by a cycle split**: "by Lemma 32 there exist splits separating any `X_i, X_j`,
`i ≠ j`" (lines 1536-1537): a split (eq:s1) with index between them, or for the pairs `X_0, X_1` and `X_{m-2},
X_{m-1}` a split (eq:s2). -/
private theorem L33.separated {i j : Fin m} (hij : i ≠ j) : ∃ s, IsCycleSplitAt N h s ∧ ∃ A ∈ s.val,
    (∀ x ∈ cycleBlock N h (b i), x ∈ A) ∧ ∀ y ∈ cycleBlock N h (b j), y ∉ A := by
  obtain ⟨hne, -, -, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  have hspl := lemma32_splits hN hBin hLevel hC hm h4 hO
  have hlow := fun {i} {x} (hx : x ∈ cycleBlock N h (b i)) => L33.mem_lowerUnion hN hBin hLevel hC hm h4 hO hx
  have hup := fun {i} {x} (hx : x ∈ cycleBlock N h (b i)) => L33.mem_upperUnion hN hBin hLevel hC hm h4 hO hx
  obtain ⟨x₀, hx₀⟩ := hne 0
  obtain ⟨x₁, hx₁⟩ := hne ⟨1, by omega⟩
  obtain ⟨xl, hxl⟩ := hne ⟨m - 1, by omega⟩
  -- the case `i < j`
  suffices key : ∀ i j : Fin m, i < j → ∃ s, IsCycleSplitAt N h s ∧ ∃ A ∈ s.val,
      (∀ x ∈ cycleBlock N h (b i), x ∈ A) ∧ ∀ y ∈ cycleBlock N h (b j), y ∉ A by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact key i j hlt
    · obtain ⟨s, hs, A, hA, hj, hi⟩ := key j i hlt
      exact ⟨s, hs, Aᶜ, L33.compl_mem hA, fun x hx => mem_compl.2 (hi x hx), fun y hy h' => mem_compl.1 h' (hj y hy)⟩
  intro i j hlt
  rw [Fin.lt_def] at hlt
  have hjm := j.isLt
  by_cases hcase : i.val ≤ m - 3 ∧ 2 ≤ j.val
  · -- the split (eq:s1) with index `max i 1`
    set k := max i.val 1
    have h₂ : (lowerUnion (fun l => cycleBlock N h (b l)) k)ᶜ.Nonempty := ⟨xl, mem_compl.2 fun h' => by
      have := (hlow hxl k).1 h'; simp at this; omega⟩
    refine ⟨_, (hspl _).2 (Or.inl ⟨k, le_max_right _ _, by omega, L33.mem_mk ⟨x₀, (hlow hx₀ k).2 (by simp)⟩ h₂⟩),
      _, L33.mem_mk _ _, fun x hx => (hlow hx k).2 (le_max_left _ _), fun y hy h' => ?_⟩
    have := (hlow hy k).1 h'
    omega
  · by_cases hj2 : j.val < 2
    · -- `X_0`, `X_1`: the split (eq:s2) with index `2`
      have h₂ : (upperUnion (fun l => cycleBlock N h (b l)) 2)ᶜ.Nonempty := ⟨x₁, mem_compl.2 fun h' => by
        have := (hup hx₁ 2).1 h'; simp at this⟩
      refine ⟨_, (hspl _).2 (Or.inr ⟨2, le_rfl, by omega, L33.mem_mk ⟨x₀, (hup hx₀ 2).2 (by simp)⟩ h₂⟩),
        _, L33.mem_mk _ _, fun x hx => (hup hx 2).2 (Or.inl (by omega)), fun y hy h' => ?_⟩
      have := (hup hy 2).1 h'
      omega
    · -- `X_{m-2}`, `X_{m-1}`: the split (eq:s2) with index `m - 2`, by its other side
      have h₂ : (upperUnion (fun l => cycleBlock N h (b l)) (m - 2))ᶜ.Nonempty := ⟨x₁, mem_compl.2 fun h' => by
        have := (hup hx₁ (m - 2)).1 h'; simp at this; omega⟩
      refine ⟨_, (hspl _).2 (Or.inr ⟨m - 2, by omega, le_rfl,
        L33.mem_mk ⟨x₀, (hup hx₀ (m - 2)).2 (by simp)⟩ h₂⟩), _, L33.compl_mem (L33.mem_mk _ _),
        fun x hx => mem_compl.2 fun h' => ?_, fun y hy h' => mem_compl.1 h' ((hup hy (m - 2)).2 (Or.inr (by omega)))⟩
      have := (hup hx (m - 2)).1 h'
      omega

/-- **One blob**: all edges of a frontier-minimal splits graph for `𝒮(C)` are in one blob. The frontier edges of two
incompatible splits are in one blob (Proposition 30 (3)), and the incompatibility graph on `𝒮(C)` is connected
(`L33.hubs`); an edge of the colour `s` lies on a cycle with a frontier edge of the colour `s`
(`L33.onCommonCycle`). -/
private theorem L33.inSameBlob {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    {D : G.PlaneDrawing} (hmin : IsFrontierMinimal {s | IsCycleSplitAt N h s} G σ lab D) :
    ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, InSameBlob G e f := by
  have hS := isCircular_setOf_isCycleSplitAt hN hBin hLevel hC hm h4 hO
  have hO' := hmin.1
  have hP := proposition30 hS hmin
  have hinc := fun {s} (hs : IsCycleSplitAt N h s) => L33.mem_incompatibleSplits hN hBin hLevel hC hm h4 hO hs
  obtain ⟨s₁, s₂, hs₁, hs₂, h12, hhub⟩ := L33.hubs hN hBin hLevel hC hm h4 hO
  obtain ⟨g₁, hg₁, hσg₁⟩ := exists_mem_frontierEdges hO' (s := s₁) hs₁
  obtain ⟨g₂, hg₂, hσg₂⟩ := exists_mem_frontierEdges hO' (s := s₂) hs₂
  -- the frontier edges are in the blob of `g₁`
  have hfr : ∀ e ∈ D.frontierEdges, InSameBlob G e g₁ := fun e he => by
    have hσe : IsCycleSplitAt N h (σ e) := L33.color_mem hO' he.1
    rcases hhub _ hσe with hc | hc
    · exact (hP.pair _ (hinc hσe) _ (hinc hs₂) hc e he rfl g₂ hg₂ hσg₂).trans
        (hP.pair _ (hinc hs₂) _ (hinc hs₁) (fun h' => h12 (L33.compatible_comm h')) g₂ hg₂ hσg₂ g₁ hg₁ hσg₁)
    · exact hP.pair _ (hinc hσe) _ (hinc hs₁) hc e he rfl g₁ hg₁ hσg₁
  -- every edge is on a cycle with a frontier edge of its colour
  have hall : ∀ e ∈ G.edgeSet, InSameBlob G e g₁ := fun e he => by
    obtain ⟨f, hf, hσf⟩ := exists_mem_frontierEdges hO' (s := σ e) (L33.color_mem hO' he)
    by_cases hef : e = f
    · exact hef ▸ hfr f hf
    · exact (Relation.TransGen.single (L33.onCommonCycle hO' he hf.1 hσf.symm hef)).trans (hfr f hf)
  exact fun e he f hf => (hall e he).trans (L33.inSameBlob_symm (hall f hf))

/-- **A split separating `X_i` from `X_{i+1}` colours an edge of the frontier path between them**: "any split
separating `X_i` and `X_{i+1}` labels at least one edge in any frontier path between them" (lines 1537-1539), and the
splits are different colours, so the number of edges from the vertex `q i` of `X_i` to the vertex of `X_{i+1}` (at
`q (i + 1)`, or at the end of the cycle for `i = m - 1`) is at least the number of splits separating them. -/
private theorem L33.cycleSepCount_le {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X}
    {lab : X → W} {D : G.PlaneDrawing} (hO' : IsOuterLabelledPlanarSplitsGraph {s | IsCycleSplitAt N h s} G σ lab D)
    {w : W} (c : G.Walk w w) (q : Fin m → ℕ) (hq : StrictMono q) (hq0 : q 0 = 0) (hqL : ∀ l, q l < c.length)
    (hv : ∀ l, ∀ x ∈ cycleBlock N h (b l), c.getVert (q l) = lab x) (i : Fin m) :
    cycleSepCount N h b i ≤ (if i.val + 1 < m then q (i + 1) else c.length) - q i := by
  obtain ⟨hne, -, -, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  set nxt := if i.val + 1 < m then q (i + 1) else c.length with hnxt_def
  have hle : q i ≤ nxt := by
    rw [hnxt_def]
    split_ifs with h'
    · refine (hq (Fin.lt_def.2 ?_)).le
      rw [L33.val_add_one, ite_eq_left h']
      omega
    · exact (hqL i).le
  have hnxtL : nxt ≤ c.length := by
    rw [hnxt_def]
    split_ifs
    · exact (hqL _).le
    · exact le_rfl
  have hnxt : ∀ x ∈ cycleBlock N h (b (i + 1)), c.getVert nxt = lab x := fun x hx => by
    rw [hnxt_def]
    split_ifs with h'
    · exact hv _ x hx
    · have hi0 : i + 1 = 0 := Fin.ext (by rw [L33.val_add_one, ite_eq_right h', Fin.val_zero])
      rw [hi0] at hx
      rw [SimpleGraph.Walk.getVert_length, ← hv 0 x hx, hq0, SimpleGraph.Walk.getVert_zero]
  have hsub : (univ.filter fun s : Split X => IsCycleSplitAt N h s ∧
      ∃ A ∈ s.val, cycleBlock N h (b i) ⊆ A ∧ Disjoint (cycleBlock N h (b (i + 1))) A) ⊆
      (Ico (q i) nxt).image fun k => σ s(c.getVert k, c.getVert (k + 1)) := by
    intro s hs
    obtain ⟨hs, A, hA, hiA, hdA⟩ := (mem_filter.1 hs).2
    rw [mem_image]
    by_contra hno
    push Not at hno
    have hr := L33.reachable_getVert (τ := σ) (k := s) c hle hnxtL fun l hl hl' => hno l (mem_Ico.2 ⟨hl, hl'⟩)
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨y, hy⟩ := hne (i + 1)
    rw [hv i x hx, hnxt y hy] at hr
    obtain ⟨A', hA', hsep⟩ := L33.separates hO' (s := s) hs
    have hxy := (hsep x y).1 hr
    have hxA := hiA hx
    have hyA : y ∉ A := disjoint_left.1 hdA hy
    rcases (L33.mem_iff hA).1 hA' with rfl | rfl
    · exact hyA (hxy.1 hxA)
    · exact (mem_compl.1 (hxy.2 (mem_compl.2 hyA))) hxA
  calc cycleSepCount N h b i ≤ ((Ico (q i) nxt).image fun k => σ s(c.getVert k, c.getVert (k + 1))).card :=
        card_le_card hsub
    _ ≤ (Ico (q i) nxt).card := card_image_le
    _ = nxt - q i := Nat.card_Ico _ _

/-- **Lemma 33** (`lem:4cyclemdart`): "With notation as in Lemma 32, a frontier-minimal splits graph for the cycle
splits `𝒮(C)` arising from a single cycle `C` of size `m ≥ 4` in `N⁻` forms a single blob whose frontier is a cycle of
size `4(m - 3)`. Moreover, there are distinct vertices labelled in circular order by `X_0, X_1, …, X_{m-1}` along the
frontier, with the number of edges between labels `X_i, X_{i+1}` equal to the number of splits in `𝒮(C)` that separate
`X_i, X_{i+1}`" (lines 1516-1523): all edges are in one blob, and the frontier edges are those of a cycle `c` of length
`4(m - 3)`, on which the taxa of `X_i` label the vertex at `∑_{j < i}` of the counts from the start.

Departure from the paper, at two steps of its proof (see the module docstring). Its first step, that two splits of the
cycle are incompatible or both incompatible with a third, is false as printed for `m ≥ 5`, and is replaced by the
connectedness of the incompatibility graph on `𝒮(C)` (`rel_of_isCycleSplitAt`). Its last step, "This then implies that
the `X_i` must be in order along the frontier" (lines 1539-1540), has a gap: the lower bounds on the frontier paths do
not give the order (for `m = 5`, the positions `0, 2, 7, 4, 6` on a frontier of `8` edges meet them out of order). The
order comes from the two frontier edges of each split, which cut the frontier into two arcs holding its sides, and the
uniqueness of the circular ordering in Lemma 32 (`lemma32_order`). That the frontier is a cycle and that the taxa of one
block label one vertex are steps the paper leaves implicit; the arguments for them are the formalization's. -/
theorem lemma33 {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}
    (hmin : IsFrontierMinimal {s | IsCycleSplitAt N h s} G σ lab D) :
    (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, InSameBlob G e f) ∧
      ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ (∀ e, e ∈ c.edges ↔ e ∈ D.frontierEdges) ∧ c.length = 4 * (m - 3) ∧
        ∀ i : Fin m, ∀ x ∈ cycleBlock N h (b i),
          c.getVert (∑ j ∈ univ.filter (· < i), cycleSepCount N h b j) = lab x := by
  classical
  set S := {s | IsCycleSplitAt N h s} with hS_def
  have hS : IsCircular S := isCircular_setOf_isCycleSplitAt hN hBin hLevel hC hm h4 hO
  have hO' := hmin.1
  have hP := proposition30 hS hmin
  obtain ⟨hne, hdisj, hcov, -⟩ := lemma32_blocks hN hBin hLevel hC hm h4 hO
  have hblob := L33.inSameBlob hN hBin hLevel hC hm h4 hO hmin
  refine ⟨hblob, ?_⟩
  -- the blob is 2-connected, so its frontier is a cycle
  obtain ⟨s₁, -, hs₁, -⟩ := L33.hubs hN hBin hLevel hC hm h4 hO
  obtain ⟨g, hg, -⟩ := exists_mem_frontierEdges hO' (s := s₁) hs₁
  obtain ⟨g', ⟨u₀, c₀, hc₀, -, -⟩, -⟩ := Relation.TransGen.head'_iff.1 (hblob g hg.1 g hg.1)
  obtain ⟨u, c, hc, hbd⟩ :=
    D.exists_isCycle_boundary_eq (L33.isTwoConnected hO'.splitNetwork.connected hc₀ hblob) D.outerFace_mem_faces
  have hedges : ∀ e, e ∈ c.edges ↔ e ∈ D.frontierEdges := fun e => by
    rw [SimpleGraph.PlaneDrawing.frontierEdges_eq_edgeSet_boundary, hbd, SimpleGraph.Walk.mem_edges_toSubgraph]
  have hverts : ∀ w, w ∈ c.support ↔ w ∈ D.frontierVerts := fun w => by
    have hw : w ∈ (D.boundary D.outerFace).verts ↔ w ∈ D.frontierVerts := Iff.rfl
    rw [← hw, hbd, SimpleGraph.Walk.verts_toSubgraph]
    rfl
  -- with `|S_c| + 2|S_i| = 4(m - 3)` edges
  have hlen : c.length = 4 * (m - 3) := by
    have hcount := ncard_frontierEdges_of_isFrontierMinimal hS hmin
    have hc_empty : compatibleSplits S = ∅ := Set.eq_empty_of_forall_notMem fun s ⟨hs, hall⟩ => by
      obtain ⟨-, t, ht, hst⟩ := L33.mem_incompatibleSplits hN hBin hLevel hC hm h4 hO hs
      exact hst (hall t ht)
    have hi_eq : incompatibleSplits S = S := Set.Subset.antisymm (fun s hs => hs.1)
      fun s hs => L33.mem_incompatibleSplits hN hBin hLevel hC hm h4 hO hs
    have hfr : D.frontierEdges = ↑c.edges.toFinset := by
      ext e
      rw [mem_coe, List.mem_toFinset, hedges]
    rw [hc_empty, hi_eq, Set.ncard_empty, zero_add, ncard_setOf_isCycleSplitAt hN hBin hLevel hC hm h4 hO, hfr,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.isTrail.edges_nodup,
      SimpleGraph.Walk.length_edges] at hcount
    rw [hcount]
    ring
  -- the vertices of the blocks
  choose x₀ hx₀ using hne
  have hsame : ∀ l, ∀ x ∈ cycleBlock N h (b l), lab x = lab (x₀ l) := fun l x hx =>
    L33.lab_eq hO' fun s hs A hA => L33.mem_iff_of_mem_block hN hBin hLevel hC hm h4 hO hx (hx₀ l) hs hA
  have hv0 : lab (x₀ 0) ∈ c.support := (hverts _).2 (hO'.outerLabelled _)
  -- the frontier cycle from the vertex of `X_0`
  set c₁ := c.rotate _ hv0
  have hc₁ : c₁.IsCycle := hc.rotate hv0
  have hedges₁ : ∀ e, e ∈ c₁.edges ↔ e ∈ D.frontierEdges := fun e => by
    rw [(c.rotate_edges _ hv0).mem_iff, hedges]
  have hlen₁ : c₁.length = 4 * (m - 3) := by rw [SimpleGraph.Walk.length_rotate, hlen]
  have hL : 0 < c₁.length := by have := hc₁.three_le_length; omega
  -- the positions of the blocks along it, distinct since different blocks are separated
  have hpos : ∀ l, ∃ k < c₁.length, c₁.getVert k = lab (x₀ l) := fun l => by
    obtain ⟨k, hk, hkL⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1
      ((SimpleGraph.Walk.mem_support_rotate_iff c _ hv0).2 ((hverts _).2 (hO'.outerLabelled (x₀ l))))
    rcases lt_or_eq_of_le hkL with hlt | heq
    · exact ⟨k, hlt, hk⟩
    · refine ⟨0, hL, ?_⟩
      rw [← hk, heq, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  choose q hqL hqv using hpos
  have hq0 : q 0 = 0 := hc₁.getVert_injOn' (hqL 0) hL (by rw [hqv, SimpleGraph.Walk.getVert_zero])
  have hqinj : Function.Injective q := fun l l' hll' => by
    by_contra hne'
    obtain ⟨s, hs, A, hA, hl, hl'⟩ := L33.separated hN hBin hLevel hC hm h4 hO hne'
    obtain ⟨A', hA', hsep⟩ := L33.separates hO' (s := s) hs
    have heq : lab (x₀ l) = lab (x₀ l') := (hqv l).symm.trans ((congrArg c₁.getVert hll').trans (hqv l'))
    have hxy := (hsep (x₀ l) (x₀ l')).1 (by rw [heq])
    rcases (L33.mem_iff hA).1 hA' with rfl | rfl
    · exact hl' _ (hx₀ l') (hxy.1 (hl _ (hx₀ l)))
    · exact (mem_compl.1 (hxy.2 (mem_compl.2 (hl' _ (hx₀ l'))))) (hl _ (hx₀ l))
  -- each cycle split has its two frontier edges at positions `a < b`, the blocks between them a side
  have harc : ∀ s ∈ S, ∃ a a', (∃ l, a < q l ∧ q l ≤ a') ∧
      (univ.filter fun x => ∃ l, a < q l ∧ q l ≤ a' ∧ x ∈ cycleBlock N h (b l)) ∈ s.val := fun s hs => by
    have h2 := (hP.incompatible s (L33.mem_incompatibleSplits hN hBin hLevel hC hm h4 hO hs)).1
    have h2' : {f | f ∈ c₁.edges ∧ σ f = s}.ncard = 2 := by
      have hset : {f | f ∈ c₁.edges ∧ σ f = s} = {f | f ∈ D.frontierEdges ∧ σ f = s} := by
        ext f
        simp only [Set.mem_ofPred_eq, hedges₁]
      rw [hset, h2]
    obtain ⟨a, a', haa', ha'L, hk⟩ := L33.exists_two_positions hc₁ h2'
    exact ⟨a, a', L33.arc hO' hcov hdisj c₁ q (fun l => (hqL l).le)
      (fun l x hx => by rw [hqv, hsame l x hx]) hs haa' ha'L hk⟩
  -- the blocks are in a circular order along it, the order `X_0, …, X_{m-1}` up to reflection (Lemma 32)
  obtain ⟨τ, hτ, hτord⟩ := L33.exists_isBlockCircularOrder hcov hdisj q hqinj hq0 harc
  have hdih := (lemma32_order hN hBin hLevel hC hm h4 hO).2 τ hτord
  obtain ⟨c₂, hc₂, hedges₂, hlen₂, q', hq', hq'0, hq'L, hq'v⟩ : ∃ c₂ : G.Walk (lab (x₀ 0)) (lab (x₀ 0)),
      c₂.IsCycle ∧ (∀ e, e ∈ c₂.edges ↔ e ∈ D.frontierEdges) ∧ c₂.length = 4 * (m - 3) ∧
      ∃ q' : Fin m → ℕ, StrictMono q' ∧ q' 0 = 0 ∧ (∀ l, q' l < c₂.length) ∧
        ∀ l, c₂.getVert (q' l) = lab (x₀ l) := by
    rcases L33.strictMono_or_of_isDihedral q hq0 hτ hdih with hmono | hanti
    · exact ⟨c₁, hc₁, hedges₁, hlen₁, q, hmono, hq0, hqL, hqv⟩
    · -- the reverse direction
      have hpos' : ∀ l, l ≠ 0 → 0 < q l := fun l hl => by
        rcases Nat.eq_zero_or_pos (q l) with h0 | h0
        · exact absurd (hqinj (h0.trans hq0.symm)) hl
        · exact h0
      refine ⟨c₁.reverse, hc₁.reverse, fun e => by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, hedges₁],
        by rw [SimpleGraph.Walk.length_reverse, hlen₁], fun l => if l = 0 then 0 else c₁.length - q l, ?_,
        by simp, fun l => ?_, fun l => ?_⟩
      · intro l l' hll'
        have hl' : l' ≠ 0 := fun h' => absurd (h' ▸ hll') (Fin.not_lt_zero l)
        simp only [hl', ite_false]
        have := hqL l'
        by_cases hl : l = 0
        · simp only [hl, ite_true]
          omega
        · simp only [hl, ite_false]
          have := hanti l l' hl hll'
          have := hqL l
          omega
      · simp only [SimpleGraph.Walk.length_reverse]
        split_ifs with hl
        · exact hL
        · have := hpos' l hl
          omega
      · rw [SimpleGraph.Walk.getVert_reverse]
        dsimp only
        split_ifs with hl
        · subst hl
          rw [Nat.sub_zero, SimpleGraph.Walk.getVert_length]
        · rw [Nat.sub_sub_self (hqL l).le, hqv]
  -- the separation counts sum to `4(m - 3)`, so each gap is the count
  refine ⟨lab (x₀ 0), c₂, hc₂, hedges₂, hlen₂, fun i x hx => ?_⟩
  have hsum : ∑ i, cycleSepCount N h b i = c₂.length := by
    rw [hlen₂, ← sum_dartGap h4, dartPos, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => cycleSepCount_eq_dartGap hN hBin hLevel hC hm h4 hO i
  have hv' : ∀ l, ∀ x ∈ cycleBlock N h (b l), c₂.getVert (q' l) = lab x := fun l x hx => by
    rw [hq'v, hsame l x hx]
  rw [← L33.eq_sum_of_le _ q' hsum hq' hq'0 hq'L
    (L33.cycleSepCount_le hN hBin hLevel hC hm h4 hO hO' c₂ q' hq' hq'0 hq'L hv') i, hv' i x hx]

/-- **Lemma 33 as an `m`-dart** (`lem:4cyclemdart`): the frontier of a frontier-minimal splits graph for `𝒮(C)` is the
frontier of an `m`-dart whose corners are labelled by `X_0, …, X_{m-1}`, the point by the taxa below the hybrid node.
For `m = 4` it is a 4-cycle ("if `m = 4`, this lemma indicates that a frontier-minimal splits graph for the splits
associated to `C` is also a 4-cycle, that is, the undirected version of the cycle", lines 1552-1554). From `lemma33` and
`cycleSepCount_eq_dartGap`. -/
theorem lemma33_isDartFrontier {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    {D : G.PlaneDrawing} (hmin : IsFrontierMinimal {s | IsCycleSplitAt N h s} G σ lab D) :
    ∃ u, ∃ c : G.Walk u u, ∃ κ : Fin m → W, IsDartFrontier c m κ ∧ (∀ e, e ∈ c.edges ↔ e ∈ D.frontierEdges) ∧
      ∀ i : Fin m, ∀ x ∈ cycleBlock N h (b i), κ i = lab x := by
  obtain ⟨-, u, c, hc, hedges, hlen, hlab⟩ := lemma33 hN hBin hLevel hC hm h4 hO hmin
  refine ⟨u, c, fun i => c.getVert (dartPos m i), ⟨hc, by rw [hlen, sum_dartGap h4], fun i => rfl⟩, hedges,
    fun i x hx => ?_⟩
  dsimp only
  rw [← hlab i x hx, L33.sum_filter_lt, dartPos]
  refine congrArg c.getVert (sum_congr rfl fun k hk => ?_)
  have hk' : k < m := lt_trans (mem_range.1 hk) i.isLt
  rw [dite_eq_left hk', cycleSepCount_eq_dartGap hN hBin hLevel hC hm h4 hO]

end Lemma33

end Nanuq
