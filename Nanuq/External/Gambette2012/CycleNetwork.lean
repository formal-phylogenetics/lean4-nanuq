module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-!
# The cycle network and the caterpillar

The forward direction of Theorem 2 of Gambette, Berry, Paul 2012 attaches the taxa to a cycle in a circular order. Here
are the graphs of its proof, on `n` taxa with `n ≥ 4`:

* `cycleNet n`, on `2n` vertices: the cycle `0, 1, …, n - 1`, and the vertex `i + n` hanging from `i`. Its vertices on
  the cycle have degree `3` and the others degree `1` (`cycleNet_degree_lt`, `cycleNet_degree_ge`); without the edge
  from `n - 1` to `0` it is a tree (`isTree_cycleNet_delete`); the edges of the cycle are not bridges
  (`cycleNet_not_isBridge_succ`, `cycleNet_not_isBridge_last`) and the hanging edges are.
* `caterpillar n`, on `2n - 2` vertices: the path `n, n + 1, …, 2n - 3` of its inner vertices, with the leaves
  `0, …, n - 1` hanging in order, two at each end. It is a tree with vertices of degree `3` or `1`
  (`isTree_caterpillar`, `caterpillar_degree_lt`, `caterpillar_degree_ge`), and the edge after the first `m` leaves
  separates them from the others (`caterpillar_split`).
* `catMap n p`: the map of the vertices of the cycle network onto those of the caterpillar, for the order of the cycle
  rotated to start at `p`. Its fibers are connected (`catMap_fiber`), and each edge of the caterpillar comes from an
  edge of the network (`catMap_lift`): the caterpillar is contained in the cycle network.

The tools: `reachable_fin_chain` (walking along consecutive vertices), `isBridge_of_invariant` (an edge is a bridge if a
property of the vertices changes across it and across no other edge), `isBridge_of_unique` (the edge of a vertex of
degree `1`), `connected_induce_of_star`, `degree_eq_one_of`, `degree_eq_three_of`.
-/

@[expose] public noncomputable section

open scoped Classical

namespace External.Gambette2012

/-- `omega` after reducing the values of explicit elements of `Fin`. -/
local macro "fin_omega" : tactic =>
  `(tactic| ((try simp only [Fin.val_mk, true_and, and_true, true_or, or_true]) <;> omega))

variable {V : Type*}

/-! ### Tools -/

/-- Walking along consecutive vertices `off + k` of `Fin N`. -/
theorem reachable_fin_chain {N : ℕ} {H : SimpleGraph (Fin N)} (off lo hi : ℕ) (hle : lo ≤ hi)
    (h : ∀ k, lo ≤ k → k < hi → ∀ a b : Fin N, a.val = off + k → b.val = off + k + 1 → H.Adj a b) :
    ∀ a b : Fin N, a.val = off + lo → b.val = off + hi → H.Reachable a b := by
  induction hi, hle using Nat.le_induction with
  | base =>
    intro a b ha hb
    rw [Fin.ext (ha.trans hb.symm)]
  | succ hi hle ih =>
    intro a b ha hb
    have hb' : off + hi < N := by have := b.isLt; omega
    exact (ih (fun k h₁ h₂ => h k h₁ (by omega)) a ⟨off + hi, hb'⟩ ha rfl).trans
      (h hi hle (by omega) _ b rfl hb).reachable

/-- A property of the vertices that no edge changes is the same at the two ends of a walk. -/
theorem iff_of_reachable {H : SimpleGraph V} (c : V → Prop) (hc : ∀ a b, H.Adj a b → (c a ↔ c b))
    {u w : V} (h : H.Reachable u w) : c u ↔ c w := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hc _ _ hab)

/-- An edge across which a property of the vertices changes, and across no other edge, is a bridge. -/
theorem isBridge_of_invariant {G : SimpleGraph V} {a b : V} (c : V → Prop) (hab : c a ↔ ¬ c b)
    (hc : ∀ x y, G.Adj x y → s(x, y) ≠ s(a, b) → (c x ↔ c y)) : G.IsBridge s(a, b) := by
  rw [SimpleGraph.isBridge_iff]
  intro h
  have := iff_of_reachable c (fun x y hxy => by
    rw [SimpleGraph.deleteEdges_adj] at hxy
    exact hc x y hxy.1 hxy.2) h
  tauto

/-- A vertex with no neighbour reaches only itself. -/
theorem eq_of_reachable_of_isolated {H : SimpleGraph V} {u w : V} (hu : ∀ y, ¬ H.Adj u y)
    (h : H.Reachable u w) : w = u := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  rcases h.cases_head with h | ⟨c, hc, -⟩
  · exact h.symm
  · exact absurd hc (hu c)

/-- The edge of a vertex with a single neighbour is a bridge. -/
theorem isBridge_of_unique {G : SimpleGraph V} {ℓ w : V} (hw : G.Adj ℓ w) (h : ∀ y, G.Adj ℓ y → y = w) :
    G.IsBridge s(ℓ, w) := by
  rw [SimpleGraph.isBridge_iff]
  intro hr
  have := eq_of_reachable_of_isolated (fun y hy => by
    rw [SimpleGraph.deleteEdges_adj] at hy
    exact hy.2 (by rw [h y hy.1]; rfl)) hr
  exact hw.ne this.symm

/-- A set with a vertex adjacent to all its other vertices is connected. -/
theorem connected_induce_of_star {G : SimpleGraph V} {s : Set V} {c : V} (hc : c ∈ s)
    (h : ∀ w ∈ s, w = c ∨ G.Adj c w) : (G.induce s).Connected := by
  have : Nonempty s := ⟨⟨c, hc⟩⟩
  have key : ∀ x : s, (G.induce s).Reachable ⟨c, hc⟩ x := fun x => by
    rcases h x x.2 with hx | hx
    · have : x = ⟨c, hc⟩ := Subtype.ext hx
      rw [this]
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2 hx)
  exact SimpleGraph.Connected.mk fun x y => (key x).symm.trans (key y)

/-- Two elements of `Fin N` with distinct values are distinct. -/
theorem mk_ne_mk {N a b : ℕ} {ha : a < N} {hb : b < N} (h : a ≠ b) : (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ :=
  fun e => h (congrArg Fin.val e)

/-- The degree of a vertex is the number of its neighbours. -/
theorem degree_eq_ncard (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = (G.neighborSet v).ncard := by
  rw [← G.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- A vertex with a single neighbour `a` has degree `1`. -/
theorem degree_eq_one_of {G : SimpleGraph V} {v a : V} {_ : Fintype (G.neighborSet v)}
    (h : ∀ w, G.Adj v w ↔ w = a) : G.degree v = 1 := by
  rw [degree_eq_ncard, Set.ncard_eq_one]
  exact ⟨a, Set.ext fun w => h w⟩

/-- A vertex with three distinct neighbours `a, b, c` and no other has degree `3`. -/
theorem degree_eq_three_of {G : SimpleGraph V} {v a b c : V} {_ : Fintype (G.neighborSet v)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : ∀ w, G.Adj v w ↔ w = a ∨ w = b ∨ w = c) :
    G.degree v = 3 := by
  rw [degree_eq_ncard, Set.ncard_eq_three]
  exact ⟨a, b, c, hab, hac, hbc, Set.ext fun w => h w⟩

/-! ### The cycle network -/

/-- The cycle `0, 1, …, n - 1` of the cycle network, and the vertex `i + n` hanging from `i`. -/
def cycleRel (n : ℕ) (a b : Fin (n + n)) : Prop :=
  (b.val + 1 = a.val ∧ a.val < n) ∨ (a.val = 0 ∧ b.val + 1 = n) ∨ (a.val < n ∧ b.val = a.val + n)

/-- The cycle network on `2n` vertices. -/
def cycleNet (n : ℕ) : SimpleGraph (Fin (n + n)) := SimpleGraph.fromRel (cycleRel n)

/-- The edges of the cycle network, in the values of the vertices. -/
theorem cycleNet_adj {n : ℕ} {a b : Fin (n + n)} :
    (cycleNet n).Adj a b ↔ a.val ≠ b.val ∧
      ((b.val + 1 = a.val ∧ a.val < n) ∨ (a.val = 0 ∧ b.val + 1 = n) ∨ (a.val < n ∧ b.val = a.val + n) ∨
        (a.val + 1 = b.val ∧ b.val < n) ∨ (b.val = 0 ∧ a.val + 1 = n) ∨ (b.val < n ∧ a.val = b.val + n)) := by
  rw [cycleNet, SimpleGraph.fromRel_adj, cycleRel, cycleRel, Ne, Fin.ext_iff]
  tauto

/-- The edge of the cycle from `n - 1` to `0`. -/
def lastEdge (n : ℕ) (hn : 0 < n) : Sym2 (Fin (n + n)) := s(⟨n - 1, by omega⟩, ⟨0, by omega⟩)

theorem sym2_eq_iff_val {N : ℕ} {a b c d : Fin N} :
    s(a, b) = s(c, d) ↔ (a.val = c.val ∧ b.val = d.val) ∨ (a.val = d.val ∧ b.val = c.val) := by
  rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]

/-- A vertex of the cycle has degree `3`: its two neighbours on the cycle and its hanging vertex. -/
theorem cycleNet_degree_lt {n : ℕ} (hn : 3 ≤ n) {v : Fin (n + n)} (hv : v.val < n)
    [Fintype ((cycleNet n).neighborSet v)] : (cycleNet n).degree v = 3 := by
  by_cases h0 : v.val = 0
  · refine degree_eq_three_of (a := ⟨1, by omega⟩) (b := ⟨n - 1, by omega⟩) (c := ⟨v.val + n, by omega⟩)
      (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) fun w => ?_
    have := w.isLt
    rw [cycleNet_adj]
    simp only [Fin.ext_iff]
    omega
  by_cases h1 : v.val + 1 = n
  · refine degree_eq_three_of (a := ⟨0, by omega⟩) (b := ⟨v.val - 1, by omega⟩) (c := ⟨v.val + n, by omega⟩)
      (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) fun w => ?_
    have := w.isLt
    rw [cycleNet_adj]
    simp only [Fin.ext_iff]
    omega
  · refine degree_eq_three_of (a := ⟨v.val + 1, by omega⟩) (b := ⟨v.val - 1, by omega⟩)
      (c := ⟨v.val + n, by omega⟩)
      (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) fun w => ?_
    have := w.isLt
    rw [cycleNet_adj]
    simp only [Fin.ext_iff]
    omega

/-- A hanging vertex `v` has the single neighbour `v - n`. -/
theorem cycleNet_adj_hang {n : ℕ} {v : Fin (n + n)} (hv : n ≤ v.val) (w : Fin (n + n)) :
    (cycleNet n).Adj v w ↔ w = ⟨v.val - n, by omega⟩ := by
  have := w.isLt
  have := v.isLt
  rw [cycleNet_adj]
  simp only [Fin.ext_iff]
  omega

/-- A hanging vertex has degree `1`. -/
theorem cycleNet_degree_ge {n : ℕ} {v : Fin (n + n)} (hv : n ≤ v.val)
    [Fintype ((cycleNet n).neighborSet v)] : (cycleNet n).degree v = 1 :=
  degree_eq_one_of (cycleNet_adj_hang hv)

/-- Without the edge from `n - 1` to `0`, the cycle network is a tree. -/
theorem isTree_cycleNet_delete {n : ℕ} (hn : 3 ≤ n) :
    ((cycleNet n).deleteEdges {lastEdge n (by omega)}).IsTree := by
  set T := (cycleNet n).deleteEdges {lastEdge n (by omega)}
  have hadj : ∀ a b : Fin (n + n), T.Adj a b ↔ (cycleNet n).Adj a b ∧
      ¬ ((a.val + 1 = n ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val + 1 = n)) := by
    intro a b
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, lastEdge, sym2_eq_iff_val]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨h₁, fun h => h₂ ?_⟩ <;> simp only at h ⊢ <;> omega
  -- every vertex is reached from `0`
  have hreach : ∀ v : Fin (n + n), T.Reachable ⟨0, by omega⟩ v := by
    intro v
    by_cases hv : v.val < n
    · exact reachable_fin_chain (H := T) 0 0 v.val (Nat.zero_le _)
        (fun k _ hk a b ha hb => by rw [hadj, cycleNet_adj]; omega) _ _ rfl (by omega)
    · refine (reachable_fin_chain (H := T) 0 0 (v.val - n) (Nat.zero_le _)
        (fun k _ hk a b ha hb => by rw [hadj, cycleNet_adj]; omega) ⟨0, by omega⟩ ⟨v.val - n, by omega⟩ rfl
        (by simp)).trans (SimpleGraph.Adj.reachable ?_)
      rw [hadj, cycleNet_adj]
      simp only
      omega
  have : Nonempty (Fin (n + n)) := ⟨⟨0, by omega⟩⟩
  refine ⟨SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v), ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  have hab' := hab
  rw [hadj, cycleNet_adj] at hab'
  have ha := a.isLt
  have hb := b.isLt
  by_cases hhang : n ≤ a.val ∨ n ≤ b.val
  · -- a hanging edge
    rcases hhang with h | h
    · refine isBridge_of_unique hab fun y hy => ?_
      have := (cycleNet_adj_hang h y).1 ((hadj a y).1 hy).1
      rw [this, Fin.ext_iff]
      simp only
      omega
    · rw [Sym2.eq_swap]
      refine isBridge_of_unique hab.symm fun y hy => ?_
      have := (cycleNet_adj_hang h y).1 ((hadj b y).1 hy).1
      rw [this, Fin.ext_iff]
      simp only
      omega
  · -- an edge `k, k + 1` of the path
    refine isBridge_of_invariant
      (fun v => (v.val < n ∧ v.val ≤ min a.val b.val) ∨ (n ≤ v.val ∧ v.val ≤ min a.val b.val + n))
      (by omega) fun x y hxy hne => ?_
    rw [Ne, sym2_eq_iff_val] at hne
    rw [hadj, cycleNet_adj] at hxy
    have := x.isLt
    have := y.isLt
    omega

/-- An edge `k, k + 1` of the cycle is not a bridge. -/
theorem cycleNet_not_isBridge_succ {n : ℕ} (hn : 3 ≤ n) {a b : Fin (n + n)} (hb : b.val < n)
    (hab : a.val + 1 = b.val) : ¬ (cycleNet n).IsBridge s(a, b) := by
  rw [SimpleGraph.isBridge_iff, not_not]
  set H := (cycleNet n).deleteEdges {s(a, b)}
  have hadj : ∀ x y : Fin (n + n), H.Adj x y ↔ (cycleNet n).Adj x y ∧
      ¬ ((x.val = a.val ∧ y.val = b.val) ∨ (x.val = b.val ∧ y.val = a.val)) := by
    intro x y
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, sym2_eq_iff_val]
  have h₁ := reachable_fin_chain (H := H) 0 0 a.val (Nat.zero_le _)
    (fun j _ hj x y hx hy => by rw [hadj, cycleNet_adj]; omega) ⟨0, by omega⟩ a rfl (by simp)
  have h₂ := reachable_fin_chain (H := H) 0 b.val (n - 1) (by omega)
    (fun j hj hj' x y hx hy => by rw [hadj, cycleNet_adj]; omega) b ⟨n - 1, by omega⟩ (by simp) (by simp)
  have h₃ : ∀ x y : Fin (n + n), x.val = 0 → y.val = n - 1 → H.Adj x y := fun x y hx hy => by
    rw [hadj, cycleNet_adj]
    omega
  exact h₁.symm.trans ((h₃ _ _ rfl rfl).reachable.trans h₂.symm)

/-- The edge from `n - 1` to `0` is not a bridge. -/
theorem cycleNet_not_isBridge_last {n : ℕ} (hn : 3 ≤ n) :
    ¬ (cycleNet n).IsBridge (lastEdge n (by omega)) := by
  rw [lastEdge, SimpleGraph.isBridge_iff, not_not]
  exact (reachable_fin_chain (H := (cycleNet n).deleteEdges {lastEdge n (by omega)}) 0 0 (n - 1)
    (Nat.zero_le _) (fun j _ hj x y hx hy => by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, lastEdge, sym2_eq_iff_val, cycleNet_adj]
      simp only
      omega) _ _ rfl (by simp)).symm

/-- The vertices of the cycle are in one blob. -/
theorem cycleNet_sameBlob {n : ℕ} (hn : 3 ≤ n) {v : Fin (n + n)} (hv : v.val < n) :
    ((cycleNet n).deleteEdges {e | (cycleNet n).IsBridge e}).Reachable ⟨0, by omega⟩ v :=
  reachable_fin_chain (H := (cycleNet n).deleteEdges {e | (cycleNet n).IsBridge e}) 0 0 v.val
    (Nat.zero_le _) (fun j _ hj x y hx hy => by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq]
      exact ⟨by rw [cycleNet_adj]; omega, cycleNet_not_isBridge_succ hn (by omega) (by omega)⟩) _ _ rfl
    (by simp)

/-- A hanging vertex is alone in its blob. -/
theorem cycleNet_sameBlob_hang {n : ℕ} {v w : Fin (n + n)} (hv : n ≤ v.val)
    (h : ((cycleNet n).deleteEdges {e | (cycleNet n).IsBridge e}).Reachable v w) : w = v := by
  refine eq_of_reachable_of_isolated (fun y hy => ?_) h
  rw [SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq] at hy
  have hy' := (cycleNet_adj_hang hv y).1 hy.1
  exact hy.2 (isBridge_of_unique hy.1 fun z hz => by
    rw [(cycleNet_adj_hang hv z).1 hz, hy'])

/-! ### The caterpillar -/

/-- The caterpillar on `2n - 2` vertices: the path `n, n + 1, …, 2n - 3`, the leaves `0` and `1` hanging from `n`, the
leaf `k` from `n + k - 1`, and the leaves `n - 2` and `n - 1` from `2n - 3`. -/
def catRel (n : ℕ) (a b : Fin (n + (n - 2))) : Prop :=
  (n ≤ a.val ∧ b.val = a.val + 1) ∨
    (a.val < n ∧ n ≤ b.val ∧ (b.val + 1 = a.val + n ∨ (a.val = 0 ∧ b.val = n) ∨
      (a.val + 1 = n ∧ b.val + 3 = n + n)))

/-- The caterpillar. -/
def caterpillar (n : ℕ) : SimpleGraph (Fin (n + (n - 2))) := SimpleGraph.fromRel (catRel n)

/-- The edges of the caterpillar. -/
theorem caterpillar_adj {n : ℕ} {a b : Fin (n + (n - 2))} :
    (caterpillar n).Adj a b ↔ a.val ≠ b.val ∧ (catRel n a b ∨ catRel n b a) := by
  rw [caterpillar, SimpleGraph.fromRel_adj, Ne, Fin.ext_iff]

/-- A leaf of the caterpillar has a single neighbour, the inner vertex it hangs from. -/
theorem caterpillar_adj_leaf {n : ℕ} (hn : 4 ≤ n) {v : Fin (n + (n - 2))} (hv : v.val < n)
    (w : Fin (n + (n - 2))) :
    (caterpillar n).Adj v w ↔ w.val = n + (if v.val = 0 then 0 else if v.val + 1 = n then n - 3 else v.val - 1) := by
  have := w.isLt
  rw [caterpillar_adj, catRel, catRel]
  split_ifs <;> omega

/-- A leaf of the caterpillar has degree `1`. -/
theorem caterpillar_degree_lt {n : ℕ} (hn : 4 ≤ n) {v : Fin (n + (n - 2))} (hv : v.val < n)
    [Fintype ((caterpillar n).neighborSet v)] : (caterpillar n).degree v = 1 := by
  refine degree_eq_one_of (a := ⟨n + (if v.val = 0 then 0 else if v.val + 1 = n then n - 3 else v.val - 1),
    by split_ifs <;> omega⟩) fun w => ?_
  rw [caterpillar_adj_leaf hn hv, Fin.ext_iff]

/-- An inner vertex of the caterpillar has degree `3`: two leaves at an end of the path, one leaf and two inner
vertices elsewhere. -/
theorem caterpillar_degree_ge {n : ℕ} (hn : 4 ≤ n) {v : Fin (n + (n - 2))} (hv : n ≤ v.val)
    [Fintype ((caterpillar n).neighborSet v)] : (caterpillar n).degree v = 3 := by
  have hv' := v.isLt
  by_cases h0 : v.val = n
  · refine degree_eq_three_of (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨n + 1, by omega⟩)
      (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) fun w => ?_
    have := w.isLt
    rw [caterpillar_adj, catRel, catRel]
    simp only [Fin.ext_iff]
    omega
  by_cases h1 : v.val + 3 = n + n
  · refine degree_eq_three_of (a := ⟨n - 2, by omega⟩) (b := ⟨n - 1, by omega⟩) (c := ⟨v.val - 1, by omega⟩)
      (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) fun w => ?_
    have := w.isLt
    rw [caterpillar_adj, catRel, catRel]
    simp only [Fin.ext_iff]
    omega
  · refine degree_eq_three_of (a := ⟨v.val - n + 1, by omega⟩) (b := ⟨v.val - 1, by omega⟩)
      (c := ⟨v.val + 1, by omega⟩)
      (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) fun w => ?_
    have := w.isLt
    rw [caterpillar_adj, catRel, catRel]
    simp only [Fin.ext_iff]
    omega

/-- **The split of an edge of the caterpillar**: the edge after the first `m` leaves, `1 ≤ m ≤ n - 1`, has them on one
side, with the inner vertices `n + j`, `j + 2 ≤ m`. -/
theorem caterpillar_split {n m : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) (hm' : m + 1 ≤ n) :
    ∃ u v : Fin (n + (n - 2)), (caterpillar n).Adj u v ∧ ∀ w,
      ((caterpillar n).deleteEdges {s(u, v)}).Reachable u w ↔
        ((w.val < n ∧ w.val < m) ∨ (n ≤ w.val ∧ w.val + 2 ≤ m + n)) := by
  set u : Fin (n + (n - 2)) := if m = 1 then ⟨0, by omega⟩ else ⟨n + m - 2, by omega⟩
  set v : Fin (n + (n - 2)) := if m = 1 then ⟨n, by omega⟩ else if h : m + 1 = n then ⟨n - 1, by omega⟩
    else ⟨n + m - 1, by omega⟩
  have hu : u.val = if m = 1 then 0 else n + m - 2 := by simp only [u]; split_ifs <;> rfl
  have hv : v.val = if m = 1 then n else if m + 1 = n then n - 1 else n + m - 1 := by
    simp only [v]; split_ifs <;> rfl
  have hadj : ∀ a b : Fin (n + (n - 2)), ((caterpillar n).deleteEdges {s(u, v)}).Adj a b ↔
      (caterpillar n).Adj a b ∧ ¬ ((a.val = u.val ∧ b.val = v.val) ∨ (a.val = v.val ∧ b.val = u.val)) := by
    intro a b
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, sym2_eq_iff_val]
  refine ⟨u, v, ?_, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [caterpillar_adj, catRel, catRel, hu, hv]
    split_ifs <;> omega
  · -- the side of `u` is closed under the edges other than `uv`
    have := iff_of_reachable (fun w : Fin (n + (n - 2)) => (w.val < n ∧ w.val < m) ∨ (n ≤ w.val ∧ w.val + 2 ≤ m + n))
      (fun a b hab => by
        rw [hadj, caterpillar_adj, catRel, catRel, hu, hv] at hab
        have := a.isLt
        have := b.isLt
        split_ifs at hab <;> omega) h
    refine this.1 ?_
    rw [hu]
    split_ifs <;> omega
  · -- the inner vertices up to `m - 2`, and the leaves hanging from them, are reached
    by_cases hm1 : m = 1
    · have : w = u := by
        rw [Fin.ext_iff, hu, ite_eq_left hm1]
        omega
      rw [this]
    have hspine : ∀ j (hj : j + 2 ≤ m), ((caterpillar n).deleteEdges {s(u, v)}).Reachable u ⟨n + j, by omega⟩ := by
      intro j hj
      refine (reachable_fin_chain n j (m - 2) (by omega) (fun k _ hk a b ha hb => ?_) _ u rfl
        (by rw [hu, ite_eq_right hm1]; omega)).symm
      rw [hadj, caterpillar_adj, catRel, catRel, hu, hv, ite_eq_right hm1]
      have := a.isLt
      have := b.isLt
      split_ifs <;> omega
    rcases h with ⟨hw, hwm⟩ | ⟨hw, hwm⟩
    · refine (hspine (if w.val = 0 then 0 else w.val - 1) (by split_ifs <;> omega)).trans
        (SimpleGraph.Adj.reachable ?_)
      rw [hadj, caterpillar_adj, catRel, catRel, hu, hv, ite_eq_right hm1]
      simp only
      split_ifs <;> omega
    · have := hspine (w.val - n) (by omega)
      have e : (⟨n + (w.val - n), by omega⟩ : Fin (n + (n - 2))) = w := Fin.ext (by simp only; omega)
      rwa [e] at this

/-- The caterpillar is a tree. -/
theorem isTree_caterpillar {n : ℕ} (hn : 4 ≤ n) : (caterpillar n).IsTree := by
  have hreach : ∀ v : Fin (n + (n - 2)), (caterpillar n).Reachable ⟨n, by omega⟩ v := by
    have hspine : ∀ j (hj : j + 2 < n), (caterpillar n).Reachable ⟨n, by omega⟩ ⟨n + j, by omega⟩ := fun j hj =>
      reachable_fin_chain n 0 j (Nat.zero_le _) (fun k _ hk a b ha hb => by
        rw [caterpillar_adj, catRel, catRel]; omega) _ _ (by simp) rfl
    intro v
    have := v.isLt
    by_cases hv : n ≤ v.val
    · have := hspine (v.val - n) (by omega)
      have e : (⟨n + (v.val - n), by omega⟩ : Fin (n + (n - 2))) = v := Fin.ext (by simp only; omega)
      rwa [e] at this
    · refine (hspine (if v.val = 0 then 0 else if v.val + 1 = n then n - 3 else v.val - 1)
        (by split_ifs <;> omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [caterpillar_adj, catRel, catRel]
      simp only
      split_ifs <;> omega
  have : Nonempty (Fin (n + (n - 2))) := ⟨⟨0, by omega⟩⟩
  refine ⟨SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v), ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  by_cases hleaf : a.val < n ∨ b.val < n
  · rcases hleaf with h | h
    · exact isBridge_of_unique hab fun y hy => by
        rw [caterpillar_adj_leaf hn h] at hab hy
        exact Fin.ext (hy.trans hab.symm)
    · rw [Sym2.eq_swap]
      exact isBridge_of_unique hab.symm fun y hy => by
        have hab' := hab.symm
        rw [caterpillar_adj_leaf hn h] at hab' hy
        exact Fin.ext (hy.trans hab'.symm)
  · -- an edge `n + j, n + j + 1` of the path
    have hab' := hab
    rw [caterpillar_adj, catRel, catRel] at hab'
    refine isBridge_of_invariant
      (fun v => (v.val < n ∧ v.val ≤ min a.val b.val + 1 - n) ∨ (n ≤ v.val ∧ v.val ≤ min a.val b.val))
      (by omega) fun x y hxy hne => ?_
    rw [Ne, sym2_eq_iff_val] at hne
    rw [caterpillar_adj, catRel, catRel] at hxy
    have := x.isLt
    have := y.isLt
    omega

/-! ### The caterpillar is contained in the cycle network -/

/-- The position of `i` in the order of `0, …, n - 1` rotated to start at `p`. -/
def rot (n p i : ℕ) : ℕ := if p ≤ i then i - p else i + n - p

/-- The element at position `k` in the order rotated to start at `p`. -/
def unrot (n p k : ℕ) : ℕ := if k + p < n then k + p else k + p - n

/-- The inner vertex of the caterpillar that the leaf `k` hangs from, counted from `0`. -/
def clampIdx (n k : ℕ) : ℕ := if k = 0 then 0 else if k + 1 = n then n - 3 else k - 1

/-- The rotated position of `i`, in linear terms. -/
theorem rot_spec {n p i : ℕ} (hi : i < n) (hp : p < n) :
    rot n p i < n ∧ ((p ≤ i ∧ rot n p i + p = i) ∨ (i < p ∧ rot n p i + p = i + n)) := by
  unfold rot
  split_ifs <;> omega

/-- The element at a rotated position, in linear terms. -/
theorem unrot_spec {n p k : ℕ} (hk : k < n) (hp : p < n) :
    unrot n p k < n ∧ ((k + p < n ∧ unrot n p k = k + p) ∨ (n ≤ k + p ∧ unrot n p k + n = k + p)) := by
  unfold unrot
  split_ifs <;> omega

/-- The rotated position of the element at position `k` is `k`. -/
theorem rot_unrot {n p k : ℕ} (hk : k < n) (hp : p < n) : rot n p (unrot n p k) = k := by
  unfold rot unrot
  split_ifs <;> omega

/-- The inner vertex that a leaf hangs from, in linear terms. -/
theorem clamp_spec {n k : ℕ} (hk : k < n) (hn : 4 ≤ n) :
    (k = 0 ∧ clampIdx n k = 0) ∨ (k + 1 = n ∧ clampIdx n k + 3 = n) ∨
      (1 ≤ k ∧ k + 1 < n ∧ clampIdx n k + 1 = k) := by
  unfold clampIdx
  split_ifs <;> omega

/-- The map of the vertices of the cycle network onto those of the caterpillar, for the order of the cycle rotated to
start at `p`: the hanging vertex `i + n` goes to the leaf at the position of `i`, and the vertex `i` of the cycle to the
inner vertex that this leaf hangs from. The fibers of the two inner vertices at the ends hold two consecutive vertices
of the cycle, the edge between them contracted; the edge of the cycle into `p` is removed. -/
def catMap (n p : ℕ) (hn : 4 ≤ n) (hp : p < n) (v : Fin (n + n)) : Fin (n + (n - 2)) :=
  if h : v.val < n then
    ⟨n + clampIdx n (rot n p v.val), by
      have h₁ := rot_spec h hp
      have := clamp_spec h₁.1 hn
      omega⟩
  else ⟨rot n p (v.val - n), by have := rot_spec (i := v.val - n) (by omega) hp; omega⟩

/-- A vertex of the cycle goes to an inner vertex of the caterpillar. -/
theorem catMap_lt {n p : ℕ} {hn : 4 ≤ n} {hp : p < n} {v : Fin (n + n)} (h : v.val < n) :
    (catMap n p hn hp v).val = n + clampIdx n (rot n p v.val) := by
  unfold catMap
  rw [dite_eq_left h]

/-- A hanging vertex goes to a leaf of the caterpillar. -/
theorem catMap_ge {n p : ℕ} {hn : 4 ≤ n} {hp : p < n} {v : Fin (n + n)} (h : n ≤ v.val) :
    (catMap n p hn hp v).val = rot n p (v.val - n) := by
  unfold catMap
  rw [dite_eq_right (by omega)]

/-- Each fiber of `catMap` has a vertex adjacent to its other vertices. -/
theorem catMap_fiber {n p : ℕ} (hn : 4 ≤ n) (hp : p < n) (t : Fin (n + (n - 2))) :
    ∃ c, catMap n p hn hp c = t ∧ ∀ w, catMap n p hn hp w = t → w = c ∨ (cycleNet n).Adj c w := by
  have ht := t.isLt
  by_cases htn : t.val < n
  · have hu := unrot_spec htn hp
    refine ⟨⟨unrot n p t.val + n, by omega⟩, ?_, fun w hw => Or.inl ?_⟩
    · rw [Fin.ext_iff, catMap_ge (by simp only; omega)]
      simp only [Nat.add_sub_cancel]
      exact rot_unrot htn hp
    · rw [Fin.ext_iff] at hw ⊢
      by_cases hwn : w.val < n
      · rw [catMap_lt hwn] at hw
        omega
      · rw [catMap_ge (by omega)] at hw
        have := rot_spec (i := w.val - n) (by have := w.isLt; omega) hp
        simp only
        omega
  · have hu := unrot_spec (k := t.val - n + 1) (by omega) hp
    refine ⟨⟨unrot n p (t.val - n + 1), by omega⟩, ?_, fun w hw => ?_⟩
    · rw [Fin.ext_iff, catMap_lt (by simp only; omega)]
      simp only
      rw [rot_unrot (by omega) hp]
      have := clamp_spec (n := n) (k := t.val - n + 1) (by omega) hn
      omega
    · rw [Fin.ext_iff] at hw
      have hw' := w.isLt
      by_cases hwn : w.val < n
      · rw [catMap_lt hwn] at hw
        have hr := rot_spec hwn hp
        have hc := clamp_spec hr.1 hn
        rw [Fin.ext_iff, cycleNet_adj]
        simp only
        omega
      · rw [catMap_ge (by omega)] at hw
        have := rot_spec (i := w.val - n) (by omega) hp
        omega

/-- Each edge of the caterpillar, in the order of `catRel`, comes from an edge of the cycle network. -/
theorem catMap_lift_rel {n p : ℕ} (hn : 4 ≤ n) (hp : p < n) {a b : Fin (n + (n - 2))} (h : catRel n a b) :
    ∃ u v, (cycleNet n).Adj u v ∧ catMap n p hn hp u = a ∧ catMap n p hn hp v = b := by
  have ha := a.isLt
  have hb := b.isLt
  rcases h with ⟨han, hab⟩ | ⟨han, hbn, hab⟩
  · -- an edge of the path: two consecutive vertices of the cycle
    have hu := unrot_spec (k := a.val - n + 1) (by omega) hp
    have hv := unrot_spec (k := a.val - n + 2) (by omega) hp
    refine ⟨⟨unrot n p (a.val - n + 1), by omega⟩, ⟨unrot n p (a.val - n + 2), by omega⟩, ?_, ?_, ?_⟩
    · rw [cycleNet_adj]
      simp only
      omega
    · rw [Fin.ext_iff, catMap_lt (by simp only; omega)]
      simp only
      rw [rot_unrot (by omega) hp]
      have := clamp_spec (n := n) (k := a.val - n + 1) (by omega) hn
      omega
    · rw [Fin.ext_iff, catMap_lt (by simp only; omega)]
      simp only
      rw [rot_unrot (by omega) hp]
      have := clamp_spec (n := n) (k := a.val - n + 2) (by omega) hn
      omega
  · -- a hanging edge
    have hu := unrot_spec (k := a.val) han hp
    refine ⟨⟨unrot n p a.val + n, by omega⟩, ⟨unrot n p a.val, by omega⟩, ?_, ?_, ?_⟩
    · rw [cycleNet_adj]
      fin_omega
    · rw [Fin.ext_iff, catMap_ge (by simp only; omega)]
      simp only [Nat.add_sub_cancel]
      exact rot_unrot han hp
    · rw [Fin.ext_iff, catMap_lt (by simp only; omega)]
      simp only
      rw [rot_unrot han hp]
      have := clamp_spec (n := n) (k := a.val) han hn
      omega

/-- Each edge of the caterpillar comes from an edge of the cycle network. -/
theorem catMap_lift {n p : ℕ} (hn : 4 ≤ n) (hp : p < n) {a b : Fin (n + (n - 2))}
    (h : (caterpillar n).Adj a b) :
    ∃ u v, (cycleNet n).Adj u v ∧ catMap n p hn hp u = a ∧ catMap n p hn hp v = b := by
  rw [caterpillar_adj] at h
  rcases h.2 with h | h
  · exact catMap_lift_rel hn hp h
  · obtain ⟨u, v, huv, hu, hv⟩ := catMap_lift_rel hn hp h
    exact ⟨v, u, huv.symm, hv, hu⟩

end External.Gambette2012
