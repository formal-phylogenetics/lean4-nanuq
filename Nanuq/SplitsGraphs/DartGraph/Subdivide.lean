module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Subdivisions of a graph and their isomorphisms

`subdiv G len` replaces each edge `e` of `G` by a path of `len e` edges, one when `len e ≤ 1`: the new vertices on `e`
are the pairs `(e, j)`, `0 < j < len e`, the vertex `(e, j)` at `j` edges from the end `(Quot.out e).1` of `e`
(`posFrom` reads it from either end). It is the graph `Nanuq.subdivide` of `Nanuq/SplitsGraphs/DartGraph.lean`.

* `ncard_neighborSet_inl`, `ncard_neighborSet_inr`: a vertex of `G` keeps its neighbours, a new vertex has two.
* `exists_iso_of_subdiv_iso`: **when no vertex of `G` or of `G'` has two neighbours, an isomorphism of the subdivisions
  restricts to an isomorphism of `G` and `G'` that keeps the lengths.** It sends the vertices of `G` to those of `G'`,
  the others having two neighbours; two vertices of `G` are adjacent when the subdivision joins them by an edge or
  through new vertices only (`adj_iff_subdiv`), and the new vertices on an edge are those joined to its two ends through
  new vertices (`edge_eq_iff`), as many as its length less one (`ncard_mid`).
* `exists_subdiv_iso_of_iso`: **an isomorphism of `G` and `G'` that keeps the lengths lifts to the subdivisions**, the
  new vertex at `j` edges from the end `a` going to the new vertex at `j` edges from the image of `a`.

Helper declarations of `Nanuq/SplitsGraphs/DartGraph.lean`, in the namespace `Nanuq.DG`.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Nanuq.DG

variable {W W' : Type*}

/-- The new vertices of a subdivision: the pairs `(e, j)`, `0 < j < len e`, for the edges `e`. -/
abbrev Mid (G : SimpleGraph W) (len : Sym2 W → ℕ) :=
  {p : Sym2 W × ℕ // p.1 ∈ G.edgeSet ∧ 0 < p.2 ∧ p.2 < len p.1}

/-- **The subdivision** of `G` in which each edge `e` becomes a path of `len e` edges, one when `len e ≤ 1`: the new
vertices on `e` are the pairs `(e, j)`, `0 < j < len e`, the vertex `(e, j)` at `j` edges from the end `(Quot.out e).1`
of `e`. -/
def subdiv (G : SimpleGraph W) (len : Sym2 W → ℕ) : SimpleGraph (W ⊕ Mid G len) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl u, .inl v => G.Adj u v ∧ len s(u, v) ≤ 1
    | .inl u, .inr p => (p.1.2 = 1 ∧ u = (Quot.out p.1.1).1) ∨ (p.1.2 + 1 = len p.1.1 ∧ u = (Quot.out p.1.1).2)
    | .inr p, .inr p' => p.1.1 = p'.1.1 ∧ p'.1.2 = p.1.2 + 1
    | .inr _, .inl _ => False

variable {G : SimpleGraph W} {len : Sym2 W → ℕ}

/-! ### The ends of an edge -/

/-- An unordered pair is the pair of the two components of its representative. -/
theorem out_eq (e : Sym2 W) : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e

/-- The two ends of an edge are distinct. -/
theorem out_ne {e : Sym2 W} (he : e ∈ G.edgeSet) : (Quot.out e).1 ≠ (Quot.out e).2 := by
  rw [← out_eq e, SimpleGraph.mem_edgeSet] at he
  exact he.ne

/-- A vertex of an edge is one of the two components of its representative. -/
theorem mem_iff_out {e : Sym2 W} {a : W} : a ∈ e ↔ a = (Quot.out e).1 ∨ a = (Quot.out e).2 := by
  conv_lhs => rw [← out_eq e]
  exact Sym2.mem_iff

/-- The number of edges from the end `a` of its edge to a new vertex. -/
def posFrom (p : Mid G len) (a : W) : ℕ := if a = (Quot.out p.1.1).1 then p.1.2 else len p.1.1 - p.1.2

/-- The position from the first end of the edge is the index. -/
theorem posFrom_of_eq {p : Mid G len} {a : W} (h : a = (Quot.out p.1.1).1) : posFrom p a = p.1.2 :=
  ite_eq_left h

/-- The position from the other end of the edge is the length less the index. -/
theorem posFrom_of_ne {p : Mid G len} {a : W} (h : a ≠ (Quot.out p.1.1).1) : posFrom p a = len p.1.1 - p.1.2 :=
  ite_eq_right h

/-- A new vertex is not at an end of its edge. -/
theorem posFrom_pos (p : Mid G len) (a : W) : 0 < posFrom p a := by
  have := p.2.2
  unfold posFrom
  split_ifs <;> omega

/-- A new vertex is inside its edge. -/
theorem posFrom_lt (p : Mid G len) (a : W) : posFrom p a < len p.1.1 := by
  have := p.2.2
  unfold posFrom
  split_ifs <;> omega

/-- A new vertex is determined by its edge and its position from an end of the edge. -/
theorem eq_of_posFrom_eq {p q : Mid G len} (he : p.1.1 = q.1.1) {a : W} (hd : posFrom p a = posFrom q a) : p = q := by
  have hp := p.2.2
  have hq := q.2.2
  unfold posFrom at hd
  rw [← he] at hd hq
  have h2 : p.1.2 = q.1.2 := by split_ifs at hd <;> omega
  exact Subtype.ext (Prod.ext he h2)

/-- The positions from the two ends add up to the length. -/
theorem posFrom_add_posFrom (p : Mid G len) :
    posFrom p (Quot.out p.1.1).1 + posFrom p (Quot.out p.1.1).2 = len p.1.1 := by
  have := p.2.2
  have hne := out_ne p.2.1
  rw [posFrom_of_eq rfl, posFrom_of_ne hne.symm]
  omega

/-- There is a new vertex at each position from an end of an edge. -/
theorem exists_posFrom_eq {e : Sym2 W} (he : e ∈ G.edgeSet) (a : W) {k : ℕ} (hk : 0 < k)
    (hkl : k < len e) : ∃ p : Mid G len, p.1.1 = e ∧ posFrom p a = k := by
  by_cases h : a = (Quot.out e).1
  · exact ⟨⟨(e, k), he, hk, hkl⟩, rfl, posFrom_of_eq h⟩
  · refine ⟨⟨(e, len e - k), he, by dsimp only; omega, by dsimp only; omega⟩, rfl, ?_⟩
    rw [posFrom_of_ne h]
    show len e - (len e - k) = k
    omega

/-! ### Adjacency -/

/-- **Two vertices of `G` are adjacent in the subdivision when their edge is not subdivided.** -/
theorem adj_inl_inl {u v : W} : (subdiv G len).Adj (.inl u) (.inl v) ↔ G.Adj u v ∧ len s(u, v) ≤ 1 := by
  rw [subdiv, SimpleGraph.fromRel_adj]
  simp only [ne_eq, Sum.inl.injEq]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩

/-- A vertex of `G` and a new vertex are adjacent when the new vertex is at one edge from it, as the definition
reads it. -/
theorem adj_inl_inr' {u : W} {p : Mid G len} : (subdiv G len).Adj (.inl u) (.inr p) ↔
    (p.1.2 = 1 ∧ u = (Quot.out p.1.1).1) ∨ (p.1.2 + 1 = len p.1.1 ∧ u = (Quot.out p.1.1).2) := by
  rw [subdiv, SimpleGraph.fromRel_adj]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, or_false]

/-- **A vertex of `G` is adjacent to a new vertex at one edge from it.** -/
theorem adj_inl_inr {u : W} {p : Mid G len} : (subdiv G len).Adj (.inl u) (.inr p) ↔ u ∈ p.1.1 ∧ posFrom p u = 1 := by
  rw [adj_inl_inr', mem_iff_out]
  have := p.2.2
  have hne := out_ne p.2.1
  by_cases h : u = (Quot.out p.1.1).1
  · rw [posFrom_of_eq h]
    subst h
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact ⟨Or.inl rfl, h.1⟩
      · exact absurd h hne
    · exact fun h => Or.inl ⟨h.2, rfl⟩
  · rw [posFrom_of_ne h]
    simp only [h, false_or, and_false]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₂, by omega⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by omega, h₁⟩

/-- Two new vertices are adjacent when they are on one edge, at consecutive indices. -/
theorem adj_inr_inr {p q : Mid G len} : (subdiv G len).Adj (.inr p) (.inr q) ↔
    p.1.1 = q.1.1 ∧ (q.1.2 = p.1.2 + 1 ∨ p.1.2 = q.1.2 + 1) := by
  rw [subdiv, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact ⟨h₁, Or.inl h₂⟩
    · exact ⟨h₁.symm, Or.inr h₂⟩
  · rintro ⟨h₁, h₂ | h₂⟩
    · refine ⟨fun he => ?_, Or.inl ⟨h₁, h₂⟩⟩
      rw [Sum.inr.injEq] at he
      rw [he] at h₂
      omega
    · refine ⟨fun he => ?_, Or.inr ⟨h₁.symm, h₂⟩⟩
      rw [Sum.inr.injEq] at he
      rw [he] at h₂
      omega

/-- **Two new vertices are adjacent when they are on one edge, at consecutive positions** from an end of it. -/
theorem adj_inr_inr_iff {p q : Mid G len} (a : W) : (subdiv G len).Adj (.inr p) (.inr q) ↔
    p.1.1 = q.1.1 ∧ (posFrom q a = posFrom p a + 1 ∨ posFrom p a = posFrom q a + 1) := by
  rw [adj_inr_inr]
  refine and_congr_right fun he => ?_
  have hp := p.2.2
  have hq := q.2.2
  unfold posFrom
  rw [← he] at hq ⊢
  by_cases h : a = (Quot.out p.1.1).1
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    omega

/-! ### The neighbours of a vertex -/

/-- The end of the edge of `p` other than `u`, for an end `u`. -/
def other (p : Mid G len) (u : W) : W := if u = (Quot.out p.1.1).1 then (Quot.out p.1.1).2 else (Quot.out p.1.1).1

/-- The edge of a new vertex joins an end of it to the other end. -/
theorem edge_eq_other {p : Mid G len} {u : W} (hu : u ∈ p.1.1) : p.1.1 = s(u, other p u) := by
  unfold other
  rw [mem_iff_out] at hu
  by_cases h : u = (Quot.out p.1.1).1
  · rw [ite_eq_left h, h, out_eq]
  · rw [ite_eq_right h, hu.resolve_left h, Sym2.eq_swap, out_eq]

/-- **A vertex of `G` has as many neighbours in the subdivision as in `G`**: the neighbour on the edge to `w` is `w` or
the new vertex next to it. -/
theorem ncard_neighborSet_inl (u : W) :
    ((subdiv G len).neighborSet (.inl u)).ncard = (G.neighborSet u).ncard := by
  let f : W ⊕ Mid G len → W := fun x => match x with
    | .inl w => w
    | .inr p => other p u
  refine Set.ncard_congr (fun x _ => f x) ?_ ?_ ?_
  · rintro (w | p) hx
    · exact (adj_inl_inl.1 hx).1
    · have hu := (adj_inl_inr.1 hx).1
      have he := p.2.1
      rw [edge_eq_other hu] at he
      exact he
  · rintro (w | p) (w' | p') hx hx' he
    · exact congrArg Sum.inl he
    · exfalso
      have h₁ := adj_inl_inl.1 hx
      have h₂ := edge_eq_other (adj_inl_inr.1 hx').1
      have := p'.2.2
      simp only [f] at he
      rw [← he] at h₂
      rw [← h₂] at h₁
      omega
    · exfalso
      have h₁ := adj_inl_inl.1 hx'
      have h₂ := edge_eq_other (adj_inl_inr.1 hx).1
      have := p.2.2
      simp only [f] at he
      rw [he] at h₂
      rw [← h₂] at h₁
      omega
    · have h₁ := adj_inl_inr.1 hx
      have h₂ := adj_inl_inr.1 hx'
      simp only [f] at he
      have hee : p.1.1 = p'.1.1 := by rw [edge_eq_other h₁.1, edge_eq_other h₂.1, he]
      exact congrArg Sum.inr (eq_of_posFrom_eq hee (h₁.2.trans h₂.2.symm))
  · intro w hw
    have hw' : G.Adj u w := hw
    by_cases hl : len s(u, w) ≤ 1
    · exact ⟨.inl w, adj_inl_inl.2 ⟨hw', hl⟩, rfl⟩
    · obtain ⟨p, hp, hpu⟩ := exists_posFrom_eq (len := len) (G.mem_edgeSet.2 hw') u
        Nat.one_pos (by omega)
      have hu : u ∈ p.1.1 := hp ▸ Sym2.mem_mk_left u w
      refine ⟨.inr p, adj_inl_inr.2 ⟨hu, hpu⟩, ?_⟩
      have := edge_eq_other hu
      rw [hp] at this
      exact (Sym2.congr_right.1 this).symm

/-- The neighbour of a new vertex towards the first end of its edge. -/
def lo (p : Mid G len) : W ⊕ Mid G len :=
  if h : p.1.2 = 1 then .inl (Quot.out p.1.1).1
  else .inr ⟨(p.1.1, p.1.2 - 1), p.2.1, by have := p.2.2; dsimp only; omega, by have := p.2.2; dsimp only; omega⟩

/-- The neighbour of a new vertex towards the second end of its edge. -/
def hi (p : Mid G len) : W ⊕ Mid G len :=
  if h : p.1.2 + 1 = len p.1.1 then .inl (Quot.out p.1.1).2
  else .inr ⟨(p.1.1, p.1.2 + 1), p.2.1, by have := p.2.2; dsimp only; omega, by have := p.2.2; dsimp only; omega⟩

/-- **A new vertex has two neighbours**, the next vertices towards the two ends of its edge. -/
theorem ncard_neighborSet_inr (p : Mid G len) : ((subdiv G len).neighborSet (.inr p)).ncard = 2 := by
  have hp := p.2.2
  have hne := out_ne p.2.1
  have hset : (subdiv G len).neighborSet (.inr p) = {lo p, hi p} := by
    ext x
    rw [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases x with u | q
    · rw [SimpleGraph.adj_comm, adj_inl_inr']
      have hl : Sum.inl u = lo p ↔ p.1.2 = 1 ∧ u = (Quot.out p.1.1).1 := by
        unfold lo
        split_ifs with h
        · simp only [Sum.inl.injEq, h, true_and]
        · simp only [h, false_and]
      have hh : Sum.inl u = hi p ↔ p.1.2 + 1 = len p.1.1 ∧ u = (Quot.out p.1.1).2 := by
        unfold hi
        split_ifs with h
        · simp only [Sum.inl.injEq, h, true_and]
        · simp only [h, false_and]
      rw [hl, hh]
    · rw [adj_inr_inr]
      have hq := q.2.2
      have hl : Sum.inr q = lo p ↔ p.1.2 ≠ 1 ∧ q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 - 1 := by
        unfold lo
        split_ifs with h
        · simp only [false_iff, not_and]
          exact fun h' => absurd h h'
        · simp only [Sum.inr.injEq, Subtype.ext_iff, Prod.ext_iff]
          tauto
      have hh : Sum.inr q = hi p ↔ p.1.2 + 1 ≠ len p.1.1 ∧ q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 + 1 := by
        unfold hi
        split_ifs with h
        · simp only [false_iff, not_and]
          exact fun h' => absurd h h'
        · simp only [Sum.inr.injEq, Subtype.ext_iff, Prod.ext_iff]
          tauto
      rw [hl, hh]
      constructor
      · rintro ⟨h₃, h₄ | h₄⟩
        · exact Or.inr ⟨by rw [← h₃] at hq; omega, h₃.symm, h₄⟩
        · exact Or.inl ⟨by omega, h₃.symm, by omega⟩
      · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
        · exact ⟨h₂.symm, Or.inr (by omega)⟩
        · exact ⟨h₂.symm, Or.inl h₃⟩
  rw [hset]
  refine Set.ncard_pair ?_
  unfold lo hi
  split_ifs with h₁ h₂ h₂
  · exact fun h => hne (Sum.inl.inj h)
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl
  · intro h
    have := congrArg (fun x : Mid G len => x.1.2) (Sum.inr.inj h)
    simp only at this
    omega

/-! ### Paths through new vertices -/

/-- Two new vertices joined through new vertices only. -/
def Chain (G : SimpleGraph W) (len : Sym2 W → ℕ) (p q : Mid G len) : Prop :=
  Relation.ReflTransGen (fun a b : Mid G len => (subdiv G len).Adj (.inr a) (.inr b)) p q

/-- New vertices joined through new vertices are on one edge. -/
theorem Chain.edge_eq {p q : Mid G len} (h : Chain G len p q) : p.1.1 = q.1.1 := by
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (adj_inr_inr.1 hab).1

/-- Joining through new vertices is symmetric. -/
theorem Chain.symm {p q : Mid G len} (h : Chain G len p q) : Chain G len q p := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact Relation.ReflTransGen.head hab.symm ih

/-- **The new vertices on one edge are joined through new vertices.** -/
theorem chain_of_edge_eq {p q : Mid G len} (he : p.1.1 = q.1.1) : Chain G len p q := by
  have key : ∀ (p : Mid G len) (k : ℕ) (q : Mid G len), q.1.1 = p.1.1 → q.1.2 = p.1.2 + k → Chain G len p q := by
    intro p k
    induction k with
    | zero =>
      intro q hq hk
      rw [show q = p from Subtype.ext (Prod.ext hq (by simpa using hk))]
      exact .refl
    | succ k ih =>
      intro q hq hk
      have hq2 := q.2.2
      have hp2 := p.2.2
      rw [hq] at hq2
      let q' : Mid G len := ⟨(p.1.1, p.1.2 + k), p.2.1, by dsimp only; omega, by dsimp only; omega⟩
      exact (ih q' rfl rfl).tail (adj_inr_inr.2 ⟨hq.symm, Or.inl (by dsimp only [q']; omega)⟩)
  rcases le_total p.1.2 q.1.2 with h | h
  · exact key p (q.1.2 - p.1.2) q he.symm (by omega)
  · exact (key q (p.1.2 - q.1.2) p he (by omega)).symm

/-- **Two vertices of `G` are adjacent when the subdivision joins them by an edge, or through new vertices**: a new
vertex is on the edge between them. -/
theorem adj_iff_subdiv {u v : W} : G.Adj u v ↔
    (subdiv G len).Adj (.inl u) (.inl v) ∨ (u ≠ v ∧ ∃ p : Mid G len, p.1.1 = s(u, v)) := by
  constructor
  · intro h
    by_cases hl : len s(u, v) ≤ 1
    · exact Or.inl (adj_inl_inl.2 ⟨h, hl⟩)
    · obtain ⟨p, hp, -⟩ := exists_posFrom_eq (len := len) (G.mem_edgeSet.2 h) u Nat.one_pos (by omega)
      exact Or.inr ⟨h.ne, p, hp⟩
  · rintro (h | ⟨-, p, hp⟩)
    · exact (adj_inl_inl.1 h).1
    · have := p.2.1
      rw [hp] at this
      exact this

/-- **The new vertices on the edge between `u` and `v`** are those joined through new vertices to a new vertex next to
`u` and to one next to `v`. -/
theorem edge_eq_iff {u v : W} (huv : u ≠ v) (p : Mid G len) : p.1.1 = s(u, v) ↔
    ∃ p₀ q₀ : Mid G len, (subdiv G len).Adj (.inl u) (.inr p₀) ∧ (subdiv G len).Adj (.inl v) (.inr q₀) ∧
      Chain G len p₀ p ∧ Chain G len p₀ q₀ := by
  constructor
  · intro hp
    have hl := p.2.2
    obtain ⟨p₀, hp₀, hp₀u⟩ := exists_posFrom_eq (len := len) p.2.1 u Nat.one_pos (by omega)
    obtain ⟨q₀, hq₀, hq₀v⟩ := exists_posFrom_eq (len := len) p.2.1 v Nat.one_pos (by omega)
    refine ⟨p₀, q₀, adj_inl_inr.2 ⟨?_, hp₀u⟩, adj_inl_inr.2 ⟨?_, hq₀v⟩, chain_of_edge_eq hp₀,
      chain_of_edge_eq (hp₀.trans hq₀.symm)⟩
    · rw [hp₀, hp]
      exact Sym2.mem_mk_left u v
    · rw [hq₀, hp]
      exact Sym2.mem_mk_right u v
  · rintro ⟨p₀, q₀, h₁, h₂, h₃, h₄⟩
    have hu : u ∈ p.1.1 := by
      rw [← h₃.edge_eq]
      exact (adj_inl_inr.1 h₁).1
    have hv : v ∈ p.1.1 := by
      rw [← h₃.edge_eq, h₄.edge_eq]
      exact (adj_inl_inr.1 h₂).1
    exact (Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩

/-- **An edge of length `n` has `n - 1` new vertices.** -/
theorem ncard_mid {e : Sym2 W} (he : e ∈ G.edgeSet) : {p : Mid G len | p.1.1 = e}.ncard = len e - 1 := by
  have hc : (Finset.Ioo 0 (len e)).card = len e - 1 := by simp
  rw [← hc, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun p _ => p.1.2) ?_ ?_ ?_
  · rintro p hp
    rw [Finset.coe_Ioo, Set.mem_Ioo]
    have := p.2.2
    rwa [show p.1.1 = e from hp] at this
  · rintro p q hp hq h
    exact Subtype.ext (Prod.ext ((hp : p.1.1 = e).trans (hq : q.1.1 = e).symm) h)
  · intro k hk
    rw [Finset.coe_Ioo, Set.mem_Ioo] at hk
    exact ⟨⟨(e, k), he, hk.1, hk.2⟩, rfl, rfl⟩

/-! ### Isomorphisms of subdivisions -/

section Iso

variable {G' : SimpleGraph W'} {len' : Sym2 W' → ℕ}

/-- **A homomorphism of subdivisions that sends vertices of `G` to vertices of `G'` and new vertices to new vertices
sends edges of `G` to edges of `G'`, and new vertices on an edge to new vertices on its image.** -/
theorem transfer (f : subdiv G len →g subdiv G' len') (φ : W → W') (ρ : Mid G len → Mid G' len')
    (hφ : Function.Injective φ) (hl : ∀ u, f (.inl u) = .inl (φ u)) (hr : ∀ p, f (.inr p) = .inr (ρ p)) :
    (∀ {u v : W}, u ≠ v → ∀ p : Mid G len, p.1.1 = s(u, v) → (ρ p).1.1 = s(φ u, φ v)) ∧
      ∀ {u v : W}, G.Adj u v → G'.Adj (φ u) (φ v) := by
  have hc : ∀ {p q : Mid G len}, Chain G len p q → Chain G' len' (ρ p) (ρ q) := fun h =>
    h.lift ρ fun a b hab => by simpa only [hr] using f.map_adj hab
  have hlr : ∀ {u : W} {p : Mid G len}, (subdiv G len).Adj (.inl u) (.inr p) →
      (subdiv G' len').Adj (.inl (φ u)) (.inr (ρ p)) := fun h => by
    simpa only [hl, hr] using f.map_adj h
  have key : ∀ {u v : W}, u ≠ v → ∀ p : Mid G len, p.1.1 = s(u, v) → (ρ p).1.1 = s(φ u, φ v) := by
    intro u v huv p hp
    obtain ⟨p₀, q₀, h₁, h₂, h₃, h₄⟩ := (edge_eq_iff huv p).1 hp
    exact (edge_eq_iff (hφ.ne huv) (ρ p)).2 ⟨ρ p₀, ρ q₀, hlr h₁, hlr h₂, hc h₃, hc h₄⟩
  refine ⟨key, fun {u v} h => ?_⟩
  rcases (adj_iff_subdiv (len := len)).1 h with h' | ⟨huv, p, hp⟩
  · exact (adj_iff_subdiv (len := len')).2 (Or.inl (by simpa only [hl] using f.map_adj h'))
  · exact (adj_iff_subdiv (len := len')).2 (Or.inr ⟨hφ.ne huv, ρ p, key huv p hp⟩)

/-- An isomorphism keeps the number of neighbours. -/
theorem ncard_neighborSet_iso {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (ψ : H₁ ≃g H₂) (x : V₁) :
    (H₂.neighborSet (ψ x)).ncard = (H₁.neighborSet x).ncard := by
  have : H₂.neighborSet (ψ x) = ψ '' H₁.neighborSet x := by
    ext y
    constructor
    · intro hy
      refine ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩
      rw [SimpleGraph.mem_neighborSet, ← ψ.map_adj_iff, ψ.apply_symm_apply]
      exact hy
    · rintro ⟨z, hz, rfl⟩
      exact ψ.map_adj_iff.2 hz
  rw [this, Set.ncard_image_of_injective _ ψ.injective]

/-- When no vertex of `G` has two neighbours, the vertices of `G` are those of the subdivision with other than two
neighbours. -/
theorem ncard_ne_two_iff (hG : ∀ u, (G.neighborSet u).ncard ≠ 2) (x : W ⊕ Mid G len) :
    ((subdiv G len).neighborSet x).ncard ≠ 2 ↔ ∃ u, x = .inl u := by
  rcases x with u | p
  · simp only [ncard_neighborSet_inl, ne_eq, hG u, not_false_eq_true, Sum.inl.injEq, exists_eq']
  · simp only [ncard_neighborSet_inr, ne_eq, not_true_eq_false, reduceCtorEq, exists_false]

/-- **An isomorphism of the subdivisions of two graphs with no vertex of two neighbours restricts to an isomorphism of
the graphs that keeps the lengths.** It sends the vertices of `G` to those of `G'`, the new vertices having two
neighbours; it keeps the edges (`adj_iff_subdiv`) and the new vertices on each edge (`edge_eq_iff`), whose number is
the length less one (`ncard_mid`). -/
theorem exists_iso_of_subdiv_iso (hG : ∀ u, (G.neighborSet u).ncard ≠ 2) (hG' : ∀ u, (G'.neighborSet u).ncard ≠ 2)
    (ψ : subdiv G len ≃g subdiv G' len') :
    ∃ φ : G ≃g G', (∀ u, ψ (.inl u) = .inl (φ u)) ∧
      ∀ u v, G.Adj u v → max 1 (len s(u, v)) = max 1 (len' s(φ u, φ v)) := by
  have h₁ : ∀ u, ∃ u', ψ (.inl u) = .inl u' := fun u =>
    (ncard_ne_two_iff hG' _).1 (by rw [ncard_neighborSet_iso]; exact (ncard_ne_two_iff hG _).2 ⟨u, rfl⟩)
  have h₂ : ∀ p, ∃ p', ψ (.inr p) = .inr p' := by
    intro p
    rcases hx : ψ (.inr p) with u' | p'
    · exfalso
      have := (ncard_ne_two_iff hG' _).2 ⟨u', hx⟩
      rw [ncard_neighborSet_iso, ncard_neighborSet_inr] at this
      exact this rfl
    · exact ⟨p', rfl⟩
  have h₃ : ∀ u', ∃ u, ψ.symm (.inl u') = .inl u := fun u' =>
    (ncard_ne_two_iff hG _).1 (by rw [ncard_neighborSet_iso]; exact (ncard_ne_two_iff hG' _).2 ⟨u', rfl⟩)
  have h₄ : ∀ p', ∃ p, ψ.symm (.inr p') = .inr p := by
    intro p'
    rcases hx : ψ.symm (.inr p') with u | p
    · exfalso
      have := (ncard_ne_two_iff hG _).2 ⟨u, hx⟩
      rw [ncard_neighborSet_iso, ncard_neighborSet_inr] at this
      exact this rfl
    · exact ⟨p, rfl⟩
  choose φ₀ hφ₀ using h₁
  choose ρ₀ hρ₀ using h₂
  choose φ₁ hφ₁ using h₃
  choose ρ₁ hρ₁ using h₄
  have hl₁ : ∀ u, φ₁ (φ₀ u) = u := fun u => Sum.inl.inj (by rw [← hφ₁, ← hφ₀, ψ.symm_apply_apply])
  have hl₂ : ∀ u', φ₀ (φ₁ u') = u' := fun u' => Sum.inl.inj (by rw [← hφ₀, ← hφ₁, ψ.apply_symm_apply])
  have hr₁ : ∀ p, ρ₁ (ρ₀ p) = p := fun p => Sum.inr.inj (by rw [← hρ₁, ← hρ₀, ψ.symm_apply_apply])
  have hr₂ : ∀ p', ρ₀ (ρ₁ p') = p' := fun p' => Sum.inr.inj (by rw [← hρ₀, ← hρ₁, ψ.apply_symm_apply])
  have T₁ := transfer ψ.toHom φ₀ ρ₀ (Function.LeftInverse.injective hl₁) hφ₀ hρ₀
  have T₂ := transfer ψ.symm.toHom φ₁ ρ₁ (Function.LeftInverse.injective hl₂) hφ₁ hρ₁
  let φ : G ≃g G' := ⟨⟨φ₀, φ₁, hl₁, hl₂⟩, fun {u v} => ⟨fun h => by
    have := T₂.2 (u := φ₀ u) (v := φ₀ v) h
    rwa [hl₁, hl₁] at this, T₁.2⟩⟩
  refine ⟨φ, hφ₀, fun u v huv => ?_⟩
  have hne := huv.ne
  have himg : ρ₀ '' {p : Mid G len | p.1.1 = s(u, v)} = {q : Mid G' len' | q.1.1 = s(φ₀ u, φ₀ v)} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact T₁.1 hne p hp
    · intro hq
      refine ⟨ρ₁ q, ?_, hr₂ q⟩
      have := T₂.1 ((Function.LeftInverse.injective hl₁).ne hne) q hq
      rwa [hl₁, hl₁] at this
  have hc := Set.ncard_image_of_injective {p : Mid G len | p.1.1 = s(u, v)}
    (Function.LeftInverse.injective hr₁)
  rw [himg, ncard_mid (G.mem_edgeSet.2 huv), ncard_mid (G'.mem_edgeSet.2 (T₁.2 huv))] at hc
  show max 1 (len s(u, v)) = max 1 (len' s(φ₀ u, φ₀ v))
  omega

end Iso

/-! ### Lifting an isomorphism to the subdivisions -/

section Lift

variable {G' : SimpleGraph W'} {len' : Sym2 W' → ℕ} (φ : G ≃g G')
  (hlen : ∀ u v, G.Adj u v → max 1 (len s(u, v)) = max 1 (len' s(φ u, φ v)))

/-- The image of an edge is an edge. -/
theorem map_mem_edgeSet {e : Sym2 W} (he : e ∈ G.edgeSet) : Sym2.map φ e ∈ G'.edgeSet := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.map_mk]
    exact φ.map_adj_iff.2 he

include hlen in
/-- An edge of length at least `2` keeps its length. -/
theorem len_map {e : Sym2 W} (he : e ∈ G.edgeSet) (h2 : 2 ≤ len e) : len' (Sym2.map φ e) = len e := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.map_mk]
    have := hlen a b he
    omega

/-- The new vertex of the subdivision of `G'` that is the image of a new vertex of the subdivision of `G`: on the image
of its edge, at the same position from the image of each end. -/
def liftMid (p : Mid G len) : Mid G' len' :=
  ⟨(Sym2.map φ p.1.1, if (Quot.out (Sym2.map φ p.1.1)).1 = φ (Quot.out p.1.1).1 then p.1.2
      else len' (Sym2.map φ p.1.1) - p.1.2), map_mem_edgeSet φ p.2.1, by
    have := p.2.2
    have hl := len_map φ hlen p.2.1 (by omega)
    dsimp only
    split_ifs <;> omega, by
    have := p.2.2
    have hl := len_map φ hlen p.2.1 (by omega)
    dsimp only
    split_ifs <;> omega⟩

/-- **The lifted vertex is at the same position from the image of an end as the vertex from the end.** -/
theorem posFrom_liftMid (p : Mid G len) {a : W} (ha : a ∈ p.1.1) :
    posFrom (liftMid φ hlen p) (φ a) = posFrom p a := by
  have hp := p.2.2
  have hl := len_map φ hlen p.2.1 (by omega)
  have hne := out_ne p.2.1
  have hφne : φ (Quot.out p.1.1).1 ≠ φ (Quot.out p.1.1).2 := φ.injective.ne hne
  have ho : (Quot.out (Sym2.map φ p.1.1)).1 = φ (Quot.out p.1.1).1 ∨
      (Quot.out (Sym2.map φ p.1.1)).1 = φ (Quot.out p.1.1).2 := by
    have heq : Sym2.map φ p.1.1 = s(φ (Quot.out p.1.1).1, φ (Quot.out p.1.1).2) := by
      rw [← Sym2.map_mk, out_eq]
    have hz : ∀ z, z ∈ Sym2.map φ p.1.1 → z = φ (Quot.out p.1.1).1 ∨ z = φ (Quot.out p.1.1).2 := by
      intro z hz
      rwa [heq, Sym2.mem_iff] at hz
    exact hz _ (mem_iff_out.2 (Or.inl rfl))
  rw [mem_iff_out] at ha
  have key : posFrom (liftMid φ hlen p) (φ a) = if φ a = (Quot.out (Sym2.map φ p.1.1)).1 then
      (if (Quot.out (Sym2.map φ p.1.1)).1 = φ (Quot.out p.1.1).1 then p.1.2 else len' (Sym2.map φ p.1.1) - p.1.2)
      else len' (Sym2.map φ p.1.1) -
        (if (Quot.out (Sym2.map φ p.1.1)).1 = φ (Quot.out p.1.1).1 then p.1.2 else len' (Sym2.map φ p.1.1) - p.1.2) :=
    rfl
  rw [key]
  unfold posFrom
  rcases ha with rfl | rfl
  · rw [ite_eq_left rfl]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · omega
  · rw [ite_eq_right hne.symm]
    split_ifs with h₁ h₂ h₂
    · exact absurd (h₁.trans h₂) hφne.symm
    · omega
    · omega
    · rcases ho with h₃ | h₃
      · exact absurd h₃ h₂
      · exact absurd h₃.symm h₁

/-- The lifted vertex lies on the image of the edge. -/
theorem liftMid_edge (p : Mid G len) : (liftMid φ hlen p).1.1 = Sym2.map φ p.1.1 := rfl

/-- **Lifting by `φ` and then by its inverse gives back the new vertex.** -/
theorem liftMid_symm (hlen' : ∀ u v, G'.Adj u v → max 1 (len' s(u, v)) = max 1 (len s(φ.symm u, φ.symm v)))
    (p : Mid G len) : liftMid φ.symm hlen' (liftMid φ hlen p) = p := by
  have hedge : (liftMid φ.symm hlen' (liftMid φ hlen p)).1.1 = p.1.1 := by
    rw [liftMid_edge, liftMid_edge, Sym2.map_map]
    have : (⇑φ.symm ∘ ⇑φ) = id := funext φ.symm_apply_apply
    rw [this, Sym2.map_id, id]
  have ha : (Quot.out p.1.1).1 ∈ p.1.1 := mem_iff_out.2 (Or.inl rfl)
  refine eq_of_posFrom_eq hedge (a := (Quot.out p.1.1).1) ?_
  have h₁ := posFrom_liftMid φ hlen p ha
  have h₂ := posFrom_liftMid φ.symm hlen' (liftMid φ hlen p) (a := φ (Quot.out p.1.1).1)
    (Sym2.mem_map.2 ⟨_, ha, rfl⟩)
  rw [φ.symm_apply_apply] at h₂
  rw [h₂, h₁]

/-- The lift of `φ` keeps the edges of the subdivisions. -/
theorem adj_lift {x y : W ⊕ Mid G len} (h : (subdiv G len).Adj x y) :
    (subdiv G' len').Adj (Sum.map φ (liftMid φ hlen) x) (Sum.map φ (liftMid φ hlen) y) := by
  have key : ∀ (u : W) (p : Mid G len), (subdiv G len).Adj (.inl u) (.inr p) →
      (subdiv G' len').Adj (.inl (φ u)) (.inr (liftMid φ hlen p)) := by
    intro u p h
    obtain ⟨hu, hd⟩ := adj_inl_inr.1 h
    exact adj_inl_inr.2 ⟨Sym2.mem_map.2 ⟨u, hu, rfl⟩, (posFrom_liftMid φ hlen p hu).trans hd⟩
  rcases x with u | p <;> rcases y with v | q
  · obtain ⟨h₁, h₂⟩ := adj_inl_inl.1 h
    have := hlen u v h₁
    exact adj_inl_inl.2 ⟨φ.map_adj_iff.2 h₁, by omega⟩
  · exact key u q h
  · exact (key v p h.symm).symm
  · have ha : (Quot.out p.1.1).1 ∈ p.1.1 := mem_iff_out.2 (Or.inl rfl)
    obtain ⟨he, hd⟩ := (adj_inr_inr_iff (Quot.out p.1.1).1).1 h
    have hq : (Quot.out p.1.1).1 ∈ q.1.1 := he ▸ ha
    refine (adj_inr_inr_iff (φ (Quot.out p.1.1).1)).2 ⟨congrArg (Sym2.map φ) he, ?_⟩
    rw [posFrom_liftMid φ hlen p ha, posFrom_liftMid φ hlen q hq]
    exact hd

include hlen in
/-- **An isomorphism of two graphs that keeps the lengths lifts to their subdivisions.** -/
theorem exists_subdiv_iso_of_iso : ∃ ψ : subdiv G len ≃g subdiv G' len', ∀ u, ψ (.inl u) = .inl (φ u) := by
  have hlen' : ∀ u v, G'.Adj u v → max 1 (len' s(u, v)) = max 1 (len s(φ.symm u, φ.symm v)) := by
    intro u v h
    have := hlen (φ.symm u) (φ.symm v) (φ.symm.map_adj_iff.2 h)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
    exact this.symm
  have hl : ∀ x, Sum.map φ.symm (liftMid φ.symm hlen') (Sum.map φ (liftMid φ hlen) x) = x := by
    rintro (u | p)
    · exact congrArg Sum.inl (φ.symm_apply_apply u)
    · exact congrArg Sum.inr (liftMid_symm φ hlen hlen' p)
  have hr : ∀ x, Sum.map φ (liftMid φ hlen) (Sum.map φ.symm (liftMid φ.symm hlen') x) = x := by
    rintro (u | p)
    · exact congrArg Sum.inl (φ.apply_symm_apply u)
    · exact congrArg Sum.inr (liftMid_symm φ.symm hlen' hlen p)
  let e : (W ⊕ Mid G len) ≃ (W' ⊕ Mid G' len') := ⟨_, _, hl, hr⟩
  refine ⟨⟨e, fun {x y} => ⟨fun h => ?_, adj_lift φ hlen⟩⟩, fun u => rfl⟩
  have := adj_lift φ.symm hlen' h
  rwa [show e x = Sum.map φ (liftMid φ hlen) x from rfl, show e y = Sum.map φ (liftMid φ hlen) y from rfl, hl,
    hl] at this

end Lift

end Nanuq.DG
