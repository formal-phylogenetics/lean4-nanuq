module

public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork
public import Nanuq.Basic.Planar.CombinatorialMap

/-!
# Dress, Huson 2004: the Circular Network Algorithm

A. W. M. Dress, D. H. Huson, *Constructing splits graphs*, IEEE/ACM Trans. Comput. Biol. Bioinform. 1 (2004), 109-115,
<https://doi.org/10.1109/TCBB.2004.27>, Section 4.1. NANUQ cites it as [Dress2004]: Step 5, "Use the Circular Network
Algorithm [Dress2004] to determine a frontier minimal splits graph for the circular system" (NANUQ, lines 1699-1702),
and Lemma 28 and Proposition 30, on the graph it outputs.

The splits are those of Huson, Rupp, Scornavacca 2010 (`External.HusonRuppScornavacca2010.Split`), which the source's
Section 2 defines the same way: "A split `S = A/A'` of `X`, or `X`-split, is a partitioning of `X` into two nonempty and
complementary sets `A` and `A' = X - A`."

The source computes "the topology of the graph `G` by adding one split at a time" and maintains "a topological
embedding of `G` that is given by specifying, for each vertex `v`, the anticlockwise circular ordering of the set of
all edges `E(v)` that are incident to `v`": a rotation system. Here the rotation system is a combinatorial map
(`CombinatorialMap`, `Nanuq/Basic/Planar/CombinatorialMap.lean`) on the darts `ℕ`: the darts in use are below a
counter, and the numbers from the counter on are points that the map fixes. Algorithm 1 gives the edge `f_i` the darts
`2(i - 1)` and `2(i - 1) + 1`; Algorithm 3 reserves the next four numbers for each inner vertex `u_i` of the path, two
for the darts of `f_i` and two for those of `e'_i`, and the last two stay unused, there being no `e'_g`. Algorithm 3 is
a sequence of the two operations of that module that undo contraction and deletion: each inner vertex of the path is
split (`CombinatorialMap.splitVertex`), and the new vertices are joined by inserted edges
(`CombinatorialMap.insertEdge`).

* `IsTrivialSplit`, `trivialSplit`: the trivial splits `{x}|X - {x}`, the source's `Σ^O`.
* `IsIntervalRealizable`, `IsCircularFor`: "every split `S ∈ Σ` is interval-realizable, by which we mean that there
  exist `p, q`, with `1 < p < q ≤ n`, such that `S = {x_p, …, x_q} | X - {x_p, …, x_q}`", with `p ≤ q` in place of
  `p < q` (counted from `0` here: `1 ≤ p ≤ q < n`). Departure from the source: with `p < q` no trivial split
  `{x_p} | X - {x_p}`, `p ≥ 2`, is interval-realizable, so `Σ ∪ Σ^O` is never circular, against the source's Theorem 2;
  with `p ≤ q` they are. For a nontrivial split, as in Algorithm 4, the two conditions agree.
* `homeSide`, `awaySide`: `S(x₁)` and `S'(x₁)`, the sides of a split containing and avoiding `x₁`.
* `IsProcessingOrder`: Algorithm 4 orders the nontrivial splits "by increasing size of the split part containing
  `x₁`". The source leaves the order of splits with parts of the same size open; every such order is allowed.
* `State`: the map; a colour at each number, at a dart the colour of its edge; the dart of the edge `f_x` leaving the
  labelled vertex `λ(x)` (the source's `ν(x)`); and the counter.
* `star`: **Algorithm 1** (Add trivial splits): a vertex `v₀` and, for each taxon `x_i`, a vertex `v_i = λ(x_i)` and an
  edge `f_i` coloured by `{x_i}|X - {x_i}`, with `E(v₀) = (f₁, f₂, …, f_n)`. The dart of `f_i` at `v₀` is `2(i - 1)`,
  that at `v_i` is `2(i - 1) + 1`.
* `pathDarts`: **Algorithm 2** (Find shortest path), from `λ(x_p)` to `λ(x_q)`: `e₀ = f_p`, and `e_i` is "the first
  successor of `e_{i-1}` in `E(u_i)` such that `e_i ∉ {f₁, …, f_n} - {f_q}`", until `e_i = f_q`. The path is the list of
  its darts `d₀, …, d_g`, `d_i` the dart of `e_i` leaving `u_i`.
* `ladder`, `step`: **Algorithm 3** (Add nontrivial circular split): with
  `E(u_i) = (e_{i-1}, r₁, …, r_g, e_i, l₁, …, l_h)`, set `E(u_i) = (e_{i-1}, r₁, …, r_g, e_i, f_i)` and, for a new
  vertex `u'_i`, `E(u'_i) = (e'_{i-1}, f_i, e'_i, l₁, …, l_h)` (without `e'_0` and `e'_g`), the new edges `f_i` coloured
  by the new split and `e'_i` by the colour of `e_i`.
* `run`: **Algorithm 4** (Plane splits graph): Algorithm 1, then, for each nontrivial split in the processing order,
  Algorithms 2 and 3.

The theorems on the output are in `Nanuq/External/DressHuson2004/Correctness.lean`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Trivial splits and circular orderings -/

/-- A trivial split: "We call `S` trivial if `|A| = 1` or `|A'| = 1`." -/
def IsTrivialSplit (s : Split X) : Prop := ∃ A ∈ s.val, A.card = 1

/-- The trivial split `{x}|X - {x}`, when `X` has another taxon. -/
def trivialSplit (x : X) : Option (Split X) :=
  if h : ({x}ᶜ : Finset X).Nonempty then some ⟨{{x}, {x}ᶜ}, {x}, singleton_nonempty x, h, rfl⟩ else none

/-- The position of a taxon in the ordering `σ`, counted from `0`: `x_{i+1} = σ i`. -/
def pos (σ : Fin (Fintype.card X) ≃ X) (x : X) : ℕ := σ.symm x

/-- The split `s` is interval-realizable for the ordering `σ`: its side avoiding `x₁` is `{x_p, …, x_q}`, counted from
`0`, `1 ≤ p ≤ q < n`. The source: "there exist `p, q`, with `1 < p < q ≤ n`, such that
`S = {x_p, …, x_q} | X - {x_p, …, x_q}`" (Sections 2 and 4.1). Departure from the source: `p ≤ q` in place of `p < q`,
so that the trivial splits `{x_p} | X - {x_p}`, `p ≥ 2`, are interval-realizable; with `p < q` none of them is, and
`Σ ∪ Σ^O` is never circular, against the source's Theorem 2. For a nontrivial split the two conditions agree. -/
def IsIntervalRealizable (σ : Fin (Fintype.card X) ≃ X) (s : Split X) : Prop :=
  ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧ q < Fintype.card X ∧ (univ.filter fun x => p ≤ pos σ x ∧ pos σ x ≤ q) ∈ s.val

/-- The splits of `S` are interval-realizable for `σ`: `σ` is a circular ordering for `S`. -/
def IsCircularFor (σ : Fin (Fintype.card X) ≃ X) (S : Set (Split X)) : Prop :=
  ∀ s ∈ S, IsIntervalRealizable σ s

/-- `S(x₁)`: the side of `s` containing `x₁`, the first taxon of `σ`. -/
def homeSide (σ : Fin (Fintype.card X) ≃ X) (s : Split X) : Finset X :=
  (s.val.filter fun A => ∃ x ∈ A, pos σ x = 0).sup id

/-- `S'(x₁) = X - S(x₁)`: the side of `s` avoiding `x₁`. -/
def awaySide (σ : Fin (Fintype.card X) ≃ X) (s : Split X) : Finset X :=
  (s.val.filter fun A => ∀ x ∈ A, pos σ x ≠ 0).sup id

/-- **The order of processing** (Algorithm 4): `L` lists the nontrivial splits of `S`, once each, "ordered by increasing
size of the split part that contains taxon `x₁`, that is, we have `|S_i(x₁)| ≤ |S_j(x₁)|` for all `1 ≤ i ≤ j ≤ k`".
Splits whose parts containing `x₁` have the same size may come in any order. -/
def IsProcessingOrder (σ : Fin (Fintype.card X) ≃ X) (S : Set (Split X)) (L : List (Split X)) : Prop :=
  L.Nodup ∧ (∀ s, s ∈ L ↔ s ∈ S ∧ ¬ IsTrivialSplit s) ∧
    L.Pairwise fun s t => (homeSide σ s).card ≤ (homeSide σ t).card

/-! ### The state of the algorithm -/

/-- The graph built so far, with its rotation system: a combinatorial map on the darts `ℕ`, whose darts are below
`next`; a colour at each number, at a dart the colour of its edge (the colours at the other numbers play no role:
Algorithm 3 colours all the numbers it reserves, the last two of which never become darts); and, for each taxon `x`, the
dart of the edge `f_x` leaving the labelled vertex `λ(x)`, a vertex of degree one. -/
structure State (X : Type*) [Fintype X] [DecidableEq X] where
  /-- The rotation system, as a combinatorial map. -/
  map : CombinatorialMap ℕ
  /-- The colour of the edge of each dart. -/
  color : ℕ → Option (Split X)
  /-- The dart of `f_x` leaving `λ(x)`. -/
  leaf : X → ℕ
  /-- The darts in use are below `next`. -/
  next : ℕ

/-! ### Algorithm 1 -/

/-- The reversal of darts of the star on `n` leaves: the darts `2i` and `2i + 1`, `i < n`, are the two darts of the
edge `f_{i+1}`. -/
def starRev (n : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm (fun k => if k < 2 * n then (if k % 2 = 0 then k + 1 else k - 1) else k) (by
    intro k
    dsimp only
    split_ifs <;> omega)

/-- The next dart at `v₀` of the star on `n` leaves: `E(v₀) = (f₁, f₂, …, f_n)`, the darts `0, 2, …, 2(n - 1)` in this
cyclic order; each leaf has one dart. -/
def starRotFun (n k : ℕ) : ℕ := if k < 2 * n ∧ k % 2 = 0 then (if k + 2 < 2 * n then k + 2 else 0) else k

/-- The previous dart at `v₀` of the star on `n` leaves. -/
def starRotInv (n k : ℕ) : ℕ := if k < 2 * n ∧ k % 2 = 0 then (if k = 0 then 2 * n - 2 else k - 2) else k

theorem starRotInv_starRotFun (n k : ℕ) : starRotInv n (starRotFun n k) = k := by
  unfold starRotInv starRotFun
  split_ifs <;> first | omega | contradiction

theorem starRotFun_starRotInv (n k : ℕ) : starRotFun n (starRotInv n k) = k := by
  unfold starRotInv starRotFun
  split_ifs <;> omega

/-- The rotation of the star on `n` leaves. -/
def starRot (n : ℕ) : Equiv.Perm ℕ where
  toFun := starRotFun n
  invFun := starRotInv n
  left_inv := starRotInv_starRotFun n
  right_inv := starRotFun_starRotInv n

/-- The map of the star on `n` leaves. -/
def starMap (n : ℕ) : CombinatorialMap ℕ where
  rot := starRot n
  rev := starRev n
  rev_rev k := by
    simp only [starRev, Function.Involutive.coe_toPerm]
    split_ifs <;> omega
  rot_eq_self k h := by
    simp only [starRev, Function.Involutive.coe_toPerm] at h
    simp only [starRot, Equiv.coe_fn_mk, starRotFun]
    split_ifs at h ⊢ <;> omega

/-- **Algorithm 1** (Add trivial splits): the star with centre `v₀` and the leaves `λ(x_i)`, the edge `f_i` coloured by
`{x_i}|X - {x_i}`. -/
def star (σ : Fin (Fintype.card X) ≃ X) : State X where
  map := starMap (Fintype.card X)
  color k := if h : k < 2 * Fintype.card X then trivialSplit (σ ⟨k / 2, by omega⟩) else none
  leaf x := 2 * pos σ x + 1
  next := 2 * Fintype.card X

/-! ### Algorithm 2 -/

/-- The darts `d, d₁, d₂, …` of the walk that leaves each vertex by the first dart after the arrival, in the rotation,
outside the set `skip`, until the dart `target`, in at most `fuel` steps. -/
def walkDarts (M : CombinatorialMap ℕ) (skip : Set ℕ) (target : ℕ) : ℕ → ℕ → List ℕ
  | 0, d => [d]
  | fuel + 1, d =>
    if d = target then [d]
    else d :: walkDarts M skip target fuel ((M.rot ^ Equiv.Perm.returnTime M.rot skipᶜ (M.rev d)) (M.rev d))

/-- The positions of the first and last taxa of `S'(x₁)`: the split is `{x_p, …, x_q} | X - {x_p, …, x_q}`. -/
def firstPos (σ : Fin (Fintype.card X) ≃ X) (s : Split X) : ℕ :=
  sInf (((awaySide σ s).image (pos σ) : Finset ℕ) : Set ℕ)

/-- The position `q` of the last taxon of `S'(x₁)`. -/
def lastPos (σ : Fin (Fintype.card X) ≃ X) (s : Split X) : ℕ := (awaySide σ s).sup (pos σ)

/-- The dart of `f_x` leaving `λ(x)`, for the taxon `x` at the position `i`. -/
def leafAt (σ : Fin (Fintype.card X) ≃ X) (st : State X) (i : ℕ) : ℕ :=
  if h : i < Fintype.card X then st.leaf (σ ⟨i, h⟩) else 0

/-- **Algorithm 2** (Find shortest path): the darts `d₀, …, d_g` of the path `P = (u₀, e₀, u₁, e₁, …, u_g, e_g, w)` from
`u₀ = λ(x_p)` to `w = λ(x_q)`, `d_i` the dart of `e_i` leaving `u_i`. "Set `u₀ = ν(x_p)` and `e₀ = f_p`. [...] Define
`u_i` to be the vertex opposite to `u_{i-1}` across `e_{i-1}`. Define `e_i` to be the first successor of `e_{i-1}` in
`E(u_i)` such that `e_i ∉ {f₁, …, f_n} - {f_q}`, until `e_i = f_q`": the darts skipped are those of the edges `f_x`,
`x ≠ x_q`, at their inner ends. The walk has at most as many steps as there are darts. -/
def pathDarts (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) : List ℕ :=
  walkDarts st.map {d | ∃ x, pos σ x ≠ lastPos σ s ∧ d = st.map.rev (st.leaf x)}
    (st.map.rev (leafAt σ st (lastPos σ s))) st.next (leafAt σ st (firstPos σ s))

/-! ### Algorithm 3 -/

/-- Inserting an edge of darts `a` and `b` in the corners after `y` and after `z` (`CombinatorialMap.insertEdge`;
`y = a` puts `a` alone at a new vertex, and `z = b` puts `b` alone), when `a` and `b` are distinct points that are not
darts; otherwise nothing. -/
def insertAt (M : CombinatorialMap ℕ) (a b y z : ℕ) : CombinatorialMap ℕ :=
  if h : M.rev a = a ∧ M.rev b = b ∧ a ≠ b ∧ (y ∈ M.darts ∨ y = a) ∧ (z ∈ M.darts ∨ z = b) then
    M.insertEdge a b y z h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  else M

/-- Algorithm 3 at an inner vertex `u_i` of the path: the vertex of `y` and `z` is split at the corners after `z` and
after `y`, with a new edge of darts `a` (after `z`, at `u_i`) and `b` (after `y`, at the new vertex `u'_i`)
(`CombinatorialMap.splitVertex`), when `a` and `b` are distinct points that are not darts and `y`, `z` are darts. When
`y = z` there are no edges `l₁, …, l_h` to move, and the new vertex `u'_i` gets only the edge of `a` and `b`
(`insertAt` with `b` alone). -/
def splitAt (M : CombinatorialMap ℕ) (a b y z : ℕ) : CombinatorialMap ℕ :=
  if y = z then insertAt M a b z b
  else if h : M.rev a = a ∧ M.rev b = b ∧ a ≠ b ∧ y ∈ M.darts ∧ z ∈ M.darts then
    M.splitVertex a b y z h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  else M

/-- **Algorithm 3** on the map, along the path of darts `P = [d₀, …, d_g]`, with the new darts from `nx` on. At `u_i`,
`1 ≤ i ≤ g`, with `E(u_i) = (e_{i-1}, r₁, …, r_g, e_i, l₁, …, l_h)`, the vertex is split at the corner after the dart
`d_i` of `e_i` and at the corner after `l_h`, the dart before the dart `rev d_{i-1}` of `e_{i-1}`: the darts
`rev d_{i-1}, r₁, …, r_g, d_i` stay at `u_i` with the dart `nx + 4(i - 1)` of `f_i` after them, and `l₁, …, l_h` go to
`u'_i` with the dart `nx + 4(i - 1) + 1` of `f_i` after them (when `h = 0`, that dart is alone at `u'_i`). Then, for
`1 ≤ i < g`, the edge `e'_i` is inserted with the dart `nx + 4(i - 1) + 2` after the dart of `f_i` at `u'_i`, and the
dart `nx + 4(i - 1) + 3` at `u'_{i+1}` before the dart of `f_{i+1}`, after `l_h` (or after the dart of `f_{i+1}` when
`h = 0`): `E(u'_i) = (l₁, …, l_h, e'_{i-1}, f_i, e'_i)`. -/
def ladder (M : CombinatorialMap ℕ) (P : List ℕ) (nx : ℕ) : CombinatorialMap ℕ :=
  let y : ℕ → ℕ := fun j => M.rot.symm (M.rev (P.getD j 0))
  let z : ℕ → ℕ := fun j => P.getD (j + 1) 0
  let corner : ℕ → ℕ := fun j => if y j = z j then nx + 4 * j + 1 else y j
  let M₁ := (List.range (P.length - 1)).foldl
    (fun M' j => splitAt M' (nx + 4 * j) (nx + 4 * j + 1) (y j) (z j)) M
  (List.range (P.length - 2)).foldl
    (fun M' j => insertAt M' (nx + 4 * j + 2) (nx + 4 * j + 3) (nx + 4 * j + 1) (corner (j + 1))) M₁

/-- **Algorithms 2 and 3** for the split `s`: the path `P` of Algorithm 2, the ladder along it, the new edges `f_i`
coloured by `s` and the edges `e'_i` by the colour of `e_i`, the edge of `d_i`. -/
def step (σ : Fin (Fintype.card X) ≃ X) (st : State X) (s : Split X) : State X :=
  let P := pathDarts σ st s
  { map := ladder st.map P st.next
    color := fun k =>
      if st.next ≤ k ∧ k < st.next + 4 * (P.length - 1) then
        (if (k - st.next) % 4 < 2 then some s else st.color (P.getD ((k - st.next) / 4 + 1) 0))
      else st.color k
    leaf := st.leaf
    next := st.next + 4 * (P.length - 1) }

/-! ### Algorithm 4 -/

/-- **Algorithm 4** (Plane splits graph): Algorithm 1, then Algorithms 2 and 3 for each split of `L` in turn. -/
def run (σ : Fin (Fintype.card X) ≃ X) (L : List (Split X)) : State X :=
  L.foldl (step σ) (star σ)

end External.DressHuson2004
