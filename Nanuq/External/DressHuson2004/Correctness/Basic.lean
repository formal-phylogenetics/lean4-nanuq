module

public import Nanuq.External.DressHuson2004.Algorithm
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The Circular Network Algorithm: the invariant of its proofs

The proofs of `Nanuq/External/DressHuson2004/Correctness.lean` follow the source's induction on the splits added
(proof of Theorem 3: "By induction. Algorithm 1 starts the induction"). This module states what the induction keeps:
`Inv σ T st`, for the state `st` after the nontrivial splits `T`.

## Definitions

* `toFin M N`: a map on the darts `ℕ` whose darts are below `N`, read on `Fin N`, where the theorems on finite maps of
  `Nanuq/Basic/Planar/CombinatorialMap.lean` apply.
* `DartWalk`, `DartCycle`, `OnDartCycle`, `DartBlob`: walks, cycles and blobs of a map, as lists of darts.
* `Sep`: a split separates two taxa. `withTrivial T`: the splits `T` with the trivial ones, the splits `Σ` represented
  after the splits `T` (`outputSplits` of `Correctness.lean`). `incPairs T`: the ordered pairs of incompatible splits.
  The facts on splits that the proofs share follow them: a split is `{A, Aᶜ}` for each of its sides
  (`split_val_eq`), compatibility (`compatible_comm`, `compatible_self`, `compatible_of_isTrivialSplit`), the trivial
  splits `trivialSplit x` (`trivialSplit_inj`) and the side `S'(x₁)` (`awaySide_eq`, `awaySide_spec`).
* `outerPiece`, `outerList`, `OuterFace`: the outer face, read from `λ(x₁)` round to `λ(x₁)`, as pieces from each
  labelled vertex to the next ("By construction, the path `P` runs anticlockwise along the frontier of `G`, skipping
  intermediate leaf edges", proof of Lemma 1). Between `λ(x_{i+1})` and `λ(x_{i+2})` it crosses once each split of
  `T` separating `x_{i+1}` from `x_{i+2}`, and nothing else. Each split has two darts on it, those of one edge exactly
  when it is compatible with all others.
* `IsQuad`: the face of a dart is a parallelogram ("By construction, all bounded faces of the plane graph computed by
  Algorithm 4 are parallelograms").
* `Sides`: the sides of the splits at each vertex, a map `Φ` from the darts to sets of splits that changes by the colour
  of an edge across it, and such that some walk between two vertices has as many edges as splits separate them: the
  colouring is isometric. The source's "Claim: `G_t` is a splits graph with isometric coloring" is argued through it,
  in place of the source's "clearly" and "by induction" (the departure is described at `Sides`).
* `Inv`: the invariant. Besides what the source's induction needs, it carries facts on the blobs of the output, which
  the source does not state and NANUQ's Lemma 28 uses. `StepHyp`: the hypotheses of a step (Algorithm 4's order of
  processing).

## Representations

* **Positions.** The taxa are `σ 0, …, σ (n - 1)`; `leafAt σ st i` is the dart of the edge `f` leaving `λ(σ i)`. The
  outer face is read from position `0` on, and the piece from position `i` goes to position `i + 1` modulo `n`.
* **Faces and vertices of a map on `ℕ`** are orbits of `face` and `rot`, through `SameFace` and `SameVertex`; the
  theorems that count them need a finite type of darts, hence `toFin`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### A map on `ℕ` read on `Fin N` -/

/-- The map `M` on `ℕ` read on `Fin N`, when no number from `N` on is a dart; otherwise the map without darts. -/
def toFin (M : CombinatorialMap ℕ) (N : ℕ) : CombinatorialMap (Fin N) :=
  if h : ∀ k, N ≤ k → M.rev k = k then
    M.comap Fin.val Fin.val_injective fun k hk => ⟨⟨k, by
      by_contra h'
      exact hk (h k (not_lt.1 h'))⟩, rfl⟩
  else
    { rot := 1, rev := 1, rev_rev := fun _ => rfl, rot_eq_self := fun _ _ => rfl }

/-! ### Walks, cycles and blobs of a map -/

/-- A walk of the map `M` from the vertex of `a` to the vertex of `b` through the darts `w`: each dart of `w` leaves the
vertex where the previous one arrives. The empty walk joins `a` to the darts at its vertex. -/
def DartWalk (M : CombinatorialMap ℕ) : ℕ → List ℕ → ℕ → Prop
  | a, [], b => M.SameVertex a b
  | a, k :: w, b => k ∈ M.darts ∧ M.SameVertex a k ∧ DartWalk M (M.rev k) w b

/-- A cycle of the map `M`: at least three darts, each leaving the vertex where the previous one arrives, cyclically, at
pairwise distinct vertices. -/
def DartCycle (M : CombinatorialMap ℕ) (w : List ℕ) : Prop :=
  3 ≤ w.length ∧ (∀ k ∈ w, k ∈ M.darts) ∧
    (∀ i < w.length, M.SameVertex (M.rev (w.getD i 0)) (w.getD ((i + 1) % w.length) 0)) ∧
    w.Pairwise fun a b => ¬ M.SameVertex a b

/-- The edges of the darts `k` and `k'` lie on a common cycle of `M`. -/
def OnDartCycle (M : CombinatorialMap ℕ) (k k' : ℕ) : Prop :=
  ∃ w, DartCycle M w ∧ (k ∈ w ∨ M.rev k ∈ w) ∧ (k' ∈ w ∨ M.rev k' ∈ w)

/-- The edges of the darts `k` and `k'` are in one blob of `M`: a chain of cycles, each sharing an edge with the next,
joins them (`Nanuq.InSameBlob` on the graph of the map). -/
def DartBlob (M : CombinatorialMap ℕ) : ℕ → ℕ → Prop := Relation.TransGen (OnDartCycle M)

/-! ### Splits -/

/-- The split `c` separates the taxa `x` and `y`. -/
def Sep (c : Split X) (x y : X) : Prop := ∃ A ∈ c.val, x ∈ A ∧ y ∉ A

/-- The splits `Σ = Σ^O ∪ Σ^I` represented after the nontrivial splits `T`: those of `T` and the trivial ones. -/
def withTrivial (T : Set (Split X)) : Set (Split X) := T ∪ {s | IsTrivialSplit s}

/-- The ordered pairs of incompatible splits of `T`. -/
def incPairs (T : Set (Split X)) : Set (Split X × Split X) := {p | p.1 ∈ T ∧ p.2 ∈ T ∧ ¬ p.1.Compatible p.2}

/-- A split is the pair of any of its sides and its complement. -/
theorem split_val_eq {c : Split X} {A : Finset X} (hA : A ∈ c.val) : c.val = {A, Aᶜ} := by
  obtain ⟨B, -, -, hB⟩ := c.property
  rw [hB] at hA ⊢
  rcases mem_insert.1 hA with rfl | hA
  · rfl
  · rw [mem_singleton.1 hA, compl_compl, pair_comm]

/-- The sides of a split are nonempty. -/
theorem split_side_nonempty {c : Split X} {A : Finset X} (hA : A ∈ c.val) : A.Nonempty := by
  obtain ⟨B, hB1, hB2, hB⟩ := c.property
  rw [hB] at hA
  rcases mem_insert.1 hA with rfl | hA
  · exact hB1
  · rw [mem_singleton.1 hA]
    exact hB2

/-- A split separates two taxa exactly when one of its sides holds one of them and not the other. -/
theorem sep_iff_of_mem {c : Split X} {A : Finset X} (hA : A ∈ c.val) {x y : X} :
    Sep c x y ↔ ¬ (x ∈ A ↔ y ∈ A) := by
  rw [Sep, split_val_eq hA]
  simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, mem_compl]
  tauto

/-- Compatibility is symmetric. -/
theorem compatible_comm {c t : Split X} (h : c.Compatible t) : t.Compatible c := by
  obtain ⟨A, hA, B, hB, hAB⟩ := h
  exact ⟨B, hB, A, hA, hAB.symm⟩

/-- A split is compatible with itself. -/
theorem compatible_self (c : Split X) : c.Compatible c := by
  obtain ⟨A, -, -, hA⟩ := c.property
  exact ⟨A, by rw [hA]; simp, Aᶜ, by rw [hA]; simp, disjoint_compl_right⟩

/-- A trivial split is compatible with every split. -/
theorem compatible_of_isTrivialSplit {t : Split X} (ht : IsTrivialSplit t) (c : Split X) :
    c.Compatible t ∧ t.Compatible c := by
  obtain ⟨A, hA, hA1⟩ := ht
  obtain ⟨x, rfl⟩ := card_eq_one.1 hA1
  obtain ⟨B, -, -, hB⟩ := c.property
  -- the side of `c` avoiding `x`
  obtain ⟨B', hB', hx⟩ : ∃ B' ∈ c.val, x ∉ B' := by
    by_cases hx : x ∈ B
    · exact ⟨Bᶜ, by rw [hB]; simp, by simpa using hx⟩
    · exact ⟨B, by rw [hB]; simp, hx⟩
  exact ⟨⟨B', hB', {x}, hA, disjoint_singleton_right.2 hx⟩, ⟨{x}, hA, B', hB', disjoint_singleton_left.2 hx⟩⟩

/-- The split `{x}|X - {x}`. -/
theorem trivialSplit_val {x : X} {c : Split X} (h : trivialSplit x = some c) : c.val = {{x}, {x}ᶜ} := by
  unfold trivialSplit at h
  split_ifs at h
  rw [← Option.some_injective _ h]

/-- The split `{x}|X - {x}` is trivial. -/
theorem isTrivialSplit_of_trivialSplit_eq {x : X} {c : Split X} (h : trivialSplit x = some c) :
    IsTrivialSplit c :=
  ⟨{x}, by rw [trivialSplit_val h]; exact mem_insert_self _ _, card_singleton x⟩

/-- A trivial split is `{x}|X - {x}` for a taxon `x`. -/
theorem exists_trivialSplit_eq {c : Split X} (hc : IsTrivialSplit c) : ∃ x, trivialSplit x = some c := by
  obtain ⟨A, hA, hA1⟩ := hc
  obtain ⟨x, rfl⟩ := card_eq_one.1 hA1
  have hv := split_val_eq hA
  have hne : ({x}ᶜ : Finset X).Nonempty := split_side_nonempty (c := c) (by rw [hv]; simp)
  refine ⟨x, ?_⟩
  rw [trivialSplit, dite_eq_left hne]
  exact congrArg some (Subtype.ext hv.symm)

/-- With at least three taxa, the trivial splits of distinct taxa are distinct. -/
theorem trivialSplit_inj (h3 : 3 ≤ Fintype.card X) {x y : X} (h : trivialSplit x = trivialSplit y) : x = y := by
  have hne : ∀ z : X, ({z}ᶜ : Finset X).Nonempty := fun z => by
    rw [← card_pos, card_compl, card_singleton]
    omega
  simp only [trivialSplit, hne, ↓reduceDIte, Option.some.injEq] at h
  have h' : ({{x}, {x}ᶜ} : Finset (Finset X)) = {{y}, {y}ᶜ} := congrArg Subtype.val h
  have hx : ({x} : Finset X) ∈ ({{y}, {y}ᶜ} : Finset (Finset X)) := h' ▸ mem_insert_self _ _
  rcases mem_insert.1 hx with h1 | h1
  · exact singleton_inj.1 h1
  · have h2 := congrArg card (mem_singleton.1 h1)
    rw [card_singleton, card_compl, card_singleton] at h2
    omega

omit [DecidableEq X] in
/-- A taxon has position `0` exactly when it is `x₁`. -/
theorem pos_eq_zero_iff {σ : Fin (Fintype.card X) ≃ X} (h : 0 < Fintype.card X) {x : X} :
    External.DressHuson2004.pos σ x = 0 ↔ x = σ ⟨0, h⟩ := by
  unfold External.DressHuson2004.pos
  constructor
  · intro hx
    rw [← σ.apply_symm_apply x]
    exact congrArg σ (Fin.ext hx)
  · rintro rfl
    simp

/-- `S'(x₁)` is the side avoiding `x₁`. -/
theorem awaySide_eq {σ : Fin (Fintype.card X) ≃ X} (h : 0 < Fintype.card X) {c : Split X} {A : Finset X}
    (hA : A ∈ c.val) (hx : σ ⟨0, h⟩ ∉ A) : awaySide σ c = A := by
  unfold awaySide
  rw [split_val_eq hA, filter_insert, ite_eq_left, filter_singleton, ite_eq_right]
  · simp
  · push Not
    exact ⟨σ ⟨0, h⟩, mem_compl.2 hx, (pos_eq_zero_iff h).2 rfl⟩
  · intro x hxA hx0
    exact hx ((pos_eq_zero_iff h).1 hx0 ▸ hxA)

/-- The side `S'(x₁)` of a split avoiding `x₁` is one of its sides, and `x₁` avoids it. -/
theorem awaySide_spec (h : 0 < Fintype.card X) (σ : Fin (Fintype.card X) ≃ X) (c : Split X) :
    awaySide σ c ∈ c.val ∧ σ ⟨0, h⟩ ∉ awaySide σ c := by
  obtain ⟨B, -, -, hB⟩ := c.property
  by_cases hx : σ ⟨0, h⟩ ∈ B
  · have hB' : Bᶜ ∈ c.val := by rw [hB]; simp
    rw [awaySide_eq h hB' (by simpa using hx)]
    exact ⟨hB', by simpa using hx⟩
  · have hB' : B ∈ c.val := by rw [hB]; simp
    rw [awaySide_eq h hB' hx]
    exact ⟨hB', hx⟩

/-- The side `S'(x₁)` of a split avoiding `x₁` is one of its sides. -/
theorem awaySide_mem (h : 0 < Fintype.card X) (σ : Fin (Fintype.card X) ≃ X) (c : Split X) : awaySide σ c ∈ c.val :=
  (awaySide_spec h σ c).1

/-- The position after `i`, modulo `n`. -/
theorem val_finRotate {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = (i + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simp
  · rw [Nat.mod_eq_of_lt (by have := Fin.val_lt_last h; omega)]

/-! ### The outer face -/

/-- The piece of the outer face from `λ(σ i)` to `λ(σ (i + 1))`, positions modulo `n`: the dart of the edge `f` leaving
`λ(σ i)`, the darts `seg i`, and the dart of the edge `f` arriving at `λ(σ (i + 1))`. -/
def outerPiece (σ : Fin (Fintype.card X) ≃ X) (st : State X) (seg : ℕ → List ℕ) (i : ℕ) : List ℕ :=
  leafAt σ st i :: (seg i ++ [st.map.rev (leafAt σ st ((i + 1) % Fintype.card X))])

/-- The darts of the outer face, from `λ(σ 0)` round to it: the pieces from each position to the next. -/
def outerList (σ : Fin (Fintype.card X) ≃ X) (st : State X) (seg : ℕ → List ℕ) : List ℕ :=
  (List.range (Fintype.card X)).flatMap (outerPiece σ st seg)

/-- **The outer face**, given by the darts `seg i` between consecutive labelled vertices: each piece runs along the face
permutation; the darts of the face are distinct; between `λ(σ i)` and `λ(σ (i + 1))` the outer face crosses once each
split of `T` that separates `σ i` from `σ (i + 1)`, and no other edge; and two darts of the outer face with the same
colour are the two darts of one edge exactly when that colour is compatible with all the splits of `T`. -/
structure OuterFace (σ : Fin (Fintype.card X) ≃ X) (T : Set (Split X)) (st : State X) (seg : ℕ → List ℕ) :
    Prop where
  chain : ∀ i < Fintype.card X, (outerPiece σ st seg i).IsChain fun a b => st.map.face a = b
  nodup : (outerList σ st seg).Nodup
  color_nodup : ∀ i < Fintype.card X, ((seg i).map st.color).Nodup
  color_iff : ∀ (i : Fin (Fintype.card X)) (c : Split X),
    some c ∈ (seg i).map st.color ↔ c ∈ T ∧ Sep c (σ i) (σ (finRotate _ i))
  pair : ∀ k ∈ outerList σ st seg, ∀ k' ∈ outerList σ st seg, k ≠ k' → st.color k' = st.color k →
    (k' = st.map.rev k ↔ ∀ c, st.color k = some c → ∀ t ∈ T, c.Compatible t)

/-! ### Bounded faces and sides -/

/-- The face of the dart `k` is a parallelogram: four darts, the opposite ones of the same colour, the two colours
different, and the opposite vertices distinct. -/
def IsQuad (st : State X) (k : ℕ) : Prop :=
  (st.map.face ^ 4) k = k ∧ st.color ((st.map.face ^ 2) k) = st.color k ∧
    st.color ((st.map.face ^ 3) k) = st.color (st.map.face k) ∧ st.color k ≠ st.color (st.map.face k) ∧
    ¬ st.map.SameVertex k ((st.map.face ^ 2) k) ∧ ¬ st.map.SameVertex (st.map.face k) ((st.map.face ^ 3) k)

/-- **The sides of the splits** at the vertices: `Φ k` is the set of splits whose side avoiding `x₁` holds the vertex
of the dart `k`. It is constant on vertices, changes by the colour of an edge across it, is read off the labels, and
between any two vertices some walk has as many edges as splits separate them. Then every walk has at least as many
edges as splits separate its ends, and a walk with exactly that many uses each of them once and no other colour
(`DartWalk.card_symmDiff_le`, `DartWalk.nodup_of_length_eq`): the colouring is isometric.

Departure from the source: its proof of Theorem 3 ("Claim: `G_t` is a splits graph with isometric coloring") takes two
vertices `v, w` of `G_t`. For `v, w` "in the same connected component of `G_t`", on one side of `S_t`, it says
"clearly `d_{G_t}(v, w) = |C_t(v, w)|`"; for `v, w` on the two sides it reroutes a shortest path of `G_{t-1}` along
the path `P` and inserts an edge of colour `S_t`; and it ends "by induction, no shortest path from `v` to `w` in `G_t`
can use other colors". It gives no argument for "clearly" and for "by induction". The induction carries `Φ` instead:
the lower bound above takes the place of "by induction", and `sides_step` builds a walk with as many edges as splits
separate its ends in three cases, two with both ends on one side of `S_t` (`walk_off_off`, `walk_on_on`), in place of
"clearly", and one with its ends on the two sides (`walk_on_off`), the source's construction. -/
structure Sides (σ : Fin (Fintype.card X) ≃ X) (T : Set (Split X)) (st : State X) (Φ : ℕ → Finset (Split X)) :
    Prop where
  rot : ∀ k ∈ st.map.darts, Φ (st.map.rot k) = Φ k
  rev : ∀ k ∈ st.map.darts, Φ (st.map.rev k) = symmDiff (Φ k) (st.color k).toFinset
  leaf : ∀ x c, c ∈ Φ (st.leaf x) ↔ c ∈ withTrivial T ∧ x ∈ awaySide σ c
  walk : ∀ k ∈ st.map.darts, ∀ k' ∈ st.map.darts,
    ∃ w, DartWalk st.map k w k' ∧ w.length = (symmDiff (Φ k) (Φ k')).card

/-! ### The invariant -/

/-- **The invariant of Algorithm 4** after the nontrivial splits `T`, for the ordering `σ`:
* the splits of `T` are nontrivial and interval-realizable;
* the darts are below the counter; each has the colour of its edge, a split of `T` or a trivial one; the dart of the
  edge `f_x` leaving `λ(x)` is alone at its vertex and has the colour `{x}|X - {x}`;
* the map is the rotation system of a simple graph (no loop, no parallel edges) and is planar;
* a split compatible with all the splits of `T` colours a single edge;
* it has `2(|Σ| + |incPairs T|)` darts: one edge for each split and two more for each pair of incompatible splits
  (the count of the proof of Lemma 3);
* the outer face is described by `OuterFace`, every other face is a parallelogram;
* the sides `Φ` make the colouring isometric;
* the edges of a split incompatible with another lie in one blob, and two incompatible splits colour edges in one blob.

The last two fields are facts about the source's algorithm, in its terms (the darts of the map of the state), which the
source does not state: NANUQ's Lemma 28 uses them ("Then any two edges colored by the same split lie in the same blob,
as do frontier edges coloring incompatible splits", NANUQ, lines 1368-1370, `Nanuq.lemma28`), and the induction on the
splits added keeps them with the other fields (`blob_step`, `blob_pair_step`). -/
structure Inv (σ : Fin (Fintype.card X) ≃ X) (T : Set (Split X)) (st : State X) : Prop where
  nontrivial : ∀ t ∈ T, ¬ IsTrivialSplit t
  realizable : ∀ t ∈ T, IsIntervalRealizable σ t
  lt_next : ∀ k ∈ st.map.darts, k < st.next
  color_mem : ∀ k ∈ st.map.darts, ∃ c, st.color k = some c ∧ c ∈ withTrivial T
  color_rev : ∀ k ∈ st.map.darts, st.color (st.map.rev k) = st.color k
  leaf_mem : ∀ x, st.leaf x ∈ st.map.darts
  leaf_rot : ∀ x, st.map.rot (st.leaf x) = st.leaf x
  leaf_color : ∀ x, st.color (st.leaf x) = trivialSplit x
  no_loop : ∀ k ∈ st.map.darts, ¬ st.map.SameVertex k (st.map.rev k)
  no_multi : ∀ k ∈ st.map.darts, ∀ k' ∈ st.map.darts, st.map.SameVertex k k' →
    st.map.SameVertex (st.map.rev k) (st.map.rev k') → k = k'
  single : ∀ k ∈ st.map.darts, ∀ k' ∈ st.map.darts, st.color k' = st.color k →
    (∀ c, st.color k = some c → ∀ t ∈ T, c.Compatible t) → k' = k ∨ k' = st.map.rev k
  planar : (toFin st.map st.next).IsPlanar
  ncard_darts : st.map.darts.ncard = 2 * ((withTrivial T).ncard + (incPairs T).ncard)
  outer : ∃ seg, OuterFace σ T st seg
  bounded : ∀ k ∈ st.map.darts, ¬ st.map.SameFace (leafAt σ st 0) k → IsQuad st k
  sides : ∃ Φ, Sides σ T st Φ
  blob : ∀ k ∈ st.map.darts, ∀ k' ∈ st.map.darts, st.color k' = st.color k →
    (∃ c, st.color k = some c ∧ ∃ t ∈ T, ¬ c.Compatible t) → DartBlob st.map k k'
  blob_pair : ∀ c ∈ T, ∀ c' ∈ T, ¬ c.Compatible c' → ∃ k ∈ st.map.darts, ∃ k' ∈ st.map.darts,
    st.color k = some c ∧ st.color k' = some c' ∧ DartBlob st.map k k'

/-- The hypotheses of a step of Algorithm 4, adding the split `s` after the splits `T`: `s` is nontrivial,
interval-realizable and new, and its side containing `x₁` is at least as large as those of the splits of `T` ("ordered
by increasing size of the split part that contains taxon `x₁`"). -/
structure StepHyp (σ : Fin (Fintype.card X) ≃ X) (T : Set (Split X)) (s : Split X) : Prop where
  nontrivial : ¬ IsTrivialSplit s
  realizable : IsIntervalRealizable σ s
  not_mem : s ∉ T
  order : ∀ t ∈ T, (homeSide σ t).card ≤ (homeSide σ s).card

end External.DressHuson2004.CNA
