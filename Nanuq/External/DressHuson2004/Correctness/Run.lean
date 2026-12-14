module

public import Nanuq.External.DressHuson2004.Correctness.StepBasic
public import Nanuq.External.DressHuson2004.Correctness.StepFaces
public import Nanuq.External.DressHuson2004.Correctness.StepSides

/-!
# The induction of Algorithm 4

The source's induction ("By induction. Algorithm 1 starts the induction"): the star of Algorithm 1 satisfies the
invariant `Inv` with no nontrivial split (`inv_star`); each step keeps it (`inv_step`, from `Nanuq/External/
DressHuson2004/Correctness/StepBasic.lean`, `StepFaces.lean` and `StepSides.lean`); so the output of Algorithm 4
satisfies it for the splits of the order of processing (`inv_run`). The rest of this module reads off the invariant
what the theorems of `Correctness.lean` and NANUQ's Lemma 28 use.

* `inv_star`: the star has the darts `0, …, 2n - 1`, the edges `f_i` of darts `2i`, `2i + 1`, one face
  `0, 1, 2, …, 2n - 1` (`face (2i) = 2i + 1`, `face (2i + 1) = 2i + 2`), with empty pieces between the labelled
  vertices; its sides are `{x₁}|X - {x₁}` at `v₀` and `{x}|X - {x}` with it at `λ(x)`, `x ≠ x₁`; it is planar, being
  built from the map without darts by inserting its edges one by one, each with a new end at a leaf
  (`isPlanar_toFin_insertAt`).
* `inv_step`, `inv_run`.
* `compatible_of_isTrivialSplit`, `incPairs_withTrivial`: a trivial split is compatible with every split.
* `awaySide_mem`: `S'(x₁)` is a side.
* `Inv.sameFace_leaf`: the edges `f_x` leave the labelled vertices on one face.
* `Inv.exists_color`: every split of `Σ` colours an edge.
* `Inv.outer_compatible`, `Inv.outer_incompatible`: on the outer face, a split compatible with all others has the two
  darts of one edge; any other split has two darts of two edges.
* `Inv.ncard_outerEdges`: the outer face has `|Σ_c| + 2|Σ_i|` edges.

The readings rest on one fact: the face of `λ(x₁)` is the set of the darts of the pieces of `OuterFace`, which follow
each other along the face permutation and close up, since `face (rev (leaf x)) = leaf x` at a labelled vertex. A split
of `T` with side `{x_p, …, x_q}` is crossed by the pieces from the positions `p - 1` and `q`, and the trivial split of
`x` has the two darts of `f_x`; the pairing condition of `OuterFace` then says whether these two darts are one edge.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X}

/-! ### Splits and their sides -/

/-- A split is the pair of any of its sides and its complement. -/
private theorem val_eq_of_mem {c : Split X} {A : Finset X} (hA : A ∈ c.val) : c.val = {A, Aᶜ} := by
  obtain ⟨B, -, -, hB⟩ := c.property
  rw [hB] at hA ⊢
  rcases mem_insert.1 hA with rfl | hA
  · rfl
  · rw [mem_singleton.1 hA, compl_compl, pair_comm]

/-- The sides of a split are nonempty. -/
private theorem nonempty_of_mem {c : Split X} {A : Finset X} (hA : A ∈ c.val) : A.Nonempty := by
  obtain ⟨B, hB1, hB2, hB⟩ := c.property
  rw [hB] at hA
  rcases mem_insert.1 hA with rfl | hA
  · exact hB1
  · rw [mem_singleton.1 hA]
    exact hB2

/-- A split separates two taxa exactly when one of its sides holds one of them and not the other. -/
private theorem sep_iff {c : Split X} {A : Finset X} (hA : A ∈ c.val) {x y : X} :
    Sep c x y ↔ ¬ (x ∈ A ↔ y ∈ A) := by
  rw [Sep, val_eq_of_mem hA]
  simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, mem_compl]
  tauto

/-- The split `{x}|X - {x}`. -/
private theorem trivialSplit_val {x : X} {c : Split X} (h : trivialSplit x = some c) : c.val = {{x}, {x}ᶜ} := by
  unfold trivialSplit at h
  split_ifs at h
  rw [← Option.some_injective _ h]

/-- The split `{x}|X - {x}` is trivial. -/
private theorem isTrivialSplit_of_eq {x : X} {c : Split X} (h : trivialSplit x = some c) : IsTrivialSplit c :=
  ⟨{x}, by rw [trivialSplit_val h]; exact mem_insert_self _ _, card_singleton x⟩

/-- A trivial split is `{x}|X - {x}` for a taxon `x`. -/
private theorem exists_trivialSplit_eq {c : Split X} (hc : IsTrivialSplit c) : ∃ x, trivialSplit x = some c := by
  obtain ⟨A, hA, hA1⟩ := hc
  obtain ⟨x, rfl⟩ := card_eq_one.1 hA1
  have hv := val_eq_of_mem hA
  have hne : ({x}ᶜ : Finset X).Nonempty := nonempty_of_mem (c := c) (by rw [hv]; simp)
  refine ⟨x, ?_⟩
  rw [trivialSplit, dite_eq_left hne]
  exact congrArg some (Subtype.ext hv.symm)

/-- With three taxa or more, the trivial splits of two taxa differ. -/
private theorem eq_of_trivialSplit_eq (h3 : 3 ≤ Fintype.card X) {x y : X} {c : Split X}
    (hx : trivialSplit x = some c) (hy : trivialSplit y = some c) : x = y := by
  have h : ({x} : Finset X) ∈ c.val := by rw [trivialSplit_val hx]; exact mem_insert_self _ _
  rw [trivialSplit_val hy, mem_insert, mem_singleton] at h
  rcases h with h | h
  · exact singleton_injective h
  · have := congrArg Finset.card h
    rw [card_singleton, card_compl, card_singleton] at this
    omega

omit [DecidableEq X] in
/-- A taxon has position `0` exactly when it is `x₁`. -/
private theorem pos_eq_zero_iff (h : 0 < Fintype.card X) {x : X} :
    External.DressHuson2004.pos σ x = 0 ↔ x = σ ⟨0, h⟩ := by
  unfold External.DressHuson2004.pos
  constructor
  · intro hx
    rw [← σ.apply_symm_apply x]
    exact congrArg σ (Fin.ext hx)
  · rintro rfl
    simp

/-- `S'(x₁)` is the side avoiding `x₁`. -/
private theorem awaySide_eq (h : 0 < Fintype.card X) {c : Split X} {A : Finset X}
    (hA : A ∈ c.val) (hx : σ ⟨0, h⟩ ∉ A) : awaySide σ c = A := by
  unfold awaySide
  rw [val_eq_of_mem hA, filter_insert, ite_eq_left, filter_singleton, ite_eq_right]
  · simp
  · push Not
    exact ⟨σ ⟨0, h⟩, mem_compl.2 hx, (pos_eq_zero_iff h).2 rfl⟩
  · intro x hxA hx0
    exact hx ((pos_eq_zero_iff h).1 hx0 ▸ hxA)

/-- The side avoiding `x₁` of a split, and that `x₁` avoids it. -/
private theorem awaySide_spec (h : 0 < Fintype.card X) (σ : Fin (Fintype.card X) ≃ X) (c : Split X) :
    awaySide σ c ∈ c.val ∧ σ ⟨0, h⟩ ∉ awaySide σ c := by
  obtain ⟨B, -, -, hB⟩ := c.property
  by_cases hx : σ ⟨0, h⟩ ∈ B
  · have hB' : Bᶜ ∈ c.val := by rw [hB]; simp
    rw [awaySide_eq h hB' (by simpa using hx)]
    exact ⟨hB', by simpa using hx⟩
  · have hB' : B ∈ c.val := by rw [hB]; simp
    rw [awaySide_eq h hB' hx]
    exact ⟨hB', hx⟩

/-! ### The outer face as a list of darts -/

/-- The position after `i`, modulo `n`. -/
private theorem val_finRotate {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = (i + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simp
  · rw [Nat.mod_eq_of_lt (by have := Fin.val_lt_last h; omega)]

/-- The pieces of the outer face cross a split of interval `[p, q]` from the positions `p - 1` and `q`. -/
private theorem sep_interval_iff {c : Split X} {p q : ℕ} (hpq : p ≤ q)
    (hp : 1 ≤ p) (hq : q < Fintype.card X)
    (hI : (univ.filter fun x => p ≤ External.DressHuson2004.pos σ x ∧ External.DressHuson2004.pos σ x ≤ q) ∈ c.val)
    (i : Fin (Fintype.card X)) : Sep c (σ i) (σ (finRotate _ i)) ↔ (i : ℕ) = p - 1 ∨ (i : ℕ) = q := by
  have hmem : ∀ x, x ∈ (univ.filter fun x => p ≤ External.DressHuson2004.pos σ x ∧
      External.DressHuson2004.pos σ x ≤ q) ↔ p ≤ External.DressHuson2004.pos σ x ∧
      External.DressHuson2004.pos σ x ≤ q := fun x => by simp
  rw [sep_iff hI, hmem, hmem]
  simp only [External.DressHuson2004.pos, Equiv.symm_apply_apply]
  rw [val_finRotate]
  rcases Nat.lt_or_ge ((i : ℕ) + 1) (Fintype.card X) with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show (i : ℕ) + 1 = Fintype.card X by omega, Nat.mod_self]
    omega

/-- A chain of the face permutation from `a` reaches each of its darts. -/
private theorem exists_pow_of_isChain {M : CombinatorialMap ℕ} :
    ∀ {a : ℕ} {l : List ℕ}, (a :: l).IsChain (fun a b => M.face a = b) → ∀ b ∈ a :: l, ∃ m : ℕ, (M.face ^ m) a = b
  | a, [], _, b, hb => ⟨0, by rw [List.mem_singleton.1 hb]; rfl⟩
  | a, c :: l, h, b, hb => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨0, rfl⟩
    · obtain ⟨m, hm⟩ := exists_pow_of_isChain h.2 b hb
      exact ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply, h.1, hm]⟩

/-- In a chain ending at `r`, every other element has a successor. -/
private theorem exists_rel_of_isChain {R : ℕ → ℕ → Prop} {r : ℕ} :
    ∀ {l : List ℕ}, (l ++ [r]).IsChain R → ∀ k ∈ l, ∃ k' ∈ l ++ [r], R k k'
  | [], _, k, hk => absurd hk List.not_mem_nil
  | a :: l, h, k, hk => by
    obtain ⟨b, l', hbl⟩ : ∃ b l', l ++ [r] = b :: l' := List.exists_cons_of_ne_nil (by simp)
    have h' : (a :: b :: l').IsChain R := by rw [← hbl]; exact h
    rw [List.isChain_cons_cons] at h'
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨b, by rw [List.cons_append, hbl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), h'.1⟩
    · obtain ⟨k', hk', hR⟩ := exists_rel_of_isChain (hbl ▸ h'.2) k hk
      exact ⟨k', List.mem_cons_of_mem _ hk', hR⟩

/-- The face permutation maps darts to darts. -/
private theorem face_mem_darts {M : CombinatorialMap ℕ} {k : ℕ} (hk : k ∈ M.darts) : M.face k ∈ M.darts := by
  show M.rot (M.rev k) ∈ M.darts
  rw [M.rot_mem_darts_iff]
  show M.rev (M.rev k) ≠ M.rev k
  rw [M.rev_rev]
  exact fun h => hk h.symm

/-- The powers of the face permutation map darts to darts. -/
private theorem pow_face_mem_darts {M : CombinatorialMap ℕ} {k : ℕ} (hk : k ∈ M.darts) (m : ℕ) :
    (M.face ^ m) k ∈ M.darts := by
  induction m with
  | zero => exact hk
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact face_mem_darts ih

/-- The dart of `f` leaving the labelled vertex at the position `i`. -/
private theorem leafAt_of_lt {i : ℕ} (h : i < Fintype.card X) :
    leafAt σ st i = st.leaf (σ ⟨i, h⟩) :=
  dite_eq_left h

/-- The dart of `f_x` is the one at the position of `x`. -/
private theorem leafAt_pos (σ : Fin (Fintype.card X) ≃ X) (st : State X) (x : X) :
    leafAt σ st (External.DressHuson2004.pos σ x) = st.leaf x := by
  simp only [External.DressHuson2004.pos]
  rw [leafAt_of_lt (σ.symm x).isLt]
  simp

variable {seg : ℕ → List ℕ}

/-- After the dart of `f_x` arriving at `λ(x)`, the face goes on by the dart of `f_x` leaving it. -/
private theorem face_rev_leaf (hI : Inv σ T st) (x : X) : st.map.face (st.map.rev (st.leaf x)) = st.leaf x := by
  show st.map.rot (st.map.rev (st.map.rev (st.leaf x))) = st.leaf x
  rw [st.map.rev_rev, hI.leaf_rot]

/-- The darts of the outer face are those of its pieces. -/
private theorem mem_outerList_iff_piece {k : ℕ} :
    k ∈ outerList σ st seg ↔ ∃ i < Fintype.card X, k ∈ outerPiece σ st seg i := by
  simp [outerList, List.mem_flatMap]

/-- The darts of the piece from position `i` follow its first dart on the face. -/
private theorem exists_pow_of_mem_piece (hseg : OuterFace σ T st seg) {i : ℕ} (hi : i < Fintype.card X) {k : ℕ}
    (hk : k ∈ outerPiece σ st seg i) : ∃ m : ℕ, (st.map.face ^ m) (leafAt σ st i) = k :=
  exists_pow_of_isChain (hseg.chain i hi) k hk

/-- The edges `f` of the labelled vertices leave them on the face of `λ(x₁)`. -/
private theorem sameFace_leafAt (hI : Inv σ T st) (hseg : OuterFace σ T st seg) :
    ∀ i < Fintype.card X, st.map.SameFace (leafAt σ st 0) (leafAt σ st i)
  | 0, _ => Equiv.Perm.SameCycle.refl _ _
  | i + 1, hi => by
    have ih := sameFace_leafAt hI hseg i (by omega)
    obtain ⟨m, hm⟩ := exists_pow_of_mem_piece hseg (i := i) (by omega)
      (k := st.map.rev (leafAt σ st ((i + 1) % Fintype.card X))) (by simp [outerPiece])
    rw [Nat.mod_eq_of_lt hi] at hm
    refine ih.trans ⟨((m + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hm, leafAt_of_lt hi, face_rev_leaf hI]

/-- The darts of the pieces are darts of the face of `λ(x₁)`. -/
private theorem mem_darts_sameFace_of_mem (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {k : ℕ}
    (hk : k ∈ outerList σ st seg) : k ∈ st.map.darts ∧ st.map.SameFace (leafAt σ st 0) k := by
  obtain ⟨i, hi, hk⟩ := mem_outerList_iff_piece.1 hk
  obtain ⟨m, rfl⟩ := exists_pow_of_mem_piece hseg hi hk
  have hd : leafAt σ st i ∈ st.map.darts := by rw [leafAt_of_lt hi]; exact hI.leaf_mem _
  exact ⟨pow_face_mem_darts hd m, (sameFace_leafAt hI hseg i hi).trans ⟨(m : ℤ), by rw [zpow_natCast]⟩⟩

/-- The pieces close up: the face permutation maps the darts of the outer face to darts of the outer face. -/
private theorem face_mem_outerList (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {k : ℕ}
    (hk : k ∈ outerList σ st seg) : st.map.face k ∈ outerList σ st seg := by
  obtain ⟨i, hi, hk⟩ := mem_outerList_iff_piece.1 hk
  have hchain := hseg.chain i hi
  have heq : outerPiece σ st seg i =
      (leafAt σ st i :: seg i) ++ [st.map.rev (leafAt σ st ((i + 1) % Fintype.card X))] := rfl
  rw [heq] at hchain hk
  rcases List.mem_append.1 hk with hk | hk
  · obtain ⟨k', hk', hR⟩ := exists_rel_of_isChain hchain k hk
    rw [hR]
    exact mem_outerList_iff_piece.2 ⟨i, hi, heq ▸ hk'⟩
  · have hi' : (i + 1) % Fintype.card X < Fintype.card X := Nat.mod_lt _ (by omega)
    rw [List.mem_singleton.1 hk, leafAt_of_lt hi', face_rev_leaf hI, ← leafAt_of_lt hi']
    exact mem_outerList_iff_piece.2 ⟨_, hi', List.mem_cons_self ..⟩

/-- **The outer face is the face of `λ(x₁)`**: its darts are those of the pieces. -/
private theorem mem_outerList_iff (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (h0 : 0 < Fintype.card X)
    {k : ℕ} : k ∈ outerList σ st seg ↔ k ∈ st.map.darts ∧ st.map.SameFace (leafAt σ st 0) k := by
  refine ⟨mem_darts_sameFace_of_mem hI hseg, fun hk => ?_⟩
  obtain ⟨m, hm⟩ := hk.2
  set S := (outerList σ st seg).toFinset
  have hmaps : ∀ a ∈ S, st.map.face a ∈ S := fun a ha =>
    List.mem_toFinset.2 (face_mem_outerList hI hseg (List.mem_toFinset.1 ha))
  -- the face permutation is onto the finite set `S` it maps into itself
  have hsurj := surj_on_of_inj_on_of_card_le (s := S) (t := S) (fun a _ => st.map.face a) hmaps
    (fun _ _ _ _ h => st.map.face.injective h) le_rfl
  have hinv : ∀ a ∈ S, st.map.face⁻¹ a ∈ S := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := hsurj a ha
    simpa using hb
  have h0S : leafAt σ st 0 ∈ S :=
    List.mem_toFinset.2 (mem_outerList_iff_piece.2 ⟨0, h0, List.mem_cons_self ..⟩)
  have hall : ∀ m : ℤ, (st.map.face ^ m) (leafAt σ st 0) ∈ S := by
    intro m
    induction m using Int.induction_on with
    | zero => simpa using h0S
    | succ m ih =>
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
      exact hmaps _ ih
    | pred m ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact hinv _ ih
  exact List.mem_toFinset.1 (hm ▸ hall m)

/-- Two pieces from different positions have no common dart of their inner parts. -/
private theorem seg_disjoint (hseg : OuterFace σ T st seg) {i j : ℕ} (hi : i < Fintype.card X)
    (hj : j < Fintype.card X) (hij : i ≠ j) {k : ℕ} (hk : k ∈ seg i) (hk' : k ∈ seg j) : False := by
  have h := (List.nodup_flatMap.1 hseg.nodup).2
  have : Std.Symm (Function.onFun List.Disjoint (outerPiece σ st seg)) := ⟨fun _ _ h => h.symm⟩
  have hd : List.Disjoint (outerPiece σ st seg i) (outerPiece σ st seg j) :=
    h.forall (List.mem_range.2 hi) (List.mem_range.2 hj) hij
  exact hd (show k ∈ outerPiece σ st seg i by simp [outerPiece, hk])
    (show k ∈ outerPiece σ st seg j by simp [outerPiece, hk'])

/-- The darts of the inner part of a piece are on the outer face. -/
private theorem mem_outerList_of_mem_seg {i : ℕ} (hi : i < Fintype.card X) {k : ℕ} (hk : k ∈ seg i) :
    k ∈ outerList σ st seg :=
  mem_outerList_iff_piece.2 ⟨i, hi, by simp [outerPiece, hk]⟩

/-- **Each split of `Σ` has two darts on the outer face**: two crossings of the interval of a split of `T`, and the two
darts of the edge `f_x` of a trivial split. -/
private theorem exists_two (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {c : Split X} (hc : c ∈ withTrivial T) :
    ∃ k ∈ outerList σ st seg, ∃ k' ∈ outerList σ st seg, k ≠ k' ∧ st.color k = some c ∧ st.color k' = some c := by
  rcases hc with hc | hc
  · obtain ⟨p, q, hp, hpq, hq, hI'⟩ := hI.realizable c hc
    have hcross : ∀ i : Fin (Fintype.card X), ((i : ℕ) = p - 1 ∨ (i : ℕ) = q) →
        ∃ k ∈ seg i, st.color k = some c := by
      intro i hi
      have := (hseg.color_iff i c).2 ⟨hc, (sep_interval_iff hpq hp hq hI' i).2 hi⟩
      obtain ⟨k, hk, hkc⟩ := List.mem_map.1 this
      exact ⟨k, hk, hkc⟩
    obtain ⟨k, hk, hkc⟩ := hcross ⟨q, hq⟩ (Or.inr rfl)
    obtain ⟨k', hk', hk'c⟩ := hcross ⟨p - 1, by omega⟩ (Or.inl rfl)
    refine ⟨k, mem_outerList_of_mem_seg hq hk, k', mem_outerList_of_mem_seg (by omega) hk', fun h => ?_, hkc, hk'c⟩
    exact seg_disjoint hseg hq (by omega : p - 1 < Fintype.card X) (by omega) hk (h ▸ hk')
  · obtain ⟨x, hx⟩ := exists_trivialSplit_eq hc
    have hn := (σ.symm x).isLt
    have hpos : External.DressHuson2004.pos σ x < Fintype.card X := hn
    -- the piece arriving at `λ(x)`
    obtain ⟨j, hj, hjx⟩ : ∃ j < Fintype.card X, (j + 1) % Fintype.card X = External.DressHuson2004.pos σ x := by
      rcases Nat.eq_zero_or_pos (External.DressHuson2004.pos σ x) with h | h
      · exact ⟨Fintype.card X - 1, by omega, by rw [h, Nat.sub_add_cancel (by omega), Nat.mod_self]⟩
      · exact ⟨External.DressHuson2004.pos σ x - 1, by omega, by rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hpos]⟩
    refine ⟨st.leaf x, mem_outerList_iff_piece.2 ⟨_, hpos, by simp [outerPiece, leafAt_pos]⟩,
      st.map.rev (st.leaf x), mem_outerList_iff_piece.2 ⟨j, hj, by simp [outerPiece, hjx, leafAt_pos]⟩,
      fun h => hI.leaf_mem x h.symm, ?_, ?_⟩
    · rw [hI.leaf_color, hx]
    · rw [hI.color_rev _ (hI.leaf_mem x), hI.leaf_color, hx]

/-- A split has a side, so the taxa are not empty. -/
private theorem card_pos_of_split (c : Split X) : 0 < Fintype.card X := by
  obtain ⟨B, hB, -, -⟩ := c.property
  obtain ⟨x, -⟩ := hB
  exact Fintype.card_pos_iff.2 ⟨x⟩

/-! ### The star of Algorithm 1 -/

section Star

variable {n : ℕ}

/-- The reversal of the star: `2i ↔ 2i + 1`. -/
private theorem starMap_rev (k : ℕ) :
    (starMap n).rev k = if k < 2 * n then (if k % 2 = 0 then k + 1 else k - 1) else k :=
  rfl

/-- The rotation of the star. -/
private theorem starMap_rot (k : ℕ) : (starMap n).rot k = starRotFun n k :=
  rfl

/-- The darts of the star are `0, …, 2n - 1`. -/
private theorem mem_darts_starMap {k : ℕ} : k ∈ (starMap n).darts ↔ k < 2 * n := by
  show (starMap n).rev k ≠ k ↔ _
  rw [starMap_rev]
  split_ifs <;> omega

/-- The face permutation of the star: `face (2i) = 2i + 1`, `face (2i + 1) = 2i + 2`, modulo `2n`. -/
private theorem starMap_face {k : ℕ} (hk : k < 2 * n) :
    (starMap n).face k = if k + 1 < 2 * n then k + 1 else 0 := by
  show (starMap n).rot ((starMap n).rev k) = _
  rw [starMap_rev, starMap_rot]
  unfold starRotFun
  split_ifs <;> omega

/-- Round the face of the star from the dart `0`. -/
private theorem starMap_pow_face {m : ℕ} (hm : m < 2 * n) : ((starMap n).face ^ m) 0 = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), starMap_face (by omega), ite_eq_left hm]

/-- The star has one face. -/
private theorem starMap_sameFace {k k' : ℕ} (hk : k < 2 * n) (hk' : k' < 2 * n) : (starMap n).SameFace k k' := by
  have h : ∀ k, k < 2 * n → (starMap n).SameFace 0 k := fun k hk =>
    ⟨(k : ℤ), by rw [zpow_natCast, starMap_pow_face hk]⟩
  exact Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm (h k hk)) (h k' hk')

/-- Round the centre of the star from the dart `0`. -/
private theorem starMap_pow_rot {i : ℕ} (hi : i < n) : ((starMap n).rot ^ i) 0 = 2 * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), starMap_rot]
    unfold starRotFun
    split_ifs <;> omega

/-- The darts `0, 2, …, 2n - 2` are at the centre `v₀`. -/
private theorem starMap_sameVertex {k k' : ℕ} (hk : k < 2 * n) (hk' : k' < 2 * n) (h2 : k % 2 = 0)
    (h2' : k' % 2 = 0) : (starMap n).SameVertex k k' := by
  have h : ∀ k, k < 2 * n → k % 2 = 0 → (starMap n).SameVertex 0 k := fun k hk h2 =>
    ⟨((k / 2 : ℕ) : ℤ), by rw [zpow_natCast, starMap_pow_rot (by omega)]; omega⟩
  exact (h k hk h2).symm.trans (h k' hk' h2')

/-- The darts `1, 3, …, 2n - 1` are alone at the leaves. -/
private theorem starMap_rot_odd {k : ℕ} (h : k % 2 = 1) : (starMap n).rot k = k := by
  rw [starMap_rot]
  unfold starRotFun
  split_ifs <;> omega

/-- A dart at a leaf of the star is alone at its vertex. -/
private theorem eq_of_sameVertex_odd {k k' : ℕ} (h : k % 2 = 1) (hv : (starMap n).SameVertex k k') : k = k' :=
  Equiv.Perm.SameCycle.eq_of_left hv (starMap_rot_odd h)

/-- Two maps with the same rotation and reversal are equal. -/
private theorem combinatorialMap_ext {M N : CombinatorialMap ℕ} (hrot : ∀ k, M.rot k = N.rot k)
    (hrev : ∀ k, M.rev k = N.rev k) : M = N := by
  obtain ⟨r, v, _, _⟩ := M
  obtain ⟨r', v', _, _⟩ := N
  obtain rfl : r = r' := Equiv.ext hrot
  obtain rfl : v = v' := Equiv.ext hrev
  rfl

/-- The star on `j + 1` leaves is the star on `j` leaves with the edge `f_{j+1}` inserted after `f_j` at the centre
(at a new vertex when `j = 0`), its other end alone at a new vertex. -/
private theorem starMap_succ (j : ℕ) :
    starMap (j + 1) =
      insertAt (starMap j) (2 * j) (2 * j + 1) (if j = 0 then 2 * j else 2 * j - 2) (2 * j + 1) := by
  have hcond : (starMap j).rev (2 * j) = 2 * j ∧ (starMap j).rev (2 * j + 1) = 2 * j + 1 ∧ 2 * j ≠ 2 * j + 1 ∧
      ((if j = 0 then 2 * j else 2 * j - 2) ∈ (starMap j).darts ∨ (if j = 0 then 2 * j else 2 * j - 2) = 2 * j) ∧
      (2 * j + 1 ∈ (starMap j).darts ∨ 2 * j + 1 = 2 * j + 1) := by
    refine ⟨by rw [starMap_rev]; split_ifs <;> omega, by rw [starMap_rev]; split_ifs <;> omega, by omega, ?_,
      Or.inr rfl⟩
    split_ifs with h
    · exact Or.inr rfl
    · exact Or.inl (mem_darts_starMap.2 (by omega))
  rw [insertAt, dite_eq_left hcond]
  refine combinatorialMap_ext (fun k => ?_) (fun k => ?_)
  · simp only [CombinatorialMap.insertEdge, Equiv.Perm.mul_apply, Equiv.swap_self, Equiv.refl_apply,
      Equiv.swap_apply_def, starMap_rot]
    unfold starRotFun
    split_ifs <;> omega
  · simp only [CombinatorialMap.insertEdge, Equiv.Perm.mul_apply, Equiv.swap_apply_def, starMap_rev]
    split_ifs <;> omega

/-- The star is planar: it is built from the map without darts by inserting edges with a new end. -/
private theorem isPlanar_toFin_starMap : ∀ j ≤ n, (toFin (starMap j) (2 * n)).IsPlanar
  | 0, _ => by
    have hN : ∀ k, 2 * n ≤ k → (starMap 0).rev k = k := fun k _ => by rw [starMap_rev]; split_ifs <;> omega
    have hd : (toFin (starMap 0) (2 * n)).darts = ∅ := by
      ext i
      rw [mem_darts_toFin_iff hN, mem_darts_starMap]
      simp
    simp [CombinatorialMap.IsPlanar, CombinatorialMap.eulerChar, CombinatorialMap.vertices,
      CombinatorialMap.edges, CombinatorialMap.faces, CombinatorialMap.components, hd]
  | j + 1, hj => by
    have hN : ∀ k, 2 * n ≤ k → (starMap j).rev k = k := fun k _ => by rw [starMap_rev]; split_ifs <;> omega
    rw [starMap_succ]
    exact isPlanar_toFin_insertAt hN (by omega) (by omega) (isPlanar_toFin_starMap j (by omega))
      (Or.inr (Or.inl rfl))

end Star

/-- The position after `i < n` is `i + 1`, or `0` after `n - 1`. -/
private theorem mod_succ_cases {i n : ℕ} (hi : i < n) :
    ((i + 1) % n = i + 1 ∧ i + 1 < n) ∨ ((i + 1) % n = 0 ∧ i + 1 = n) := by
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · exact Or.inr ⟨by rw [show i + 1 = n by omega, Nat.mod_self], by omega⟩

/-- The map of Algorithm 1 is the star. -/
private theorem star_map (σ : Fin (Fintype.card X) ≃ X) : (star σ).map = starMap (Fintype.card X) :=
  rfl

/-- The edge `f_{i+1}` of darts `2i`, `2i + 1` has the colour `{x_{i+1}}|X - {x_{i+1}}`. -/
private theorem star_color_of_lt (σ : Fin (Fintype.card X) ≃ X) {k : ℕ} (hk : k < 2 * Fintype.card X) :
    (star σ).color k = trivialSplit (σ ⟨k / 2, by omega⟩) :=
  dite_eq_left hk

/-- The dart of `f_{i+1}` leaving `λ(x_{i+1})` is `2i + 1`. -/
private theorem star_leafAt (σ : Fin (Fintype.card X) ≃ X) {i : ℕ} (hi : i < Fintype.card X) :
    leafAt σ (star σ) i = 2 * i + 1 := by
  rw [leafAt_of_lt hi]
  simp [star, External.DressHuson2004.pos]

/-- The pieces of the outer face of the star: `2i + 1, 2(i + 1)`, modulo `2n`. -/
private theorem star_piece (σ : Fin (Fintype.card X) ≃ X) {i : ℕ} (hi : i < Fintype.card X) :
    outerPiece σ (star σ) (fun _ => []) i = [2 * i + 1, 2 * ((i + 1) % Fintype.card X)] := by
  have hi' : (i + 1) % Fintype.card X < Fintype.card X := Nat.mod_lt _ (by omega)
  simp only [outerPiece, star_leafAt σ hi, star_leafAt σ hi', star_map, starMap_rev, List.nil_append]
  congr
  split_ifs <;> omega

/-! ### The induction -/

/-- **Algorithm 1 starts the induction.** The source gives no proof; the argument is the description of the star in
the module docstring: its darts, its colours, its one face with empty pieces, its sides, and its planarity by inserting
its edges one by one (`isPlanar_toFin_insertAt`). -/
theorem inv_star (h3 : 3 ≤ Fintype.card X) (σ : Fin (Fintype.card X) ≃ X) : Inv σ ∅ (star σ) := by
  -- the trivial splits `τ x = {x}|X - {x}`, distinct for distinct taxa
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hτ : ∀ x : X, ∃ c, trivialSplit x = some c := fun x =>
    ⟨_, dite_eq_left ⟨(exists_ne x).choose, by simpa using (exists_ne x).choose_spec⟩⟩
  choose τ hτ using hτ
  have hτinj : ∀ x y, τ x = τ y → x = y := fun x y h => eq_of_trivialSplit_eq h3 (hτ x) (h ▸ hτ y)
  -- the colour of the dart `k` is the trivial split of `x_{k/2}`; two darts of one colour are those of one edge
  have hcol : ∀ k (hk : k < 2 * Fintype.card X), (star σ).color k = some (τ (σ ⟨k / 2, by omega⟩)) :=
    fun k hk => (star_color_of_lt σ hk).trans (hτ _)
  have hcol_eq : ∀ k k', k < 2 * Fintype.card X → k' < 2 * Fintype.card X →
      (star σ).color k' = (star σ).color k → k' / 2 = k / 2 := by
    intro k k' hk hk' h
    rw [hcol k hk, hcol k' hk'] at h
    exact congrArg Fin.val (σ.injective (hτinj _ _ (Option.some_injective _ h)))
  have hcol_iff : ∀ k k', k < 2 * Fintype.card X → k' < 2 * Fintype.card X → k' / 2 = k / 2 →
      (star σ).color k' = (star σ).color k := by
    intro k k' hk hk' h
    rw [hcol k hk, hcol k' hk']
    simp only [h]
  have hpair : ∀ k k', k < 2 * Fintype.card X → k' < 2 * Fintype.card X → (star σ).color k' = (star σ).color k →
      k' = k ∨ k' = (star σ).map.rev k := by
    intro k k' hk hk' h
    have := hcol_eq k k' hk hk' h
    rw [star_map, starMap_rev]
    split_ifs <;> omega
  have hdarts : ∀ k, k ∈ (star σ).map.darts ↔ k < 2 * Fintype.card X := fun k => mem_darts_starMap
  have hrev : ∀ k, k < 2 * Fintype.card X → (star σ).map.rev k = if k % 2 = 0 then k + 1 else k - 1 :=
    fun k hk => by rw [star_map, starMap_rev, ite_eq_left hk]
  have hleaf : ∀ x, (star σ).leaf x = 2 * External.DressHuson2004.pos σ x + 1 := fun x => rfl
  have hpos : ∀ x, External.DressHuson2004.pos σ x < Fintype.card X := fun x => (σ.symm x).isLt
  -- the darts of the outer face
  have hmem : ∀ k ∈ outerList σ (star σ) (fun _ => []), k < 2 * Fintype.card X := by
    intro k hk
    obtain ⟨i, hi, hk⟩ := mem_outerList_iff_piece.1 hk
    rw [star_piece σ hi] at hk
    have := Nat.mod_lt (i + 1) (show 0 < Fintype.card X by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    omega
  -- the sides: `Φ k = {τ x₁}` at the centre, `{τ x} Δ {τ x₁}` at `λ(x)`
  let Lf : ℕ → Finset (Split X) := fun k => if k % 2 = 1 then ((star σ).color k).toFinset else ∅
  let Φ : ℕ → Finset (Split X) := fun k => symmDiff (Lf k) {τ (σ ⟨0, by omega⟩)}
  have hΦΦ : ∀ k k', symmDiff (Φ k) (Φ k') = symmDiff (Lf k) (Lf k') := fun k k' => by
    simp only [Φ]
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]
  have hLeven : ∀ k, k % 2 = 0 → Lf k = ∅ := fun k h => by simp only [Lf]; rw [ite_eq_right (by omega)]
  have hLodd : ∀ k (hk : k < 2 * Fintype.card X), k % 2 = 1 → Lf k = {τ (σ ⟨k / 2, by omega⟩)} := fun k hk h => by
    simp only [Lf]
    rw [ite_eq_left h, hcol k hk, Option.toFinset_some]
  have hsingle : ∀ a b : Split X, a ≠ b → (symmDiff ({a} : Finset (Split X)) {b}).card = 2 := fun a b hab => by
    rw [symmDiff_eq_sup_sdiff_inf, show ({a} : Finset (Split X)) ⊓ {b} = ∅ from
      disjoint_singleton.2 hab |>.eq_bot, sdiff_empty]
    exact card_pair hab
  have hτiff : ∀ x y, τ x = τ y ↔ x = y := fun x y => ⟨hτinj x y, congrArg τ⟩
  -- the side of `τ y` avoiding `x₁`
  have h0 : 0 < Fintype.card X := by omega
  have haway : ∀ x y, x ∈ awaySide σ (τ y) ↔ (y = σ ⟨0, h0⟩ ∧ x ≠ σ ⟨0, h0⟩) ∨ (y ≠ σ ⟨0, h0⟩ ∧ x = y) := by
    intro x y
    have hv := trivialSplit_val (hτ y)
    by_cases hy : y = σ ⟨0, h0⟩
    · rw [awaySide_eq h0 (A := {y}ᶜ) (by rw [hv]; simp) (by simp [hy])]
      simp [hy]
    · rw [awaySide_eq h0 (A := {y}) (by rw [hv]; simp) fun h => hy (mem_singleton.1 h).symm, mem_singleton]
      exact ⟨fun h => Or.inr ⟨hy, h⟩, fun h => h.elim (fun h' => absurd h'.1 hy) And.right⟩
  exact
  { nontrivial := fun t ht => ht.elim
    realizable := fun t ht => ht.elim
    lt_next := fun k hk => (hdarts k).1 hk
    color_mem := fun k hk => ⟨_, hcol k ((hdarts k).1 hk), Or.inr (isTrivialSplit_of_eq (hτ _))⟩
    color_rev := fun k hk => by
      have hk := (hdarts k).1 hk
      have hk' : (star σ).map.rev k < 2 * Fintype.card X := by rw [hrev k hk]; split_ifs <;> omega
      exact hcol_iff k _ hk hk' (by rw [hrev k hk]; split_ifs <;> omega)
    leaf_mem := fun x => (hdarts _).2 (by rw [hleaf]; have := hpos x; omega)
    leaf_rot := fun x => by rw [star_map, hleaf, starMap_rot_odd (by omega)]
    leaf_color := fun x => by
      rw [hleaf, star_color_of_lt σ (by have := hpos x; omega)]
      have : (⟨(2 * External.DressHuson2004.pos σ x + 1) / 2, by have := hpos x; omega⟩ : Fin (Fintype.card X)) =
          σ.symm x := Fin.ext (by simp only [External.DressHuson2004.pos]; omega)
      rw [this, Equiv.apply_symm_apply]
    no_loop := fun k hk hv => by
      have hk := (hdarts k).1 hk
      rw [hrev k hk, star_map] at hv
      split_ifs at hv with h
      · have := eq_of_sameVertex_odd (by omega) hv.symm
        omega
      · have := eq_of_sameVertex_odd (by omega) hv
        omega
    no_multi := fun k hk k' hk' hv hv' => by
      have hk := (hdarts k).1 hk
      have hk' := (hdarts k').1 hk'
      rw [hrev k hk, hrev k' hk', star_map] at hv'
      rw [star_map] at hv
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rcases Nat.mod_two_eq_zero_or_one k' with h' | h'
        · rw [ite_eq_left h, ite_eq_left h'] at hv'
          have := eq_of_sameVertex_odd (by omega) hv'
          omega
        · exact (eq_of_sameVertex_odd h' hv.symm).symm
      · exact eq_of_sameVertex_odd h hv
    single := fun k hk k' hk' h _ => hpair k k' ((hdarts k).1 hk) ((hdarts k').1 hk') h
    planar := isPlanar_toFin_starMap _ le_rfl
    ncard_darts := by
      have hd : (star σ).map.darts = ↑(range (2 * Fintype.card X)) := by
        ext k
        rw [hdarts, coe_range, Set.mem_Iio]
      have hw : withTrivial (∅ : Set (Split X)) = Set.range τ := by
        ext c
        simp only [withTrivial, Set.empty_union, Set.mem_ofPred_eq, Set.mem_range]
        constructor
        · intro hc
          obtain ⟨x, hx⟩ := exists_trivialSplit_eq hc
          exact ⟨x, Option.some_injective _ ((hτ x).symm.trans hx)⟩
        · rintro ⟨x, rfl⟩
          exact isTrivialSplit_of_eq (hτ x)
      have hp : incPairs (∅ : Set (Split X)) = ∅ := by
        ext p
        simp [incPairs]
      rw [hd, Set.ncard_coe_finset, card_range, hw, hp, Set.ncard_range_of_injective hτinj, Set.ncard_empty,
        Nat.card_eq_fintype_card, add_zero]
    outer := ⟨fun _ => [],
      { chain := fun i hi => by
          rw [star_piece σ hi, List.isChain_cons_cons, star_map, starMap_face (by omega)]
          refine ⟨?_, List.IsChain.singleton _⟩
          rcases mod_succ_cases hi with ⟨h, h'⟩ | ⟨h, h'⟩
          · rw [h, ite_eq_left (by omega)]
            omega
          · rw [h, ite_eq_right (by omega)]
        nodup := by
          refine List.nodup_flatMap.2 ⟨fun i hi => ?_, ?_⟩
          · rw [star_piece σ (List.mem_range.1 hi)]
            simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_false_eq_true,
              List.nodup_nil, and_true]
            omega
          · refine (List.pairwise_lt_range (n := Fintype.card X)).imp_of_mem fun {i j} hi hj hij => ?_
            have hi := List.mem_range.1 hi
            have hj := List.mem_range.1 hj
            simp only [Function.onFun]
            rw [star_piece σ hi, star_piece σ hj]
            intro a ha ha'
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha ha'
            rcases mod_succ_cases hi with ⟨h, h2⟩ | ⟨h, h2⟩ <;>
              rcases mod_succ_cases hj with ⟨h', h2'⟩ | ⟨h', h2'⟩ <;> rw [h] at ha <;> rw [h'] at ha' <;> omega
        color_nodup := fun _ _ => List.nodup_nil
        color_iff := fun _ c => by simp
        pair := fun k hk k' hk' hne h => by
          refine ⟨fun _ c _ t ht => ht.elim, fun _ => ?_⟩
          exact (hpair k k' (hmem k hk) (hmem k' hk') h).resolve_left (Ne.symm hne) }⟩
    bounded := fun k hk hnf => absurd (starMap_sameFace (by rw [star_leafAt σ (by omega)]; omega)
      ((hdarts k).1 hk)) hnf
    sides := ⟨Φ,
      { rot := fun k hk => by
          have hk := (hdarts k).1 hk
          rcases Nat.mod_two_eq_zero_or_one k with h | h
          · have hr : (star σ).map.rot k % 2 = 0 := by
              rw [star_map, starMap_rot]
              unfold starRotFun
              split_ifs <;> omega
            simp only [Φ]
            rw [hLeven _ hr, hLeven _ h]
          · rw [star_map, starMap_rot_odd h]
        rev := fun k hk => by
          have hk := (hdarts k).1 hk
          have hk' : (star σ).map.rev k < 2 * Fintype.card X := by rw [hrev k hk]; split_ifs <;> omega
          simp only [Φ]
          rw [symmDiff_right_comm, hcol k hk, Option.toFinset_some]
          congr 1
          rcases Nat.mod_two_eq_zero_or_one k with h | h
          · have h1 : (star σ).map.rev k % 2 = 1 := by rw [hrev k hk, ite_eq_left h]; omega
            rw [hLodd _ hk' h1, hLeven _ h, bot_eq_empty.symm, bot_symmDiff]
            have : ((star σ).map.rev k) / 2 = k / 2 := by rw [hrev k hk, ite_eq_left h]; omega
            simp only [this]
          · have h1 : (star σ).map.rev k % 2 = 0 := by rw [hrev k hk, ite_eq_right (by omega)]; omega
            rw [hLeven _ h1, hLodd _ hk h, symmDiff_self, bot_eq_empty]
        leaf := fun x c => by
          have hx := hpos x
          have hL : Lf ((star σ).leaf x) = {τ x} := by
            rw [hleaf, hLodd _ (by omega) (by omega)]
            have : (⟨(2 * External.DressHuson2004.pos σ x + 1) / 2, by omega⟩ : Fin (Fintype.card X)) =
                σ.symm x := Fin.ext (by simp only [External.DressHuson2004.pos]; omega)
            rw [this, Equiv.apply_symm_apply]
          simp only [Φ, hL, withTrivial, Set.empty_union, Set.mem_ofPred_eq]
          rw [mem_symmDiff, mem_singleton, mem_singleton]
          -- `c` is a trivial split `τ y`
          by_cases hc : IsTrivialSplit c
          · obtain ⟨y, hy⟩ := exists_trivialSplit_eq hc
            obtain rfl : c = τ y := Option.some_injective _ (hy.symm.trans (hτ y))
            simp only [hτiff, haway, hc, true_and]
            constructor
            · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
              exacts [Or.inr ⟨h, rfl⟩, Or.inl ⟨rfl, fun e => h e.symm⟩]
            · rintro (⟨rfl, h⟩ | ⟨h, rfl⟩)
              exacts [Or.inr ⟨rfl, fun e => h e.symm⟩, Or.inl ⟨rfl, h⟩]
          · simp only [hc, false_and, iff_false]
            rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> exact hc (isTrivialSplit_of_eq (hτ _))
        walk := fun k hk k' hk' => by
          have hk := (hdarts k).1 hk
          have hk' := (hdarts k').1 hk'
          rw [hΦΦ]
          have hrv : ∀ k, k < 2 * Fintype.card X → k % 2 = 1 → (star σ).map.rev k = k - 1 := fun k hk h => by
            rw [hrev k hk, ite_eq_right (by omega)]
          have hrv' : ∀ k, k < 2 * Fintype.card X → k % 2 = 1 → (star σ).map.rev (k - 1) = k := fun k hk h => by
            rw [hrev _ (by omega), ite_eq_left (by omega)]
            omega
          rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rcases Nat.mod_two_eq_zero_or_one k' with h' | h'
          · -- both at the centre
            refine ⟨[], starMap_sameVertex hk hk' h h', ?_⟩
            rw [hLeven _ h, hLeven _ h']
            simp
          · -- from the centre to the leaf of `k'`
            refine ⟨[k' - 1], ⟨(hdarts _).2 (by omega), starMap_sameVertex hk (by omega) h (by omega), ?_⟩, ?_⟩
            · show (star σ).map.SameVertex ((star σ).map.rev (k' - 1)) k'
              rw [hrv' k' hk' h']
              exact Equiv.Perm.SameCycle.refl _ _
            · rw [hLeven _ h, hLodd _ hk' h', ← bot_eq_empty, bot_symmDiff, card_singleton]
              rfl
          · -- from the leaf of `k` to the centre
            refine ⟨[k], ⟨(hdarts _).2 hk, Equiv.Perm.SameCycle.refl _ _, ?_⟩, ?_⟩
            · show (star σ).map.SameVertex ((star σ).map.rev k) k'
              rw [hrv k hk h]
              exact starMap_sameVertex (by omega) hk' (by omega) h'
            · rw [hLodd _ hk h, hLeven _ h', ← bot_eq_empty, symmDiff_bot, card_singleton]
              rfl
          · by_cases hkk : k = k'
            · subst hkk
              refine ⟨[], Equiv.Perm.SameCycle.refl _ _, ?_⟩
              simp
            · -- from the leaf of `k` through the centre to the leaf of `k'`
              refine ⟨[k, k' - 1], ⟨(hdarts _).2 hk, Equiv.Perm.SameCycle.refl _ _, (hdarts _).2 (by omega), ?_, ?_⟩,
                ?_⟩
              · rw [hrv k hk h]
                exact starMap_sameVertex (by omega) (by omega) (by omega) (by omega)
              · show (star σ).map.SameVertex ((star σ).map.rev (k' - 1)) k'
                rw [hrv' k' hk' h']
                exact Equiv.Perm.SameCycle.refl _ _
              · rw [hLodd _ hk h, hLodd _ hk' h', hsingle]
                · rfl
                · intro e
                  have := congrArg Fin.val (σ.injective (hτinj _ _ e))
                  simp only at this
                  omega }⟩
    blob := fun k _ k' _ _ ⟨c, _, t, ht, _⟩ => ht.elim
    blob_pair := fun c hc => hc.elim }

/-- **One step of Algorithm 4 keeps the invariant.** -/
theorem inv_step (h3 : 3 ≤ Fintype.card X) {s : Split X} (hI : Inv σ T st) (hS : StepHyp σ T s) :
    Inv σ (insert s T) (step σ st s) where
  nontrivial t ht := by
    rcases Set.mem_insert_iff.1 ht with rfl | ht
    exacts [hS.nontrivial, hI.nontrivial t ht]
  realizable t ht := by
    rcases Set.mem_insert_iff.1 ht with rfl | ht
    exacts [hS.realizable, hI.realizable t ht]
  lt_next := lt_next_step h3 hI hS
  color_mem := color_mem_step h3 hI hS
  color_rev := color_rev_step h3 hI hS
  leaf_mem x := (leaf_step h3 hI hS x).1
  leaf_rot x := (leaf_step h3 hI hS x).2.1
  leaf_color x := (leaf_step h3 hI hS x).2.2
  no_loop := no_loop_step h3 hI hS
  no_multi := no_multi_step h3 hI hS
  single := single_step h3 hI hS
  planar := planar_step h3 hI hS
  ncard_darts := ncard_darts_step h3 hI hS
  outer := outer_step h3 hI hS
  bounded := bounded_step h3 hI hS
  sides := sides_step h3 hI hS
  blob := blob_step h3 hI hS
  blob_pair := blob_pair_step h3 hI hS

/-- **The output of Algorithm 4 satisfies the invariant** for the splits of the order of processing. -/
theorem inv_run (h3 : 3 ≤ Fintype.card X) {S : Set (Split X)} {L : List (Split X)} (hσ : IsCircularFor σ S)
    (hL : IsProcessingOrder σ S L) : Inv σ {s | s ∈ L} (run σ L) := by
  -- induction on the prefixes of `L`: each split of a prefix satisfies the hypotheses of a step after the earlier ones
  suffices h : ∀ l : List (Split X), l.Nodup → (∀ s ∈ l, ¬ IsTrivialSplit s ∧ IsIntervalRealizable σ s) →
      l.Pairwise (fun s t => (homeSide σ s).card ≤ (homeSide σ t).card) → Inv σ {s | s ∈ l} (run σ l) from
    h L hL.1 (fun s hs => ⟨((hL.2.1 s).1 hs).2, hσ s ((hL.2.1 s).1 hs).1⟩) hL.2.2
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _ _
    have : {s : Split X | s ∈ ([] : List (Split X))} = ∅ := by simp
    rw [this]
    exact inv_star h3 σ
  | append_singleton l s ih =>
    intro hnd hsplits hpw
    rw [List.nodup_append] at hnd
    rw [List.pairwise_append] at hpw
    have hI := ih hnd.1 (fun t ht => hsplits t (List.mem_append_left _ ht)) hpw.1
    have hs := hsplits s (List.mem_append_right _ (List.mem_singleton_self s))
    have hS : StepHyp σ {t | t ∈ l} s :=
      ⟨hs.1, hs.2, fun h => hnd.2.2 s h s (List.mem_singleton_self s) rfl,
        fun t ht => hpw.2.2 t ht s (List.mem_singleton_self s)⟩
    have hset : {t | t ∈ l ++ [s]} = insert s {t | t ∈ l} := by
      ext t
      simp [or_comm]
    rw [hset, run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact inv_step h3 hI hS

/-! ### Trivial splits -/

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

/-- The side `S'(x₁)` of a split avoiding `x₁` is one of its sides. -/
theorem awaySide_mem (h : 0 < Fintype.card X) (σ : Fin (Fintype.card X) ≃ X) (c : Split X) : awaySide σ c ∈ c.val :=
  (awaySide_spec h σ c).1

/-- Adding the trivial splits adds no incompatible pair. -/
theorem incPairs_withTrivial (T : Set (Split X)) : incPairs (withTrivial T) = incPairs T := by
  ext ⟨a, b⟩
  simp only [incPairs, withTrivial, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨ha, hb, hab⟩
    exact ⟨ha.resolve_right fun h => hab (compatible_of_isTrivialSplit h b).2,
      hb.resolve_right fun h => hab (compatible_of_isTrivialSplit h a).1, hab⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨Or.inl ha, Or.inl hb, hab⟩

/-! ### Reading the invariant -/

/-- The edges `f_x` leave the labelled vertices on one face, the outer face. -/
theorem Inv.sameFace_leaf (hI : Inv σ T st) (x y : X) : st.map.SameFace (st.leaf x) (st.leaf y) := by
  obtain ⟨seg, hseg⟩ := hI.outer
  have hx := sameFace_leafAt hI hseg _ (σ.symm x).isLt
  have hy := sameFace_leafAt hI hseg _ (σ.symm y).isLt
  rw [← leafAt_pos σ st x, ← leafAt_pos σ st y]
  exact hx.symm.trans hy

/-- Every split of `Σ` colours an edge. -/
theorem Inv.exists_color (hI : Inv σ T st) {c : Split X} (hc : c ∈ withTrivial T) :
    ∃ k ∈ st.map.darts, st.color k = some c := by
  obtain ⟨seg, hseg⟩ := hI.outer
  obtain ⟨k, hk, -, -, -, hkc, -⟩ := exists_two hI hseg hc
  exact ⟨k, (mem_darts_sameFace_of_mem hI hseg hk).1, hkc⟩

/-- On the outer face, a split compatible with all others has exactly the two darts of one edge. -/
theorem Inv.outer_compatible (hI : Inv σ T st) {c : Split X} (hc : c ∈ withTrivial T)
    (hcomp : ∀ t ∈ withTrivial T, c.Compatible t) :
    ∃ k, {k' | k' ∈ st.map.darts ∧ st.map.SameFace (leafAt σ st 0) k' ∧ st.color k' = some c} = {k, st.map.rev k} := by
  obtain ⟨seg, hseg⟩ := hI.outer
  obtain ⟨k, hk, k', hk', hne, hkc, hk'c⟩ := exists_two hI hseg hc
  have hall : ∀ c', st.color k = some c' → ∀ t ∈ T, c'.Compatible t := by
    intro c' hc' t ht
    rw [hkc] at hc'
    exact Option.some_injective _ hc' ▸ hcomp t (Or.inl ht)
  have hrev : k' = st.map.rev k := (hseg.pair k hk k' hk' hne (hk'c.trans hkc.symm)).2 hall
  refine ⟨k, Set.ext fun k'' => ?_⟩
  rw [Set.mem_ofPred_eq, ← and_assoc, ← mem_outerList_iff hI hseg (card_pos_of_split c), Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk'', hc''⟩
    by_cases h : k = k''
    · exact Or.inl h.symm
    · exact Or.inr ((hseg.pair k hk k'' hk'' h (hc''.trans hkc.symm)).2 hall)
  · rintro (rfl | rfl)
    · exact ⟨hk, hkc⟩
    · exact ⟨hrev ▸ hk', hrev ▸ hk'c⟩

/-- On the outer face, a split incompatible with another has exactly two darts, of two different edges. -/
theorem Inv.outer_incompatible (hI : Inv σ T st) {c : Split X} (hc : c ∈ withTrivial T)
    (hinc : ∃ t ∈ withTrivial T, ¬ c.Compatible t) :
    ∃ k k', k' ≠ k ∧ k' ≠ st.map.rev k ∧
      {k'' | k'' ∈ st.map.darts ∧ st.map.SameFace (leafAt σ st 0) k'' ∧ st.color k'' = some c} = {k, k'} := by
  obtain ⟨seg, hseg⟩ := hI.outer
  obtain ⟨t, ht, hct⟩ := hinc
  -- a trivial split is compatible with every split, so `c` and `t` are splits of `T`
  have hcT : c ∈ T := hc.resolve_right fun h => hct (compatible_of_isTrivialSplit h t).2
  have htT : t ∈ T := ht.resolve_right fun h => hct (compatible_of_isTrivialSplit h c).1
  obtain ⟨p, q, hp, hpq, hq, hI'⟩ := hI.realizable c hcT
  have hcross : ∀ i : Fin (Fintype.card X), ((i : ℕ) = p - 1 ∨ (i : ℕ) = q) →
      ∃ k ∈ seg i, st.color k = some c := by
    intro i hi
    have := (hseg.color_iff i c).2 ⟨hcT, (sep_interval_iff hpq hp hq hI' i).2 hi⟩
    obtain ⟨k, hk, hkc⟩ := List.mem_map.1 this
    exact ⟨k, hk, hkc⟩
  obtain ⟨k, hk, hkc⟩ := hcross ⟨q, hq⟩ (Or.inr rfl)
  obtain ⟨k', hk', hk'c⟩ := hcross ⟨p - 1, by omega⟩ (Or.inl rfl)
  have hkO := mem_outerList_of_mem_seg (σ := σ) (st := st) hq hk
  have hk'O := mem_outerList_of_mem_seg (σ := σ) (st := st) (by omega : p - 1 < Fintype.card X) hk'
  have hne : k' ≠ k := fun h => seg_disjoint hseg hq (by omega : p - 1 < Fintype.card X) (by omega) hk (h ▸ hk')
  refine ⟨k, k', hne, fun h => ?_, Set.ext fun k'' => ?_⟩
  · have := (hseg.pair k hkO k' hk'O hne.symm (hk'c.trans hkc.symm)).1 h c hkc t htT
    exact hct this
  rw [Set.mem_ofPred_eq, ← and_assoc, ← mem_outerList_iff hI hseg (card_pos_of_split c), Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk'', hc''⟩
    have hntriv := hI.nontrivial c hcT
    obtain ⟨i, hi, hk''⟩ := mem_outerList_iff_piece.1 hk''
    simp only [outerPiece, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hk''
    rcases hk'' with rfl | hk'' | rfl
    · rw [leafAt_of_lt hi, hI.leaf_color] at hc''
      exact absurd (isTrivialSplit_of_eq hc'') hntriv
    · -- an inner dart of colour `c` is one of the two crossings of its interval
      have hsep := ((hseg.color_iff ⟨i, hi⟩ c).1 (List.mem_map.2 ⟨k'', hk'', hc''⟩)).2
      rw [sep_interval_iff hpq hp hq hI'] at hsep
      have hinj := List.inj_on_of_nodup_map (hseg.color_nodup i hi)
      rcases hsep with h | h
      · obtain rfl : i = p - 1 := h
        exact Or.inr (hinj hk'' hk' (hc''.trans hk'c.symm))
      · obtain rfl : i = q := h
        exact Or.inl (hinj hk'' hk (hc''.trans hkc.symm))
    · have hi' : (i + 1) % Fintype.card X < Fintype.card X := Nat.mod_lt _ (by omega)
      rw [leafAt_of_lt hi', hI.color_rev _ (hI.leaf_mem _), hI.leaf_color] at hc''
      exact absurd (isTrivialSplit_of_eq hc'') hntriv
  · rintro (rfl | rfl)
    · exact ⟨hkO, hkc⟩
    · exact ⟨hk'O, hk'c⟩

/-- **The outer face has `|Σ_c| + 2|Σ_i|` edges**, as sets of two darts. -/
theorem Inv.ncard_outerEdges (hI : Inv σ T st) :
    {e : Set ℕ | ∃ k ∈ st.map.darts, st.map.SameFace (leafAt σ st 0) k ∧ e = {k, st.map.rev k}}.ncard =
      {c | c ∈ withTrivial T ∧ ∀ t ∈ withTrivial T, c.Compatible t}.ncard +
        2 * {c | c ∈ withTrivial T ∧ ∃ t ∈ withTrivial T, ¬ c.Compatible t}.ncard := by
  obtain ⟨seg, hseg⟩ := hI.outer
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | h0
  · -- no taxa: no split and no dart
    have : IsEmpty X := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty (Split X) := ⟨fun c => (card_pos_of_split c).ne' h0⟩
    have hd : st.map.darts = ∅ := by
      have hfin : st.map.darts.Finite := (Set.finite_Iio st.next).subset fun k hk => hI.lt_next k hk
      have := hI.ncard_darts
      rw [Set.eq_empty_of_isEmpty (withTrivial T), Set.eq_empty_of_isEmpty (incPairs T)] at this
      simpa [Set.ncard_eq_zero hfin] using this
    simp [hd, Set.eq_empty_of_isEmpty]
  -- the outer face, as the finite set of the darts of its pieces
  set O := (outerList σ st seg).toFinset
  have hO : ∀ k, k ∈ O ↔ k ∈ st.map.darts ∧ st.map.SameFace (leafAt σ st 0) k := fun k => by
    rw [List.mem_toFinset]
    exact mem_outerList_iff hI hseg h0
  -- its darts and edges of each colour
  have hOc : ∀ c, ((O.filter fun k => st.color k = some c : Finset ℕ) : Set ℕ) =
      {k' | k' ∈ st.map.darts ∧ st.map.SameFace (leafAt σ st 0) k' ∧ st.color k' = some c} := by
    intro c
    ext k
    simp [hO, and_assoc]
  let C : Finset (Split X) := univ.filter (· ∈ withTrivial T)
  let E : Split X → Finset (Set ℕ) := fun c =>
    (O.filter fun k => st.color k = some c).image fun k => {k, st.map.rev k}
  have hE : {e : Set ℕ | ∃ k ∈ st.map.darts, st.map.SameFace (leafAt σ st 0) k ∧ e = {k, st.map.rev k}} =
      ↑(C.biUnion E) := by
    ext e
    simp only [Set.mem_ofPred_eq, coe_biUnion, coe_image, coe_filter, Set.mem_iUnion, Set.mem_image, C, E, mem_univ,
      true_and, exists_prop, hO]
    constructor
    · rintro ⟨k, hk, hkf, rfl⟩
      obtain ⟨c, hc, hcT⟩ := hI.color_mem k hk
      exact ⟨c, hcT, k, ⟨⟨hk, hkf⟩, hc⟩, rfl⟩
    · rintro ⟨c, -, k, ⟨⟨hk, hkf⟩, -⟩, rfl⟩
      exact ⟨k, hk, hkf, rfl⟩
  -- a split compatible with all others has one outer edge, any other split two
  have hcard : ∀ c ∈ C, (E c).card = if ∀ t ∈ withTrivial T, c.Compatible t then 1 else 2 := by
    intro c hc
    have hc : c ∈ withTrivial T := (mem_filter.1 hc).2
    split_ifs with hcomp
    · obtain ⟨k, hk⟩ := hI.outer_compatible hc hcomp
      rw [← hOc] at hk
      have hk' : O.filter (fun k => st.color k = some c) = {k, st.map.rev k} := by exact_mod_cast hk
      simp only [E, hk', image_insert, image_singleton, st.map.rev_rev, Set.pair_comm (st.map.rev k) k]
      simp
    · push Not at hcomp
      obtain ⟨k, k', hne, hner, hk⟩ := hI.outer_incompatible hc hcomp
      rw [← hOc] at hk
      have hk' : O.filter (fun k => st.color k = some c) = {k, k'} := by exact_mod_cast hk
      simp only [E, hk', image_insert, image_singleton]
      refine card_pair fun h => ?_
      have : k' ∈ ({k, st.map.rev k} : Set ℕ) := h ▸ Set.mem_insert _ _
      rcases this with h1 | h1
      exacts [hne h1, hner h1]
  -- the edges of two colours differ
  have hdisj : (C : Set (Split X)).PairwiseDisjoint E := by
    intro c _ c' _ hcc'
    refine disjoint_left.2 fun e he he' => hcc' ?_
    simp only [E, mem_image, mem_filter, hO] at he he'
    obtain ⟨k, ⟨⟨hk, -⟩, hkc⟩, rfl⟩ := he
    obtain ⟨k', ⟨⟨hk', -⟩, hk'c⟩, he⟩ := he'
    have : k ∈ ({k', st.map.rev k'} : Set ℕ) := he ▸ Set.mem_insert _ _
    rcases this with rfl | rfl
    · exact Option.some_injective _ (hkc.symm.trans hk'c)
    · rw [hI.color_rev _ hk'] at hkc
      exact Option.some_injective _ (hkc.symm.trans hk'c)
  rw [hE, Set.ncard_coe_finset, card_biUnion hdisj, sum_congr rfl hcard, sum_ite, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  congr 2
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext c
    simp [C]
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext c
    simp [C]

end External.DressHuson2004.CNA
