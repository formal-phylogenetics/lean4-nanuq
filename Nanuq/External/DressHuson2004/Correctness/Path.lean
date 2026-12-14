module

public import Nanuq.External.DressHuson2004.Correctness.Ladder
public import Nanuq.External.DressHuson2004.Correctness.Walks

/-!
# Algorithm 2 and Lemma 1: the path along the outer face

Under the invariant (`Inv`) and the hypotheses of a step (`StepHyp`) for the split `s` with side
`S'(x₁) = {x_p, …, x_q}` (`firstPos`, `lastPos`), the path of Algorithm 2 (`pathDarts`):

* runs along the outer face from `λ(x_p)` to `λ(x_q)`, skipping the edges `f_x` of the taxa between them: it is the
  dart of `f_p`, the darts of the pieces of the outer face from position `p` to position `q` without their edges `f`,
  and the dart of `f_q` (`PathFacts.eq`); this is the source's "By construction, the path `P` runs anticlockwise along
  the frontier of `G`, skipping intermediate leaf edges" (proof of Lemma 1);
* **Lemma 1**: its edges have distinct colours, and its inner edges are coloured by exactly the splits of `T`
  incompatible with `s`, one edge each (`PathFacts.color_nodup`, `PathFacts.color_iff`, `PathFacts.color_mem`,
  `PathFacts.length`). The source's argument: a split `S` coloring two edges of `P` would have
  "`S'(x₁) ⊊ S'_t(x₁)`, contradicting the assumption that the splits in `Σ^I` are listed in increasing size of the split
  parts containing `x₁`". Here: the piece from position `i` to `i + 1` crosses the splits separating `σ i` from
  `σ (i + 1)` (`OuterFace.color_iff`), and a split `t` with interval `[a, b]` is crossed between positions `a - 1, a`
  and `b, b + 1`; both crossings lie between `p` and `q` only if `p < a` and `b < q`, impossible when
  `|S'_t(x₁)| ≥ |S'(x₁)|`; one does exactly when the intervals overlap without nesting, that is when `t` and `s` are
  incompatible;
* satisfies the hypotheses of Algorithm 3 (`PathFacts.ladder`): its inner vertices are distinct, since their sides
  differ by the colours between them (`Sides`);
* the darts strictly between `rev d_j` and `d_{j+1}` at `u_{j+1}` are the skipped edges `f_x` of the taxa strictly
  between `x_p` and `x_q`, each once (`PathFacts.skip`, `PathFacts.aleaf`);
* no other edge at an inner vertex leads to an inner vertex (`PathFacts.chord`): by the sides, it would join two
  consecutive inner vertices and be parallel to an edge of the path.

The walk of `walkDarts` leaves each dart `d` by `rot ^ k (rev d)` for the least `k > 0` outside the skipped darts; on
the outer face `rot (rev d) = face d`, and at a skipped dart `rev (leaf x)`, `rot (rev (leaf x)) = face (leaf x)`, so
the walk follows the outer face, jumping over the pairs `rev (leaf x), leaf x`. It has fewer darts than the counter
`next`, its fuel.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The facts on the path of Algorithm 2 for the split `s` that the step of the induction uses. `P = [d₀, …, d_g]`,
`p = firstPos σ s`, `q = lastPos σ s`. -/
structure PathFacts (σ : Fin (Fintype.card X) ≃ X) (T : Set (Split X)) (st : State X) (s : Split X)
    (seg : ℕ → List ℕ) : Prop where
  /-- `1 ≤ p < q < n`. -/
  bounds : 1 ≤ firstPos σ s ∧ firstPos σ s < lastPos σ s ∧ lastPos σ s < Fintype.card X
  /-- `S'(x₁) = {x_p, …, x_q}`. -/
  away : ∀ x, x ∈ awaySide σ s ↔ firstPos σ s ≤ External.DressHuson2004.pos σ x ∧
    External.DressHuson2004.pos σ x ≤ lastPos σ s
  /-- The path runs along the outer face, without the edges `f` of the taxa strictly between `x_p` and `x_q`. -/
  eq : pathDarts σ st s = leafAt σ st (firstPos σ s) ::
    ((List.range' (firstPos σ s) (lastPos σ s - firstPos σ s)).flatMap seg ++
      [st.map.rev (leafAt σ st (lastPos σ s))])
  /-- `g = 1 + |{t ∈ T | t incompatible with s}|`. -/
  length : (pathDarts σ st s).length = 2 + {t | t ∈ T ∧ ¬ t.Compatible s}.ncard
  /-- The edges of the path have distinct colours. -/
  color_nodup : ((pathDarts σ st s).map st.color).Nodup
  /-- The inner edges of the path are coloured by splits of `T` incompatible with `s`. -/
  color_iff : ∀ j c, 0 < j → j + 1 < (pathDarts σ st s).length →
    st.color ((pathDarts σ st s).getD j 0) = some c → c ∈ T ∧ ¬ c.Compatible s
  /-- Each split of `T` incompatible with `s` colours an inner edge of the path. -/
  color_mem : ∀ c ∈ T, ¬ c.Compatible s → ∃ j, 0 < j ∧ j + 1 < (pathDarts σ st s).length ∧
    st.color ((pathDarts σ st s).getD j 0) = some c
  /-- The hypotheses of Algorithm 3. -/
  ladder : LadderHyp st.map (pathDarts σ st s) st.next
  /-- The darts strictly between `rev d_j` and `d_{j+1}` are the skipped edges `f_x`, `x_p < x < x_q`. -/
  skip : ∀ j, j + 1 < (pathDarts σ st s).length →
    ∀ k ∈ st.map.rot.between (st.map.rev ((pathDarts σ st s).getD j 0)) ((pathDarts σ st s).getD (j + 1) 0),
      ∃ i, firstPos σ s < i ∧ i < lastPos σ s ∧ k = st.map.rev (leafAt σ st i)
  /-- Each skipped edge `f_x`, `x_p < x < x_q`, is at an inner vertex, strictly between `rev d_j` and `d_{j+1}`. -/
  aleaf : ∀ i, firstPos σ s < i → i < lastPos σ s → ∃ j, j + 1 < (pathDarts σ st s).length ∧
    st.map.rev (leafAt σ st i) ∈
      st.map.rot.between (st.map.rev ((pathDarts σ st s).getD j 0)) ((pathDarts σ st s).getD (j + 1) 0)
  /-- The darts strictly between `d_{j+1}` and `rev d_j` lead to no inner vertex. -/
  chord : ∀ j, j + 1 < (pathDarts σ st s).length →
    ∀ k ∈ st.map.rot.between ((pathDarts σ st s).getD (j + 1) 0) (st.map.rev ((pathDarts σ st s).getD j 0)),
      ∀ i, 0 < i → i < (pathDarts σ st s).length → ¬ st.map.SameVertex (st.map.rev k) ((pathDarts σ st s).getD i 0)

variable {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X} {s : Split X}

/-- `walkDarts` follows the steps it takes: if the steps from `d` reach `target` first after `m ≤ fuel` steps, the walk
lists the darts on the way. -/
theorem walkDarts_eq {M : CombinatorialMap ℕ} {skip : Set ℕ} {target : ℕ} (next : ℕ → ℕ)
    (hnext : ∀ d, next d = (M.rot ^ Equiv.Perm.returnTime M.rot skipᶜ (M.rev d)) (M.rev d)) {fuel m : ℕ} {d : ℕ}
    (hm : m ≤ fuel) (htarget : next^[m] d = target) (hfirst : ∀ i < m, next^[i] d ≠ target) :
    walkDarts M skip target fuel d = (List.range (m + 1)).map fun i => next^[i] d := by
  induction fuel generalizing m d with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp [walkDarts]
  | succ fuel ih =>
    rcases m with _ | m
    · rw [Function.iterate_zero, id] at htarget
      simp [walkDarts, htarget]
    · have hd : d ≠ target := hfirst 0 (by omega)
      have hrest := ih (m := m) (d := next d) (by omega) (by rwa [← Function.iterate_succ_apply])
        fun i hi => by rw [← Function.iterate_succ_apply]; exact hfirst (i + 1) (by omega)
      rw [walkDarts, ite_eq_right hd, ← hnext d, hrest, List.range_succ_eq_map (n := m + 1), List.map_cons,
        List.map_map]
      rfl

/-! ### Points between two points of a cycle, for a permutation of any type -/

section Between

variable {α : Type*} {f : Equiv.Perm α} {x y u : α}

/-- A positive return time is attained: some positive iterate of `x` lies in `s`. -/
private theorem path_returnTime_exists {s : Set α} (h : 0 < Equiv.Perm.returnTime f s x) :
    ∃ k, 0 < k ∧ (f ^ k) x ∈ s := by
  by_contra hn
  rw [Equiv.Perm.returnTime, dite_eq_right hn] at h
  exact lt_irrefl 0 h

/-- A point strictly between `x` and `y` on the cycle of `f` is a positive iterate of `x`, and is neither
`y` nor `x` (`Equiv.Perm.mem_between`, for a permutation of any type). -/
private theorem path_mem_between (hu : u ∈ f.between x y) :
    (∃ i : ℕ, 0 < i ∧ (f ^ i) x = u) ∧ u ≠ y ∧ u ≠ x := by
  obtain ⟨i, hi, hlt, rfl⟩ := hu
  have h0 : 0 < Equiv.Perm.returnTime f {y} x := by omega
  obtain ⟨-, hmem, hmin⟩ := Equiv.Perm.returnTime_spec_of_exists f (path_returnTime_exists h0)
  refine ⟨⟨i, hi, rfl⟩, fun h => hmin i hi hlt h, fun h => ?_⟩
  apply hmin (Equiv.Perm.returnTime f {y} x - i) (by omega) (by omega)
  have e : (f ^ (Equiv.Perm.returnTime f {y} x - i)) ((f ^ i) x) = (f ^ Equiv.Perm.returnTime f {y} x) x := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [h] at e
  rw [e]
  exact hmem

/-- When `y = f ^ K x` with `K > 0`, the points strictly between `x` and `y` are iterates `f ^ i x` with
`0 < i < K`. -/
private theorem path_between_lt {K : ℕ} (hK : 0 < K) (hKy : (f ^ K) x = y) (hu : u ∈ f.between x y) :
    ∃ i, 0 < i ∧ i < K ∧ (f ^ i) x = u := by
  obtain ⟨i, hi, hlt, rfl⟩ := hu
  obtain ⟨-, -, hmin⟩ := Equiv.Perm.returnTime_spec_of_exists f (s := {y}) ⟨K, hK, hKy⟩
  refine ⟨i, hi, ?_, rfl⟩
  by_contra h
  exact hmin K hK (by omega) hKy

/-- When `y = f ^ K x` with `K > 0`, the point `f x` lies strictly between `x` and `y` unless it is `y`. -/
private theorem path_apply_mem_between {K : ℕ} (hK : 0 < K) (hKy : (f ^ K) x = y) (hne : f x ≠ y) :
    f x ∈ f.between x y := by
  obtain ⟨h0, hmem, -⟩ := Equiv.Perm.returnTime_spec_of_exists f (s := {y}) ⟨K, hK, hKy⟩
  refine ⟨1, one_pos, ?_, by rw [pow_one]⟩
  by_contra h
  have h1 : Equiv.Perm.returnTime f {y} x = 1 := by omega
  rw [h1, pow_one] at hmem
  exact hne hmem

/-- The point after a point strictly between `x` and `y` lies strictly between them unless it is `y`. -/
private theorem path_apply_mem_between_of_mem (hu : u ∈ f.between x y) (hne : f u ≠ y) :
    f u ∈ f.between x y := by
  obtain ⟨i, hi, hlt, rfl⟩ := hu
  have h0 : 0 < Equiv.Perm.returnTime f {y} x := by omega
  obtain ⟨-, hmem, -⟩ := Equiv.Perm.returnTime_spec_of_exists f (path_returnTime_exists h0)
  refine ⟨i + 1, by omega, ?_, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  by_contra h
  have e : i + 1 = Equiv.Perm.returnTime f {y} x := by omega
  apply hne
  rw [← Equiv.Perm.mul_apply, ← pow_succ', e]
  exact hmem

end Between

/-! ### Darts -/

section Darts

variable {M : CombinatorialMap ℕ}

/-- The other dart of the edge of a dart is a dart. -/
private theorem path_rev_mem_darts {x : ℕ} (hx : x ∈ M.darts) : M.rev x ∈ M.darts := by
  simp only [CombinatorialMap.darts, Set.mem_ofPred_eq, M.rev_rev] at hx ⊢
  exact fun h => hx h.symm

/-- The face permutation keeps the darts. -/
private theorem path_face_mem_darts {x : ℕ} (hx : x ∈ M.darts) : M.face x ∈ M.darts :=
  M.rot_mem_darts_iff.2 (path_rev_mem_darts hx)

/-- The iterates of the rotation keep the darts. -/
private theorem path_pow_rot_mem_darts {x : ℕ} (hx : x ∈ M.darts) (i : ℕ) : (M.rot ^ i) x ∈ M.darts := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact M.rot_mem_darts_iff.2 ih

/-- Along a chain of the face permutation starting at a dart, every point is a dart. -/
private theorem path_chain_mem_darts : ∀ {x : ℕ} {l : List ℕ}, (x :: l).IsChain (fun a b => M.face a = b) →
    x ∈ M.darts → ∀ y ∈ l, y ∈ M.darts
  | _, [], _, _, y, hy => by simp at hy
  | x, z :: l, h, hx, y, hy => by
    rw [List.isChain_cons_cons] at h
    have hz : z ∈ M.darts := h.1 ▸ path_face_mem_darts hx
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hz
    · exact path_chain_mem_darts h.2 hz y hy

/-- An iterate of the rotation stays at the vertex. -/
private theorem path_sameVertex_pow (x : ℕ) (i : ℕ) : M.SameVertex x ((M.rot ^ i) x) :=
  ⟨i, by rw [zpow_natCast]⟩

end Darts

/-! ### Splits with an interval of positions as a side -/

section Intervals

omit [DecidableEq X] in
/-- The position of the taxon at the position `i` is `i`. -/
private theorem path_pos_apply (σ : Fin (Fintype.card X) ≃ X) (i : Fin (Fintype.card X)) : pos σ (σ i) = i := by
  simp [pos]

/-- The sides of a split are any one of them and its complement. -/
private theorem path_val_eq {c : Split X} {A : Finset X} (hA : A ∈ c.val) : c.val = {A, Aᶜ} := by
  obtain ⟨B, -, -, hc⟩ := c.2
  rw [hc] at hA ⊢
  rcases Finset.mem_insert.1 hA with rfl | hA
  · rfl
  · rw [Finset.mem_singleton.1 hA, compl_compl, Finset.pair_comm]

/-- The taxa at the positions `a` to `b`. -/
private def pathIvl (σ : Fin (Fintype.card X) ≃ X) (a b : ℕ) : Finset X :=
  univ.filter fun x => a ≤ pos σ x ∧ pos σ x ≤ b

omit [DecidableEq X] in
/-- The taxa of `pathIvl σ a b` are those at the positions `a` to `b`. -/
private theorem path_mem_ivl {a b : ℕ} {x : X} : x ∈ pathIvl σ a b ↔ a ≤ pos σ x ∧ pos σ x ≤ b := by
  simp [pathIvl]

omit [DecidableEq X] in
/-- The taxon at the position `i` is in `pathIvl σ a b` iff `a ≤ i ≤ b`. -/
private theorem path_apply_mem_ivl {a b : ℕ} {i : Fin (Fintype.card X)} :
    σ i ∈ pathIvl σ a b ↔ a ≤ i ∧ (i : ℕ) ≤ b := by
  rw [path_mem_ivl, path_pos_apply]

/-- For a split with the side `{x_a, …, x_b}`, `1 ≤ a`, this side is `S'(x₁)`. -/
private theorem path_awaySide_eq (h0 : 0 < Fintype.card X) {c : Split X} {a b : ℕ} (ha : 1 ≤ a)
    (hc : pathIvl σ a b ∈ c.val) : awaySide σ c = pathIvl σ a b := by
  unfold awaySide
  rw [path_val_eq hc, Finset.filter_insert, ite_eq_left, Finset.filter_singleton, ite_eq_right]
  · simp
  · push Not
    exact ⟨σ ⟨0, h0⟩, by rw [Finset.mem_compl, path_apply_mem_ivl]; simp; omega, path_pos_apply σ _⟩
  · intro x hx
    rw [path_mem_ivl] at hx
    omega

/-- For a split with the side `{x_a, …, x_b}`, `1 ≤ a`, the other side is `S(x₁)`. -/
private theorem path_homeSide_eq (h0 : 0 < Fintype.card X) {c : Split X} {a b : ℕ} (ha : 1 ≤ a)
    (hc : pathIvl σ a b ∈ c.val) : homeSide σ c = (pathIvl σ a b)ᶜ := by
  unfold homeSide
  rw [path_val_eq hc, Finset.filter_insert, ite_eq_right, Finset.filter_singleton, ite_eq_left]
  · simp
  · exact ⟨σ ⟨0, h0⟩, by rw [Finset.mem_compl, path_apply_mem_ivl]; simp; omega, path_pos_apply σ _⟩
  · rintro ⟨x, hx, hx0⟩
    rw [path_mem_ivl] at hx
    omega

/-- Before the last position, `finRotate` moves to the next position. -/
private theorem path_finRotate_val {n : ℕ} (i : Fin n) (h : (i : ℕ) + 1 < n) : (finRotate n i : ℕ) = i + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact coe_finRotate_of_ne_last (Fin.ne_of_val_ne (by simp; omega))

/-- The split with the side `{x_a, …, x_b}` separates the taxa at the positions `i` and `i + 1` iff the
interval starts at `i + 1` or ends at `i`. -/
private theorem path_sep_iff {c : Split X} {a b : ℕ} (hc : pathIvl σ a b ∈ c.val) (hab : a ≤ b)
    (i : Fin (Fintype.card X)) (hi : (i : ℕ) + 1 < Fintype.card X) :
    Sep c (σ i) (σ (finRotate _ i)) ↔ (i : ℕ) + 1 = a ∨ (i : ℕ) = b := by
  unfold Sep
  rw [path_val_eq hc]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Finset.mem_compl,
    path_apply_mem_ivl, not_not, path_finRotate_val i hi]
  omega

/-- Two splits whose sides avoiding `x₁` are `{x_a, …, x_b}` and `{x_p, …, x_q}` are compatible iff the
intervals are disjoint or nested. -/
private theorem path_compatible_iff (h0 : 0 < Fintype.card X) {t s : Split X} {a b p q : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hbn : b < Fintype.card X) (hp : 1 ≤ p) (hpq : p ≤ q) (hqn : q < Fintype.card X)
    (ht : pathIvl σ a b ∈ t.val) (hs : pathIvl σ p q ∈ s.val) :
    t.Compatible s ↔ b < p ∨ q < a ∨ (p ≤ a ∧ b ≤ q) ∨ (a ≤ p ∧ q ≤ b) := by
  unfold Split.Compatible
  rw [path_val_eq ht, path_val_eq hs]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ((h | h) | (h | h))
    · by_contra hn
      have hi : max a p < Fintype.card X := by omega
      exact Finset.disjoint_left.1 h ((path_apply_mem_ivl (σ := σ) (i := ⟨max a p, hi⟩)).2 (by simp; omega))
        (path_apply_mem_ivl.2 (by simp; omega))
    · have h1 := Finset.disjoint_left.1 h ((path_apply_mem_ivl (σ := σ) (i := ⟨a, by omega⟩)).2 (by simp; omega))
      have h2 := Finset.disjoint_left.1 h ((path_apply_mem_ivl (σ := σ) (i := ⟨b, hbn⟩)).2 (by simp; omega))
      rw [Finset.mem_compl, not_not, path_apply_mem_ivl] at h1 h2
      simp at h1 h2
      omega
    · have h1 := Finset.disjoint_right.1 h ((path_apply_mem_ivl (σ := σ) (i := ⟨p, by omega⟩)).2 (by simp; omega))
      have h2 := Finset.disjoint_right.1 h ((path_apply_mem_ivl (σ := σ) (i := ⟨q, hqn⟩)).2 (by simp; omega))
      rw [Finset.mem_compl, not_not, path_apply_mem_ivl] at h1 h2
      simp at h1 h2
      omega
    · exfalso
      have h1 : σ ⟨0, h0⟩ ∈ (pathIvl σ a b)ᶜ := by rw [Finset.mem_compl, path_apply_mem_ivl]; simp; omega
      have h2 : σ ⟨0, h0⟩ ∈ (pathIvl σ p q)ᶜ := by rw [Finset.mem_compl, path_apply_mem_ivl]; simp; omega
      exact Finset.disjoint_left.1 h h1 h2
  · rintro (h | h | h | h)
    · refine Or.inl (Or.inl (Finset.disjoint_left.2 fun x hx hx' => ?_))
      rw [path_mem_ivl] at hx hx'
      omega
    · refine Or.inl (Or.inl (Finset.disjoint_left.2 fun x hx hx' => ?_))
      rw [path_mem_ivl] at hx hx'
      omega
    · refine Or.inl (Or.inr (Finset.disjoint_left.2 fun x hx hx' => ?_))
      rw [Finset.mem_compl, path_mem_ivl] at hx'
      rw [path_mem_ivl] at hx
      omega
    · refine Or.inr (Or.inl (Finset.disjoint_right.2 fun x hx hx' => ?_))
      rw [Finset.mem_compl, path_mem_ivl] at hx'
      rw [path_mem_ivl] at hx
      omega

omit [DecidableEq X] in
/-- A taxon is the one at the position `i` iff its position is `i`. -/
private theorem path_eq_iff_pos {x : X} {i : Fin (Fintype.card X)} : x = σ i ↔ pos σ x = i := by
  constructor
  · rintro rfl
    exact path_pos_apply σ i
  · intro h
    rw [← σ.apply_symm_apply x]
    exact congrArg σ (Fin.ext h)

end Intervals

/-! ### The trivial splits -/

section Trivial

/-- The colour `{x}|X - {x}` of the edge `f_x` is a trivial split. -/
private theorem path_isTrivialSplit_of_eq {x : X} {c : Split X} (h : trivialSplit x = some c) :
    IsTrivialSplit c := by
  unfold trivialSplit at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  exact ⟨{x}, Finset.mem_insert_self _ _, Finset.card_singleton x⟩

/-- With at least two taxa, the complement of a taxon is nonempty. -/
private theorem path_compl_singleton_nonempty (h2 : 2 ≤ Fintype.card X) (x : X) : ({x}ᶜ : Finset X).Nonempty := by
  rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
  omega

/-- With at least three taxa, the trivial splits of distinct taxa are distinct. -/
private theorem path_trivialSplit_inj (h3 : 3 ≤ Fintype.card X) {x y : X} (h : trivialSplit x = trivialSplit y) :
    x = y := by
  simp only [trivialSplit, path_compl_singleton_nonempty (by omega : 2 ≤ Fintype.card X), dite_true,
    Option.some.injEq] at h
  have h' : ({{x}, {x}ᶜ} : Finset (Finset X)) = {{y}, {y}ᶜ} := congrArg Subtype.val h
  have hx : ({x} : Finset X) ∈ ({{y}, {y}ᶜ} : Finset (Finset X)) := h' ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hx with h1 | h1
  · exact Finset.singleton_inj.1 h1
  · have h2 := congrArg Finset.card (Finset.mem_singleton.1 h1)
    rw [Finset.card_singleton, Finset.card_compl, Finset.card_singleton] at h2
    omega

end Trivial

/-! ### The split of the step and the splits of `T` -/

section Lemma1

/-- The split `s` of a step: `S'(x₁) = {x_p, …, x_q}` for `p = firstPos σ s` and `q = lastPos σ s`, with
`1 ≤ p < q < n`, `s` being nontrivial. -/
private theorem path_setup (h3 : 3 ≤ Fintype.card X) (hS : StepHyp σ T s) :
    1 ≤ firstPos σ s ∧ firstPos σ s < lastPos σ s ∧ lastPos σ s < Fintype.card X ∧
      pathIvl σ (firstPos σ s) (lastPos σ s) ∈ s.val ∧
      awaySide σ s = pathIvl σ (firstPos σ s) (lastPos σ s) := by
  obtain ⟨p, q, hp, hpq, hqn, hs⟩ := hS.realizable
  have haway : awaySide σ s = pathIvl σ p q := path_awaySide_eq (by omega) hp hs
  have himage : (pathIvl σ p q).image (pos σ) = Finset.Icc p q := by
    ext i
    simp only [Finset.mem_image, path_mem_ivl, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hi
      exact ⟨σ ⟨i, by omega⟩, by rw [path_pos_apply]; exact hi, path_pos_apply σ _⟩
  have hfirst : firstPos σ s = p := by
    unfold firstPos
    rw [haway, himage, Finset.coe_Icc]
    exact csInf_Icc hpq
  have hlast : lastPos σ s = q := by
    unfold lastPos
    rw [haway]
    apply le_antisymm
    · exact Finset.sup_le fun x hx => (path_mem_ivl.1 hx).2
    · have h := Finset.le_sup (f := pos σ) ((path_apply_mem_ivl (σ := σ) (i := ⟨q, hqn⟩)).2 ⟨hpq, le_rfl⟩)
      rwa [path_pos_apply] at h
  have hne : p ≠ q := by
    rintro rfl
    apply hS.nontrivial
    refine ⟨pathIvl σ p p, hs, Finset.card_eq_one.2 ⟨σ ⟨p, hqn⟩, ?_⟩⟩
    ext x
    rw [path_mem_ivl, Finset.mem_singleton, path_eq_iff_pos]
    simp only
    omega
  rw [hfirst, hlast]
  exact ⟨hp, lt_of_le_of_ne hpq hne, hqn, hs, haway⟩

/-- **The order of processing** in Lemma 1: the side `S'_t(x₁) = {x_a, …, x_b}` of a split `t` of `T` is
not strictly inside `S'(x₁) = {x_p, …, x_q}`, since `|S_t(x₁)| ≤ |S(x₁)|`. -/
private theorem path_not_ssubset (hS : StepHyp σ T s) {t : Split X} (htT : t ∈ T) {a b p q : ℕ} (ha : 1 ≤ a)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hqn : q < Fintype.card X) (ht : pathIvl σ a b ∈ t.val)
    (hs : pathIvl σ p q ∈ s.val) : ¬ (p ≤ a ∧ b ≤ q ∧ (p < a ∨ b < q)) := by
  rintro ⟨hpa, hbq, hlt⟩
  have h0 : 0 < Fintype.card X := by omega
  have hord := hS.order t htT
  rw [path_homeSide_eq h0 ha ht, path_homeSide_eq h0 hp hs, Finset.card_compl, Finset.card_compl] at hord
  have hsub : pathIvl σ a b ⊆ pathIvl σ p q := fun x hx => by
    rw [path_mem_ivl] at hx ⊢
    omega
  have hss : pathIvl σ a b ⊂ pathIvl σ p q := by
    rw [Finset.ssubset_iff_of_subset hsub]
    rcases hlt with hlt | hlt
    · refine ⟨σ ⟨p, by omega⟩, (path_apply_mem_ivl (σ := σ)).2 ⟨le_rfl, hpq⟩, fun h => ?_⟩
      rw [path_apply_mem_ivl] at h
      simp only at h
      omega
    · refine ⟨σ ⟨q, hqn⟩, (path_apply_mem_ivl (σ := σ)).2 ⟨hpq, le_rfl⟩, fun h => ?_⟩
      rw [path_apply_mem_ivl] at h
      simp only at h
      omega
  have h1 := Finset.card_lt_card hss
  have h2 := Finset.card_le_univ (pathIvl σ p q)
  omega

/-- A split `t` of `T` read on the positions: its side `S'_t(x₁) = {x_a, …, x_b}`, the consecutive taxa it
separates (it is crossed between the positions `a - 1, a` and `b, b + 1`), its compatibility with `s`, and the order of
processing. -/
private theorem path_interval (hI : Inv σ T st) (hS : StepHyp σ T s) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hqn : q < Fintype.card X) (hs : pathIvl σ p q ∈ s.val) {t : Split X} (htT : t ∈ T) :
    ∃ a b, 1 ≤ a ∧ a ≤ b ∧ b < Fintype.card X ∧
      (∀ i : Fin (Fintype.card X), (i : ℕ) + 1 < Fintype.card X →
        (Sep t (σ i) (σ (finRotate _ i)) ↔ (i : ℕ) + 1 = a ∨ (i : ℕ) = b)) ∧
      (t.Compatible s ↔ b < p ∨ q < a ∨ (p ≤ a ∧ b ≤ q) ∨ (a ≤ p ∧ q ≤ b)) ∧
      ¬ (p ≤ a ∧ b ≤ q ∧ (p < a ∨ b < q)) := by
  obtain ⟨a, b, ha, hab, hbn, ht⟩ := hI.realizable t htT
  exact ⟨a, b, ha, hab, hbn, fun i hi => path_sep_iff ht hab i hi,
    path_compatible_iff (by omega) ha hab hbn hp hpq hqn ht hs, path_not_ssubset hS htT ha hp hpq hqn ht hs⟩

end Lemma1

/-! ### The walk of Algorithm 2 along the outer face -/

section Walk

variable {seg : ℕ → List ℕ}

/-- The darts that Algorithm 2 skips for a split with last position `q`: those of the edges `f_x`, `x ≠ x_q`, at their
inner ends. -/
private def pathSkip (σ : Fin (Fintype.card X) ≃ X) (st : State X) (q : ℕ) : Set ℕ :=
  {d | ∃ x, pos σ x ≠ q ∧ d = st.map.rev (st.leaf x)}

/-- The step of the walk of Algorithm 2 from the dart `d`. -/
private def pathNext (M : CombinatorialMap ℕ) (skip : Set ℕ) (d : ℕ) : ℕ :=
  (M.rot ^ Equiv.Perm.returnTime M.rot skipᶜ (M.rev d)) (M.rev d)

/-- A step of the walk from `a` to `b` skipping only edges `f_x` with `x_p < x < x_q`: `b = rot ^ K (rev a)` is not
skipped, and the darts `rot ^ i (rev a)`, `0 < i < K`, are the inner ends of such edges. -/
private def PathHop (σ : Fin (Fintype.card X) ≃ X) (st : State X) (p q a b : ℕ) : Prop :=
  b ∉ pathSkip σ st q ∧ ∃ K, 0 < K ∧ (st.map.rot ^ K) (st.map.rev a) = b ∧
    ∀ i, 0 < i → i < K → ∃ j, p < j ∧ j < q ∧ (st.map.rot ^ i) (st.map.rev a) = st.map.rev (leafAt σ st j)

/-- The darts of the path from position `i` on: the darts `seg i, …, seg (q - 1)` and the dart of `f_q` arriving at
`λ(x_q)`. -/
private def pathTail (σ : Fin (Fintype.card X) ≃ X) (st : State X) (seg : ℕ → List ℕ) (q i : ℕ) : List ℕ :=
  (List.range' i (q - i)).flatMap seg ++ [st.map.rev (leafAt σ st q)]

/-- The dart of the edge `f` leaving the labelled vertex at the position `i < n`. -/
private theorem path_leafAt_eq {i : ℕ} (hi : i < Fintype.card X) : leafAt σ st i = st.leaf (σ ⟨i, hi⟩) :=
  dite_eq_left hi

/-- The dart of `f_x` at its inner end is skipped when `x ≠ x_q`. -/
private theorem path_rev_leafAt_mem_skip {q j : ℕ} (hjq : j ≠ q) (hjn : j < Fintype.card X) :
    st.map.rev (leafAt σ st j) ∈ pathSkip σ st q :=
  ⟨σ ⟨j, hjn⟩, by rw [path_pos_apply]; exact hjq, by rw [path_leafAt_eq hjn]⟩

/-- The dart of `f_q` at its inner end is not skipped: the edges `f` have distinct colours. -/
private theorem path_rev_leafAt_not_mem_skip (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) {q : ℕ}
    (hqn : q < Fintype.card X) : st.map.rev (leafAt σ st q) ∉ pathSkip σ st q := by
  rintro ⟨x, hx, he⟩
  rw [path_leafAt_eq hqn] at he
  have hc := congrArg st.color (st.map.rev.injective he)
  rw [hI.leaf_color, hI.leaf_color] at hc
  apply hx
  rw [← path_trivialSplit_inj h3 hc, path_pos_apply]

/-- A hop is a step of the walk of Algorithm 2. -/
private theorem PathHop.next {p q a b : ℕ} (hqn : q < Fintype.card X) (h : PathHop σ st p q a b) :
    pathNext st.map (pathSkip σ st q) a = b := by
  obtain ⟨hb, K, hK, hKb, hmid⟩ := h
  have hR : Equiv.Perm.returnTime st.map.rot (pathSkip σ st q)ᶜ (st.map.rev a) = K := by
    refine Equiv.Perm.returnTime_eq _ hK (by rw [hKb]; exact hb) fun i hi hik => ?_
    obtain ⟨j, hpj, hjq, hj⟩ := hmid i hi hik
    rw [hj, Set.notMem_compl_iff]
    exact path_rev_leafAt_mem_skip (by omega) (by omega)
  unfold pathNext
  rw [hR, hKb]

/-- A hop leaves the vertex where its first dart arrives. -/
private theorem PathHop.sameVertex {p q a b : ℕ} (h : PathHop σ st p q a b) :
    st.map.SameVertex (st.map.rev a) b := by
  obtain ⟨-, K, -, hKb, -⟩ := h
  exact hKb ▸ path_sameVertex_pow _ K

/-- The darts that a hop passes over are the inner ends of edges `f_x` with `x_p < x < x_q`. -/
private theorem PathHop.between {p q a b : ℕ} (h : PathHop σ st p q a b) {k : ℕ}
    (hk : k ∈ st.map.rot.between (st.map.rev a) b) : ∃ i, p < i ∧ i < q ∧ k = st.map.rev (leafAt σ st i) := by
  obtain ⟨-, K, hK, hKb, hmid⟩ := h
  obtain ⟨i, hi, hiK, rfl⟩ := path_between_lt hK hKb hk
  exact hmid i hi hiK

/-- Following the face permutation to a dart that is not skipped is a hop. -/
private theorem path_hop_of_face {p q a b : ℕ} (hab : st.map.face a = b) (hb : b ∉ pathSkip σ st q) :
    PathHop σ st p q a b :=
  ⟨hb, 1, one_pos, by rw [pow_one]; exact hab, fun i hi hi1 => absurd hi1 (by omega)⟩

/-- If the face permutation takes `a` to the inner end of the edge `f_j`, `x_p < x_j < x_q`, the walk from
`a` passes over it and goes on as the walk from the dart of `f_j` leaving `λ(x_j)`, since
`rot (rev a) = face a`. -/
private theorem path_hop_of_face_leaf {p q a b j : ℕ} (hpj : p < j) (hjq : j < q)
    (ha : st.map.face a = st.map.rev (leafAt σ st j)) (h : PathHop σ st p q (leafAt σ st j) b) :
    PathHop σ st p q a b := by
  obtain ⟨hb, K, hK, hKb, hmid⟩ := h
  have hrot : st.map.rot (st.map.rev a) = st.map.rev (leafAt σ st j) := ha
  refine ⟨hb, K + 1, by omega, by rw [pow_succ, Equiv.Perm.mul_apply, hrot, hKb], fun i hi hiK => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨j, hpj, hjq, by rw [zero_add, pow_one]; exact hrot⟩
  · obtain ⟨j', h1, h2, h3⟩ := hmid m hm (by omega)
    exact ⟨j', h1, h2, by rw [pow_succ, Equiv.Perm.mul_apply, hrot, h3]⟩

/-- A piece of the outer face: the dart of `f` leaving `λ(σ i)` and the darts `seg i` follow each other by
the face permutation, which takes the last of them to the dart of `f` arriving at `λ(σ (i + 1))`. -/
private theorem path_piece_chain (hseg : OuterFace σ T st seg) {i : ℕ} (hi : i < Fintype.card X) :
    (leafAt σ st i :: seg i).IsChain (fun a b => st.map.face a = b) ∧
      st.map.face ((leafAt σ st i :: seg i).getLast (List.cons_ne_nil _ _)) =
        st.map.rev (leafAt σ st ((i + 1) % Fintype.card X)) := by
  have h := hseg.chain i hi
  unfold outerPiece at h
  rw [← List.cons_append, List.isChain_append] at h
  exact ⟨h.1, h.2.2 _ (List.getLast?_eq_some_getLast _) _ rfl⟩

/-- The darts `seg i` of the outer face are darts. -/
private theorem path_seg_mem_darts (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {i : ℕ}
    (hi : i < Fintype.card X) {k : ℕ} (hk : k ∈ seg i) : k ∈ st.map.darts :=
  path_chain_mem_darts (path_piece_chain hseg hi).1 (by rw [path_leafAt_eq hi]; exact hI.leaf_mem _) k hk

/-- A dart of `seg i` is coloured by a split of `T` separating `σ i` from `σ (i + 1)`. -/
private theorem path_seg_color (hI : Inv σ T st) (hseg : OuterFace σ T st seg) (i : Fin (Fintype.card X))
    {k : ℕ} (hk : k ∈ seg i) : ∃ c, st.color k = some c ∧ c ∈ T ∧ Sep c (σ i) (σ (finRotate _ i)) := by
  obtain ⟨c, hc, -⟩ := hI.color_mem k (path_seg_mem_darts hI hseg i.2 hk)
  exact ⟨c, hc, (hseg.color_iff i c).1 (hc ▸ List.mem_map_of_mem hk)⟩

/-- The darts `seg i` are not skipped: their colours are nontrivial. -/
private theorem path_seg_not_mem_skip (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {i : ℕ}
    (hi : i < Fintype.card X) {k : ℕ} (hk : k ∈ seg i) {q : ℕ} : k ∉ pathSkip σ st q := by
  rintro ⟨x, -, rfl⟩
  obtain ⟨c, hc, hcT, -⟩ := path_seg_color hI hseg ⟨i, hi⟩ hk
  rw [hI.color_rev _ (hI.leaf_mem x), hI.leaf_color] at hc
  exact hI.nontrivial c hcT (path_isTrivialSplit_of_eq hc)

/-- The darts of the path from the position `i < q` on start with `seg i`. -/
private theorem path_tail_cons {q i : ℕ} (hiq : i < q) :
    pathTail σ st seg q i = seg i ++ pathTail σ st seg q (i + 1) := by
  unfold pathTail
  rw [show q - i = (q - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]

/-- One position of the walk: from `λ(σ i)` the path follows `seg i`, passes over the inner end of
`f_{i+1}` when `i + 1 < q`, and goes on as from `λ(σ (i + 1))`. -/
private theorem path_chain_step (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hseg : OuterFace σ T st seg)
    {p q i : ℕ} (hpi : p ≤ i) (hiq : i < q) (hqn : q < Fintype.card X)
    (hnext : i + 1 < q → (leafAt σ st (i + 1) :: pathTail σ st seg q (i + 1)).IsChain (PathHop σ st p q)) :
    (leafAt σ st i :: pathTail σ st seg q i).IsChain (PathHop σ st p q) := by
  obtain ⟨hch, hlast⟩ := path_piece_chain hseg (i := i) (by omega)
  rw [Nat.mod_eq_of_lt (show i + 1 < Fintype.card X by omega)] at hlast
  rw [path_tail_cons hiq, ← List.cons_append]
  refine List.IsChain.append ?_ ?_ ?_
  · exact hch.imp_of_mem_tail_imp fun a b _ hb hab =>
      path_hop_of_face hab (path_seg_not_mem_skip hI hseg (by omega) hb)
  · rcases Nat.lt_or_ge (i + 1) q with h | h
    · exact (hnext h).tail
    · rw [show i + 1 = q by omega]
      unfold pathTail
      simp
  · intro x hx y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_def, Option.some.injEq] at hx
    subst hx
    rcases Nat.lt_or_ge (i + 1) q with h | h
    · exact path_hop_of_face_leaf (by omega) h hlast ((List.isChain_cons.1 (hnext h)).1 y hy)
    · obtain rfl : q = i + 1 := by omega
      unfold pathTail at hy
      simp at hy
      subst hy
      exact path_hop_of_face hlast (path_rev_leafAt_not_mem_skip h3 hI hqn)

/-- **The path runs along the outer face, skipping intermediate leaf edges**: consecutive darts of
`leafAt p :: (seg p ++ … ++ seg (q - 1) ++ [rev (leafAt q)])` are hops. -/
private theorem path_chain (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {p q : ℕ}
    (hpq : p < q) (hqn : q < Fintype.card X) :
    (leafAt σ st p :: pathTail σ st seg q p).IsChain (PathHop σ st p q) := by
  have key : ∀ d i, i + 1 + d = q → p ≤ i →
      (leafAt σ st i :: pathTail σ st seg q i).IsChain (PathHop σ st p q) := by
    intro d
    induction d with
    | zero =>
      intro i hi hpi
      exact path_chain_step h3 hI hseg hpi (by omega) hqn fun h => absurd h (by omega)
    | succ d ih =>
      intro i hi hpi
      exact path_chain_step h3 hI hseg hpi (by omega) hqn fun _ => ih (i + 1) (by omega) (by omega)
  exact key (q - p - 1) p (by omega) le_rfl

end Walk

/-! ### Lemma 1: the colours of the path -/

section Colors

variable {seg : ℕ → List ℕ}

/-- An inner dart of the path is a dart of `seg i` for some `p ≤ i < q`. -/
private theorem path_mem_inner {p q k : ℕ} (hk : k ∈ (List.range' p (q - p)).flatMap seg) :
    ∃ i, p ≤ i ∧ i < q ∧ k ∈ seg i := by
  obtain ⟨i, hi, hk⟩ := List.mem_flatMap.1 hk
  rw [List.mem_range'_1] at hi
  exact ⟨i, hi.1, by omega, hk⟩

/-- The inner darts of the path are darts. -/
private theorem path_inner_mem_darts (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {p q : ℕ}
    (hqn : q < Fintype.card X) {k : ℕ} (hk : k ∈ (List.range' p (q - p)).flatMap seg) : k ∈ st.map.darts := by
  obtain ⟨i, -, hiq, hk⟩ := path_mem_inner hk
  exact path_seg_mem_darts hI hseg (by omega) hk

/-- The inner darts of the path are not skipped. -/
private theorem path_inner_not_mem_skip (hI : Inv σ T st) (hseg : OuterFace σ T st seg) {p q : ℕ}
    (hqn : q < Fintype.card X) {k : ℕ} (hk : k ∈ (List.range' p (q - p)).flatMap seg) :
    k ∉ pathSkip σ st q := by
  obtain ⟨i, -, hiq, hk⟩ := path_mem_inner hk
  exact path_seg_not_mem_skip hI hseg (by omega) hk

/-- **Lemma 1**: an inner dart of the path is coloured by a split of `T` incompatible with `s`. -/
private theorem path_inner_color (hI : Inv σ T st) (hS : StepHyp σ T s) (hseg : OuterFace σ T st seg) {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hqn : q < Fintype.card X) (hs : pathIvl σ p q ∈ s.val) {k : ℕ}
    (hk : k ∈ (List.range' p (q - p)).flatMap seg) : ∃ c, st.color k = some c ∧ c ∈ T ∧ ¬ c.Compatible s := by
  obtain ⟨i, hpi, hiq, hk⟩ := path_mem_inner hk
  obtain ⟨c, hc, hcT, hsep⟩ := path_seg_color hI hseg ⟨i, by omega⟩ hk
  obtain ⟨a, b, ha, hab, hbn, hsepi, hcomp, hord⟩ := path_interval hI hS hp hpq hqn hs hcT
  have hi := (hsepi ⟨i, by omega⟩ (by simp only; omega)).1 hsep
  refine ⟨c, hc, hcT, fun h => ?_⟩
  rw [hcomp] at h
  simp only at hi
  omega

/-- **Lemma 1**: the inner darts of the path have distinct colours. -/
private theorem path_inner_nodup (hI : Inv σ T st) (hS : StepHyp σ T s) (hseg : OuterFace σ T st seg) {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hqn : q < Fintype.card X) (hs : pathIvl σ p q ∈ s.val) :
    (((List.range' p (q - p)).flatMap seg).map st.color).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [List.mem_range'_1] at hi
    exact hseg.color_nodup i (by omega)
  · refine (List.pairwise_lt_range' (s := p) (n := q - p)).imp_of_mem fun {i j} hi hj hij => ?_
    rw [List.mem_range'_1] at hi hj
    intro o hoi hoj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hoi
    obtain ⟨k', hk', hkk'⟩ := List.mem_map.1 hoj
    obtain ⟨c, hc, hcT, hsep⟩ := path_seg_color hI hseg ⟨i, by omega⟩ hk
    obtain ⟨c', hc', -, hsep'⟩ := path_seg_color hI hseg ⟨j, by omega⟩ hk'
    rw [hc, hc', Option.some.injEq] at hkk'
    subst hkk'
    obtain ⟨a, b, ha, hab, hbn, hsepi, -, hord⟩ := path_interval hI hS hp hpq hqn hs hcT
    have h1 := (hsepi ⟨i, by omega⟩ (by simp only; omega)).1 hsep
    have h2 := (hsepi ⟨j, by omega⟩ (by simp only; omega)).1 hsep'
    simp only at h1 h2
    omega

/-- **Lemma 1**: every split of `T` incompatible with `s` colours an inner dart of the path. -/
private theorem path_inner_mem (hI : Inv σ T st) (hS : StepHyp σ T s) (hseg : OuterFace σ T st seg) {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hqn : q < Fintype.card X) (hs : pathIvl σ p q ∈ s.val) {c : Split X}
    (hcT : c ∈ T) (hc : ¬ c.Compatible s) : some c ∈ ((List.range' p (q - p)).flatMap seg).map st.color := by
  obtain ⟨a, b, ha, hab, hbn, hsepi, hcomp, hord⟩ := path_interval hI hS hp hpq hqn hs hcT
  have hex : ∃ i, p ≤ i ∧ i < q ∧ (i + 1 = a ∨ i = b) := by
    by_cases h1 : p + 1 ≤ a ∧ a ≤ q
    · exact ⟨a - 1, by omega, by omega, Or.inl (by omega)⟩
    by_cases h2 : p ≤ b ∧ b < q
    · exact ⟨b, h2.1, h2.2, Or.inr rfl⟩
    exact absurd (hcomp.2 (by omega)) hc
  obtain ⟨i, hpi, hiq, hi⟩ := hex
  have hsep := (hsepi ⟨i, by omega⟩ (by simp only; omega)).2 hi
  have hmem := (hseg.color_iff ⟨i, by omega⟩ c).2 ⟨hcT, hsep⟩
  rw [List.map_flatMap]
  exact List.mem_flatMap.2 ⟨i, List.mem_range'_1.2 ⟨hpi, by omega⟩, hmem⟩

/-- The dart of `f` leaving the labelled vertex at the position `i` has the colour `{σ i}|X - {σ i}`. -/
private theorem path_color_leafAt (hI : Inv σ T st) {i : ℕ} (hi : i < Fintype.card X) :
    st.color (leafAt σ st i) = trivialSplit (σ ⟨i, hi⟩) := by
  rw [path_leafAt_eq hi, hI.leaf_color]

/-- The dart of `f` arriving at the labelled vertex at the position `i` has the colour
`{σ i}|X - {σ i}`. -/
private theorem path_color_rev_leafAt (hI : Inv σ T st) {i : ℕ} (hi : i < Fintype.card X) :
    st.color (st.map.rev (leafAt σ st i)) = trivialSplit (σ ⟨i, hi⟩) := by
  rw [path_leafAt_eq hi, hI.color_rev _ (hI.leaf_mem _), hI.leaf_color]

/-- **Lemma 1**: the darts of the path have distinct colours. -/
private theorem path_color_nodup (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s)
    (hseg : OuterFace σ T st seg) {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (hqn : q < Fintype.card X)
    (hs : pathIvl σ p q ∈ s.val) : ((leafAt σ st p :: pathTail σ st seg q p).map st.color).Nodup := by
  have hF := path_inner_nodup hI hS hseg hp hpq.le hqn hs
  have hnot : ∀ x : X, trivialSplit x ∉ ((List.range' p (q - p)).flatMap seg).map st.color := by
    intro x hx
    obtain ⟨k, hk, hkx⟩ := List.mem_map.1 hx
    obtain ⟨c, hc, hcT, -⟩ := path_inner_color hI hS hseg hp hpq.le hqn hs hk
    rw [hc] at hkx
    exact hI.nontrivial c hcT (path_isTrivialSplit_of_eq hkx.symm)
  unfold pathTail
  rw [List.map_cons, List.map_append, List.map_singleton, List.nodup_cons, List.nodup_append,
    path_color_leafAt hI (by omega), path_color_rev_leafAt hI hqn]
  refine ⟨fun h => ?_, hF, List.nodup_singleton _, fun a ha b hb => ?_⟩
  · rcases List.mem_append.1 h with h | h
    · exact hnot _ h
    · have h' := path_trivialSplit_inj h3 (List.mem_singleton.1 h)
      have h'' := congrArg Fin.val (σ.injective h')
      simp only at h''
      omega
  · rw [List.mem_singleton.1 hb]
    rintro rfl
    exact hnot _ ha

/-- **Lemma 1**: the path has an inner dart for each split of `T` incompatible with `s`. -/
private theorem path_inner_length (hI : Inv σ T st) (hS : StepHyp σ T s) (hseg : OuterFace σ T st seg) {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hqn : q < Fintype.card X) (hs : pathIvl σ p q ∈ s.val) :
    ((List.range' p (q - p)).flatMap seg).length = {t | t ∈ T ∧ ¬ t.Compatible s}.ncard := by
  rw [← List.length_map (f := st.color), ← List.toFinset_card_of_nodup (path_inner_nodup hI hS hseg hp hpq hqn hs),
    ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective {t | t ∈ T ∧ ¬ t.Compatible s} (Option.some_injective _)]
  apply congrArg Set.ncard
  ext o
  rw [List.coe_toFinset, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro ho
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    obtain ⟨c, hc, hcT, hnc⟩ := path_inner_color hI hS hseg hp hpq hqn hs hk
    exact ⟨c, ⟨hcT, hnc⟩, hc.symm⟩
  · rintro ⟨c, ⟨hcT, hnc⟩, rfl⟩
    exact path_inner_mem hI hS hseg hp hpq hqn hs hcT hnc

end Colors

/-! ### The vertices of the path, through the sides -/

section Index

variable {p q : ℕ} {L : List ℕ}

/-- `getD` within the bounds of a list. -/
private theorem path_getD_eq {j : ℕ} (hj : j < L.length) : L.getD j 0 = L[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- Consecutive darts of a chain of hops. -/
private theorem path_hop_getD (hch : L.IsChain (PathHop σ st p q)) {j : ℕ} (hj : j + 1 < L.length) :
    PathHop σ st p q (L.getD j 0) (L.getD (j + 1) 0) := by
  rw [path_getD_eq (by omega), path_getD_eq hj]
  exact List.isChain_iff_getElem.1 hch j hj

/-- Distinct darts of a list with distinct colours have distinct colours. -/
private theorem path_color_ne (hcol : (L.map st.color).Nodup) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hij : i ≠ j) : st.color (L.getD i 0) ≠ st.color (L.getD j 0) := by
  rw [path_getD_eq hi, path_getD_eq hj]
  intro h
  apply hij
  refine (List.Nodup.getElem_inj_iff hcol (hi := by simpa using hi) (hj := by simpa using hj)).1 ?_
  simpa using h

/-- The darts of a list of darts. -/
private theorem path_getD_mem_darts (hdarts : ∀ k ∈ L, k ∈ st.map.darts) {j : ℕ} (hj : j < L.length) :
    L.getD j 0 ∈ st.map.darts := by
  rw [path_getD_eq hj]
  exact hdarts _ (List.getElem_mem _)

/-- The colours of the darts `d_{i₀}, …, d_{i-1}` of the path. -/
private def pathColors (st : State X) (L : List ℕ) (i₀ i : ℕ) : Finset (Split X) :=
  (Finset.Ico i₀ i).biUnion fun j => (st.color (L.getD j 0)).toFinset

/-- Along the path, the sides change by the colours of its darts. -/
private theorem path_phi {Φ : ℕ → Finset (Split X)} (hΦ : Sides σ T st Φ)
    (hch : L.IsChain (PathHop σ st p q)) (hcol : (L.map st.color).Nodup) (hdarts : ∀ k ∈ L, k ∈ st.map.darts)
    {i₀ : ℕ} : ∀ i, i₀ ≤ i → i < L.length →
      Φ (L.getD i 0) = symmDiff (Φ (L.getD i₀ 0)) (pathColors st L i₀ i) := by
  intro i hi₀
  induction i, hi₀ using Nat.le_induction with
  | base =>
    intro _
    rw [pathColors, Finset.Ico_self, Finset.biUnion_empty, ← Finset.bot_eq_empty, symmDiff_bot]
  | succ i hi₀i ih =>
    intro hi
    have hd := path_getD_mem_darts hdarts (j := i) (by omega)
    have hdisj : Disjoint (pathColors st L i₀ i) (st.color (L.getD i 0)).toFinset := by
      rw [Finset.disjoint_left]
      intro c hc hc'
      obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.1 hc
      rw [Finset.mem_Ico] at hj
      rw [Option.mem_toFinset, Option.mem_def] at hcj hc'
      exact path_color_ne hcol (by omega) (by omega) (show j ≠ i by omega) (hcj.trans hc'.symm)
    rw [phi_eq_of_sameVertex hΦ.rot (path_rev_mem_darts hd) (path_hop_getD hch hi).sameVertex, hΦ.rev _ hd,
      ih (by omega), symmDiff_assoc, Disjoint.symmDiff_eq_sup hdisj, pathColors, pathColors,
      Nat.Ico_succ_right_eq_insert_Ico hi₀i, Finset.biUnion_insert, Finset.union_comm]

/-- The darts `d_{i₀}, …, d_{i-1}` of the path have `i - i₀` colours. -/
private theorem path_card_colors (hI : Inv σ T st) (hcol : (L.map st.color).Nodup)
    (hdarts : ∀ k ∈ L, k ∈ st.map.darts) {i₀ i : ℕ} (hi : i ≤ L.length) :
    (pathColors st L i₀ i).card = i - i₀ := by
  unfold pathColors
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨c, hc, -⟩ := hI.color_mem _ (path_getD_mem_darts hdarts (j := j) (by omega))
    rw [hc, Option.toFinset_some, Finset.card_singleton]
  · intro j hj j' hj' hne
    rw [Finset.mem_coe, Finset.mem_Ico] at hj hj'
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    rw [Option.mem_toFinset, Option.mem_def] at hc hc'
    exact path_color_ne hcol (by omega) (by omega) hne (hc.trans hc'.symm)

/-- The sides at `d_{i₀}` and `d_i` differ by `i - i₀` splits. -/
private theorem path_card_symmDiff (hI : Inv σ T st) {Φ : ℕ → Finset (Split X)} (hΦ : Sides σ T st Φ)
    (hch : L.IsChain (PathHop σ st p q)) (hcol : (L.map st.color).Nodup) (hdarts : ∀ k ∈ L, k ∈ st.map.darts)
    {i₀ i : ℕ} (hi₀ : i₀ ≤ i) (hi : i < L.length) :
    (symmDiff (Φ (L.getD i₀ 0)) (Φ (L.getD i 0))).card = i - i₀ := by
  rw [path_phi hΦ hch hcol hdarts i hi₀ hi, symmDiff_symmDiff_cancel_left,
    path_card_colors hI hcol hdarts hi.le]

/-- The vertices of the path are distinct, their sides differing by the colours between them. -/
private theorem path_distinct (hI : Inv σ T st) (hch : L.IsChain (PathHop σ st p q))
    (hcol : (L.map st.color).Nodup) (hdarts : ∀ k ∈ L, k ∈ st.map.darts) {i j : ℕ} (hij : i < j)
    (hj : j < L.length) : ¬ st.map.SameVertex (L.getD i 0) (L.getD j 0) := by
  intro hsv
  obtain ⟨Φ, hΦ⟩ := hI.sides
  have h := path_card_symmDiff hI hΦ hch hcol hdarts hij.le hj
  rw [phi_eq_of_sameVertex hΦ.rot (path_getD_mem_darts hdarts (by omega)) hsv, symmDiff_self,
    Finset.bot_eq_empty, Finset.card_empty] at h
  omega

/-- A dart at `u_{j+1}` strictly between `d_{j+1}` and `rev d_j` leads to no vertex of the path: by the sides it would
lead to `u_j` or `u_{j+2}`, and be parallel to `d_j` or `d_{j+1}`. -/
private theorem path_chord (hI : Inv σ T st) (hch : L.IsChain (PathHop σ st p q))
    (hcol : (L.map st.color).Nodup) (hdarts : ∀ k ∈ L, k ∈ st.map.darts) {j : ℕ} (hj : j + 1 < L.length) {k : ℕ}
    (hk : k ∈ st.map.rot.between (L.getD (j + 1) 0) (st.map.rev (L.getD j 0))) {i : ℕ} (hi : i < L.length) :
    ¬ st.map.SameVertex (st.map.rev k) (L.getD i 0) := by
  intro hsv
  obtain ⟨Φ, hΦ⟩ := hI.sides
  obtain ⟨⟨m, -, rfl⟩, hk1, hk2⟩ := path_mem_between hk
  have ha := path_getD_mem_darts hdarts hj
  have hkd := path_pow_rot_mem_darts ha m
  have hsv1 := path_sameVertex_pow (M := st.map) (L.getD (j + 1) 0) m
  obtain ⟨c, hc, -⟩ := hI.color_mem _ hkd
  have e1 := phi_eq_of_sameVertex hΦ.rot ha hsv1
  have e2 := phi_eq_of_sameVertex hΦ.rot (path_rev_mem_darts hkd) hsv
  have hcard : (symmDiff (Φ (L.getD (j + 1) 0)) (Φ (L.getD i 0))).card = 1 := by
    rw [e2, hΦ.rev _ hkd, e1, hc, Option.toFinset_some, symmDiff_symmDiff_cancel_left, Finset.card_singleton]
  have hij : i = j + 2 ∨ i = j := by
    rcases le_or_gt (j + 1) i with h | h
    · have := path_card_symmDiff hI hΦ hch hcol hdarts h hi
      omega
    · have := path_card_symmDiff hI hΦ hch hcol hdarts h.le hj
      rw [symmDiff_comm] at this
      omega
  rcases hij with rfl | rfl
  · have h1 := (path_hop_getD hch (j := j + 1) hi).sameVertex
    exact hk2 (hI.no_multi _ hkd _ ha hsv1.symm (hsv.trans h1.symm))
  · have h1 := (path_hop_getD hch hj).sameVertex
    apply hk1
    have h2 := hI.no_multi _ (path_rev_mem_darts hkd) _ (path_getD_mem_darts hdarts hi) hsv
      (by rw [st.map.rev_rev]; exact hsv1.symm.trans h1.symm)
    rw [← h2, st.map.rev_rev]

end Index

/-- The dart after the first of `a :: (F ++ [z])` at the position `r + 1` is the dart of `F` at the
position `r`. -/
private theorem path_getD_inner {a z : ℕ} {F : List ℕ} {r : ℕ} (hr : r < F.length) :
    (a :: (F ++ [z])).getD (r + 1) 0 = F[r] := by
  rw [List.getD_cons_succ, path_getD_eq (by simp; omega), List.getElem_append_left hr]

/-! ### Algorithm 2 and Lemma 1 -/

/-- **Algorithm 2 and Lemma 1** under the invariant: the facts on the path for the split `s`. -/
theorem pathFacts (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) {seg : ℕ → List ℕ}
    (hseg : OuterFace σ T st seg) : PathFacts σ T st s seg := by
  obtain ⟨hp, hpq, hqn, hs, haway⟩ := path_setup h3 hS
  set p := firstPos σ s
  set q := lastPos σ s
  set F := (List.range' p (q - p)).flatMap seg with hF
  set L := leafAt σ st p :: (F ++ [st.map.rev (leafAt σ st q)]) with hL
  have hch : L.IsChain (PathHop σ st p q) := path_chain h3 hI hseg hpq hqn
  have hcol : (L.map st.color).Nodup := path_color_nodup h3 hI hS hseg hp hpq hqn hs
  have hdarts : ∀ k ∈ L, k ∈ st.map.darts := by
    intro k hk
    rw [hL, List.mem_cons, List.mem_append, List.mem_singleton] at hk
    rcases hk with rfl | hk | rfl
    · rw [path_leafAt_eq (by omega)]
      exact hI.leaf_mem _
    · exact path_inner_mem_darts hI hseg hqn hk
    · rw [path_leafAt_eq hqn]
      exact path_rev_mem_darts (hI.leaf_mem _)
  have hlen : L.length = F.length + 2 := by simp [hL]
  have hnodup : L.Nodup := List.Nodup.of_map _ hcol
  -- the walk of Algorithm 2 lists the darts of `L`
  have hiter : ∀ i (hi : i < L.length), (pathNext st.map (pathSkip σ st q))^[i] (leafAt σ st p) = L[i] := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact (List.isChain_iff_getElem.1 hch i hi).next hqn
  have hlast : L[L.length - 1]'(by omega) = st.map.rev (leafAt σ st q) := by
    simp [hL]
  have hlenle : L.length ≤ st.next := by
    rw [← List.toFinset_card_of_nodup hnodup, ← Finset.card_range st.next]
    exact Finset.card_le_card fun k hk =>
      Finset.mem_range.2 (hI.lt_next k (hdarts k (List.mem_toFinset.1 hk)))
  have hpath : pathDarts σ st s = L := by
    have hw := walkDarts_eq (M := st.map) (skip := pathSkip σ st q) (target := st.map.rev (leafAt σ st q))
      (fuel := st.next) (m := L.length - 1) (d := leafAt σ st p) (pathNext st.map (pathSkip σ st q))
      (fun _ => rfl) (by omega) (by rw [hiter _ (by omega), hlast]) fun i hi h => by
        rw [hiter i (by omega), ← hlast] at h
        have := (List.Nodup.getElem_inj_iff hnodup).1 h
        omega
    refine hw.trans (List.ext_getElem (by simp; omega) fun i h1 h2 => ?_)
    rw [List.getElem_map, List.getElem_range, hiter i h2]
  -- the inner darts of the path
  have hinner : ∀ j, 0 < j → j + 1 < L.length → ∃ r, ∃ hr : r < F.length, L.getD j 0 = F[r] := by
    intro j hj0 hj
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    exact ⟨r, by omega, path_getD_inner (by omega)⟩
  refine ⟨⟨hp, hpq, hqn⟩, fun x => by rw [haway, path_mem_ivl], hpath, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpath, hlen, path_inner_length hI hS hseg hp hpq.le hqn hs]
    omega
  · rw [hpath]
    exact hcol
  · rw [hpath]
    intro j c hj0 hj hc
    obtain ⟨r, hr, hjr⟩ := hinner j hj0 hj
    obtain ⟨c', hc', hcT, hnc⟩ := path_inner_color hI hS hseg hp hpq.le hqn hs (List.getElem_mem hr)
    rw [hjr, hc', Option.some.injEq] at hc
    exact hc ▸ ⟨hcT, hnc⟩
  · rw [hpath]
    intro c hcT hnc
    obtain ⟨k, hk, hkc⟩ := List.mem_map.1 (path_inner_mem hI hS hseg hp hpq.le hqn hs hcT hnc)
    rw [← hF] at hk
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hk
    exact ⟨r + 1, by omega, by omega, by rw [path_getD_inner hr]; exact hkc⟩
  · rw [hpath]
    refine ⟨by omega, hdarts, fun k hk => ?_, fun j hj => (path_hop_getD hch hj).sameVertex, fun j hj h => ?_,
      fun i j _ hij hj => path_distinct hI hch hcol hdarts hij hj⟩
    · by_contra h
      exact absurd (hI.lt_next k h) (not_lt.2 hk)
    · apply path_color_ne hcol (i := j) (j := j + 1) (by omega) hj (by omega)
      rw [← h, hI.color_rev _ (path_getD_mem_darts hdarts (by omega))]
  · rw [hpath]
    intro j hj k hk
    exact (path_hop_getD hch hj).between hk
  · rw [hpath]
    intro i hpi
    induction i with
    | zero => omega
    | succ i ih =>
      intro hiq
      obtain ⟨-, hface⟩ := path_piece_chain hseg (i := i) (by omega)
      rw [Nat.mod_eq_of_lt (show i + 1 < Fintype.card X by omega)] at hface
      have hskip : st.map.rev (leafAt σ st (i + 1)) ∈ pathSkip σ st q :=
        path_rev_leafAt_mem_skip (by omega) (by omega)
      by_cases hcase : seg i = [] ∧ p < i
      · obtain ⟨j, hj, hmem⟩ := ih (by omega) (by omega)
        have hl : (leafAt σ st i :: seg i).getLast (List.cons_ne_nil _ _) = leafAt σ st i := by simp [hcase.1]
        have hrot : st.map.rot (st.map.rev (leafAt σ st i)) = st.map.rev (leafAt σ st (i + 1)) := by
          rw [← hl]
          exact hface
        refine ⟨j, hj, hrot ▸ path_apply_mem_between_of_mem hmem fun h => (path_hop_getD hch hj).1 ?_⟩
        rw [← h, hrot]
        exact hskip
      · have hex : ∃ j, j + 1 < L.length ∧
            L.getD j 0 = (leafAt σ st i :: seg i).getLast (List.cons_ne_nil _ _) := by
          by_cases hsi : seg i = []
          · have hip : ¬ p < i := fun h => hcase ⟨hsi, h⟩
            obtain rfl : i = p := by omega
            exact ⟨0, by omega, by simp [hsi, hL]⟩
          · have hmem : (seg i).getLast hsi ∈ F :=
              List.mem_flatMap.2 ⟨i, List.mem_range'_1.2 ⟨by omega, by omega⟩, List.getLast_mem hsi⟩
            obtain ⟨r, hr, hre⟩ := List.getElem_of_mem hmem
            exact ⟨r + 1, by omega, by rw [path_getD_inner hr, hre, List.getLast_cons hsi]⟩
        obtain ⟨j, hj, hja⟩ := hex
        obtain ⟨hb, K, hK, hKb, -⟩ := path_hop_getD hch hj
        refine ⟨j, hj, ?_⟩
        have hrot : st.map.rot (st.map.rev (L.getD j 0)) = st.map.rev (leafAt σ st (i + 1)) := by
          rw [hja]
          exact hface
        rw [← hrot]
        exact path_apply_mem_between hK hKb fun h => hb (by rw [← h, hrot]; exact hskip)
  · rw [hpath]
    intro j hj k hk i _ hi
    exact path_chord hI hch hcol hdarts hj hk hi

end External.DressHuson2004.CNA
