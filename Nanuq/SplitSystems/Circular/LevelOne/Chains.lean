module

public import Nanuq.External.Gambette2012.Theorem2
public import Allman2023.Networks.BlobDefinitions

/-!
# The chains of a multigraph through its vertices of degree two

`Allman2023.suppressDegreeTwo` joins two vertices of degree other than two when a walk through vertices of degree two
joins them. This module follows such a walk without turning back, as a sequence of darts (an arc with a direction of
travel): at a vertex of degree two, the next dart is the other dart leaving it (`nxt`). From a vertex of degree other
than two, the sequence reaches a vertex of degree other than two (`exists_end`), its end (`chainEnd`), and the
neighbours of a vertex in the suppressed graph are the ends of its darts (`chainLink_cases`). The sequence read
backwards is the sequence of the reversed last dart (`it_rv_last`), and it has no arc twice (`fst_it_ne`).

Helper declarations of `Nanuq/SplitSystems/Circular/LevelOne.lean`, in the namespace `Nanuq.LO`.
-/

@[expose] public noncomputable section

open Phylogenetics
open Allman2023 (nodeDegree suppressDegreeTwo ChainLink)
open scoped Classical

namespace Nanuq.LO

variable {W F : Type*} (G : DirectedMultigraph W F)

/-- The vertex that a dart leaves: the source of its arc, or its target for a dart against the arc. -/
def tl (d : F × Bool) : W := if d.2 then G.source d.1 else G.target d.1

/-- The vertex that a dart enters. -/
def hd (d : F × Bool) : W := if d.2 then G.target d.1 else G.source d.1

/-- The reversed dart. -/
def rv (d : F × Bool) : F × Bool := (d.1, !d.2)

/-- The next dart at the vertex that a dart enters, when it has degree two: the other dart leaving it. -/
def nxt (d : F × Bool) : F × Bool :=
  if h : ∃ d', tl G d' = hd G d ∧ d' ≠ rv d ∧ nodeDegree G (hd G d) = 2 then Classical.choose h else d

variable {G}

@[simp] theorem tl_rv (d : F × Bool) : tl G (rv d) = hd G d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

@[simp] theorem hd_rv (d : F × Bool) : hd G (rv d) = tl G d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

@[simp] theorem rv_rv (d : F × Bool) : rv (rv d) = d := by
  obtain ⟨e, b⟩ := d
  simp [rv]

@[simp] theorem fst_rv (d : F × Bool) : (rv d).1 = d.1 := rfl

theorem rv_ne (d : F × Bool) : rv d ≠ d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [rv]

/-- Two darts on one arc are equal or reversed. -/
theorem eq_or_eq_rv {d d' : F × Bool} (h : d'.1 = d.1) : d' = d ∨ d' = rv d := by
  obtain ⟨e, b⟩ := d
  obtain ⟨e', b'⟩ := d'
  simp only at h
  subst h
  cases b <;> cases b' <;> simp [rv]

/-- A dart joins the vertices that it leaves and enters. -/
theorem adjOn_dart (d : F × Bool) : G.AdjOn Set.univ (tl G d) (hd G d) := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact ⟨e, Set.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, Set.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩

/-- An arc joining two vertices is the arc of a dart from one to the other. -/
theorem exists_dart {S : Set F} {a b : W} (h : G.AdjOn S a b) : ∃ d, d.1 ∈ S ∧ tl G d = a ∧ hd G d = b := by
  obtain ⟨e, he, (⟨hs, ht⟩ | ⟨hs, ht⟩)⟩ := h
  · exact ⟨(e, true), he, hs, ht⟩
  · exact ⟨(e, false), he, ht, hs⟩

/-- The arcs at a vertex are those of the darts leaving it. -/
theorem at_iff_tl {e : F} {w : W} : (G.source e = w ∨ G.target e = w) ↔ tl G (e, true) = w ∨ tl G (e, false) = w :=
  Iff.rfl

/-- The dart of an arc that leaves one of its ends. -/
theorem exists_dart_of_at {e : F} {w : W} (h : G.source e = w ∨ G.target e = w) : ∃ d, d.1 = e ∧ tl G d = w := by
  rcases h with h | h
  · exact ⟨(e, true), rfl, h⟩
  · exact ⟨(e, false), rfl, h⟩

/-- The vertex that a dart leaves is an end of its arc. -/
theorem tl_at (d : F × Bool) : G.source d.1 = tl G d ∨ G.target d.1 = tl G d := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The vertex that a dart enters is an end of its arc. -/
theorem hd_at (d : F × Bool) : G.source d.1 = hd G d ∨ G.target d.1 = hd G d := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A dart crossing no side of a set stays on its side. -/
theorem tl_mem_iff_of_not_crosses {S : Set W} {d : F × Bool} (h : ¬ G.Crosses d.1 S) : tl G d ∈ S ↔ hd G d ∈ S := by
  obtain ⟨e, b⟩ := d
  unfold DirectedMultigraph.Crosses at h
  cases b <;> simp only [tl, hd] <;> tauto

/-- A dart leaving a set and entering its complement crosses it. -/
theorem crosses_of_dart {S : Set W} {d : F × Bool} (h : ¬ (tl G d ∈ S ↔ hd G d ∈ S)) : G.Crosses d.1 S := by
  by_contra hc
  exact h (tl_mem_iff_of_not_crosses hc)

/-- **The darts leaving a vertex are as many as its degree.** -/
theorem ncard_tl_eq [Finite F] (x : W) : {d : F × Bool | tl G d = x}.ncard = nodeDegree G x := by
  have hset : {d : F × Bool | tl G d = x} =
      (fun e => (e, false)) '' {e | G.target e = x} ∪ (fun e => (e, true)) '' {e | G.source e = x} := by
    ext ⟨e, b⟩
    cases b <;> simp [tl]
  have hinj : ∀ b : Bool, Function.Injective fun e : F => (e, b) := fun b e e' h => (Prod.mk.inj h).1
  rw [hset, Set.ncard_union_eq, Set.ncard_image_of_injective _ (hinj false),
    Set.ncard_image_of_injective _ (hinj true)]
  · rfl
  · rw [Set.disjoint_left]
    rintro _ ⟨e, -, rfl⟩ ⟨e', -, he⟩
    simp at he

/-! ### The next dart -/

section Next

variable [Finite F]

/-- At a vertex of degree two, a dart entering it has another dart leaving it. -/
theorem exists_other {d : F × Bool} (h2 : nodeDegree G (hd G d) = 2) : ∃ d', tl G d' = hd G d ∧ d' ≠ rv d := by
  have hc := ncard_tl_eq (G := G) (hd G d)
  rw [h2] at hc
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.1 hc
  have hmem : rv d ∈ {d' : F × Bool | tl G d' = hd G d} := tl_rv d
  rw [hset] at hmem
  rcases hmem with hm | hm
  · refine ⟨b, ?_, fun h => hab (hm.symm.trans h.symm)⟩
    have : b ∈ {d' : F × Bool | tl G d' = hd G d} := by rw [hset]; exact Or.inr rfl
    exact this
  · refine ⟨a, ?_, fun h => hab (h.trans (Set.mem_singleton_iff.1 hm))⟩
    have : a ∈ {d' : F × Bool | tl G d' = hd G d} := by rw [hset]; exact Or.inl rfl
    exact this

theorem nxt_spec {d : F × Bool} (h2 : nodeDegree G (hd G d) = 2) :
    tl G (nxt G d) = hd G d ∧ nxt G d ≠ rv d := by
  obtain ⟨d', h₁, h₂⟩ := exists_other h2
  have h : ∃ d', tl G d' = hd G d ∧ d' ≠ rv d ∧ nodeDegree G (hd G d) = 2 := ⟨d', h₁, h₂, h2⟩
  have := Classical.choose_spec h
  unfold nxt
  rw [dite_eq_left h]
  exact ⟨this.1, this.2.1⟩

/-- **The darts leaving a vertex of degree two**, entered by `d`: the reverse of `d`, and the next dart. -/
theorem eq_rv_or_eq_nxt {d d' : F × Bool} (h2 : nodeDegree G (hd G d) = 2) (h : tl G d' = hd G d) :
    d' = rv d ∨ d' = nxt G d := by
  by_contra hc
  push Not at hc
  obtain ⟨hn₁, hn₂⟩ := nxt_spec h2
  have hsub : ({rv d, nxt G d, d'} : Set (F × Bool)) ⊆ {d'' | tl G d'' = hd G d} := by
    rintro x (rfl | rfl | rfl)
    · exact tl_rv d
    · exact hn₁
    · exact h
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [ncard_tl_eq, h2, Set.ncard_insert_of_notMem (by simp [hn₂.symm, hc.1.symm]),
    Set.ncard_pair (fun h' => hc.2 h'.symm)] at hle
  omega

/-- The reversed next dart is followed by the reversed dart. -/
theorem nxt_rv_nxt {d : F × Bool} (h2 : nodeDegree G (hd G d) = 2) : nxt G (rv (nxt G d)) = rv d := by
  obtain ⟨hn₁, hn₂⟩ := nxt_spec h2
  have h2' : nodeDegree G (hd G (rv (nxt G d))) = 2 := by rw [hd_rv, hn₁, h2]
  rcases eq_rv_or_eq_nxt (d' := rv d) h2' (by rw [tl_rv, hd_rv, hn₁]) with h | h
  · rw [rv_rv] at h
    exact absurd h.symm hn₂
  · exact h.symm

/-- **The next dart determines the dart.** -/
theorem nxt_inj {d d' : F × Bool} (h2 : nodeDegree G (hd G d) = 2) (h2' : nodeDegree G (hd G d') = 2)
    (h : nxt G d = nxt G d') : d = d' := by
  have e₁ := nxt_rv_nxt h2
  have e₂ := nxt_rv_nxt h2'
  rw [h, e₂] at e₁
  rw [← rv_rv d, ← rv_rv d', e₁]

end Next

/-! ### The chain of a dart -/

variable (G) in
/-- The darts of the chain of `d`: `d`, then the next dart at each vertex of degree two. -/
def it (d : F × Bool) : ℕ → F × Bool
  | 0 => d
  | n + 1 => nxt G (it d n)

variable (G) in
/-- The number of darts of the chain of `d` before its last. -/
def len (d : F × Bool) : ℕ :=
  if h : ∃ n, nodeDegree G (hd G (it G d n)) ≠ 2 then Nat.find h else 0

variable (G) in
/-- The end of the chain of `d`: the first vertex of degree other than two that it enters. -/
def chainEnd (d : F × Bool) : W := hd G (it G d (len G d))

variable (G) in
/-- The last dart of the chain of `d`. -/
def last (d : F × Bool) : F × Bool := it G d (len G d)

@[simp] theorem it_zero (d : F × Bool) : it G d 0 = d := rfl

theorem it_succ (d : F × Bool) (n : ℕ) : it G d (n + 1) = nxt G (it G d n) := rfl

section Chain

variable [Finite F]

theorem tl_it_succ {d : F × Bool} {i : ℕ} (h2 : nodeDegree G (hd G (it G d i)) = 2) :
    tl G (it G d (i + 1)) = hd G (it G d i) :=
  (nxt_spec h2).1

/-- **Cancelling the next dart**: two chains with a common dart after vertices of degree two had a common dart
before. -/
theorem it_cancel {d d' : F × Bool} : ∀ k i j, it G d (i + k) = it G d' (j + k) →
    (∀ m < i + k, nodeDegree G (hd G (it G d m)) = 2) → (∀ m < j + k, nodeDegree G (hd G (it G d' m)) = 2) →
    it G d i = it G d' j := by
  intro k
  induction k with
  | zero => exact fun i j h _ _ => h
  | succ k ih =>
    intro i j h h₁ h₂
    refine ih i j (nxt_inj (h₁ (i + k) (by omega)) (h₂ (j + k) (by omega)) h) (fun m hm => h₁ m (by omega))
      (fun m hm => h₂ m (by omega))

/-- A chain starting from a vertex of degree other than two never comes back to its first dart. -/
theorem it_ne_self {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {c : ℕ}
    (h₂ : ∀ m ≤ c, nodeDegree G (hd G (it G d m)) = 2) : it G d (c + 1) ≠ d := by
  intro he
  apply h
  rw [← congrArg (tl G) he, tl_it_succ (h₂ c le_rfl)]
  exact h₂ c le_rfl

/-- **The chain from a vertex of degree other than two reaches a vertex of degree other than two.** The darts of a
chain through vertices of degree two only would be distinct, by `it_cancel`, and there are finitely many. -/
theorem exists_end {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) :
    ∃ n, nodeDegree G (hd G (it G d n)) ≠ 2 := by
  by_contra hall
  push Not at hall
  have hinj : Function.Injective (it G d) := by
    have key : ∀ i j, i ≤ j → it G d i = it G d j → i = j := by
      intro i j hij he
      have h0 := it_cancel i 0 (j - i) (by rw [Nat.zero_add, Nat.sub_add_cancel hij]; exact he)
        (fun m _ => hall m) (fun m _ => hall m)
      rw [it_zero] at h0
      rcases Nat.eq_zero_or_eq_succ_pred (j - i) with hz | hs
      · omega
      · exact absurd h0.symm (by rw [hs]; exact it_ne_self h fun m _ => hall m)
    intro i j he
    rcases le_total i j with hij | hij
    · exact key i j hij he
    · exact (key j i hij he.symm).symm
  exact not_injective_infinite_finite _ hinj

theorem len_spec {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) :
    nodeDegree G (hd G (it G d (len G d))) ≠ 2 := by
  have he := exists_end h
  unfold len
  rw [dite_eq_left he]
  exact Nat.find_spec he

theorem lt_len {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {i : ℕ} (hi : i < len G d) :
    nodeDegree G (hd G (it G d i)) = 2 := by
  have he := exists_end h
  unfold len at hi
  rw [dite_eq_left he] at hi
  by_contra hc
  exact Nat.find_min he hi hc

theorem len_le {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {m : ℕ}
    (hm : nodeDegree G (hd G (it G d m)) ≠ 2) : len G d ≤ m := by
  by_contra hc
  exact hm (lt_len h (by omega))

theorem chainEnd_ne_two {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) : nodeDegree G (chainEnd G d) ≠ 2 :=
  len_spec h

/-- **Two chains from vertices of degree other than two with a common dart are the same chain**, the dart at the same
place. -/
theorem it_eq_it {d d' : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) (h' : nodeDegree G (tl G d') ≠ 2) {i j : ℕ}
    (hi : i ≤ len G d) (hj : j ≤ len G d') (he : it G d i = it G d' j) : i = j ∧ d = d' := by
  have key : ∀ {d d' : F × Bool}, nodeDegree G (tl G d) ≠ 2 → nodeDegree G (tl G d') ≠ 2 → ∀ {i j : ℕ},
      i ≤ len G d → j ≤ len G d' → i ≤ j → it G d i = it G d' j → i = j ∧ d = d' := by
    intro d d' h h' i j hi hj hij he
    have h0 := it_cancel i 0 (j - i) (by rw [Nat.zero_add, Nat.sub_add_cancel hij]; exact he)
      (fun m hm => lt_len h (by omega)) (fun m hm => lt_len h' (by omega))
    rw [it_zero] at h0
    rcases Nat.eq_zero_or_eq_succ_pred (j - i) with hz | hs
    · rw [hz] at h0
      exact ⟨by omega, h0⟩
    · exfalso
      apply h
      rw [h0, hs, Nat.succ_eq_add_one, tl_it_succ (lt_len h' (by omega))]
      exact lt_len h' (by omega)
  rcases le_total i j with hij | hij
  · exact key h h' hi hj hij he
  · obtain ⟨h₁, h₂⟩ := key h' h hj hi hij he.symm
    exact ⟨h₁.symm, h₂.symm⟩

/-- **A dart leaving a vertex of degree other than two links it to the end of its chain** in the suppressed
graph. -/
theorem chainLink_chainEnd {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) :
    ChainLink G (tl G d) (chainEnd G d) := by
  have key : ∀ n ≤ len G d, Relation.ReflTransGen (fun a b => G.AdjOn Set.univ a b ∧ nodeDegree G b = 2)
      (tl G d) (tl G (it G d n)) := by
    intro n
    induction n with
    | zero => exact fun _ => .refl
    | succ n ih =>
      intro hn
      have h2 := lt_len h (show n < len G d by omega)
      rw [tl_it_succ h2]
      exact (ih (by omega)).tail ⟨adjOn_dart _, h2⟩
  exact ⟨_, key _ le_rfl, adjOn_dart _⟩

/-- **The neighbours of a vertex in the suppressed graph are the ends of the chains of its darts.** -/
theorem chainLink_cases {u v : W} (hu : nodeDegree G u ≠ 2) (hv : nodeDegree G v ≠ 2) (hl : ChainLink G u v) :
    v = u ∨ ∃ d, tl G d = u ∧ chainEnd G d = v := by
  obtain ⟨x, hx, hxv⟩ := hl
  -- the vertices reached through vertices of degree two are on the chain of a dart leaving `u`
  have inv : ∀ y, Relation.ReflTransGen (fun a b => G.AdjOn Set.univ a b ∧ nodeDegree G b = 2) u y →
      y = u ∨ ∃ d, tl G d = u ∧ ∃ i < len G d, y = hd G (it G d i) := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | @tail y y' _ hyy' ih =>
      obtain ⟨hadj, hy'2⟩ := hyy'
      obtain ⟨d', -, hd't, hd'h⟩ := exists_dart hadj
      right
      rcases ih with rfl | ⟨d, hdu, i, hi, rfl⟩
      · have hu' : nodeDegree G (tl G d') ≠ 2 := hd't ▸ hu
        refine ⟨d', hd't, 0, ?_, hd'h.symm⟩
        by_contra h0
        have := len_spec hu'
        rw [show len G d' = 0 by omega, it_zero, hd'h] at this
        exact this hy'2
      · have hu' : nodeDegree G (tl G d) ≠ 2 := hdu ▸ hu
        have h2 := lt_len hu' hi
        rcases eq_rv_or_eq_nxt h2 hd't with rfl | rfl
        · rw [hd_rv] at hd'h
          rcases Nat.eq_zero_or_eq_succ_pred i with hz | hs
          · rw [hz, it_zero, hdu] at hd'h
            exact absurd (hd'h ▸ hy'2) hu
          · rw [hs, tl_it_succ (lt_len hu' (by omega))] at hd'h
            exact ⟨d, hdu, i.pred, by omega, hd'h.symm⟩
        · refine ⟨d, hdu, i + 1, ?_, hd'h.symm⟩
          by_contra hc
          have := len_spec hu'
          rw [show len G d = i + 1 by omega, it_succ, hd'h] at this
          exact this hy'2
  obtain ⟨d', -, hd't, hd'h⟩ := exists_dart hxv
  rcases inv x hx with rfl | ⟨d, hdu, i, hi, rfl⟩
  · right
    refine ⟨d', hd't, ?_⟩
    have hu' : nodeDegree G (tl G d') ≠ 2 := hd't ▸ hu
    have := len_le hu' (m := 0) (by rw [it_zero, hd'h]; exact hv)
    unfold chainEnd
    rw [show len G d' = 0 by omega, it_zero, hd'h]
  · have hu' : nodeDegree G (tl G d) ≠ 2 := hdu ▸ hu
    have h2 := lt_len hu' hi
    rcases eq_rv_or_eq_nxt h2 hd't with rfl | rfl
    · rw [hd_rv] at hd'h
      rcases Nat.eq_zero_or_eq_succ_pred i with hz | hs
      · rw [hz, it_zero, hdu] at hd'h
        exact Or.inl hd'h.symm
      · rw [hs, tl_it_succ (lt_len hu' (by omega))] at hd'h
        exact absurd (hd'h ▸ lt_len hu' (show i.pred < len G d by omega)) hv
    · right
      refine ⟨d, hdu, ?_⟩
      have := len_le hu' (m := i + 1) (by rw [it_succ, hd'h]; exact hv)
      unfold chainEnd
      rw [show len G d = i + 1 by omega, it_succ, hd'h]

/-! ### The chain read backwards -/

/-- **The chain of the reversed last dart is the chain read backwards.** -/
theorem it_rv_last {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {k : ℕ} (hk : k ≤ len G d) :
    it G (rv (last G d)) k = rv (it G d (len G d - k)) := by
  induction k with
  | zero => simp [last]
  | succ k ih =>
    rw [it_succ, ih (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, len G d - k = m + 1 := ⟨len G d - k - 1, by omega⟩
    rw [hm, it_succ, nxt_rv_nxt (lt_len h (by omega)), show len G d - (k + 1) = m by omega]

omit [Finite F] in
theorem tl_rv_last (d : F × Bool) : tl G (rv (last G d)) = chainEnd G d := tl_rv _

theorem len_rv_last {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) : len G (rv (last G d)) = len G d := by
  have h' : nodeDegree G (tl G (rv (last G d))) ≠ 2 := by rw [tl_rv_last]; exact chainEnd_ne_two h
  refine le_antisymm (len_le h' ?_) ?_
  · rw [it_rv_last h le_rfl, Nat.sub_self, it_zero, hd_rv]
    exact h
  · by_contra hc
    apply len_spec h'
    rw [it_rv_last h (by omega), hd_rv]
    obtain ⟨m, hm⟩ : ∃ m, len G d - len G (rv (last G d)) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    rw [hm, tl_it_succ (lt_len h (by omega))]
    exact lt_len h (by omega)

theorem chainEnd_rv_last {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) : chainEnd G (rv (last G d)) = tl G d := by
  unfold chainEnd
  rw [len_rv_last h, it_rv_last h le_rfl, Nat.sub_self, it_zero, hd_rv]

/-- **A chain has no dart and its reverse**: else it would read the same backwards, and turn back in its middle. -/
theorem it_ne_rv_it {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {i j : ℕ} (hi : i ≤ len G d)
    (hj : j ≤ len G d) : it G d i ≠ rv (it G d j) := by
  intro he
  have h' : nodeDegree G (tl G (rv (last G d))) ≠ 2 := by rw [tl_rv_last]; exact chainEnd_ne_two h
  have e₁ : rv (it G d j) = it G (rv (last G d)) (len G d - j) := by
    rw [it_rv_last h (by omega), show len G d - (len G d - j) = j by omega]
  rw [e₁] at he
  obtain ⟨-, hd⟩ := it_eq_it h h' hi (by rw [len_rv_last h]; omega) he
  -- the chain reads the same backwards
  have hpal : ∀ k ≤ len G d, it G d k = rv (it G d (len G d - k)) := fun k hk => by
    rw [← it_rv_last h hk, ← hd]
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (len G d)
  · have := hpal m (by omega)
    rw [show len G d - m = m by omega] at this
    exact rv_ne _ this.symm
  · have := hpal (m + 1) (by omega)
    rw [show len G d - (m + 1) = m by omega, it_succ] at this
    exact (nxt_spec (lt_len h (by omega))).2 this

/-- **A chain has no arc twice.** -/
theorem fst_it_ne {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {i j : ℕ} (hi : i ≤ len G d)
    (hj : j ≤ len G d) (hij : i ≠ j) : (it G d i).1 ≠ (it G d j).1 := by
  intro he
  rcases eq_or_eq_rv he with he | he
  · exact hij (it_eq_it h h hi hj he).1
  · exact it_ne_rv_it h hi hj he

/-- The darts leaving a vertex of degree two of a chain: the reversed dart entering it, and the next dart. -/
theorem eq_of_tl_eq_hd_it {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {i : ℕ} (hi : i < len G d)
    {d' : F × Bool} (hd' : tl G d' = hd G (it G d i)) : d' = rv (it G d i) ∨ d' = it G d (i + 1) :=
  eq_rv_or_eq_nxt (lt_len h hi) hd'

/-- The vertex before a dart of a chain: the first vertex, or a vertex of degree two of the chain. -/
theorem tl_it_cases {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {i : ℕ} (hi : i ≤ len G d) :
    tl G (it G d i) = tl G d ∨ ∃ j < i, tl G (it G d i) = hd G (it G d j) := by
  cases i with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr ⟨j, by omega, tl_it_succ (lt_len h (by omega))⟩

/-! ### Sides of bridges -/

/-- **The chain of a bridge stays on the side of the bridge that it enters.** -/
theorem hd_it_mem {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {S : Set W}
    (hS : ∀ f, G.Crosses f S ↔ f = d.1) (hdS : hd G d ∈ S) {i : ℕ} (hi : i ≤ len G d) : hd G (it G d i) ∈ S := by
  induction i with
  | zero => exact hdS
  | succ i ih =>
    have hne : (it G d (i + 1)).1 ≠ d.1 := fst_it_ne h hi (Nat.zero_le _) (by omega)
    have hnc : ¬ G.Crosses (it G d (i + 1)).1 S := fun hc => hne ((hS _).1 hc)
    rw [← tl_mem_iff_of_not_crosses hnc, tl_it_succ (lt_len h (by omega))]
    exact ih (by omega)

/-- A chain between the two sides of a set has a dart crossing it. -/
theorem exists_crosses {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {S : Set W}
    (hx : ¬ (tl G d ∈ S ↔ chainEnd G d ∈ S)) : ∃ i ≤ len G d, G.Crosses (it G d i).1 S ∧
      ¬ (tl G (it G d i) ∈ S ↔ hd G (it G d i) ∈ S) := by
  by_contra hall
  push Not at hall
  have key : ∀ i ≤ len G d, (tl G d ∈ S ↔ hd G (it G d i) ∈ S) := by
    intro i
    induction i with
    | zero =>
      intro _
      by_contra hc
      exact hc (hall 0 (Nat.zero_le _) (crosses_of_dart hc))
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ?_
      rw [← tl_it_succ (lt_len h (by omega))]
      by_contra hc
      exact hc (hall (i + 1) hi (crosses_of_dart hc))
  exact hx (key _ le_rfl)

/-- **A chain crossing the side of a bridge `d` is the chain of `d`, or the chain of `d` read backwards.** -/
theorem bridge_cases {d d₀ : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) (h₀ : nodeDegree G (tl G d₀) ≠ 2)
    {S : Set W} (hS : ∀ f, G.Crosses f S ↔ f = d.1) (hx : ¬ (tl G d₀ ∈ S ↔ chainEnd G d₀ ∈ S)) :
    d₀ = d ∨ (chainEnd G d₀ = tl G d ∧ chainEnd G d = tl G d₀) := by
  obtain ⟨i, hi, hc, -⟩ := exists_crosses h₀ hx
  rcases eq_or_eq_rv ((hS _).1 hc) with he | he
  · left
    rcases tl_it_cases h₀ hi with ht | ⟨j, hj, ht⟩
    · rcases Nat.eq_zero_or_eq_succ_pred i with hz | hs
      · rw [hz, it_zero] at he
        exact he
      · exfalso
        apply h
        rw [← he, hs, Nat.succ_eq_add_one, tl_it_succ (lt_len h₀ (by omega))]
        exact lt_len h₀ (by omega)
    · exfalso
      apply h
      rw [← he, ht]
      exact lt_len h₀ (by omega)
  · right
    have hL : len G d₀ = i := by
      refine le_antisymm (len_le h₀ ?_) hi
      rw [he, hd_rv]
      exact h
    have hl : last G d₀ = rv d := by rw [last, hL, he]
    refine ⟨?_, ?_⟩
    · rw [chainEnd, hL, he, hd_rv]
    · rw [← chainEnd_rv_last h₀, hl, rv_rv]

end Chain

/-! ### Chains of a graph whose blobs are cycles -/

variable (G) in
/-- The arcs at a vertex that are not bridges. -/
def nbAt (w : W) : Set F := {e | ¬ G.underlying.IsBridge e ∧ (G.source e = w ∨ G.target e = w)}

theorem tl_ne_hd (hloop : ∀ e, G.source e ≠ G.target e) (d : F × Bool) : tl G d ≠ hd G d := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact (hloop e).symm
  · exact hloop e

theorem mem_nbAt_tl {d : F × Bool} (hb : ¬ G.underlying.IsBridge d.1) : d.1 ∈ nbAt G (tl G d) := ⟨hb, tl_at d⟩

theorem mem_nbAt_hd {d : F × Bool} (hb : ¬ G.underlying.IsBridge d.1) : d.1 ∈ nbAt G (hd G d) := ⟨hb, hd_at d⟩

/-- A dart crosses a set exactly when it leaves one side of it for the other. -/
theorem crosses_iff_dart {S : Set W} {d : F × Bool} : G.Crosses d.1 S ↔ ¬ (tl G d ∈ S ↔ hd G d ∈ S) := by
  obtain ⟨e, b⟩ := d
  unfold DirectedMultigraph.Crosses
  cases b <;> simp only [tl, hd] <;> tauto

/-- A set crossed by a bridge only, oriented so that the dart enters it. -/
theorem exists_side {d : F × Bool} (hb : G.underlying.IsBridge d.1) :
    ∃ S : Set W, (∀ f, G.Crosses f S ↔ f = d.1) ∧ hd G d ∈ S ∧ tl G d ∉ S := by
  obtain ⟨S, hS⟩ := (G.isBridge_iff d.1).1 hb
  have hc := crosses_iff_dart.1 ((hS d.1).2 rfl)
  by_cases hdS : hd G d ∈ S
  · exact ⟨S, hS, hdS, fun htS => hc (iff_of_true htS hdS)⟩
  · refine ⟨Sᶜ, fun f => ?_, hdS, fun htS => hc (iff_of_false htS hdS)⟩
    rw [← hS f]
    unfold DirectedMultigraph.Crosses
    simp only [Set.mem_compl_iff]
    tauto

section Cactus

variable [Finite F] (hloop : ∀ e, G.source e ≠ G.target e)
  (hnb : ∀ w, (nbAt G w).ncard ≤ 2 ∧ (nbAt G w).ncard ≠ 1)

include hnb in
/-- A vertex with an arc that is not a bridge has exactly two. -/
theorem mem_nbAt_cases {w : W} {a b e : F} (hab : a ≠ b) (ha : a ∈ nbAt G w) (hb : b ∈ nbAt G w)
    (he : e ∈ nbAt G w) : e = a ∨ e = b := by
  by_contra hc
  push Not at hc
  have hsub : ({a, b, e} : Set F) ⊆ nbAt G w := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (by simp [hab, hc.1.symm]), Set.ncard_pair (fun h => hc.2 h.symm)] at this
  have := (hnb w).1
  omega

include hnb in
theorem exists_ne_mem_nbAt {w : W} {e : F} (he : e ∈ nbAt G w) : ∃ e' ∈ nbAt G w, e' ≠ e := by
  have h0 : (nbAt G w).ncard ≠ 0 := by
    rw [Ne, Set.ncard_eq_zero (Set.toFinite _)]
    exact Set.ne_empty_iff_nonempty.2 ⟨e, he⟩
  have h2 : (nbAt G w).ncard = 2 := by have := hnb w; omega
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.1 h2
  rw [hset] at he ⊢
  rcases he with rfl | he
  · exact ⟨b, Or.inr rfl, hab.symm⟩
  · rw [Set.mem_singleton_iff] at he
    exact ⟨a, Or.inl rfl, he ▸ hab⟩

include hnb in
/-- **At a vertex of degree two, the next arc is a bridge exactly when the arc is.** -/
theorem not_isBridge_nxt_iff {d : F × Bool} (h2 : nodeDegree G (hd G d) = 2) :
    ¬ G.underlying.IsBridge (nxt G d).1 ↔ ¬ G.underlying.IsBridge d.1 := by
  have hdt := (nxt_spec h2).1
  constructor
  · intro hn
    have hm : (nxt G d).1 ∈ nbAt G (hd G d) := hdt ▸ mem_nbAt_tl hn
    obtain ⟨e', he', hne⟩ := exists_ne_mem_nbAt hnb hm
    obtain ⟨d', rfl, hd't⟩ := exists_dart_of_at he'.2
    rcases eq_rv_or_eq_nxt h2 hd't with rfl | rfl
    · exact he'.1
    · exact absurd rfl hne
  · intro hn
    obtain ⟨e', he', hne⟩ := exists_ne_mem_nbAt hnb (mem_nbAt_hd hn)
    obtain ⟨d', rfl, hd't⟩ := exists_dart_of_at he'.2
    rcases eq_rv_or_eq_nxt h2 hd't with rfl | rfl
    · exact absurd rfl hne
    · exact he'.1

include hnb in
/-- **The arcs of a chain are all bridges, or none is.** -/
theorem not_isBridge_it_iff {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {i : ℕ} (hi : i ≤ len G d) :
    ¬ G.underlying.IsBridge (it G d i).1 ↔ ¬ G.underlying.IsBridge d.1 := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih => exact (not_isBridge_nxt_iff hnb (lt_len h (by omega))).trans (ih (by omega))

omit [Finite F] in
/-- **A set that the darts off bridges do not leave holds the blobs of its vertices.** -/
theorem mem_of_blobSetoid {A : Set W} (hA : ∀ d, tl G d ∈ A → ¬ G.underlying.IsBridge d.1 → hd G d ∈ A) {u w : W}
    (hu : u ∈ A) (hw : G.blobSetoid u w) : w ∈ A := by
  change G.Walks {e | ¬ G.underlying.IsBridge e} u w at hw
  induction hw with
  | refl => exact hu
  | tail _ hab ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := exists_dart hab
    exact hA d ih hd

/-- The vertex that a dart leaving a vertex of degree two of a chain enters: on the chain, or its first vertex. -/
theorem hd_of_tl_eq_hd_it {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) {i : ℕ} (hi : i < len G d)
    {d' : F × Bool} (hd' : tl G d' = hd G (it G d i)) : hd G d' = tl G d ∨ ∃ j ≤ len G d, hd G d' = hd G (it G d j) := by
  rcases eq_of_tl_eq_hd_it h hi hd' with rfl | rfl
  · rw [hd_rv]
    rcases tl_it_cases h hi.le with ht | ⟨j, hj, ht⟩
    · exact Or.inl ht
    · exact Or.inr ⟨j, by omega, ht⟩
  · exact Or.inr ⟨i + 1, hi, rfl⟩

include hloop hnb in
/-- **A chain does not come back to its first vertex** `u`: through a bridge it stays on the far side of it; else its
arcs and the vertices that it passes hold the blob of `u`, with no vertex of degree other than two but `u`. -/
theorem chainEnd_ne_tl (hbig : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      2 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard)
    {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) : chainEnd G d ≠ tl G d := by
  intro he
  by_cases hb : G.underlying.IsBridge d.1
  · obtain ⟨S, hS, hdS, htS⟩ := exists_side hb
    exact htS (he ▸ hd_it_mem h hS hdS le_rfl)
  set u := tl G d with hu
  have hlast : ¬ G.underlying.IsBridge (last G d).1 := (not_isBridge_it_iff hnb h le_rfl).2 hb
  have hlu : hd G (last G d) = u := he
  have hne : (last G d).1 ≠ d.1 := by
    rcases Nat.eq_zero_or_pos (len G d) with hz | hp
    · intro _
      have h₁ : hd G (last G d) = hd G d := by simp [last, hz]
      exact tl_ne_hd hloop d (hu.symm.trans (hlu.symm.trans h₁))
    · exact fst_it_ne h le_rfl (Nat.zero_le _) (by omega)
  set A : Set W := {w | w = u ∨ ∃ i ≤ len G d, w = hd G (it G d i)} with hAdef
  have hA : ∀ d', tl G d' ∈ A → ¬ G.underlying.IsBridge d'.1 → hd G d' ∈ A := by
    intro d' hd' hb'
    have key : tl G d' = u → hd G d' ∈ A := by
      intro htu
      have m₁ : (last G d).1 ∈ nbAt G u := hlu ▸ mem_nbAt_hd hlast
      have m₂ : d.1 ∈ nbAt G u := mem_nbAt_tl hb
      have m₃ : d'.1 ∈ nbAt G u := htu ▸ mem_nbAt_tl hb'
      rcases mem_nbAt_cases hnb hne m₁ m₂ m₃ with h₁ | h₁
      · rcases eq_or_eq_rv h₁ with rfl | rfl
        · exact absurd (htu.trans hlu.symm) (tl_ne_hd hloop _)
        · rw [hd_rv]
          rcases tl_it_cases h le_rfl with h₂ | ⟨j, hj, h₂⟩
          · exact Or.inl h₂
          · exact Or.inr ⟨j, by omega, h₂⟩
      · rcases eq_or_eq_rv h₁ with rfl | rfl
        · exact Or.inr ⟨0, Nat.zero_le _, rfl⟩
        · exact absurd ((tl_rv d).symm.trans htu).symm (tl_ne_hd hloop d)
    rcases hd' with h₁ | ⟨i, hi, h₁⟩
    · exact key h₁
    · rcases lt_or_eq_of_le hi with hi | rfl
      · rcases hd_of_tl_eq_hd_it h hi h₁ with h₂ | ⟨j, hj, h₂⟩
        · exact Or.inl h₂
        · exact Or.inr ⟨j, hj, h₂⟩
      · exact key (h₁.trans hlu)
  have hsub : {w' | G.blobSetoid u w' ∧ nodeDegree G w' ≠ 2} ⊆ {u} := by
    rintro w' ⟨hw', h2⟩
    rcases mem_of_blobSetoid hA (Or.inl rfl) hw' with h₁ | ⟨i, hi, h₁⟩
    · exact h₁
    · rcases lt_or_eq_of_le hi with hi | rfl
      · exact absurd (h₁ ▸ lt_len h hi) h2
      · exact h₁.trans hlu
  have h₁ := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton u).le
  have h₂ := hbig u h ⟨d.1, mem_nbAt_tl hb⟩
  omega

include hloop hnb in
/-- **Two darts leaving a vertex have chains with distinct ends**: through a bridge, a chain stays on the far side of
it; else the two chains hold the blob of the vertex, with no vertex of degree other than two but their ends. -/
theorem chainEnd_inj (hbig : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      3 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard)
    {d d' : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) (htt : tl G d' = tl G d)
    (he : chainEnd G d' = chainEnd G d) : d' = d := by
  have hbig2 : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      2 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard := fun w hw hn => (hbig w hw hn).trans' (by omega)
  by_contra hne
  have h' : nodeDegree G (tl G d') ≠ 2 := htt ▸ h
  -- neither arc is a bridge
  have hbr : ∀ {a b : F × Bool}, nodeDegree G (tl G a) ≠ 2 → tl G b = tl G a → chainEnd G b = chainEnd G a →
      b ≠ a → ¬ G.underlying.IsBridge a.1 := by
    intro a b ha hab he hne hb
    obtain ⟨S, hS, hdS, htS⟩ := exists_side hb
    have hb' : nodeDegree G (tl G b) ≠ 2 := hab ▸ ha
    have hx : ¬ (tl G b ∈ S ↔ chainEnd G b ∈ S) := by
      rw [hab, he]
      exact fun hi => htS (hi.2 (hd_it_mem ha hS hdS le_rfl))
    rcases bridge_cases ha hb' hS hx with h₁ | ⟨h₁, -⟩
    · exact hne h₁
    · exact chainEnd_ne_tl hloop hnb hbig2 ha (he ▸ h₁)
  have hb := hbr h htt he hne
  have hb' := hbr h' htt.symm he.symm (Ne.symm hne)
  set u := tl G d with hu
  set v := chainEnd G d with hv
  have hne₀ : d.1 ≠ d'.1 := by
    intro h₁
    rcases eq_or_eq_rv h₁.symm with h₂ | h₂
    · exact hne h₂
    · rw [h₂, tl_rv] at htt
      exact tl_ne_hd hloop d htt.symm
  have hvu : v ≠ u := chainEnd_ne_tl hloop hnb hbig2 h
  have hlv : hd G (last G d) = v := rfl
  have hlv' : hd G (last G d') = v := he
  have hlast : (last G d).1 ≠ (last G d').1 := by
    intro h₁
    rcases eq_or_eq_rv h₁.symm with h₂ | h₂
    · exact hne (it_eq_it h' h le_rfl le_rfl h₂).2
    · have h₃ : v = tl G (last G d) := by rw [← hlv', h₂, hd_rv]
      rcases tl_it_cases h le_rfl with h₄ | ⟨j, hj, h₄⟩
      · exact hvu (h₃.trans h₄)
      · exact chainEnd_ne_two h (by rw [← hv, h₃, last, h₄]; exact lt_len h hj)
  have hbl := (not_isBridge_it_iff hnb h le_rfl).2 hb
  have hbl' := (not_isBridge_it_iff hnb h' le_rfl).2 hb'
  set A : Set W := {w | w = u ∨ (∃ i ≤ len G d, w = hd G (it G d i)) ∨ ∃ i ≤ len G d', w = hd G (it G d' i)}
    with hAdef
  -- the vertex that a dart leaving a vertex of a chain enters
  have hon : ∀ {a : F × Bool}, nodeDegree G (tl G a) ≠ 2 → (tl G a = u) → (∀ i ≤ len G a, hd G (it G a i) ∈ A) →
      ∀ {d''}, ∀ i < len G a, tl G d'' = hd G (it G a i) → hd G d'' ∈ A := by
    intro a ha hau hall d'' i hi h₁
    rcases hd_of_tl_eq_hd_it ha hi h₁ with h₂ | ⟨j, hj, h₂⟩
    · exact Or.inl (h₂.trans hau)
    · exact h₂ ▸ hall j hj
  have hallA : ∀ i ≤ len G d, hd G (it G d i) ∈ A := fun i hi => Or.inr (Or.inl ⟨i, hi, rfl⟩)
  have hallA' : ∀ i ≤ len G d', hd G (it G d' i) ∈ A := fun i hi => Or.inr (Or.inr ⟨i, hi, rfl⟩)
  have htlA : ∀ {a : F × Bool}, nodeDegree G (tl G a) ≠ 2 → tl G a = u → (∀ i ≤ len G a, hd G (it G a i) ∈ A) →
      tl G (last G a) ∈ A := by
    intro a ha hau hall
    rcases tl_it_cases ha le_rfl with h₂ | ⟨j, hj, h₂⟩
    · exact Or.inl (h₂.trans hau)
    · exact h₂ ▸ hall j hj.le
  have keyu : ∀ d'', tl G d'' = u → ¬ G.underlying.IsBridge d''.1 → hd G d'' ∈ A := by
    intro d'' htu hb''
    have m₁ : d.1 ∈ nbAt G u := mem_nbAt_tl hb
    have m₂ : d'.1 ∈ nbAt G u := htt ▸ mem_nbAt_tl hb'
    have m₃ : d''.1 ∈ nbAt G u := htu ▸ mem_nbAt_tl hb''
    rcases mem_nbAt_cases hnb hne₀ m₁ m₂ m₃ with h₁ | h₁
    · rcases eq_or_eq_rv h₁ with rfl | rfl
      · exact hallA 0 (Nat.zero_le _)
      · exact absurd ((tl_rv d).symm.trans htu).symm (tl_ne_hd hloop d)
    · rcases eq_or_eq_rv h₁ with rfl | rfl
      · exact hallA' 0 (Nat.zero_le _)
      · exact absurd (((tl_rv d').symm.trans htu).trans htt.symm).symm (tl_ne_hd hloop d')
  have keyv : ∀ d'', tl G d'' = v → ¬ G.underlying.IsBridge d''.1 → hd G d'' ∈ A := by
    intro d'' htv hb''
    have m₁ : (last G d).1 ∈ nbAt G v := hlv ▸ mem_nbAt_hd hbl
    have m₂ : (last G d').1 ∈ nbAt G v := hlv' ▸ mem_nbAt_hd hbl'
    have m₃ : d''.1 ∈ nbAt G v := htv ▸ mem_nbAt_tl hb''
    rcases mem_nbAt_cases hnb hlast m₁ m₂ m₃ with h₁ | h₁
    · rcases eq_or_eq_rv h₁ with rfl | rfl
      · exact absurd (htv.trans hlv.symm) (tl_ne_hd hloop _)
      · rw [hd_rv]
        exact htlA h rfl hallA
    · rcases eq_or_eq_rv h₁ with rfl | rfl
      · exact absurd (htv.trans hlv'.symm) (tl_ne_hd hloop _)
      · rw [hd_rv]
        exact htlA h' htt hallA'
  have hA : ∀ d'', tl G d'' ∈ A → ¬ G.underlying.IsBridge d''.1 → hd G d'' ∈ A := by
    intro d'' hd'' hb''
    rcases hd'' with h₁ | ⟨i, hi, h₁⟩ | ⟨i, hi, h₁⟩
    · exact keyu d'' h₁ hb''
    · rcases lt_or_eq_of_le hi with hi | rfl
      · exact hon h rfl hallA i hi h₁
      · exact keyv d'' h₁ hb''
    · rcases lt_or_eq_of_le hi with hi | rfl
      · exact hon h' htt hallA' i hi h₁
      · exact keyv d'' (h₁.trans hlv') hb''
  have hsub : {w' | G.blobSetoid u w' ∧ nodeDegree G w' ≠ 2} ⊆ {u, v} := by
    rintro w' ⟨hw', h2⟩
    rcases mem_of_blobSetoid hA (Or.inl rfl) hw' with h₁ | ⟨i, hi, h₁⟩ | ⟨i, hi, h₁⟩
    · exact Or.inl h₁
    · rcases lt_or_eq_of_le hi with hi | rfl
      · exact absurd (h₁ ▸ lt_len h hi) h2
      · exact Or.inr h₁
    · rcases lt_or_eq_of_le hi with hi | rfl
      · exact absurd (h₁ ▸ lt_len h' hi) h2
      · exact Or.inr (h₁.trans hlv')
  have h₁ := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le u {v})
  rw [Set.ncard_singleton] at h₁
  have h₂ := hbig u h ⟨d.1, mem_nbAt_tl hb⟩
  omega

include hloop hnb in
/-- **The neighbours of a vertex in the suppressed graph are the ends of the chains of its darts.** -/
theorem neighborSet_suppressDegreeTwo (hbig : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      3 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard) (u : {w // nodeDegree G w ≠ 2}) :
    (suppressDegreeTwo G).neighborSet u = {w | ∃ d, tl G d = u.1 ∧ chainEnd G d = w.1} := by
  have hbig2 : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      2 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard := fun w hw hn => (hbig w hw hn).trans' (by omega)
  ext w
  simp only [SimpleGraph.mem_neighborSet, suppressDegreeTwo, SimpleGraph.fromRel_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hne, hl | hl⟩
    · rcases chainLink_cases u.2 w.2 hl with h₁ | h₁
      · exact absurd (Subtype.ext h₁).symm hne
      · exact h₁
    · rcases chainLink_cases w.2 u.2 hl with h₁ | ⟨d, hd, he⟩
      · exact absurd (Subtype.ext h₁) hne
      · have hd2 : nodeDegree G (tl G d) ≠ 2 := hd ▸ w.2
        exact ⟨rv (last G d), by rw [tl_rv_last, he], by rw [chainEnd_rv_last hd2, hd]⟩
  · rintro ⟨d, hd, he⟩
    have hd2 : nodeDegree G (tl G d) ≠ 2 := hd ▸ u.2
    refine ⟨fun h₁ => chainEnd_ne_tl hloop hnb hbig2 hd2 (by rw [he, hd, h₁]), Or.inl ?_⟩
    rw [← hd, ← he]
    exact chainLink_chainEnd hd2

include hloop hnb in
/-- **A vertex of degree other than two keeps its degree in the suppressed graph.** -/
theorem ncard_neighborSet_suppressDegreeTwo' (hbig : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      3 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard) (u : {w // nodeDegree G w ≠ 2}) :
    ((suppressDegreeTwo G).neighborSet u).ncard = nodeDegree G u.1 := by
  set φ : F × Bool → {w // nodeDegree G w ≠ 2} := fun d =>
    if h : nodeDegree G (chainEnd G d) ≠ 2 then ⟨chainEnd G d, h⟩ else u with hφ
  have hφv : ∀ d, tl G d = u.1 → (φ d).1 = chainEnd G d := fun d hd => by
    have : nodeDegree G (chainEnd G d) ≠ 2 := chainEnd_ne_two (hd ▸ u.2)
    simp only [hφ, dite_eq_left this]
  have himg : (suppressDegreeTwo G).neighborSet u = φ '' {d | tl G d = u.1} := by
    rw [neighborSet_suppressDegreeTwo hloop hnb hbig]
    ext w
    constructor
    · rintro ⟨d, hd, he⟩
      exact ⟨d, hd, Subtype.ext ((hφv d hd).trans he)⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, hd, (hφv d hd).symm⟩
  have hinj : Set.InjOn φ {d | tl G d = u.1} := by
    intro d hd d' hd' he
    have := congrArg Subtype.val he
    rw [hφv d hd, hφv d' hd'] at this
    exact (chainEnd_inj hloop hnb hbig (hd ▸ u.2) (hd'.trans hd.symm) this.symm).symm
  rw [himg, hinj.ncard_image, ncard_tl_eq]

end Cactus

end Nanuq.LO
