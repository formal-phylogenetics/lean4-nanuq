module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycles of permutations and numbers of classes

Two tools for `Nanuq.Basic.Planar.CombinatorialMap`, where the vertices, faces and components of a map are counted as
classes of relations on its darts.

* A permutation that agrees with `σ` along a cycle of `σ` has that cycle (`Equiv.Perm.sameCycle_iff_of_eqOn`).
  Multiplying `σ` on the right by the transposition of two points on different cycles merges these cycles
  (`Equiv.Perm.sameCycle_mul_swap_iff_of_not_sameCycle`).
* The classes `{y | r x y}` of the points `x` of a set `S`, the image of `S` under `x ↦ {y | r x y}`. When a relation
  changes only inside a union `E` of classes, the numbers of classes change as the numbers of classes inside `E`
  (`Set.ncard_image_setOf_add_eq`). A set covered by two classes, each possibly empty, has one or two classes
  (`Set.ncard_image_setOf_union_add`). A bijection of the points carries the classes (`Set.ncard_image_setOf_comap`).
-/

@[expose] public section

open scoped Classical

namespace Equiv.Perm

variable {α : Type*}

/-- If `τ` agrees with `σ` at the first `n` points of the orbit of `z` under `σ`, then `τ ^ n` and `σ ^ n` agree at
`z`. -/
theorem pow_apply_eq_pow_apply_of_forall_lt {σ τ : Perm α} {z : α} {n : ℕ}
    (h : ∀ i < n, τ ((σ ^ i) z) = σ ((σ ^ i) z)) : (τ ^ n) z = (σ ^ n) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, ih fun i hi => h i (by omega), h n (by omega), pow_succ' σ, mul_apply]

/-- A point and its iterates are on one cycle. -/
theorem sameCycle_pow_apply (σ : Perm α) (x : α) (n : ℕ) : σ.SameCycle x ((σ ^ n) x) :=
  sameCycle_pow_right.2 (SameCycle.refl _ _)

/-- A permutation that agrees with `σ` along the cycle of `σ` through `u` has the same cycle through `u`. -/
theorem sameCycle_iff_of_eqOn [Finite α] {σ τ : Perm α} {u : α} (h : ∀ y, σ.SameCycle u y → τ y = σ y)
    (v : α) : τ.SameCycle u v ↔ σ.SameCycle u v := by
  have key : ∀ n : ℕ, (τ ^ n) u = (σ ^ n) u := fun n =>
    pow_apply_eq_pow_apply_of_forall_lt fun i _ => h _ (sameCycle_pow_apply σ u i)
  constructor
  · intro hv
    obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq
    rw [key]
    exact sameCycle_pow_apply σ u n
  · intro hv
    obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq
    rw [← key]
    exact sameCycle_pow_apply τ u n

/-- The least period of a point under a permutation of a finite type. -/
theorem exists_minimal_pow_apply_eq [Finite α] (σ : Perm α) (q : α) :
    ∃ n, 0 < n ∧ (σ ^ n) q = q ∧ ∀ i, 0 < i → i < n → (σ ^ i) q ≠ q := by
  have h : ∃ n, 0 < n ∧ (σ ^ n) q = q :=
    ⟨orderOf σ, (isOfFinOrder_of_finite σ).orderOf_pos, by rw [pow_orderOf_eq_one]; rfl⟩
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun i hi hlt heq => Nat.find_min h hlt ⟨hi, heq⟩⟩

/-- Iterates of a periodic point reduce modulo a period. -/
theorem pow_apply_eq_pow_mod_apply {σ : Perm α} {q : α} {n : ℕ} (h : (σ ^ n) q = q) (m : ℕ) :
    (σ ^ m) q = (σ ^ (m % n)) q := by
  conv_lhs => rw [← Nat.mod_add_div m n, pow_add, mul_apply, pow_mul, pow_apply_eq_self_of_apply_eq_self h]

/-- In `σ * swap p q`, where `q` is not on the cycle of `p`, the cycle of `σ` through `q` follows `p`. -/
theorem sameCycle_mul_swap_of_sameCycle_right [Finite α] {σ : Perm α} {p q : α}
    (hpq : ¬ σ.SameCycle p q) {y : α} (hy : σ.SameCycle q y) : (σ * swap p q).SameCycle p y := by
  obtain ⟨n, hn0, hnq, hmin⟩ := exists_minimal_pow_apply_eq σ q
  have hne : ∀ i, (σ ^ i) q ≠ p := by
    intro i h
    have := sameCycle_pow_apply σ q i
    rw [h] at this
    exact hpq this.symm
  have step : ∀ i, 1 ≤ i → i ≤ n → (σ * swap p q).SameCycle p ((σ ^ i) q) := by
    intro i hi1 hin
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have : (σ ^ (0 + 1)) q = (σ * swap p q) p := by simp [mul_apply, swap_apply_left]
        rw [this]
        exact sameCycle_apply_right.2 (SameCycle.refl _ _)
      · have h1 := ih hi (by omega)
        have hq : (σ ^ i) q ≠ q := hmin i hi (by omega)
        have : (σ ^ (i + 1)) q = (σ * swap p q) ((σ ^ i) q) := by
          rw [mul_apply, swap_apply_of_ne_of_ne (hne i) hq, pow_succ', mul_apply]
        rw [this]
        exact sameCycle_apply_right.2 h1
  obtain ⟨m, rfl⟩ := hy.exists_nat_pow_eq
  rw [pow_apply_eq_pow_mod_apply hnq m]
  rcases Nat.eq_zero_or_pos (m % n) with h0 | hpos
  · rw [h0, pow_zero, one_apply]
    have := step n hn0 le_rfl
    rwa [hnq] at this
  · exact step _ hpos (Nat.mod_lt _ hn0).le

/-- Multiplying `σ` on the right by the transposition of two points on different cycles merges these two cycles and
keeps the others. -/
theorem sameCycle_mul_swap_iff_of_not_sameCycle [Finite α] {σ : Perm α} {p q : α}
    (hpq : ¬ σ.SameCycle p q) (u v : α) :
    (σ * swap p q).SameCycle u v ↔ σ.SameCycle u v ∨
      ((σ.SameCycle u p ∨ σ.SameCycle u q) ∧ (σ.SameCycle v p ∨ σ.SameCycle v q)) := by
  have hqp : ¬ σ.SameCycle q p := fun h => hpq h.symm
  have hcov : ∀ y, (σ.SameCycle y p ∨ σ.SameCycle y q) → (σ * swap p q).SameCycle p y := by
    rintro y (hy | hy)
    · have h1 : (σ * swap p q).SameCycle q y := by
        rw [swap_comm]
        exact sameCycle_mul_swap_of_sameCycle_right hqp hy.symm
      exact (sameCycle_mul_swap_of_sameCycle_right hpq (SameCycle.refl _ _)).trans h1
    · exact sameCycle_mul_swap_of_sameCycle_right hpq hy.symm
  have hout : ∀ w, ¬ σ.SameCycle w p → ¬ σ.SameCycle w q →
      ∀ z, ((σ * swap p q).SameCycle w z ↔ σ.SameCycle w z) := by
    intro w hwp hwq z
    refine sameCycle_iff_of_eqOn (fun y hy => ?_) z
    have hyp : y ≠ p := by rintro rfl; exact hwp hy
    have hyq : y ≠ q := by rintro rfl; exact hwq hy
    rw [mul_apply, swap_apply_of_ne_of_ne hyp hyq]
  constructor
  · intro h
    by_cases hu : σ.SameCycle u p ∨ σ.SameCycle u q
    · refine Or.inr ⟨hu, ?_⟩
      by_contra hv
      push Not at hv
      exact hv.1 ((hout v hv.1 hv.2 p).1 ((hcov u hu).trans h).symm)
    · push Not at hu
      exact Or.inl ((hout u hu.1 hu.2 v).1 h)
  · rintro (h | ⟨hu, hv⟩)
    · by_cases hu : σ.SameCycle u p ∨ σ.SameCycle u q
      · have hv : σ.SameCycle v p ∨ σ.SameCycle v q :=
          hu.imp (fun h' => h.symm.trans h') (fun h' => h.symm.trans h')
        exact (hcov u hu).symm.trans (hcov v hv)
      · push Not at hu
        exact (hout u hu.1 hu.2 v).2 h
    · exact (hcov u hu).symm.trans (hcov v hv)

end Equiv.Perm

namespace Set

variable {α : Type*}

/-- For an equivalence, two points have the same class iff they are related. -/
theorem setOf_eq_setOf_iff {r : α → α → Prop} (hr : Equivalence r) {x x' : α} :
    {y | r x y} = {y | r x' y} ↔ r x x' := by
  constructor
  · intro h
    have : x' ∈ {y | r x' y} := hr.refl x'
    rw [← h] at this
    exact this
  · intro h
    ext y
    exact ⟨fun hy => hr.trans (hr.symm h) hy, fun hy => hr.trans h hy⟩

/-- When a relation `r` changes to `r'` only inside a union `E` of classes of `r`, and the points of `S` outside `E`
stay in `S'`, the numbers of classes outside `E` agree: the numbers of classes of `r` on `S` and of `r'` on `S'`
differ as the numbers of their classes inside `E`. -/
theorem ncard_image_setOf_add_eq [Finite α] {r r' : α → α → Prop} {S S' E : Set α}
    (hr : ∀ x ∈ S, r x x) (hr' : ∀ x ∈ S', r' x x) (hS' : S' ⊆ S)
    (hE : ∀ x ∈ S, ∀ y, r x y → (x ∈ E ↔ y ∈ E))
    (hout : ∀ x ∈ S, x ∉ E → x ∈ S' ∧ {y | r' x y} = {y | r x y}) :
    ((fun x => {y | r' x y}) '' S').ncard + ((fun x => {y | r x y}) '' (S ∩ E)).ncard =
      ((fun x => {y | r x y}) '' S).ncard + ((fun x => {y | r' x y}) '' (S' ∩ E)).ncard := by
  set f := fun x => {y | r x y}
  set f' := fun x => {y | r' x y}
  have h1 : f' '' (S' \ E) = f '' (S \ E) := by
    ext O
    constructor
    · rintro ⟨x, ⟨hx, hxE⟩, rfl⟩
      exact ⟨x, ⟨hS' hx, hxE⟩, ((hout x (hS' hx) hxE).2).symm⟩
    · rintro ⟨x, ⟨hx, hxE⟩, rfl⟩
      exact ⟨x, ⟨(hout x hx hxE).1, hxE⟩, (hout x hx hxE).2⟩
  have hd1 : Disjoint (f '' (S \ E)) (f' '' (S' ∩ E)) := by
    rw [Set.disjoint_left]
    rintro O ⟨x, ⟨hx, hxE⟩, rfl⟩ ⟨y, ⟨hy, hyE⟩, hxy⟩
    have : y ∈ f x := by rw [← hxy]; exact hr' y hy
    exact hxE ((hE x hx y this).2 hyE)
  have hd2 : Disjoint (f '' (S \ E)) (f '' (S ∩ E)) := by
    rw [Set.disjoint_left]
    rintro O ⟨x, ⟨hx, hxE⟩, rfl⟩ ⟨y, ⟨hy, hyE⟩, hxy⟩
    have : y ∈ f x := by rw [← hxy]; exact hr y hy
    exact hxE ((hE x hx y this).2 hyE)
  have e1 : f' '' S' = f '' (S \ E) ∪ f' '' (S' ∩ E) := by
    rw [← h1, ← Set.image_union, Set.sdiff_union_inter]
  have e2 : f '' S = f '' (S \ E) ∪ f '' (S ∩ E) := by
    rw [← Set.image_union, Set.sdiff_union_inter]
  rw [e1, e2, Set.ncard_union_eq hd1, Set.ncard_union_eq hd2]
  omega

/-- The classes of an equivalence on the union of two sets, each inside one class: one for each nonempty set, less one
if the two sets are nonempty and in one class. -/
theorem ncard_image_setOf_union_add {r : α → α → Prop} (hr : Equivalence r) {A B : Set α}
    (hA : ∀ x ∈ A, ∀ y ∈ A, r x y) (hB : ∀ x ∈ B, ∀ y ∈ B, r x y) :
    ((fun x => {y | r x y}) '' (A ∪ B)).ncard + (if ∃ x ∈ A, ∃ y ∈ B, r x y then 1 else 0) =
      (if A.Nonempty then 1 else 0) + (if B.Nonempty then 1 else 0) := by
  have himg : ∀ {C : Set α} {c : α}, c ∈ C → (∀ x ∈ C, ∀ y ∈ C, r x y) →
      (fun x => {y | r x y}) '' C = {{y | r c y}} := by
    intro C c hc hC
    ext O
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (setOf_eq_setOf_iff hr).2 (hC x hx c hc)
    · rintro rfl
      exact ⟨c, hc, rfl⟩
  rw [Set.image_union]
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have hB' : B.Nonempty := ⟨b, hb⟩
      rw [himg hb hB]
      simp [hB']
  · have hA' : A.Nonempty := ⟨a, ha⟩
    rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rw [himg ha hA]
      simp [hA']
    · have hB' : B.Nonempty := ⟨b, hb⟩
      rw [himg ha hA, himg hb hB, Set.singleton_union]
      by_cases hab : r a b
      · have hc : ∃ x ∈ A, ∃ y ∈ B, r x y := ⟨a, ha, b, hb, hab⟩
        rw [(setOf_eq_setOf_iff hr).2 hab, Set.insert_eq_of_mem rfl]
        simp [hc, hA', hB']
      · have hn : ¬ ∃ x ∈ A, ∃ y ∈ B, r x y := by
          rintro ⟨x, hx, y, hy, hxy⟩
          exact hab (hr.trans (hA a ha x hx) (hr.trans hxy (hB y hy b hb)))
        rw [Set.ncard_pair (fun h => hab ((setOf_eq_setOf_iff hr).1 h))]
        simp only [hn, hA', hB', ite_true, ite_false]

/-- An injection whose range contains `S` and is closed under `r` from `S` carries the classes of the pulled back
relation onto those of `r`. -/
theorem ncard_image_setOf_comap {β : Type*} {r : α → α → Prop} {r' : β → β → Prop} {f : β → α}
    (hf : Function.Injective f) {S : Set α} (hS : S ⊆ Set.range f) (hrel : ∀ x y, r' x y ↔ r (f x) (f y))
    (hclosed : ∀ x ∈ S, ∀ y, r x y → y ∈ Set.range f) :
    ((fun x => {y | r' x y}) '' (f ⁻¹' S)).ncard = ((fun x => {y | r x y}) '' S).ncard := by
  have e : (fun x => {y | r x y}) '' S = Set.image f '' ((fun x => {y | r' x y}) '' (f ⁻¹' S)) := by
    rw [Set.image_image]
    ext O
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨x, rfl⟩ := hS hs
      refine ⟨x, hs, ?_⟩
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hrel x y).1 hy
      · intro hw
        obtain ⟨y, rfl⟩ := hclosed _ hs w hw
        exact ⟨y, (hrel x y).2 hw, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨f x, hx, ?_⟩
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro hw
        obtain ⟨y, rfl⟩ := hclosed _ hx w hw
        exact ⟨y, (hrel x y).2 hw, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hrel x y).1 hy
  rw [e, Set.ncard_image_of_injective _ (Set.image_injective.2 hf)]

end Set
