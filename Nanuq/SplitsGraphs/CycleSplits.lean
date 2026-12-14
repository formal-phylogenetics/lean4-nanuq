module

public import Nanuq.SplitSystems.GroveStructure
public import Nanuq.QuartetDistance.SplitWeights

/-!
# The splits of a single cycle: Lemma 32

"The following, which characterizes splits associated to a cycle in `N⁻`, follows straightforwardly from definitions, so
a formal proof is omitted" (lines 1463-1510).

* `lemma32_splits`, `lemma32_blocks`: the cycle splits (eq:s1) and (eq:s2) of an `m`-cycle, `m ≥ 4`.
* `lemma32_card`, `lemma32_weight_gt`: each is a split of `2^{k-1}` trees of the grove. The paper's "all with
  `ω_{N⁻}(s) = 2^{k-1}`" is false: `ω_{N⁻}(s) > 2^{k-1}`.
* `lemma32_compatible`, `lemma32_order`, `lemma32_count`: their compatibility, the unique circular ordering of the `X_i`,
  and the number of them separating consecutive `X_i`. The paper's "Splits of the form (eq:s1) are incompatible with those
  of the form (eq:s2)" holds only for `i < j` (`lemma32_printed_false`, for `m ≥ 5`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}

/-! ### Splits given by a side -/

/-- A side of a split determines it: the split is the pair of the side and its complement. -/
private theorem CS.val_eq {s : Split X} {A : Finset X} (hA : A ∈ s.val) : s.val = {A, Aᶜ} := by
  obtain ⟨A₀, -, -, hs⟩ := s.property
  rw [hs] at hA ⊢
  rcases mem_insert.1 hA with rfl | hA
  · rfl
  · rw [mem_singleton.1 hA, compl_compl, pair_comm]

/-- The complement of a side is the other side. -/
private theorem CS.compl_mem {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val := by
  rw [CS.val_eq hA]
  exact mem_insert_of_mem (mem_singleton_self _)

/-- The sides of a split are a side and its complement. -/
private theorem CS.mem_iff {s : Split X} {A C : Finset X} (hA : A ∈ s.val) : C ∈ s.val ↔ C = A ∨ C = Aᶜ := by
  rw [CS.val_eq hA, mem_insert, mem_singleton]

/-- The sides of a split are nonempty. -/
private theorem CS.nonempty {s : Split X} {A : Finset X} (hA : A ∈ s.val) : A.Nonempty := by
  obtain ⟨A₀, h₁, h₂, hs⟩ := s.property
  rw [hs] at hA
  rcases mem_insert.1 hA with rfl | hA
  · exact h₁
  · rw [mem_singleton.1 hA]
    exact h₂

/-- Two splits with a common side are equal. -/
private theorem CS.eq_of_mem {s s' : Split X} {A : Finset X} (hA : A ∈ s.val) (hA' : A ∈ s'.val) : s = s' :=
  Subtype.ext ((CS.val_eq hA).trans (CS.val_eq hA').symm)

/-- The split with the side `A`. -/
private def CS.mk (A : Finset X) (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : Split X := ⟨{A, Aᶜ}, A, h₁, h₂, rfl⟩

/-- `A` is a side of the split with the side `A`. -/
private theorem CS.mem_mk {A : Finset X} (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : A ∈ (CS.mk A h₁ h₂).val :=
  mem_insert_self _ _

/-- Two splits with sides in one tree are compatible. -/
private theorem CS.compatible_of_tree {T : Finset (Finset X)} (hT : IsUnrootedTree T) {s s' : Split X}
    (hs : s ∈ splitsOf T) (hs' : s' ∈ splitsOf T) : s.Compatible s' := by
  obtain ⟨A, hA, hAT⟩ := (mem_filter.1 hs).2
  obtain ⟨B, hB, hBT⟩ := (mem_filter.1 hs').2
  rcases hT.compatible hAT hBT with h | h | h | h
  · exact ⟨A, hA, Bᶜ, CS.compl_mem hB, disjoint_compl_right_iff.2 h⟩
  · exact ⟨Aᶜ, CS.compl_mem hA, B, hB, disjoint_compl_left_iff.2 h⟩
  · exact ⟨A, hA, B, hB, h⟩
  · refine ⟨Aᶜ, CS.compl_mem hA, Bᶜ, CS.compl_mem hB, disjoint_compl_left_iff.2 fun x hx => ?_⟩
    have := h ▸ mem_univ x
    rw [mem_union] at this
    rw [mem_compl] at hx
    tauto

/-! ### Partitions into blocks -/

/-- The blocks `B` partition the taxa. -/
structure CS.IsPartition {m : ℕ} (B : Fin m → Finset X) : Prop where
  nonempty : ∀ i, (B i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  cover : ∀ x, ∃ i, x ∈ B i

/-- The union of the blocks whose indices satisfy `K`. -/
private def CS.unionOf {m : ℕ} (B : Fin m → Finset X) (K : Fin m → Prop) : Finset X :=
  univ.filter fun x => ∃ l, K l ∧ x ∈ B l

section Partition

variable {m : ℕ} {B : Fin m → Finset X} (hP : CS.IsPartition B)
include hP

omit [Fintype X] [DecidableEq X] in
/-- A taxon is in one block only. -/
private theorem CS.IsPartition.eq_of_mem {x : X} {i j : Fin m} (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
  by_contra hne
  exact disjoint_left.1 (hP.disjoint i j hne) hi hj

/-- A taxon of the block `l` is in the union of the blocks satisfying `K` exactly when `K l`. -/
private theorem CS.IsPartition.mem_unionOf {K : Fin m → Prop} {l : Fin m} {x : X} (hx : x ∈ B l) :
    x ∈ CS.unionOf B K ↔ K l := by
  simp only [CS.unionOf, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨l', hl', hx'⟩ => hP.eq_of_mem hx' hx ▸ hl', fun hl => ⟨l, hl, hx⟩⟩

/-- The complement of a union of blocks is the union of the other blocks. -/
private theorem CS.IsPartition.compl_unionOf (K : Fin m → Prop) :
    (CS.unionOf B K)ᶜ = CS.unionOf B fun l => ¬ K l := by
  ext x
  obtain ⟨l, hx⟩ := hP.cover x
  rw [mem_compl, hP.mem_unionOf hx, hP.mem_unionOf hx]

/-- A block lies in a union of blocks exactly when it is one of them. -/
private theorem CS.IsPartition.subset_unionOf_iff (K : Fin m → Prop) (l : Fin m) :
    B l ⊆ CS.unionOf B K ↔ K l := by
  obtain ⟨x, hx⟩ := hP.nonempty l
  refine ⟨fun h => (hP.mem_unionOf hx).1 (h hx), fun h y hy => (hP.mem_unionOf hy).2 h⟩

/-- A block misses a union of blocks exactly when it is not one of them. -/
private theorem CS.IsPartition.disjoint_unionOf_iff (K : Fin m → Prop) (l : Fin m) :
    Disjoint (B l) (CS.unionOf B K) ↔ ¬ K l := by
  obtain ⟨x, hx⟩ := hP.nonempty l
  refine ⟨fun h hl => disjoint_left.1 h hx ((hP.mem_unionOf hx).2 hl), fun h => disjoint_left.2 fun y hy hy' =>
    h ((hP.mem_unionOf hy).1 hy')⟩

/-- Two unions of blocks are equal exactly when they are unions of the same blocks. -/
private theorem CS.IsPartition.unionOf_eq_iff (K K' : Fin m → Prop) :
    CS.unionOf B K = CS.unionOf B K' ↔ ∀ l, K l ↔ K' l := by
  refine ⟨fun h l => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := hP.nonempty l
    rw [← hP.mem_unionOf (K := K) hx, ← hP.mem_unionOf (K := K') hx, h]
  · ext x
    obtain ⟨l, hx⟩ := hP.cover x
    rw [hP.mem_unionOf hx, hP.mem_unionOf hx, h]

/-- A union of at least one block is nonempty. -/
private theorem CS.IsPartition.nonempty_unionOf {K : Fin m → Prop} {l : Fin m} (hl : K l) :
    (CS.unionOf B K).Nonempty := by
  obtain ⟨x, hx⟩ := hP.nonempty l
  exact ⟨x, (hP.mem_unionOf hx).2 hl⟩

/-- The pairs `{A, Aᶜ}` of two unions of blocks agree exactly when the index sets agree or are complementary. -/
private theorem CS.IsPartition.pair_eq_iff (K K' : Fin m → Prop) :
    ({CS.unionOf B K, (CS.unionOf B K)ᶜ} : Finset (Finset X)) = {CS.unionOf B K', (CS.unionOf B K')ᶜ} ↔
      (∀ l, K l ↔ K' l) ∨ ∀ l, K l ↔ ¬ K' l := by
  rw [hP.compl_unionOf, hP.compl_unionOf]
  constructor
  · intro h
    have := h ▸ mem_insert_self (CS.unionOf B K) {CS.unionOf B fun l => ¬ K l}
    rw [mem_insert, mem_singleton, hP.unionOf_eq_iff, hP.unionOf_eq_iff] at this
    exact this
  · rintro (h | h)
    · rw [(hP.unionOf_eq_iff K K').2 h, (hP.unionOf_eq_iff (fun l => ¬ K l) (fun l => ¬ K' l)).2
        fun l => not_congr (h l)]
    · rw [(hP.unionOf_eq_iff K (fun l => ¬ K' l)).2 h, (hP.unionOf_eq_iff (fun l => ¬ K l) K').2
        fun l => by rw [h l, not_not], pair_comm]

end Partition

/-! ### Sets of positions around a circle -/

/-- The successor of a position around the circle `Fin m`. -/
private theorem CS.val_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (l : Fin m) :
    (l + 1).val = if l.val + 1 < m then l.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : l.val + 1 = m := by have := l.isLt; omega
    rw [this, Nat.mod_self]

/-- On a circle of at least two positions, a position is not its successor. -/
private theorem CS.add_one_ne {m : ℕ} [NeZero m] (hm : 2 ≤ m) (l : Fin m) : l + 1 ≠ l := by
  intro h
  have := congrArg Fin.val h
  rw [CS.val_add_one hm] at this
  split_ifs at this <;> omega

/-- The boundary of a set `S` of positions around the circle `Fin m`: the number of positions `l` with exactly one of
`l`, `l + 1` in `S`. -/
private def CS.bd {m : ℕ} [NeZero m] (S : Finset (Fin m)) : ℕ :=
  (univ.filter fun l : Fin m => ¬ ((l ∈ S) ↔ (l + 1 ∈ S))).card

/-- A set of positions and its complement have the same boundary. -/
private theorem CS.bd_compl {m : ℕ} [NeZero m] (S : Finset (Fin m)) : CS.bd Sᶜ = CS.bd S := by
  unfold CS.bd
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_compl, not_iff_not]

/-- The boundary is submodular: a position is counted for `S ∩ T` and for `S ∪ T` at most as often as for `S` and for
`T`. -/
private theorem CS.bd_inter_add_bd_union {m : ℕ} [NeZero m] (S T : Finset (Fin m)) :
    CS.bd (S ∩ T) + CS.bd (S ∪ T) ≤ CS.bd S + CS.bd T := by
  unfold CS.bd
  rw [card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  simp only [mem_inter, mem_union]
  by_cases h1 : l ∈ S <;> by_cases h2 : l ∈ T <;> by_cases h3 : l + 1 ∈ S <;> by_cases h4 : l + 1 ∈ T <;>
    simp [h1, h2, h3, h4]

/-- An interval of positions that does not wrap around has a boundary of at most two positions. -/
private theorem CS.bd_interval {m : ℕ} [NeZero m] {p q : ℕ} (hpq : p ≤ q) (hq : q + 1 < m) :
    CS.bd (univ.filter fun l : Fin m => p ≤ l.val ∧ l.val ≤ q) ≤ 2 := by
  unfold CS.bd
  refine (card_le_card fun l hl => ?_).trans (card_le_two (a := (⟨q, by omega⟩ : Fin m))
    (b := (⟨p, by omega⟩ : Fin m) - 1))
  simp only [mem_filter, mem_univ, true_and] at hl
  have h1 := CS.val_add_one (by omega : 2 ≤ m) l
  rw [mem_insert, mem_singleton]
  by_cases hl' : p ≤ l.val ∧ l.val ≤ q
  · left
    ext
    simp only
    split_ifs at h1 <;> omega
  · right
    rw [eq_sub_iff_add_eq]
    ext
    simp only
    split_ifs at h1 <;> omega

/-- A single position has a boundary of two positions, itself and its predecessor. -/
private theorem CS.two_le_bd_singleton {m : ℕ} [NeZero m] (hm : 2 ≤ m) (z : Fin m) : 2 ≤ CS.bd {z} := by
  unfold CS.bd
  have hne : z ≠ z - 1 := fun h => CS.add_one_ne hm (z - 1) (by rw [sub_add_cancel]; exact h)
  rw [← card_pair hne]
  refine card_le_card fun l hl => ?_
  rw [mem_insert, mem_singleton] at hl
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rcases hl with rfl | rfl
  · exact fun h => CS.add_one_ne hm l (h.1 rfl)
  · rw [sub_add_cancel]
    exact fun h => hne (h.2 rfl).symm

/-- A pair of positions with a boundary of at most two positions is a pair of neighbours. -/
private theorem CS.adj_of_bd_pair {m : ℕ} [NeZero m] (hm : 2 ≤ m) {a b : Fin m} (hab : a ≠ b)
    (h : CS.bd {a, b} ≤ 2) : b = a + 1 ∨ a = b + 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨h₁, h₂⟩ := hc
  have hsub : ({a, b, a - 1, b - 1} : Finset (Fin m)) ⊆
      univ.filter fun l : Fin m => ¬ ((l ∈ ({a, b} : Finset (Fin m))) ↔ (l + 1 ∈ ({a, b} : Finset (Fin m)))) := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rcases hl with rfl | rfl | rfl | rfl
    · have := CS.add_one_ne hm l
      tauto
    · have := CS.add_one_ne hm l
      tauto
    · rw [sub_add_cancel]
      have h3 : a - 1 ≠ a := fun h => CS.add_one_ne hm (a - 1) (by rw [sub_add_cancel]; exact h.symm)
      have h4 : a - 1 ≠ b := fun h => h₂ (by rw [← h, sub_add_cancel])
      tauto
    · rw [sub_add_cancel]
      have h3 : b - 1 ≠ b := fun h => CS.add_one_ne hm (b - 1) (by rw [sub_add_cancel]; exact h.symm)
      have h4 : b - 1 ≠ a := fun h => h₁ (by rw [← h, sub_add_cancel])
      tauto
  have hcard : ({a, b, a - 1, b - 1} : Finset (Fin m)).card = 4 := by
    have e1 : a - 1 ≠ b - 1 := fun h => hab (sub_left_injective h)
    have e2 : a ≠ a - 1 := fun h => CS.add_one_ne hm (a - 1) (by rw [sub_add_cancel]; exact h)
    have e3 : b ≠ b - 1 := fun h => CS.add_one_ne hm (b - 1) (by rw [sub_add_cancel]; exact h)
    have e4 : a ≠ b - 1 := fun h => h₁ (by rw [h, sub_add_cancel])
    have e5 : b ≠ a - 1 := fun h => h₂ (by rw [h, sub_add_cancel])
    rw [card_insert_of_notMem (by simp [hab, e2, e4]), card_insert_of_notMem (by simp [e5, e3]),
      card_pair e1]
  have := card_le_card hsub
  unfold CS.bd at h
  omega

open Fin.NatCast Fin.CommRing in
/-- A bijection of the circle `Fin m`, `m ≥ 3`, taking neighbours to neighbours is a rotation or a reflection. -/
private theorem CS.dihedral_of_adj {m : ℕ} [NeZero m] (hm : 3 ≤ m) {f : Fin m → Fin m} (hf : Function.Injective f)
    (hadj : ∀ i, f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1) :
    (∀ i, f i = f 0 + i) ∨ ∀ i, f i = f 0 - i := by
  have h2 : (1 + 1 : Fin m) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)] at this
    simp at this
  have hd : ∀ i, f (i + 1) - f i = 1 ∨ f (i + 1) - f i = -1 := fun i => by
    rcases hadj i with h | h
    · left; rw [h]; abel
    · right; rw [h]; abel
  have hstep : ∀ i, f (i + 1 + 1) - f (i + 1) = f (i + 1) - f i := fun i => by
    have hne : f (i + 1 + 1) ≠ f i := fun h => h2 (by
      have := hf h
      rw [add_assoc, add_eq_left] at this
      exact this)
    rcases hd i with h | h <;> rcases hd (i + 1) with h' | h'
    · rw [h, h']
    · exact absurd (by rw [sub_eq_iff_eq_add] at h h'; rw [h', h]; abel) hne
    · exact absurd (by rw [sub_eq_iff_eq_add] at h h'; rw [h', h]; abel) hne
    · rw [h, h']
  have hconst : ∀ k : ℕ, f ((k : Fin m) + 1) - f (k : Fin m) = f 1 - f 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hstep, ih]
  have hval : ∀ k : ℕ, f (k : Fin m) = f 0 + k * (f 1 - f 0) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← sub_add_cancel (f ((k : Fin m) + 1)) (f (k : Fin m)), hconst, ih]
      ring
  have hall : ∀ i, f i = f 0 + i * (f 1 - f 0) := fun i => by
    have := hval i.val
    rwa [Fin.cast_val_eq_self] at this
  rcases hd 0 with h | h <;> rw [zero_add] at h
  · left
    intro i
    rw [hall i, h, mul_one]
  · right
    intro i
    rw [hall i, h]
    ring

/-! ### The sides of the cycle splits -/

section Sides

variable {m : ℕ} [NeZero m] {B : Fin m → Finset X}

omit [NeZero m] in
/-- `X_0 ∪ ⋯ ∪ X_i` is the union of the blocks with index at most `i`. -/
private theorem CS.lowerUnion_eq (i : ℕ) : lowerUnion B i = CS.unionOf B fun l => l.val ≤ i := by
  ext x
  simp [lowerUnion, CS.unionOf]

omit [NeZero m] in
/-- `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}` is the union of the blocks with index `0` or above `j`. -/
private theorem CS.upperUnion_eq (j : ℕ) : upperUnion B j = CS.unionOf B fun l => l.val = 0 ∨ j < l.val := by
  ext x
  simp [upperUnion, CS.unionOf]

omit [NeZero m] in
/-- The sides `X_0 ∪ ⋯ ∪ X_i` are nested. -/
private theorem CS.lowerUnion_mono {i i' : ℕ} (h : i ≤ i') : lowerUnion B i ⊆ lowerUnion B i' := by
  intro x hx
  simp only [lowerUnion, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨l, hl, hx⟩ := hx
  exact ⟨l, hl.trans h, hx⟩

omit [NeZero m] in
/-- The sides `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}` are nested. -/
private theorem CS.upperUnion_anti {j j' : ℕ} (h : j ≤ j') : upperUnion B j' ⊆ upperUnion B j := by
  intro x hx
  simp only [upperUnion, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨l, hl, hx⟩ := hx
  exact ⟨l, hl.imp_right (lt_of_le_of_lt h), hx⟩

/-- Two splits with nested sides are compatible. -/
private theorem CS.compatible_of_subset {s s' : Split X} {A A' : Finset X} (hA : A ∈ s.val) (hA' : A' ∈ s'.val)
    (h : A ⊆ A') : s.Compatible s' :=
  ⟨A, hA, A'ᶜ, CS.compl_mem hA', disjoint_compl_right_iff.2 h⟩

/-- Two splits with nested sides are compatible, the second side inside the first. -/
private theorem CS.compatible_of_supset {s s' : Split X} {A A' : Finset X} (hA : A ∈ s.val) (hA' : A' ∈ s'.val)
    (h : A' ⊆ A) : s.Compatible s' :=
  ⟨Aᶜ, CS.compl_mem hA, A', hA', disjoint_compl_left_iff.2 h⟩

variable (hP : CS.IsPartition B)
include hP

omit [NeZero m] in
/-- Two unions of blocks are disjoint exactly when they have no block in common. -/
private theorem CS.IsPartition.disjoint_unionOf_unionOf (K K' : Fin m → Prop) :
    Disjoint (CS.unionOf B K) (CS.unionOf B K') ↔ ∀ l, ¬ (K l ∧ K' l) := by
  refine ⟨fun h l hl => ?_, fun h => disjoint_left.2 fun x hx hx' => ?_⟩
  · obtain ⟨x, hx⟩ := hP.nonempty l
    exact disjoint_left.1 h ((hP.mem_unionOf hx).2 hl.1) ((hP.mem_unionOf hx).2 hl.2)
  · obtain ⟨l, hl⟩ := hP.cover x
    exact h l ⟨(hP.mem_unionOf hl).1 hx, (hP.mem_unionOf hl).1 hx'⟩

/-- `X_0 ∪ ⋯ ∪ X_i` is nonempty. -/
private theorem CS.IsPartition.lower_nonempty (i : ℕ) : (lowerUnion B i).Nonempty :=
  CS.lowerUnion_eq (B := B) i ▸ hP.nonempty_unionOf (K := fun l : Fin m => l.val ≤ i) (l := 0) (by simp)

omit [NeZero m] in
/-- `X_{i+1} ∪ ⋯ ∪ X_{m-1}` is nonempty for `i + 1 < m`. -/
private theorem CS.IsPartition.lower_compl_nonempty {i : ℕ} (hi : i + 1 < m) : (lowerUnion B i)ᶜ.Nonempty := by
  rw [CS.lowerUnion_eq, hP.compl_unionOf]
  exact hP.nonempty_unionOf (l := ⟨m - 1, by omega⟩) (by simp only; omega)

/-- `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}` is nonempty. -/
private theorem CS.IsPartition.upper_nonempty (j : ℕ) : (upperUnion B j).Nonempty :=
  CS.upperUnion_eq (B := B) j ▸ hP.nonempty_unionOf (K := fun l : Fin m => l.val = 0 ∨ j < l.val) (l := 0) (by simp)

omit [NeZero m] in
/-- `X_1 ∪ ⋯ ∪ X_j` is nonempty for `j ≥ 1`. -/
private theorem CS.IsPartition.upper_compl_nonempty {j : ℕ} (hj : 1 ≤ j) (hm : 2 ≤ m) :
    (upperUnion B j)ᶜ.Nonempty := by
  rw [CS.upperUnion_eq, hP.compl_unionOf]
  exact hP.nonempty_unionOf (l := ⟨1, by omega⟩) (by simp only; omega)

omit [NeZero m] in
/-- A split `X_0 ∪ ⋯ ∪ X_i | ⋯` and a split `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1} | X_j ∪ ⋯ ∪ X_1` are incompatible exactly when
`i < j`: the four intersections of their sides contain `X_0`, `X_1`, `X_{m-1}` and, when `i < j`, `X_{i+1}`. -/
private theorem CS.IsPartition.not_compatible_iff (hm4 : 4 ≤ m) {i j : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j)
    (hj' : j ≤ m - 2) {s s' : Split X} (hs : lowerUnion B i ∈ s.val) (hs' : upperUnion B j ∈ s'.val) :
    ¬ s.Compatible s' ↔ i < j := by
  unfold Split.Compatible
  rw [CS.val_eq hs, CS.val_eq hs', CS.lowerUnion_eq, CS.upperUnion_eq, hP.compl_unionOf, hP.compl_unionOf]
  simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, hP.disjoint_unionOf_unionOf]
  constructor
  · intro hnc
    by_contra hij
    exact hnc (Or.inr (Or.inr fun l hl => by omega))
  · intro hij hc
    rcases hc with (hc | hc) | hc | hc
    · exact hc ⟨0, by omega⟩ (by simp)
    · exact hc ⟨1, by omega⟩ (by simp only; omega)
    · exact hc ⟨m - 1, by omega⟩ (by simp only; omega)
    · exact hc ⟨i + 1, by omega⟩ (by simp only; omega)

omit [NeZero m] in
/-- A union of two blocks or more has at least two taxa. -/
private theorem CS.IsPartition.two_le_card {K : Fin m → Prop} {l l' : Fin m} (hl : K l) (hl' : K l') (hne : l ≠ l') :
    2 ≤ (CS.unionOf B K).card := by
  obtain ⟨x, hx⟩ := hP.nonempty l
  obtain ⟨y, hy⟩ := hP.nonempty l'
  have hxy : x ≠ y := fun h => hne (hP.eq_of_mem hx (h ▸ hy))
  exact one_lt_card.2 ⟨x, (hP.mem_unionOf hx).2 hl, y, (hP.mem_unionOf hy).2 hl', hxy⟩

omit [NeZero m] in
/-- Both sides of a split `X_0 ∪ ⋯ ∪ X_i | X_{i+1} ∪ ⋯ ∪ X_{m-1}`, `1 ≤ i ≤ m - 3`, have at least two taxa. -/
private theorem CS.IsPartition.two_le_card_lower {i : ℕ} (hi : 1 ≤ i) (hi' : i + 3 ≤ m) {s : Split X}
    (hs : lowerUnion B i ∈ s.val) : ∀ A ∈ s.val, 2 ≤ A.card := by
  intro A hA
  rcases (CS.mem_iff hs).1 hA with rfl | rfl
  · rw [CS.lowerUnion_eq]
    exact hP.two_le_card (l := ⟨0, by omega⟩) (l' := ⟨1, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
      (Fin.ne_of_val_ne (by dsimp only; omega))
  · rw [CS.lowerUnion_eq, hP.compl_unionOf]
    exact hP.two_le_card (l := ⟨m - 2, by omega⟩) (l' := ⟨m - 1, by omega⟩) (by dsimp only; omega)
      (by dsimp only; omega) (Fin.ne_of_val_ne (by dsimp only; omega))

omit [NeZero m] in
/-- Both sides of a split `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1} | X_j ∪ ⋯ ∪ X_1`, `2 ≤ j ≤ m - 2`, have at least two taxa. -/
private theorem CS.IsPartition.two_le_card_upper {j : ℕ} (hj : 2 ≤ j) (hj' : j + 2 ≤ m) {s : Split X}
    (hs : upperUnion B j ∈ s.val) : ∀ A ∈ s.val, 2 ≤ A.card := by
  intro A hA
  rcases (CS.mem_iff hs).1 hA with rfl | rfl
  · rw [CS.upperUnion_eq]
    exact hP.two_le_card (l := ⟨0, by omega⟩) (l' := ⟨m - 1, by omega⟩) (by dsimp only; omega)
      (by dsimp only; omega) (Fin.ne_of_val_ne (by dsimp only; omega))
  · rw [CS.upperUnion_eq, hP.compl_unionOf]
    exact hP.two_le_card (l := ⟨1, by omega⟩) (l' := ⟨2, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
      (Fin.ne_of_val_ne (by dsimp only; omega))

omit [NeZero m] in
/-- A split with the side `⋃_{K} X_l` separates `X_i` from `X_j` exactly when `K` holds at one of `i`, `j` only. -/
private theorem CS.IsPartition.sep_iff {K : Fin m → Prop} {s : Split X} (hs : CS.unionOf B K ∈ s.val) (i j : Fin m) :
    (∃ A ∈ s.val, B i ⊆ A ∧ Disjoint (B j) A) ↔ (K i ∧ ¬ K j) ∨ (¬ K i ∧ K j) := by
  rw [CS.val_eq hs, hP.compl_unionOf]
  simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, hP.subset_unionOf_iff,
    hP.disjoint_unionOf_iff, not_not]

end Sides

/-! ### Walks and parent choices -/

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The last step of a walk joins its arc to the end. -/
private theorem CS.joins_of_walk {u w v : V} {e : E} {l : List (E × V)} (hw : N.IsWalk u (l ++ [(e, v)]) w) :
    ∃ a, N.Joins e a v := by
  induction l generalizing u with
  | nil => exact ⟨u, hw.1⟩
  | cons s l ih => exact ih hw.2

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Whether an arc is left out by a parent choice depends only on the choice at its target. -/
private theorem CS.mem_deletedArcs_congr {c c' : N.ParentChoice} {f : E}
    (h : ∀ w : {v : V // v ≠ N.root}, w.val = N.graph.target f → c w = c' w) :
    f ∈ N.deletedArcs c ↔ f ∈ N.deletedArcs c' :=
  forall_congr' fun hf => by rw [h ⟨_, hf⟩ rfl]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A parent choice keeping a given arc. -/
private theorem CS.exists_choice_keeping (hN : N.IsPhylogenetic) (k : E) :
    ∃ c : N.ParentChoice, k ∉ N.deletedArcs c := by
  obtain ⟨c₀⟩ := nonempty_parentChoice hN
  let c : N.ParentChoice := fun w => if hw : w.val = N.graph.target k then ⟨k, hw.symm⟩ else c₀ w
  refine ⟨c, fun hk => hk (target_ne_root hN k) ?_⟩
  simp [c]

/-! ### Quartet weights on a tree -/

omit [Fintype E] in
/-- Two splits on the tree of a parent choice are compatible. -/
private theorem CS.compatible_of_mem_splitsOf (hN : N.IsPhylogenetic) {c : N.ParentChoice} {s s' : Split X}
    (hs : s ∈ splitsOf (N.displayedSides c)) (hs' : s' ∈ splitsOf (N.displayedSides c)) : s.Compatible s' := by
  obtain ⟨A, hA, -⟩ := (mem_filter.1 hs).2
  obtain ⟨x, -⟩ := CS.nonempty hA
  have : Nonempty X := ⟨x⟩
  exact CS.compatible_of_tree (isUnrootedTree_displayedSides hN c) hs hs'

/-- On a tree, a side with at least two taxa contributes at least `1` to the quartet weight: it has at least two child
sides. -/
private theorem CS.one_le_childSum {T : Finset (Finset X)} (hT : IsUnrootedTree T) {A : Finset X} (hA : A ∈ T)
    (h2 : 2 ≤ A.card) : 1 ≤ ∑ p ∈ (childSides T A).powersetCard 2, ∏ B ∈ p, (B.card : ℝ) := by
  have hF := hT.isSplitFamily (hT.two_le_card_of_mem hA)
  have hchild : ∀ x ∈ A, ∃ C ∈ childSides T A, x ∈ C := by
    intro x hx
    have hxA : {x} ⊂ A := Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 hx, fun h => by
      rw [← h, card_singleton] at h2
      omega⟩
    have hne : (T.filter fun C => x ∈ C ∧ C ⊂ A).Nonempty :=
      ⟨{x}, mem_filter.2 ⟨hF.singleton_mem x, mem_singleton_self x, hxA⟩⟩
    obtain ⟨C, hC, hmax⟩ := exists_max_image _ card hne
    obtain ⟨hCT, hxC, hCA⟩ := mem_filter.1 hC
    refine ⟨C, mem_filter.2 ⟨hCT, hCA, fun ⟨D, hDT, hCD, hDA⟩ => ?_⟩, hxC⟩
    exact absurd (card_lt_card hCD) (not_lt.2 (hmax D (mem_filter.2 ⟨hDT, hCD.subset hxC, hDA⟩)))
  obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < A.card)
  obtain ⟨C, hC, hxC⟩ := hchild x hx
  obtain ⟨y, hyA, hyC⟩ := exists_of_ssubset (mem_filter.1 hC).2.1
  obtain ⟨D, hD, hyD⟩ := hchild y hyA
  have hCD : C ≠ D := fun h => hyC (h ▸ hyD)
  have hmem : {C, D} ∈ (childSides T A).powersetCard 2 :=
    mem_powersetCard.2 ⟨insert_subset hC (singleton_subset_iff.2 hD), card_pair hCD⟩
  have hle : ∏ B ∈ ({C, D} : Finset (Finset X)), (B.card : ℝ) ≤
      ∑ p ∈ (childSides T A).powersetCard 2, ∏ B ∈ p, (B.card : ℝ) :=
    single_le_sum (f := fun p : Finset (Finset X) => ∏ B ∈ p, (B.card : ℝ))
      (fun p _ => prod_nonneg fun B _ => Nat.cast_nonneg B.card) hmem
  rw [prod_pair hCD] at hle
  have hC1 : (1 : ℝ) ≤ C.card := by exact_mod_cast card_pos.2 ⟨x, hxC⟩
  have hD1 : (1 : ℝ) ≤ D.card := by exact_mod_cast card_pos.2 ⟨y, hyD⟩
  nlinarith

/-- Quartet weights are nonnegative. -/
private theorem CS.treeQuartetWeight_nonneg (T : Finset (Finset X)) (s : Split X) : 0 ≤ treeQuartetWeight T s := by
  unfold treeQuartetWeight
  split_ifs
  · exact sum_nonneg fun A _ => sum_nonneg fun p _ => prod_nonneg fun B _ => Nat.cast_nonneg _
  · exact le_rfl

/-- On a tree displaying a split whose sides have at least two taxa each, the quartet weight of the split is at least
`2`. -/
private theorem CS.two_le_treeQuartetWeight {T : Finset (Finset X)} (hT : IsUnrootedTree T) {s : Split X}
    (hs : s ∈ splitsOf T) (h2 : ∀ A ∈ s.val, 2 ≤ A.card) : 2 ≤ treeQuartetWeight T s := by
  obtain ⟨A, hA, hAT⟩ := (mem_filter.1 hs).2
  have hne : A ≠ Aᶜ := fun h => by
    obtain ⟨x, hx⟩ := CS.nonempty hA
    have hx' := hx
    rw [h, mem_compl] at hx'
    exact hx' hx
  unfold treeQuartetWeight
  split_ifs with hc
  swap
  · exact absurd ⟨A, hA, hAT⟩ hc
  rw [CS.val_eq hA, sum_pair hne]
  have h₁ := CS.one_le_childSum hT hAT (h2 A hA)
  have h₂ := CS.one_le_childSum hT (hT.compl_mem hAT) (h2 _ (CS.compl_mem hA))
  linarith

section Lemma32

variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V} (hC : IsMinusCycle N h)
  {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m) {b : Fin m → V} {P : Fin m → List (E × V)}
  {t : Fin m → E} (hO : CycleOrder N h m b P t)
include hN hBin hLevel hC hm h4 hO

omit [DecidableEq X] hm h4 in
/-- The last arc `t (m - 1)` of the cycle enters its hybrid node. -/
private theorem CS.target_last : N.graph.target (t (-1)) = h := by
  have hw := hO.walk (-1)
  rw [neg_add_cancel, hO.base] at hw
  obtain ⟨a, ha⟩ := CS.joins_of_walk hw
  rcases ha with ⟨-, ht⟩ | ⟨hs, -⟩
  · exact ht
  · exfalso
    obtain ⟨eh, -, hehu, hehb⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hC.1
    exact (hO.arc_last (-1)).1 (hehu _ hs ▸ hehb)

omit [DecidableEq X] hm h4 in
/-- The other arc into the hybrid node. -/
private theorem CS.exists_other : ∃ k, k ≠ t (-1) ∧ N.graph.target k = h ∧
    ∀ f, N.graph.target f = h → f = t (-1) ∨ f = k := by
  have h2 := (indegree_eq_two_of_degree_le_three hN hC.1 (degree_le_three_of_isBinary hN hBin h)).1
  rw [DirectedMultigraph.indegree, Set.ncard_eq_two] at h2
  obtain ⟨x, y, hxy, hset⟩ := h2
  have hmem : ∀ f, N.graph.target f = h ↔ f = x ∨ f = y := fun f => by
    have := Set.ext_iff.1 hset f
    simpa using this
  rcases (hmem _).1 (CS.target_last hN hBin hLevel hC hO) with hx | hy
  · refine ⟨y, fun h' => hxy (hx.symm.trans h'.symm), (hmem y).2 (Or.inr rfl), fun f hf => ?_⟩
    rw [hx]
    exact (hmem f).1 hf
  · refine ⟨x, fun h' => hxy (h'.trans hy), (hmem x).2 (Or.inl rfl), fun f hf => ?_⟩
    rw [hy]
    exact ((hmem f).1 hf).symm

omit hm in
/-- **Lemma 32** (`lem:cyclesplits`), the cycle splits: "the cycle splits in `𝒮(N⁻)` arising from edges in `C` are
`X_0 ∪ X_1 ∪ ⋯ ∪ X_i | X_{i+1} ∪ ⋯ ∪ X_{m-1}`, `1 ≤ i ≤ m - 3`, and `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1} | X_j ∪ ⋯ ∪ X_1`,
`2 ≤ j ≤ m - 2`" (lines 1480-1493). Also the `X_i` partition `X`, and `X_0` holds the taxa below the hybrid node.

The paper gives no proof (lines 1463-1467). By `exists_inducesCycleEdge_iff`, the cycle edges that a parent choice
induces on `C` give the splits (eq:s1) when it deletes the hybrid edge `t (m - 1)`, and the splits (eq:s2) when it keeps
it; both kinds of parent choices exist, since the hybrid node has two parents. -/
theorem lemma32_splits (s : Split X) :
    IsCycleSplitAt N h s ↔
      (∃ i, 1 ≤ i ∧ i ≤ m - 3 ∧ lowerUnion (fun l => cycleBlock N h (b l)) i ∈ s.val) ∨
        ∃ j, 2 ≤ j ∧ j ≤ m - 2 ∧ upperUnion (fun l => cycleBlock N h (b l)) j ∈ s.val := by
  have key := fun c => exists_inducesCycleEdge_iff hN hBin hLevel hC h4 hO c s
  constructor
  · rintro ⟨c, e, he, hind⟩
    rcases (key c).1 ⟨e, he, hind⟩ with ⟨-, h1⟩ | ⟨-, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · obtain ⟨k, hk, hkt, -⟩ := CS.exists_other hN hBin hLevel hC hO
      obtain ⟨c, hc⟩ := CS.exists_choice_keeping hN k
      have hdel : t (-1) ∈ N.deletedArcs c := by
        by_contra hkeep
        exact hk (eq_of_notMem_deletedArcs hN hkeep hc
          ((CS.target_last hN hBin hLevel hC hO).trans hkt.symm)).symm
      exact ⟨c, (key c).2 (Or.inl ⟨hdel, h1⟩)⟩
    · obtain ⟨c, hc⟩ := CS.exists_choice_keeping hN (t (-1))
      exact ⟨c, (key c).2 (Or.inr ⟨hc, h2⟩)⟩

omit [DecidableEq X] hm h4 in
/-- **Lemma 32** (`lem:cyclesplits`), the blocks: the `X_i` are nonempty, pairwise disjoint, cover `X`, and `X_0` is the
set of taxa below the hybrid node.

The paper gives no proof. `X_i` holds the taxa attached to the cycle at `b i`: every taxon has one attachment
(`exists_isAttachment`, `Quartet.IsAttachment.eq_of_isAttachment`), which is one of the `b i`, and the taxa attached at
the hybrid node are those below it, the node attaching them through its out-arc. The statement holds for a cycle of
any size, with any order `b` of its attachments: it does not need the size `m ≥ 4` of the lemma. -/
theorem lemma32_blocks :
    (∀ i, (cycleBlock N h (b i)).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (cycleBlock N h (b i)) (cycleBlock N h (b j))) ∧
      (∀ x, ∃ i, x ∈ cycleBlock N h (b i)) ∧
      ∀ x, x ∈ cycleBlock N h (b 0) ↔ N.graph.Reaches h (N.leaf x) := by
  have hh₂ := hC.1
  have hx : ∀ x, ¬ N.graph.blobSetoid h (N.leaf x) := leaf_not_sameBlob hN .refl hh₂
  refine ⟨fun i => ?_, fun i j hij => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := (hO.attach (b i)).2 ⟨i, rfl⟩
    exact ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  · refine disjoint_left.2 fun x hxi hxj => hij (hO.inj ?_)
    exact Quartet.IsAttachment.eq_of_isAttachment (hx x) (mem_filter.1 hxi).2 (mem_filter.1 hxj).2
  · obtain ⟨u, hu⟩ := exists_isAttachment hN (hx x)
    obtain ⟨i, rfl⟩ := (hO.attach u).1 ⟨x, hu⟩
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hu⟩⟩
  · simp only [cycleBlock, mem_filter, mem_univ, true_and, hO.base]
    refine ⟨fun hatt => ?_, Quartet.isAttachment_of_below hN hBin hLevel hh₂⟩
    by_contra hr
    exact Quartet.IsAttachment.ne_of_not_below hN hBin hLevel hh₂ hatt hr rfl

omit [DecidableEq X] hm h4 in
/-- The blocks `X_i` partition the taxa. -/
private theorem CS.part : CS.IsPartition fun l => cycleBlock N h (b l) :=
  have hB := lemma32_blocks hN hBin hLevel hC hO
  ⟨hB.1, hB.2.1, hB.2.2.1⟩

omit hm in
/-- The cycle edges that a parent choice induces on the cycle depend only on the arc it keeps at the hybrid node. -/
private theorem CS.induces_congr {c c' : N.ParentChoice} (hcc : t (-1) ∈ N.deletedArcs c ↔ t (-1) ∈ N.deletedArcs c')
    {s : Split X} (hs : ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c e s) :
    ∃ e ∈ N.graph.blobArcs h, InducesCycleEdge N c' e s := by
  rw [exists_inducesCycleEdge_iff hN hBin hLevel hC h4 hO] at hs ⊢
  rwa [← hcc]

/-- The splits (eq:s1) are on the trees of the parent choices that delete `t (m - 1)`. -/
private theorem CS.lower_mem_splitsOf {c : N.ParentChoice} (hc : t (-1) ∈ N.deletedArcs c) {i : ℕ} (hi : 1 ≤ i)
    (hi' : i ≤ m - 3) {s : Split X} (hs : lowerUnion (fun l => cycleBlock N h (b l)) i ∈ s.val) :
    s ∈ splitsOf (N.displayedSides c) :=
  (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).2 (Or.inr ⟨h, mem_filter.2 ⟨mem_univ _, hC, hm ▸ h4⟩,
    (exists_inducesCycleEdge_iff hN hBin hLevel hC h4 hO c s).2 (Or.inl ⟨hc, i, hi, hi', hs⟩)⟩)

/-- The splits (eq:s2) are on the trees of the parent choices that keep `t (m - 1)`. -/
private theorem CS.upper_mem_splitsOf {c : N.ParentChoice} (hc : t (-1) ∉ N.deletedArcs c) {j : ℕ} (hj : 2 ≤ j)
    (hj' : j ≤ m - 2) {s : Split X} (hs : upperUnion (fun l => cycleBlock N h (b l)) j ∈ s.val) :
    s ∈ splitsOf (N.displayedSides c) :=
  (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).2 (Or.inr ⟨h, mem_filter.2 ⟨mem_univ _, hC, hm ▸ h4⟩,
    (exists_inducesCycleEdge_iff hN hBin hLevel hC h4 hO c s).2 (Or.inr ⟨hc, j, hj, hj', hs⟩)⟩)

/-- **Lemma 32** (`lem:cyclesplits`), the weights, corrected: each cycle split of `C` is a split of exactly `2^{k-1}`
trees of the grove. The paper says "all with `ω_{N⁻}(s) = 2^{k-1}`" (line 1494); that is the number of trees of the
grove on which `s` is.

The paper gives no proof. A split (eq:s1) is on the trees of the parent choices that keep the hybrid edge other than
`t (m - 1)` (`exists_inducesCycleEdge_iff`), and on no other tree: the tree of a parent choice keeping `t (m - 1)` has
the split (eq:s2) with `j = m - 2`, which is incompatible with it, while the splits of a tree are compatible. Likewise
a split (eq:s2) is on the trees of the parent choices keeping `t (m - 1)`. `card_grove_keep` counts these trees. -/
theorem lemma32_card {s : Split X} (hs : IsCycleSplitAt N h s) :
    ((grove N).filter fun T => s ∈ splitsOf T).card = 2 ^ ((bigCycles N).card - 1) := by
  have hP := CS.part hN hBin hLevel hC hO
  have hbig : h ∈ bigCycles N := mem_filter.2 ⟨mem_univ _, hC, hm ▸ h4⟩
  obtain ⟨k, hk, hkt, hkall⟩ := CS.exists_other hN hBin hLevel hC hO
  have htl := CS.target_last hN hBin hLevel hC hO
  -- a parent choice keeps exactly one of `t (m - 1)` and `k`
  have hdel : ∀ c : N.ParentChoice, t (-1) ∈ N.deletedArcs c ↔ k ∉ N.deletedArcs c := fun c => by
    refine ⟨fun hd hkd => ?_, fun hkk => ?_⟩
    · have hne : h ≠ N.root := htl ▸ target_ne_root hN (t (-1))
      have hch := notMem_deletedArcs_choice c ⟨h, hne⟩
      rcases hkall _ (c ⟨h, hne⟩).property with he | he
      · rw [he] at hch
        exact hch hd
      · rw [he] at hch
        exact hch hkd
    · by_contra hd
      exact hk (eq_of_notMem_deletedArcs hN hkk hd (hkt.trans htl.symm))
  rcases (lemma32_splits hN hBin hLevel hC h4 hO s).1 hs with ⟨i, hi, hi', hsi⟩ | ⟨j, hj, hj', hsj⟩
  · -- the trees with `s` are those of the parent choices keeping `k`
    rw [← card_grove_keep hN hBin hLevel hbig hkt]
    congr 1
    refine filter_congr fun T hT => ?_
    obtain ⟨c₀, -, rfl⟩ := mem_image.1 hT
    constructor
    · intro hsT
      refine ⟨c₀, rfl, fun hkd => ?_⟩
      -- otherwise `X_0 ∪ X_{m-1} | X_{m-2} ∪ ⋯ ∪ X_1`, incompatible with `s`, is on the same tree
      have hkeep : t (-1) ∉ N.deletedArcs c₀ := fun hd => (hdel c₀).1 hd hkd
      have hs' := CS.mem_mk (hP.upper_nonempty (m - 2)) (hP.upper_compl_nonempty (by omega) (by omega))
      exact (hP.not_compatible_iff h4 hi (by omega) le_rfl hsi hs').2 (by omega)
        (CS.compatible_of_mem_splitsOf hN hsT (CS.upper_mem_splitsOf hN hBin hLevel hC hm h4 hO hkeep (by omega)
          le_rfl hs'))
    · rintro ⟨c, hc, hkc⟩
      rw [hc]
      exact CS.lower_mem_splitsOf hN hBin hLevel hC hm h4 hO ((hdel c).2 hkc) hi hi' hsi
  · -- the trees with `s` are those of the parent choices keeping `t (m - 1)`
    rw [← card_grove_keep hN hBin hLevel hbig htl]
    congr 1
    refine filter_congr fun T hT => ?_
    obtain ⟨c₀, -, rfl⟩ := mem_image.1 hT
    constructor
    · intro hsT
      refine ⟨c₀, rfl, fun hd => ?_⟩
      -- otherwise `X_0 ∪ X_1 | X_2 ∪ ⋯ ∪ X_{m-1}`, incompatible with `s`, is on the same tree
      have hs' := CS.mem_mk (hP.lower_nonempty 1) (hP.lower_compl_nonempty (by omega))
      exact (hP.not_compatible_iff h4 le_rfl hj hj' hs' hsj).2 (by omega)
        (CS.compatible_of_mem_splitsOf hN (CS.lower_mem_splitsOf hN hBin hLevel hC hm h4 hO hd le_rfl (by omega) hs')
          hsT)
    · rintro ⟨c, hc, hkc⟩
      rw [hc]
      exact CS.upper_mem_splitsOf hN hBin hLevel hC hm h4 hO hkc hj hj' hsj

/-- **Lemma 32, the printed weight is false**: each cycle split of a cycle of size at least `4` has `ω_{N⁻}(s) > 2^{k-1}`,
since its quartet weight is at least `2` on each of the `2^{k-1}` trees that display it (`lemma32_card`). On such a tree
each side of `s` has at least two taxa, so it has at least two child sides (`Nanuq.childSides`), and contributes at
least `1`. -/
theorem lemma32_weight_gt {s : Split X} (hs : IsCycleSplitAt N h s) :
    (2 : ℝ) ^ ((bigCycles N).card - 1) < omegaMinus N s := by
  have hP := CS.part hN hBin hLevel hC hO
  have hcard := lemma32_card hN hBin hLevel hC hm h4 hO hs
  have hsides : ∀ A ∈ s.val, 2 ≤ A.card := by
    rcases (lemma32_splits hN hBin hLevel hC h4 hO s).1 hs with ⟨i, hi, hi', hsi⟩ | ⟨j, hj, hj', hsj⟩
    · exact hP.two_le_card_lower hi (by omega) hsi
    · exact hP.two_le_card_upper hj (by omega) hsj
  have h2 : ∀ T ∈ (grove N).filter fun T => s ∈ splitsOf T, (2 : ℝ) ≤ treeQuartetWeight T s := by
    intro T hT
    obtain ⟨hTg, hsT⟩ := mem_filter.1 hT
    obtain ⟨c, -, rfl⟩ := mem_image.1 hTg
    obtain ⟨A, hA, -⟩ := (mem_filter.1 hsT).2
    obtain ⟨x, -⟩ := CS.nonempty hA
    have : Nonempty X := ⟨x⟩
    exact CS.two_le_treeQuartetWeight (isUnrootedTree_displayedSides hN c) hsT hsides
  have hpos : (0 : ℝ) < 2 ^ ((bigCycles N).card - 1) := by positivity
  calc (2 : ℝ) ^ ((bigCycles N).card - 1)
      < ∑ _T ∈ (grove N).filter (fun T => s ∈ splitsOf T), (2 : ℝ) := by
        rw [sum_const, hcard, nsmul_eq_mul]
        push_cast
        linarith
    _ ≤ ∑ T ∈ (grove N).filter (fun T => s ∈ splitsOf T), treeQuartetWeight T s := sum_le_sum h2
    _ ≤ ∑ T ∈ grove N, treeQuartetWeight T s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => CS.treeQuartetWeight_nonneg T s
    _ = omegaMinus N s := rfl

/-- **Lemma 32** (`lem:cyclesplits`), compatibility: "Those splits of the form (eq:s1) (respectively (eq:s2)) are
compatible with all others of that form. Splits of the form (eq:s1) are incompatible with those of the form (eq:s2).
Splits of the form (eq:s1) or (eq:s2) are compatible with all other elements of `𝒮(N⁻)`" (lines 1494-1499). The second
sentence is true only for `i < j`: the split `X_0 ∪ ⋯ ∪ X_i | ⋯` is incompatible with
`X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1} | X_j ∪ ⋯ ∪ X_1` exactly when `i < j`, since for `j ≤ i` the side `X_1 ∪ ⋯ ∪ X_j` lies in
`X_0 ∪ ⋯ ∪ X_i` (`lemma32_printed_false`).

The paper gives no proof. The sides of the first three parts are unions of consecutive blocks: the sides
`X_0 ∪ ⋯ ∪ X_i` are nested, and so are the sides `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}`. For two splits, one of each kind, the
four intersections of their sides contain `X_0`, `X_1`, `X_{m-1}` and, when `i < j`, `X_{i+1}`; when `j ≤ i` the
fourth is empty. The last part is the argument of Lemma 27 (lines 1289-1297): a split of `𝒮(N⁻)` that is not a cycle
split of `C` is a cut split, on every tree of the grove, or a cycle split of another cycle; then the parent choice that
agrees at the hybrid node of `C` with one giving `s`, and elsewhere with one giving `s'`, has both on its tree, and the
splits of a tree are compatible. -/
theorem lemma32_compatible :
    (∀ i i', 1 ≤ i → i ≤ m - 3 → 1 ≤ i' → i' ≤ m - 3 → ∀ s s' : Split X,
      lowerUnion (fun l => cycleBlock N h (b l)) i ∈ s.val →
        lowerUnion (fun l => cycleBlock N h (b l)) i' ∈ s'.val → s.Compatible s') ∧
    (∀ j j', 2 ≤ j → j ≤ m - 2 → 2 ≤ j' → j' ≤ m - 2 → ∀ s s' : Split X,
      upperUnion (fun l => cycleBlock N h (b l)) j ∈ s.val →
        upperUnion (fun l => cycleBlock N h (b l)) j' ∈ s'.val → s.Compatible s') ∧
    (∀ i j, 1 ≤ i → i ≤ m - 3 → 2 ≤ j → j ≤ m - 2 → ∀ s s' : Split X,
      lowerUnion (fun l => cycleBlock N h (b l)) i ∈ s.val →
        upperUnion (fun l => cycleBlock N h (b l)) j ∈ s'.val → (¬ s.Compatible s' ↔ i < j)) ∧
    ∀ s s' : Split X, IsCycleSplitAt N h s → s' ∈ minusSplits N → ¬ IsCycleSplitAt N h s' → s.Compatible s' := by
  have hP := CS.part hN hBin hLevel hC hO
  refine ⟨fun i i' _ _ _ _ s s' hs hs' => ?_, fun j j' _ _ _ _ s s' hs hs' => ?_,
    fun i j hi _ hj hj' s s' hs hs' => hP.not_compatible_iff h4 hi hj hj' hs hs', fun s s' hs hs' hns' => ?_⟩
  · rcases le_total i i' with hii | hii
    · exact CS.compatible_of_subset hs hs' (CS.lowerUnion_mono hii)
    · exact CS.compatible_of_supset hs hs' (CS.lowerUnion_mono hii)
  · rcases le_total j j' with hjj | hjj
    · exact CS.compatible_of_supset hs hs' (CS.upperUnion_anti hjj)
    · exact CS.compatible_of_subset hs hs' (CS.upperUnion_anti hjj)
  · -- the argument of Lemma 27: `s` and `s'` are on a common tree of the grove
    have hbig : h ∈ bigCycles N := mem_filter.2 ⟨mem_univ _, hC, hm ▸ h4⟩
    obtain ⟨c, hsc⟩ := hs
    have hsT : s ∈ splitsOf (N.displayedSides c) :=
      (mem_splitsOf_displayedSides_iff hN hBin hLevel c s).2 (Or.inr ⟨h, hbig, hsc⟩)
    obtain ⟨T, hT, hs'T⟩ := mem_biUnion.1 hs'
    obtain ⟨c', -, rfl⟩ := mem_image.1 hT
    rcases (mem_splitsOf_displayedSides_iff hN hBin hLevel c' s').1 hs'T with hcut | ⟨h', hh', hs'c'⟩
    · -- a cut split is on every tree of the grove
      exact CS.compatible_of_mem_splitsOf hN hsT
        ((mem_splitsOf_displayedSides_iff hN hBin hLevel c s').2 (Or.inl hcut))
    · -- a cycle split of another cycle: choose the parent at `h` as `c` does, and elsewhere as `c'` does
      have hh'h : h' ≠ h := fun he => hns' ⟨c', he ▸ hs'c'⟩
      let c'' : N.ParentChoice := fun w => if w.val = h then c w else c' w
      have hsT'' : s ∈ splitsOf (N.displayedSides c'') :=
        (mem_splitsOf_displayedSides_iff hN hBin hLevel c'' s).2 (Or.inr ⟨h, hbig,
          CS.induces_congr hN hBin hLevel hC h4 hO (CS.mem_deletedArcs_congr fun w hw => by
            rw [CS.target_last hN hBin hLevel hC hO] at hw
            simp [c'', hw]) hsc⟩)
      obtain ⟨-, hC', h4'⟩ := mem_filter.1 hh'
      obtain ⟨m', hm'0, b', P', t', hm', hO'⟩ := exists_cycleOrder hN hBin hLevel hC'
      have hs'T'' : s' ∈ splitsOf (N.displayedSides c'') :=
        (mem_splitsOf_displayedSides_iff hN hBin hLevel c'' s').2 (Or.inr ⟨h', hh',
          CS.induces_congr hN hBin hLevel hC' (hm' ▸ h4') hO' (CS.mem_deletedArcs_congr fun w hw => by
            rw [CS.target_last hN hBin hLevel hC' hO'] at hw
            simp [c'', hw, hh'h]) hs'c'⟩)
      exact CS.compatible_of_mem_splitsOf hN hsT'' hs'T''

omit hm in
/-- **Lemma 32, "Splits of the form (eq:s1) are incompatible with those of the form (eq:s2)", is false for `m ≥ 5`**:
`X_0 ∪ X_1 ∪ X_2 | X_3 ∪ ⋯ ∪ X_{m-1}` and `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_3 | X_2 ∪ X_1` are compatible. -/
theorem lemma32_printed_false (h5 : 5 ≤ m) :
    ∃ s s' : Split X, lowerUnion (fun l => cycleBlock N h (b l)) 2 ∈ s.val ∧
      upperUnion (fun l => cycleBlock N h (b l)) 2 ∈ s'.val ∧ IsCycleSplitAt N h s ∧ IsCycleSplitAt N h s' ∧
      s.Compatible s' := by
  have hP := CS.part hN hBin hLevel hC hO
  have hs := CS.mem_mk (hP.lower_nonempty 2) (hP.lower_compl_nonempty (by omega))
  have hs' := CS.mem_mk (hP.upper_nonempty 2) (hP.upper_compl_nonempty (by omega) (by omega))
  refine ⟨_, _, hs, hs', (lemma32_splits hN hBin hLevel hC h4 hO _).2 (Or.inl ⟨2, by omega, by omega, hs⟩),
    (lemma32_splits hN hBin hLevel hC h4 hO _).2 (Or.inr ⟨2, le_rfl, by omega, hs'⟩), ?_⟩
  by_contra hnc
  exact lt_irrefl 2 ((hP.not_compatible_iff h4 (by omega) le_rfl (by omega) hs hs').1 hnc)

/-- A circular ordering of the blocks `B` for the split system `S`: Definition 11 on the positions of the blocks, each
split having a side that is the union of the blocks at positions `p, …, q`, `q < m - 1`. -/
def IsBlockCircularOrder {m : ℕ} (B : Fin m → Finset X) (S : Set (Split X)) (τ : Fin m ≃ Fin m) : Prop :=
  ∀ s ∈ S, ∃ p q : ℕ, p ≤ q ∧ q + 1 < m ∧
    (univ.filter fun x => ∃ l : Fin m, p ≤ l.val ∧ l.val ≤ q ∧ x ∈ B (τ l)) ∈ s.val

omit hN hBin hLevel hC hm h4 hO in
/-- The rotations and reflections of the positions of `m` blocks. -/
def IsDihedral {m : ℕ} [NeZero m] (τ : Fin m ≃ Fin m) : Prop :=
  ∃ r : Fin m, (∀ l, τ l = l + r) ∨ ∀ l, τ l = r - l

omit hN hBin hLevel hC hm h4 hO in
/-- The positions at which the arrangement `τ` puts the blocks with indices in `K`. -/
private def CS.posSet {m : ℕ} (τ : Fin m ≃ Fin m) (K : Fin m → Prop) : Finset (Fin m) :=
  univ.filter fun l => K (τ l)

omit hN hBin hLevel hC hm h4 hO in
/-- The union of the blocks at the positions `p, …, q` of the arrangement `τ`. -/
private theorem CS.IsPartition.interval_eq {m : ℕ} {B : Fin m → Finset X} (hP : CS.IsPartition B)
    (τ : Fin m ≃ Fin m) (p q : ℕ) :
    (univ.filter fun x => ∃ l : Fin m, p ≤ l.val ∧ l.val ≤ q ∧ x ∈ B (τ l)) =
      CS.unionOf B fun k => p ≤ (τ.symm k).val ∧ (τ.symm k).val ≤ q := by
  ext x
  obtain ⟨k, hx⟩ := hP.cover x
  rw [hP.mem_unionOf hx]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, h1, h2, hxl⟩
    obtain rfl := hP.eq_of_mem hx hxl
    rw [Equiv.symm_apply_apply]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨τ.symm k, h1, h2, by rw [Equiv.apply_symm_apply]; exact hx⟩

omit hN hBin hLevel hC hm h4 hO in
/-- For a circular ordering `τ`, the positions of the blocks of a side of a split have a boundary of at most two
positions. -/
private theorem CS.IsPartition.bd_posSet_le {m : ℕ} [NeZero m] {B : Fin m → Finset X} (hP : CS.IsPartition B)
    {S : Set (Split X)} {τ : Fin m ≃ Fin m} (hτ : IsBlockCircularOrder B S τ) {s : Split X} (hs : s ∈ S)
    {K : Fin m → Prop} (hK : CS.unionOf B K ∈ s.val) : CS.bd (CS.posSet τ K) ≤ 2 := by
  obtain ⟨p, q, hpq, hq, hW⟩ := hτ s hs
  rw [hP.interval_eq] at hW
  rcases (CS.mem_iff hK).1 hW with h | h
  · rw [hP.unionOf_eq_iff] at h
    have : CS.posSet τ K = univ.filter fun l : Fin m => p ≤ l.val ∧ l.val ≤ q := by
      ext l
      have := h (τ l)
      rw [Equiv.symm_apply_apply] at this
      simp only [CS.posSet, mem_filter, mem_univ, true_and, this]
    rw [this]
    exact CS.bd_interval hpq hq
  · rw [hP.compl_unionOf, hP.unionOf_eq_iff] at h
    have : CS.posSet τ K = (univ.filter fun l : Fin m => p ≤ l.val ∧ l.val ≤ q)ᶜ := by
      ext l
      have := h (τ l)
      rw [Equiv.symm_apply_apply] at this
      simp only [CS.posSet, mem_compl, mem_filter, mem_univ, true_and, this, not_not]
    rw [this, CS.bd_compl]
    exact CS.bd_interval hpq hq

omit [Fintype X] [DecidableEq X] hN hBin hLevel hC hm h4 hO in
/-- The positions of `X_i` and `X_{i+1}` are those of the blocks with indices in `K`, when these are `i` and `i + 1`. -/
private theorem CS.pair_eq_posSet {m : ℕ} [NeZero m] (τ : Fin m ≃ Fin m) (i : Fin m) {K : Fin m → Prop}
    (hK : ∀ k, (k = i ∨ k = i + 1) ↔ K k) : ({τ.symm i, τ.symm (i + 1)} : Finset (Fin m)) = CS.posSet τ K := by
  ext l
  simp only [CS.posSet, mem_insert, mem_singleton, mem_filter, mem_univ, true_and, Equiv.eq_symm_apply]
  exact hK (τ l)

omit hm in
/-- **Lemma 32** (`lem:cyclesplits`), the circular ordering: "`(X_0, X_1, X_2, …, X_{m-1})` is the only circular
ordering of the `X_i` consistent with these splits" (lines 1501-1502), the variants by cyclic permutation and inversion
being treated as the same (lines 913-916).

The paper gives no proof. The identity is a circular ordering: each side `X_0 ∪ ⋯ ∪ X_i` is at the positions
`0, …, i`, and each side `X_1 ∪ ⋯ ∪ X_j` at the positions `1, …, j`. Conversely, for a circular ordering the positions
of the blocks of a side form an interval around the circle, with a boundary of at most two positions. The pairs
`X_0 ∪ X_1`, `X_1 ∪ X_2`, `X_{m-2} ∪ X_{m-1}`, `X_{m-1} ∪ X_0` are sides, and each other `X_i ∪ X_{i+1}` is the
intersection of the sides `X_i ∪ ⋯ ∪ X_{m-1}` and `X_1 ∪ ⋯ ∪ X_{i+1}`, whose union misses only `X_0`; by the
submodularity of the boundary, the positions of `X_i` and `X_{i+1}` are neighbours, for every `i`. A permutation of the
circle that keeps neighbours together is a rotation or a reflection. -/
theorem lemma32_order :
    IsBlockCircularOrder (fun l => cycleBlock N h (b l)) {s | IsCycleSplitAt N h s} (Equiv.refl _) ∧
      ∀ τ, IsBlockCircularOrder (fun l => cycleBlock N h (b l)) {s | IsCycleSplitAt N h s} τ → IsDihedral τ := by
  have hP := CS.part hN hBin hLevel hC hO
  have hm2 : 2 ≤ m := by omega
  refine ⟨fun s hs => ?_, fun τ hτ => ?_⟩
  · -- each side `X_0 ∪ ⋯ ∪ X_i` is at the positions `0, …, i`; each side `X_1 ∪ ⋯ ∪ X_j` at the positions `1, …, j`
    beta_reduce
    simp only [hP.interval_eq]
    rcases (lemma32_splits hN hBin hLevel hC h4 hO s).1 hs with ⟨i, hi, hi', hsi⟩ | ⟨j, hj, hj', hsj⟩
    · refine ⟨0, i, Nat.zero_le _, by omega, ?_⟩
      rw [CS.lowerUnion_eq] at hsi
      convert hsi using 1
      exact (hP.unionOf_eq_iff _ _).2 fun l => by simp
    · refine ⟨1, j, by omega, by omega, ?_⟩
      have := CS.compl_mem hsj
      rw [CS.upperUnion_eq, hP.compl_unionOf] at this
      convert this using 1
      exact (hP.unionOf_eq_iff _ _).2 fun l => by simp only [Equiv.refl_symm, Equiv.refl_apply]; omega
  · -- the positions of `X_i` and `X_{i+1}` are neighbours, for every `i`
    have hlow : ∀ k, 1 ≤ k → k ≤ m - 3 → CS.bd (CS.posSet τ fun l => l.val ≤ k) ≤ 2 ∧
        CS.bd (CS.posSet τ fun l => ¬ l.val ≤ k) ≤ 2 := fun k hk hk' => by
      obtain ⟨s, hs⟩ : ∃ s : Split X, lowerUnion (fun l => cycleBlock N h (b l)) k ∈ s.val :=
        ⟨_, CS.mem_mk (hP.lower_nonempty k) (hP.lower_compl_nonempty (by omega))⟩
      have hcs := (lemma32_splits hN hBin hLevel hC h4 hO _).2 (Or.inl ⟨k, hk, hk', hs⟩)
      have hs' := CS.compl_mem hs
      rw [CS.lowerUnion_eq] at hs hs'
      rw [hP.compl_unionOf] at hs'
      exact ⟨hP.bd_posSet_le hτ hcs hs, hP.bd_posSet_le hτ hcs hs'⟩
    have hup : ∀ k, 2 ≤ k → k ≤ m - 2 → CS.bd (CS.posSet τ fun l => l.val = 0 ∨ k < l.val) ≤ 2 ∧
        CS.bd (CS.posSet τ fun l => ¬ (l.val = 0 ∨ k < l.val)) ≤ 2 := fun k hk hk' => by
      obtain ⟨s, hs⟩ : ∃ s : Split X, upperUnion (fun l => cycleBlock N h (b l)) k ∈ s.val :=
        ⟨_, CS.mem_mk (hP.upper_nonempty k) (hP.upper_compl_nonempty (by omega) hm2)⟩
      have hcs := (lemma32_splits hN hBin hLevel hC h4 hO _).2 (Or.inr ⟨k, hk, hk', hs⟩)
      have hs' := CS.compl_mem hs
      rw [CS.upperUnion_eq] at hs hs'
      rw [hP.compl_unionOf] at hs'
      exact ⟨hP.bd_posSet_le hτ hcs hs, hP.bd_posSet_le hτ hcs hs'⟩
    have hadj : ∀ i : Fin m, CS.bd {τ.symm i, τ.symm (i + 1)} ≤ 2 := by
      intro i
      have hv := CS.val_add_one hm2 i
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · rw [CS.pair_eq_posSet τ i (K := fun l => l.val ≤ 1) fun k => by
          simp only [Fin.ext_iff]; split_ifs at hv <;> omega]
        exact (hlow 1 le_rfl (by omega)).1
      by_cases h1 : i.val = 1
      · rw [CS.pair_eq_posSet τ i (K := fun l => ¬ (l.val = 0 ∨ 2 < l.val)) fun k => by
          simp only [Fin.ext_iff]; split_ifs at hv <;> omega]
        exact (hup 2 le_rfl (by omega)).2
      by_cases h2 : i.val = m - 2
      · rw [CS.pair_eq_posSet τ i (K := fun l => ¬ l.val ≤ m - 3) fun k => by
          simp only [Fin.ext_iff]; split_ifs at hv <;> omega]
        exact (hlow (m - 3) (by omega) le_rfl).2
      by_cases h3 : i.val = m - 1
      · rw [CS.pair_eq_posSet τ i (K := fun l => l.val = 0 ∨ m - 2 < l.val) fun k => by
          simp only [Fin.ext_iff]; split_ifs at hv <;> omega]
        exact (hup (m - 2) (by omega) le_rfl).1
      -- `{i, i + 1}` is `{i, …, m - 1} ∩ {1, …, i + 1}`, whose union `{1, …, m - 1}` has the boundary of a point
      have hinter : ({τ.symm i, τ.symm (i + 1)} : Finset (Fin m)) =
          CS.posSet τ (fun l => ¬ l.val ≤ i.val - 1) ∩ CS.posSet τ (fun l => ¬ (l.val = 0 ∨ i.val + 1 < l.val)) := by
        rw [CS.pair_eq_posSet τ i (K := fun l => ¬ l.val ≤ i.val - 1 ∧ ¬ (l.val = 0 ∨ i.val + 1 < l.val)) fun k => by
          simp only [Fin.ext_iff]; split_ifs at hv <;> omega]
        ext l
        simp only [CS.posSet, mem_inter, mem_filter, mem_univ, true_and]
      have hunion : CS.posSet τ (fun l => ¬ l.val ≤ i.val - 1) ∪
          CS.posSet τ (fun l => ¬ (l.val = 0 ∨ i.val + 1 < l.val)) = {τ.symm 0}ᶜ := by
        ext l
        simp only [CS.posSet, mem_union, mem_filter, mem_univ, true_and, mem_compl, mem_singleton,
          Equiv.eq_symm_apply, Fin.ext_iff, Fin.val_zero]
        omega
      have hsub := CS.bd_inter_add_bd_union (CS.posSet τ (fun l => ¬ l.val ≤ i.val - 1))
        (CS.posSet τ (fun l => ¬ (l.val = 0 ∨ i.val + 1 < l.val)))
      rw [← hinter, hunion, CS.bd_compl] at hsub
      have := CS.two_le_bd_singleton hm2 (τ.symm 0)
      have := (hlow (i.val - 1) (by omega) (by omega)).2
      have := (hup (i.val + 1) (by omega) (by omega)).2
      omega
    -- so `τ⁻¹` is a rotation or a reflection, and so is `τ`
    have hne : ∀ i : Fin m, τ.symm i ≠ τ.symm (i + 1) := fun i he =>
      CS.add_one_ne hm2 i (τ.symm.injective he).symm
    rcases CS.dihedral_of_adj (by omega) τ.symm.injective
      (fun i => CS.adj_of_bd_pair hm2 (hne i) (hadj i)) with hr | hr
    · refine ⟨-τ.symm 0, Or.inl fun l => ?_⟩
      have := hr (τ l)
      rw [Equiv.symm_apply_apply] at this
      rw [← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, ← this]
    · refine ⟨τ.symm 0, Or.inr fun l => ?_⟩
      have := hr (τ l)
      rw [Equiv.symm_apply_apply] at this
      rw [eq_sub_iff_add_eq]
      calc τ l + l = τ l + (τ.symm 0 - τ l) := by rw [← this]
        _ = τ.symm 0 := by abel

omit hm in
/-- **Lemma 32** (`lem:cyclesplits`), the counts: "with `X_m = X_0` the number of cycle splits arising from `C` that
separate `X_i` from `X_{i+1}` is `m - 3` if `i = 0, m - 1`, `1` if `i = 1, m - 2`, `2` otherwise" (lines 1502-1509).

The paper gives no proof. The split (eq:s1) with index `k` separates `X_i` from `X_{i+1}` exactly when `i = k` or
`i = m - 1`, the split (eq:s2) with index `k` exactly when `i = k` or `i = 0`, and these splits are pairwise distinct;
the count follows, as in the paper's table. -/
theorem lemma32_count (i : Fin m) :
    (univ.filter fun s : Split X => IsCycleSplitAt N h s ∧
      ∃ A ∈ s.val, cycleBlock N h (b i) ⊆ A ∧ Disjoint (cycleBlock N h (b (i + 1))) A).card =
      if i.val = 0 ∨ i.val = m - 1 then m - 3 else if i.val = 1 ∨ i.val = m - 2 then 1 else 2 := by
  have hP := CS.part hN hBin hLevel hC hO
  have hm2 : 2 ≤ m := by omega
  -- the splits (eq:s1) and (eq:s2) separating `X_i` from `X_{i+1}`, by their indices
  set J₁ := (Icc 1 (m - 3)).filter fun k =>
    (i.val ≤ k ∧ ¬ (i + 1).val ≤ k) ∨ (¬ i.val ≤ k ∧ (i + 1).val ≤ k) with hJ₁
  set J₂ := (Icc 2 (m - 2)).filter fun k =>
    ((i.val = 0 ∨ k < i.val) ∧ ¬ ((i + 1).val = 0 ∨ k < (i + 1).val)) ∨
      (¬ (i.val = 0 ∨ k < i.val) ∧ ((i + 1).val = 0 ∨ k < (i + 1).val)) with hJ₂
  have himage : (univ.filter fun s : Split X => IsCycleSplitAt N h s ∧
      ∃ A ∈ s.val, cycleBlock N h (b i) ⊆ A ∧ Disjoint (cycleBlock N h (b (i + 1))) A).image Subtype.val =
      J₁.image (fun k => ({lowerUnion (fun l => cycleBlock N h (b l)) k,
        (lowerUnion (fun l => cycleBlock N h (b l)) k)ᶜ} : Finset (Finset X))) ∪
      J₂.image (fun k => ({upperUnion (fun l => cycleBlock N h (b l)) k,
        (upperUnion (fun l => cycleBlock N h (b l)) k)ᶜ} : Finset (Finset X))) := by
    ext Q
    simp only [mem_image, mem_union, mem_filter, mem_univ, true_and, mem_Icc, hJ₁, hJ₂]
    constructor
    · rintro ⟨s, ⟨hcs, hsep⟩, rfl⟩
      rcases (lemma32_splits hN hBin hLevel hC h4 hO s).1 hcs with ⟨k, hk, hk', hsk⟩ | ⟨k, hk, hk', hsk⟩
      · rw [CS.lowerUnion_eq] at hsk
        refine Or.inl ⟨k, ⟨⟨hk, hk'⟩, (hP.sep_iff hsk i (i + 1)).1 hsep⟩, ?_⟩
        rw [CS.lowerUnion_eq, CS.val_eq hsk]
      · rw [CS.upperUnion_eq] at hsk
        refine Or.inr ⟨k, ⟨⟨hk, hk'⟩, (hP.sep_iff hsk i (i + 1)).1 hsep⟩, ?_⟩
        rw [CS.upperUnion_eq, CS.val_eq hsk]
    · rintro (⟨k, ⟨⟨hk, hk'⟩, hsep⟩, rfl⟩ | ⟨k, ⟨⟨hk, hk'⟩, hsep⟩, rfl⟩)
      · obtain ⟨s, hs⟩ : ∃ s : Split X, lowerUnion (fun l => cycleBlock N h (b l)) k ∈ s.val :=
          ⟨_, CS.mem_mk (hP.lower_nonempty k) (hP.lower_compl_nonempty (by omega))⟩
        refine ⟨s, ⟨(lemma32_splits hN hBin hLevel hC h4 hO _).2 (Or.inl ⟨k, hk, hk', hs⟩), ?_⟩,
          CS.val_eq hs⟩
        rw [CS.lowerUnion_eq] at hs
        exact (hP.sep_iff hs i (i + 1)).2 hsep
      · obtain ⟨s, hs⟩ : ∃ s : Split X, upperUnion (fun l => cycleBlock N h (b l)) k ∈ s.val :=
          ⟨_, CS.mem_mk (hP.upper_nonempty k) (hP.upper_compl_nonempty (by omega) hm2)⟩
        refine ⟨s, ⟨(lemma32_splits hN hBin hLevel hC h4 hO _).2 (Or.inr ⟨k, hk, hk', hs⟩), ?_⟩,
          CS.val_eq hs⟩
        rw [CS.upperUnion_eq] at hs
        exact (hP.sep_iff hs i (i + 1)).2 hsep
  have hcard : (univ.filter fun s : Split X => IsCycleSplitAt N h s ∧
      ∃ A ∈ s.val, cycleBlock N h (b i) ⊆ A ∧ Disjoint (cycleBlock N h (b (i + 1))) A).card = J₁.card + J₂.card := by
    rw [← card_image_of_injective _ Subtype.val_injective, himage, card_union_of_disjoint, card_image_of_injOn,
      card_image_of_injOn]
    · -- distinct splits (eq:s2)
      intro k hk k' hk' he
      simp only [mem_coe, hJ₂, mem_filter, mem_Icc] at hk hk'
      simp only [CS.upperUnion_eq] at he
      rcases (hP.pair_eq_iff _ _).1 he with he | he
      · have e1 := he ⟨k, by omega⟩
        have e2 := he ⟨k', by omega⟩
        simp only at e1 e2
        omega
      · exact absurd (he 0) (by simp)
    · -- distinct splits (eq:s1)
      intro k hk k' hk' he
      simp only [mem_coe, hJ₁, mem_filter, mem_Icc] at hk hk'
      simp only [CS.lowerUnion_eq] at he
      rcases (hP.pair_eq_iff _ _).1 he with he | he
      · have e1 := he ⟨k, by omega⟩
        have e2 := he ⟨k', by omega⟩
        simp only at e1 e2
        omega
      · exact absurd (he 0) (by simp)
    · -- a split (eq:s1) is not a split (eq:s2)
      refine disjoint_left.2 fun Q hQ hQ' => ?_
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hQ
      obtain ⟨k', hk', he⟩ := mem_image.1 hQ'
      simp only [mem_filter, mem_Icc, hJ₁, hJ₂] at hk hk'
      simp only [CS.lowerUnion_eq, CS.upperUnion_eq] at he
      rcases (hP.pair_eq_iff _ _).1 he with he | he
      · have e1 := he ⟨1, by omega⟩
        simp only at e1
        omega
      · exact absurd (he 0) (by simp)
  rw [hcard]
  have hv := CS.val_add_one hm2 i
  have hi := i.isLt
  split_ifs at hv with hc
  · -- `i < m - 1`: the splits with index `i`
    have h₁ : J₁ = (Icc 1 (m - 3)).filter fun k => k = i.val := filter_congr fun k _ => by rw [hv]; omega
    rw [h₁, filter_eq', apply_ite card, card_singleton, card_empty]
    by_cases h0 : i.val = 0
    · have h₂ : J₂ = Icc 2 (m - 2) := filter_true_of_mem fun k hk => by
        rw [mem_Icc] at hk
        rw [hv]
        omega
      rw [h₂, Nat.card_Icc]
      simp only [mem_Icc]
      split_ifs <;> omega
    · have h₂ : J₂ = (Icc 2 (m - 2)).filter fun k => k = i.val := filter_congr fun k _ => by rw [hv]; omega
      rw [h₂, filter_eq', apply_ite card, card_singleton, card_empty]
      simp only [mem_Icc]
      split_ifs <;> omega
  · -- `i = m - 1`: all the splits (eq:s1), and no split (eq:s2)
    have h₁ : J₁ = Icc 1 (m - 3) := filter_true_of_mem fun k hk => by
      rw [mem_Icc] at hk
      rw [hv]
      omega
    have h₂ : J₂ = ∅ := filter_false_of_mem fun k hk => by
      rw [mem_Icc] at hk
      rw [hv]
      omega
    rw [h₁, h₂, Nat.card_Icc, card_empty]
    split_ifs <;> omega

end Lemma32


end Nanuq
