module

public import Nanuq.Basic.Planar.Bridge.Fan
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The anticlockwise order of directions

The rotation of a drawing at a vertex sends each dart to the next one anticlockwise: the darts at the vertex, sorted
by the arguments of their directions, form a cycle (`List.formPerm`), and each dart goes to the dart at the least
gap anticlockwise from it (`gap_formPerm_le`). Iterating such a rotation sweeps the darts anticlockwise, so its first
return to a set of darts is the next dart of the set anticlockwise (`gap_pow_le`).

## Main results

* `Complex.gap_formPerm_le`: in a list sorted by argument, `formPerm` goes to the least gap anticlockwise.
* `Equiv.Perm.isCycleOn_permCongr_sigmaCongrRight`: permutations of the fibres of a map, cyclic on each fibre, give
  a permutation cyclic on each fibre.
* `Complex.gap_pow_le`: the first return of a rotation to a set is the next element of the set anticlockwise.
-/

@[expose] public noncomputable section

open Set Complex

namespace Complex

/-- Two directions with different arguments: the gaps there and back add up to a full turn. -/
private theorem gap_add_gap {a b : ℂ} (h : arg a ≠ arg b) : gap a b + gap b a = 2 * Real.pi := by
  obtain ⟨k, hk⟩ := exists_gap_eq a b
  obtain ⟨m, hm⟩ := exists_gap_eq b a
  have hab : gap a b ≠ 2 * Real.pi := fun h' => h (arg_eq_of_gap_eq (h'.trans (gap_self a).symm)).symm
  have hba : gap b a ≠ 2 * Real.pi := fun h' => h (arg_eq_of_gap_eq (h'.trans (gap_self b).symm))
  have h1 := gap_pos a b
  have h2 := gap_pos b a
  have h3 := lt_of_le_of_ne (gap_le a b) hab
  have h4 := lt_of_le_of_ne (gap_le b a) hba
  have hsum : gap a b + gap b a - 2 * Real.pi = ((k + m - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  have := Real.int_eq_zero_of_mul_two_pi hsum (by linarith) (by linarith)
  rw [this] at hsum
  simp at hsum
  linarith

/-- In a list sorted by the arguments of the directions `k`, strictly, `formPerm` sends each element to the element at
the least gap anticlockwise from it. -/
theorem gap_formPerm_le {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (k : α → ℂ)
    (hs : l.Pairwise fun a b => arg (k a) < arg (k b)) {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    gap (k a) (k (l.formPerm a)) ≤ gap (k a) (k b) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  rw [List.formPerm_apply_getElem _ hl]
  have hpw := List.pairwise_iff_getElem.1 hs
  have hle : ∀ m m' (hm : m < l.length) (hm' : m' < l.length), m ≤ m' → arg (k l[m]) ≤ arg (k l[m']) := by
    intro m m' hm hm' h
    rcases h.lt_or_eq with h | rfl
    · exact (hpw m m' hm hm' h).le
    · exact le_rfl
  have hb1 := neg_pi_lt_arg (k l[j])
  have hb2 := arg_le_pi (k l[j])
  have hb3 := neg_pi_lt_arg (k l[i])
  have hb4 := arg_le_pi (k l[i])
  unfold gap
  by_cases hi1 : i + 1 < l.length
  · simp only [Nat.mod_eq_of_lt hi1]
    have hA := hpw i (i + 1) hi hi1 (by omega)
    have hb5 := arg_le_pi (k l[i + 1])
    rw [Real.toIocMod_two_pi_of_mem (by linarith) (by linarith)]
    by_cases hij : i < j
    · have := hle (i + 1) j hi1 hj (by omega)
      rw [Real.toIocMod_two_pi_of_mem (by linarith [hpw i j hi hj hij]) (by linarith)]
      linarith
    · have := hle j i hj hi (by omega)
      rw [Real.toIocMod_two_pi_of_mem_neg (by linarith) (by linarith)]
      linarith
  · have hil : i + 1 = l.length := by omega
    simp only [hil, Nat.mod_self]
    have h0 := hle 0 i (by omega) hi (by omega)
    have h0j := hle 0 j (by omega) hj (by omega)
    have hji := hle j i hj hi (by omega)
    have hb5 := neg_pi_lt_arg (k l[0])
    rw [Real.toIocMod_two_pi_of_mem_neg (by linarith) (by linarith),
      Real.toIocMod_two_pi_of_mem_neg (by linarith) (by linarith)]
    linarith

end Complex

namespace Equiv.Perm

/-- Permutations of the fibres of `f`, each cyclic on its fibre, give a permutation of `α` that is cyclic on each
fibre. -/
theorem isCycleOn_permCongr_sigmaCongrRight {α β : Type*} [Finite α] (f : α → β)
    (σ : ∀ b, Equiv.Perm {a // f a = b}) (b : β) (h : ∀ x y : {a // f a = b}, (σ b).SameCycle x y) :
    ((Equiv.sigmaFiberEquiv f).permCongr (Equiv.Perm.sigmaCongrRight σ)).IsCycleOn {a | f a = b} := by
  set ρ := (Equiv.sigmaFiberEquiv f).permCongr (Equiv.Perm.sigmaCongrRight σ)
  have hρ : ∀ (y : α) (hy : f y = b), ρ y = (σ b ⟨y, hy⟩).1 := by
    intro y hy
    subst hy
    rfl
  have hpow : ∀ (n : ℕ) (x : {a // f a = b}), (ρ ^ n) x.1 = ((σ b ^ n) x).1 := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hρ _ ((σ b ^ n) x).2, pow_succ', Equiv.Perm.mul_apply]
  have hfst : ∀ y, f (ρ y) = f y := fun y => (σ (f y) ⟨y, rfl⟩).2
  refine ⟨ρ.bijOn' (fun y hy => (hfst y).trans hy) (fun y hy => ?_), fun x hx y hy => ?_⟩
  · have := hfst (ρ.symm y)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm.trans hy
  · obtain ⟨n, hn⟩ := (h ⟨x, hx⟩ ⟨y, hy⟩).exists_nat_pow_eq
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    have := hpow n ⟨x, hx⟩
    rw [hn] at this
    exact this

end Equiv.Perm

namespace Complex

/-- The rotations sweep anticlockwise: let `r` be cyclic on `s`, sending each `x ∈ s` to the element of `s` at the
least gap anticlockwise from it, the arguments of the directions `κ` being distinct on `s`. The first return of the
orbit of `y ∈ s ∩ K` to `K`, `r ^ k y`, is the element of `s ∩ K` at the least gap anticlockwise from `y`. -/
theorem gap_pow_le {α : Type*} {r : Equiv.Perm α} {s K : Set α} (κ : α → ℂ) (hcyc : r.IsCycleOn s)
    (hinj : ∀ x ∈ s, ∀ z ∈ s, arg (κ x) = arg (κ z) → x = z)
    (hspec : ∀ x ∈ s, ∀ z ∈ s, gap (κ x) (κ (r x)) ≤ gap (κ x) (κ z)) {y : α} (hy : y ∈ s) (hyK : y ∈ K)
    {k : ℕ} (hk : 0 < k) (hmin : ∀ j, 0 < j → j < k → (r ^ j) y ∉ K) {x : α} (hx : x ∈ s) (hxK : x ∈ K) :
    gap (κ y) (κ ((r ^ k) y)) ≤ gap (κ y) (κ x) := by
  set g := fun z => gap (κ y) (κ z) with hg
  have hmem : ∀ n : ℕ, (r ^ n) y ∈ s := by
    intro n
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hcyc.apply_mem_iff.2 ih
  have hgy : g y = 2 * Real.pi := gap_self _
  -- the elements before `r ^ (i + 1) y` anticlockwise from `y` are `r y, …, r ^ i y`
  have Q : ∀ i : ℕ, (∀ j, 1 ≤ j → j ≤ i → (r ^ j) y ≠ y) → ∀ z ∈ s, g z < g ((r ^ (i + 1)) y) →
      ∃ j, 1 ≤ j ∧ j ≤ i ∧ z = (r ^ j) y := by
    intro i
    induction i with
    | zero =>
      intro _ z hz hlt
      exfalso
      have := hspec y hy z hz
      simp only [zero_add, pow_one, hg] at hlt
      linarith
    | succ i ih =>
      intro hne z hz hlt
      set w := (r ^ (i + 1)) y with hw
      have hw' : (r ^ (i + 1 + 1)) y = r w := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hw'] at hlt
      have hws : w ∈ s := hmem _
      have hrws : r w ∈ s := hcyc.apply_mem_iff.2 hws
      have hwy : w ≠ y := hne (i + 1) (by omega) le_rfl
      have hgw : g w < 2 * Real.pi := by
        refine lt_of_le_of_ne (gap_le _ _) fun h => hwy ?_
        exact hinj w hws y hy (arg_eq_of_gap_eq (h.trans hgy.symm))
      have hwy' : gap (κ w) (κ y) = 2 * Real.pi - g w := by
        have := gap_eq_sub (a := κ y) (b := κ w) (c := κ y) (by rw [gap_self]; exact hgw)
        rw [this, gap_self]
      -- the next element after `w` comes later anticlockwise from `y`
      have hnext : g w < g (r w) := by
        by_contra hcon
        push Not at hcon
        rcases hcon.lt_or_eq with hcon | hcon
        · have h1 : gap (κ (r w)) (κ w) = g w - g (r w) := gap_eq_sub hcon
          have hargs : arg (κ w) ≠ arg (κ (r w)) := fun h => by
            have := hinj w hws (r w) hrws h
            rw [← this] at hcon
            exact lt_irrefl _ hcon
          have h2 := gap_add_gap hargs
          have h3 := hspec w hws y hy
          rw [hwy'] at h3
          have hpos : 0 < g (r w) := gap_pos _ _
          linarith
        · have hfix : r w = w := hinj (r w) hrws w hws (arg_eq_of_gap_eq hcon)
          obtain ⟨m, hm⟩ := hcyc.2 hws hy
          apply hwy
          rw [← hm]
          exact (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix m).symm
      rcases lt_trichotomy (g z) (g w) with h | h | h
      · obtain ⟨j, hj1, hj2, rfl⟩ := ih (fun j h1 h2 => hne j h1 (by omega)) z hz h
        exact ⟨j, hj1, by omega, rfl⟩
      · exact ⟨i + 1, by omega, le_rfl, hinj z hz w hws (arg_eq_of_gap_eq h)⟩
      · exfalso
        have h1 : gap (κ w) (κ z) = g z - g w := gap_eq_sub h
        have h2 : gap (κ w) (κ (r w)) = g (r w) - g w := gap_eq_sub hnext
        have := hspec w hws z hz
        linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj1, hj2, rfl⟩ := Q (k - 1) (fun j h1 h2 h => hmin j (by omega) (by omega) (by rw [h]; exact hyK)) x hx
    (by rwa [Nat.sub_add_cancel hk])
  exact hmin j (by omega) (by omega) hxK

end Complex
