module

public import Nanuq.External.BryantMoultonSpillner2007.Kalmanson
public import Mathlib.Tactic.LinearCombination

/-!
# Bryant, Moulton, Spillner 2007: the reduction case (Section 4.1)

The reduction case of the proof of Theorem 4.2: a cluster `x, y, z, c₄, …, c_k` of FINDORDERING is replaced by
`u, v, c₄, …, c_k` with the reduced distance `d'` of (1) of the source (`External.BryantMoulton2004.reduceDist`, which
names `u` and `v` as `x` and `z`).

* `BMS.prop4_3`: **Proposition 4.3**, if `Θ₀` is compatible with `d` and has `x, y, z` as neighbours, then the
  ordering obtained by removing `y` is compatible with `d'`. The source checks Kalmanson's inequalities for `d'`, in
  three cases by the number of the new nodes among the four. Here the reduced distance on the positions of
  `x, z, y₄, …, yₙ` is `α D∘φ₁ + β D∘φ₂ + γ D∘φ₃` (`BMS.dl_reduceDist`), `D` the distance on the positions of
  `x, y, z, y₄, …, yₙ` and the `φ_k` increasing maps of positions sending `x, z` to `x, y`, to `x, z` and to `y, z`;
  the inequalities for `d'` are the combinations with the weights `α, β, γ` of those for `d`, as in the source's
  cases. The characterization of Chepoi and Fichet asks a metric, and the triangle inequality for `d'` follows the
  same way.
* `BMS.prop4_4`: **Proposition 4.4**, the expanded ordering `Θ` of the ordering `Θ'` returned by the recursive call is
  compatible with `d`. The source's five cases on a split `S = {A, B}` of positive weight with
  `A = {y_i, …, y_j}`: the weight of the corresponding split of the reduced distance is at least a positive multiple
  of `ω(S)`, by its expression as a combination of four distances; that split is compatible with `Θ'`, so `S` is
  compatible with `Θ`.
-/

@[expose] public noncomputable section

open Finset
open External.BryantMoulton2004

namespace BMS

/-! ### Kalmanson metrics under increasing maps and combinations -/

/-- A Kalmanson metric read through an increasing map of positions is one. -/
theorem kal_comp {n m : ℕ} {D : ℕ → ℕ → ℝ} (h : Kal n D) {φ : ℕ → ℕ}
    (hφ : ∀ p q, p < q → q < m → φ p < φ q) (hφn : ∀ p, p < m → φ p < n) :
    Kal m fun p q => D (φ p) (φ q) := by
  obtain ⟨hs, hz, ht, hk⟩ := h
  exact ⟨fun s t hs' ht' => hs _ _ (hφn s hs') (hφn t ht'), fun s hs' => hz _ (hφn s hs'),
    fun a b c ha hb hc => ht _ _ _ (hφn a ha) (hφn b hb) (hφn c hc),
    fun a b c e hab hbc hce he => hk _ _ _ _ (hφ a b hab (by omega)) (hφ b c hbc (by omega)) (hφ c e hce he)
      (hφn e he)⟩

/-- A nonnegative combination of two Kalmanson metrics is one. -/
theorem kal_add {n : ℕ} {D₁ D₂ : ℕ → ℕ → ℝ} (h₁ : Kal n D₁) (h₂ : Kal n D₂) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : Kal n fun p q => a * D₁ p q + b * D₂ p q := by
  obtain ⟨hs₁, hz₁, ht₁, hk₁⟩ := h₁
  obtain ⟨hs₂, hz₂, ht₂, hk₂⟩ := h₂
  refine ⟨fun s t hs ht => by simp only [hs₁ s t hs ht, hs₂ s t hs ht], fun s hs => by simp [hz₁ s hs, hz₂ s hs],
    fun p q r hp hq hr => ?_, fun p q r e hpq hqr hre he => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (ht₁ p q r hp hq hr) ha, mul_le_mul_of_nonneg_left (ht₂ p q r hp hq hr) hb]
  · have k₁ := hk₁ p q r e hpq hqr hre he
    have k₂ := hk₂ p q r e hpq hqr hre he
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left k₁.1 ha, mul_le_mul_of_nonneg_left k₂.1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left k₁.2 ha, mul_le_mul_of_nonneg_left k₂.2 hb]

/-! ### The reduced distance on positions -/

/-- The position of `x, y, z` for the positions `x, z` of the reduced ordering: `x ↦ x`, `z ↦ y`. -/
def φ₁ (p : ℕ) : ℕ := if p ≤ 1 then p else p + 1

/-- `x ↦ x`, `z ↦ z`. -/
def φ₂ (p : ℕ) : ℕ := if p = 0 then 0 else p + 1

/-- `x ↦ y`, `z ↦ z`. -/
def φ₃ (p : ℕ) : ℕ := p + 1

theorem φ₁_zero : φ₁ 0 = 0 := rfl
theorem φ₁_one : φ₁ 1 = 1 := rfl
theorem φ₁_of_ge {p : ℕ} (h : 2 ≤ p) : φ₁ p = p + 1 := by unfold φ₁; split_ifs <;> omega
theorem φ₂_zero : φ₂ 0 = 0 := rfl
theorem φ₂_of_pos {p : ℕ} (h : 0 < p) : φ₂ p = p + 1 := by unfold φ₂; split_ifs <;> omega

/-- The reduced distance on positions: `α D∘φ₁ + β D∘φ₂ + γ D∘φ₃`. -/
def dred (c : ReductionCoeffs) (D : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ :=
  c.α * D (φ₁ p) (φ₁ q) + c.β * D (φ₂ p) (φ₂ q) + c.γ * D (φ₃ p) (φ₃ q)

/-- **Proposition 4.3 on positions**: the reduced distance is a Kalmanson metric for `x, z, y₄, …, yₙ` if `D` is one
for `x, y, z, y₄, …, yₙ`. -/
theorem kal_dred (c : ReductionCoeffs) {m : ℕ} {D : ℕ → ℕ → ℝ} (h : Kal (m + 3) D) :
    Kal (m + 2) (dred c D) := by
  have k₁ : Kal (m + 2) fun p q => D (φ₁ p) (φ₁ q) :=
    kal_comp h (fun p q hpq hq => by unfold φ₁; split_ifs <;> omega)
      (fun p hp => by unfold φ₁; split_ifs <;> omega)
  have k₂ : Kal (m + 2) fun p q => D (φ₂ p) (φ₂ q) :=
    kal_comp h (fun p q hpq hq => by unfold φ₂; split_ifs <;> omega)
      (fun p hp => by unfold φ₂; split_ifs <;> omega)
  have k₃ : Kal (m + 2) fun p q => D (φ₃ p) (φ₃ q) :=
    kal_comp h (fun p q hpq hq => by unfold φ₃; omega) (fun p hp => by unfold φ₃; omega)
  have := kal_add (kal_add k₁ k₂ c.α_pos.le c.β_pos.le) k₃ zero_le_one c.γ_pos.le
  refine kal_congr this fun p q _ _ => ?_
  simp only [dred, one_mul]


/-- `sw` only reads the function on the positions. -/
theorem sw_congr {n : ℕ} {D D' : ℕ → ℕ → ℝ} (e : ∀ p q, p < n → q < n → D' p q = D p q) {p : ℕ × ℕ}
    (hp : p ∈ arcs n) : sw n D' p = sw n D p := by
  rw [mem_arcs] at hp
  have hn := nxt_lt (n := n) (j := p.2) hp.2.2
  unfold sw
  rw [e _ _ (by omega) (by omega), e _ _ (by omega) hn, e _ _ (by omega) (by omega), e _ _ (by omega) hn]

/-- The weight of the reduced split `{z, y₄, …, y_j}`: `(α + β) ω({y, z, …, y_j}) + (β + γ) ω({z, …, y_j})`. -/
theorem sw_dred_one (c : ReductionCoeffs) {m : ℕ} (D : ℕ → ℕ → ℝ) {j : ℕ} (h3 : 3 ≤ j) (hj : j ≤ m + 1) :
    sw (m + 2) (dred c D) (1, j - 1) = (c.α + c.β) * sw (m + 3) D (1, j) + (c.β + c.γ) * sw (m + 3) D (2, j) := by
  have e1 : φ₁ (j - 1) = j := by unfold φ₁; split_ifs <;> omega
  have e2 : φ₂ (j - 1) = j := by unfold φ₂; split_ifs <;> omega
  have n1 : nxt (m + 2) (j - 1) = j := by unfold nxt; split_ifs <;> omega
  have n2 : nxt (m + 3) j = j + 1 := by unfold nxt; split_ifs <;> omega
  have f1 : φ₁ j = j + 1 := φ₁_of_ge (by omega)
  have f2 : φ₂ j = j + 1 := φ₂_of_pos (by omega)
  simp only [sw, dred, n1, n2, e1, e2, f1, f2, φ₁_zero, φ₁_one, φ₂_zero, φ₂_of_pos one_pos, φ₃,
    Nat.sub_self, show j - 1 + 1 = j by omega]
  ring

/-- The weight of the reduced split `{y₄, …, y_j}`: `ω({y₄, …, y_j}) + α ω({z, y₄, …, y_j})`. -/
theorem sw_dred_two (c : ReductionCoeffs) {m : ℕ} (D : ℕ → ℕ → ℝ) {j : ℕ} (h3 : 3 ≤ j) (hj : j ≤ m + 1) :
    sw (m + 2) (dred c D) (2, j - 1) = sw (m + 3) D (3, j) + c.α * sw (m + 3) D (2, j) := by
  have e1 : φ₁ (j - 1) = j := by unfold φ₁; split_ifs <;> omega
  have e2 : φ₂ (j - 1) = j := by unfold φ₂; split_ifs <;> omega
  have n1 : nxt (m + 2) (j - 1) = j := by unfold nxt; split_ifs <;> omega
  have n2 : nxt (m + 3) j = j + 1 := by unfold nxt; split_ifs <;> omega
  have f1 : φ₁ j = j + 1 := φ₁_of_ge (by omega)
  have f2 : φ₂ j = j + 1 := φ₂_of_pos (by omega)
  have g1 : φ₁ 2 = 3 := rfl
  have g2 : φ₂ 2 = 3 := rfl
  simp only [sw, dred, n1, n2, e1, e2, f1, f2, g1, g2, φ₁_one, φ₂_of_pos one_pos, φ₃,
    show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, show j - 1 + 1 = j by omega]
  rw [show c.γ = 1 - c.α - c.β by linarith [c.sum_eq_one]]
  ring

/-- The weight of a reduced split `{y_i, …, y_j}` with `4 ≤ i` and `j < n`: unchanged. -/
theorem sw_dred_ge (c : ReductionCoeffs) {m : ℕ} (D : ℕ → ℕ → ℝ) {i j : ℕ} (h4 : 4 ≤ i) (hij : i ≤ j)
    (hj : j ≤ m + 1) : sw (m + 2) (dred c D) (i - 1, j - 1) = sw (m + 3) D (i, j) := by
  have n1 : nxt (m + 2) (j - 1) = j := by unfold nxt; split_ifs <;> omega
  have n2 : nxt (m + 3) j = j + 1 := by unfold nxt; split_ifs <;> omega
  have a1 : ∀ p, 2 ≤ p → φ₁ p = p + 1 := fun p hp => φ₁_of_ge hp
  have a2 : ∀ p, 2 ≤ p → φ₂ p = p + 1 := fun p hp => φ₂_of_pos (by omega)
  simp only [sw, dred, n1, n2, a1 (i - 1 - 1) (by omega), a1 (i - 1) (by omega), a1 (j - 1) (by omega), a1 j (by omega),
    a2 (i - 1 - 1) (by omega), a2 (i - 1) (by omega), a2 (j - 1) (by omega), a2 j (by omega), φ₃,
    show i - 1 - 1 + 1 = i - 1 by omega, show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]
  rw [show c.γ = 1 - c.α - c.β by linarith [c.sum_eq_one]]
  ring

/-- The weight of a reduced split `{y_i, …, y_n}` with `4 ≤ i`: at least `ω({y_i, …, y_n})`, by Kalmanson's
inequality for `x, y, y_{i-1}, y_i`. -/
theorem sw_dred_last (c : ReductionCoeffs) {m : ℕ} {D : ℕ → ℕ → ℝ} (hK : Kal (m + 3) D) {i : ℕ} (h4 : 4 ≤ i)
    (hi : i ≤ m + 2) : sw (m + 3) D (i, m + 2) ≤ sw (m + 2) (dred c D) (i - 1, m + 1) := by
  have n1 : nxt (m + 2) (m + 1) = 0 := by unfold nxt; simp
  have n2 : nxt (m + 3) (m + 2) = 0 := by unfold nxt; simp
  have a1 : ∀ p, 2 ≤ p → φ₁ p = p + 1 := fun p hp => φ₁_of_ge hp
  have a2 : ∀ p, 2 ≤ p → φ₂ p = p + 1 := fun p hp => φ₂_of_pos (by omega)
  simp only [sw, dred, n1, n2, a1 (i - 1 - 1) (by omega), a1 (i - 1) (by omega), a1 (m + 1) (by omega),
    a2 (i - 1 - 1) (by omega), a2 (i - 1) (by omega), a2 (m + 1) (by omega), φ₃, φ₁_zero, φ₂_zero,
    show i - 1 - 1 + 1 = i - 1 by omega, show i - 1 + 1 = i by omega, show m + 1 + 1 = m + 2 by omega,
    show 0 + 1 = 1 from rfl]
  have k := (hK.2.2.2 0 1 (i - 1) i (by omega) (by omega) (by omega) (by omega)).2
  have s1 := hK.1 i 0 (by omega) (by omega)
  have s2 := hK.1 (i - 1) 0 (by omega) (by omega)
  have s3 := hK.1 i 1 (by omega) (by omega)
  have s4 := hK.1 (i - 1) 1 (by omega) (by omega)
  rw [s1, s2, s3, s4, show c.α = 1 - c.β - c.γ by linarith [c.sum_eq_one]]
  nlinarith [mul_le_mul_of_nonneg_left k c.γ_pos.le]

section Lists

variable {X : Type*} [DecidableEq X]

/-- **The reduced distance on the positions of `x, z, y₄, …, yₙ`** is `dred` of the distance on the positions of
`x, y, z, y₄, …, yₙ`, for a distance symmetric with zero diagonal on these. -/
theorem dl_reduceDist (c : ReductionCoeffs) {x y z : X} {R : List X} (hN : (x :: y :: z :: R).Nodup)
    {d : X → X → ℝ} (hs : ∀ a ∈ x :: y :: z :: R, ∀ b ∈ x :: y :: z :: R, d a b = d b a)
    (hz : ∀ a ∈ x :: y :: z :: R, d a a = 0) {p q : ℕ} (hp : p < R.length + 2) (hq : q < R.length + 2) :
    dl (x :: z :: R) (reduceDist c d x y z) p q = dred c (dl (x :: y :: z :: R) d) p q := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hN
  obtain ⟨⟨hxy, hxz, hxR⟩, ⟨hyz, hyR⟩, hzR, -⟩ := hN
  have hzx : z ≠ x := Ne.symm hxz
  have hR : ∀ k (hk : k < R.length), R[k] ≠ x ∧ R[k] ≠ z := fun k hk =>
    ⟨fun e => hxR (e ▸ List.getElem_mem hk), fun e => hzR (e ▸ List.getElem_mem hk)⟩
  have hsum := c.sum_eq_one
  have hs' : ∀ a ∈ x :: y :: z :: R, ∀ b ∈ x :: y :: z :: R, d a b = d b a := hs
  have m0 : x ∈ x :: y :: z :: R := by simp
  have m1 : y ∈ x :: y :: z :: R := by simp
  have m2 : z ∈ x :: y :: z :: R := by simp
  have mR : ∀ k (hk : k < R.length), R[k] ∈ x :: y :: z :: R := fun k hk => by simp [List.getElem_mem]
  rcases p with _ | _ | p <;> rcases q with _ | _ | q
  · simp [dl, dred, φ₁, φ₂, φ₃, reduceDist, hz x m0, hz y m1]
  · simp [dl, dred, φ₁, φ₂, φ₃, reduceDist, hzx]
  · have hk : q < R.length := by omega
    simp [dl, dred, φ₁, φ₂, φ₃, reduceDist, (hR q hk).1, (hR q hk).2, hk]
    ring
  · simp [dl, dred, φ₁, φ₂, φ₃, reduceDist, hzx, hs' z m2 x m0, hs' y m1 x m0, hs' z m2 y m1]
  · simp [dl, dred, φ₁, φ₂, φ₃, reduceDist, hzx, hz y m1, hz z m2]
  · have hk : q < R.length := by omega
    simp [dl, dred, φ₁, φ₂, φ₃, reduceDist, (hR q hk).1, (hR q hk).2, hk, hzx]
    ring
  · have hk : p < R.length := by omega
    simp [dl, dred, φ₁, φ₂, φ₃, reduceDist, (hR p hk).1, (hR p hk).2, hk, hs' R[p] (mR p hk) x m0,
      hs' R[p] (mR p hk) y m1]
    ring
  · have hk : p < R.length := by omega
    simp [dl, dred, φ₁, φ₂, φ₃, reduceDist, (hR p hk).1, (hR p hk).2, hk, hzx, hs' R[p] (mR p hk) z m2,
      hs' R[p] (mR p hk) y m1]
    ring
  · have hk : p < R.length := by omega
    have hk' : q < R.length := by omega
    simp [dl, dred, φ₁, φ₂, φ₃, reduceDist, (hR p hk).1, (hR p hk).2, (hR q hk').1, (hR q hk').2, hk, hk']
    linear_combination (-d R[p] R[q]) * hsum

omit [DecidableEq X] in
theorem idxOf_lt_of_mem {Θ : List X} [BEq X] [LawfulBEq X] {a : X} (h : a ∈ Θ) : Θ.idxOf a < Θ.length :=
  List.idxOf_lt_length_iff.2 h

/-- A compatible distance is symmetric on the elements of the ordering. -/
theorem LCompat.symm {Θ : List X} {d : X → X → ℝ} (h : LCompat Θ d) {a b : X} (ha : a ∈ Θ) (hb : b ∈ Θ) :
    d a b = d b a := by
  rw [← dl_idxOf (d := d) ha hb, ← dl_idxOf (d := d) hb ha]
  exact (lcompat_iff_kal.1 h).1 _ _ (idxOf_lt_of_mem ha) (idxOf_lt_of_mem hb)

/-- A compatible distance vanishes on the diagonal. -/
theorem LCompat.zero {Θ : List X} {d : X → X → ℝ} (h : LCompat Θ d) {a : X} (ha : a ∈ Θ) : d a a = 0 := by
  rw [← dl_idxOf (d := d) ha ha]
  exact (lcompat_iff_kal.1 h).2.1 _ (idxOf_lt_of_mem ha)

/-- **Proposition 4.3** for the ordering `x, y, z, y₄, …, yₙ`. -/
theorem prop4_3_core (c : ReductionCoeffs) {x y z : X} {R : List X} (hN : (x :: y :: z :: R).Nodup)
    {d : X → X → ℝ} (h : LCompat (x :: y :: z :: R) d) : LCompat (x :: z :: R) (reduceDist c d x y z) := by
  have K := lcompat_iff_kal.1 h
  simp only [List.length_cons] at K
  rw [lcompat_iff_kal]
  simp only [List.length_cons]
  exact kal_congr (kal_dred c K) fun p q hp hq =>
    dl_reduceDist c hN (fun a ha b hb => h.symm ha hb) (fun a ha => h.zero ha) hp hq

/-- The ordering `Θ₀` with the neighbours `x, y, z` read from `x`: a rotation of `Θ₀`, or of its reversal, is
`x, y, z, R`, and the rotation of `x, z, R` back is `Θ₀` without `y`. -/
theorem normalize {Θ₀ : List X} (hΘ₀ : Θ₀.Nodup) {x y z : X} (hxyz : [x, y, z] <:+: Θ₀ ∨ [z, y, x] <:+: Θ₀) :
    ∃ R : List X, (x :: y :: z :: R).Nodup ∧ (∀ a, a ∈ x :: y :: z :: R ↔ a ∈ Θ₀) ∧
      (∀ d, LCompat Θ₀ d → LCompat (x :: y :: z :: R) d) ∧
      ∀ d, LCompat (x :: z :: R) d → LCompat (Θ₀.erase y) d := by
  rcases hxyz with ⟨s, t, rfl⟩ | ⟨s, t, rfl⟩
  · have hys : y ∉ s := fun h =>
      (List.nodup_append.1 (List.nodup_append.1 hΘ₀).1).2.2 y h y (by simp) rfl
    have hxy : x ≠ y := by
      intro e; subst e; simp [List.nodup_append] at hΘ₀
    have hrot : (s ++ [x, y, z] ++ t).rotate s.length = x :: y :: z :: (t ++ s) := by
      rw [List.append_assoc, List.rotate_append_length_eq]; simp
    refine ⟨t ++ s, ?_, fun a => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · rw [← hrot]; exact (List.nodup_rotate).2 hΘ₀
    · rw [← hrot, List.mem_rotate]
    · rw [← hrot]; exact hd.rotate _
    · have he : (s ++ [x, y, z] ++ t).erase y = s ++ [x, z] ++ t := by
        rw [List.append_assoc, List.erase_append_right _ hys]
        simp [List.erase_cons_tail, hxy]
      have hrot' : (x :: z :: (t ++ s)).rotate (t.length + 2) = s ++ [x, z] ++ t := by
        have := List.rotate_append_length_eq ([x, z] ++ t) s
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        rw [show t.length + 2 = 0 + 1 + 1 + t.length by omega]
        simpa using this
      rw [he, ← hrot']
      exact hd.rotate _
  · have hys : y ∉ s := fun h =>
      (List.nodup_append.1 (List.nodup_append.1 hΘ₀).1).2.2 y h y (by simp) rfl
    have hzy : z ≠ y := by
      intro e; subst e; simp [List.nodup_append] at hΘ₀
    have hrev : (s ++ [z, y, x] ++ t).reverse = t.reverse ++ [x, y, z] ++ s.reverse := by simp
    have hrot : (t.reverse ++ [x, y, z] ++ s.reverse).rotate t.reverse.length =
        x :: y :: z :: (s.reverse ++ t.reverse) := by
      rw [List.append_assoc, List.rotate_append_length_eq]; simp
    refine ⟨s.reverse ++ t.reverse, ?_, fun a => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · rw [← hrot, List.nodup_rotate, ← hrev, List.nodup_reverse]; exact hΘ₀
    · rw [← hrot, List.mem_rotate, ← hrev, List.mem_reverse]
    · rw [← hrot, ← hrev]; exact hd.reverse.rotate _
    · have he : (s ++ [z, y, x] ++ t).erase y = s ++ [z, x] ++ t := by
        rw [List.append_assoc, List.erase_append_right _ hys]
        simp [List.erase_cons_tail, hzy]
      have hrot' : (x :: z :: (s.reverse ++ t.reverse)).rotate (s.length + 2) = t.reverse ++ [x, z] ++ s.reverse := by
        have := List.rotate_append_length_eq ([x, z] ++ s.reverse) t.reverse
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse] at this
        rw [show s.length + 2 = 0 + 1 + 1 + s.length by omega]
        simpa using this
      have hr : (t.reverse ++ [x, z] ++ s.reverse).reverse = s ++ [z, x] ++ t := by simp
      rw [he, ← hr, ← hrot']
      exact (hd.rotate _).reverse

/-- **Proposition 4.3**: "If `𝒞'` and `d'` are constructed according to lines 7-12 of the procedure FINDORDERING then
there exists an ordering compatible with `𝒞'` and `d'`": if `Θ₀` is compatible with `d` and has `x, y, z` as
neighbours, then `Θ₀` without `y` is compatible with the reduced distance. The source's proof: Kalmanson's
inequalities for `d'` from those for `d`, in three cases on the new nodes among the four (here `kal_dred`, through the
decomposition `dl_reduceDist`), with the characterization of Chepoi and Fichet. Departure from the paper: that
characterization is for metrics, and the source does not check that `d'` is one; the triangle inequality for `d'`
follows from the same decomposition (`kal_dred`). -/
theorem prop4_3 (c : ReductionCoeffs) {Θ₀ : List X} (hΘ₀ : Θ₀.Nodup) {x y z : X}
    (hxyz : [x, y, z] <:+: Θ₀ ∨ [z, y, x] <:+: Θ₀) {d : X → X → ℝ} (h : LCompat Θ₀ d) :
    LCompat (Θ₀.erase y) (reduceDist c d x y z) := by
  obtain ⟨R, hN, -, hc, hb⟩ := normalize hΘ₀ hxyz
  exact hb _ (prop4_3_core c hN (hc d h))

/-! ### Proposition 4.4 -/

/-- The positions after inserting `y` between `P` and `Q`. -/
theorem idxOf_insert {P Q : List X} {y : X} (hN : (P ++ y :: Q).Nodup) {w : X} (hw : w ∈ P ++ Q) :
    (P ++ y :: Q).idxOf w = if (P ++ Q).idxOf w < P.length then (P ++ Q).idxOf w else (P ++ Q).idxOf w + 1 := by
  rw [List.idxOf_append, List.idxOf_append]
  by_cases hP : w ∈ P
  · simp [hP, List.idxOf_lt_length_iff.2 hP]
  · have hQ : w ∈ Q := by simpa [hP] using hw
    have hyQ : y ∉ Q := (List.nodup_cons.1 (List.nodup_append.1 hN).2.1).1
    have hwy : y ≠ w := fun e => hyQ (e ▸ hQ)
    simp only [hP, ite_false, List.idxOf_cons, beq_iff_eq, hwy]
    split_ifs <;> omega

theorem idxOf_insert_self {P Q : List X} {y : X} (hN : (P ++ y :: Q).Nodup) : (P ++ y :: Q).idxOf y = P.length := by
  have hyP : y ∉ P := fun h => (List.nodup_append.1 hN).2.2 y h y (by simp) rfl
  rw [List.idxOf_append]
  simp [hyP]

/-- **Expanding a run**: inserting `y` between the neighbours `a, b` of `Θ'` keeps a run that does not hold both `a`
and `b` a run, and makes a run that holds one of them a run with `y`. -/
theorem isRun_expand {L R : List X} {a y b : X} (hN : (L ++ a :: y :: b :: R).Nodup) {B : Finset X}
    (hB : IsRun (L ++ a :: b :: R) B) :
    ((a ∉ B ∨ b ∉ B) → IsRun (L ++ a :: y :: b :: R) B) ∧
      ((a ∈ B ∨ b ∈ B) → IsRun (L ++ a :: y :: b :: R) (insert y B)) := by
  set P := L ++ [a]
  set Q := b :: R
  have eΘ : L ++ a :: y :: b :: R = P ++ y :: Q := by simp [P, Q]
  have eΘ' : L ++ a :: b :: R = P ++ Q := by simp [P, Q]
  rw [eΘ] at hN ⊢
  rw [eΘ'] at hB
  have hP : P.length = L.length + 1 := by simp [P]
  have hyΘ' : y ∉ P ++ Q := by
    intro h
    have := (List.perm_middle (l₁ := P) (l₂ := Q) (a := y)).nodup_iff.1 hN
    exact (List.nodup_cons.1 this).1 h
  have hN' : (P ++ Q).Nodup := ((List.perm_middle (l₁ := P) (l₂ := Q) (a := y)).nodup_iff.1 hN).of_cons
  have ha : (P ++ Q).idxOf a = L.length := by
    have haL : a ∉ L := fun h =>
      (List.nodup_append.1 (show (L ++ [a]).Nodup from (List.nodup_append.1 hN').1)).2.2 a h a (by simp) rfl
    rw [List.idxOf_append, ite_eq_left (by simp [P])]
    show List.idxOf a (L ++ [a]) = L.length
    rw [List.idxOf_append]
    simp [haL]
  have hb : (P ++ Q).idxOf b = L.length + 1 := by
    have hbP : b ∉ P := fun h => (List.nodup_append.1 hN').2.2 b h b (by simp [Q]) rfl
    rw [List.idxOf_append]
    simp [hbP, Q, hP]
  have hmem : ∀ w, w ∈ P ++ y :: Q ↔ w ∈ P ++ Q ∨ w = y := fun w => by
    simp only [List.mem_append, List.mem_cons]; tauto
  have hpos : ∀ w ∈ P ++ Q, (P ++ y :: Q).idxOf w =
      if (P ++ Q).idxOf w < L.length + 1 then (P ++ Q).idxOf w else (P ++ Q).idxOf w + 1 := fun w hw => by
    rw [idxOf_insert hN hw, hP]
  have hy := idxOf_insert_self hN
  rw [hP] at hy
  have hlen : (P ++ y :: Q).length = (P ++ Q).length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  obtain ⟨i, j, hij, hj, rfl⟩ := hB
  have amem : a ∈ side (P ++ Q) (i, j) ↔ i ≤ L.length ∧ L.length ≤ j := by
    rw [mem_side, ha]; simp [P]
  have bmem : b ∈ side (P ++ Q) (i, j) ↔ i ≤ L.length + 1 ∧ L.length + 1 ≤ j := by
    rw [mem_side, hb]; simp [Q]
  -- membership in the sides of `P ++ y :: Q`
  have key : ∀ i' j' w, w ∈ side (P ++ y :: Q) (i', j') ↔
      (w = y ∧ i' ≤ L.length + 1 ∧ L.length + 1 ≤ j') ∨
      (w ∈ P ++ Q ∧ i' ≤ (if (P ++ Q).idxOf w < L.length + 1 then (P ++ Q).idxOf w else (P ++ Q).idxOf w + 1) ∧
        (if (P ++ Q).idxOf w < L.length + 1 then (P ++ Q).idxOf w else (P ++ Q).idxOf w + 1) ≤ j') := by
    intro i' j' w
    rw [mem_side, hmem]
    by_cases hw : w = y
    · subst hw; simp [hy, hyΘ']
    · simp only [hw, or_false, false_and, false_or]
      constructor
      · rintro ⟨h1, h2⟩; rw [hpos w h1] at h2; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; rw [hpos w h1]; exact ⟨h1, h2⟩
  constructor
  · intro hab
    rw [amem, bmem] at hab
    rcases Nat.lt_or_ge j (L.length + 1) with hj' | hj'
    · refine ⟨i, j, hij, by omega, ?_⟩
      ext w
      rw [key, mem_side]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine Or.inr ⟨h1, ?_⟩
        split_ifs <;> omega
      · rintro (⟨-, h1, h2⟩ | ⟨h1, h2⟩)
        · omega
        · refine ⟨h1, ?_⟩; split_ifs at h2 <;> omega
    · have hi' : L.length + 1 ≤ i := by omega
      refine ⟨i + 1, j + 1, by omega, by omega, ?_⟩
      ext w
      rw [key, mem_side]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine Or.inr ⟨h1, ?_⟩
        split_ifs <;> omega
      · rintro (⟨-, h1, h2⟩ | ⟨h1, h2⟩)
        · omega
        · refine ⟨h1, ?_⟩; split_ifs at h2 <;> omega
  · intro hab
    rw [amem, bmem] at hab
    refine ⟨i, j + 1, by omega, by omega, ?_⟩
    ext w
    rw [Finset.mem_insert, key, mem_side]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨rfl, by omega, by omega⟩
      · refine Or.inr ⟨h1, ?_⟩
        split_ifs <;> omega
    · rintro (⟨rfl, -⟩ | ⟨h1, h2⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨h1, ?_⟩; split_ifs at h2 <;> omega

/-- The sides of `x, y, z, R`. -/
theorem mem_side_N {x y z : X} {R : List X} (hN : (x :: y :: z :: R).Nodup) {w : X} {i j : ℕ} :
    w ∈ side (x :: y :: z :: R) (i, j) ↔ (w = x ∧ i = 0) ∨ (w = y ∧ i ≤ 1 ∧ 1 ≤ j) ∨
      (w = z ∧ i ≤ 2 ∧ 2 ≤ j) ∨ (w ∈ R ∧ i ≤ R.idxOf w + 3 ∧ R.idxOf w + 3 ≤ j) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hN
  obtain ⟨⟨hxy, hxz, hxR⟩, ⟨hyz, hyR⟩, hzR, -⟩ := hN
  rw [mem_side]
  by_cases hx : w = x
  · subst hx; simp [hxy, hxz, hxR]
  by_cases hy : w = y
  · subst hy; simp [hxy, Ne.symm hxy, hyz, hyR]
  by_cases hz : w = z
  · subst hz; simp [hxz, Ne.symm hxz, hyz, Ne.symm hyz, hzR]
  simp only [List.mem_cons, hx, hy, hz, false_or, List.idxOf_cons, beq_iff_eq, Ne.symm hx, Ne.symm hy,
    Ne.symm hz, ite_false, false_and]

/-- The sides of `x, z, R`. -/
theorem mem_side_N' {x z : X} {R : List X} (hN : (x :: z :: R).Nodup) {w : X} {i j : ℕ} :
    w ∈ side (x :: z :: R) (i, j) ↔ (w = x ∧ i = 0) ∨ (w = z ∧ i ≤ 1 ∧ 1 ≤ j) ∨
      (w ∈ R ∧ i ≤ R.idxOf w + 2 ∧ R.idxOf w + 2 ≤ j) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hN
  obtain ⟨⟨hxz, hxR⟩, hzR, -⟩ := hN
  rw [mem_side]
  by_cases hx : w = x
  · subst hx; simp [hxz, hxR]
  by_cases hz : w = z
  · subst hz; simp [hxz, Ne.symm hxz, hzR]
  simp only [List.mem_cons, hx, hz, false_or, List.idxOf_cons, beq_iff_eq, Ne.symm hx, Ne.symm hz, ite_false,
    false_and]

omit [DecidableEq X] in
/-- The case analysis on the elements of `x, y, z, R`. -/
theorem cases_N {x y z w : X} {R : List X} : x = w ∨ y = w ∨ z = w ∨ w ∈ R ∨ (w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ w ∉ R) := by
  by_cases h1 : x = w
  · exact Or.inl h1
  by_cases h2 : y = w
  · exact Or.inr (Or.inl h2)
  by_cases h3 : z = w
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : w ∈ R
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, h4⟩)))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The sides of `x, y, z, R` avoiding `x` and `y` are those of `x, z, R` avoiding `x` and `z`. -/
theorem side_N_ge3 {x y z : X} {R : List X} (hN : (x :: y :: z :: R).Nodup) {i j : ℕ} (hi : 3 ≤ i) :
    side (x :: y :: z :: R) (i, j) = side (x :: z :: R) (i - 1, j - 1) := by
  have hN' : (x :: z :: R).Nodup := hN.sublist (List.Sublist.cons_cons x (List.sublist_cons_self y _))
  have hN₀ := hN
  simp only [List.nodup_cons, List.mem_cons, not_or] at hN
  obtain ⟨⟨hxy, hxz, hxR⟩, ⟨hyz, hyR⟩, hzR, -⟩ := hN
  ext w
  rcases cases_N (x := x) (y := y) (z := z) (w := w) (R := R) with rfl | rfl | rfl | hw | ⟨h1, h2, h3, h4⟩
  all_goals first
    | (simp [mem_side_N hN₀, mem_side_N' hN', hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, hxR, hyR, hzR]
       done)
    | (simp [mem_side_N hN₀, mem_side_N' hN', hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, hxR, hyR, hzR]
       omega)
    | (simp [mem_side_N hN₀, mem_side_N' hN', h1, h2, h3, h4]; done)
    | (have e1 : w ≠ x := fun e => hxR (e ▸ hw)
       have e2 : w ≠ y := fun e => hyR (e ▸ hw)
       have e3 : w ≠ z := fun e => hzR (e ▸ hw)
       have := List.idxOf_lt_length_iff.2 hw
       simp [mem_side_N hN₀, mem_side_N' hN', e1, e2, e3, hw]
       try omega)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The side `{z, y₄, …, y_j}` of `x, y, z, R` is that of `x, z, R`. -/
theorem side_N_two {x y z : X} {R : List X} (hN : (x :: y :: z :: R).Nodup) {j : ℕ} (hj : 2 ≤ j) :
    side (x :: y :: z :: R) (2, j) = side (x :: z :: R) (1, j - 1) := by
  have hN' : (x :: z :: R).Nodup := hN.sublist (List.Sublist.cons_cons x (List.sublist_cons_self y _))
  have hN₀ := hN
  simp only [List.nodup_cons, List.mem_cons, not_or] at hN
  obtain ⟨⟨hxy, hxz, hxR⟩, ⟨hyz, hyR⟩, hzR, -⟩ := hN
  ext w
  rcases cases_N (x := x) (y := y) (z := z) (w := w) (R := R) with rfl | rfl | rfl | hw | ⟨h1, h2, h3, h4⟩
  all_goals first
    | (simp [mem_side_N hN₀, mem_side_N' hN', hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, hxR, hyR, hzR]
       done)
    | (simp [mem_side_N hN₀, mem_side_N' hN', hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, hxR, hyR, hzR]
       omega)
    | (simp [mem_side_N hN₀, mem_side_N' hN', h1, h2, h3, h4]; done)
    | (have e1 : w ≠ x := fun e => hxR (e ▸ hw)
       have e2 : w ≠ y := fun e => hyR (e ▸ hw)
       have e3 : w ≠ z := fun e => hzR (e ▸ hw)
       have := List.idxOf_lt_length_iff.2 hw
       simp [mem_side_N hN₀, mem_side_N' hN', e1, e2, e3, hw]
       try omega)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The side `{y, z, y₄, …, y_j}` of `x, y, z, R` is that of `x, z, R` with `y`. -/
theorem side_N_one {x y z : X} {R : List X} (hN : (x :: y :: z :: R).Nodup) {j : ℕ} (hj : 2 ≤ j) :
    side (x :: y :: z :: R) (1, j) = insert y (side (x :: z :: R) (1, j - 1)) := by
  have hN' : (x :: z :: R).Nodup := hN.sublist (List.Sublist.cons_cons x (List.sublist_cons_self y _))
  have hN₀ := hN
  simp only [List.nodup_cons, List.mem_cons, not_or] at hN
  obtain ⟨⟨hxy, hxz, hxR⟩, ⟨hyz, hyR⟩, hzR, -⟩ := hN
  ext w
  rcases cases_N (x := x) (y := y) (z := z) (w := w) (R := R) with rfl | rfl | rfl | hw | ⟨h1, h2, h3, h4⟩
  all_goals first
    | (simp [mem_side_N hN₀, mem_side_N' hN', hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, hxR, hyR, hzR]
       done)
    | (simp [mem_side_N hN₀, mem_side_N' hN', hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, hxR, hyR, hzR]
       omega)
    | (simp [mem_side_N hN₀, mem_side_N' hN', h1, h2, h3, h4]; done)
    | (have e1 : w ≠ x := fun e => hxR (e ▸ hw)
       have e2 : w ≠ y := fun e => hyR (e ▸ hw)
       have e3 : w ≠ z := fun e => hzR (e ▸ hw)
       have := List.idxOf_lt_length_iff.2 hw
       simp [mem_side_N hN₀, mem_side_N' hN', e1, e2, e3, hw]
       try omega)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The sides of `x, y, z, R` of at most two nodes, and those whose complement has at most three. -/
theorem side_N_small {x y z : X} {R : List X} (hN : (x :: y :: z :: R).Nodup) :
    side (x :: y :: z :: R) (1, 1) = {y} ∧ side (x :: y :: z :: R) (1, 2) = {y, z} ∧
      side (x :: y :: z :: R) (2, 2) = {z} ∧
      (x :: y :: z :: R).toFinset \ side (x :: y :: z :: R) (1, R.length + 2) = {x} ∧
      (x :: y :: z :: R).toFinset \ side (x :: y :: z :: R) (2, R.length + 2) = {x, y} ∧
      (x :: y :: z :: R).toFinset \ side (x :: y :: z :: R) (3, R.length + 2) = {x, y, z} := by
  have hN₀ := hN
  simp only [List.nodup_cons, List.mem_cons, not_or] at hN
  obtain ⟨⟨hxy, hxz, hxR⟩, ⟨hyz, hyR⟩, hzR, -⟩ := hN
  have hN' : (x :: z :: R).Nodup := hN₀.sublist (List.Sublist.cons_cons x (List.sublist_cons_self y _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext w <;>
    rcases cases_N (x := x) (y := y) (z := z) (w := w) (R := R) with rfl | rfl | rfl | hw | ⟨h1, h2, h3, h4⟩
  all_goals first
    | (simp [mem_side_N hN₀, mem_side_N' hN', hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, hxR, hyR, hzR]
       done)
    | (simp [mem_side_N hN₀, mem_side_N' hN', hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, hxR, hyR, hzR]
       omega)
    | (simp [mem_side_N hN₀, mem_side_N' hN', h1, h2, h3, h4]; done)
    | (have e1 : w ≠ x := fun e => hxR (e ▸ hw)
       have e2 : w ≠ y := fun e => hyR (e ▸ hw)
       have e3 : w ≠ z := fun e => hzR (e ▸ hw)
       have := List.idxOf_lt_length_iff.2 hw
       simp [mem_side_N hN₀, mem_side_N' hN', e1, e2, e3, hw]
       try omega)

/-- The runs of the expansion `Θ = L, a, y, b, R'` of `Θ' = L, a, b, R'`, with `{a, b} = {x, z}`. -/
theorem runs_expansion {L R' : List X} {a b x y z : X} (hab : (a = x ∧ b = z) ∨ (a = z ∧ b = x))
    (hΘ : (L ++ a :: y :: b :: R').Nodup) :
    (∀ B, IsRun (L ++ a :: b :: R') B → (x ∉ B ∨ z ∉ B) → IsRun (L ++ a :: y :: b :: R') B) ∧
    (∀ B, IsRun (L ++ a :: b :: R') B → (x ∈ B ∨ z ∈ B) → IsRun (L ++ a :: y :: b :: R') (insert y B)) ∧
    (∀ w ∈ L ++ a :: y :: b :: R', IsRun (L ++ a :: y :: b :: R') {w}) ∧
    IsRun (L ++ a :: y :: b :: R') {x, y} ∧ IsRun (L ++ a :: y :: b :: R') {y, z} ∧
    IsRun (L ++ a :: y :: b :: R') {x, y, z} := by
  have hrun : ∀ l : List X, l <:+: L ++ a :: y :: b :: R' → l ≠ [] →
      IsRun (L ++ a :: y :: b :: R') l.toFinset := fun l hl hne => isRun_of_infix hΘ hl hne
  have i3 : [a, y, b] <:+: L ++ a :: y :: b :: R' := ⟨L, R', by simp⟩
  have iay : [a, y] <:+: L ++ a :: y :: b :: R' := ⟨L, b :: R', by simp⟩
  have iyb : [y, b] <:+: L ++ a :: y :: b :: R' := ⟨L ++ [a], R', by simp⟩
  refine ⟨fun B hB h => (isRun_expand hΘ hB).1 ?_, fun B hB h => (isRun_expand hΘ hB).2 ?_,
    fun w hw => ?_, ?_, ?_, ?_⟩
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · simpa using hrun [w] ((List.singleton_infix_iff w _).2 hw) (by simp)
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hrun _ iay (by simp)
    · have := hrun _ iyb (by simp); simp at this; rwa [Finset.pair_comm]
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hrun _ iyb (by simp)
    · have := hrun _ iay (by simp); simp at this; rwa [Finset.pair_comm]
  · have := hrun _ i3 (by simp)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using this
    · simp at this
      convert this using 1
      ext w; simp; tauto

/-- **Proposition 4.4** for the ordering `x, y, z, R` and an expansion `L, a, y, b, R'` of `Θ' = L, a, b, R'`. -/
theorem prop4_4_core (c : ReductionCoeffs) {x y z a b : X} {R L R' : List X} (hN : (x :: y :: z :: R).Nodup)
    (hab : (a = x ∧ b = z) ∨ (a = z ∧ b = x)) (hΘ : (L ++ a :: y :: b :: R').Nodup)
    (hΘ' : (L ++ a :: b :: R').Nodup) (hm : ∀ w, w ∈ x :: y :: z :: R ↔ w ∈ L ++ a :: y :: b :: R')
    (hm' : ∀ w, w ∈ x :: z :: R ↔ w ∈ L ++ a :: b :: R') {d : X → X → ℝ} (hN₀ : LCompat (x :: y :: z :: R) d)
    (h' : LCompat (L ++ a :: b :: R') (reduceDist c d x y z)) : LCompat (L ++ a :: y :: b :: R') d := by
  have hN' : (x :: z :: R).Nodup := hN.sublist (List.Sublist.cons_cons x (List.sublist_cons_self y _))
  have hN₀' := prop4_3_core c hN hN₀
  obtain ⟨hE1, hE2, rsing, rxy, ryz, rxyz⟩ := runs_expansion hab hΘ
  obtain ⟨t11, t12, t22, c1, c2, c3⟩ := side_N_small hN
  have hd := hN
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd
  obtain ⟨⟨hxy, hxz, hxR⟩, ⟨hyz, hyR⟩, hzR, -⟩ := hd
  obtain ⟨D, hD⟩ : ∃ D, D = dl (x :: y :: z :: R) d := ⟨_, rfl⟩
  have K : Kal (R.length + 3) D := by
    have := lcompat_iff_kal.1 hN₀; rw [hD]; simpa using this
  have hU : ∀ p', p' ∈ arcs (R.length + 2) → 0 < sw (R.length + 2) (dred c D) p' →
      IsRun (L ++ a :: b :: R') (side (x :: z :: R) p') ∨
        IsRun (L ++ a :: b :: R') ((x :: z :: R).toFinset \ side (x :: z :: R) p') := by
    intro p' hp' hpos'
    have hl : (x :: z :: R).length = R.length + 2 := by simp
    have e : sw (x :: z :: R).length (dl (x :: z :: R) (reduceDist c d x y z)) p' =
        sw (R.length + 2) (dred c D) p' := by
      rw [hl, hD]
      exact sw_congr (fun p q hp hq => dl_reduceDist c hN (fun a ha b hb => hN₀.symm ha hb)
        (fun a ha => hN₀.zero ha) hp hq) hp'
    exact isRun_or_sdiff hN' hΘ' hm' hN₀' h' (by rw [hl]; exact hp') (e ▸ hpos')
  have toF : (x :: y :: z :: R).toFinset = insert y (x :: z :: R).toFinset := by
    ext w; simp only [List.mem_toFinset, Finset.mem_insert, List.mem_cons]; tauto
  have yN' : y ∉ (x :: z :: R).toFinset := by simp [Ne.symm hxy, hyz, hyR]
  have xN' : ∀ i j, 1 ≤ i → x ∉ side (x :: z :: R) (i, j) := fun i j hi => by
    simp [mem_side_N' hN', hxz, hxR]; omega
  have zN' : ∀ j, 1 ≤ j → z ∈ side (x :: z :: R) (1, j) := fun j hj => by
    simp [mem_side_N' hN', Ne.symm hxz]; omega
  have yN : ∀ i j, 2 ≤ i → y ∉ side (x :: y :: z :: R) (i, j) := fun i j hi => by
    simp [mem_side_N hN, Ne.symm hxy, hyz, hyR]; omega
  have xmN' : x ∈ (x :: z :: R).toFinset := by simp
  refine lcompat_of_isRun' hN hΘ hm hN₀ fun p hp hpos => ?_
  obtain ⟨i, j⟩ := p
  simp only [List.length_cons, mem_arcs] at hp
  obtain ⟨hi, hij, hj⟩ := hp
  have hpos₀ : 0 < sw (R.length + 3) D (i, j) := by rw [hD]; simpa using hpos
  have viaU : ∀ i' j', (i', j') ∈ arcs (R.length + 2) → 0 < sw (R.length + 2) (dred c D) (i', j') →
      (side (x :: y :: z :: R) (i, j) = side (x :: z :: R) (i', j') ∧ 1 ≤ i' ∧ 2 ≤ i) ∨
      (side (x :: y :: z :: R) (i, j) = insert y (side (x :: z :: R) (i', j')) ∧ i' = 1) →
      IsRun (L ++ a :: y :: b :: R') (side (x :: y :: z :: R) (i, j)) ∨
        IsRun (L ++ a :: y :: b :: R') ((x :: y :: z :: R).toFinset \ side (x :: y :: z :: R) (i, j)) := by
    intro i' j' hp' hpos' hcase
    have hj' : 1 ≤ j' := by rw [mem_arcs] at hp'; omega
    rcases hU _ hp' hpos' with hr | hr
    · rcases hcase with ⟨e, h1, -⟩ | ⟨e, rfl⟩
      · exact Or.inl (e ▸ hE1 _ hr (Or.inl (xN' _ _ h1)))
      · exact Or.inl (e ▸ hE2 _ hr (Or.inr (zN' _ hj')))
    · rcases hcase with ⟨e, h1, h2⟩ | ⟨e, rfl⟩
      · right
        rw [toF, Finset.insert_sdiff_of_notMem _ (yN i j h2), e]
        exact hE2 _ hr (Or.inl (Finset.mem_sdiff.2 ⟨xmN', xN' _ _ h1⟩))
      · right
        rw [toF, e, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem yN']
        exact hE1 _ hr (Or.inr fun h => (Finset.mem_sdiff.1 h).2 (zN' _ hj'))
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · left
    rcases (show (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · rw [t11]; exact rsing y ((hm y).1 (by simp))
    · rw [t12]; exact ryz
    · rw [t22]; exact rsing z ((hm z).1 (by simp))
  rcases Nat.lt_or_ge j (R.length + 2) with hjn | hjn
  · rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl | rfl | rfl | hi4
    · have hp' : (1, j - 1) ∈ arcs (R.length + 2) := by rw [mem_arcs]; simp only; omega
      have e := sw_dred_one c D (m := R.length) hj3 (by omega)
      have h1 := sw_nonneg_of_kal K (p := (2, j)) (by rw [mem_arcs]; simp only; omega)
      exact viaU _ _ hp' (by rw [e]; nlinarith [c.α_pos, c.β_pos, c.γ_pos])
        (Or.inr ⟨side_N_one hN (by omega), rfl⟩)
    · have hp' : (1, j - 1) ∈ arcs (R.length + 2) := by rw [mem_arcs]; simp only; omega
      have e := sw_dred_one c D (m := R.length) hj3 (by omega)
      have h1 := sw_nonneg_of_kal K (p := (1, j)) (by rw [mem_arcs]; simp only; omega)
      exact viaU _ _ hp' (by rw [e]; nlinarith [c.α_pos, c.β_pos, c.γ_pos])
        (Or.inl ⟨side_N_two hN (by omega), le_rfl, le_rfl⟩)
    · have hp' : (2, j - 1) ∈ arcs (R.length + 2) := by rw [mem_arcs]; simp only; omega
      have e := sw_dred_two c D (m := R.length) hj3 (by omega)
      have h1 := sw_nonneg_of_kal K (p := (2, j)) (by rw [mem_arcs]; simp only; omega)
      exact viaU _ _ hp' (by rw [e]; nlinarith [c.α_pos])
        (Or.inl ⟨side_N_ge3 hN le_rfl, by omega, by omega⟩)
    · have hp' : (i - 1, j - 1) ∈ arcs (R.length + 2) := by rw [mem_arcs]; simp only; omega
      have e := sw_dred_ge c D (m := R.length) hi4 hij (by omega)
      exact viaU _ _ hp' (by rw [e]; exact hpos₀) (Or.inl ⟨side_N_ge3 hN (by omega), by omega, by omega⟩)
  · have hjn' : j = R.length + 2 := by omega
    subst hjn'
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl | rfl | rfl | hi4
    · right; rw [c1]; exact rsing x ((hm x).1 (by simp))
    · right; rw [c2]; exact rxy
    · right; rw [c3]; exact rxyz
    · have hp' : (i - 1, R.length + 1) ∈ arcs (R.length + 2) := by rw [mem_arcs]; simp only; omega
      have e := sw_dred_last c K hi4 hij
      exact viaU _ _ hp' (lt_of_lt_of_le hpos₀ e) (Or.inl ⟨side_N_ge3 hN (by omega), by omega, by omega⟩)

/-- **Proposition 4.4**: "The ordering `Θ` is compatible with collection `𝒞` and with the distance function `d`", for
`Θ` the expansion (line 14 of FINDORDERING, (2) of the source) of an ordering `Θ'` compatible with the reduced
distance, `Θ₀` an ordering compatible with `d` with the neighbours `x, y, z`. The source's proof takes a split `S` of
positive weight and its side `A = {y_i, …, y_j}` of `Θ₀ = x, y, z, y₄, …, yₙ` avoiding `yₙ`. The side `A` here avoids
`x`, so a side here holding `yₙ` is the complement of a side of the source, `{x, …, y_{i-1}}`. The cases:

* `A ⊆ {y, z}`, or `A` holds every node but `x`, or `x, y`, or `x, y, z` (the source's Case 1, `j ≤ 3`, the last three
  read on the other side): `S` is compatible with `Θ`, where `x, y, z` are neighbours;
* `A = {y, z, y₄, …, y_j}` or `{z, y₄, …, y_j}`, `A` not holding `yₙ` (the source's Case 3): the reduced split
  `{z, y₄, …, y_j}` has the weight `(α + β) ω({y, …, y_j}) + (β + γ) ω({z, …, y_j}) > 0` (`sw_dred_one`);
* `A = {y₄, …, y_j}`, not holding `yₙ` (Case 4): `ω' ≥ ω(S)` (`sw_dred_two`); `A = {y_i, …, y_j}`, `i ≥ 5`, not
  holding `yₙ` (Case 5): `ω' = ω(S)` (`sw_dred_ge`);
* `A = {y_i, …, yₙ}`, `i ≥ 5` (the source's Case 2, read on the other side: `{x, …, y_{i-1}}`, `i - 1 ≥ 4`):
  `ω' ≥ ω(S)` by Kalmanson's inequality, as the source computes (`sw_dred_last`);

so the reduced split has positive weight, is compatible with `Θ'` (`isRun_or_sdiff`, the uniqueness of the
representation), and `S` is compatible with `Θ` (`isRun_expand`). -/
theorem prop4_4 (c : ReductionCoeffs) {Θ₀ Θ' Θ : List X} {x y z : X} (hΘ₀ : Θ₀.Nodup)
    (hxyz : [x, y, z] <:+: Θ₀ ∨ [z, y, x] <:+: Θ₀) {d : X → X → ℝ} (h₀ : LCompat Θ₀ d) (hΘ' : Θ'.Nodup)
    (hmem : ∀ a, a ∈ Θ' ↔ a ∈ Θ₀ ∧ a ≠ y) (h' : LCompat Θ' (reduceDist c d x y z))
    (hexp : IsExpansion x y z Θ' Θ) : LCompat Θ d := by
  obtain ⟨R, hN, hmN, hc, -⟩ := normalize hΘ₀ hxyz
  have hd := hN
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd
  obtain ⟨⟨hxy, hxz, hxR⟩, ⟨hyz, hyR⟩, hzR, -⟩ := hd
  have hy₀ : y ∈ Θ₀ := (hmN y).1 (by simp)
  obtain ⟨L, R', a, b, hab, rfl, rfl⟩ : ∃ L R' a b, ((a = x ∧ b = z) ∨ (a = z ∧ b = x)) ∧
      Θ' = L ++ a :: b :: R' ∧ Θ = L ++ a :: y :: b :: R' := by
    obtain ⟨L, R', h | h⟩ := hexp
    · exact ⟨L, R', x, z, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨L, R', z, x, Or.inr ⟨rfl, rfl⟩, h⟩
  have hyΘ' : y ∉ L ++ a :: b :: R' := fun h => ((hmem y).1 h).2 rfl
  have hΘ : (L ++ a :: y :: b :: R').Nodup := by
    have e : L ++ a :: y :: b :: R' = (L ++ [a]) ++ y :: (b :: R') := by simp
    rw [e, (List.perm_middle).nodup_iff, List.nodup_cons]
    exact ⟨by simpa using hyΘ', by simpa using hΘ'⟩
  have hmΘ : ∀ w, w ∈ L ++ a :: y :: b :: R' ↔ w ∈ L ++ a :: b :: R' ∨ w = y := fun w => by
    simp only [List.mem_append, List.mem_cons]; tauto
  refine prop4_4_core c hN hab hΘ hΘ' (fun w => ?_) (fun w => ?_) (hc d h₀) h'
  · rw [hmN, hmΘ, hmem]
    by_cases hw : w = y
    · subst hw; simp [hy₀]
    · simp [hw]
  · rw [hmem, ← hmN]
    by_cases hw : w = y
    · subst hw; simp [Ne.symm hxy, hyz, hyR]
    · simp [hw]

end Lists

end BMS
