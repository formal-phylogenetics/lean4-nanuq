module

public import Nanuq.External.BryantMoulton2004.NeighborNet
public import Nanuq.External.BandeltDress1992.Theorem3
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Field

/-!
# Distances compatible with an ordering: Kalmanson's inequalities and circular split weights

The facts on the distances compatible with an ordering that Bryant, Moulton, Spillner 2007 use in Section 4, for an
ordering `y₀, y₁, …, y_{n-1}` read through the positions `0, …, n - 1`:

* `BMS.arcs`, `BMS.sep`: the splits compatible with the ordering, each given by its side `{y_i, …, y_j}` avoiding
  `y₀`, `1 ≤ i ≤ j ≤ n - 1`, and their split metrics on the positions.
* `BMS.sw`: the weight of the split of the arc `{y_i, …, y_j}` as a combination of four distances (the source's proof
  of Proposition 4.4, "cf. [12]"), `2ω(S) = d(y_{i-1}, y_j) + d(y_i, y_{j+1}) - d(y_i, y_j) - d(y_{i-1}, y_{j+1})`,
  `y_n` being `y₀`.
* `BMS.rep_sw`: every symmetric function with zero diagonal is the combination of the split metrics of the arcs with
  these weights, by a double telescoping sum.
* `BMS.Kal`, `BMS.Compat`, `BMS.compat_iff_kal`: the characterization of Chepoi, Fichet 1998 (the source's [12]), as
  the source uses it in the proof of Proposition 4.3: a metric is a nonnegative combination of the split metrics of
  the arcs exactly when it satisfies Kalmanson's inequalities
  `d(z₁, z₃) + d(z₂, z₄) ≥ d(z₁, z₂) + d(z₃, z₄)`, `d(z₁, z₃) + d(z₂, z₄) ≥ d(z₁, z₄) + d(z₂, z₃)` for the positions of
  `z₁, z₂, z₃, z₄` in increasing order. The source cites it with no proof; the proof here is the formalization's.

The argument of `BMS.rep_sw` is that of `sum_splitWeights_containing` in lean4-brooqs-k
(`BrooqsK/Kalmanson/Circular/SplitDecomposition.lean`): the weights of the arcs separating two positions fill two
rectangles of second differences, each of which telescopes.
-/

@[expose] public noncomputable section

open Finset

namespace BMS

/-! ### Arcs of positions and their split metrics -/

/-- The arcs `{i, …, j}` of the positions `0, …, n - 1` that avoid `0`: `1 ≤ i ≤ j ≤ n - 1`. -/
def arcs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (n - 1) ×ˢ Icc 1 (n - 1)).filter fun p => p.1 ≤ p.2

theorem mem_arcs {n : ℕ} {p : ℕ × ℕ} : p ∈ arcs n ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < n := by
  simp only [arcs, mem_filter, mem_product, mem_Icc]
  omega

/-- The split metric of the arc `p = {i, …, j}` on the positions: `1` if exactly one of `s`, `t` lies in the arc. -/
def sep (p : ℕ × ℕ) (s t : ℕ) : ℝ :=
  if p.1 ≤ s ∧ s ≤ p.2 then (if p.1 ≤ t ∧ t ≤ p.2 then 0 else 1)
  else (if p.1 ≤ t ∧ t ≤ p.2 then 1 else 0)

theorem sep_comm (p : ℕ × ℕ) (s t : ℕ) : sep p s t = sep p t s := by
  unfold sep
  split_ifs <;> rfl

theorem sep_self (p : ℕ × ℕ) (s : ℕ) : sep p s s = 0 := by
  unfold sep
  split_ifs <;> rfl

theorem sep_nonneg (p : ℕ × ℕ) (s t : ℕ) : 0 ≤ sep p s t := by
  unfold sep
  split_ifs <;> norm_num

/-- The triangle inequality for the split metric of an arc. -/
theorem sep_triangle (p : ℕ × ℕ) (a b c : ℕ) : sep p a c ≤ sep p a b + sep p b c := by
  unfold sep
  split_ifs <;> norm_num

/-- Kalmanson's inequalities for the split metric of an arc, on positions `a < b < c < e`. -/
theorem sep_kal (p : ℕ × ℕ) {a b c e : ℕ} (hab : a < b) (hbc : b < c) (hce : c < e) :
    sep p a b + sep p c e ≤ sep p a c + sep p b e ∧ sep p a e + sep p b c ≤ sep p a c + sep p b e := by
  unfold sep
  constructor <;> split_ifs <;> norm_num <;> omega

/-- The position after `j` on the cycle of the positions `0, …, n - 1`. -/
def nxt (n j : ℕ) : ℕ := if j + 1 = n then 0 else j + 1

theorem nxt_lt {n j : ℕ} (h : j < n) : nxt n j < n := by
  unfold nxt
  split_ifs <;> omega

/-- **The weight of the arc `p = {i, …, j}`** for the function `D` of two positions, a combination of four values:
`2ω = D(i - 1, j) + D(i, j + 1) - D(i, j) - D(i - 1, j + 1)`, the position `n` being `0`. -/
def sw (n : ℕ) (D : ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  (D (p.1 - 1) p.2 + D p.1 (nxt n p.2) - D p.1 p.2 - D (p.1 - 1) (nxt n p.2)) / 2

/-- `D` is the combination of the split metrics of the arcs with the weights `w`, on the positions `0, …, n - 1`. -/
def Rep (n : ℕ) (D : ℕ → ℕ → ℝ) (w : ℕ × ℕ → ℝ) : Prop :=
  ∀ s t, s < n → t < n → D s t = ∑ p ∈ arcs n, w p * sep p s t

/-- `D` is a nonnegative combination of the split metrics of the arcs: the ordering of the positions is compatible
with `D`. -/
def Compat (n : ℕ) (D : ℕ → ℕ → ℝ) : Prop :=
  ∃ w : ℕ × ℕ → ℝ, (∀ p ∈ arcs n, 0 ≤ w p) ∧ Rep n D w

/-- `D` is a Kalmanson metric for the ordering of the positions `0, …, n - 1`: a symmetric function with zero diagonal,
the triangle inequality, and Kalmanson's inequalities on four positions in increasing order. -/
def Kal (n : ℕ) (D : ℕ → ℕ → ℝ) : Prop :=
  (∀ s t, s < n → t < n → D s t = D t s) ∧ (∀ s, s < n → D s s = 0) ∧
  (∀ a b c, a < n → b < n → c < n → D a c ≤ D a b + D b c) ∧
  ∀ a b c e, a < b → b < c → c < e → e < n →
    D a b + D c e ≤ D a c + D b e ∧ D a e + D b c ≤ D a c + D b e

/-! ### The representation by second differences -/

/-- A double telescoping sum over a rectangle of second differences. -/
private theorem rect_sum (F : ℕ → ℕ → ℝ) {a b c e : ℕ} (hab : a ≤ b) (hce : c ≤ e) :
    ∑ i ∈ Ioc a b, ∑ j ∈ Ico c e, (F i (j + 1) - F i j - F (i - 1) (j + 1) + F (i - 1) j) =
      F b e - F b c - F a e + F a c := by
  have inner : ∀ i, ∑ j ∈ Ico c e, (F i (j + 1) - F i j - F (i - 1) (j + 1) + F (i - 1) j) =
      (F i e - F i c) - (F (i - 1) e - F (i - 1) c) := by
    intro i
    have h1 := sum_Ico_sub (fun j => F i j) hce
    have h2 := sum_Ico_sub (fun j => F (i - 1) j) hce
    have e : ∀ j, F i (j + 1) - F i j - F (i - 1) (j + 1) + F (i - 1) j =
        (F i (j + 1) - F i j) - (F (i - 1) (j + 1) - F (i - 1) j) := fun j => by ring
    rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, h1, h2]
  simp only [inner]
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_succ_top hk, ih, Nat.add_sub_cancel]
    ring

/-- **Every symmetric function with zero diagonal is the combination of the split metrics of the arcs with the
weights `sw`**, for positions `s ≤ t`. -/
private theorem rep_sw_le {n : ℕ} {D : ℕ → ℕ → ℝ} (hs : ∀ s t, s < n → t < n → D s t = D t s)
    (hz : ∀ s, s < n → D s s = 0) {s t : ℕ} (hst : s ≤ t) (ht : t < n) :
    D s t = ∑ p ∈ arcs n, sw n D p * sep p s t := by
  rcases hst.lt_or_eq with hst | rfl
  · set R₁ : Finset (ℕ × ℕ) := Ioc 0 s ×ˢ Ico s t
    set R₂ : Finset (ℕ × ℕ) := Ioc s t ×ˢ Ico t n
    have hsub : R₁ ∪ R₂ ⊆ arcs n := by
      intro p hp
      simp only [R₁, R₂, mem_union, mem_product, mem_Ioc, mem_Ico] at hp
      rw [mem_arcs]
      omega
    have hsum : ∑ p ∈ arcs n, sw n D p * sep p s t = ∑ p ∈ R₁ ∪ R₂, sw n D p := by
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun p hp => ?_
        simp only [R₁, R₂, mem_union, mem_product, mem_Ioc, mem_Ico] at hp
        unfold sep
        split_ifs <;> first | omega | simp
      · intro p hp hp'
        simp only [R₁, R₂, mem_union, mem_product, mem_Ioc, mem_Ico, not_or, not_and] at hp'
        rw [mem_arcs] at hp
        unfold sep
        split_ifs <;> first | omega | simp
    have hdisj : Disjoint R₁ R₂ := by
      rw [disjoint_left]
      intro p h₁ h₂
      simp only [R₁, R₂, mem_product, mem_Ioc, mem_Ico] at h₁ h₂
      omega
    rw [hsum, sum_union hdisj, sum_product, sum_product]
    -- the first rectangle: `F = D`
    have e₁ : ∑ i ∈ Ioc 0 s, ∑ j ∈ Ico s t, sw n D (i, j) =
        (D s t - D s s - D 0 t + D 0 s) / 2 := by
      rw [← rect_sum D (Nat.zero_le s) hst.le, sum_div]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_div]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_Ioc] at hi
      simp only [mem_Ico] at hj
      have : nxt n j = j + 1 := by unfold nxt; split_ifs <;> omega
      simp only [sw, this]
      ring
    -- the second rectangle: `F i j = D i (j mod n)`
    have e₂ : ∑ i ∈ Ioc s t, ∑ j ∈ Ico t n, sw n D (i, j) =
        (D t 0 - D t t - D s 0 + D s t) / 2 := by
      have h := rect_sum (fun i j => D i (j % n)) hst.le ht.le
      simp only [Nat.mod_self, Nat.mod_eq_of_lt ht] at h
      rw [← h, sum_div]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_div]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_Ico] at hj
      have h1 : nxt n j = (j + 1) % n := by
        unfold nxt
        split_ifs with h
        · rw [h, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega)]
      simp only [sw, h1, Nat.mod_eq_of_lt hj.2]
      ring
    rw [e₁, e₂, hz s (by omega), hz t ht, hs 0 t (by omega) ht, hs 0 s (by omega) (by omega)]
    ring
  · rw [hz s ht]
    simp [sep_self]

/-- **The representation by second differences**: a symmetric function `D` with zero diagonal on the positions
`0, …, n - 1` is `∑_p sw(p) δ_p` over the arcs `p`. -/
theorem rep_sw {n : ℕ} {D : ℕ → ℕ → ℝ} (hs : ∀ s t, s < n → t < n → D s t = D t s)
    (hz : ∀ s, s < n → D s s = 0) : Rep n D (sw n D) := by
  intro s t hsn htn
  rcases le_total s t with h | h
  · exact rep_sw_le hs hz h htn
  · rw [hs s t hsn htn, rep_sw_le hs hz h hsn]
    exact sum_congr rfl fun p _ => by rw [sep_comm]

/-! ### Chepoi and Fichet's characterization -/

/-- A nonnegative combination of the split metrics of the arcs is a Kalmanson metric: each split metric of an arc is
one. -/
theorem kal_of_compat {n : ℕ} {D : ℕ → ℕ → ℝ} (h : Compat n D) : Kal n D := by
  obtain ⟨w, hw, hR⟩ := h
  refine ⟨fun s t hs ht => ?_, fun s hs => ?_, fun a b c ha hb hc => ?_,
    fun a b c e hab hbc hce he => ?_⟩
  · rw [hR s t hs ht, hR t s ht hs]
    exact sum_congr rfl fun p _ => by rw [sep_comm]
  · rw [hR s s hs hs]
    simp [sep_self]
  · rw [hR a c ha hc, hR a b ha hb, hR b c hb hc, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sep_triangle p a b c) (hw p hp)
  · have ha : a < n := by omega
    have hb : b < n := by omega
    have hc : c < n := by omega
    rw [hR a b ha hb, hR c e hc he, hR a c ha hc, hR b e hb he, hR a e ha he, hR b c hb hc,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    constructor
    · refine sum_le_sum fun p hp => ?_
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (sep_kal p hab hbc hce).1 (hw p hp)
    · refine sum_le_sum fun p hp => ?_
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (sep_kal p hab hbc hce).2 (hw p hp)

/-- **The weights of a Kalmanson metric are nonnegative**: each `2 sw(p)` is one of Kalmanson's inequalities, or a
triangle inequality for the arcs of one position and for the arc of all positions but `0`. -/
theorem sw_nonneg_of_kal {n : ℕ} {D : ℕ → ℕ → ℝ} (h : Kal n D) {p : ℕ × ℕ} (hp : p ∈ arcs n) :
    0 ≤ sw n D p := by
  obtain ⟨hs, hz, ht, hk⟩ := h
  rw [mem_arcs] at hp
  obtain ⟨i, j⟩ := p
  simp only at hp
  unfold sw
  simp only
  rcases hp.2.1.lt_or_eq with hij | rfl
  · unfold nxt
    split_ifs with hj
    · rcases Nat.lt_or_ge 1 i with h1 | h1
      · have := (hk 0 (i - 1) i j (by omega) (by omega) hij (by omega)).1
        rw [hs i 0 (by omega) (by omega), hs (i - 1) 0 (by omega) (by omega)]
        linarith
      · have hi : i = 1 := by omega
        subst hi
        have := ht 1 0 j (by omega) (by omega) (by omega)
        rw [hz 0 (by omega)]
        simp only [Nat.sub_self]
        linarith
    · have := (hk (i - 1) i j (j + 1) (by omega) hij (by omega) (by omega)).2
      linarith
  · have hn := nxt_lt (n := n) (j := i) (by omega)
    have := ht (i - 1) i (nxt n i) (by omega) (by omega) hn
    rw [hz i (by omega)]
    linarith

/-- **Chepoi and Fichet's characterization** (the source's [12]): a function of two positions is a nonnegative
combination of the split metrics of the arcs exactly when it is a Kalmanson metric; the weights are then `sw`. The
source cites it with no proof, and the proof is the formalization's: each split metric of an arc is a Kalmanson metric,
and so is a nonnegative combination of them (`kal_of_compat`); conversely the weights `sw` of a Kalmanson metric are
nonnegative, each a Kalmanson inequality or a triangle inequality (`sw_nonneg_of_kal`), and represent it (`rep_sw`, by
the argument of lean4-brooqs-k's `sum_splitWeights_containing`). -/
theorem compat_iff_kal {n : ℕ} {D : ℕ → ℕ → ℝ} : Compat n D ↔ Kal n D :=
  ⟨kal_of_compat, fun h => ⟨sw n D, fun _ hp => sw_nonneg_of_kal h hp, rep_sw h.1 h.2.1⟩⟩

/-- A function agreeing with a Kalmanson metric on the positions `0, …, n - 1` is one. -/
theorem kal_congr {n : ℕ} {D D' : ℕ → ℕ → ℝ} (h : Kal n D) (e : ∀ p q, p < n → q < n → D' p q = D p q) :
    Kal n D' := by
  obtain ⟨hs, hz, ht, hk⟩ := h
  refine ⟨fun s t hs' ht' => ?_, fun s hs' => ?_, fun a b c ha hb hc => ?_,
    fun a b c e' hab hbc hce he => ?_⟩
  · rw [e s t hs' ht', e t s ht' hs', hs s t hs' ht']
  · rw [e s s hs' hs', hz s hs']
  · rw [e a c ha hc, e a b ha hb, e b c hb hc]
    exact ht a b c ha hb hc
  · rw [e a b (by omega) (by omega), e c e' (by omega) he, e a c (by omega) (by omega), e b e' (by omega) he,
      e a e' (by omega) he, e b c (by omega) (by omega)]
    exact hk a b c e' hab hbc hce he

/-- A nonnegative combination of Kalmanson metrics is one. -/
theorem kal_sum {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℝ) (g : ι → ℕ → ℕ → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hg : ∀ i ∈ s, c i ≠ 0 → Kal n (g i)) : Kal n fun p q => ∑ i ∈ s, c i * g i p q := by
  have key : ∀ i ∈ s, (c i ≠ 0 → Kal n (g i)) → Kal n fun p q => c i * g i p q := by
    intro i hi h
    by_cases h0 : c i = 0
    · refine ⟨fun _ _ _ _ => by simp [h0], fun _ _ => by simp [h0], fun _ _ _ _ _ _ => by simp [h0],
        fun _ _ _ _ _ _ _ _ => by simp [h0]⟩
    · obtain ⟨hs, hz, ht, hk⟩ := h h0
      have hci := hc i hi
      refine ⟨fun s t hs' ht' => by simp only [hs s t hs' ht'], fun s hs' => by simp [hz s hs'],
        fun a b c' ha hb hc' => ?_, fun a b c' e hab hbc hce he => ?_⟩
      · simp only
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (ht a b c' ha hb hc') hci
      · simp only
        rw [← mul_add, ← mul_add, ← mul_add]
        exact ⟨mul_le_mul_of_nonneg_left (hk a b c' e hab hbc hce he).1 hci,
          mul_le_mul_of_nonneg_left (hk a b c' e hab hbc hce he).2 hci⟩
  have K : ∀ i ∈ s, Kal n fun p q => c i * g i p q := fun i hi => key i hi (hg i hi)
  refine ⟨fun p q hp hq => sum_congr rfl fun i hi => (K i hi).1 p q hp hq,
    fun p hp => sum_eq_zero fun i hi => (K i hi).2.1 p hp, fun a b c' ha hb hc' => ?_,
    fun a b c' e hab hbc hce he => ?_⟩
  · simp only
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => (K i hi).2.2.1 a b c' ha hb hc'
  · simp only
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact ⟨sum_le_sum fun i hi => ((K i hi).2.2.2 a b c' e hab hbc hce he).1,
      sum_le_sum fun i hi => ((K i hi).2.2.2 a b c' e hab hbc hce he).2⟩

/-- The split metric of an arc, or of any interval of positions, is a Kalmanson metric. -/
theorem kal_sep (n : ℕ) (q : ℕ × ℕ) : Kal n (sep q) :=
  ⟨fun s t _ _ => sep_comm q s t, fun s _ => sep_self q s, fun a b c _ _ _ => sep_triangle q a b c,
    fun _ _ _ _ hab hbc hce _ => sep_kal q hab hbc hce⟩

theorem nxt_eq_mod {n j : ℕ} (h : j < n) : nxt n j = (j + 1) % n := by
  unfold nxt
  split_ifs with h'
  · rw [h', Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- Kalmanson metrics are invariant under the rotation of the positions. -/
theorem kal_rot {n : ℕ} {D : ℕ → ℕ → ℝ} (h : Kal n D) : Kal n fun p q => D (nxt n p) (nxt n q) := by
  obtain ⟨hs, hz, ht, hk⟩ := h
  refine ⟨fun s t hs' ht' => hs _ _ (nxt_lt hs') (nxt_lt ht'), fun s hs' => hz _ (nxt_lt hs'),
    fun a b c ha hb hc => ht _ _ _ (nxt_lt ha) (nxt_lt hb) (nxt_lt hc), fun a b c e hab hbc hce he => ?_⟩
  have na : nxt n a = a + 1 := by unfold nxt; split_ifs <;> omega
  have nb : nxt n b = b + 1 := by unfold nxt; split_ifs <;> omega
  have nc : nxt n c = c + 1 := by unfold nxt; split_ifs <;> omega
  simp only [na, nb, nc]
  by_cases he' : e + 1 = n
  · have ne : nxt n e = 0 := by unfold nxt; simp [he']
    rw [ne]
    have k := hk 0 (a + 1) (b + 1) (c + 1) (by omega) (by omega) (by omega) (by omega)
    rw [hs (c + 1) 0 (by omega) (by omega), hs (b + 1) 0 (by omega) (by omega),
      hs (a + 1) 0 (by omega) (by omega)]
    constructor <;> linarith [k.1, k.2]
  · have ne : nxt n e = e + 1 := by unfold nxt; simp [he']
    rw [ne]
    exact hk _ _ _ _ (by omega) (by omega) (by omega) (by omega)

/-- Kalmanson metrics are invariant under the reversal of the positions. -/
theorem kal_rev {n : ℕ} {D : ℕ → ℕ → ℝ} (h : Kal n D) : Kal n fun p q => D (n - 1 - p) (n - 1 - q) := by
  obtain ⟨hs, hz, ht, hk⟩ := h
  refine ⟨fun s t hs' ht' => hs _ _ (by omega) (by omega), fun s hs' => hz _ (by omega),
    fun a b c ha hb hc => ht _ _ _ (by omega) (by omega) (by omega), fun a b c e hab hbc hce he => ?_⟩
  have k := hk (n - 1 - e) (n - 1 - c) (n - 1 - b) (n - 1 - a) (by omega) (by omega) (by omega) (by omega)
  simp only
  rw [hs (n - 1 - e) (n - 1 - c) (by omega) (by omega), hs (n - 1 - b) (n - 1 - a) (by omega) (by omega),
    hs (n - 1 - e) (n - 1 - b) (by omega) (by omega), hs (n - 1 - c) (n - 1 - a) (by omega) (by omega),
    hs (n - 1 - e) (n - 1 - a) (by omega) (by omega), hs (n - 1 - c) (n - 1 - b) (by omega) (by omega)] at k
  constructor <;> linarith [k.1, k.2]

/-! ### Orderings as lists -/

section Lists

variable {X : Type*} [DecidableEq X]

/-- The distance between the elements at the positions `p` and `q` of the list `Θ`. -/
def dl (Θ : List X) (d : X → X → ℝ) (p q : ℕ) : ℝ :=
  if h : p < Θ.length ∧ q < Θ.length then d Θ[p] Θ[q] else 0

omit [DecidableEq X] in
theorem dl_eq {Θ : List X} {d : X → X → ℝ} {p q : ℕ} (hp : p < Θ.length) (hq : q < Θ.length) :
    dl Θ d p q = d Θ[p] Θ[q] := by
  simp [dl, hp, hq]

theorem dl_idxOf {Θ : List X} {d : X → X → ℝ} {a b : X} (ha : a ∈ Θ) (hb : b ∈ Θ) :
    dl Θ d (Θ.idxOf a) (Θ.idxOf b) = d a b := by
  rw [dl_eq (List.idxOf_lt_length_iff.2 ha) (List.idxOf_lt_length_iff.2 hb), List.getElem_idxOf,
    List.getElem_idxOf]

/-- **The ordering `Θ` is compatible with `d`** (Section 2 of the source, on the elements of `Θ`): `d` is a
nonnegative combination of the split metrics of the splits whose side is a run of consecutive elements of `Θ`. -/
def LCompat (Θ : List X) (d : X → X → ℝ) : Prop := Compat Θ.length (dl Θ d)

omit [DecidableEq X] in
theorem lcompat_iff_kal {Θ : List X} {d : X → X → ℝ} : LCompat Θ d ↔ Kal Θ.length (dl Θ d) :=
  compat_iff_kal

omit [DecidableEq X] in
/-- A compatible ordering stays compatible when rotated by one position. -/
theorem LCompat.rotate_one {Θ : List X} {d : X → X → ℝ} (h : LCompat Θ d) : LCompat (Θ.rotate 1) d := by
  rw [lcompat_iff_kal] at h ⊢
  rw [List.length_rotate]
  refine kal_congr (kal_rot h) fun p q hp hq => ?_
  have hp' : p < (Θ.rotate 1).length := by rw [List.length_rotate]; exact hp
  have hq' : q < (Θ.rotate 1).length := by rw [List.length_rotate]; exact hq
  rw [dl_eq hp' hq', dl_eq (nxt_lt hp) (nxt_lt hq), List.getElem_rotate, List.getElem_rotate]
  simp only [nxt_eq_mod hp, nxt_eq_mod hq]

omit [DecidableEq X] in
/-- **Compatibility is invariant under rotation** ("if a split is compatible with an ordering `Θ` it is also
compatible with [...] ordering `x₂, …, xₙ, x₁`", Section 2). -/
theorem LCompat.rotate {Θ : List X} {d : X → X → ℝ} (h : LCompat Θ d) (k : ℕ) : LCompat (Θ.rotate k) d := by
  induction k with
  | zero => rwa [List.rotate_zero]
  | succ k ih => rw [← List.rotate_rotate]; exact ih.rotate_one

omit [DecidableEq X] in
/-- **Compatibility is invariant under reversal** ("if a split is compatible with an ordering `Θ` it is also
compatible with its reversal", Section 2). -/
theorem LCompat.reverse {Θ : List X} {d : X → X → ℝ} (h : LCompat Θ d) : LCompat Θ.reverse d := by
  rw [lcompat_iff_kal] at h ⊢
  rw [List.length_reverse]
  refine kal_congr (kal_rev h) fun p q hp hq => ?_
  have hp' : p < Θ.reverse.length := by rw [List.length_reverse]; exact hp
  have hq' : q < Θ.reverse.length := by rw [List.length_reverse]; exact hq
  rw [dl_eq hp' hq', dl_eq (by omega) (by omega), List.getElem_reverse, List.getElem_reverse]

/-- The side `{y_i, …, y_j}` of the arc `p = (i, j)` of the list `Θ = y₀, …, y_{n-1}`. -/
def side (Θ : List X) (p : ℕ × ℕ) : Finset X :=
  Θ.toFinset.filter fun a => p.1 ≤ Θ.idxOf a ∧ Θ.idxOf a ≤ p.2

theorem mem_side {Θ : List X} {p : ℕ × ℕ} {a : X} :
    a ∈ side Θ p ↔ a ∈ Θ ∧ p.1 ≤ Θ.idxOf a ∧ Θ.idxOf a ≤ p.2 := by
  simp [side]

theorem getElem_mem_side {Θ : List X} (hΘ : Θ.Nodup) {p : ℕ × ℕ} {k : ℕ} (hk : k < Θ.length) :
    Θ[k] ∈ side Θ p ↔ p.1 ≤ k ∧ k ≤ p.2 := by
  rw [mem_side, hΘ.idxOf_getElem]
  simp [List.getElem_mem]

/-- `B` is the set of a nonempty run of consecutive elements of `Θ`. -/
def IsRun (Θ : List X) (B : Finset X) : Prop :=
  ∃ i j, i ≤ j ∧ j < Θ.length ∧ B = side Θ (i, j)

theorem isRun_side {Θ : List X} {p : ℕ × ℕ} (hp : p ∈ arcs Θ.length) : IsRun Θ (side Θ p) := by
  rw [mem_arcs] at hp
  exact ⟨p.1, p.2, hp.2.1, hp.2.2, rfl⟩

theorem mem_take_drop {Θ : List X} (hΘ : Θ.Nodup) {i m : ℕ} {a : X} :
    a ∈ (Θ.drop i).take m ↔ a ∈ Θ ∧ i ≤ Θ.idxOf a ∧ Θ.idxOf a < i + m := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
    simp only [List.length_take, List.length_drop] at hk
    rw [List.getElem_take, List.getElem_drop, hΘ.idxOf_getElem]
    exact ⟨List.getElem_mem _, by omega, by omega⟩
  · rintro ⟨ha, h1, h2⟩
    have hl := List.idxOf_lt_length_iff.2 ha
    refine List.mem_iff_getElem.2 ⟨Θ.idxOf a - i, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]
      omega
    · rw [List.getElem_take, List.getElem_drop]
      simp only [Nat.add_sub_cancel' h1, List.getElem_idxOf]

theorem isRun_of_infix {Θ : List X} (hΘ : Θ.Nodup) {l : List X} (hl : l <:+: Θ) (hne : l ≠ []) :
    IsRun Θ l.toFinset := by
  obtain ⟨k, hk, hget⟩ := List.infix_iff_getElem?.1 hl
  have hlen : 0 < l.length := List.length_pos_iff.2 hne
  refine ⟨k, k + l.length - 1, by omega, by omega, ?_⟩
  ext a
  rw [mem_side, List.mem_toFinset]
  constructor
  · intro ha
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ha
    have h1 := hget m hm
    rw [List.getElem?_eq_getElem (by omega), Option.some_inj] at h1
    rw [← h1, hΘ.idxOf_getElem]
    exact ⟨List.getElem_mem _, by omega, by omega⟩
  · rintro ⟨ha, h1, h2⟩
    have hl' := List.idxOf_lt_length_iff.2 ha
    have h3 := hget (Θ.idxOf a - k) (by simp only at h2; omega)
    rw [List.getElem?_eq_getElem (by omega), Option.some_inj] at h3
    simp only [Nat.sub_add_cancel h1, List.getElem_idxOf] at h3
    rw [h3]
    exact List.getElem_mem _

theorem infix_of_isRun {Θ : List X} (hΘ : Θ.Nodup) {B : Finset X} (h : IsRun Θ B) :
    ∃ l, l <:+: Θ ∧ l ≠ [] ∧ l.toFinset = B := by
  obtain ⟨i, j, hij, hj, rfl⟩ := h
  refine ⟨(Θ.drop i).take (j + 1 - i), (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix,
    ?_, ?_⟩
  · rw [← List.length_pos_iff, List.length_take, List.length_drop]
    omega
  · ext a
    rw [List.mem_toFinset, mem_take_drop hΘ, mem_side]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by simp only; omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by simp only at h3; omega⟩

theorem isRun_iff_infix {Θ : List X} (hΘ : Θ.Nodup) {B : Finset X} :
    IsRun Θ B ↔ ∃ l, l <:+: Θ ∧ l ≠ [] ∧ l.toFinset = B :=
  ⟨infix_of_isRun hΘ, fun ⟨_, hl, hne, h⟩ => h ▸ isRun_of_infix hΘ hl hne⟩

end Lists


/-! ### Splits of a finite type and compatible orderings -/

section Splits

open External.BandeltDress1992 (Split IsSplit splitMetric splitDist polygonSplits)
open External.BryantMoulton2004 (IsOrdering IsCompatibleSplit)

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- A split with the side `A` is `{A, Aᶜ}`. -/
theorem split_val_eq_of_mem {S : Split Z} {A : Finset Z} (h : A ∈ S.val) : S.val = {A, Aᶜ} := by
  obtain ⟨B, -, -, hB⟩ := S.2
  rw [hB] at h ⊢
  rcases Finset.mem_insert.1 h with rfl | h
  · rfl
  · rw [Finset.mem_singleton.1 h, compl_compl, Finset.pair_comm]

theorem split_eq_of_mem {S T : Split Z} {A : Finset Z} (hS : A ∈ S.val) (hT : A ∈ T.val) : S = T :=
  Subtype.ext (by rw [split_val_eq_of_mem hS, split_val_eq_of_mem hT])

theorem compl_mem_of_mem {S : Split Z} {A : Finset Z} (h : A ∈ S.val) : Aᶜ ∈ S.val := by
  rw [split_val_eq_of_mem h]
  simp

theorem nonempty_of_mem {S : Split Z} {A : Finset Z} (h : A ∈ S.val) : A.Nonempty := by
  obtain ⟨B, hB₁, hB₂, hB⟩ := S.2
  rw [hB] at h
  rcases Finset.mem_insert.1 h with rfl | h
  · exact hB₁
  · rw [Finset.mem_singleton.1 h]; exact hB₂

theorem splitMetric_of_mem {S : Split Z} {A : Finset Z} (h : A ∈ S.val) (u v : Z) :
    splitMetric S u v = if u ∈ A then (if v ∈ A then 0 else 1) else (if v ∈ A then 1 else 0) := by
  unfold splitMetric
  rw [split_val_eq_of_mem h]
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv]

/-- The split `{A, Aᶜ}`. -/
def splitOf (A : Finset Z) (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : Split Z := ⟨{A, Aᶜ}, A, h₁, h₂, rfl⟩

theorem mem_splitOf (A : Finset Z) (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) : A ∈ (splitOf A h₁ h₂).val := by
  simp [splitOf]

theorem sum_ite_mem_split {A : Finset Z} (h₁ : A.Nonempty) (h₂ : Aᶜ.Nonempty) (f : Split Z → ℝ) :
    ∑ S, (if A ∈ S.val then f S else 0) = f (splitOf A h₁ h₂) := by
  rw [sum_eq_single (splitOf A h₁ h₂)]
  · simp [mem_splitOf A h₁ h₂]
  · intro S _ hS
    simp only [ite_eq_right_iff]
    exact fun h => absurd (split_eq_of_mem h (mem_splitOf A h₁ h₂)) hS
  · simp

omit [Fintype Z] in
theorem side_nonempty {Θ : List Z} (hΘ : Θ.Nodup) {p : ℕ × ℕ} (hp : p ∈ arcs Θ.length) :
    (side Θ p).Nonempty := by
  rw [mem_arcs] at hp
  exact ⟨Θ[p.1], (getElem_mem_side hΘ (by omega)).2 ⟨le_rfl, hp.2.1⟩⟩

theorem side_compl_nonempty {Θ : List Z} (hΘ : Θ.Nodup) {p : ℕ × ℕ} (hp : p ∈ arcs Θ.length) :
    (side Θ p)ᶜ.Nonempty := by
  rw [mem_arcs] at hp
  exact ⟨Θ[0], Finset.mem_compl.2 fun h => by rw [getElem_mem_side hΘ (by omega)] at h; omega⟩

theorem splitMetric_side {Θ : List Z} (hΘ : IsOrdering univ Θ) {S : Split Z} {p : ℕ × ℕ}
    (h : side Θ p ∈ S.val) (u v : Z) : splitMetric S u v = sep p (Θ.idxOf u) (Θ.idxOf v) := by
  have hm : ∀ x, x ∈ Θ := fun x => (hΘ.2 x).2 (mem_univ x)
  rw [splitMetric_of_mem h]
  simp only [mem_side, hm, true_and]
  rfl

/-- **The splits of a compatible ordering** (the source's Section 2): if `Θ` is compatible with `d`, `d = d_ω` for the
split weight function `ω` putting the weight `sw(p)` on the split of each arc `p`. -/
theorem exists_split_of_lcompat {Θ : List Z} (hΘ : IsOrdering univ Θ) {d : Z → Z → ℝ} (h : LCompat Θ d) :
    ∃ ω : Split Z → ℝ, (∀ S, 0 ≤ ω S) ∧ splitDist ω = d ∧
      (∀ S, 0 < ω S → ∃ p ∈ arcs Θ.length, 0 < sw Θ.length (dl Θ d) p ∧ side Θ p ∈ S.val) ∧
      ∀ p ∈ arcs Θ.length, ∀ S : Split Z, side Θ p ∈ S.val → sw Θ.length (dl Θ d) p ≤ ω S := by
  have K := lcompat_iff_kal.1 h
  set n := Θ.length
  set w := sw n (dl Θ d)
  have hw : ∀ p ∈ arcs n, 0 ≤ w p := fun p hp => sw_nonneg_of_kal K hp
  have hR := rep_sw K.1 K.2.1
  have hm : ∀ x, x ∈ Θ := fun x => (hΘ.2 x).2 (mem_univ x)
  have hterm : ∀ (S : Split Z) p, p ∈ arcs n → 0 ≤ if side Θ p ∈ S.val then w p else 0 := fun S p hp => by
    split_ifs
    exacts [hw p hp, le_rfl]
  refine ⟨fun S : Split Z => ∑ p ∈ arcs n, if side Θ p ∈ S.val then w p else 0,
    fun S => sum_nonneg fun p hp => hterm S p hp, ?_, ?_, ?_⟩
  · funext u v
    unfold splitDist
    simp only [sum_mul]
    rw [sum_comm]
    have e : ∀ p ∈ arcs n, ∑ S : Split Z, (if side Θ p ∈ S.val then w p else 0) * splitMetric S u v =
        w p * sep p (Θ.idxOf u) (Θ.idxOf v) := by
      intro p hp
      simp only [ite_mul, zero_mul]
      rw [sum_ite_mem_split (side_nonempty hΘ.1 hp) (side_compl_nonempty hΘ.1 hp)
        (fun S => w p * splitMetric S u v), splitMetric_side hΘ (mem_splitOf _ _ _)]
    rw [sum_congr rfl e, ← hR _ _ (List.idxOf_lt_length_iff.2 (hm u)) (List.idxOf_lt_length_iff.2 (hm v)),
      dl_idxOf (hm u) (hm v)]
  · intro S hS
    by_contra hcon
    push Not at hcon
    have : ∑ p ∈ arcs n, (if side Θ p ∈ S.val then w p else 0) ≤ 0 := by
      refine sum_nonpos fun p hp => ?_
      split_ifs with h
      · exact not_lt.1 fun h' => hcon p hp h' h
      · exact le_rfl
    exact absurd hS (not_lt.2 this)
  · intro p hp S hS
    have := single_le_sum (f := fun q => if side Θ q ∈ S.val then w q else 0)
      (fun q hq => hterm S q hq) hp
    simpa [hS] using this

/-- **A split weight function whose splits have runs of `Θ` as sides gives a compatible ordering.** -/
theorem lcompat_of_split {Θ : List Z} (hΘ : IsOrdering univ Θ) {ω : Split Z → ℝ} (hω : ∀ S, 0 ≤ ω S)
    {d : Z → Z → ℝ} (hd : splitDist ω = d) (hc : ∀ S, 0 < ω S → ∃ A ∈ S.val, IsRun Θ A) : LCompat Θ d := by
  rw [lcompat_iff_kal]
  refine kal_congr (kal_sum univ ω (fun S s t => if h : s < Θ.length ∧ t < Θ.length then
    splitMetric S Θ[s] Θ[t] else 0) (fun S _ => hω S) ?_) ?_
  · intro S _ hS
    obtain ⟨A, hA, i, j, hij, hj, rfl⟩ := hc S (lt_of_le_of_ne (hω S) (Ne.symm hS))
    refine kal_congr (kal_sep Θ.length (i, j)) fun s t hs ht => ?_
    simp only [hs, ht, and_self, dite_true]
    rw [splitMetric_of_mem hA]
    simp only [getElem_mem_side hΘ.1 hs, getElem_mem_side hΘ.1 ht]
    rfl
  · intro s t hs ht
    rw [dl_eq hs ht, ← hd]
    simp only [splitDist, hs, ht, and_self, dite_true]

omit [Fintype Z] in
theorem toFinset_take_drop {Θ : List Z} (hΘ : Θ.Nodup) {i j : ℕ} :
    ((Θ.drop i).take (j + 1 - i)).toFinset = side Θ (i, j) := by
  ext a
  rw [List.mem_toFinset, mem_take_drop hΘ, mem_side]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by simp only; omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by simp only at h3; omega⟩

/-- A split with a side that is a run of the ordering `Θ` is a split of the polygon of `Θ` (Bandelt, Dress 1992): the
side avoiding the first element is a run of the others. -/
theorem mem_polygonSplits_of_isRun {Θ : List Z} (hΘ : IsOrdering univ Θ) {S : Split Z} {A : Finset Z}
    (hA : A ∈ S.val) (hr : IsRun Θ A) : S ∈ polygonSplits Θ := by
  have tail : ∀ i j, 1 ≤ i → i ≤ j → j < Θ.length → side Θ (i, j) ∈ S.val → S ∈ polygonSplits Θ := by
    intro i j hi hij hj hm
    refine ⟨(Θ.tail.drop (i - 1)).take (j + 1 - i), (List.take_prefix _ _).isInfix.trans
      (List.drop_suffix _ _).isInfix, ?_, ?_⟩
    · rw [← List.length_pos_iff, List.length_take, List.length_drop, List.length_tail]
      omega
    · rw [List.drop_tail, Nat.sub_add_cancel hi, toFinset_take_drop hΘ.1]
      exact hm
  obtain ⟨i, j, hij, hj, rfl⟩ := hr
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hne := nonempty_of_mem (compl_mem_of_mem hA)
    have hm : ∀ x, x ∈ Θ := fun x => (hΘ.2 x).2 (mem_univ x)
    have hc : (side Θ (0, j))ᶜ = side Θ (j + 1, Θ.length - 1) := by
      ext x
      have := List.idxOf_lt_length_iff.2 (hm x)
      simp only [Finset.mem_compl, mem_side, hm x, true_and]
      omega
    have hj' : j + 1 ≤ Θ.length - 1 := by
      obtain ⟨x, hx⟩ := hne
      rw [hc, mem_side] at hx
      simp only at hx
      omega
    exact tail (j + 1) (Θ.length - 1) (by omega) hj' (by omega) (hc ▸ compl_mem_of_mem hA)
  · exact tail i j hi hij hj hA

/-- A split system whose splits have runs of an ordering as sides is circular in the sense of Bandelt, Dress 1992. -/
theorem isCircular_of_isRun {Θ : List Z} (hΘ : IsOrdering univ Θ) {𝒮 : Set (Split Z)}
    (h : ∀ S ∈ 𝒮, ∃ A ∈ S.val, IsRun Θ A) : External.BandeltDress1992.IsCircular 𝒮 :=
  ⟨Θ, hΘ.1, fun x => (hΘ.2 x).2 (mem_univ x), fun S hS =>
    let ⟨_, hA, hr⟩ := h S hS
    mem_polygonSplits_of_isRun hΘ hA hr⟩

/-- **Uniqueness of the representation** (Section 2, from Bandelt, Dress 1992): two split weight functions compatible
with orderings and with the same distance are equal. -/
theorem eq_of_isRun {Θ₁ Θ₂ : List Z} (h₁ : IsOrdering univ Θ₁) (h₂ : IsOrdering univ Θ₂) {ω₁ ω₂ : Split Z → ℝ}
    (hω₁ : ∀ S, 0 ≤ ω₁ S) (hω₂ : ∀ S, 0 ≤ ω₂ S) (h : splitDist ω₁ = splitDist ω₂)
    (hc₁ : ∀ S, 0 < ω₁ S → ∃ A ∈ S.val, IsRun Θ₁ A) (hc₂ : ∀ S, 0 < ω₂ S → ∃ A ∈ S.val, IsRun Θ₂ A) :
    ω₁ = ω₂ :=
  External.BandeltDress1992.eq_of_splitDist_eq_of_isCircular hω₁ hω₂
    (isCircular_of_isRun h₁ fun S hS => hc₁ S (lt_of_le_of_ne (hω₁ S) (Ne.symm hS)))
    (isCircular_of_isRun h₂ fun S hS => hc₂ S (lt_of_le_of_ne (hω₂ S) (Ne.symm hS))) h

/-- **A split of positive weight for one compatible ordering is a split of every other one.** -/
theorem isRun_or_compl {Θ₁ Θ₂ : List Z} (h₁ : IsOrdering univ Θ₁) (h₂ : IsOrdering univ Θ₂) {d : Z → Z → ℝ}
    (hc₁ : LCompat Θ₁ d) (hc₂ : LCompat Θ₂ d) {p : ℕ × ℕ} (hp : p ∈ arcs Θ₁.length)
    (hpos : 0 < sw Θ₁.length (dl Θ₁ d) p) : IsRun Θ₂ (side Θ₁ p) ∨ IsRun Θ₂ (side Θ₁ p)ᶜ := by
  obtain ⟨ω₁, hω₁, hd₁, hs₁, hl₁⟩ := exists_split_of_lcompat h₁ hc₁
  obtain ⟨ω₂, hω₂, hd₂, hs₂, -⟩ := exists_split_of_lcompat h₂ hc₂
  have heq : ω₁ = ω₂ := eq_of_isRun h₁ h₂ hω₁ hω₂ (hd₁.trans hd₂.symm)
    (fun S hS => let ⟨_, hq, _, hm⟩ := hs₁ S hS; ⟨_, hm, isRun_side hq⟩)
    (fun S hS => let ⟨_, hq, _, hm⟩ := hs₂ S hS; ⟨_, hm, isRun_side hq⟩)
  set S := splitOf (side Θ₁ p) (side_nonempty h₁.1 hp) (side_compl_nonempty h₁.1 hp)
  have hS : side Θ₁ p ∈ S.val := mem_splitOf _ _ _
  have h1 : 0 < ω₂ S := heq ▸ hpos.trans_le (hl₁ p hp S hS)
  obtain ⟨q, hq, -, hm⟩ := hs₂ S h1
  rw [split_val_eq_of_mem hS] at hm
  rcases Finset.mem_insert.1 hm with h | h
  · exact Or.inl (h ▸ isRun_side hq)
  · exact Or.inr (Finset.mem_singleton.1 h ▸ isRun_side hq)

/-- **An ordering in which every split of positive weight of a compatible ordering is a split is compatible.** -/
theorem lcompat_of_isRun {Θ₁ Θ₂ : List Z} (h₁ : IsOrdering univ Θ₁) (h₂ : IsOrdering univ Θ₂)
    {d : Z → Z → ℝ} (hc₁ : LCompat Θ₁ d)
    (hrun : ∀ p ∈ arcs Θ₁.length, 0 < sw Θ₁.length (dl Θ₁ d) p →
      IsRun Θ₂ (side Θ₁ p) ∨ IsRun Θ₂ (side Θ₁ p)ᶜ) : LCompat Θ₂ d := by
  obtain ⟨ω, hω, hd, hs, -⟩ := exists_split_of_lcompat h₁ hc₁
  refine lcompat_of_split h₂ hω hd fun S hS => ?_
  obtain ⟨p, hp, hpos, hm⟩ := hs S hS
  rcases hrun p hp hpos with h | h
  · exact ⟨_, hm, h⟩
  · exact ⟨_, compl_mem_of_mem hm, h⟩

/-- **An ordering of the taxa is compatible with `d` in the sense of the source exactly when it is in the sense of
`LCompat`.** -/
theorem lcompat_iff_exists_split {Θ : List Z} (hΘ : IsOrdering univ Θ) {d : Z → Z → ℝ} :
    LCompat Θ d ↔ ∃ ω : Split Z → ℝ, (∀ S, 0 ≤ ω S) ∧ d = splitDist ω ∧
      ∀ S, 0 < ω S → IsCompatibleSplit Θ S := by
  constructor
  · intro h
    obtain ⟨ω, hω, hd, hs, -⟩ := exists_split_of_lcompat hΘ h
    refine ⟨ω, hω, hd.symm, fun S hS => ?_⟩
    obtain ⟨p, hp, -, hm⟩ := hs S hS
    obtain ⟨l, hl, hne, he⟩ := infix_of_isRun hΘ.1 (isRun_side hp)
    exact ⟨l, hl, hne, he ▸ hm⟩
  · rintro ⟨ω, hω, hd, hc⟩
    refine lcompat_of_split hΘ hω hd.symm fun S hS => ?_
    obtain ⟨l, hl, hne, hm⟩ := hc S hS
    exact ⟨_, hm, isRun_of_infix hΘ.1 hl hne⟩

end Splits


/-! ### Orderings of a finite set of taxa -/

section Transfer

open External.BandeltDress1992 (Split splitDist)
open External.BryantMoulton2004 (IsOrdering)

variable {X : Type*} [DecidableEq X]

/-- The list `Θ` of elements of `Y`, as a list of the subtype `↥Y`. -/
def toSub (Θ : List X) (Y : Finset X) (h : ∀ a ∈ Θ, a ∈ Y) : List ↥Y := Θ.pmap Subtype.mk h

variable {Θ : List X} {Y : Finset X} {h : ∀ a ∈ Θ, a ∈ Y}

omit [DecidableEq X] in
theorem length_toSub : (toSub Θ Y h).length = Θ.length := List.length_pmap

omit [DecidableEq X] in
theorem getElem_toSub {k : ℕ} (hk : k < (toSub Θ Y h).length) :
    ((toSub Θ Y h)[k]).val = Θ[k]'(length_toSub ▸ hk) := by
  simp [toSub, List.getElem_pmap]

omit [DecidableEq X] in
theorem mem_toSub {z : ↥Y} : z ∈ toSub Θ Y h ↔ z.val ∈ Θ := by
  simp only [toSub, List.mem_pmap]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hz; exact ⟨z.val, hz, rfl⟩

omit [DecidableEq X] in
theorem nodup_toSub (hΘ : Θ.Nodup) : (toSub Θ Y h).Nodup :=
  hΘ.pmap fun _ _ _ _ e => congrArg Subtype.val e

theorem idxOf_toSub (hΘ : Θ.Nodup) {z : ↥Y} (hz : z.val ∈ Θ) :
    @List.idxOf _ instBEqOfDecidableEq z (toSub Θ Y h) = Θ.idxOf z.val := by
  have hk := List.idxOf_lt_length_iff.2 hz
  have hk' : Θ.idxOf z.val < (toSub Θ Y h).length := by rw [length_toSub]; exact hk
  have e : (toSub Θ Y h)[Θ.idxOf z.val] = z := Subtype.ext (by rw [getElem_toSub]; exact List.getElem_idxOf hk)
  calc _ = @List.idxOf _ instBEqOfDecidableEq (toSub Θ Y h)[Θ.idxOf z.val] (toSub Θ Y h) := by rw [e]
    _ = _ := @List.Nodup.idxOf_getElem _ instBEqOfDecidableEq _ _ (nodup_toSub hΘ) _ hk'

omit [DecidableEq X] in
theorem isOrdering_toSub (hΘ : Θ.Nodup) (hY : ∀ a, a ∈ Θ ↔ a ∈ Y) : IsOrdering univ (toSub Θ Y h) :=
  ⟨nodup_toSub hΘ, fun z => by simp only [mem_toSub, hY, Finset.coe_mem, Finset.mem_univ]⟩

omit [DecidableEq X] in
theorem dl_toSub (d : X → X → ℝ) : dl (toSub Θ Y h) (fun a b => d a b) = dl Θ d := by
  funext p q
  by_cases hpq : p < Θ.length ∧ q < Θ.length
  · have hp : p < (toSub Θ Y h).length := by rw [length_toSub]; exact hpq.1
    have hq : q < (toSub Θ Y h).length := by rw [length_toSub]; exact hpq.2
    rw [dl_eq hp hq, dl_eq hpq.1 hpq.2, getElem_toSub, getElem_toSub]
  · unfold dl
    simp only [length_toSub, hpq, dite_false]

omit [DecidableEq X] in
theorem lcompat_toSub_iff {d : X → X → ℝ} : LCompat (toSub Θ Y h) (fun a b => d a b) ↔ LCompat Θ d := by
  unfold LCompat
  rw [dl_toSub, length_toSub]

theorem side_toSub (hΘ : Θ.Nodup) (p : ℕ × ℕ) : side (toSub Θ Y h) p = (side Θ p).subtype (· ∈ Y) := by
  ext z
  simp only [mem_side, Finset.mem_subtype, mem_toSub]
  constructor
  · rintro ⟨h1, h2⟩
    rw [idxOf_toSub hΘ h1] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [idxOf_toSub hΘ h1]
    exact ⟨h1, h2⟩

theorem map_subtype_side (hY : ∀ a ∈ Θ, a ∈ Y) (p : ℕ × ℕ) :
    ((side Θ p).subtype (· ∈ Y)).map (Function.Embedding.subtype _) = side Θ p := by
  rw [Finset.subtype_map]
  exact Finset.filter_true_of_mem fun a ha => hY a (mem_side.1 ha).1

theorem map_compl_subtype (s : Finset X) :
    ((s.subtype (· ∈ Y))ᶜ).map (Function.Embedding.subtype _) = Y \ s := by
  ext a
  simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_subtype, Function.Embedding.coe_subtype,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
  · rintro ⟨ha, hs⟩; exact ⟨⟨a, ha⟩, hs, rfl⟩

theorem isRun_toSub_iff (hΘ : Θ.Nodup) {B : Finset ↥Y} :
    IsRun (toSub Θ Y h) B ↔ IsRun Θ (B.map (Function.Embedding.subtype _)) := by
  unfold IsRun
  simp only [length_toSub, side_toSub hΘ]
  constructor
  · rintro ⟨i, j, hij, hj, rfl⟩
    exact ⟨i, j, hij, hj, map_subtype_side h _⟩
  · rintro ⟨i, j, hij, hj, he⟩
    refine ⟨i, j, hij, hj, ?_⟩
    ext z
    rw [Finset.mem_subtype, ← he]
    simp

/-- **A split of positive weight for one compatible ordering is a split of every other one**, for lists of taxa:
its side, or the complement of its side, is a run of the other ordering. -/
theorem isRun_or_sdiff {Θ₁ Θ₂ : List X} (h₁ : Θ₁.Nodup) (h₂ : Θ₂.Nodup) (hm : ∀ a, a ∈ Θ₁ ↔ a ∈ Θ₂)
    {d : X → X → ℝ} (hc₁ : LCompat Θ₁ d) (hc₂ : LCompat Θ₂ d) {p : ℕ × ℕ} (hp : p ∈ arcs Θ₁.length)
    (hpos : 0 < sw Θ₁.length (dl Θ₁ d) p) :
    IsRun Θ₂ (side Θ₁ p) ∨ IsRun Θ₂ (Θ₁.toFinset \ side Θ₁ p) := by
  have hY₁ : ∀ a, a ∈ Θ₁ ↔ a ∈ Θ₁.toFinset := fun a => List.mem_toFinset.symm
  have hY₂ : ∀ a, a ∈ Θ₂ ↔ a ∈ Θ₁.toFinset := fun a => (hm a).symm.trans (hY₁ a)
  have r := isRun_or_compl (Θ₁ := toSub Θ₁ Θ₁.toFinset fun a ha => (hY₁ a).1 ha)
    (Θ₂ := toSub Θ₂ Θ₁.toFinset fun a ha => (hY₂ a).1 ha) (isOrdering_toSub h₁ hY₁)
    (isOrdering_toSub h₂ hY₂) (lcompat_toSub_iff.2 hc₁) (lcompat_toSub_iff.2 hc₂)
    (by rwa [length_toSub]) (by rwa [length_toSub, dl_toSub])
  rwa [side_toSub h₁, isRun_toSub_iff h₂, isRun_toSub_iff h₂, map_subtype_side (fun a ha => (hY₁ a).1 ha),
    map_compl_subtype] at r

/-- **An ordering in which every split of positive weight of a compatible ordering is a split is compatible**, for
lists of taxa. -/
theorem lcompat_of_isRun' {Θ₁ Θ₂ : List X} (h₁ : Θ₁.Nodup) (h₂ : Θ₂.Nodup) (hm : ∀ a, a ∈ Θ₁ ↔ a ∈ Θ₂)
    {d : X → X → ℝ} (hc₁ : LCompat Θ₁ d)
    (hrun : ∀ p ∈ arcs Θ₁.length, 0 < sw Θ₁.length (dl Θ₁ d) p →
      IsRun Θ₂ (side Θ₁ p) ∨ IsRun Θ₂ (Θ₁.toFinset \ side Θ₁ p)) : LCompat Θ₂ d := by
  have hY₁ : ∀ a, a ∈ Θ₁ ↔ a ∈ Θ₁.toFinset := fun a => List.mem_toFinset.symm
  have hY₂ : ∀ a, a ∈ Θ₂ ↔ a ∈ Θ₁.toFinset := fun a => (hm a).symm.trans (hY₁ a)
  rw [← lcompat_toSub_iff (h := fun a ha => (hY₂ a).1 ha)]
  refine lcompat_of_isRun (Θ₁ := toSub Θ₁ Θ₁.toFinset fun a ha => (hY₁ a).1 ha) (isOrdering_toSub h₁ hY₁)
    (isOrdering_toSub h₂ hY₂) (lcompat_toSub_iff.2 hc₁) fun p hp hpos => ?_
  rw [length_toSub] at hp
  rw [length_toSub, dl_toSub] at hpos
  rw [side_toSub h₁, isRun_toSub_iff h₂, isRun_toSub_iff h₂, map_subtype_side (fun a ha => (hY₁ a).1 ha),
    map_compl_subtype]
  exact hrun p hp hpos

/-- A split weight function on the subtype `↥Y` whose splits have runs of `Θ₀` as sides gives a compatible
ordering. -/
theorem lcompat_of_splitOn {Θ₀ : List X} (h₀ : IsOrdering Y Θ₀) {ω : Split ↥Y → ℝ} (hω : ∀ S, 0 ≤ ω S)
    {d : X → X → ℝ} (hd : ∀ a b : ↥Y, d a b = splitDist ω a b)
    (hc : ∀ S, 0 < ω S → ∃ l : List X, l <:+: Θ₀ ∧ l ≠ [] ∧ ∃ A ∈ S.val,
      l.toFinset = A.map (Function.Embedding.subtype (· ∈ Y))) : LCompat Θ₀ d := by
  rw [← lcompat_toSub_iff (h := fun a ha => (h₀.2 a).1 ha)]
  refine lcompat_of_split (isOrdering_toSub h₀.1 h₀.2) hω (funext fun a => funext fun b => (hd a b).symm)
    fun S hS => ?_
  obtain ⟨l, hl, hne, A, hA, he⟩ := hc S hS
  exact ⟨A, hA, (isRun_toSub_iff h₀.1).2 (he ▸ isRun_of_infix h₀.1 hl hne)⟩

/-- **Uniqueness, for split weight functions on `↥Y`**: if the splits of positive weight of `ω` have runs of an
ordering `Θ₀` of `Y` as sides, and `d = d_ω` is compatible with another ordering `Θ` of `Y`, then the splits of
positive weight of `ω` have runs of `Θ` as sides. -/
theorem splitOn_of_lcompat {Θ₀ Θ : List X} (h₀ : IsOrdering Y Θ₀) (hΘ : IsOrdering Y Θ) {ω : Split ↥Y → ℝ}
    (hω : ∀ S, 0 ≤ ω S) {d : X → X → ℝ} (hd : ∀ a b : ↥Y, d a b = splitDist ω a b)
    (hc : ∀ S, 0 < ω S → ∃ l : List X, l <:+: Θ₀ ∧ l ≠ [] ∧ ∃ A ∈ S.val,
      l.toFinset = A.map (Function.Embedding.subtype (· ∈ Y))) (h : LCompat Θ d) :
    ∀ S, 0 < ω S → ∃ l : List X, l <:+: Θ ∧ l ≠ [] ∧ ∃ A ∈ S.val,
      l.toFinset = A.map (Function.Embedding.subtype (· ∈ Y)) := by
  have hL := lcompat_toSub_iff (h := fun a ha => (hΘ.2 a).1 ha) |>.2 h
  obtain ⟨ω', hω', hd', hs', -⟩ := exists_split_of_lcompat (isOrdering_toSub hΘ.1 hΘ.2) hL
  have heq : ω = ω' := eq_of_isRun (isOrdering_toSub (h := fun a ha => (h₀.2 a).1 ha) h₀.1 h₀.2)
    (isOrdering_toSub hΘ.1 hΘ.2) hω hω'
    ((funext fun a => funext fun b => (hd a b).symm).trans hd'.symm)
    (fun S hS => let ⟨l, hl, hne, A, hA, he⟩ := hc S hS
      ⟨A, hA, (isRun_toSub_iff h₀.1).2 (he ▸ isRun_of_infix h₀.1 hl hne)⟩)
    (fun S hS => let ⟨_, hq, _, hm⟩ := hs' S hS; ⟨_, hm, isRun_side hq⟩)
  intro S hS
  obtain ⟨p, hp, -, hm⟩ := hs' S (heq ▸ hS)
  rw [length_toSub] at hp
  obtain ⟨l, hl, hne, he⟩ := infix_of_isRun hΘ.1 (isRun_side hp)
  refine ⟨l, hl, hne, _, hm, ?_⟩
  rw [side_toSub hΘ.1, map_subtype_side (fun a ha => (hΘ.2 a).1 ha), he]

end Transfer


end BMS
