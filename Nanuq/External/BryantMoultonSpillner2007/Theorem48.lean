module

public import Nanuq.External.BryantMoultonSpillner2007.Reduction

/-!
# Bryant, Moulton, Spillner 2007: Lemma 4.7 and Theorem 4.8

* `BMS.qList`: the `Q`-criterion of Theorem 4.8 on the elements of an ordering `Θ`,
  `Q(x, y) = (n - 2) d(x, y) - ∑_{z} d(x, z) - ∑_{z} d(y, z)`, `n` the number of elements.
* `BMS.qPos`, `BMS.lam`: the same criterion for a function of two positions `0, …, n - 1`, and the quantity
  `λ = ∑_{l < q} Q(l, l + 1) - q Q(0, q)` of Lemma 4.7, for the positions `0` and `q` (the source's `x₁` and `x_r`,
  `r = q + 1`).
* `BMS.lemma4_7`: **Lemma 4.7**, the signs of `λ` on the split metrics of the arcs, for `3 ≤ r ≤ ⌊n/2⌋ + 1`.
* `BMS.theorem4_8_list`: **Theorem 4.8**, for the elements of an ordering compatible with `d`: two elements `x, y`
  minimizing `Q` are neighbours in an ordering of the same elements compatible with `d`.

The proof of Theorem 4.8 takes `x = x₁`, `y = x_r` and "without loss of generality, `2 ≤ r ≤ ⌈n/2⌉`". A rotation or a
reversal of the ordering gives `2 ≤ r ≤ ⌊n/2⌋ + 1`, and the bound `⌈n/2⌉` misses `y` opposite `x` for an even `n` (for
`n = 4`, `x₁` and `x₃`). Lemma 4.7 is stated here for `3 ≤ r ≤ ⌊n/2⌋ + 1`. Its statement holds in that range, but the
step "`λ(S) < 0` if `i < j`" of its case (iii) does not: for an even `n ≥ 6` and `r = n/2 + 1`, `λ(S) = 0` at `i = 2`,
`j = n/2`. Only `λ(S) ≤ 0` is used there, as the splits of case (iii) avoid `x₁` and `x_r`.
-/

@[expose] public noncomputable section

open Finset

namespace BMS

variable {X : Type*} [DecidableEq X]

/-- The `Q`-criterion on the elements of the list `Θ` (Theorem 4.8): `(n - 2) d(u, v) - ∑_w d(u, w) - ∑_w d(v, w)`,
the sums over the elements `w` of `Θ`, `n` their number. -/
def qList (Θ : List X) (d : X → X → ℝ) (u v : X) : ℝ :=
  ((Θ.length : ℝ) - 2) * d u v - ∑ w ∈ Θ.toFinset, d u w - ∑ w ∈ Θ.toFinset, d v w

/-! ### The `Q`-criterion on positions and Lemma 4.7 -/

/-- The `Q`-criterion of a function `D` of two positions among `0, …, n - 1`:
`Q(u, v) = (n - 2) D(u, v) - ∑_k D(u, k) - ∑_k D(v, k)`. On the split metric `δ_S` of a split `S` it is the source's
`Q_S` (Lemma 4.7). -/
def qPos (n : ℕ) (D : ℕ → ℕ → ℝ) (u v : ℕ) : ℝ :=
  ((n : ℝ) - 2) * D u v - ∑ k ∈ range n, D u k - ∑ k ∈ range n, D v k

/-- The quantity `λ` of Lemma 4.7 for the positions `0` and `q`, the source's `x₁` and `x_r` with `r = q + 1`:
`λ = ∑_{l < q} Q(l, l + 1) - q Q(0, q)`. -/
def lam (n q : ℕ) (D : ℕ → ℕ → ℝ) : ℝ :=
  ∑ l ∈ range q, qPos n D l (l + 1) - q * qPos n D 0 q

/-- `Q` is linear in the distance. -/
private theorem qPos_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℕ → ℕ → ℝ) (n u v : ℕ) :
    qPos n (fun a b => ∑ p ∈ s, w p * f p a b) u v = ∑ p ∈ s, w p * qPos n (f p) u v := by
  unfold qPos
  have e : ∀ a, ∑ k ∈ range n, ∑ p ∈ s, w p * f p a k = ∑ p ∈ s, w p * ∑ k ∈ range n, f p a k := fun a => by
    rw [sum_comm]
    simp only [mul_sum]
  rw [e u, e v, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

/-- `λ` is linear in the distance. -/
private theorem lam_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℕ → ℕ → ℝ) (n q : ℕ) :
    lam n q (fun a b => ∑ p ∈ s, w p * f p a b) = ∑ p ∈ s, w p * lam n q (f p) := by
  unfold lam
  simp only [qPos_sum s w f]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by rw [mul_sub, mul_sum]; ring

/-- `λ` only reads the distance on the positions `0, …, n - 1`. -/
private theorem lam_congr {n q : ℕ} {D D' : ℕ → ℕ → ℝ} (hq : q < n) (e : ∀ s t, s < n → t < n → D s t = D' s t) :
    lam n q D = lam n q D' := by
  have hQ : ∀ u v, u < n → v < n → qPos n D u v = qPos n D' u v := fun u v hu hv => by
    unfold qPos
    rw [e u v hu hv, sum_congr rfl fun k hk => e u k hu (mem_range.1 hk),
      sum_congr rfl fun k hk => e v k hv (mem_range.1 hk)]
  unfold lam
  rw [sum_congr rfl fun l hl => hQ l (l + 1) (by rw [mem_range] at hl; omega) (by rw [mem_range] at hl; omega),
    hQ 0 q (by omega) hq]

/-- The indicator of the arc `{i, …, j}` on the positions. -/
private def ind (i j u : ℕ) : ℝ := if i ≤ u ∧ u ≤ j then 1 else 0

/-- The number of positions of the arc `{i, …, j}` in a set of positions. -/
private theorem sum_ind {s t : Finset ℕ} {i j : ℕ} (h : s.filter (fun k => i ≤ k ∧ k ≤ j) = t) :
    ∑ k ∈ s, ind i j k = t.card := by
  simp only [ind]
  rw [sum_boole, h]

/-- The table entries `∑_k δ_S(u, k)`: `|A|` for `u ∉ A`, `n - |A|` for `u ∈ A`, with `A = {i, …, j}`. -/
private theorem sum_sep_row {n i j : ℕ} (hij : i ≤ j) (hj : j < n) (u : ℕ) :
    ∑ k ∈ range n, sep (i, j) u k =
      ((j : ℝ) + 1 - i) + ind i j u * ((n : ℝ) - 2 * ((j : ℝ) + 1 - i)) := by
  have hc : ∑ k ∈ range n, ind i j k = (j : ℝ) + 1 - i := by
    rw [sum_ind (t := Icc i j) (by ext k; simp only [mem_filter, mem_range, mem_Icc]; omega), Nat.card_Icc,
      Nat.cast_sub (by omega)]
    push_cast
    ring
  by_cases hu : i ≤ u ∧ u ≤ j
  · have e : ∀ k, sep (i, j) u k = 1 - ind i j k := fun k => by
      unfold sep ind
      dsimp only
      rw [ite_eq_left hu]
      split_ifs <;> norm_num
    simp only [e, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, hc]
    unfold ind
    rw [ite_eq_left hu]
    ring
  · have e : ∀ k, sep (i, j) u k = ind i j k := fun k => by
      unfold sep ind
      dsimp only
      rw [ite_eq_right hu]
    simp only [e, hc]
    unfold ind
    rw [ite_eq_right hu]
    ring

/-- The number of `l < q` with `δ_S(l, l + 1) = 1`: the path `0, 1, …, q` enters the arc `{i, …, j}` if `i ≤ q`, and
leaves it if `j < q`. -/
private theorem sum_sep_succ {i j q : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    ∑ l ∈ range q, sep (i, j) l (l + 1) = (if i ≤ q then 1 else 0) + (if j < q then 1 else 0) := by
  have e : ∀ l, sep (i, j) l (l + 1) = (if l = i - 1 then 1 else 0) + (if l = j then 1 else 0) := fun l => by
    unfold sep
    dsimp only
    split_ifs <;> first | omega | norm_num
  simp only [e, sum_add_distrib, sum_ite_eq', mem_range]
  split_ifs <;> first | omega | norm_num

/-- **The computation of `λ(S)`** for the split metric of the arc `A = {i, …, j}`, from the entries of the source's
Table 2: `∑_{l < q} δ_S(x_l, x_{l+1})`, `δ_S(x₁, x_r)`, and `∑_k δ_S(u, k)`, which is `|A|` or `n - |A|`. -/
private theorem lam_sep {n q i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < n) :
    lam n q (sep (i, j)) =
      ((n : ℝ) - 2) * ((if i ≤ q then 1 else 0) + (if j < q then 1 else 0))
        - 2 * ((n : ℝ) - 2 * ((j : ℝ) + 1 - i)) * ∑ l ∈ range q, ind i j l
        + ind i j q * (((q : ℝ) - 1) * ((n : ℝ) - 2 * ((j : ℝ) + 1 - i)) - q * ((n : ℝ) - 2)) := by
  have h0q : sep (i, j) 0 q = ind i j q := by
    unfold sep ind
    dsimp only
    rw [ite_eq_right (by omega)]
  have h0 : ind i j 0 = 0 := by
    unfold ind
    rw [ite_eq_right (by omega)]
  have hs : ∑ l ∈ range q, ind i j (l + 1) = ∑ l ∈ range q, ind i j l + ind i j q := by
    have h1 := sum_range_succ' (fun l => ind i j l) q
    have h2 := sum_range_succ (fun l => ind i j l) q
    rw [h0, add_zero] at h1
    rw [← h1, h2]
  unfold lam qPos
  simp only [sum_sep_row hij hj, h0q, h0]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_sep_succ hi hij, sum_add_distrib, sum_add_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, ← sum_mul, hs]
  ring

/-- **Lemma 4.7**: "Let `Θ = x₁, x₂, …, xₙ` be an ordering of `M` that is compatible with circular distance `d` on
`M` and suppose that `3 ≤ r ≤ ⌈n/2⌉`. Let `S = {A, M \ A}` be a split compatible with `Θ` where
`A = {x_i, …, x_j}`. Define `Q_S: M × M → ℝ` by
`Q_S(x_i, x_j) = (n - 2) d_S(x_i, x_j) - ∑_{k=1}^n d_S(x_i, x_k) - ∑_{k=1}^n d_S(x_j, x_k)` and let
`λ(S) = ∑_{l=1}^{r-1} Q_S(x_l, x_{l+1}) - (r - 1) Q_S(x₁, x_r)`. (i) If `min{|A|, |M \ A|} > 1` and
`|A ∩ {x₁, x_r}| = 1` then `λ(S) < 0`. (ii) Any other split `S` compatible with `Θ` satisfies `λ(S) ≤ 0`."

On the positions `0, …, n - 1` (`x_k` at the position `k - 1`, `x_r` at `q = r - 1`), for `2 ≤ q` and `2q ≤ n`, that
is `3 ≤ r ≤ ⌊n/2⌋ + 1`, and the arc `A = {i, …, j}` avoiding `x₁`, of `|A| = j + 1 - i` elements, which meets
`{x₁, x_r}` exactly when `i ≤ q ≤ j`. Here `λ(S) ≤ 0` for every split, and `λ(S) < 0` in the case (i).

The source's proof: the expansion of `λ(S)` and its value in the cases of Table 1, from the entries of Table 2
(`lam_sep`). The source's sides avoid `x_n`, the arcs here avoid `x₁`, and the cases of Table 1 group as follows. The
arcs between `x₁` and `x_r` (the source's case (iii)) have `λ(S) = 2(|A| - 1)(2|A| + 2 - n) ≤ 0`, as
`2|A| + 2 ≤ 2q ≤ n`. The arcs after `x_r` (the source's cases (ii) and (v)) have `λ(S) = 0`. The arcs holding `x_r`
(the source's cases (i) and (iv)) have `λ(S) = -2(q - i)(n - |A| - 1) - 2(i - 1)(|A| - 1)`, which is
`≤ -2(q - 1) < 0` when `|A| ≥ 2` and `n - |A| ≥ 2`.

Departure from the paper: the range `3 ≤ r ≤ ⌊n/2⌋ + 1`, which the proof of Theorem 4.8 needs, in place of
`3 ≤ r ≤ ⌈n/2⌉`. In that range the source's case (iii) gives only `λ(S) ≤ 0`: its `λ(S) < 0` for `i < j` fails at
`r = n/2 + 1`, `i = 2`, `j = n/2` for an even `n ≥ 6` (`n = 6`, `A = {x₂, x₃}`). The splits of case (iii) avoid `x₁`
and `x_r` and fall under part (ii), which asks only `λ(S) ≤ 0`. -/
theorem lemma4_7 {n q i j : ℕ} (hq : 2 ≤ q) (hqn : 2 * q ≤ n) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < n) :
    lam n q (sep (i, j)) ≤ 0 ∧
      (2 ≤ j + 1 - i → 2 ≤ n - (j + 1 - i) → i ≤ q → q ≤ j → lam n q (sep (i, j)) < 0) := by
  rw [lam_sep hi hij hj]
  have ri : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have rij : (i : ℝ) ≤ j := by exact_mod_cast hij
  have rj : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  rcases lt_or_ge j q with hjq | hqj
  · -- the arcs between `x₁` and `x_r`
    have hC : ∑ l ∈ range q, ind i j l = (j : ℝ) + 1 - i := by
      rw [sum_ind (t := Icc i j) (by ext k; simp only [mem_filter, mem_range, mem_Icc]; omega), Nat.card_Icc,
        Nat.cast_sub (by omega)]
      push_cast
      ring
    have hX : ind i j q = 0 := by
      unfold ind
      rw [ite_eq_right (by omega)]
    rw [hC, hX, ite_eq_left (by omega), ite_eq_left hjq]
    refine ⟨?_, fun _ _ _ h => absurd h (by omega)⟩
    have r2 : (2 : ℝ) * (j + 2) ≤ n + 2 * i := by
      have : 2 * (j + 2) ≤ n + 2 * i := by omega
      exact_mod_cast this
    nlinarith [mul_nonneg (sub_nonneg.2 rij) (show (0 : ℝ) ≤ n + 2 * i - 2 * (j + 2) by linarith)]
  rcases lt_or_ge q i with hqi | hiq
  · -- the arcs after `x_r`
    have hC : ∑ l ∈ range q, ind i j l = 0 := by
      rw [sum_ind (t := ∅) (by ext k; simp only [mem_filter, mem_range, notMem_empty, iff_false]; omega)]
      simp
    have hX : ind i j q = 0 := by
      unfold ind
      rw [ite_eq_right (by omega)]
    rw [hC, hX, ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨by norm_num, fun _ _ h => absurd h (by omega)⟩
  -- the arcs holding `x_r`
  have hC : ∑ l ∈ range q, ind i j l = (q : ℝ) - i := by
    rw [sum_ind (t := Ico i q) (by ext k; simp only [mem_filter, mem_range, mem_Ico]; omega), Nat.card_Ico,
      Nat.cast_sub hiq]
  have hX : ind i j q = 1 := by
    unfold ind
    rw [ite_eq_left ⟨hiq, hqj⟩]
  rw [hC, hX, ite_eq_left hiq, ite_eq_right (by omega)]
  have rq : (i : ℝ) ≤ q := by exact_mod_cast hiq
  have rq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨?_, fun h1 h2 _ _ => ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 rq) (show (0 : ℝ) ≤ n - (j + 1 - i) - 1 by linarith),
      mul_nonneg (sub_nonneg.2 ri) (show (0 : ℝ) ≤ j - i by linarith)]
  · have r1 : (2 : ℝ) + i ≤ j + 1 := by
      have : 2 + i ≤ j + 1 := by omega
      exact_mod_cast this
    have r2 : (2 : ℝ) + (j + 1) ≤ n + i := by
      have : 2 + (j + 1) ≤ n + i := by omega
      exact_mod_cast this
    nlinarith [mul_nonneg (sub_nonneg.2 rq) (show (0 : ℝ) ≤ n - (j + 1 - i) - 2 by linarith),
      mul_nonneg (sub_nonneg.2 ri) (show (0 : ℝ) ≤ j - i - 1 by linarith)]

/-- `λ` of a function of positions with the weights `sw` of the arcs: `λ = ∑_S ω(S) λ(S)`, `λ` being linear and the
function the combination of the split metrics of the arcs with these weights (`rep_sw`). -/
private theorem lam_eq_sum {n q : ℕ} {D : ℕ → ℕ → ℝ} (hK : Kal n D) (hq : q < n) :
    lam n q D = ∑ p ∈ arcs n, sw n D p * lam n q (sep p) := by
  rw [← lam_sum]
  exact lam_congr hq (rep_sw hK.1 hK.2.1)

/-- **The step of Theorem 4.8 on positions**: if `Q(0, q)` is at most every `Q(l, l + 1)`, `l < q`, then
`0 ≤ ∑_S ω(S) λ(S) ≤ 0`, and a split of Lemma 4.7 (i) has the weight `0`. -/
private theorem sw_eq_zero {n q : ℕ} {D : ℕ → ℕ → ℝ} (hK : Kal n D) (hq : 2 ≤ q) (hqn : 2 * q ≤ n)
    (hmin : ∀ l < q, qPos n D 0 q ≤ qPos n D l (l + 1)) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < n)
    (h1 : 2 ≤ j + 1 - i) (h2 : 2 ≤ n - (j + 1 - i)) (hiq : i ≤ q) (hqj : q ≤ j) : sw n D (i, j) = 0 := by
  have hnn : 0 ≤ lam n q D := by
    unfold lam
    have : ∑ l ∈ range q, qPos n D 0 q ≤ ∑ l ∈ range q, qPos n D l (l + 1) :=
      sum_le_sum fun l hl => hmin l (mem_range.1 hl)
    rw [sum_const, card_range, nsmul_eq_mul] at this
    linarith
  rw [lam_eq_sum hK (by omega)] at hnn
  have hle : ∀ p ∈ arcs n, sw n D p * lam n q (sep p) ≤ 0 := fun p hp => by
    obtain ⟨i', j'⟩ := p
    have hp' := mem_arcs.1 hp
    exact mul_nonpos_of_nonneg_of_nonpos (sw_nonneg_of_kal hK hp) (lemma4_7 hq hqn hp'.1 hp'.2.1 hp'.2.2).1
  have hz := (sum_eq_zero_iff_of_nonpos hle).1 (le_antisymm (sum_nonpos hle) hnn) (i, j)
    (mem_arcs.2 ⟨hi, hij, hj⟩)
  rcases mul_eq_zero.1 hz with h | h
  · exact h
  · exact absurd h ((lemma4_7 hq hqn hi hij hj).2 h1 h2 hiq hqj).ne

/-! ### Theorem 4.8 -/

/-- The sum over the elements of `Θ` as a sum over the positions. -/
private theorem sum_toFinset {Θ : List X} (hΘ : Θ.Nodup) (d : X → X → ℝ) {u : ℕ} (hu : u < Θ.length) :
    ∑ w ∈ Θ.toFinset, d Θ[u] w = ∑ k ∈ range Θ.length, dl Θ d u k := by
  symm
  refine sum_bij (fun k hk => Θ[k]'(mem_range.1 hk)) (fun k hk => List.mem_toFinset.2 (List.getElem_mem _))
    (fun a ha b hb e => hΘ.getElem_inj_iff.1 e) (fun w hw => ?_) (fun k hk => dl_eq hu (mem_range.1 hk))
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hw)
  exact ⟨k, mem_range.2 hk, rfl⟩

/-- `qList` on the elements at the positions `u, v` is `qPos` on the positions. -/
private theorem qList_getElem {Θ : List X} (hΘ : Θ.Nodup) (d : X → X → ℝ) {u v : ℕ} (hu : u < Θ.length)
    (hv : v < Θ.length) : qList Θ d Θ[u] Θ[v] = qPos Θ.length (dl Θ d) u v := by
  unfold qList qPos
  rw [sum_toFinset hΘ d hu, sum_toFinset hΘ d hv, dl_eq hu hv]

/-- `qList` depends on the ordering only through its elements. -/
private theorem qList_congr {Θ Θ' : List X} (h : Θ.Nodup) (h' : Θ'.Nodup) (hm : ∀ w, w ∈ Θ ↔ w ∈ Θ')
    (d : X → X → ℝ) : qList Θ d = qList Θ' d := by
  have hl : Θ.length = Θ'.length := ((List.perm_ext_iff_of_nodup h h').2 hm).length_eq
  have hf : Θ.toFinset = Θ'.toFinset := Finset.ext fun w => by simp only [List.mem_toFinset, hm]
  funext u v
  unfold qList
  rw [hl, hf]

/-- The sides of `P, y, Q` through the positions in `P, Q`. -/
private theorem mem_side_insert {P Q : List X} {y : X} (hN : (P ++ y :: Q).Nodup) {w : X} {i j : ℕ} :
    w ∈ side (P ++ y :: Q) (i, j) ↔ (w = y ∧ i ≤ P.length ∧ P.length ≤ j) ∨
      (w ∈ P ++ Q ∧ i ≤ (if (P ++ Q).idxOf w < P.length then (P ++ Q).idxOf w else (P ++ Q).idxOf w + 1) ∧
        (if (P ++ Q).idxOf w < P.length then (P ++ Q).idxOf w else (P ++ Q).idxOf w + 1) ≤ j) := by
  have hy : y ∉ P ++ Q := fun h => (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 hN)).1 h
  rw [mem_side]
  by_cases hw : w = y
  · subst hw
    simp [idxOf_insert_self hN, hy]
  · have hmem : w ∈ P ++ y :: Q ↔ w ∈ P ++ Q := by simp [hw]
    rw [hmem]
    simp only [hw, false_and, false_or]
    constructor
    · rintro ⟨h1, h2⟩
      rw [idxOf_insert hN h1] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [idxOf_insert hN h1]
      exact ⟨h1, h2⟩

/-- A side of `x, L, y, T` and a side of `Θ* = x, y, L, T` agree when their bounds select the same elements: `y` at the
positions `|L| + 1` and `1`, the element at the position `b` of `x, L, T` at the positions `b` or `b + 1`. -/
private theorem side_move {x y : X} {L T : List X} (hN : (x :: (L ++ y :: T)).Nodup) {i j i' j' : ℕ}
    (hy : (i ≤ L.length + 1 ∧ L.length + 1 ≤ j) ↔ (i' ≤ 1 ∧ 1 ≤ j'))
    (hb : ∀ b, b < L.length + T.length + 1 →
      ((i ≤ if b < L.length + 1 then b else b + 1) ∧ (if b < L.length + 1 then b else b + 1) ≤ j ↔
        (i' ≤ if b < 1 then b else b + 1) ∧ (if b < 1 then b else b + 1) ≤ j')) :
    side (x :: (L ++ y :: T)) (i, j) = side (x :: y :: (L ++ T)) (i', j') := by
  have hN₁ : ((x :: L) ++ y :: T).Nodup := hN
  have hN₂ : ([x] ++ y :: (L ++ T)).Nodup := (List.perm_middle.cons x).nodup_iff.1 hN
  ext w
  show w ∈ side ((x :: L) ++ y :: T) (i, j) ↔ w ∈ side ([x] ++ y :: (L ++ T)) (i', j')
  rw [mem_side_insert hN₁, mem_side_insert hN₂]
  simp only [List.cons_append, List.length_cons]
  have hlt : ∀ w, w ∈ x :: (L ++ T) → (x :: (L ++ T)).idxOf w < L.length + T.length + 1 := fun w hw => by
    have := List.idxOf_lt_length_iff.2 hw
    simp only [List.length_cons, List.length_append] at this
    exact this
  constructor
  · rintro (⟨rfl, h⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨rfl, hy.1 h⟩
    · exact Or.inr ⟨h1, (hb _ (hlt w h1)).1 h2⟩
  · rintro (⟨rfl, h⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨rfl, hy.2 h⟩
    · exact Or.inr ⟨h1, (hb _ (hlt w h1)).2 h2⟩

/-- **Theorem 4.8 for the ordering `x, L, y, T`**, with `y` at the position `q = |L| + 1 ≥ 2`, `2q ≤ n`: the ordering
`Θ* = x, y, L, T`, obtained by removing `y` and reinserting it right after `x`, is compatible with `d`. The source's
proof: `0 ≤ ∑_S ω(S) λ(S)` by the minimality of `Q(x, y)`, so the splits of Lemma 4.7 (i) have the weight `0`
(`sw_eq_zero`); every other split of positive weight has a side that is a run of `Θ*`: an arc avoiding `y`, the arc
`{y}`, or the arc of all elements but `x`. -/
private theorem lcompat_move {x y : X} {L T : List X} (hN : (x :: (L ++ y :: T)).Nodup) {d : X → X → ℝ}
    (h : LCompat (x :: (L ++ y :: T)) d) (hL : L ≠ []) (hq : 2 * (L.length + 1) ≤ L.length + T.length + 2)
    (hmin : ∀ u ∈ x :: (L ++ y :: T), ∀ v ∈ x :: (L ++ y :: T), u ≠ v →
      qList (x :: (L ++ y :: T)) d x y ≤ qList (x :: (L ++ y :: T)) d u v) :
    LCompat (x :: y :: (L ++ T)) d := by
  set Θ := x :: (L ++ y :: T) with hΘ
  have hN' : (x :: y :: (L ++ T)).Nodup := (List.perm_middle.cons x).nodup_iff.1 hN
  have hm : ∀ w, w ∈ Θ ↔ w ∈ x :: y :: (L ++ T) := fun w => (List.perm_middle.cons x).mem_iff
  have hn : Θ.length = L.length + T.length + 2 := by
    simp only [hΘ, List.length_cons, List.length_append]
    omega
  have hn' : (x :: y :: (L ++ T)).length = L.length + T.length + 2 := by
    simp only [List.length_cons, List.length_append]
  have hL1 : 1 ≤ L.length := List.length_pos_iff.2 hL
  have hK := lcompat_iff_kal.1 h
  -- the minimality of `Q(x, y)` on positions
  have hmin' : ∀ l < L.length + 1, qPos Θ.length (dl Θ d) 0 (L.length + 1) ≤
      qPos Θ.length (dl Θ d) l (l + 1) := by
    intro l hl
    have h0 : 0 < Θ.length := by omega
    have hq' : L.length + 1 < Θ.length := by omega
    have hl1 : l + 1 < Θ.length := by omega
    rw [← qList_getElem hN d h0 hq', ← qList_getElem hN d (by omega) hl1]
    have e1 : Θ[0] = x := rfl
    have e2 : Θ[L.length + 1] = y := by simp [hΘ]
    rw [e1, e2]
    refine hmin _ (List.getElem_mem _) _ (List.getElem_mem _) fun e => ?_
    have := hN.getElem_inj_iff.1 e
    omega
  refine lcompat_of_isRun' hN hN' hm h fun p hp hpos => Or.inl ?_
  obtain ⟨i, j⟩ := p
  have hp' := mem_arcs.1 hp
  simp only at hp'
  rw [hn] at hp'
  rcases lt_or_ge j (L.length + 1) with hjq | hqj
  · -- an arc between `x` and `y`
    exact ⟨i + 1, j + 1, by omega, by omega,
      side_move hN (by omega) fun b hb => by split_ifs <;> omega⟩
  rcases lt_or_ge (L.length + 1) i with hqi | hiq
  · -- an arc after `y`
    exact ⟨i, j, by omega, by omega, side_move hN (by omega) fun b hb => by split_ifs <;> omega⟩
  by_cases hs : i = j
  · -- the arc `{y}`
    exact ⟨1, 1, le_rfl, by omega, side_move hN (by omega) fun b hb => by split_ifs <;> omega⟩
  by_cases ht : i = 1 ∧ j = L.length + T.length + 1
  · -- the arc of all elements but `x`
    exact ⟨1, L.length + T.length + 1, by omega, by omega,
      side_move hN (by omega) fun b hb => by split_ifs <;> omega⟩
  -- a split of Lemma 4.7 (i)
  exfalso
  have hz := sw_eq_zero hK (q := L.length + 1) (by omega) (by omega) hmin' hp'.1 hp'.2.1 (by omega)
    (by omega) (by omega) hiq hqj
  rw [hz] at hpos
  exact lt_irrefl _ hpos

/-- **Theorem 4.8 for the ordering `x, L, y, T`** with `y` at the position `|L| + 1 ≤ n/2`. -/
private theorem theorem4_8_normal {x y : X} {L T : List X} (hN : (x :: (L ++ y :: T)).Nodup) {d : X → X → ℝ}
    (h : LCompat (x :: (L ++ y :: T)) d) (hq : 2 * (L.length + 1) ≤ L.length + T.length + 2)
    (hmin : ∀ u ∈ x :: (L ++ y :: T), ∀ v ∈ x :: (L ++ y :: T), u ≠ v →
      qList (x :: (L ++ y :: T)) d x y ≤ qList (x :: (L ++ y :: T)) d u v) :
    ∃ Θ : List X, Θ.Nodup ∧ (∀ w, w ∈ Θ ↔ w ∈ x :: (L ++ y :: T)) ∧ LCompat Θ d ∧ [x, y] <:+: Θ := by
  refine ⟨x :: y :: (L ++ T), (List.perm_middle.cons x).nodup_iff.1 hN,
    fun w => (List.perm_middle.cons x).mem_iff.symm, ?_, ⟨[], L ++ T, rfl⟩⟩
  rcases eq_or_ne L [] with rfl | hL
  · exact h
  · exact lcompat_move hN h hL hq hmin

/-- **Theorem 4.8**: "Let `M` be a set of `n` elements and `d: M × M → ℝ≥0` be a circular distance function. Suppose
that `x, y` minimize `Q(x, y)`. Then there is an ordering of `M` that is compatible with `d` in which `x` and `y` are
adjacent", for the elements of an ordering `Θ₀` compatible with `d`.

The source's proof. A rotation of `Θ₀`, or of its reversal, is an ordering `x = x₁, …, x_r = y, …` compatible with `d`
with `2 ≤ r ≤ ⌊n/2⌋ + 1`, and `Q` is the same for it. If `r = 2`, `x` and `y` are neighbours. Otherwise `x_r` is moved
right after `x₁`, and the new ordering `Θ*` is compatible with `d` by Lemma 4.7 (`lcompat_move`).

Departure from the paper: the range `2 ≤ r ≤ ⌊n/2⌋ + 1` in place of the source's `2 ≤ r ≤ ⌈n/2⌉`, which misses `y`
opposite `x` for an even `n`; Lemma 4.7 is used in the same range. -/
theorem theorem4_8_list {Θ₀ : List X} (hΘ₀ : Θ₀.Nodup) {d : X → X → ℝ} (h : LCompat Θ₀ d) {x y : X}
    (hx : x ∈ Θ₀) (hy : y ∈ Θ₀) (hxy : x ≠ y)
    (hmin : ∀ u ∈ Θ₀, ∀ v ∈ Θ₀, u ≠ v → qList Θ₀ d x y ≤ qList Θ₀ d u v) :
    ∃ Θ : List X, Θ.Nodup ∧ (∀ w, w ∈ Θ ↔ w ∈ Θ₀) ∧ LCompat Θ d ∧ ([x, y] <:+: Θ ∨ [y, x] <:+: Θ) := by
  -- an ordering with the elements of `Θ₀`, compatible with `d`, keeps the minimality of `Q(x, y)`
  have hmin' : ∀ Θ : List X, Θ.Nodup → (∀ w, w ∈ Θ ↔ w ∈ Θ₀) →
      ∀ u ∈ Θ, ∀ v ∈ Θ, u ≠ v → qList Θ d x y ≤ qList Θ d u v := by
    intro Θ hΘ hm u hu v hv huv
    rw [qList_congr hΘ hΘ₀ hm]
    exact hmin u ((hm u).1 hu) v ((hm v).1 hv) huv
  have fin : ∀ {L T : List X}, (x :: (L ++ y :: T)).Nodup → (∀ w, w ∈ x :: (L ++ y :: T) ↔ w ∈ Θ₀) →
      LCompat (x :: (L ++ y :: T)) d → 2 * (L.length + 1) ≤ L.length + T.length + 2 →
      ∃ Θ : List X, Θ.Nodup ∧ (∀ w, w ∈ Θ ↔ w ∈ Θ₀) ∧ LCompat Θ d ∧ ([x, y] <:+: Θ ∨ [y, x] <:+: Θ) := by
    intro L T hN hm hc hq
    obtain ⟨Θ, h1, h2, h3, h4⟩ := theorem4_8_normal hN hc hq (hmin' _ hN hm)
    exact ⟨Θ, h1, fun w => (h2 w).trans (hm w), h3, Or.inl h4⟩
  -- the rotation of `Θ₀` starting at `x`
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have hy' : y ∈ t ++ s := by
    rcases List.mem_append.1 hy with h' | h'
    · exact List.mem_append.2 (Or.inr h')
    · rcases List.mem_cons.1 h' with h'' | h''
      · exact absurd h''.symm hxy
      · exact List.mem_append.2 (Or.inl h'')
  obtain ⟨L, T, hLT⟩ := List.append_of_mem hy'
  have hrot : (s ++ x :: t).rotate s.length = x :: (L ++ y :: T) := by
    rw [List.rotate_append_length_eq, List.cons_append, hLT]
  have hN₁ : (x :: (L ++ y :: T)).Nodup := hrot ▸ List.nodup_rotate.2 hΘ₀
  have hm₁ : ∀ w, w ∈ x :: (L ++ y :: T) ↔ w ∈ s ++ x :: t := fun w => by rw [← hrot, List.mem_rotate]
  have hc₁ : LCompat (x :: (L ++ y :: T)) d := hrot ▸ h.rotate _
  by_cases hq : 2 * (L.length + 1) ≤ L.length + T.length + 2
  · exact fin hN₁ hm₁ hc₁ hq
  -- otherwise the reversal of the rotation, rotated to start at `x`
  have hrev : ((x :: (L ++ y :: T)).reverse).rotate (T.length + L.length + 1) =
      x :: (T.reverse ++ y :: L.reverse) := by
    have e : (x :: (L ++ y :: T)).reverse = (T.reverse ++ y :: L.reverse) ++ [x] := by simp
    have e' : T.length + L.length + 1 = (T.reverse ++ y :: L.reverse).length := by simp; omega
    rw [e, e', List.rotate_append_length_eq]
    rfl
  have hN₂ : (x :: (T.reverse ++ y :: L.reverse)).Nodup := hrev ▸ List.nodup_rotate.2 (List.nodup_reverse.2 hN₁)
  have hm₂ : ∀ w, w ∈ x :: (T.reverse ++ y :: L.reverse) ↔ w ∈ s ++ x :: t := fun w => by
    rw [← hrev, List.mem_rotate, List.mem_reverse, hm₁]
  have hc₂ : LCompat (x :: (T.reverse ++ y :: L.reverse)) d := hrev ▸ hc₁.reverse.rotate _
  exact fin hN₂ hm₂ hc₂ (by simp only [List.length_reverse]; omega)

end BMS
