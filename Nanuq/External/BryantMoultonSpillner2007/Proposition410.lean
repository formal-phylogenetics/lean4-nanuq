module

public import Nanuq.External.BryantMoultonSpillner2007.Reduction

/-!
# Bryant, Moulton, Spillner 2007: Proposition 4.10

The selection case of FINDORDERING: the clusters `C₁, C₂` selected by the `Q`-criterion are neighbours in an ordering
compatible with the clusters and with `d` (Corollary 4.9 and Proposition 4.6, `BMS.exists_adjacent_clusters`), and
the nodes `x₁ ∈ C₁`, `x₂ ∈ C₂` selected by `Q̂` ((4) of the source, `External.BryantMoulton2004.qHat`) can be made
neighbours.

* `BMS.prop4_10`: **Proposition 4.10**, "There exists an ordering of `Y` that is compatible with collection `𝒞'` and
  split weight function `ω`".

The proof is the source's, with the computations of its Cases 1 and 2 done as in the proof of Theorem 4.8
(`BMS.theorem4_8_list`):

* `Q̂` is linear in `d`: `Q̂(u, v) = (m̂ - 2) d(u, v) - ∑_w γ(w) d(u, w) - ∑_w γ(w) d(v, w)` over the nodes `w`, with
  `γ(w) = 1/|C|` for a node of a cluster `C` other than `C₁, C₂` and `γ(w) = 1` on `C₁ ∪ C₂`, so that
  `∑_w γ(w) = m̂`.
* On the positions of `Θ`, `d = ∑_S ω(S) d_S` over the splits `S` whose side is an arc of `Θ` avoiding `y₁`
  (`BMS.rep_sw`). For two pairs of `C₁ × C₂` compared by the minimality of `Q̂(x₁, x₂)`, the difference
  `λ = ∑_S ω(S) λ(S)` of their values of `Q̂` is `≥ 0`, while `λ(S) ≤ 0` for every arc and `λ(S) < 0` on the source's
  `𝒮'`. So `ω = 0` on `𝒮'`, every other split of positive weight is a split of the new ordering `Θ'`, and `Θ'` is
  compatible with `ω` (`BMS.lcompat_of_isRun'`).
* The new cluster `C'` is determined up to reversal by its neighbours and is a run of `Θ'`; the other clusters are runs
  of `Θ'` as they are of `Θ`.
-/

@[expose] public noncomputable section

open Finset
open External.BryantMoulton2004

namespace BMS

variable {X : Type*} [DecidableEq X]

/-! ### The criterion `Q̂` on positions -/

/-- The criterion `Q̂` on positions, for a function `D` of two positions among `0, …, n - 1`, weights `g` of the
positions and a coefficient `K` (`m̂ - 2` for `Q̂`): `K D(u, v) - ∑_k g(k) D(u, k) - ∑_k g(k) D(v, k)`. -/
private def qg (n : ℕ) (K : ℝ) (g : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (u v : ℕ) : ℝ :=
  K * D u v - ∑ k ∈ range n, g k * D u k - ∑ k ∈ range n, g k * D v k

/-- `qg` is linear in the distance. -/
private theorem qg_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℕ → ℕ → ℝ) (n : ℕ) (K : ℝ)
    (g : ℕ → ℝ) (u v : ℕ) :
    qg n K g (fun a b => ∑ p ∈ s, w p * f p a b) u v = ∑ p ∈ s, w p * qg n K g (f p) u v := by
  unfold qg
  have e : ∀ a, ∑ k ∈ range n, g k * ∑ p ∈ s, w p * f p a k =
      ∑ p ∈ s, w p * ∑ k ∈ range n, g k * f p a k := fun a => by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
  rw [e u, e v, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

/-- `qg` only reads the distance on the positions `0, …, n - 1`. -/
private theorem qg_congr {n : ℕ} {K : ℝ} {g : ℕ → ℝ} {D D' : ℕ → ℕ → ℝ} {u v : ℕ} (hu : u < n) (hv : v < n)
    (e : ∀ s t, s < n → t < n → D s t = D' s t) : qg n K g D u v = qg n K g D' u v := by
  have h₁ : ∑ k ∈ range n, g k * D u k = ∑ k ∈ range n, g k * D' u k :=
    sum_congr rfl fun k hk => by rw [e u k hu (mem_range.1 hk)]
  have h₂ : ∑ k ∈ range n, g k * D v k = ∑ k ∈ range n, g k * D' v k :=
    sum_congr rfl fun k hk => by rw [e v k hv (mem_range.1 hk)]
  unfold qg
  rw [e u v hu hv, h₁, h₂]

/-- The difference `λ` of two values of `qg` is `∑_S ω(S) λ(S)`, `λ(S)` its value on the split metric of the arc `S`:
`λ` is linear and `D` is the combination of the split metrics of the arcs with the weights `sw` (`rep_sw`). -/
private theorem qg_sub_eq_sum {n : ℕ} {D : ℕ → ℕ → ℝ} (hK : Kal n D) (K : ℝ) (g : ℕ → ℝ) {u v u' v' : ℕ}
    (hu : u < n) (hv : v < n) (hu' : u' < n) (hv' : v' < n) :
    qg n K g D u v - qg n K g D u' v' =
      ∑ p ∈ arcs n, sw n D p * (qg n K g (sep p) u v - qg n K g (sep p) u' v') := by
  have hR := rep_sw hK.1 hK.2.1
  rw [qg_congr hu hv hR, qg_congr hu' hv' hR, qg_sum, qg_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

/-- **The step of the proof of Theorem 4.8**: if `qg(u', v') ≤ qg(u, v)` then `0 ≤ ∑_S ω(S) λ(S)`; with `λ(S) ≤ 0` for
every arc, an arc with `λ(S) < 0` has the weight `0`. -/
private theorem sw_eq_zero_of_qg {n : ℕ} {D : ℕ → ℕ → ℝ} (hK : Kal n D) {K : ℝ} {g : ℕ → ℝ}
    {u v u' v' : ℕ} (hu : u < n) (hv : v < n) (hu' : u' < n) (hv' : v' < n)
    (hmin : qg n K g D u' v' ≤ qg n K g D u v)
    (hle : ∀ p ∈ arcs n, qg n K g (sep p) u v - qg n K g (sep p) u' v' ≤ 0) {p : ℕ × ℕ} (hp : p ∈ arcs n)
    (hlt : qg n K g (sep p) u v - qg n K g (sep p) u' v' < 0) : sw n D p = 0 := by
  have hnn : 0 ≤ ∑ q ∈ arcs n, sw n D q * (qg n K g (sep q) u v - qg n K g (sep q) u' v') := by
    rw [← qg_sub_eq_sum hK K g hu hv hu' hv']
    linarith
  have hle' : ∀ q ∈ arcs n, sw n D q * (qg n K g (sep q) u v - qg n K g (sep q) u' v') ≤ 0 := fun q hq =>
    mul_nonpos_of_nonneg_of_nonpos (sw_nonneg_of_kal hK hq) (hle q hq)
  have hz := (sum_eq_zero_iff_of_nonpos hle').1 (le_antisymm (sum_nonpos hle') hnn) p hp
  rcases mul_eq_zero.1 hz with h | h
  · exact h
  · exact absurd h hlt.ne

/-- The indicator of the arc `{i, …, j}` on the positions. -/
private def ind (i j u : ℕ) : ℝ := if i ≤ u ∧ u ≤ j then 1 else 0

/-- The split metric of an arc through its indicator `a`: `δ_S(u, k) = a_u + a_k - 2 a_u a_k`. -/
private theorem sep_eq_ind (i j u k : ℕ) :
    sep (i, j) u k = ind i j u + ind i j k - 2 * ind i j u * ind i j k := by
  unfold sep ind
  dsimp only
  split_ifs <;> norm_num

/-- **`qg` on the split metric of the arc `A = {i, …, j}`**, from
`∑_k g(k) δ_S(u, k) = a_u Γ + (1 - 2 a_u) Γ(A)`, `Γ` the sum of the weights and `Γ(A)` their sum over `A`. -/
private theorem qg_sep (n : ℕ) (K : ℝ) (g : ℕ → ℝ) (i j u v : ℕ) :
    qg n K g (sep (i, j)) u v =
      K * (ind i j u + ind i j v - 2 * ind i j u * ind i j v)
        - (ind i j u * ∑ k ∈ range n, g k + (1 - 2 * ind i j u) * ∑ k ∈ range n, g k * ind i j k)
        - (ind i j v * ∑ k ∈ range n, g k + (1 - 2 * ind i j v) * ∑ k ∈ range n, g k * ind i j k) := by
  have e : ∀ x, ∑ k ∈ range n, g k * sep (i, j) x k =
      ind i j x * ∑ k ∈ range n, g k + (1 - 2 * ind i j x) * ∑ k ∈ range n, g k * ind i j k := fun x => by
    simp only [sep_eq_ind, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  unfold qg
  rw [e u, e v, sep_eq_ind]

/-- The sum of the weights over the arc `{i, …, j}` is a difference of two prefix sums. -/
private theorem sum_g_ind (n : ℕ) (g : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j + 1) (hj : j < n) :
    ∑ k ∈ range n, g k * ind i j k = ∑ k ∈ range (j + 1), g k - ∑ k ∈ range i, g k := by
  rw [← sum_Ico_eq_sub _ hij]
  have e : ∀ k, g k * ind i j k = if k ∈ Ico i (j + 1) then g k else 0 := fun k => by
    unfold ind
    simp only [mem_Ico]
    split_ifs <;> first | omega | ring
  simp only [e]
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- The prefix sums of positive weights increase. -/
private theorem psum_le {n : ℕ} {g : ℕ → ℝ} (hg : ∀ k < n, 0 < g k) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    ∑ k ∈ range a, g k ≤ ∑ k ∈ range b, g k := by
  rw [← sum_range_add_sum_Ico _ hab]
  have : 0 ≤ ∑ k ∈ Ico a b, g k := sum_nonneg fun k hk => (hg k (by simp only [mem_Ico] at hk; omega)).le
  linarith

/-- The prefix sums of positive weights increase strictly. -/
private theorem psum_lt {n : ℕ} {g : ℕ → ℝ} (hg : ∀ k < n, 0 < g k) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    ∑ k ∈ range a, g k < ∑ k ∈ range b, g k := by
  rw [← sum_range_add_sum_Ico _ hab.le]
  have : 0 < ∑ k ∈ Ico a b, g k :=
    sum_pos (fun k hk => hg k (by simp only [mem_Ico] at hk; omega)) ⟨a, by simp [hab]⟩
  linarith

/-- The indicator of an arc at a position of the arc. -/
private theorem ind_of {i j u : ℕ} (h : i ≤ u ∧ u ≤ j) : ind i j u = 1 := ite_eq_left h

/-- The indicator of an arc at a position outside the arc. -/
private theorem ind_of_not {i j u : ℕ} (h : ¬(i ≤ u ∧ u ≤ j)) : ind i j u = 0 := ite_eq_right h

/-- **The values of `λ(S) = Q̂_S(y₂, y₃) - Q̂_S(y₁, y₃)` in Case 1**, on the positions (`y_k` at the position
`k - 1`), for weights `γ` equal to `1` at `y₁, y₂`, positive, and of sum `m̂ = K + 2`: `λ(S) = 0` for an arc avoiding
`y₂` and for `A = {y₂}`, and `λ(S) = -2 ∑_{l > k} γ(y_l)` for `A = {y₂, …, y_k}`, `k ≥ 3` (`qg_sep`). So `λ(S) ≤ 0` for
every arc, and `λ(S) < 0` on the source's `𝒮' = {{y₂, …, y_k} | 3 ≤ k ≤ n - 1}`. -/
private theorem lam_case1 {n : ℕ} {K : ℝ} {g : ℕ → ℝ} (hg : ∀ k < n, 0 < g k) (h0 : g 0 = 1) (h1 : g 1 = 1)
    (htot : ∑ k ∈ range n, g k = K + 2) {i j : ℕ} (hp : (i, j) ∈ arcs n) :
    qg n K g (sep (i, j)) 1 2 - qg n K g (sep (i, j)) 0 2 ≤ 0 ∧
      (i = 1 → 2 ≤ j → j + 2 ≤ n → qg n K g (sep (i, j)) 1 2 - qg n K g (sep (i, j)) 0 2 < 0) := by
  rw [mem_arcs] at hp
  simp only at hp
  rw [qg_sep, qg_sep, sum_g_ind n g (by omega) hp.2.2, htot, ind_of_not (show ¬(i ≤ 0 ∧ 0 ≤ j) by omega)]
  rcases (show i = 1 ∨ 2 ≤ i by omega) with hi | hi
  · have hS1 : ∑ k ∈ range i, g k = 1 := by rw [hi]; simp [h0]
    rw [hS1, ind_of (show i ≤ 1 ∧ 1 ≤ j by omega)]
    rcases (show j = 1 ∨ 2 ≤ j by omega) with hj | hj
    · have hS2 : ∑ k ∈ range (j + 1), g k = 2 := by rw [hj]; simp [sum_range_succ, h0, h1]; norm_num
      rw [hS2, ind_of_not (show ¬(i ≤ 2 ∧ 2 ≤ j) by omega)]
      refine ⟨by linarith, fun _ h => by omega⟩
    · rw [ind_of (show i ≤ 2 ∧ 2 ≤ j by omega)]
      have hle := psum_le hg (show j + 1 ≤ n by omega) le_rfl
      rw [htot] at hle
      refine ⟨by linarith, fun _ _ hjn => ?_⟩
      have hlt := psum_lt hg (show j + 1 < n by omega) le_rfl
      rw [htot] at hlt
      linarith
  · rw [ind_of_not (show ¬(i ≤ 1 ∧ 1 ≤ j) by omega)]
    refine ⟨by linarith, fun h => by omega⟩

/-- **The values of `λ(S) = Q̂_S(y₂, y₃) - Q̂_S(y₁, y₄)` in Case 2**, on the positions, for `n ≥ 5` and weights `γ`
equal to `1` at `y₁, …, y₄`, positive, and of sum `m̂ = K + 2`. With `a_k = [y_k ∈ A]` and `Γ(A) = ∑_{w ∈ A} γ(w)`,
`λ(S) = (m̂ - 2)(a₂ + a₃ - 2 a₂ a₃ - a₄) - (a₂ + a₃ - a₄)(m̂ - 2Γ(A))` (`qg_sep`). It is `0` for an arc avoiding
`y₂, y₃, y₄`, for `{y₂}`, `{y₃}`, `{y₄}`, for the arcs `{y₃, y₄, …}` and for `{y₂, …, yₙ}`; it is `-2(m̂ - 4) < 0` for
`{y₂, y₃}` (`m̂ > 4` as `n ≥ 5`), `-2 ∑_{l > k} γ(y_l) < 0` for `{y₂, …, y_k}`, `4 ≤ k ≤ n - 1`, and
`-2 ∑_{5 ≤ l ≤ k} γ(y_l) < 0` for `{y₄, …, y_k}`, `k ≥ 5`. So `λ(S) ≤ 0` for every arc, and `λ(S) < 0` on the source's
`𝒮' = {{y₂, …, y_k} | 3 ≤ k ≤ n - 1} ∪ {{y₄, …, y_k} | 5 ≤ k ≤ n}`. -/
private theorem lam_case2 {n : ℕ} {K : ℝ} {g : ℕ → ℝ} (hn : 5 ≤ n) (hg : ∀ k < n, 0 < g k) (h0 : g 0 = 1)
    (h1 : g 1 = 1) (h2 : g 2 = 1) (h3 : g 3 = 1) (htot : ∑ k ∈ range n, g k = K + 2) {i j : ℕ}
    (hp : (i, j) ∈ arcs n) :
    qg n K g (sep (i, j)) 1 2 - qg n K g (sep (i, j)) 0 3 ≤ 0 ∧
      ((i = 1 ∧ 2 ≤ j ∧ j + 2 ≤ n) ∨ (i = 3 ∧ 4 ≤ j) →
        qg n K g (sep (i, j)) 1 2 - qg n K g (sep (i, j)) 0 3 < 0) := by
  rw [mem_arcs] at hp
  simp only at hp
  have hS4 : ∑ k ∈ range 4, g k = 4 := by simp [sum_range_succ, h0, h1, h2, h3]; norm_num
  have hK : 2 < K := by
    have := psum_lt hg (show 4 < n by omega) le_rfl
    linarith
  rw [qg_sep, qg_sep, sum_g_ind n g (by omega) hp.2.2, htot, ind_of_not (show ¬(i ≤ 0 ∧ 0 ≤ j) by omega)]
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with hi | hi | hi | hi
  · have hS : ∑ k ∈ range i, g k = 1 := by rw [hi]; simp [h0]
    rw [hS, ind_of (show i ≤ 1 ∧ 1 ≤ j by omega)]
    rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with hj | hj | hj
    · have hS' : ∑ k ∈ range (j + 1), g k = 2 := by rw [hj]; simp [sum_range_succ, h0, h1]; norm_num
      rw [hS', ind_of_not (show ¬(i ≤ 2 ∧ 2 ≤ j) by omega), ind_of_not (show ¬(i ≤ 3 ∧ 3 ≤ j) by omega)]
      refine ⟨by linarith, fun h => by omega⟩
    · have hS' : ∑ k ∈ range (j + 1), g k = 3 := by
        rw [hj]; simp [sum_range_succ, h0, h1, h2]; norm_num
      rw [hS', ind_of (show i ≤ 2 ∧ 2 ≤ j by omega), ind_of_not (show ¬(i ≤ 3 ∧ 3 ≤ j) by omega)]
      refine ⟨by nlinarith, fun _ => by nlinarith⟩
    · rw [ind_of (show i ≤ 2 ∧ 2 ≤ j by omega), ind_of (show i ≤ 3 ∧ 3 ≤ j by omega)]
      have hle := psum_le hg (show j + 1 ≤ n by omega) le_rfl
      rw [htot] at hle
      refine ⟨by linarith, fun h => ?_⟩
      have hlt := psum_lt hg (show j + 1 < n by omega) le_rfl
      rw [htot] at hlt
      linarith
  · have hS : ∑ k ∈ range i, g k = 2 := by rw [hi]; simp [sum_range_succ, h0, h1]; norm_num
    rw [hS, ind_of_not (show ¬(i ≤ 1 ∧ 1 ≤ j) by omega), ind_of (show i ≤ 2 ∧ 2 ≤ j by omega)]
    rcases (show j = 2 ∨ 3 ≤ j by omega) with hj | hj
    · have hS' : ∑ k ∈ range (j + 1), g k = 3 := by
        rw [hj]; simp [sum_range_succ, h0, h1, h2]; norm_num
      rw [hS', ind_of_not (show ¬(i ≤ 3 ∧ 3 ≤ j) by omega)]
      refine ⟨by linarith, fun h => by omega⟩
    · rw [ind_of (show i ≤ 3 ∧ 3 ≤ j by omega)]
      refine ⟨by linarith, fun h => by omega⟩
  · have hS : ∑ k ∈ range i, g k = 3 := by rw [hi]; simp [sum_range_succ, h0, h1, h2]; norm_num
    rw [hS, ind_of_not (show ¬(i ≤ 1 ∧ 1 ≤ j) by omega), ind_of_not (show ¬(i ≤ 2 ∧ 2 ≤ j) by omega),
      ind_of (show i ≤ 3 ∧ 3 ≤ j by omega)]
    rcases (show j = 3 ∨ 4 ≤ j by omega) with hj | hj
    · have hS' : ∑ k ∈ range (j + 1), g k = 4 := by rw [hj]; exact hS4
      rw [hS']
      refine ⟨by linarith, fun h => by omega⟩
    · have hlt := psum_lt hg (show 4 < j + 1 by omega) (show j + 1 ≤ n by omega)
      refine ⟨by linarith, fun _ => by linarith⟩
  · rw [ind_of_not (show ¬(i ≤ 1 ∧ 1 ≤ j) by omega), ind_of_not (show ¬(i ≤ 2 ∧ 2 ≤ j) by omega),
      ind_of_not (show ¬(i ≤ 3 ∧ 3 ≤ j) by omega)]
    refine ⟨by linarith, fun h => by omega⟩



/-! ### Cases 1 and 2 on orderings -/

/-- Two lists with the same elements, the element at the position `k` of `Θ₁` being at the position `π k` of `Θ₂`:
the side of the arc `(i, j)` of `Θ₁` is the side of the arc `(i', j')` of `Θ₂` when their positions match. -/
private theorem side_eq_of_getElem {Θ₁ Θ₂ : List X} (h₂ : Θ₂.Nodup) (hm : ∀ w, w ∈ Θ₂ → w ∈ Θ₁) (π : ℕ → ℕ)
    (hπ : ∀ k (hk : k < Θ₁.length), ∃ h : π k < Θ₂.length, Θ₂[π k] = Θ₁[k]) {i j i' j' : ℕ}
    (hij : ∀ k < Θ₁.length, (i ≤ k ∧ k ≤ j ↔ i' ≤ π k ∧ π k ≤ j')) : side Θ₁ (i, j) = side Θ₂ (i', j') := by
  have key : ∀ w ∈ Θ₁, w ∈ Θ₂ ∧ Θ₂.idxOf w = π (Θ₁.idxOf w) := by
    intro w hw
    obtain ⟨h, e⟩ := hπ _ (List.idxOf_lt_length_iff.2 hw)
    rw [List.getElem_idxOf] at e
    refine ⟨e ▸ List.getElem_mem h, ?_⟩
    have := h₂.idxOf_getElem _ h
    rwa [e] at this
  ext w
  simp only [mem_side]
  constructor
  · rintro ⟨hw, h⟩
    obtain ⟨hw₂, e⟩ := key w hw
    exact ⟨hw₂, by rw [e]; exact (hij _ (List.idxOf_lt_length_iff.2 hw)).1 h⟩
  · rintro ⟨hw, h⟩
    have hw₁ := hm w hw
    obtain ⟨-, e⟩ := key w hw₁
    rw [e] at h
    exact ⟨hw₁, (hij _ (List.idxOf_lt_length_iff.2 hw₁)).2 h⟩

/-- The complement of the arc of all elements but the first is the arc of the first element. -/
private theorem sdiff_side {Θ : List X} : Θ.toFinset \ side Θ (1, Θ.length - 1) = side Θ (0, 0) := by
  ext w
  simp only [mem_sdiff, List.mem_toFinset, mem_side]
  constructor
  · rintro ⟨hw, h⟩
    have := List.idxOf_lt_length_iff.2 hw
    have h' : ¬(1 ≤ Θ.idxOf w ∧ Θ.idxOf w ≤ Θ.length - 1) := fun h' => h ⟨hw, h'⟩
    exact ⟨hw, by omega, by omega⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun ⟨_, h1, _⟩ => by omega⟩

/-- The positions of `b, a, c, R` read from those of `a, b, c, R`. -/
private def π₁ (k : ℕ) : ℕ := if k = 0 then 1 else if k = 1 then 0 else k

/-- The positions of `b, a, e, c, R` read from those of `a, b, c, e, R`. -/
private def π₂ (k : ℕ) : ℕ := if k = 0 then 1 else if k = 1 then 0 else if k = 2 then 3 else if k = 3 then 2 else k

/-- **Case 1 on the ordering `a, b, c, R`**: if `qg(0, 2) ≤ qg(1, 2)` for weights `g` with `g = 1` at the positions
of `a`, `b`, positive elsewhere, and of sum `K + 2`, then `b, a, c, R` is compatible with `d`. The arcs
`{b, c, …}` other than the arc of all elements but `a` have the weight `0` (`lam_case1`); every other arc avoiding
`a` is a run of `b, a, c, R`, or has the run `{a}` as its complement. -/
private theorem case1_list {a b c : X} {R : List X} (hN : (a :: b :: c :: R).Nodup) {d : X → X → ℝ}
    (h : LCompat (a :: b :: c :: R) d) {K : ℝ} {g : ℕ → ℝ} (hg : ∀ k < R.length + 3, 0 < g k) (h0 : g 0 = 1)
    (h1 : g 1 = 1) (htot : ∑ k ∈ range (R.length + 3), g k = K + 2)
    (hmin : qg (R.length + 3) K g (dl (a :: b :: c :: R) d) 0 2 ≤
      qg (R.length + 3) K g (dl (a :: b :: c :: R) d) 1 2) :
    LCompat (b :: a :: c :: R) d := by
  have hP : (b :: a :: c :: R).Perm (a :: b :: c :: R) := List.Perm.swap a b (c :: R)
  have hN' : (b :: a :: c :: R).Nodup := hP.nodup_iff.2 hN
  have hK := lcompat_iff_kal.1 h
  have hπ : ∀ k (hk : k < (a :: b :: c :: R).length),
      ∃ h : π₁ k < (b :: a :: c :: R).length, (b :: a :: c :: R)[π₁ k] = (a :: b :: c :: R)[k] := by
    intro k hk
    rcases k with _ | _ | k
    · exact ⟨by simp [π₁], rfl⟩
    · exact ⟨by simp [π₁], rfl⟩
    · have e : π₁ (k + 2) = k + 2 := by simp [π₁]
      simp only [List.length_cons] at hk
      exact ⟨by simp only [e, List.length_cons]; omega, by simp [e]⟩
  have side_eq := fun {i j i' j' : ℕ} (hij : ∀ k < (a :: b :: c :: R).length,
      (i ≤ k ∧ k ≤ j ↔ i' ≤ π₁ k ∧ π₁ k ≤ j')) =>
    side_eq_of_getElem hN' (fun w hw => hP.mem_iff.1 hw) π₁ hπ hij
  refine lcompat_of_isRun' hN hN' (fun w => hP.mem_iff.symm) h fun p hp hpos => ?_
  obtain ⟨i, j⟩ := p
  have hp' := mem_arcs.1 hp
  simp only [List.length_cons] at hp hp' hpos hK ⊢
  rcases (show 2 ≤ i ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = R.length + 2) ∨ (i = 1 ∧ 2 ≤ j ∧ j + 2 ≤ R.length + 3)
    by omega) with hi | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hj2, hjn⟩
  · exact Or.inl ⟨i, j, hp'.2.1, by simp only [List.length_cons]; omega,
      side_eq fun k hk => by simp only [π₁]; split_ifs <;> omega⟩
  · exact Or.inl ⟨0, 0, le_rfl, by simp, side_eq fun k hk => by simp only [π₁]; split_ifs <;> omega⟩
  · right
    have e := sdiff_side (Θ := a :: b :: c :: R)
    simp only [List.length_cons, Nat.add_sub_cancel] at e
    rw [e]
    exact ⟨1, 1, le_rfl, by simp, side_eq fun k hk => by simp only [π₁]; split_ifs <;> omega⟩
  · exfalso
    have hz := sw_eq_zero_of_qg hK (u := 1) (v := 2) (u' := 0) (v' := 2) (by omega) (by omega) (by omega)
      (by omega) hmin (fun q hq => by obtain ⟨i', j'⟩ := q; exact (lam_case1 hg h0 h1 htot hq).1) hp
      ((lam_case1 hg h0 h1 htot hp).2 rfl hj2 hjn)
    rw [hz] at hpos
    exact lt_irrefl _ hpos

/-- **Case 2 on the ordering `a, b, c, e, R`**, `R` nonempty: if `qg(0, 3) ≤ qg(1, 2)` for weights `g` with `g = 1`
at the positions of `a, b, c, e`, positive elsewhere, and of sum `K + 2`, then `b, a, e, c, R` is compatible with
`d`. The arcs `{b, c, …}` other than the arc of all elements but `a`, and the arcs `{e, …}` other than `{e}`, have
the weight `0` (`lam_case2`); every other arc avoiding `a` is a run of `b, a, e, c, R`, or has the run `{a}` as its
complement. -/
private theorem case2_list {a b c e : X} {R : List X} (hR : R ≠ []) (hN : (a :: b :: c :: e :: R).Nodup)
    {d : X → X → ℝ} (h : LCompat (a :: b :: c :: e :: R) d) {K : ℝ} {g : ℕ → ℝ}
    (hg : ∀ k < R.length + 4, 0 < g k) (h0 : g 0 = 1) (h1 : g 1 = 1) (h2 : g 2 = 1) (h3 : g 3 = 1)
    (htot : ∑ k ∈ range (R.length + 4), g k = K + 2)
    (hmin : qg (R.length + 4) K g (dl (a :: b :: c :: e :: R) d) 0 3 ≤
      qg (R.length + 4) K g (dl (a :: b :: c :: e :: R) d) 1 2) :
    LCompat (b :: a :: e :: c :: R) d := by
  have hP : (b :: a :: e :: c :: R).Perm (a :: b :: c :: e :: R) :=
    (List.Perm.swap a b (e :: c :: R)).trans ((List.Perm.swap c e R).cons b |>.cons a)
  have hN' : (b :: a :: e :: c :: R).Nodup := hP.nodup_iff.2 hN
  have hK := lcompat_iff_kal.1 h
  have hRl : 1 ≤ R.length := List.length_pos_iff.2 hR
  have hπ : ∀ k (hk : k < (a :: b :: c :: e :: R).length),
      ∃ h : π₂ k < (b :: a :: e :: c :: R).length,
        (b :: a :: e :: c :: R)[π₂ k] = (a :: b :: c :: e :: R)[k] := by
    intro k hk
    rcases k with _ | _ | _ | _ | k
    · exact ⟨by simp [π₂], rfl⟩
    · exact ⟨by simp [π₂], rfl⟩
    · exact ⟨by simp [π₂], rfl⟩
    · exact ⟨by simp [π₂], rfl⟩
    · have e : π₂ (k + 4) = k + 4 := by simp [π₂]
      simp only [List.length_cons] at hk
      exact ⟨by simp only [e, List.length_cons]; omega, by simp [e]⟩
  have side_eq := fun {i j i' j' : ℕ} (hij : ∀ k < (a :: b :: c :: e :: R).length,
      (i ≤ k ∧ k ≤ j ↔ i' ≤ π₂ k ∧ π₂ k ≤ j')) =>
    side_eq_of_getElem hN' (fun w hw => hP.mem_iff.1 hw) π₂ hπ hij
  have lam := fun {i j : ℕ} (hq : (i, j) ∈ arcs (R.length + 4)) => lam_case2 (by omega) hg h0 h1 h2 h3 htot hq
  refine lcompat_of_isRun' hN hN' (fun w => hP.mem_iff.symm) h fun p hp hpos => ?_
  obtain ⟨i, j⟩ := p
  have hp' := mem_arcs.1 hp
  simp only [List.length_cons] at hp hp' hpos hK ⊢
  have bad : ∀ {i j : ℕ}, (i, j) ∈ arcs (R.length + 4) → 0 < sw (R.length + 4) (dl (a :: b :: c :: e :: R) d) (i, j) →
      ¬((i = 1 ∧ 2 ≤ j ∧ j + 2 ≤ R.length + 4) ∨ (i = 3 ∧ 4 ≤ j)) := by
    intro i j hq hpos' hb
    have hz := sw_eq_zero_of_qg hK (u := 1) (v := 2) (u' := 0) (v' := 3) (by omega) (by omega) (by omega)
      (by omega) hmin (fun q hq => by obtain ⟨i', j'⟩ := q; exact (lam hq).1) hq ((lam hq).2 hb)
    rw [hz] at hpos'
    exact lt_irrefl _ hpos'
  have hb := bad hp hpos
  rcases (show 4 ≤ i ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = R.length + 3) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ 3 ≤ j) ∨
    (i = 3 ∧ j = 3) by omega) with hi | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hj⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨i, j, hp'.2.1, by simp only [List.length_cons]; omega,
      side_eq fun k hk => by simp only [π₂]; split_ifs <;> omega⟩
  · exact Or.inl ⟨0, 0, le_rfl, by simp, side_eq fun k hk => by simp only [π₂]; split_ifs <;> omega⟩
  · right
    have e := sdiff_side (Θ := a :: b :: c :: e :: R)
    simp only [List.length_cons, Nat.add_sub_cancel] at e
    rw [e]
    exact ⟨1, 1, le_rfl, by simp, side_eq fun k hk => by simp only [π₂]; split_ifs <;> omega⟩
  · exact Or.inl ⟨3, 3, le_rfl, by simp, side_eq fun k hk => by simp only [π₂]; split_ifs <;> omega⟩
  · exact Or.inl ⟨2, j, by omega, by simp only [List.length_cons]; omega,
      side_eq fun k hk => by simp only [π₂]; split_ifs <;> omega⟩
  · exact Or.inl ⟨2, 2, le_rfl, by simp, side_eq fun k hk => by simp only [π₂]; split_ifs <;> omega⟩




/-! ### `Q̂` as a weighted sum over the nodes -/

/-- The weight `γ(w)` of a node in the sums `R(x)` of `Q̂`: `1/|C|` for a node of a cluster `C` other than `C₁, C₂`,
`1` for a node of `C₁ ∪ C₂`. -/
private def gam (𝒞 : Finset (List X)) (C₁ C₂ : List X) (w : X) : ℝ :=
  (∑ C ∈ (𝒞.erase C₁).erase C₂, if w ∈ C then 1 / (C.toFinset.card : ℝ) else 0) +
    if w ∈ C₁ ∨ w ∈ C₂ then 1 else 0

section Clusters

variable {𝒞 : Finset (List X)} {C₁ C₂ : List X}

/-- A node of `C₁ ∪ C₂` is in no other cluster. -/
private theorem not_mem_rest (h𝒞 : IsClusterSet 𝒞) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) {C : List X}
    (hC : C ∈ (𝒞.erase C₁).erase C₂) {x : X} (hx : x ∈ C₁ ∨ x ∈ C₂) : x ∉ C := by
  obtain ⟨hC2, hC⟩ := mem_erase.1 hC
  obtain ⟨hC1, hC⟩ := mem_erase.1 hC
  rcases hx with hx | hx
  · exact h𝒞.2 C₁ h₁ C hC (Ne.symm hC1) x hx
  · exact h𝒞.2 C₂ h₂ C hC (Ne.symm hC2) x hx

/-- The nodes of a cluster among all nodes. -/
private theorem filter_mem_clusterSet {C : List X} (hC : C ∈ 𝒞) :
    (clusterSet 𝒞).filter (fun w => w ∈ C) = C.toFinset := by
  ext w
  simp only [mem_filter, List.mem_toFinset, clusterSet, mem_biUnion]
  exact ⟨fun h => h.2, fun h => ⟨⟨C, hC, h⟩, h⟩⟩

/-- The nodes of `C₁ ∪ C₂` among all nodes. -/
private theorem filter_mem_clusterSet₂ (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) :
    (clusterSet 𝒞).filter (fun w => w ∈ C₁ ∨ w ∈ C₂) = C₁.toFinset ∪ C₂.toFinset := by
  ext w
  simp only [mem_filter, mem_union, List.mem_toFinset, clusterSet, mem_biUnion]
  constructor
  · exact fun h => h.2
  · rintro (h | h)
    · exact ⟨⟨C₁, h₁, h⟩, Or.inl h⟩
    · exact ⟨⟨C₂, h₂, h⟩, Or.inr h⟩

/-- The sum `R(x)` of `Q̂` for `x ∈ C₁ ∪ C₂` is `∑_w γ(w) d(x, w)` over all nodes `w`. -/
private theorem R_eq (h𝒞 : IsClusterSet 𝒞) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) {d : X → X → ℝ} {x : X}
    (hx : x ∈ C₁ ∨ x ∈ C₂) (hxx : d x x = 0) :
    ∑ C ∈ (𝒞.erase C₁).erase C₂, clusterDist d {x} C.toFinset +
        ∑ y ∈ (C₁.toFinset ∪ C₂.toFinset).erase x, d x y =
      ∑ w ∈ clusterSet 𝒞, gam 𝒞 C₁ C₂ w * d x w := by
  simp only [gam, add_mul, sum_add_distrib, sum_mul]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun C hC => ?_
    have hC𝒞 : C ∈ 𝒞 := mem_of_mem_erase (mem_of_mem_erase hC)
    have hxC := not_mem_rest h𝒞 h₁ h₂ hC hx
    have hne : ({x} : Finset X) ≠ C.toFinset := fun e =>
      hxC (List.mem_toFinset.1 (e ▸ mem_singleton_self x))
    rw [clusterDist, ite_eq_right hne, sum_singleton, card_singleton]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_clusterSet hC𝒞, sum_div]
    refine sum_congr rfl fun w _ => ?_
    push_cast
    ring
  · simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_clusterSet₂ h₁ h₂]
    have hx' : x ∈ C₁.toFinset ∪ C₂.toFinset := by
      rcases hx with hx | hx
      · exact mem_union_left _ (List.mem_toFinset.2 hx)
      · exact mem_union_right _ (List.mem_toFinset.2 hx)
    rw [← add_sum_erase _ _ hx', hxx, zero_add]

/-- **`Q̂` as a weighted sum over all nodes**:
`Q̂(u, v) = (m̂ - 2) d(u, v) - ∑_w γ(w) d(u, w) - ∑_w γ(w) d(v, w)` for `u, v ∈ C₁ ∪ C₂`. -/
private theorem qHat_eq (h𝒞 : IsClusterSet 𝒞) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) {d : X → X → ℝ} {u v : X}
    (hu : u ∈ C₁ ∨ u ∈ C₂) (hv : v ∈ C₁ ∨ v ∈ C₂) (huu : d u u = 0) (hvv : d v v = 0) :
    qHat 𝒞 d C₁ C₂ u v = ((𝒞.card : ℝ) + C₁.length + C₂.length - 4) * d u v
      - ∑ w ∈ clusterSet 𝒞, gam 𝒞 C₁ C₂ w * d u w - ∑ w ∈ clusterSet 𝒞, gam 𝒞 C₁ C₂ w * d v w := by
  unfold qHat
  dsimp only
  rw [R_eq h𝒞 h₁ h₂ hu huu, R_eq h𝒞 h₁ h₂ hv hvv]

/-- `γ = 1` on `C₁ ∪ C₂`. -/
private theorem gam_one (h𝒞 : IsClusterSet 𝒞) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) {w : X} (hw : w ∈ C₁ ∨ w ∈ C₂) :
    gam 𝒞 C₁ C₂ w = 1 := by
  unfold gam
  rw [ite_eq_left hw, sum_eq_zero fun C hC => ite_eq_right (not_mem_rest h𝒞 h₁ h₂ hC hw), zero_add]

/-- `γ > 0` on the nodes. -/
private theorem gam_pos {w : X} (hw : w ∈ clusterSet 𝒞) : 0 < gam 𝒞 C₁ C₂ w := by
  obtain ⟨C, hC, hwC⟩ := mem_biUnion.1 hw
  have hnn : ∀ C ∈ (𝒞.erase C₁).erase C₂, 0 ≤ if w ∈ C then 1 / (C.toFinset.card : ℝ) else 0 := fun C _ => by
    split_ifs <;> positivity
  unfold gam
  by_cases h : w ∈ C₁ ∨ w ∈ C₂
  · rw [ite_eq_left h]
    have := sum_nonneg hnn
    linarith
  · rw [ite_eq_right h, add_zero]
    have hC' : C ∈ (𝒞.erase C₁).erase C₂ :=
      mem_erase.2 ⟨fun e => h (Or.inr (e ▸ List.mem_toFinset.1 hwC)),
        mem_erase.2 ⟨fun e => h (Or.inl (e ▸ List.mem_toFinset.1 hwC)), hC⟩⟩
    refine lt_of_lt_of_le ?_ (single_le_sum hnn hC')
    rw [ite_eq_left (List.mem_toFinset.1 hwC)]
    have : 0 < C.toFinset.card := card_pos.2 ⟨w, hwC⟩
    positivity

/-- **The sum of the weights `γ` is `m̂`**: `1` for each cluster other than `C₁, C₂`, and `|C₁| + |C₂|`. -/
private theorem sum_gam (h𝒞 : IsClusterSet 𝒞) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂) :
    ∑ w ∈ clusterSet 𝒞, gam 𝒞 C₁ C₂ w = (𝒞.card : ℝ) + C₁.length + C₂.length - 2 := by
  unfold gam
  rw [sum_add_distrib, sum_comm]
  have e₁ : ∀ C ∈ (𝒞.erase C₁).erase C₂,
      ∑ w ∈ clusterSet 𝒞, (if w ∈ C then 1 / (C.toFinset.card : ℝ) else 0) = 1 := by
    intro C hC
    have hC𝒞 : C ∈ 𝒞 := mem_of_mem_erase (mem_of_mem_erase hC)
    rw [← sum_filter, filter_mem_clusterSet hC𝒞, sum_const, nsmul_eq_mul]
    have : (C.toFinset.card : ℝ) ≠ 0 := by
      have := card_pos.2 (List.toFinset_nonempty_iff C |>.2 (h𝒞.1 C hC𝒞).1)
      positivity
    field_simp
  rw [sum_congr rfl e₁, sum_const, nsmul_eq_mul, mul_one, sum_boole, filter_mem_clusterSet₂ h₁ h₂]
  have hdisj : Disjoint C₁.toFinset C₂.toFinset := by
    rw [disjoint_left]
    intro x hx hx'
    exact h𝒞.2 C₁ h₁ C₂ h₂ hne x (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hx')
  rw [card_union_of_disjoint hdisj, List.toFinset_card_of_nodup (h𝒞.1 C₁ h₁).2,
    List.toFinset_card_of_nodup (h𝒞.1 C₂ h₂).2]
  have e₂ := card_erase_add_one (mem_erase.2 ⟨Ne.symm hne, h₂⟩)
  have e₃ := card_erase_add_one h₁
  have : ((((𝒞.erase C₁).erase C₂).card : ℕ) : ℝ) + 2 = 𝒞.card := by
    rw [← e₃, ← e₂]; push_cast; ring
  push_cast
  linarith

omit [DecidableEq X] in
/-- The sum over the nodes as a sum over the positions of an ordering. -/
private theorem sum_ordering {Y : Finset X} {Θ : List X} (hΘ : IsOrdering Y Θ) (F : X → ℝ) :
    ∑ w ∈ Y, F w = ∑ k ∈ range Θ.length, if h : k < Θ.length then F Θ[k] else 0 := by
  symm
  refine sum_bij (fun k hk => Θ[k]'(mem_range.1 hk)) (fun k hk => (hΘ.2 _).1 (List.getElem_mem _))
    (fun a ha b hb e => hΘ.1.getElem_inj_iff.1 e) (fun w hw => ?_)
    (fun k hk => by rw [dite_eq_left (mem_range.1 hk)])
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ((hΘ.2 w).2 hw)
  exact ⟨k, mem_range.2 hk, rfl⟩

/-- The weights `γ` read on the positions of an ordering. -/
private def gl (Θ : List X) (f : X → ℝ) (k : ℕ) : ℝ := if h : k < Θ.length then f Θ[k] else 0

/-- **`Q̂` on the positions of an ordering** is `qg`, with the weights `γ` at the positions and `K = m̂ - 2`. -/
private theorem qHat_pos (h𝒞 : IsClusterSet 𝒞) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) {Θ : List X}
    (hΘ : IsOrdering (clusterSet 𝒞) Θ) {d : X → X → ℝ} (hd : LCompat Θ d) {u v : ℕ} (hu : u < Θ.length)
    (hv : v < Θ.length) (hu' : Θ[u] ∈ C₁ ∨ Θ[u] ∈ C₂) (hv' : Θ[v] ∈ C₁ ∨ Θ[v] ∈ C₂) :
    qHat 𝒞 d C₁ C₂ Θ[u] Θ[v] =
      qg Θ.length ((𝒞.card : ℝ) + C₁.length + C₂.length - 4) (gl Θ (gam 𝒞 C₁ C₂)) (dl Θ d) u v := by
  rw [qHat_eq h𝒞 h₁ h₂ hu' hv' (hd.zero (List.getElem_mem _)) (hd.zero (List.getElem_mem _))]
  unfold qg
  rw [sum_ordering hΘ, sum_ordering hΘ, dl_eq hu hv]
  have e : ∀ x (hx : x < Θ.length), ∑ k ∈ range Θ.length,
      (if h : k < Θ.length then gam 𝒞 C₁ C₂ Θ[k] * d Θ[x] Θ[k] else 0) =
        ∑ k ∈ range Θ.length, gl Θ (gam 𝒞 C₁ C₂) k * dl Θ d x k := fun x hx =>
    sum_congr rfl fun k hk => by
      rw [dite_eq_left (mem_range.1 hk), gl, dite_eq_left (mem_range.1 hk), dl_eq hx (mem_range.1 hk)]
  rw [e u hu, e v hv]

/-- The weights `γ` at the positions of an ordering: positive, `1` on `C₁ ∪ C₂`, of sum `m̂`. -/
private theorem gl_props (h𝒞 : IsClusterSet 𝒞) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂) {Θ : List X}
    (hΘ : IsOrdering (clusterSet 𝒞) Θ) :
    (∀ k < Θ.length, 0 < gl Θ (gam 𝒞 C₁ C₂) k) ∧
      (∀ k (hk : k < Θ.length), Θ[k] ∈ C₁ ∨ Θ[k] ∈ C₂ → gl Θ (gam 𝒞 C₁ C₂) k = 1) ∧
      ∑ k ∈ range Θ.length, gl Θ (gam 𝒞 C₁ C₂) k = ((𝒞.card : ℝ) + C₁.length + C₂.length - 4) + 2 := by
  refine ⟨fun k hk => ?_, fun k hk h => ?_, ?_⟩
  · rw [gl, dite_eq_left hk]
    exact gam_pos ((hΘ.2 _).1 (List.getElem_mem _))
  · rw [gl, dite_eq_left hk]
    exact gam_one h𝒞 h₁ h₂ h
  · rw [show ∑ k ∈ range Θ.length, gl Θ (gam 𝒞 C₁ C₂) k = ∑ w ∈ clusterSet 𝒞, gam 𝒞 C₁ C₂ w from
      (sum_ordering hΘ _).symm, sum_gam h𝒞 h₁ h₂ hne]
    ring

/-- **Case 1 of the source**: "`C₁ = {y₁, y₂}`, `x₁ = y₁` and `x₂ = y₃`. We want to show that ordering
`Θ' = y₂, y₁, y₃, …, yₙ` is compatible with `ω`", for `Θ = a, b, c, R`. The source's argument: `Q̂` is linear in `d`
(`qHat_pos`), `Q̂[d](y₂, y₃) - Q̂[d](y₁, y₃) = ∑_S ω(S) λ(S)` is `≥ 0` by the minimality of `Q̂(x₁, x₂)`, and
`λ(S) ≤ 0`, with `λ(S) < 0` on `𝒮'` (`lam_case1`), so `ω = 0` on `𝒮'` (`case1_list`). -/
private theorem case1 (h𝒞 : IsClusterSet 𝒞) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂) {a b c : X}
    {R : List X} (hΘ : IsOrdering (clusterSet 𝒞) (a :: b :: c :: R)) {d : X → X → ℝ}
    (hd : LCompat (a :: b :: c :: R) d) (ha : a ∈ C₁ ∨ a ∈ C₂) (hb : b ∈ C₁ ∨ b ∈ C₂) (hc : c ∈ C₁ ∨ c ∈ C₂)
    (hmin : qHat 𝒞 d C₁ C₂ a c ≤ qHat 𝒞 d C₁ C₂ b c) : LCompat (b :: a :: c :: R) d := by
  obtain ⟨hg, h1, htot⟩ := gl_props h𝒞 h₁ h₂ hne hΘ
  have e₁ := qHat_pos h𝒞 h₁ h₂ hΘ hd (u := 0) (v := 2) (by simp) (by simp) ha hc
  have e₂ := qHat_pos h𝒞 h₁ h₂ hΘ hd (u := 1) (v := 2) (by simp) (by simp) hb hc
  refine case1_list hΘ.1 hd hg (h1 0 (by simp) ha) (h1 1 (by simp) hb) htot ?_
  rw [show qHat 𝒞 d C₁ C₂ a c = _ from e₁, show qHat 𝒞 d C₁ C₂ b c = _ from e₂] at hmin
  exact hmin

/-- **Case 2 of the source**: "`C₁ = {y₁, y₂}`, `C₂ = {y₃, y₄}`, `x₁ = y₁`, `x₂ = y₄` and `n ≥ 5`. We want to show
that `Θ' = y₂, y₁, y₄, y₃, y₅, …, yₙ` is compatible with `ω`", for `Θ = a, b, c, e, R`. The source's "similar argument
to the one used in Case 1" is here the single comparison `Q̂(y₁, y₄) ≤ Q̂(y₂, y₃)` of two pairs of `C₁ × C₂`:
`Q̂[d](y₂, y₃) - Q̂[d](y₁, y₄) = ∑_S ω(S) λ(S)` is `≥ 0`, and `λ(S) ≤ 0`, with `λ(S) < 0` on `𝒮'` (`lam_case2`), so
`ω = 0` on `𝒮'` (`case2_list`). -/
private theorem case2 (h𝒞 : IsClusterSet 𝒞) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂) {a b c e : X}
    {R : List X} (hR : R ≠ []) (hΘ : IsOrdering (clusterSet 𝒞) (a :: b :: c :: e :: R)) {d : X → X → ℝ}
    (hd : LCompat (a :: b :: c :: e :: R) d) (ha : a ∈ C₁ ∨ a ∈ C₂) (hb : b ∈ C₁ ∨ b ∈ C₂)
    (hc : c ∈ C₁ ∨ c ∈ C₂) (he : e ∈ C₁ ∨ e ∈ C₂) (hmin : qHat 𝒞 d C₁ C₂ a e ≤ qHat 𝒞 d C₁ C₂ b c) :
    LCompat (b :: a :: e :: c :: R) d := by
  obtain ⟨hg, h1, htot⟩ := gl_props h𝒞 h₁ h₂ hne hΘ
  have e₁ := qHat_pos h𝒞 h₁ h₂ hΘ hd (u := 0) (v := 3) (by simp) (by simp) ha he
  have e₂ := qHat_pos h𝒞 h₁ h₂ hΘ hd (u := 1) (v := 2) (by simp) (by simp) hb hc
  refine case2_list hR hΘ.1 hd hg (h1 0 (by simp) ha) (h1 1 (by simp) hb) (h1 2 (by simp) hc)
    (h1 3 (by simp) he) htot ?_
  rw [show qHat 𝒞 d C₁ C₂ a e = _ from e₁, show qHat 𝒞 d C₁ C₂ b c = _ from e₂] at hmin
  exact hmin

end Clusters



/-! ### The merged cluster and the new ordering -/

/-- A walk with steps `±1` visiting distinct values among `0, …, n - 1` is `0, 1, …, n - 1` or its reversal. -/
private theorem walk {n : ℕ} {f : ℕ → ℕ} (hlt : ∀ i < n, f i < n)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hadj : ∀ i, i + 1 < n → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1) :
    (∀ i < n, f i = i) ∨ (∀ i < n, f i + i + 1 = n) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · left
    intro i hi
    have := hlt i hi
    omega
  rcases hadj 0 (by omega) with h | h
  · have key : ∀ i, i < n → ∀ m ≤ i, f m = f 0 + m := by
      intro i
      induction i with
      | zero => intro _ m hm; obtain rfl : m = 0 := by omega
                rfl
      | succ i ih =>
        intro hi m hm
        rcases Nat.lt_or_ge m (i + 1) with hm' | hm'
        · exact ih (by omega) m (by omega)
        · obtain rfl : m = i + 1 := by omega
          have hfi := ih (by omega) i le_rfl
          rcases hadj i hi with h' | h'
          · omega
          · rcases Nat.eq_zero_or_pos i with rfl | hi0
            · omega
            · have hfi' := ih (by omega) (i - 1) (by omega)
              have := hinj (i + 1) hi (i - 1) (by omega) (by omega)
              omega
    left
    have h1 := key (n - 1) (by omega) (n - 1) le_rfl
    have h2 := hlt (n - 1) (by omega)
    intro i hi
    have := key (n - 1) (by omega) i (by omega)
    omega
  · have key : ∀ i, i < n → ∀ m ≤ i, f m + m = f 0 := by
      intro i
      induction i with
      | zero => intro _ m hm; obtain rfl : m = 0 := by omega
                rfl
      | succ i ih =>
        intro hi m hm
        rcases Nat.lt_or_ge m (i + 1) with hm' | hm'
        · exact ih (by omega) m (by omega)
        · obtain rfl : m = i + 1 := by omega
          have hfi := ih (by omega) i le_rfl
          rcases hadj i hi with h' | h'
          · rcases Nat.eq_zero_or_pos i with rfl | hi0
            · omega
            · have hfi' := ih (by omega) (i - 1) (by omega)
              have := hinj (i + 1) hi (i - 1) (by omega) (by omega)
              omega
          · omega
    right
    have h1 := key (n - 1) (by omega) (n - 1) le_rfl
    have h2 := hlt 0 (by omega)
    intro i hi
    have := key (n - 1) (by omega) i (by omega)
    omega

/-- Two neighbours of a list without repetition sit at consecutive positions. -/
private theorem idxOf_of_infix {L : List X} (hL : L.Nodup) {u v : X} (h : [u, v] <:+: L) :
    u ∈ L ∧ v ∈ L ∧ L.idxOf v = L.idxOf u + 1 := by
  obtain ⟨k, hk, hget⟩ := List.infix_iff_getElem?.1 h
  have h0 := hget 0 (by simp)
  have h1 := hget 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_add] at h0 h1
  obtain ⟨hk0, e0⟩ := List.getElem?_eq_some_iff.1 h0
  obtain ⟨hk1, e1⟩ := List.getElem?_eq_some_iff.1 h1
  refine ⟨e0 ▸ List.getElem_mem hk0, e1 ▸ List.getElem_mem hk1, ?_⟩
  rw [← e0, ← e1, hL.idxOf_getElem, hL.idxOf_getElem]
  omega

/-- **A list is determined up to reversal by its neighbours**: if every two consecutive elements of `P` are
neighbours in `L`, and `L`, `P` have the same elements, each once, then `L` is `P` or its reversal. -/
private theorem eq_or_eq_reverse {L P : List X} (hL : L.Nodup) (hP : P.Nodup) (hm : ∀ x, x ∈ L ↔ x ∈ P)
    (hc : ∀ i (h : i + 1 < P.length), Adjacent L P[i] P[i + 1]) : L = P ∨ L = P.reverse := by
  have hlen : L.length = P.length := ((List.perm_ext_iff_of_nodup hL hP).2 hm).length_eq
  have hmem : ∀ i (h : i < P.length), P[i] ∈ L := fun i h => (hm _).2 (List.getElem_mem h)
  let f : ℕ → ℕ := fun i => if h : i < P.length then L.idxOf P[i] else 0
  have hf : ∀ i (h : i < P.length), f i = L.idxOf P[i] := fun i h => dite_eq_left h
  have hlt : ∀ i < P.length, f i < P.length := fun i h => by
    rw [hf i h, ← hlen]
    exact List.idxOf_lt_length_iff.2 (hmem i h)
  have hget : ∀ i (h : i < P.length), L[f i]'(hlen ▸ hlt i h) = P[i] := fun i h => by
    simp only [hf i h]
    exact List.getElem_idxOf _
  have hinj : ∀ i < P.length, ∀ j < P.length, f i = f j → i = j := fun i hi j hj e => by
    have := hget i hi
    rw [show L[f i]'(hlen ▸ hlt i hi) = L[f j]'(hlen ▸ hlt j hj) by simp only [e], hget j hj] at this
    exact (hP.getElem_inj_iff.1 this).symm
  have hadj : ∀ i, i + 1 < P.length → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1 := fun i hi => by
    rw [hf i (by omega), hf (i + 1) hi]
    rcases hc i hi with h | h
    · exact Or.inl (idxOf_of_infix hL h).2.2
    · exact Or.inr (idxOf_of_infix hL h).2.2
  rcases walk hlt hinj hadj with h | h
  · left
    refine List.ext_getElem hlen fun i h₁ h₂ => ?_
    rw [← hget i h₂]
    simp only [h i h₂]
  · right
    refine List.ext_getElem (by rw [hlen, List.length_reverse]) fun i h₁ h₂ => ?_
    rw [List.getElem_reverse]
    have hi : P.length - 1 - i < P.length := by omega
    rw [← hget _ hi]
    have := h _ hi
    congr 1
    omega

omit [DecidableEq X] in
/-- A run of `s, M, t` avoiding the elements of `M` is a run of `s, P, t` for every `P` as long as `M`. -/
private theorem infix_mid {C s M t P : List X} (h : C <:+: s ++ M ++ t) (hC : ∀ x ∈ C, x ∉ M) (hM : M ≠ [])
    (hP : P.length = M.length) : C <:+: s ++ P ++ t := by
  rcases eq_or_ne C [] with rfl | hCne
  · exact List.nil_infix
  have hC0 : 0 < C.length := List.length_pos_iff.2 hCne
  have hM0 : 0 < M.length := List.length_pos_iff.2 hM
  obtain ⟨k, hk, hget⟩ := List.infix_iff_getElem?.1 h
  simp only [List.length_append] at hk
  have hout : k + C.length ≤ s.length ∨ s.length + M.length ≤ k := by
    by_contra hcon
    obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, k ≤ m ∧ s.length ≤ m ∧ (m = k ∨ m = s.length) :=
      ⟨max k s.length, le_max_left _ _, le_max_right _ _, max_choice _ _⟩
    have hm := hget (m - k) (by omega)
    rw [show m - k + k = m by omega, List.append_assoc, List.getElem?_append_right (l₁ := s) hm2,
      List.getElem?_append_left (l₁ := M) (by omega), List.getElem?_eq_getElem (by omega),
      Option.some_inj] at hm
    exact hC _ (List.getElem_mem _) (hm ▸ List.getElem_mem _)
  refine List.infix_iff_getElem?.2 ⟨k, by simp only [List.length_append]; omega, fun i hi => ?_⟩
  rw [← hget i hi, List.append_assoc, List.append_assoc]
  rcases hout with hout | hout
  · rw [List.getElem?_append_left (l₁ := s) (by omega), List.getElem?_append_left (l₁ := s) (by omega)]
  · rw [List.getElem?_append_right (l₁ := s) (by omega), List.getElem?_append_right (l₁ := s) (by omega),
      List.getElem?_append_right (l₁ := P) (by omega), List.getElem?_append_right (l₁ := M) (by omega), hP]

/-- The ordering `s, P, t`, with `C'` equal to `P` or to its reversal, is compatible with the new collection. -/
private theorem finish {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {C₁ C₂ : List X} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞)
    {s M t P : List X} (hΘ : IsOrdering (clusterSet 𝒞) (s ++ M ++ t))
    (hΘc : IsCompatibleWithClusters 𝒞 (s ++ M ++ t)) (hM : ∀ x, x ∈ M → x ∈ C₁ ∨ x ∈ C₂) (hMne : M ≠ [])
    (hP : P.Perm M) {C' : List X} (hC' : C' = P ∨ C' = P.reverse) {d : X → X → ℝ}
    (hd : LCompat (s ++ P ++ t) d) :
    ∃ Θ' : List X, IsOrdering (clusterSet 𝒞) Θ' ∧
      IsCompatibleWithClusters (insert C' ((𝒞.erase C₁).erase C₂)) Θ' ∧ LCompat Θ' d := by
  have hperm : (s ++ P ++ t).Perm (s ++ M ++ t) := (hP.append_left s).append_right t
  refine ⟨s ++ P ++ t, ⟨hperm.nodup_iff.2 hΘ.1, fun x => hperm.mem_iff.trans (hΘ.2 x)⟩, fun C hC => ?_, hd⟩
  rcases mem_insert.1 hC with rfl | hC
  · rcases hC' with rfl | rfl
    · exact Or.inl (List.infix_append _ _ _)
    · exact Or.inr (by rw [List.reverse_reverse]; exact List.infix_append _ _ _)
  · have hdisj : ∀ x ∈ C, x ∉ M := fun x hx hxM =>
      not_mem_rest h𝒞 h₁ h₂ hC (hM x hxM) hx
    have hC𝒞 : C ∈ 𝒞 := mem_of_mem_erase (mem_of_mem_erase hC)
    rcases hΘc C hC𝒞 with h | h
    · exact Or.inl (infix_mid h hdisj hMne hP.length_eq)
    · exact Or.inr (infix_mid h (fun x hx => hdisj x (List.mem_reverse.1 hx)) hMne hP.length_eq)

/-- `Q̂` is symmetric in `(C₁, x₁)` and `(C₂, x₂)` for a symmetric `d`. -/
private theorem qHat_swap (𝒞 : Finset (List X)) (d : X → X → ℝ) (C₁ C₂ : List X) {x₁ x₂ : X}
    (h : d x₁ x₂ = d x₂ x₁) : qHat 𝒞 d C₂ C₁ x₂ x₁ = qHat 𝒞 d C₁ C₂ x₁ x₂ := by
  unfold qHat
  dsimp only
  rw [erase_right_comm (s := 𝒞) (a := C₂), union_comm C₂.toFinset, ← h]
  ring


/-! ### Proposition 4.10 -/

omit [DecidableEq X] in
/-- The neighbours of `a, b`. -/
private theorem chain2 {L : List X} {a b : X} (h : Adjacent L a b) :
    ∀ i (hi : i + 1 < [a, b].length), Adjacent L [a, b][i] [a, b][i + 1] := by
  intro i hi
  rcases i with _ | i
  · exact h
  · simp at hi

omit [DecidableEq X] in
/-- The neighbours of `a, b, c`. -/
private theorem chain3 {L : List X} {a b c : X} (h₁ : Adjacent L a b) (h₂ : Adjacent L b c) :
    ∀ i (hi : i + 1 < [a, b, c].length), Adjacent L [a, b, c][i] [a, b, c][i + 1] := by
  intro i hi
  rcases i with _ | _ | i
  · exact h₁
  · exact h₂
  · simp only [List.length_cons, List.length_nil] at hi
    omega

omit [DecidableEq X] in
/-- The neighbours of `a, b, c, e`. -/
private theorem chain4 {L : List X} {a b c e : X} (h₁ : Adjacent L a b) (h₂ : Adjacent L b c)
    (h₃ : Adjacent L c e) :
    ∀ i (hi : i + 1 < [a, b, c, e].length), Adjacent L [a, b, c, e][i] [a, b, c, e][i + 1] := by
  intro i hi
  rcases i with _ | _ | _ | i
  · exact h₁
  · exact h₂
  · exact h₃
  · simp only [List.length_cons, List.length_nil] at hi
    omega

/-- **Proposition 4.10 when `x₂` is the first node of `σ₂` or `x₁` is not the last node of `σ₁`**, for
`Θ = s, σ₁, σ₂, t`. The new ordering is `s, P, t`, with `P` a reordering of `σ₁ ++ σ₂` along which consecutive nodes
are neighbours in `C'`, so that `C'` is `P` or its reversal (`eq_or_eq_reverse`). `P = σ₁ ++ σ₂` when `x₁`, `x₂` are
neighbours in `Θ` (the source's "If `x₁ ∈ C₁` and `x₂ ∈ C₂` are selected such that `Θ` is also compatible with `𝒞'`
then we are done"). Otherwise, with `Θ` rotated to start at `σ₁ = y₁, y₂`, `P` is `y₂, y₁, y₃` or `y₂, y₁, y₃, y₄`
in Case 1 (`case1`), and `y₂, y₁, y₄, y₃` in Case 2 (`case2`). For `n = 4` in Case 2, which the source leaves out,
`y₁` and `y₄` are neighbours on the circle, and `y₂, y₁, y₄, y₃` is the reversal of a rotation of `Θ`. -/
private theorem core {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) (h2 : ∀ C ∈ 𝒞, C.length ≤ 2)
    {d : X → X → ℝ} {Θ : List X} (hΘ : IsOrdering (clusterSet 𝒞) Θ)
    (hΘc : IsCompatibleWithClusters 𝒞 Θ) (hd : LCompat Θ d) {C₁ C₂ : List X} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞)
    (hne : C₁ ≠ C₂) {σ₁ σ₂ : List X} (hσ₁ : σ₁ = C₁ ∨ σ₁ = C₁.reverse) (hσ₂ : σ₂ = C₂ ∨ σ₂ = C₂.reverse)
    (hinf : σ₁ ++ σ₂ <:+: Θ) {x₁ x₂ : X} (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂)
    (hmin : ∀ y₁ ∈ C₁, ∀ y₂ ∈ C₂, qHat 𝒞 d C₁ C₂ x₁ x₂ ≤ qHat 𝒞 d C₁ C₂ y₁ y₂) {C' : List X}
    (hC' : IsMergedCluster C₁ C₂ x₁ x₂ C') (hcase : σ₂.head? = some x₂ ∨ σ₁.getLast? ≠ some x₁) :
    ∃ Θ' : List X, IsOrdering (clusterSet 𝒞) Θ' ∧
      IsCompatibleWithClusters (insert C' ((𝒞.erase C₁).erase C₂)) Θ' ∧ LCompat Θ' d := by
  obtain ⟨s, t, rfl⟩ := hinf
  have hMN : (σ₁ ++ σ₂).Nodup := hΘ.1.sublist (List.infix_append s (σ₁ ++ σ₂) t).sublist
  have hm₁ : ∀ x, x ∈ σ₁ ↔ x ∈ C₁ := fun x => by rcases hσ₁ with rfl | rfl <;> simp
  have hm₂ : ∀ x, x ∈ σ₂ ↔ x ∈ C₂ := fun x => by rcases hσ₂ with rfl | rfl <;> simp
  have hl₁ : σ₁.length = C₁.length := by rcases hσ₁ with rfl | rfl <;> simp
  have hl₂ : σ₂.length = C₂.length := by rcases hσ₂ with rfl | rfl <;> simp
  have hadj₁ : ∀ u v, [u, v] <:+: σ₁ → Adjacent C' u v := fun u v h => hC'.2.2.2.1 u v (by
    rcases hσ₁ with rfl | rfl
    · exact Or.inl h
    · exact Or.inr (by simpa using List.reverse_infix.2 h))
  have hadj₂ : ∀ u v, [u, v] <:+: σ₂ → Adjacent C' u v := fun u v h => hC'.2.2.2.2 u v (by
    rcases hσ₂ with rfl | rfl
    · exact Or.inl h
    · exact Or.inr (by simpa using List.reverse_infix.2 h))
  have hadj : Adjacent C' x₁ x₂ := hC'.2.2.1
  have hrot : (s ++ (σ₁ ++ σ₂) ++ t).rotate s.length = σ₁ ++ σ₂ ++ (t ++ s) := by
    rw [List.append_assoc, List.rotate_append_length_eq, List.append_assoc]
  have hΘr : IsOrdering (clusterSet 𝒞) (σ₁ ++ σ₂ ++ (t ++ s)) :=
    ⟨hrot ▸ List.nodup_rotate.2 hΘ.1, fun x => by rw [← hrot, List.mem_rotate]; exact hΘ.2 x⟩
  have hdr : LCompat (σ₁ ++ σ₂ ++ (t ++ s)) d := hrot ▸ hd.rotate _
  have hl₁' : 0 < C₁.length := List.length_pos_iff.2 (h𝒞.1 C₁ h₁).1
  have hl₂' : 0 < C₂.length := List.length_pos_iff.2 (h𝒞.1 C₂ h₂).1
  suffices H : ∃ P : List X, P.Perm (σ₁ ++ σ₂) ∧ (∀ i (h : i + 1 < P.length), Adjacent C' P[i] P[i + 1]) ∧
      LCompat (P ++ (t ++ s)) d by
    obtain ⟨P, hP, hc, hdP⟩ := H
    have hPN : P.Nodup := hP.nodup_iff.2 hMN
    have hmem : ∀ x, x ∈ C' ↔ x ∈ P := fun x => by
      rw [hC'.2.1 x, hP.mem_iff, List.mem_append, hm₁, hm₂]
    have hrot' : (P ++ (t ++ s)).rotate (P.length + t.length) = s ++ P ++ t := by
      rw [← List.append_assoc, show P.length + t.length = (P ++ t).length by simp,
        List.rotate_append_length_eq, List.append_assoc]
    refine finish h𝒞 h₁ h₂ hΘ hΘc (fun x hx => ?_) ?_ hP (eq_or_eq_reverse hC'.1 hPN hmem hc)
      (hrot' ▸ hdP.rotate _)
    · rcases List.mem_append.1 hx with h | h
      · exact Or.inl ((hm₁ x).1 h)
      · exact Or.inr ((hm₂ x).1 h)
    · intro h
      have := congrArg List.length h
      simp only [List.length_append, List.length_nil] at this
      omega
  have hL₁ := h2 C₁ h₁
  have hL₂ := h2 C₂ h₂
  have hx₁' := (hm₁ x₁).2 hx₁
  have hx₂' := (hm₂ x₂).2 hx₂
  have hY : ∀ x, x ∈ σ₁ ++ σ₂ → x ∈ C₁ ∨ x ∈ C₂ := fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · exact Or.inl ((hm₁ x).1 h)
    · exact Or.inr ((hm₂ x).1 h)
  have hmin' : ∀ y₁ ∈ σ₁, ∀ y₂ ∈ σ₂, qHat 𝒞 d C₁ C₂ x₁ x₂ ≤ qHat 𝒞 d C₁ C₂ y₁ y₂ :=
    fun y₁ hy₁ y₂ hy₂ => hmin y₁ ((hm₁ _).1 hy₁) y₂ ((hm₂ _).1 hy₂)
  clear hm₁ hm₂ hσ₁ hσ₂ hmin hx₁ hx₂
  rcases σ₁ with _ | ⟨a, _ | ⟨b, _ | ⟨b', σ₁⟩⟩⟩
  · simp at hl₁; omega
  · rcases σ₂ with _ | ⟨c, _ | ⟨e, _ | ⟨e', σ₂⟩⟩⟩
    · simp at hl₂; omega
    · -- `C₁ = {y₁}`, `C₂ = {y₂}`
      obtain rfl : x₁ = a := by simpa using hx₁'
      obtain rfl : x₂ = c := by simpa using hx₂'
      exact ⟨[x₁, x₂], List.Perm.refl _, chain2 hadj, hdr⟩
    · -- `C₁ = {y₁}`, `C₂ = {y₂, y₃}`
      obtain rfl : x₁ = a := by simpa using hx₁'
      have hce : c ≠ e := by simp at hMN; tauto
      rcases (show x₂ = c ∨ x₂ = e by simpa using hx₂') with rfl | rfl
      · exact ⟨[x₁, x₂, e], List.Perm.refl _, chain3 hadj (hadj₂ _ _ (List.infix_refl _)), hdr⟩
      · exfalso
        simp at hcase
        exact hce hcase
    · simp at hl₂; omega
  · rcases σ₂ with _ | ⟨c, _ | ⟨e, _ | ⟨e', σ₂⟩⟩⟩
    · simp at hl₂; omega
    · -- `C₁ = {y₁, y₂}`, `C₂ = {y₃}`
      obtain rfl : x₂ = c := by simpa using hx₂'
      rcases (show x₁ = a ∨ x₁ = b by simpa using hx₁') with rfl | rfl
      · -- Case 1
        refine ⟨[b, x₁, x₂], List.Perm.swap x₁ b [x₂], chain3 (Or.symm (hadj₁ _ _ (List.infix_refl _))) hadj, ?_⟩
        exact case1 h𝒞 h₁ h₂ hne hΘr hdr (hY _ (by simp)) (hY _ (by simp)) (hY _ (by simp))
          (hmin' b (by simp) x₂ (by simp))
      · exact ⟨[a, x₁, x₂], List.Perm.refl _, chain3 (hadj₁ _ _ (List.infix_refl _)) hadj, hdr⟩
    · -- `C₁ = {y₁, y₂}`, `C₂ = {y₃, y₄}`
      have hdis : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e := by simp at hMN; tauto
      have hab := hadj₁ _ _ (List.infix_refl _)
      have hce := hadj₂ _ _ (List.infix_refl _)
      rcases (show x₁ = a ∨ x₁ = b by simpa using hx₁') with rfl | rfl <;>
        rcases (show x₂ = c ∨ x₂ = e by simpa using hx₂') with rfl | rfl
      · -- Case 1
        refine ⟨[b, x₁, x₂, e], List.Perm.swap x₁ b [x₂, e], chain4 (Or.symm hab) hadj hce, ?_⟩
        exact case1 (R := e :: (t ++ s)) h𝒞 h₁ h₂ hne hΘr hdr (hY _ (by simp)) (hY _ (by simp))
          (hY _ (by simp)) (hmin' b (by simp) x₂ (by simp))
      · -- Case 2
        refine ⟨[b, x₁, x₂, c], (List.Perm.swap x₁ b [x₂, c]).trans ((List.Perm.swap c x₂ []).cons b |>.cons x₁),
          chain4 (Or.symm hab) hadj (Or.symm hce), ?_⟩
        rcases eq_or_ne (t ++ s) [] with hR | hR
        · -- `n = 4`: `x₁` and `x₂` are neighbours on the circle
          rw [hR] at hdr ⊢
          exact (hdr.rotate 2).reverse
        · exact case2 h𝒞 h₁ h₂ hne hR hΘr hdr (hY _ (by simp)) (hY _ (by simp)) (hY _ (by simp))
            (hY _ (by simp)) (hmin' b (by simp) c (by simp))
      · exact ⟨[a, x₁, x₂, e], List.Perm.refl _, chain4 hab hadj hce, hdr⟩
      · exfalso
        simp at hcase
        exact hdis.2.2.2.2.2 hcase
    · simp at hl₂; omega
  · simp at hl₁; omega

/-- **Proposition 4.10**: "There exists an ordering of `Y` that is compatible with collection `𝒞'` and split weight
function `ω`", for clusters of at most two nodes, an ordering `Θ` of `Y` compatible with the clusters and with `d` in
which `C₁` (in one of its orientations) is followed by `C₂` (in one of its orientations), and nodes `x₁ ∈ C₁`,
`x₂ ∈ C₂` minimizing `Q̂`.

The source's proof, on an ordering `Θ = y₁, …, yₙ` in which `C₁` is followed by `C₂` (`hadj`; a rotation of `Θ` gives
one of the source's shapes). If `x₁` and `x₂` are neighbours in `Θ`, `C'` is the run of `C₁` and `C₂` in `Θ` or
its reversal. Otherwise, "up to symmetric situations with roles of `C₁` and `C₂` swapped" (on the reversal of `Θ`, `Q̂`
being symmetric in `(C₁, x₁)` and `(C₂, x₂)`, `qHat_swap`), there are the source's Case 1 and Case 2 (`core`).
Neither the source's statement nor this one bounds the number of nodes. The source proves the proposition within the
induction step of Theorem 4.2, where `|Y| > 3`, and its Case 2 takes `n ≥ 5`; here Case 2 also covers `n = 4`, where
`x₁` and `x₂` are neighbours on the circle and the new ordering is the reversal of a rotation of `Θ`. -/
theorem prop4_10 {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) (h2 : ∀ C ∈ 𝒞, C.length ≤ 2)
    {d : X → X → ℝ} {Θ : List X} (hΘ : IsOrdering (clusterSet 𝒞) Θ)
    (hΘc : IsCompatibleWithClusters 𝒞 Θ) (hd : LCompat Θ d) {C₁ C₂ : List X} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞)
    (hne : C₁ ≠ C₂)
    (hadj : ∃ σ₁ σ₂ : List X, (σ₁ = C₁ ∨ σ₁ = C₁.reverse) ∧ (σ₂ = C₂ ∨ σ₂ = C₂.reverse) ∧ σ₁ ++ σ₂ <:+: Θ)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂)
    (hmin : ∀ y₁ ∈ C₁, ∀ y₂ ∈ C₂, qHat 𝒞 d C₁ C₂ x₁ x₂ ≤ qHat 𝒞 d C₁ C₂ y₁ y₂) {C' : List X}
    (hC' : IsMergedCluster C₁ C₂ x₁ x₂ C') :
    ∃ Θ' : List X, IsOrdering (clusterSet 𝒞) Θ' ∧
      IsCompatibleWithClusters (insert C' ((𝒞.erase C₁).erase C₂)) Θ' ∧ LCompat Θ' d := by
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hinf⟩ := hadj
  by_cases hcase : σ₂.head? = some x₂ ∨ σ₁.getLast? ≠ some x₁
  · exact core h𝒞 h2 hΘ hΘc hd h₁ h₂ hne hσ₁ hσ₂ hinf hx₁ hx₂ hmin hC' hcase
  -- the symmetric situation: the roles of `C₁` and `C₂` swapped, on the reversal of `Θ`
  have hlast : σ₁.getLast? = some x₁ := by tauto
  have hmemΘ : ∀ x, x ∈ C₁ ∨ x ∈ C₂ → x ∈ Θ := fun x hx => (hΘ.2 x).2 (by
    rcases hx with hx | hx
    · exact mem_biUnion.2 ⟨C₁, h₁, List.mem_toFinset.2 hx⟩
    · exact mem_biUnion.2 ⟨C₂, h₂, List.mem_toFinset.2 hx⟩)
  have hsym : ∀ y₁ ∈ C₁, ∀ y₂ ∈ C₂, qHat 𝒞 d C₂ C₁ y₂ y₁ = qHat 𝒞 d C₁ C₂ y₁ y₂ := fun y₁ hy₁ y₂ hy₂ =>
    qHat_swap 𝒞 d C₁ C₂ (hd.symm (hmemΘ _ (Or.inl hy₁)) (hmemΘ _ (Or.inr hy₂)))
  obtain ⟨Θ', h₁', h₂', h₃'⟩ := core (C₁ := C₂) (C₂ := C₁) (σ₁ := σ₂.reverse) (σ₂ := σ₁.reverse)
    (x₁ := x₂) (x₂ := x₁) (Θ := Θ.reverse) h𝒞 h2
    ⟨List.nodup_reverse.2 hΘ.1, fun x => List.mem_reverse.trans (hΘ.2 x)⟩
    (fun C hC => by
      rcases hΘc C hC with h | h
      · exact Or.inr (List.reverse_infix.2 h)
      · exact Or.inl (by simpa using List.reverse_infix.2 h))
    hd.reverse h₂ h₁ (Ne.symm hne)
    (by rcases hσ₂ with rfl | rfl <;> simp)
    (by rcases hσ₁ with rfl | rfl <;> simp)
    (by rw [← List.reverse_append]; exact List.reverse_infix.2 hinf) hx₂ hx₁
    (fun y₁ hy₁ y₂ hy₂ => by rw [hsym x₁ hx₁ x₂ hx₂, hsym y₂ hy₂ y₁ hy₁]; exact hmin y₂ hy₂ y₁ hy₁)
    ⟨hC'.1, fun x => (hC'.2.1 x).trans or_comm, Or.symm hC'.2.2.1, hC'.2.2.2.2, hC'.2.2.2.1⟩
    (Or.inl (by rw [List.head?_reverse]; exact hlast))
  exact ⟨Θ', h₁', by rwa [erase_right_comm], h₃'⟩

end BMS
