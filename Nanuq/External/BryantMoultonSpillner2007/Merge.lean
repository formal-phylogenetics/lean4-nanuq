module

public import Nanuq.External.BryantMoultonSpillner2007.Reduction

/-!
# Bryant, Moulton, Spillner 2007: Proposition 4.5

Two neighbours `x₁ = a`, `x₂ = b` of an ordering compatible with a circular distance `d` are replaced by one node `y`,
named `a`, at the distances `d'(y, ·) = λ d(x₁, ·) + (1 - λ) d(x₂, ·)` (`BMS.mergeDist`).

* `BMS.prop4_5_i`: **Proposition 4.5 (i)**, `d'` is compatible with the ordering with `b` removed.
* `BMS.prop4_5_ii`: **Proposition 4.5 (ii)**, an ordering compatible with `d'` gives one compatible with `d`, with
  `x₁, x₂` or `x₂, x₁` in the place of `y`.

The source's proof: "(i) and (ii) can be proven using convexity arguments, or in a way analogous to our proof of
Propositions 4.3 and 4.4, respectively." Here, with the ordering read as `x₁, x₂, x₃, …, xₙ`:

* (i) by convexity, as `BMS.kal_dred` for Proposition 4.3: on the positions of `y, x₃, …, xₙ`, `d'` is
  `λ D∘φ₂ + (1 - λ) D∘φ₃`, `D` the distance on the positions of `x₁, x₂, x₃, …, xₙ` and `φ₂`, `φ₃` the increasing maps
  of positions sending `y` to `x₁` and to `x₂`, a convex combination of Kalmanson metrics.
* (ii) as Proposition 4.4: the weight of a split of `d'` is a combination of weights of splits of `d`, so the splits
  of positive weight of `d` give splits of positive weight of `d'`; these are splits of the ordering compatible with
  `d'` by the uniqueness of the representation (`BMS.isRun_or_sdiff`), and the splits of `d` are then splits of one of
  the two expansions. The splits of positive weight with a side `{x₂, …, x_{j+1}}`, `2 ≤ j ≤ n - 2`, choose between
  the two: both `A' = {x₃, …, x_{j+1}}` and `A' ∪ {y}` are sides of splits of positive weight of `d'`, so `A'` lies
  next to `y`, and on the same side of `y` for all of them, these sets being nested.
-/

@[expose] public noncomputable section

open Finset

namespace BMS

variable {X : Type*} [DecidableEq X]

/-- The distance of Proposition 4.5: the nodes `a` and `b` replaced by one node, named `a`, at the distances
`λ d(a, ·) + (1 - λ) d(b, ·)`; the other distances are those of `d`. -/
def mergeDist (lam : ℝ) (d : X → X → ℝ) (a b : X) (u v : X) : ℝ :=
  if u = a then (if v = a then 0 else lam * d a v + (1 - lam) * d b v)
  else if v = a then lam * d a u + (1 - lam) * d b u
  else d u v

/-! ### Proposition 4.5 (i) -/

/-- The merged distance on positions: `λ D∘φ₂ + (1 - λ) D∘φ₃`, for the increasing maps `φ₂` (`0 ↦ 0`, `p ↦ p + 1`
for `p ≥ 1`) and `φ₃` (`p ↦ p + 1`) of positions, which send the position `0` of `y` to the positions of `x₁` and
`x₂`. -/
private def dmerge (lam : ℝ) (D : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ :=
  lam * D (φ₂ p) (φ₂ q) + (1 - lam) * D (φ₃ p) (φ₃ q)

/-- **Proposition 4.5 (i) on positions**: the merged distance is a Kalmanson metric for `y, x₃, …, xₙ` if `D` is one
for `x₁, x₂, x₃, …, xₙ`, as a convex combination of `D` read through two increasing maps of positions. -/
private theorem kal_dmerge {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {m : ℕ} {D : ℕ → ℕ → ℝ}
    (h : Kal (m + 2) D) : Kal (m + 1) (dmerge lam D) := by
  have k₂ : Kal (m + 1) fun p q => D (φ₂ p) (φ₂ q) :=
    kal_comp h (fun p q hpq hq => by unfold φ₂; split_ifs <;> omega)
      (fun p hp => by unfold φ₂; split_ifs <;> omega)
  have k₃ : Kal (m + 1) fun p q => D (φ₃ p) (φ₃ q) :=
    kal_comp h (fun p q hpq hq => by unfold φ₃; omega) (fun p hp => by unfold φ₃; omega)
  exact kal_add k₂ k₃ h0 (by linarith)

/-- **The merged distance on the positions of `a, R`** is `dmerge` of the distance on the positions of `a, b, R`, for
a distance symmetric with zero diagonal on these. -/
private theorem dl_mergeDist (lam : ℝ) {a b : X} {R : List X} (hN : (a :: b :: R).Nodup)
    {d : X → X → ℝ} (hs : ∀ u ∈ a :: b :: R, ∀ v ∈ a :: b :: R, d u v = d v u)
    (hz : ∀ u ∈ a :: b :: R, d u u = 0) {p q : ℕ} (hp : p < R.length + 1) (hq : q < R.length + 1) :
    dl (a :: R) (mergeDist lam d a b) p q = dmerge lam (dl (a :: b :: R) d) p q := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hN
  obtain ⟨⟨hab, haR⟩, hbR, -⟩ := hN
  have hR : ∀ k (hk : k < R.length), R[k] ≠ a := fun k hk e => haR (e ▸ List.getElem_mem hk)
  have m0 : a ∈ a :: b :: R := by simp
  have m1 : b ∈ a :: b :: R := by simp
  have mR : ∀ k (hk : k < R.length), R[k] ∈ a :: b :: R := fun k hk => by simp [List.getElem_mem]
  rcases p with _ | p <;> rcases q with _ | q
  · simp [dl, dmerge, φ₂, φ₃, mergeDist, hz a m0, hz b m1]
  · have hk : q < R.length := by omega
    simp [dl, dmerge, φ₂, φ₃, mergeDist, hR q hk, hk]
  · have hk : p < R.length := by omega
    simp [dl, dmerge, φ₂, φ₃, mergeDist, hR p hk, hk, hs R[p] (mR p hk) a m0, hs R[p] (mR p hk) b m1]
  · have hk : p < R.length := by omega
    have hk' : q < R.length := by omega
    simp [dl, dmerge, φ₂, φ₃, mergeDist, hR p hk, hR q hk', hk, hk']
    ring

/-- **Proposition 4.5 (i)** for the ordering `a, b, R`. -/
private theorem prop4_5_i_core {a b : X} {R : List X} (hN : (a :: b :: R).Nodup) {d : X → X → ℝ}
    (h : LCompat (a :: b :: R) d) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    LCompat (a :: R) (mergeDist lam d a b) := by
  have K := lcompat_iff_kal.1 h
  simp only [List.length_cons] at K
  rw [lcompat_iff_kal]
  simp only [List.length_cons]
  exact kal_congr (kal_dmerge h0 h1 K) fun p q hp hq =>
    dl_mergeDist lam hN (fun u hu v hv => h.symm hu hv) (fun u hu => h.zero hu) hp hq

/-- The ordering `Θ₀` with the neighbours `a, b` read from `a`: a rotation of `Θ₀`, or of its reversal, is
`a, b, R`, and the rotation of `a, R` back is `Θ₀` without `b`. -/
private theorem normalize₂ {Θ₀ : List X} (hΘ₀ : Θ₀.Nodup) {a b : X} (hab : [a, b] <:+: Θ₀ ∨ [b, a] <:+: Θ₀) :
    ∃ R : List X, (a :: b :: R).Nodup ∧ (∀ w, w ∈ a :: b :: R ↔ w ∈ Θ₀) ∧
      (∀ d, LCompat Θ₀ d → LCompat (a :: b :: R) d) ∧
      ∀ d, LCompat (a :: R) d → LCompat (Θ₀.erase b) d := by
  rcases hab with ⟨s, t, rfl⟩ | ⟨s, t, rfl⟩
  · have hbs : b ∉ s := fun h =>
      (List.nodup_append.1 (List.nodup_append.1 hΘ₀).1).2.2 b h b (by simp) rfl
    have hab : a ≠ b := by
      intro e; subst e; simp [List.nodup_append] at hΘ₀
    have hrot : (s ++ [a, b] ++ t).rotate s.length = a :: b :: (t ++ s) := by
      rw [List.append_assoc, List.rotate_append_length_eq]; simp
    refine ⟨t ++ s, ?_, fun w => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · rw [← hrot]; exact (List.nodup_rotate).2 hΘ₀
    · rw [← hrot, List.mem_rotate]
    · rw [← hrot]; exact hd.rotate _
    · have he : (s ++ [a, b] ++ t).erase b = s ++ [a] ++ t := by
        rw [List.append_assoc, List.erase_append_right _ hbs]
        simp [List.erase_cons_tail, hab]
      have hrot' : (a :: (t ++ s)).rotate (t.length + 1) = s ++ [a] ++ t := by
        have := List.rotate_append_length_eq ([a] ++ t) s
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        rw [show t.length + 1 = 0 + 1 + t.length by omega]
        simpa using this
      rw [he, ← hrot']
      exact hd.rotate _
  · have hbs : b ∉ s := fun h =>
      (List.nodup_append.1 (List.nodup_append.1 hΘ₀).1).2.2 b h b (by simp) rfl
    have hba : b ≠ a := by
      intro e; subst e; simp [List.nodup_append] at hΘ₀
    have hrev : (s ++ [b, a] ++ t).reverse = t.reverse ++ [a, b] ++ s.reverse := by simp
    have hrot : (t.reverse ++ [a, b] ++ s.reverse).rotate t.reverse.length =
        a :: b :: (s.reverse ++ t.reverse) := by
      rw [List.append_assoc, List.rotate_append_length_eq]; simp
    refine ⟨s.reverse ++ t.reverse, ?_, fun w => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · rw [← hrot, List.nodup_rotate, ← hrev, List.nodup_reverse]; exact hΘ₀
    · rw [← hrot, List.mem_rotate, ← hrev, List.mem_reverse]
    · rw [← hrot, ← hrev]; exact hd.reverse.rotate _
    · have he : (s ++ [b, a] ++ t).erase b = s ++ [a] ++ t := by
        rw [List.append_assoc, List.erase_append_right _ hbs]
        simp
      have hrot' : (a :: (s.reverse ++ t.reverse)).rotate (s.length + 1) = t.reverse ++ [a] ++ s.reverse := by
        have := List.rotate_append_length_eq ([a] ++ s.reverse) t.reverse
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse] at this
        rw [show s.length + 1 = 0 + 1 + s.length by omega]
        simpa using this
      have hr : (t.reverse ++ [a] ++ s.reverse).reverse = s ++ [a] ++ t := by simp
      rw [he, ← hr, ← hrot']
      exact (hd.rotate _).reverse

/-- **Proposition 4.5 (i)**: "`d'` is circular and compatible with ordering `y, x₃, …, xₙ` of `M'`", for neighbours
`a, b` of an ordering `Θ₀` compatible with `d`. The source's proof: "(i) [...] can be proven using convexity
arguments". A rotation of `Θ₀`, or of its reversal, is `a, b, R` (`normalize₂`); on the positions of `a, R` the
merged distance is `λ D∘φ₂ + (1 - λ) D∘φ₃` (`dl_mergeDist`), `D` the distance on the positions of `a, b, R`, a
Kalmanson metric (`kal_dmerge`, as `BMS.kal_dred`), so `a, R` is compatible with it by the characterization of Chepoi
and Fichet; the rotation of `a, R` back is `Θ₀` without `b`. -/
theorem prop4_5_i {Θ₀ : List X} (hΘ₀ : Θ₀.Nodup) {a b : X} (hab : [a, b] <:+: Θ₀ ∨ [b, a] <:+: Θ₀)
    {d : X → X → ℝ} (h : LCompat Θ₀ d) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    LCompat (Θ₀.erase b) (mergeDist lam d a b) := by
  obtain ⟨R, hN, -, hc, hb⟩ := normalize₂ hΘ₀ hab
  exact hb _ (prop4_5_i_core hN (hc d h) h0.le h1.le)

/-! ### Proposition 4.5 (ii) -/

/-- The weight of the merged split `{x_{i+2}, …, x_{j+2}}` with `2 ≤ i` and `j + 1 < n - 1`: the weight of the same
split for `D`. -/
private theorem sw_dmerge_ge (lam : ℝ) {m : ℕ} (D : ℕ → ℕ → ℝ) {i j : ℕ} (h2 : 2 ≤ i) (hij : i ≤ j)
    (hj : j + 1 ≤ m) : sw (m + 1) (dmerge lam D) (i, j) = sw (m + 2) D (i + 1, j + 1) := by
  have n1 : nxt (m + 1) j = j + 1 := by unfold nxt; split_ifs <;> omega
  have n2 : nxt (m + 2) (j + 1) = j + 2 := by unfold nxt; split_ifs <;> omega
  have a2 : ∀ p, 1 ≤ p → φ₂ p = p + 1 := fun p hp => φ₂_of_pos (by omega)
  simp only [sw, dmerge, n1, n2, a2 (i - 1) (by omega), a2 i (by omega), a2 j (by omega), a2 (j + 1) (by omega), φ₃,
    show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega]
  ring

/-- The weight of the merged split `{x₃, …, x_{j+2}}` with `j + 1 < n - 1`: `λ ω({x₂, x₃, …, x_{j+2}}) +
ω({x₃, …, x_{j+2}})`, `ω` the weights for `D`. -/
private theorem sw_dmerge_one (lam : ℝ) {m : ℕ} (D : ℕ → ℕ → ℝ) {j : ℕ} (h1 : 1 ≤ j) (hj : j + 1 ≤ m) :
    sw (m + 1) (dmerge lam D) (1, j) = lam * sw (m + 2) D (1, j + 1) + sw (m + 2) D (2, j + 1) := by
  have n1 : nxt (m + 1) j = j + 1 := by unfold nxt; split_ifs <;> omega
  have n2 : nxt (m + 2) (j + 1) = j + 2 := by unfold nxt; split_ifs <;> omega
  have a2 : ∀ p, 1 ≤ p → φ₂ p = p + 1 := fun p hp => φ₂_of_pos (by omega)
  simp only [sw, dmerge, n1, n2, a2 1 le_rfl, a2 j h1, a2 (j + 1) (by omega), φ₂_zero, φ₃,
    Nat.sub_self, show 2 - 1 = 1 from rfl]
  ring

/-- The weight of the merged split `{x_{i+2}, …, xₙ}` with `2 ≤ i`: `ω({x_{i+2}, …, xₙ}) + (1 - λ) ω({x₂, …,
x_{i+1}})`, by the symmetry of `D`. -/
private theorem sw_dmerge_last (lam : ℝ) {m : ℕ} {D : ℕ → ℕ → ℝ} (hK : Kal (m + 2) D) {i : ℕ} (h2 : 2 ≤ i)
    (hi : i ≤ m) :
    sw (m + 1) (dmerge lam D) (i, m) = sw (m + 2) D (i + 1, m + 1) + (1 - lam) * sw (m + 2) D (1, i) := by
  have n1 : nxt (m + 1) m = 0 := by unfold nxt; simp
  have n2 : nxt (m + 2) (m + 1) = 0 := by unfold nxt; simp
  have n3 : nxt (m + 2) i = i + 1 := by unfold nxt; split_ifs <;> omega
  have a2 : ∀ p, 1 ≤ p → φ₂ p = p + 1 := fun p hp => φ₂_of_pos (by omega)
  simp only [sw, dmerge, n1, n2, n3, a2 (i - 1) (by omega), a2 i (by omega), a2 m (by omega), φ₂_zero, φ₃,
    show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega, Nat.sub_self, zero_add]
  rw [hK.1 (i + 1) 0 (by omega) (by omega), hK.1 i 0 (by omega) (by omega), hK.1 (i + 1) 1 (by omega) (by omega),
    hK.1 i 1 (by omega) (by omega)]
  ring

/-- The sides of `x, L`. -/
private theorem mem_side_cons {x : X} {L : List X} (hx : x ∉ L) {w : X} {i j : ℕ} :
    w ∈ side (x :: L) (i, j) ↔ (w = x ∧ i = 0) ∨ (w ∈ L ∧ i ≤ L.idxOf w + 1 ∧ L.idxOf w + 1 ≤ j) := by
  rw [mem_side]
  by_cases hw : w = x
  · subst hw; simp [hx]
  · have hw' : ¬(x == w) = true := by simpa using Ne.symm hw
    simp only [List.mem_cons, hw, false_or, List.idxOf_cons, hw', Bool.false_eq_true, ite_false, false_and]

/-- The sides of `x, L` avoiding `x` are those of `L`. -/
private theorem side_cons_succ {x : X} {L : List X} (hx : x ∉ L) (i j : ℕ) :
    side (x :: L) (i + 1, j + 1) = side L (i, j) := by
  ext w
  rw [mem_side_cons hx, mem_side]
  simp only [Nat.add_one_ne_zero, and_false, false_or, Nat.add_le_add_iff_right]

/-- The sides of `x, L` holding `x`. -/
private theorem side_cons_zero {x : X} {L : List X} (hx : x ∉ L) (j : ℕ) :
    side (x :: L) (0, j + 1) = insert x (side L (0, j)) := by
  ext w
  rw [mem_side_cons hx, Finset.mem_insert, mem_side]
  simp only [and_true, zero_le, true_and, Nat.add_le_add_iff_right]

/-- A run of `L` is a run of `x, L`. -/
private theorem isRun_cons {x : X} {L : List X} (hx : x ∉ L) {S : Finset X} (h : IsRun L S) : IsRun (x :: L) S := by
  obtain ⟨i, j, hij, hj, rfl⟩ := h
  exact ⟨i + 1, j + 1, by omega, by simp; omega, (side_cons_succ hx i j).symm⟩

/-- A set avoiding `x` that is, up to complement, a run of `x, L` is a run of `L`. -/
private theorem isRun_tail {x : X} {L : List X} (hN : (x :: L).Nodup) {S : Finset X} (hx : x ∉ S)
    (hS : ∀ w ∈ S, w ∈ L) (hne : S.Nonempty)
    (h : IsRun (x :: L) S ∨ IsRun (x :: L) ((x :: L).toFinset \ S)) : IsRun L S := by
  have hxL : x ∉ L := (List.nodup_cons.1 hN).1
  have key : ∀ i j, i ≤ j → j < L.length + 1 → S = side (x :: L) (i, j) → IsRun L S := by
    intro i j hij hj e
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact absurd (e ▸ (mem_side_cons hxL).2 (Or.inl ⟨rfl, rfl⟩)) hx
    · refine ⟨i - 1, j - 1, by omega, by omega, ?_⟩
      rw [e, ← side_cons_succ hxL, show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]
  rcases h with ⟨i, j, hij, hj, e⟩ | ⟨i, j, hij, hj, e⟩
  · exact key i j hij (by simpa using hj) e
  · have hxc : x ∈ (x :: L).toFinset \ S := Finset.mem_sdiff.2 ⟨by simp, hx⟩
    rw [e, mem_side_cons hxL] at hxc
    have hi : i = 0 := by
      rcases hxc with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hxL
    subst hi
    have hmem : ∀ w, w ∈ S ↔ w ∈ L ∧ j < L.idxOf w + 1 := by
      intro w
      have hw : w ∈ (x :: L).toFinset \ S ↔ w ∈ side (x :: L) (0, j) := by rw [e]
      rw [Finset.mem_sdiff, List.mem_toFinset, mem_side_cons hxL] at hw
      constructor
      · intro hwS
        have hwL := hS w hwS
        refine ⟨hwL, ?_⟩
        by_contra hc
        exact (hw.2 (Or.inr ⟨hwL, Nat.zero_le _, by omega⟩)).2 hwS
      · rintro ⟨hwL, hj⟩
        by_contra hwS
        rcases hw.1 ⟨List.mem_cons_of_mem _ hwL, hwS⟩ with ⟨rfl, -⟩ | ⟨-, -, h⟩
        · exact hxL hwL
        · omega
    obtain ⟨w₀, hw₀⟩ := hne
    have h₀ := (hmem w₀).1 hw₀
    have hl := List.idxOf_lt_length_iff.2 h₀.1
    refine key (j + 1) L.length (by omega) (by omega) ?_
    ext w
    rw [hmem, mem_side_cons hxL]
    constructor
    · rintro ⟨h1, h2⟩
      have := List.idxOf_lt_length_iff.2 h1
      exact Or.inr ⟨h1, by omega, by omega⟩
    · rintro (⟨-, h⟩ | ⟨h1, h2, -⟩)
      · omega
      · exact ⟨h1, by omega⟩

/-- **A run whose complement is a run is a prefix or a suffix**: if two disjoint runs `A`, `B` of `M` cover `M`, then
`A` is a proper prefix or a proper suffix of `M`. -/
private theorem prefix_or_suffix {M : List X} (hM : M.Nodup) {A B : Finset X} (hA : IsRun M A) (hB : IsRun M B)
    (hdisj : Disjoint A B) (hcov : ∀ w ∈ M, w ∈ A ∨ w ∈ B) :
    (∃ k, k + 1 < M.length ∧ A = side M (0, k)) ∨ (∃ k, 1 ≤ k ∧ k < M.length ∧ A = side M (k, M.length - 1)) := by
  obtain ⟨i₁, j₁, hij₁, hj₁, rfl⟩ := hA
  obtain ⟨i₂, j₂, hij₂, hj₂, rfl⟩ := hB
  have mem : ∀ k (hk : k < M.length) (p : ℕ × ℕ), M[k] ∈ side M p ↔ p.1 ≤ k ∧ k ≤ p.2 :=
    fun k hk p => getElem_mem_side hM hk
  have hB₀ := (mem i₂ (by omega) (i₂, j₂)).2 ⟨le_rfl, hij₂⟩
  have hA₀ := (mem i₁ (by omega) (i₁, j₁)).2 ⟨le_rfl, hij₁⟩
  rcases Nat.eq_zero_or_pos i₁ with rfl | hi₁
  · left
    refine ⟨j₁, ?_, rfl⟩
    by_contra hc
    have : M[i₂] ∈ side M (0, j₁) := (mem i₂ (by omega) (0, j₁)).2 ⟨Nat.zero_le _, by omega⟩
    exact Finset.disjoint_left.1 hdisj this hB₀
  rcases Nat.lt_or_ge j₁ (M.length - 1) with hj | hj
  · exfalso
    have c0 := hcov M[0] (List.getElem_mem _)
    have c1 := hcov M[M.length - 1] (List.getElem_mem _)
    rw [mem, mem] at c0 c1
    simp only at c0 c1
    have e1 : i₂ = 0 := by omega
    have e2 : j₂ = M.length - 1 := by omega
    have : M[i₁] ∈ side M (i₂, j₂) := (mem i₁ (by omega) (i₂, j₂)).2 ⟨by omega, by omega⟩
    exact Finset.disjoint_left.1 hdisj hA₀ this
  · right
    exact ⟨i₁, hi₁, by omega, by rw [show j₁ = M.length - 1 by omega]⟩

/-- The sides of `x, y, L` avoiding `x` and `y` are those of `L`. -/
private theorem side_two_cons_ge {x y : X} {L : List X} (hN : (x :: y :: L).Nodup) (i j : ℕ) :
    side (x :: y :: L) (i + 2, j + 2) = side L (i, j) := by
  have hx : x ∉ y :: L := (List.nodup_cons.1 hN).1
  have hy : y ∉ L := (List.nodup_cons.1 (List.nodup_cons.1 hN).2).1
  rw [show (i + 2, j + 2) = (i + 1 + 1, j + 1 + 1) from rfl, side_cons_succ hx, side_cons_succ hy]

/-- The sides of `x, y, L` holding `y` but not `x`. -/
private theorem side_two_cons_one {x y : X} {L : List X} (hN : (x :: y :: L).Nodup) (j : ℕ) :
    side (x :: y :: L) (1, j + 2) = insert y (side L (0, j)) := by
  have hx : x ∉ y :: L := (List.nodup_cons.1 hN).1
  have hy : y ∉ L := (List.nodup_cons.1 (List.nodup_cons.1 hN).2).1
  rw [show (1, j + 2) = (0 + 1, j + 1 + 1) from rfl, side_cons_succ hx, side_cons_zero hy]

/-- The sides `{b}`, all but `a`, and all but `a, b` of `a, b, R`. -/
private theorem side_two_cons_small {a b : X} {R : List X} (hN : (a :: b :: R).Nodup) :
    side (a :: b :: R) (1, 1) = {b} ∧
      (a :: b :: R).toFinset \ side (a :: b :: R) (1, R.length + 1) = {a} ∧
      (a :: b :: R).toFinset \ side (a :: b :: R) (2, R.length + 1) = {a, b} := by
  have ha : a ∉ b :: R := (List.nodup_cons.1 hN).1
  have hb : b ∉ R := (List.nodup_cons.1 (List.nodup_cons.1 hN).2).1
  have hab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self)
  refine ⟨?_, ?_, ?_⟩
  · rw [show ((1 : ℕ), (1 : ℕ)) = (0 + 1, 0 + 1) from rfl, side_cons_succ ha]
    ext w
    rw [mem_side_cons hb, Finset.mem_singleton]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, -, h⟩)
      · exact h
      · omega
    · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
  · rw [show ((1 : ℕ), R.length + 1) = (0 + 1, R.length + 1) from rfl, side_cons_succ ha]
    ext w
    rw [Finset.mem_sdiff, List.mem_toFinset, mem_side_cons hb, Finset.mem_singleton]
    by_cases hw : w ∈ R
    · have := List.idxOf_lt_length_iff.2 hw
      have hwa : w ≠ a := fun e => ha (e ▸ List.mem_cons_of_mem _ hw)
      simp only [hwa, iff_false, not_and, not_or]
      intro _ _ h
      exact h hw (by omega) (by omega)
    · simp only [List.mem_cons, hw, or_false, false_and, and_true]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h1 h2
      · rintro rfl; exact ⟨Or.inl rfl, hab⟩
  · rw [show ((2 : ℕ), R.length + 1) = (1 + 1, R.length + 1) from rfl, side_cons_succ ha]
    ext w
    rw [Finset.mem_sdiff, List.mem_toFinset, mem_side_cons hb, Finset.mem_insert, Finset.mem_singleton]
    by_cases hw : w ∈ R
    · have := List.idxOf_lt_length_iff.2 hw
      have hwa : w ≠ a := fun e => ha (e ▸ List.mem_cons_of_mem _ hw)
      have hwb : w ≠ b := fun e => hb (e ▸ hw)
      simp only [hwa, hwb, or_false, iff_false, not_and, not_or]
      intro _ _ h
      exact h hw (by omega) (by omega)
    · simp only [List.mem_cons, hw, or_false, false_and]
      constructor
      · rintro ⟨h1, -⟩; exact h1
      · intro h; exact ⟨h, by omega⟩

/-- The complement in `a, b, R` of the side `{b} ∪ A'`, for `A'` a proper suffix of `M`, is `a` with the rest of `M`. -/
private theorem compl_suffix {a b : X} {R M : List X} (hN : (a :: b :: R).Nodup) (hRM : ∀ w, w ∈ R ↔ w ∈ M)
    (k : ℕ) : (a :: b :: R).toFinset \ insert b (side M (k + 1, M.length - 1)) = insert a (side M (0, k)) := by
  have ha : a ∉ b :: R := (List.nodup_cons.1 hN).1
  have hb : b ∉ R := (List.nodup_cons.1 (List.nodup_cons.1 hN).2).1
  have hab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self)
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset, List.mem_cons, mem_side]
  by_cases hw : w ∈ M
  · have hwR := (hRM w).2 hw
    have := List.idxOf_lt_length_iff.2 hw
    have hwa : w ≠ a := fun e => ha (e ▸ List.mem_cons_of_mem _ hwR)
    have hwb : w ≠ b := fun e => hb (e ▸ hwR)
    simp only [hwa, hwb, hwR, hw, true_and, false_or, or_true, Nat.zero_le]
    omega
  · have hwR : w ∉ R := fun h => hw ((hRM w).1 h)
    simp only [hwR, hw, or_false, false_and]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl; exact ⟨Or.inl rfl, hab⟩

/-- The runs of `x, y, M` (the expansions `a, b, M` and `b, a, M` of `a, M`): the runs of `M`, `{x}`, `{y}` and
`{x, y}`. -/
private theorem runs_two_cons {x y : X} {M : List X} (hE : (x :: y :: M).Nodup) :
    (∀ S, IsRun M S → IsRun (x :: y :: M) S) ∧ IsRun (x :: y :: M) {x} ∧ IsRun (x :: y :: M) {y} ∧
      IsRun (x :: y :: M) {x, y} := by
  have hx : x ∉ y :: M := (List.nodup_cons.1 hE).1
  have hy : y ∉ M := (List.nodup_cons.1 (List.nodup_cons.1 hE).2).1
  refine ⟨fun S h => isRun_cons hx (isRun_cons hy h), ?_, ?_, ?_⟩
  · simpa using isRun_of_infix hE (l := [x]) ((List.singleton_infix_iff x _).2 (by simp)) (by simp)
  · simpa using isRun_of_infix hE (l := [y]) ((List.singleton_infix_iff y _).2 (by simp)) (by simp)
  · simpa using isRun_of_infix hE (l := [x, y]) ⟨[], M, by simp⟩ (by simp)

/-- **The merged splits of positive weight are runs of `M`**: for an ordering `a, M` compatible with the merged
distance, the side `{x_{i+2}, …, x_{j+2}}` of the arc `(i, j)` of `a, R` of positive merged weight is a run of `M`:
it or its complement is a run of `a, M` by the uniqueness of the representation (`isRun_or_sdiff`), and it avoids
`a`. -/
private theorem merged_runs {a b : X} {R M : List X} (hN : (a :: b :: R).Nodup) (hT : (a :: M).Nodup)
    (hRM : ∀ w, w ∈ R ↔ w ∈ M) {d : X → X → ℝ} (h₀ : LCompat (a :: b :: R) d) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (h' : LCompat (a :: M) (mergeDist lam d a b)) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ R.length) (hpos : 0 < sw (R.length + 1) (dmerge lam (dl (a :: b :: R) d)) (i, j)) :
    IsRun M (side R (i - 1, j - 1)) := by
  have hN' : (a :: R).Nodup := hN.sublist (List.Sublist.cons_cons a (List.sublist_cons_self b _))
  have haR : a ∉ R := (List.nodup_cons.1 hN').1
  have hR : R.Nodup := (List.nodup_cons.1 hN').2
  have hmem' : ∀ w, w ∈ a :: R ↔ w ∈ a :: M := fun w => by
    simp only [List.mem_cons, hRM]
  have hl : (a :: R).length = R.length + 1 := by simp
  have hp : (i, j) ∈ arcs (a :: R).length := by rw [hl, mem_arcs]; simp only; omega
  have e : sw (a :: R).length (dl (a :: R) (mergeDist lam d a b)) (i, j) =
      sw (R.length + 1) (dmerge lam (dl (a :: b :: R) d)) (i, j) := by
    rw [hl]
    exact sw_congr (fun p q hp hq => dl_mergeDist lam hN (fun u hu v hv => h₀.symm hu hv)
      (fun u hu => h₀.zero hu) hp hq) (by rw [← hl]; exact hp)
  have r := isRun_or_sdiff hN' hT hmem' (prop4_5_i_core hN h₀ h0 h1) h' hp (e ▸ hpos)
  have hs : side (a :: R) (i, j) = side R (i - 1, j - 1) := by
    rw [← side_cons_succ haR, Nat.sub_add_cancel hi, Nat.sub_add_cancel (by omega)]
  have ht : (a :: R).toFinset = (a :: M).toFinset := by
    ext w; simp only [List.mem_toFinset]; exact hmem' w
  rw [hs, ht] at r
  refine isRun_tail hT (fun ha => haR (mem_side.1 ha).1) (fun w hw => (hRM w).1 (mem_side.1 hw).1) ?_ r
  exact ⟨R[i - 1], (getElem_mem_side hR (by omega)).2 ⟨le_rfl, by omega⟩⟩

/-- The arcs `(i, j)` of `a, b, R` other than `i = 1`, `2 ≤ j ≤ n - 2`: their splits of positive weight are splits of
an expansion `E` of `M` in which `a, b` are neighbours. -/
private theorem easy_arcs {a b : X} {R M E : List X} (hN : (a :: b :: R).Nodup) {D : ℕ → ℕ → ℝ}
    (K : Kal (R.length + 2) D) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hU : ∀ i j, 1 ≤ i → i ≤ j → j ≤ R.length → 0 < sw (R.length + 1) (dmerge lam D) (i, j) →
      IsRun M (side R (i - 1, j - 1)))
    (hEM : ∀ S, IsRun M S → IsRun E S) (hEa : IsRun E {a}) (hEb : IsRun E {b}) (hEab : IsRun E {a, b})
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ R.length + 1) (hpos : 0 < sw (R.length + 2) D (i, j))
    (hnt : ¬(i = 1 ∧ 2 ≤ j ∧ j ≤ R.length)) :
    IsRun E (side (a :: b :: R) (i, j)) ∨ IsRun E ((a :: b :: R).toFinset \ side (a :: b :: R) (i, j)) := by
  obtain ⟨s11, c1, c2⟩ := side_two_cons_small hN
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := by omega
    exact Or.inl (s11 ▸ hEb)
  rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = R.length + 1 := by omega
    exact Or.inr (c1 ▸ hEa)
  by_cases h2 : i = 2 ∧ j = R.length + 1
  · obtain ⟨rfl, rfl⟩ := h2
    exact Or.inr (c2 ▸ hEab)
  left
  have hs : side (a :: b :: R) (i, j) = side R (i - 1 - 1, j - 1 - 1) := by
    rw [← side_two_cons_ge hN, show i - 1 - 1 + 2 = i by omega, show j - 1 - 1 + 2 = j by omega]
  rw [hs]
  refine hEM _ (hU (i - 1) (j - 1) (by omega) (by omega) (by omega) ?_)
  rcases Nat.lt_or_ge j (R.length + 1) with hjn | hjn
  · rcases Nat.lt_or_ge i 3 with hi3 | hi3
    · obtain rfl : i = 2 := by omega
      have e := sw_dmerge_one lam D (m := R.length) (j := j - 1) (by omega) (by omega)
      have s := sw_nonneg_of_kal K (p := (1, j)) (by rw [mem_arcs]; simp only; omega)
      rw [show j - 1 + 1 = j by omega] at e
      rw [show 2 - 1 = 1 from rfl, e]
      nlinarith
    · have e := sw_dmerge_ge lam D (m := R.length) (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] at e
      rw [e]; exact hpos
  · obtain rfl : j = R.length + 1 := by omega
    have e := sw_dmerge_last lam K (i := i - 1) (by omega) (by omega)
    have s := sw_nonneg_of_kal K (p := (1, i - 1)) (by rw [mem_arcs]; simp only; omega)
    rw [show i - 1 + 1 = i by omega] at e
    rw [show R.length + 1 - 1 = R.length by omega, e]
    nlinarith

/-- **The splits separating `a` and `b` nontrivially**: for `2 ≤ j ≤ n - 2` and `ω({x₂, …, x_{j+1}}) > 0`, the set
`A' = {x₃, …, x_{j+1}}` is a proper prefix or a proper suffix of `M`, since `A'` (merged weight
`λ ω({x₂, …, x_{j+1}}) + ω({x₃, …, x_{j+1}})`) and its complement `{x_{j+2}, …, xₙ}` in `M` (merged weight
`ω({x_{j+2}, …, xₙ}) + (1 - λ) ω({x₂, …, x_{j+1}})`) are both runs of `M`. -/
private theorem prefix_or_suffix_one {R M : List X} (hM : M.Nodup) (hRM : ∀ w, w ∈ R ↔ w ∈ M)
    {D : ℕ → ℕ → ℝ} (K : Kal (R.length + 2) D) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hU : ∀ i j, 1 ≤ i → i ≤ j → j ≤ R.length → 0 < sw (R.length + 1) (dmerge lam D) (i, j) →
      IsRun M (side R (i - 1, j - 1)))
    {j : ℕ} (hj2 : 2 ≤ j) (hjm : j ≤ R.length) (hpos : 0 < sw (R.length + 2) D (1, j)) :
    (∃ k, k + 1 < M.length ∧ side R (0, j - 2) = side M (0, k)) ∨
      (∃ k, 1 ≤ k ∧ k < M.length ∧ side R (0, j - 2) = side M (k, M.length - 1)) := by
  have e1 := sw_dmerge_one lam D (m := R.length) (j := j - 1) (by omega) (by omega)
  rw [show j - 1 + 1 = j by omega] at e1
  have s2 := sw_nonneg_of_kal K (p := (2, j)) (by rw [mem_arcs]; simp only; omega)
  have hA := hU 1 (j - 1) le_rfl (by omega) (by omega) (by rw [e1]; nlinarith)
  rw [show 1 - 1 = 0 from rfl, show j - 1 - 1 = j - 2 by omega] at hA
  have e2 := sw_dmerge_last lam K (i := j) hj2 hjm
  have s3 := sw_nonneg_of_kal K (p := (j + 1, R.length + 1)) (by rw [mem_arcs]; simp only; omega)
  have hB := hU j R.length (by omega) hjm le_rfl (by rw [e2]; nlinarith)
  refine prefix_or_suffix hM hA hB ?_ ?_
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_side] at hw1 hw2
    simp only at hw1 hw2
    omega
  · intro w hw
    have hwR := (hRM w).2 hw
    have := List.idxOf_lt_length_iff.2 hwR
    rw [mem_side, mem_side]
    simp only
    by_cases h : R.idxOf w ≤ j - 2
    · exact Or.inl ⟨hwR, Nat.zero_le _, h⟩
    · exact Or.inr ⟨hwR, by omega, by omega⟩

/-- **Proposition 4.5 (ii)** for the ordering `a, b, R` compatible with `d` and an ordering `a, M` compatible with the
merged distance: `a, b, M` or `b, a, M` is compatible with `d`. The expansion is `a, b, M` if one of the sets `A'` of
`prefix_or_suffix_one` (for a split of positive weight) holds the first node of `M`, that is, is a prefix of `M`, and
`b, a, M` otherwise; a prefix and a suffix of `M` among these nested proper subsets of `M` would make one of them all
of `M`. -/
private theorem prop4_5_ii_core {a b : X} {R M : List X} (hN : (a :: b :: R).Nodup) (hT : (a :: M).Nodup)
    (hbM : b ∉ M) (hRM : ∀ w, w ∈ R ↔ w ∈ M) {d : X → X → ℝ} (h₀ : LCompat (a :: b :: R) d) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (h' : LCompat (a :: M) (mergeDist lam d a b)) :
    LCompat (a :: b :: M) d ∨ LCompat (b :: a :: M) d := by
  have ha : a ∉ b :: R := (List.nodup_cons.1 hN).1
  have hab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self)
  have haM : a ∉ M := (List.nodup_cons.1 hT).1
  have hM : M.Nodup := (List.nodup_cons.1 hT).2
  have hE₁ : (a :: b :: M).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hab, haM⟩, hbM, hM⟩
  have hE₂ : (b :: a :: M).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨Ne.symm hab, hbM⟩, haM, hM⟩
  have hm₁ : ∀ w, w ∈ a :: b :: R ↔ w ∈ a :: b :: M := fun w => by simp only [List.mem_cons, hRM]
  have hm₂ : ∀ w, w ∈ a :: b :: R ↔ w ∈ b :: a :: M := fun w => by
    simp only [List.mem_cons, hRM]; tauto
  obtain ⟨D, hD⟩ : ∃ D, D = dl (a :: b :: R) d := ⟨_, rfl⟩
  have K : Kal (R.length + 2) D := by
    have := lcompat_iff_kal.1 h₀; rw [hD]; simpa using this
  have hU : ∀ i j, 1 ≤ i → i ≤ j → j ≤ R.length → 0 < sw (R.length + 1) (dmerge lam D) (i, j) →
      IsRun M (side R (i - 1, j - 1)) := fun i j hi hij hj hpos =>
    merged_runs hN hT hRM h₀ h0.le h1.le h' hi hij hj (hD ▸ hpos)
  have arc : ∀ p ∈ arcs (a :: b :: R).length, 0 < sw (a :: b :: R).length (dl (a :: b :: R) d) p →
      ∃ i j, p = (i, j) ∧ 1 ≤ i ∧ i ≤ j ∧ j ≤ R.length + 1 ∧ 0 < sw (R.length + 2) D (i, j) := by
    intro p hp hpos
    have hl : (a :: b :: R).length = R.length + 2 := by simp
    rw [hl, mem_arcs] at hp
    rw [hl, ← hD] at hpos
    exact ⟨p.1, p.2, rfl, hp.1, hp.2.1, by omega, hpos⟩
  obtain ⟨rM₁, ra₁, rb₁, rab₁⟩ := runs_two_cons hE₁
  obtain ⟨rM₂, rb₂, ra₂, rba₂⟩ := runs_two_cons hE₂
  have rab₂ : IsRun (b :: a :: M) {a, b} := by rw [Finset.pair_comm]; exact rba₂
  have side1 : ∀ j, 2 ≤ j → side (a :: b :: R) (1, j) = insert b (side R (0, j - 2)) := fun j hj => by
    rw [← side_two_cons_one hN, show j - 2 + 2 = j by omega]
  by_cases hch : ∃ j, 2 ≤ j ∧ j ≤ R.length ∧ 0 < sw (R.length + 2) D (1, j) ∧
      ∃ h : 0 < M.length, M[0] ∈ side R (0, j - 2)
  · -- `A'` is a prefix of `M` for one such split: the expansion `a, b, M`
    left
    refine lcompat_of_isRun' hN hE₁ hm₁ h₀ fun p hp hpos => ?_
    obtain ⟨i, j, rfl, hi, hij, hj, hpos⟩ := arc p hp hpos
    by_cases ht : i = 1 ∧ 2 ≤ j ∧ j ≤ R.length
    · obtain ⟨rfl, hj2, hjm⟩ := ht
      left
      rw [side1 j hj2]
      rcases prefix_or_suffix_one hM hRM K h0 h1 hU hj2 hjm hpos with ⟨k, hk, e⟩ | ⟨k, hk1, hk, e⟩
      · rw [e, ← side_two_cons_one hE₁]
        exact ⟨1, k + 2, by omega, by simp; omega, rfl⟩
      · exfalso
        obtain ⟨j₂, hj₂2, hj₂m, hpos₂, hM0, hc⟩ := hch
        have hcR : M[0] ∈ R := (hRM _).2 (List.getElem_mem _)
        have hlR : M[M.length - 1] ∈ R := (hRM _).2 (List.getElem_mem _)
        have h0A : M[0] ∉ side R (0, j - 2) := by
          rw [e, getElem_mem_side hM]; omega
        have hlA : M[M.length - 1] ∈ side R (0, j - 2) := by
          rw [e, getElem_mem_side hM]; omega
        rw [mem_side] at h0A hlA hc
        simp only [hcR, true_and, not_and, not_le] at h0A hlA hc
        rcases prefix_or_suffix_one hM hRM K h0 h1 hU hj₂2 hj₂m hpos₂ with ⟨k₂, hk₂, e₂⟩ |
          ⟨k₂, hk₂1, hk₂, e₂⟩
        · have : M[M.length - 1] ∈ side R (0, j₂ - 2) := by
            rw [mem_side]; exact ⟨hlR, Nat.zero_le _, by omega⟩
          rw [e₂, getElem_mem_side hM] at this
          omega
        · have : M[0] ∈ side R (0, j₂ - 2) := by
            rw [mem_side]; exact ⟨hcR, Nat.zero_le _, by omega⟩
          rw [e₂, getElem_mem_side hM] at this
          omega
    · exact easy_arcs hN K h0 h1 hU rM₁ ra₁ rb₁ rab₁ hi hij hj hpos ht
  · -- every such `A'` is a suffix of `M`: the expansion `b, a, M`
    right
    refine lcompat_of_isRun' hN hE₂ hm₂ h₀ fun p hp hpos => ?_
    obtain ⟨i, j, rfl, hi, hij, hj, hpos⟩ := arc p hp hpos
    by_cases ht : i = 1 ∧ 2 ≤ j ∧ j ≤ R.length
    · obtain ⟨rfl, hj2, hjm⟩ := ht
      right
      rw [side1 j hj2]
      rcases prefix_or_suffix_one hM hRM K h0 h1 hU hj2 hjm hpos with ⟨k, hk, e⟩ | ⟨k, hk1, hk, e⟩
      · exfalso
        refine hch ⟨j, hj2, hjm, hpos, by omega, ?_⟩
        rw [e, getElem_mem_side hM]
        omega
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [e, compl_suffix hN hRM, ← side_two_cons_one hE₂]
        exact ⟨1, k' + 2, by omega, by simp; omega, rfl⟩
    · exact easy_arcs hN K h0 h1 hU rM₂ ra₂ rb₂ rab₂ hi hij hj hpos ht

/-- **Proposition 4.5 (ii)**: "If `z₁, …, z_{n-1}` is an ordering of `M'` that is compatible with `d'` then at least one
of the orderings `x₁, x₂, z₂, …, z_{n-1}` or `x₂, x₁, z₂, …, z_{n-1}` of `M` is compatible with `d`", for an ordering
`Θ'` of the nodes of `Θ₀` but `b`, the node `y = a` standing anywhere in `Θ'`. The source's proof: "(ii) can be
proven [...] in a way analogous to our proof of Proposition [...] 4.4". A rotation of `Θ₀`, or of its reversal, is
`a, b, x₃, …, xₙ` (`normalize₂`), and the rotation of `Θ' = L, a, R` is `a, M` with `M = R, L`. For a split of
positive weight for `d` with the side `A = {x_{i+1}, …, x_{j+1}}` avoiding `a`:

* `A = {b}`, or `A` holds every node but `a`, or every node but `a, b`: `A` or its complement is a run of `a, b, M`
  and of `b, a, M`;
* `A ⊆ {x₃, …, xₙ}` otherwise: the merged split `A` has a positive weight (`sw_dmerge_ge`, `sw_dmerge_one`,
  `sw_dmerge_last`), so it is a run of `M` (`merged_runs`, through the uniqueness of the representation), and of both
  expansions;
* `A = {b} ∪ A'`, `A' = {x₃, …, x_{j+1}}`, `2 ≤ j ≤ n - 2`: `A'` is a proper prefix or a proper suffix of `M`
  (`prefix_or_suffix_one`), and `A` is a run of `a, b, M` in the first case, its complement a run of `b, a, M` in
  the second; the same expansion serves all these splits (`prop4_5_ii_core`).

The splits of positive weight for `d` are then splits of the expansion (`lcompat_of_isRun'`), and the rotation of
`a, b, M` or `b, a, M` back is `L, a, b, R` or `L, b, a, R`. -/
theorem prop4_5_ii {Θ₀ : List X} (hΘ₀ : Θ₀.Nodup) {a b : X} (hab : [a, b] <:+: Θ₀ ∨ [b, a] <:+: Θ₀)
    {d : X → X → ℝ} (h : LCompat Θ₀ d) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {Θ' : List X} (hΘ' : Θ'.Nodup)
    (hmem : ∀ w, w ∈ Θ' ↔ w ∈ Θ₀ ∧ w ≠ b) (h' : LCompat Θ' (mergeDist lam d a b)) :
    ∃ L R : List X, Θ' = L ++ a :: R ∧ (LCompat (L ++ a :: b :: R) d ∨ LCompat (L ++ b :: a :: R) d) := by
  obtain ⟨R₀, hN, hmN, hc, -⟩ := normalize₂ hΘ₀ hab
  have hd := hN
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd
  obtain ⟨⟨hab', haR⟩, hbR, -⟩ := hd
  have ha' : a ∈ Θ' := (hmem a).2 ⟨(hmN a).1 (by simp), hab'⟩
  obtain ⟨L, M, rfl⟩ := List.append_of_mem ha'
  have hrot : (L ++ a :: M).rotate L.length = a :: (M ++ L) := by
    rw [List.rotate_append_length_eq]; simp
  have hT : (a :: (M ++ L)).Nodup := by rw [← hrot]; exact List.nodup_rotate.2 hΘ'
  have hbT : b ∉ a :: (M ++ L) := by
    rw [← hrot, List.mem_rotate]; exact fun h => ((hmem b).1 h).2 rfl
  have hRM : ∀ w, w ∈ R₀ ↔ w ∈ M ++ L := by
    intro w
    have e1 : w ∈ M ++ L ↔ w ∈ L ++ a :: M ∧ w ≠ a := by
      constructor
      · intro hw
        refine ⟨by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto, fun e => ?_⟩
        subst e
        exact (List.nodup_cons.1 hT).1 hw
      · rintro ⟨hw, hwa⟩
        simp only [List.mem_append, List.mem_cons] at hw ⊢
        tauto
    rw [e1, hmem, ← hmN]
    simp only [List.mem_cons]
    constructor
    · intro hw
      exact ⟨⟨Or.inr (Or.inr hw), fun e => hbR (e ▸ hw)⟩, fun e => haR (e ▸ hw)⟩
    · rintro ⟨⟨h | h | h, hb⟩, ha⟩
      · exact absurd h ha
      · exact absurd h hb
      · exact h
  have h'' : LCompat (a :: (M ++ L)) (mergeDist lam d a b) := by rw [← hrot]; exact h'.rotate _
  refine ⟨L, M, rfl, ?_⟩
  have back : ∀ x y : X, (x :: y :: (M ++ L)).rotate (M.length + 2) = L ++ x :: y :: M := fun x y => by
    simp
  rcases prop4_5_ii_core hN hT (fun h => hbT (List.mem_cons_of_mem _ h)) hRM (hc d h) h0 h1 h'' with h₁ | h₂
  · left; rw [← back]; exact h₁.rotate _
  · right; rw [← back]; exact h₂.rotate _

end BMS
