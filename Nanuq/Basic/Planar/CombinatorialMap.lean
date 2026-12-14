module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Relation
public import Nanuq.Basic.Planar.CombinatorialMap.Orbits

/-!
# Combinatorial maps

An embedding of a graph in an orientable surface is described, up to homeomorphism, by its rotation system, the
anticlockwise order of the edges at each vertex, and its faces are traced by the face traversal procedure (Mohar,
Thomassen, *Graphs on Surfaces*, Chapter 3). The encoding here is the formalization's own: a combinatorial map on
darts (half-edges), a permutation `rot`, whose cycles are the vertices, and an involution `rev`, whose 2-cycles are
the edges. The faces are the cycles of `face = rot * rev`, the face traversal procedure: the boundary walk of a face
leaves `x` along its edge and turns, at the other end, to the next dart in the rotation. Loops and parallel edges are
allowed, so that edges can be deleted and contracted freely.

The points fixed by `rev` are not darts, and `rot` fixes them: deleting or contracting edges makes their darts such
points, and the map keeps its type `D`.

## Main definitions

* `Equiv.Perm.firstReturn f s`: the permutation that `f` induces on `s`; `Equiv.Perm.between f x y`: the points
  strictly between `x` and `y` on a cycle of `f`.
* `CombinatorialMap`, its `darts`, `face`, `dual`; `SameVertex`, `SameFace`, `Linked`; the `vertices`, `edges`,
  `faces` and `components` as sets of darts.
* `eulerChar`, `V - E + F`; `eulerGenus`, `2C - (V - E + F)` with `C` components; `IsPlanar`: `V - E + F = 2C`, that
  is genus `0` on each component.
* `IsBridge x`: the ends of the edge of `x` are not linked without it.
* `delete T`, `contract T`: deletion and contraction of the edges with a dart in `T`. Deletion makes `rot` skip the
  removed darts; contraction, the dual operation, makes `face` skip them.
* `insertEdge`, `splitVertex`: inserting an edge in two corners, and splitting a vertex at two corners with a new edge;
  the inverses of deletion and of contraction (`delete_insertEdge`, `contract_splitVertex`).
* `comap`: the map pulled back along an injection whose range contains the darts.

## Main results

* `eulerChar_le`, `eulerGenus_nonneg`: the genus is nonnegative.
* `IsBridge.sameFace`, `isBridge_iff_sameFace`: both darts of a bridge lie on one face; in a planar map, conversely, an
  edge whose darts lie on one face is a bridge.
* `eulerGenus_delete_le`, `eulerGenus_contract_le`, `isPlanar_delete`, `isPlanar_contract`: deletion and contraction
  do not increase the genus, and keep a map planar; `eulerGenus_delete_of_not_sameFace`,
  `eulerGenus_delete_of_isBridge`, `eulerGenus_contract_of_not_sameVertex`: the cases of one edge that keep it.
* `delete_delete`, `contract_contract`, `contract_delete_comm`: deletions and contractions compose.
* `sameVertex_delete_iff`, `sameFace_delete_iff`, `sameFace_delete_of_sameFace_iff`, `sameFace_delete_of_digon`: a
  deletion keeps the vertices; deleting an edge whose darts lie on two faces merges them; deleting an edge whose darts
  lie on one face splits it; removing a digon merges it into the face beyond.
* `sameFace_contract_iff`, `setOf_sameFace_contract`, `sameVertex_contract_iff`: a contraction keeps the faces, less the
  removed darts; contracting an edge that is not a loop merges its two ends and keeps the other vertices.
* `sameFace_insertEdge_iff`, `eulerGenus_insertEdge`, `sameVertex_splitVertex_iff`, `sameFace_splitVertex_iff`,
  `eulerGenus_splitVertex`: inserting an edge in two corners of a face splits it and keeps the genus; splitting a vertex
  keeps the faces and the genus.
* `sameFace_comap_iff`, `isPlanar_comap_iff`: pulling back keeps faces and planarity.

## Implementation notes

The first-return map to `s` has the cycles of `f`, cut down to `s` (`Equiv.Perm.sameCycle_firstReturn_iff`), and first
returns compose (`Equiv.Perm.firstReturn_firstReturn`). After the deletion of the edge of `x`, the face permutation is
`face * swap x (rev x)` with `x` and `rev x` cut out; the transposition merges the faces of `x` and `rev x`, or splits
their common face (`Equiv.Perm.sameCycle_mul_swap_iff_of_not_sameCycle`,
`Equiv.Perm.sameCycle_mul_swap_iff_of_sameCycle`). Counting the vertices, faces and components at the deleted edge
shows that deleting one edge keeps the genus, or lowers it by two for an edge whose darts lie on one face and that is
not a bridge. The genus is nonnegative by induction on the darts, contracting the edges that are not loops (deletions
in the dual) and then deleting loops. Deletion undoes an insertion, and splitting a vertex is inserting an edge in the
dual. The counting tools are in `Nanuq.Basic.Planar.CombinatorialMap.Orbits`.
-/

@[expose] public noncomputable section

namespace Equiv.Perm

variable {α : Type*} [Finite α]

/-- A permutation of a finite type brings each point of `s` back to `s` after a positive number of steps. -/
theorem exists_pos_pow_apply_mem (f : Perm α) {s : Set α} {x : α} (hx : x ∈ s) : ∃ k, 0 < k ∧ (f ^ k) x ∈ s :=
  ⟨orderOf f, (isOfFinOrder_of_finite f).orderOf_pos, by rw [pow_orderOf_eq_one]; exact hx⟩

open scoped Classical in
/-- The return time of `x` to `s` under `f`: the least `k > 0` with `f ^ k x ∈ s`, and `0` if there is none. -/
def returnTime (f : Perm α) (s : Set α) (x : α) : ℕ :=
  if h : ∃ k, 0 < k ∧ (f ^ k) x ∈ s then Nat.find h else 0

theorem returnTime_spec (f : Perm α) {s : Set α} {x : α} (hx : x ∈ s) :
    0 < returnTime f s x ∧ (f ^ returnTime f s x) x ∈ s ∧
      ∀ k, 0 < k → k < returnTime f s x → (f ^ k) x ∉ s := by
  classical
  have h := exists_pos_pow_apply_mem f hx
  simp only [returnTime, h, ↓reduceDIte]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun k hk hlt hmem => Nat.find_min h hlt ⟨hk, hmem⟩⟩

open scoped Classical in
theorem firstReturn_bijective (f : Perm α) (s : Set α) :
    Function.Bijective fun x => if x ∈ s then (f ^ returnTime f s x) x else x := by
  rw [← Finite.injective_iff_bijective]
  have key : ∀ x ∈ s, ∀ y ∈ s, returnTime f s x ≤ returnTime f s y →
      (f ^ returnTime f s x) x = (f ^ returnTime f s y) y → x = y := by
    intro x hx y hy hle heq
    obtain ⟨hx0, -, -⟩ := returnTime_spec f hx
    obtain ⟨-, -, hymin⟩ := returnTime_spec f hy
    have hback : (f ^ (returnTime f s y - returnTime f s x)) y = x := by
      apply (f ^ returnTime f s x).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
      exact heq.symm
    rcases Nat.eq_zero_or_pos (returnTime f s y - returnTime f s x) with h0 | hpos
    · rw [h0, pow_zero, Perm.one_apply] at hback
      exact hback.symm
    · exact absurd (by rw [hback]; exact hx) (hymin _ hpos (by omega))
  intro x y hxy
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp only [hx, hy, ↓reduceIte] at hxy
  · rcases le_total (returnTime f s x) (returnTime f s y) with h | h
    · exact key x hx y hy h hxy
    · exact (key y hy x hx h hxy.symm).symm
  · exact absurd (hxy ▸ (returnTime_spec f hx).2.1) hy
  · exact absurd (hxy.symm ▸ (returnTime_spec f hy).2.1) hx
  · exact hxy

open scoped Classical in
/-- The first-return map of `f` to `s`, the permutation that `f` induces on `s`: a point `x` of `s` goes to the first
of `f x, f² x, …` that lies in `s`, and the points outside `s` stay. -/
def firstReturn (f : Perm α) (s : Set α) : Perm α :=
  Equiv.ofBijective _ (firstReturn_bijective f s)

open scoped Classical in
theorem firstReturn_apply_of_notMem (f : Perm α) {s : Set α} {x : α} (hx : x ∉ s) : f.firstReturn s x = x := by
  simp [firstReturn, hx]

open scoped Classical in
theorem firstReturn_apply_of_mem (f : Perm α) {s : Set α} {x : α} (hx : x ∈ s) (hfx : f x ∈ s) :
    f.firstReturn s x = f x := by
  have h1 : returnTime f s x = 1 := by
    obtain ⟨h0, -, hmin⟩ := returnTime_spec f hx
    by_contra hne
    exact hmin 1 Nat.one_pos (by omega) (by simpa using hfx)
  simp [firstReturn, hx, h1]

open scoped Classical in
/-- The points strictly between `x` and `y` on the cycle of `f` through `x`: `f x, f² x, …`, up to and without the
first return to `y`; empty when `y` is not on that cycle. -/
def between (f : Perm α) (x y : α) : Set α :=
  {z | ∃ i, 0 < i ∧ i < returnTime f {y} x ∧ (f ^ i) x = z}

open scoped Classical in
/-- The first-return map at a point of `s`: the iterate of `f` at the return time. -/
theorem firstReturn_apply (f : Perm α) {s : Set α} {x : α} (hx : x ∈ s) :
    f.firstReturn s x = (f ^ returnTime f s x) x := by
  simp [firstReturn, hx]

omit [Finite α] in
/-- The return time is the least positive `k` with `f ^ k x ∈ s`, when there is one. -/
theorem returnTime_spec_of_exists (f : Perm α) {s : Set α} {x : α} (h : ∃ k, 0 < k ∧ (f ^ k) x ∈ s) :
    0 < returnTime f s x ∧ (f ^ returnTime f s x) x ∈ s ∧
      ∀ k, 0 < k → k < returnTime f s x → (f ^ k) x ∉ s := by
  classical
  simp only [returnTime, h, ↓reduceDIte]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun k hk hlt hmem => Nat.find_min h hlt ⟨hk, hmem⟩⟩

omit [Finite α] in
/-- The return time is the least positive `k` with `f ^ k x ∈ s`. -/
theorem returnTime_eq (f : Perm α) {s : Set α} {x : α} {k : ℕ} (hk : 0 < k) (hks : (f ^ k) x ∈ s)
    (hmin : ∀ i, 0 < i → i < k → (f ^ i) x ∉ s) : returnTime f s x = k := by
  obtain ⟨h0, hmem, hmin'⟩ := returnTime_spec_of_exists f ⟨k, hk, hks⟩
  rcases lt_trichotomy (returnTime f s x) k with h | h | h
  · exact absurd hmem (hmin _ h0 h)
  · exact h
  · exact absurd hks (hmin' _ hk h)

/-- The first-return map sends `x` to `f ^ k x` for the least `k > 0` with `f ^ k x ∈ s`. -/
theorem firstReturn_eq_pow (f : Perm α) {s : Set α} {x : α} (hx : x ∈ s) {k : ℕ} (hk : 0 < k)
    (hks : (f ^ k) x ∈ s) (hmin : ∀ i, 0 < i → i < k → (f ^ i) x ∉ s) :
    f.firstReturn s x = (f ^ k) x := by
  rw [firstReturn_apply f hx, returnTime_eq f hk hks hmin]

/-- The first-return map keeps `s`. -/
theorem firstReturn_mem (f : Perm α) {s : Set α} {x : α} (hx : x ∈ s) : f.firstReturn s x ∈ s := by
  rw [firstReturn_apply f hx]
  exact (returnTime_spec f hx).2.1

/-- The first-return map keeps `s` and its complement. -/
theorem firstReturn_mem_iff (f : Perm α) {s : Set α} {x : α} : f.firstReturn s x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · exact iff_of_true (firstReturn_mem f hx) hx
  · rw [firstReturn_apply_of_notMem f hx]

/-- The iterates of the first-return map keep `s`. -/
theorem pow_firstReturn_apply_mem (f : Perm α) {s : Set α} {x : α} (hx : x ∈ s) (j : ℕ) :
    ((f.firstReturn s) ^ j) x ∈ s := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [pow_succ', mul_apply]; exact firstReturn_mem f ih

/-- The iterates of the first-return map are iterates of `f`, and the visits of `f` to `s` before one of them are
earlier iterates. -/
theorem exists_pow_firstReturn (f : Perm α) {s : Set α} {x : α} (hx : x ∈ s) (j : ℕ) :
    ∃ m, ((f.firstReturn s) ^ j) x = (f ^ m) x ∧ (j = 0 ↔ m = 0) ∧
      ∀ i, 0 < i → i < m → (f ^ i) x ∈ s →
        ∃ j', 0 < j' ∧ j' < j ∧ ((f.firstReturn s) ^ j') x = (f ^ i) x := by
  induction j with
  | zero => exact ⟨0, rfl, by simp, fun i hi hlt => by omega⟩
  | succ j ih =>
    obtain ⟨m, hm, hm0, hvis⟩ := ih
    have hmem : (f ^ m) x ∈ s := by rw [← hm]; exact pow_firstReturn_apply_mem f hx j
    obtain ⟨r0, -, rmin⟩ := returnTime_spec f hmem
    refine ⟨returnTime f s ((f ^ m) x) + m, ?_, by omega, ?_⟩
    · rw [pow_succ', mul_apply, hm, firstReturn_apply f hmem, ← mul_apply, ← pow_add]
    · intro i hi hlt his
      rcases lt_trichotomy i m with h | h | h
      · obtain ⟨j', hj'0, hj'lt, hj'⟩ := hvis i hi h his
        exact ⟨j', hj'0, by omega, hj'⟩
      · subst h
        exact ⟨j, by omega, by omega, hm⟩
      · exfalso
        have := rmin (i - m) (by omega) (by omega)
        rw [← mul_apply, ← pow_add, Nat.sub_add_cancel h.le] at this
        exact this his

/-- The first-return map to `s` has the cycles of `f`, cut down to `s`. -/
theorem sameCycle_firstReturn_iff (f : Perm α) {s : Set α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    (f.firstReturn s).SameCycle x y ↔ f.SameCycle x y := by
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
    obtain ⟨m, hm, -⟩ := exists_pow_firstReturn f hx j
    rw [hm]
    exact sameCycle_pow_right.2 (.refl f x)
  · intro h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    suffices H : ∀ m, ∀ z ∈ s, (f ^ m) z ∈ s → (f.firstReturn s).SameCycle z ((f ^ m) z) from H m x hx hy
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro z hz hmz
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact SameCycle.refl _ _
      obtain ⟨r0, rmem, rmin⟩ := returnTime_spec f hz
      have hle : returnTime f s z ≤ m := by
        by_contra hlt
        exact rmin m hm (by omega) hmz
      have e : (f ^ (m - returnTime f s z)) ((f ^ returnTime f s z) z) = (f ^ m) z := by
        rw [← mul_apply, ← pow_add, Nat.sub_add_cancel hle]
      have h1 := ih (m - returnTime f s z) (by omega) _ rmem (by rw [e]; exact hmz)
      rw [e, ← firstReturn_apply f hz] at h1
      exact (sameCycle_apply_right.2 (SameCycle.refl _ _)).trans h1

/-- A point outside `s` is alone on its cycle of the first-return map. -/
theorem sameCycle_firstReturn_of_notMem (f : Perm α) {s : Set α} {x : α} (hx : x ∉ s) (y : α) :
    (f.firstReturn s).SameCycle x y ↔ x = y :=
  ⟨fun h => h.eq_of_left (firstReturn_apply_of_notMem f hx), fun h => h ▸ SameCycle.refl _ _⟩

/-- First returns compose: returning to `t` along the returns to `s` is returning to `s ∩ t`. -/
theorem firstReturn_firstReturn (f : Perm α) (s t : Set α) :
    (f.firstReturn s).firstReturn t = f.firstReturn (s ∩ t) := by
  ext x
  by_cases hxs : x ∈ s
  · by_cases hxt : x ∈ t
    · obtain ⟨J0, hJt, hJmin⟩ := returnTime_spec (f.firstReturn s) hxt
      obtain ⟨m, hm, hm0, hvis⟩ := exists_pow_firstReturn f hxs (returnTime (f.firstReturn s) t x)
      rw [firstReturn_apply _ hxt, hm]
      symm
      refine firstReturn_eq_pow f (s := s ∩ t) (k := m) ⟨hxs, hxt⟩ (Nat.pos_of_ne_zero fun h => by omega) ?_ ?_
      · rw [← hm]
        exact ⟨pow_firstReturn_apply_mem f hxs _, hJt⟩
      · intro i hi hlt hst
        obtain ⟨his, hit⟩ := hst
        obtain ⟨j', hj'0, hj'lt, hj'⟩ := hvis i hi hlt his
        exact hJmin j' hj'0 hj'lt (by rw [hj']; exact hit)
    · rw [firstReturn_apply_of_notMem _ hxt, firstReturn_apply_of_notMem _ (show x ∉ s ∩ t from fun h => hxt h.2)]
  · have hg : f.firstReturn s x = x := firstReturn_apply_of_notMem _ hxs
    rw [firstReturn_apply_of_notMem f (fun h => hxs h.1 : x ∉ s ∩ t)]
    by_cases hxt : x ∈ t
    · rw [firstReturn_apply_of_mem _ hxt (by rw [hg]; exact hxt), hg]
    · rw [firstReturn_apply_of_notMem _ hxt]

/-- A permutation that fixes the points outside `s` is its own first-return map to `s`. -/
theorem firstReturn_eq_self (f : Perm α) {s : Set α} (h : ∀ x, x ∉ s → f x = x) : f.firstReturn s = f := by
  ext x
  by_cases hx : x ∈ s
  · have hfx : f x ∈ s := by
      by_contra hfx
      exact hfx (by rw [f.injective (h _ hfx)]; exact hx)
    rw [firstReturn_apply_of_mem f hx hfx]
  · rw [firstReturn_apply_of_notMem f hx, h x hx]

/-- Composing on the right with a permutation of `s` that fixes the other points commutes with the first return to
`s`. -/
theorem firstReturn_mul (f g : Perm α) {s : Set α} (hgs : ∀ x ∈ s, g x ∈ s) (hg : ∀ x, x ∉ s → g x = x) :
    (f * g).firstReturn s = f.firstReturn s * g := by
  ext x
  by_cases hx : x ∈ s
  · have hgx := hgs x hx
    obtain ⟨r0, rmem, rmin⟩ := returnTime_spec f hgx
    have key : ∀ k, 0 < k → k ≤ returnTime f s (g x) → ((f * g) ^ k) x = (f ^ k) (g x) := by
      intro k hk hkr
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk'
        · simp [mul_apply]
        · rw [pow_succ', mul_apply, ih hk' (by omega), mul_apply, hg _ (rmin k hk' (by omega)),
            pow_succ' f, mul_apply]
    rw [mul_apply (f.firstReturn s), firstReturn_apply f hgx, ← key _ r0 le_rfl]
    refine firstReturn_eq_pow (f * g) hx r0 (by rw [key _ r0 le_rfl]; exact rmem) ?_
    intro i hi hlt
    rw [key i hi hlt.le]
    exact rmin i hi hlt
  · rw [firstReturn_apply_of_notMem _ hx, mul_apply, hg x hx, firstReturn_apply_of_notMem _ hx]

open scoped Classical in
/-- Inserting a fixed point `p` after `q` and returning to the other points gives back `f`. -/
theorem firstReturn_mul_swap_compl (f : Perm α) {p : α} (hp : f p = p) (q : α) :
    (f * swap q p).firstReturn {p}ᶜ = f := by
  by_cases hqp : q = p
  · subst hqp
    rw [show f * swap q q = f by ext; simp]
    exact firstReturn_eq_self f fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hx
      rw [hx, hp]
  ext x
  by_cases hxp : x = p
  · subst hxp
    rw [firstReturn_apply_of_notMem _ (by simp), hp]
  have hfx : f x ≠ p := fun h => hxp (f.injective (h.trans hp.symm))
  have hfq : f q ≠ p := fun h => hqp (f.injective (h.trans hp.symm))
  by_cases hxq : x = q
  · subst hxq
    rw [firstReturn_eq_pow _ (by simpa using hxp) (k := 2) (by norm_num)]
    · simp [pow_two, mul_apply, hp]
    · simp [pow_two, mul_apply, hp, hfq]
    · intro i hi hlt
      obtain rfl : i = 1 := by omega
      simp [mul_apply, hp]
  · rw [firstReturn_apply_of_mem _ (by simpa using hxp)
      (by simp [mul_apply, swap_apply_of_ne_of_ne hxq hxp, hfx]), mul_apply,
      swap_apply_of_ne_of_ne hxq hxp]

section Split

variable {σ : Perm α} {p q : α}

private theorem returnTime_singleton_spec (h : σ.SameCycle q p) :
    0 < returnTime σ {p} q ∧ (σ ^ returnTime σ {p} q) q = p ∧
      (∀ i, 0 < i → i < returnTime σ {p} q → (σ ^ i) q ≠ p) ∧
      (∀ i, 0 < i → i < returnTime σ {p} q → (σ ^ i) q ≠ q) := by
  obtain ⟨k, hk, -, hkp⟩ := h.exists_pow_eq''
  obtain ⟨h0, hmem, hmin⟩ := returnTime_spec_of_exists σ (s := {p}) ⟨k, hk, hkp⟩
  refine ⟨h0, hmem, fun i hi hlt => hmin i hi hlt, fun i hi hlt heq => ?_⟩
  have e : (σ ^ (returnTime σ {p} q - i)) ((σ ^ i) q) = (σ ^ returnTime σ {p} q) q := by
    rw [← mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [heq] at e
  exact hmin (returnTime σ {p} q - i) (by omega) (by omega) (by rw [e]; exact hmem)

omit [Finite α] in
/-- A positive return time is the least positive `k` with `f ^ k x ∈ s`. -/
theorem returnTime_spec_of_pos (f : Perm α) {s : Set α} {x : α} (h : 0 < returnTime f s x) :
    (f ^ returnTime f s x) x ∈ s ∧ ∀ k, 0 < k → k < returnTime f s x → (f ^ k) x ∉ s := by
  classical
  have hex : ∃ k, 0 < k ∧ (f ^ k) x ∈ s := by
    by_contra hn
    simp [returnTime, hn] at h
  exact (returnTime_spec_of_exists f hex).2

omit [Finite α] in
/-- The points of `between q p` are on the cycle of `q`, and are neither `p` nor `q`. -/
theorem mem_between {u : α} (hu : u ∈ σ.between q p) : σ.SameCycle q u ∧ u ≠ p ∧ u ≠ q := by
  obtain ⟨i, hi, hlt, rfl⟩ := hu
  obtain ⟨hret, hmin⟩ := returnTime_spec_of_pos σ (s := {p}) (x := q) (by omega)
  refine ⟨sameCycle_pow_right.2 (.refl σ q), fun h => hmin i hi hlt h, fun h => ?_⟩
  apply hmin (returnTime σ {p} q - i) (by omega) (by omega)
  have e : (σ ^ (returnTime σ {p} q - i)) ((σ ^ i) q) = (σ ^ returnTime σ {p} q) q := by
    rw [← mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [h] at e
  rw [Set.mem_singleton_iff, e]
  exact hret

omit [Finite α] in
/-- When `p = σ ^ K q` with `K > 0`, the points strictly between `q` and `p` are the iterates `σ ^ i q` with
`0 < i < K`. -/
theorem exists_lt_of_mem_between {K : ℕ} (hK : 0 < K) (hKp : (σ ^ K) q = p) {u : α} (hu : u ∈ σ.between q p) :
    ∃ i, 0 < i ∧ i < K ∧ (σ ^ i) q = u := by
  obtain ⟨i, hi, hlt, rfl⟩ := hu
  obtain ⟨-, -, hmin⟩ := returnTime_spec_of_exists σ (s := {p}) ⟨K, hK, hKp⟩
  refine ⟨i, hi, ?_, rfl⟩
  by_contra h
  exact hmin K hK (by omega) hKp

omit [Finite α] in
/-- When `p = σ ^ K q` with `K > 0`, the point `σ q` lies strictly between `q` and `p` unless it is `p`. -/
theorem apply_mem_between {K : ℕ} (hK : 0 < K) (hKp : (σ ^ K) q = p) (hne : σ q ≠ p) : σ q ∈ σ.between q p := by
  obtain ⟨h0, hmem, -⟩ := returnTime_spec_of_exists σ (s := {p}) ⟨K, hK, hKp⟩
  refine ⟨1, one_pos, ?_, by rw [pow_one]⟩
  by_contra h
  have h1 : returnTime σ {p} q = 1 := by omega
  rw [h1, pow_one] at hmem
  exact hne hmem

omit [Finite α] in
/-- The point after a point strictly between `q` and `p` lies strictly between them unless it is `p`. -/
theorem apply_mem_between_of_mem {u : α} (hu : u ∈ σ.between q p) (hne : σ u ≠ p) : σ u ∈ σ.between q p := by
  obtain ⟨i, hi, hlt, rfl⟩ := hu
  obtain ⟨hmem, -⟩ := returnTime_spec_of_pos σ (s := {p}) (x := q) (by omega)
  refine ⟨i + 1, by omega, ?_, by rw [pow_succ', mul_apply]⟩
  by_contra h
  have e : i + 1 = returnTime σ {p} q := by omega
  apply hne
  rw [← mul_apply, ← pow_succ', e]
  exact hmem

omit [Finite α] in
/-- No point lies both strictly between `p` and `q` and strictly between `q` and `p`. -/
theorem notMem_between_of_mem_between (hne : p ≠ q) {u : α} (hu : u ∈ σ.between p q) : u ∉ σ.between q p := by
  rintro ⟨k, hk, hkb, hku⟩
  obtain ⟨i, hi, hia, hiu⟩ := hu
  obtain ⟨ha, hamin⟩ := returnTime_spec_of_pos σ (s := {q}) (x := p) (by omega)
  obtain ⟨hb, hbmin⟩ := returnTime_spec_of_pos σ (s := {p}) (x := q) (by omega)
  set a := returnTime σ {q} p
  set b := returnTime σ {p} q
  have ha' : (σ ^ a) p = q := ha
  have hb' : (σ ^ b) q = p := hb
  -- `u = σ^k q = σ^(k + a) p = σ^i p`
  have e : (σ ^ (k + a)) p = (σ ^ i) p := by
    rw [pow_add, mul_apply, ha', hku, hiu]
  rcases lt_or_ge i k with hik | hik
  · apply hbmin (k - i) (by omega) (by omega)
    show (σ ^ (k - i)) q = p
    have e2 : (σ ^ i) ((σ ^ (k - i + a)) p) = (σ ^ i) p := by
      rw [← mul_apply, ← pow_add, show i + (k - i + a) = k + a by omega, e]
    have e3 := (σ ^ i).injective e2
    rw [pow_add, mul_apply, ha'] at e3
    exact e3
  · have e2 : (σ ^ k) ((σ ^ a) p) = (σ ^ k) ((σ ^ (i - k)) p) := by
      rw [← mul_apply, ← pow_add, ← mul_apply, ← pow_add, show k + (i - k) = i by omega, add_comm k a, ← e,
        add_comm]
    have e3 := (σ ^ k).injective e2
    rw [ha'] at e3
    rcases Nat.eq_zero_or_pos (i - k) with h0 | hpos
    · rw [h0, pow_zero, one_apply] at e3
      exact hne e3.symm
    · exact hamin (i - k) hpos (by omega) (by rw [← e3]; rfl)

/-- No point lies strictly between `q` and `p` iff `p` follows `q`. -/
theorem between_eq_empty_iff (h : σ.SameCycle q p) : σ.between q p = ∅ ↔ σ q = p := by
  obtain ⟨h0, hk, -, -⟩ := returnTime_singleton_spec h
  constructor
  · intro he
    by_contra hqp
    have h1 : 1 < returnTime σ {p} q := by
      by_contra h1
      have h1' : returnTime σ {p} q = 1 := by omega
      rw [h1', pow_one] at hk
      exact hqp hk
    have : σ q ∈ σ.between q p := ⟨1, one_pos, h1, by rw [pow_one]⟩
    rw [he] at this
    exact this
  · intro hqp
    have h1 : returnTime σ {p} q = 1 :=
      returnTime_eq σ one_pos (by rw [pow_one]; exact hqp) fun i hi hlt => by omega
    ext u
    simp only [between, h1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, hi, hlt, -⟩
    omega

/-- `between q (σ p)` is `between q p` and `p`. -/
theorem mem_between_apply_iff (hne : p ≠ q) (h : σ.SameCycle q p) (u : α) :
    u ∈ σ.between q (σ p) ↔ u = p ∨ u ∈ σ.between q p := by
  obtain ⟨h0, hk, hminp, -⟩ := returnTime_singleton_spec h
  have hR : returnTime σ {σ p} q = returnTime σ {p} q + 1 := by
    refine returnTime_eq σ (by omega) ?_ ?_
    · show (σ ^ (returnTime σ {p} q + 1)) q = σ p
      rw [pow_succ', mul_apply, hk]
    · intro i hi hlt heq
      have h2 : (σ ^ (i - 1)) q = p := by
        apply σ.injective
        rw [← mul_apply, ← pow_succ', Nat.sub_add_cancel hi]
        exact heq
      rcases Nat.eq_zero_or_pos (i - 1) with h1 | h1
      · rw [h1, pow_zero, one_apply] at h2
        exact hne h2.symm
      · exact hminp _ h1 (by omega) h2
  simp only [between, Set.mem_ofPred_eq, hR]
  constructor
  · rintro ⟨i, hi, hlt, rfl⟩
    rcases Nat.lt_or_ge i (returnTime σ {p} q) with h' | h'
    · exact Or.inr ⟨i, hi, h', rfl⟩
    · left
      rw [show i = returnTime σ {p} q by omega, hk]
  · rintro (rfl | ⟨i, hi, hlt, rfl⟩)
    · exact ⟨_, h0, by omega, hk⟩
    · exact ⟨i, hi, by omega, rfl⟩

open scoped Classical in
/-- In `σ * swap p q`, the iterates of `p` follow those of `q` under `σ` until `p` comes back. -/
theorem pow_mul_swap_apply_left (h : σ.SameCycle q p) {i : ℕ} (hi : 0 < i)
    (hik : i ≤ returnTime σ {p} q) : ((σ * swap p q) ^ i) p = (σ ^ i) q := by
  obtain ⟨-, -, hminp, hminq⟩ := returnTime_singleton_spec h
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simp [mul_apply]
    · rw [pow_succ', mul_apply, ih hi' (by omega), mul_apply,
        swap_apply_of_ne_of_ne (hminp i hi' (by omega)) (hminq i hi' (by omega)), pow_succ' σ, mul_apply]

open scoped Classical in
/-- In `σ * swap p q`, with `p ≠ q` on one cycle of `σ`, the cycle of `p` is `p` and the points strictly between `q`
and `p`. -/
theorem sameCycle_mul_swap_left_iff (hne : p ≠ q) (h : σ.SameCycle p q) (u : α) :
    (σ * swap p q).SameCycle p u ↔ u = p ∨ u ∈ σ.between q p := by
  have h' : σ.SameCycle q p := h.symm
  obtain ⟨h0, hk, -, -⟩ := returnTime_singleton_spec h'
  have hper : ((σ * swap p q) ^ returnTime σ {p} q) p = p := by
    rw [pow_mul_swap_apply_left h' h0 le_rfl]
    exact hk
  constructor
  · intro hu
    obtain ⟨n, rfl⟩ := hu.exists_nat_pow_eq
    rw [show ((σ * swap p q) ^ n) p = ((σ * swap p q) ^ (n % returnTime σ {p} q)) p from
      ((show Function.IsPeriodicPt (σ * swap p q) (returnTime σ {p} q) p from hper).iterate_mod_apply n).symm]
    rcases Nat.eq_zero_or_pos (n % returnTime σ {p} q) with h0' | hpos
    · left
      rw [h0', pow_zero, one_apply]
    · right
      have hlt := Nat.mod_lt n h0
      exact ⟨_, hpos, hlt, (pow_mul_swap_apply_left h' hpos hlt.le).symm⟩
  · rintro (rfl | ⟨i, hi, hlt, rfl⟩)
    · exact SameCycle.refl _ _
    · rw [← pow_mul_swap_apply_left h' hi hlt.le]
      exact sameCycle_pow_right.2 (.refl _ _)

open scoped Classical in
/-- In `σ * swap p q`, with `p ≠ q` on one cycle of `σ`, the points `p` and `q` are on different cycles. -/
theorem not_sameCycle_mul_swap (hne : p ≠ q) (h : σ.SameCycle p q) : ¬ (σ * swap p q).SameCycle p q := by
  rw [sameCycle_mul_swap_left_iff hne h]
  rintro (h' | h')
  · exact hne h'.symm
  · exact (mem_between h').2.2 rfl

open scoped Classical in
/-- In `σ * swap p q`, with `p ≠ q` on one cycle of `σ`, each point of that cycle follows `p` or `q`. -/
theorem sameCycle_mul_swap_or {w : α} (hw : σ.SameCycle p w) :
    (σ * swap p q).SameCycle p w ∨ (σ * swap p q).SameCycle q w := by
  obtain ⟨n, rfl⟩ := hw.exists_nat_pow_eq
  clear hw
  induction n with
  | zero => exact Or.inl (SameCycle.refl _ _)
  | succ n ih =>
    have e : (σ ^ (n + 1)) p = σ ((σ ^ n) p) := by rw [pow_succ', mul_apply]
    rw [e]
    by_cases hp : (σ ^ n) p = p
    · right
      rw [hp, show σ p = (σ * swap p q) q by simp [mul_apply]]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    by_cases hq' : (σ ^ n) p = q
    · left
      rw [hq', show σ q = (σ * swap p q) p by simp [mul_apply]]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    rw [show σ ((σ ^ n) p) = (σ * swap p q) ((σ ^ n) p) by rw [mul_apply, swap_apply_of_ne_of_ne hp hq']]
    exact ih.imp sameCycle_apply_right.2 sameCycle_apply_right.2

open scoped Classical in
/-- Multiplying `σ` on the right by the transposition of two distinct points of one cycle splits this cycle in two:
`p` with the points strictly between `q` and `p`, and `q` with those strictly between `p` and `q`. -/
theorem sameCycle_mul_swap_iff_of_sameCycle (hne : p ≠ q) (h : σ.SameCycle p q) (u v : α) :
    (σ * swap p q).SameCycle u v ↔ (σ.SameCycle u v ∧ ¬ σ.SameCycle p u) ∨
      ((u = p ∨ u ∈ σ.between q p) ∧ (v = p ∨ v ∈ σ.between q p)) ∨
      ((u = q ∨ u ∈ σ.between p q) ∧ (v = q ∨ v ∈ σ.between p q)) := by
  have hq : ∀ w, (σ * swap p q).SameCycle q w ↔ w = q ∨ w ∈ σ.between p q := by
    intro w
    rw [swap_comm]
    exact sameCycle_mul_swap_left_iff hne.symm h.symm w
  rw [← sameCycle_mul_swap_left_iff hne h u, ← sameCycle_mul_swap_left_iff hne h v, ← hq u, ← hq v]
  have hout : ∀ w, ¬ σ.SameCycle p w → ∀ z, ((σ * swap p q).SameCycle w z ↔ σ.SameCycle w z) := by
    intro w hw z
    refine sameCycle_iff_of_eqOn (fun y hy => ?_) z
    have hyp : y ≠ p := by rintro rfl; exact hw hy.symm
    have hyq : y ≠ q := by rintro rfl; exact hw (h.trans hy.symm)
    rw [mul_apply, swap_apply_of_ne_of_ne hyp hyq]
  have hsplit : ∀ w, σ.SameCycle p w →
      (σ * swap p q).SameCycle p w ∨ (σ * swap p q).SameCycle q w := fun w hw => sameCycle_mul_swap_or hw
  constructor
  · intro huv
    by_cases hpu : σ.SameCycle p u
    · rcases hsplit u hpu with hu | hu
      · exact Or.inr (Or.inl ⟨hu, hu.trans huv⟩)
      · exact Or.inr (Or.inr ⟨hu, hu.trans huv⟩)
    · exact Or.inl ⟨(hout u hpu v).1 huv, hpu⟩
  · rintro (⟨huv, hpu⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact (hout u hpu v).2 huv
    · exact hu.symm.trans hv
    · exact hu.symm.trans hv

open scoped Classical in
/-- Inserting a fixed point `q` after `p` keeps the cycles of the other points. -/
theorem sameCycle_mul_swap_iff_of_apply_eq (hq : σ q = q) (hpq : p ≠ q) {u v : α} (hu : u ≠ q) (hv : v ≠ q) :
    (σ * swap p q).SameCycle u v ↔ σ.SameCycle u v := by
  have hnq : ¬ σ.SameCycle p q := fun h => hpq (h.eq_of_right hq)
  have hu' : ¬ σ.SameCycle u q := fun h => hu (h.eq_of_right hq)
  have hv' : ¬ σ.SameCycle v q := fun h => hv (h.eq_of_right hq)
  rw [sameCycle_mul_swap_iff_of_not_sameCycle hnq]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · exact (h1.resolve_right hu').trans (h2.resolve_right hv').symm
  · exact Or.inl

end Split

end Equiv.Perm

/-- A combinatorial map: a permutation `rot` of the darts, whose cycles are the vertices (the darts at a vertex, in
anticlockwise order), and an involution `rev`, whose 2-cycles are the edges (the two darts of an edge). The points
fixed by `rev` are not darts, and `rot` fixes them. This encoding of a rotation system as a pair of permutations, with
the non-darts among the points, is the formalization's own; Mohar and Thomassen, *Graphs on Surfaces*, Chapter 3,
give the rotation systems and the face traversal procedure (`face`). -/
structure CombinatorialMap (D : Type*) where
  /-- The next dart anticlockwise at the same vertex. -/
  rot : Equiv.Perm D
  /-- The other dart of the same edge. -/
  rev : Equiv.Perm D
  rev_rev : ∀ x, rev (rev x) = x
  rot_eq_self : ∀ x, rev x = x → rot x = x

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-- The darts: the points moved by `rev`. -/
def darts : Set D := {x | M.rev x ≠ x}

/-- The face permutation `x ↦ rot (rev x)`: the dart after `x` on the boundary walk of its face. -/
def face : Equiv.Perm D := M.rot * M.rev

/-- The dual map: its vertices are the faces of `M`, and its faces the vertices of `M`. -/
def dual : CombinatorialMap D where
  rot := M.face
  rev := M.rev
  rev_rev := M.rev_rev
  rot_eq_self x h := by simp [face, h, M.rot_eq_self x h]

/-- `x` and `y` are darts at the same vertex. -/
def SameVertex (x y : D) : Prop := M.rot.SameCycle x y

/-- `x` and `y` are darts on the same face. -/
def SameFace (x y : D) : Prop := M.face.SameCycle x y

/-- `x` and `y` are darts in the same component. -/
def Linked (x y : D) : Prop := Relation.EqvGen (fun a b => b = M.rot a ∨ b = M.rev a) x y

/-- The vertices, as the sets of their darts. -/
def vertices : Set (Set D) := {O | ∃ x ∈ M.darts, {y | M.SameVertex x y} = O}

/-- The edges, as the sets of their two darts. -/
def edges : Set (Set D) := {O | ∃ x ∈ M.darts, {x, M.rev x} = O}

/-- The faces, as the sets of their darts. -/
def faces : Set (Set D) := {O | ∃ x ∈ M.darts, {y | M.SameFace x y} = O}

/-- The components, as the sets of their darts. -/
def components : Set (Set D) := {O | ∃ x ∈ M.darts, {y | M.Linked x y} = O}

/-- The Euler characteristic `V - E + F`. -/
def eulerChar : ℤ := M.vertices.ncard - M.edges.ncard + M.faces.ncard

/-- The map is planar: `V - E + F = 2C`, where `C` is the number of components; that is, each component has genus
`0`. -/
def IsPlanar : Prop := M.eulerChar = 2 * M.components.ncard

/-- The edge of the dart `x` is a bridge: its ends are not linked by turning around vertices and running along other
edges. -/
def IsBridge (x : D) : Prop :=
  ¬ Relation.ReflTransGen (fun a b => b = M.rot a ∨ (b = M.rev a ∧ a ≠ x ∧ a ≠ M.rev x)) x (M.rev x)

/-- The darts that remain when the edges with a dart in `T` are deleted or contracted. -/
def keep (T : Set D) : Set D := {x | x ∉ T ∧ M.rev x ∉ T}

theorem rev_mem_keep_iff {T : Set D} {x : D} : M.rev x ∈ M.keep T ↔ x ∈ M.keep T := by
  show (M.rev x ∉ T ∧ M.rev (M.rev x) ∉ T) ↔ (x ∉ T ∧ M.rev x ∉ T)
  rw [M.rev_rev]
  exact and_comm

/-- The rotation maps darts to darts. -/
theorem rot_mem_darts_iff {x : D} : M.rot x ∈ M.darts ↔ x ∈ M.darts := by
  by_cases hx : M.rev x = x
  · rw [M.rot_eq_self x hx]
  · refine iff_of_true (fun h => hx ?_) hx
    have h1 := M.rot_eq_self _ h
    have h2 : M.rot x = x := M.rot.injective h1
    rw [h2] at h
    exact h

/-- The Euler genus `2C - (V - E + F)`: twice the sum of the genera of the components. -/
def eulerGenus : ℤ := 2 * M.components.ncard - M.eulerChar

open scoped Classical in
/-- The map pulled back along an injection `f : D' → D` whose range contains the darts. -/
def comap {D' : Type*} (f : D' → D) (hf : Function.Injective f) (h : M.darts ⊆ Set.range f) :
    CombinatorialMap D' where
  rot := (Equiv.ofInjective f hf).symm.permCongr (M.rot.subtypePerm fun x => by
    constructor
    · intro hx
      by_cases hd : x ∈ M.darts
      · exact h hd
      · have : M.rev x = x := not_not.1 hd
        rwa [M.rot_eq_self x this] at hx
    · intro hx
      by_cases hd : x ∈ M.darts
      · exact h (M.rot_mem_darts_iff.2 hd)
      · rwa [M.rot_eq_self x (not_not.1 hd)])
  rev := (Equiv.ofInjective f hf).symm.permCongr (M.rev.subtypePerm fun x => by
    constructor
    · intro hx
      by_cases hd : x ∈ M.darts
      · exact h hd
      · rwa [not_not.1 hd] at hx
    · intro hx
      by_cases hd : x ∈ M.darts
      · refine h ?_
        show M.rev (M.rev x) ≠ M.rev x
        rw [M.rev_rev]
        exact fun h' => hd (h'.symm)
      · rwa [not_not.1 hd])
  rev_rev x := by
    simp [Equiv.permCongr_apply, M.rev_rev]
  rot_eq_self x hx := by
    have h1 : M.rev (f x) = f x := by
      have := congrArg f hx
      simpa [Equiv.permCongr_apply, Equiv.apply_ofInjective_symm] using this
    apply hf
    simpa [Equiv.permCongr_apply, Equiv.apply_ofInjective_symm] using M.rot_eq_self _ h1

open scoped Classical in
theorem swap_mul_rev_involutive {a b : D} (ha : M.rev a = a) (hb : M.rev b = b) (x : D) :
    (Equiv.swap a b * M.rev) ((Equiv.swap a b * M.rev) x) = x := by
  simp only [Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    simp [ha, hb]
  by_cases hxb : x = b
  · subst hxb
    simp [ha, hb]
  have h1 : M.rev x ≠ a := fun h' => hxa (by rw [← M.rev_rev x, h', ha])
  have h2 : M.rev x ≠ b := fun h' => hxb (by rw [← M.rev_rev x, h', hb])
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, M.rev_rev, Equiv.swap_apply_of_ne_of_ne hxa hxb]

open scoped Classical in
theorem eq_of_swap_mul_rev_eq {a b x : D} (ha : M.rev a = a) (hb : M.rev b = b) (hab : a ≠ b)
    (h : (Equiv.swap a b * M.rev) x = x) : x ≠ a ∧ x ≠ b ∧ M.rev x = x := by
  simp only [Equiv.Perm.mul_apply] at h
  have hxa : x ≠ a := by
    rintro rfl
    rw [ha, Equiv.swap_apply_left] at h
    exact hab h.symm
  have hxb : x ≠ b := by
    rintro rfl
    rw [hb, Equiv.swap_apply_right] at h
    exact hab h
  have h1 : M.rev x ≠ a := fun h' => hxa (by rw [← M.rev_rev x, h', ha])
  have h2 : M.rev x ≠ b := fun h' => hxb (by rw [← M.rev_rev x, h', hb])
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at h
  exact ⟨hxa, hxb, h⟩

open scoped Classical in
/-- Inserting an edge with the new darts `a` and `b`, two points that are not darts: `a` goes into the corner after
`y` at its vertex, and `b` into the corner after `z`. With `y = a`, `a` is alone at a new vertex, and so is `b` with
`z = b`. Deleting the new edge gives back `M` (`delete_insertEdge`). -/
def insertEdge (a b y z : D) (ha : M.rev a = a) (hb : M.rev b = b) (hab : a ≠ b) (hy : y ∈ M.darts ∨ y = a)
    (hz : z ∈ M.darts ∨ z = b) : CombinatorialMap D where
  rot := M.rot * Equiv.swap y a * Equiv.swap z b
  rev := Equiv.swap a b * M.rev
  rev_rev := M.swap_mul_rev_involutive ha hb
  rot_eq_self x h := by
    obtain ⟨hxa, hxb, hrx⟩ := M.eq_of_swap_mul_rev_eq ha hb hab h
    have hxy : x ≠ y := by
      rintro rfl
      rcases hy with hy | hy
      exacts [hy hrx, hxa hy]
    have hxz : x ≠ z := by
      rintro rfl
      rcases hz with hz | hz
      exacts [hz hrx, hxb hz]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxz hxb, Equiv.swap_apply_of_ne_of_ne hxy hxa,
      M.rot_eq_self x hrx]

open scoped Classical in
/-- Splitting the vertex of `y` and `z` at the corners after `y` and after `z`, with a new edge of darts `a` and `b`,
two points that are not darts: the darts from `rot y` to `z` go to one new vertex, with `a` after `z`, and those from
`rot z` to `y` to the other, with `b` after `y`. Contracting the new edge gives back `M` (`contract_splitVertex`).
The Circular Network Algorithm of Dress and Huson (their Algorithm 3) splits each inner vertex of a path along the outer
face in this way, then joins the new vertices by edges inserted in the new faces (`insertEdge`). -/
def splitVertex (a b y z : D) (ha : M.rev a = a) (hb : M.rev b = b) (hab : a ≠ b) (hy : y ∈ M.darts)
    (hz : z ∈ M.darts) : CombinatorialMap D where
  rot := M.rot * Equiv.swap y z * Equiv.swap z a * Equiv.swap y b
  rev := Equiv.swap a b * M.rev
  rev_rev := M.swap_mul_rev_involutive ha hb
  rot_eq_self x h := by
    obtain ⟨hxa, hxb, hrx⟩ := M.eq_of_swap_mul_rev_eq ha hb hab h
    have hxy : x ≠ y := by
      rintro rfl
      exact hy hrx
    have hxz : x ≠ z := by
      rintro rfl
      exact hz hrx
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxb, Equiv.swap_apply_of_ne_of_ne hxz hxa,
      Equiv.swap_apply_of_ne_of_ne hxy hxz, M.rot_eq_self x hrx]

variable [Finite D]

open scoped Classical in
theorem firstReturn_rev_apply (T : Set D) (x : D) :
    M.rev.firstReturn (M.keep T) x = if x ∈ M.keep T then M.rev x else x := by
  split_ifs with hx
  · exact Equiv.Perm.firstReturn_apply_of_mem _ hx (M.rev_mem_keep_iff.2 hx)
  · exact Equiv.Perm.firstReturn_apply_of_notMem _ hx

open scoped Classical in
theorem firstReturn_rev_involutive (T : Set D) (x : D) :
    M.rev.firstReturn (M.keep T) (M.rev.firstReturn (M.keep T) x) = x := by
  by_cases hx : x ∈ M.keep T
  · simp [M.firstReturn_rev_apply, hx, M.rev_mem_keep_iff.2 hx, M.rev_rev]
  · simp [M.firstReturn_rev_apply, hx]

open scoped Classical in
/-- Deletion of the edges with a dart in `T`: the rotation skips their darts. -/
def delete (T : Set D) : CombinatorialMap D where
  rot := M.rot.firstReturn (M.keep T)
  rev := M.rev.firstReturn (M.keep T)
  rev_rev := M.firstReturn_rev_involutive T
  rot_eq_self x h := by
    rw [M.firstReturn_rev_apply] at h
    split_ifs at h with hx
    · have hrot := M.rot_eq_self x h
      rw [Equiv.Perm.firstReturn_apply_of_mem _ hx (by rw [hrot]; exact hx), hrot]
    · exact Equiv.Perm.firstReturn_apply_of_notMem _ hx

open scoped Classical in
/-- Contraction of the edges with a dart in `T`: the face permutation skips their darts. It is the dual of the
deletion in the dual map (`contract_eq_dual_delete_dual`); for a single edge that is not a loop, it merges its two
ends into one vertex, whose rotation runs around one end and then around the other. -/
def contract (T : Set D) : CombinatorialMap D where
  rot := M.face.firstReturn (M.keep T) * M.rev.firstReturn (M.keep T)
  rev := M.rev.firstReturn (M.keep T)
  rev_rev := M.firstReturn_rev_involutive T
  rot_eq_self x h := by
    rw [Equiv.Perm.mul_apply, h]
    rw [M.firstReturn_rev_apply] at h
    split_ifs at h with hx
    · have hface : M.face x = x := by simp [face, h, M.rot_eq_self x h]
      rw [Equiv.Perm.firstReturn_apply_of_mem _ hx (by rw [hface]; exact hx), hface]
    · exact Equiv.Perm.firstReturn_apply_of_notMem _ hx

variable {M}

/-! ### Darts, duality and components -/

omit [Finite D] in
private theorem ext' {N : CombinatorialMap D} (hrot : M.rot = N.rot) (hrev : M.rev = N.rev) : M = N := by
  cases M
  cases N
  cases hrot
  cases hrev
  rfl

omit [Finite D] in
private theorem rev_mem_darts_iff {x : D} : M.rev x ∈ M.darts ↔ x ∈ M.darts := by
  show M.rev (M.rev x) ≠ M.rev x ↔ M.rev x ≠ x
  rw [M.rev_rev]
  exact ne_comm

omit [Finite D] in
private theorem face_mem_darts_iff {x : D} : M.face x ∈ M.darts ↔ x ∈ M.darts := by
  show M.rot (M.rev x) ∈ M.darts ↔ _
  rw [M.rot_mem_darts_iff, rev_mem_darts_iff]

omit [Finite D] in
private theorem rev_mul_rev : M.rev * M.rev = 1 := by
  ext x
  simp [M.rev_rev]

omit [Finite D] in
private theorem face_mul_rev : M.face * M.rev = M.rot := by
  rw [face, mul_assoc, rev_mul_rev, mul_one]

omit [Finite D] in
private theorem face_dual : M.dual.face = M.rot := face_mul_rev

omit [Finite D] in
private theorem dual_dual : M.dual.dual = M := ext' face_dual rfl

omit [Finite D] in
private theorem sameFace_dual {x y : D} : M.dual.SameFace x y ↔ M.SameVertex x y := by
  unfold SameFace SameVertex
  rw [face_dual]

omit [Finite D] in
private theorem pow_mem_darts_iff {σ : Equiv.Perm D} (hσ : ∀ x, σ x ∈ M.darts ↔ x ∈ M.darts) (n : ℕ) (x : D) :
    (σ ^ n) x ∈ M.darts ↔ x ∈ M.darts := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]

private theorem mem_darts_of_sameCycle {σ : Equiv.Perm D} (hσ : ∀ x, σ x ∈ M.darts ↔ x ∈ M.darts) {x y : D}
    (h : σ.SameCycle x y) : x ∈ M.darts ↔ y ∈ M.darts := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact (pow_mem_darts_iff hσ n x).symm

private theorem mem_darts_of_sameVertex {x y : D} (h : M.SameVertex x y) : x ∈ M.darts ↔ y ∈ M.darts :=
  mem_darts_of_sameCycle (fun _ => M.rot_mem_darts_iff) h

private theorem mem_darts_of_sameFace {x y : D} (h : M.SameFace x y) : x ∈ M.darts ↔ y ∈ M.darts :=
  mem_darts_of_sameCycle (fun _ => face_mem_darts_iff) h

omit [Finite D] in
private theorem linked_equivalence : Equivalence M.Linked := Relation.EqvGen.equivalence _

omit [Finite D] in
private theorem reflTransGen_rot_pow (n : ℕ) (x : D) :
    Relation.ReflTransGen (fun a b => b = M.rot a ∨ b = M.rev a) x ((M.rot ^ n) x) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail (Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))

private theorem reflTransGen_of_sameVertex {x y : D} (h : M.SameVertex x y) :
    Relation.ReflTransGen (fun a b => b = M.rot a ∨ b = M.rev a) x y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact reflTransGen_rot_pow n x

/-- In a finite map, two darts are linked iff a walk of turns and crossings leads from one to the other. -/
private theorem linked_iff {x y : D} :
    M.Linked x y ↔ Relation.ReflTransGen (fun a b => b = M.rot a ∨ b = M.rev a) x y := by
  have hback : ∀ a b, (b = M.rot a ∨ b = M.rev a) →
      Relation.ReflTransGen (fun a b => b = M.rot a ∨ b = M.rev a) b a := by
    rintro a b (rfl | rfl)
    · exact reflTransGen_of_sameVertex (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)).symm
    · exact Relation.ReflTransGen.single (Or.inr (M.rev_rev a).symm)
  have hrev : ∀ a b, Relation.ReflTransGen (fun a b => b = M.rot a ∨ b = M.rev a) a b →
      Relation.ReflTransGen (fun a b => b = M.rot a ∨ b = M.rev a) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (hback _ _ hbc).trans ih
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Relation.ReflTransGen.single hab
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih => exact hrev _ _ ih
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)

private theorem linked_of_sameVertex {x y : D} (h : M.SameVertex x y) : M.Linked x y :=
  linked_iff.2 (reflTransGen_of_sameVertex h)

omit [Finite D] in
private theorem linked_rev (x : D) : M.Linked x (M.rev x) := Relation.EqvGen.rel _ _ (Or.inr rfl)

omit [Finite D] in
private theorem linked_rot (x : D) : M.Linked x (M.rot x) := Relation.EqvGen.rel _ _ (Or.inl rfl)

private theorem mem_darts_of_linked {x y : D} (h : M.Linked x y) : x ∈ M.darts ↔ y ∈ M.darts := by
  rw [linked_iff] at h
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rw [ih]
    rcases hbc with rfl | rfl
    · exact M.rot_mem_darts_iff.symm
    · exact rev_mem_darts_iff.symm

omit [Finite D] in
private theorem linked_dual {x y : D} : M.dual.Linked x y ↔ M.Linked x y := by
  have h1 : ∀ a b, (b = M.dual.rot a ∨ b = M.dual.rev a) → M.Linked a b := by
    rintro a b (rfl | rfl)
    · exact linked_equivalence.trans (linked_rev (M := M) a) (linked_rot (M := M) (M.rev a))
    · exact linked_rev a
  have h2 : ∀ a b, (b = M.rot a ∨ b = M.rev a) → M.dual.Linked a b := by
    rintro a b (rfl | rfl)
    · have e : M.rot a = M.dual.rot (M.dual.rev a) := by
        show M.rot a = M.rot (M.rev (M.rev a))
        rw [M.rev_rev]
      rw [e]
      exact linked_equivalence.trans (linked_rev (M := M.dual) a) (linked_rot (M := M.dual) _)
    · exact linked_rev (M := M.dual) a
  constructor
  · intro h
    induction h with
    | rel a b hab => exact h1 a b hab
    | refl a => exact linked_equivalence.refl a
    | symm a b _ ih => exact linked_equivalence.symm ih
    | trans a b c _ _ ih1 ih2 => exact linked_equivalence.trans ih1 ih2
  · intro h
    induction h with
    | rel a b hab => exact h2 a b hab
    | refl a => exact linked_equivalence.refl a
    | symm a b _ ih => exact linked_equivalence.symm ih
    | trans a b c _ _ ih1 ih2 => exact linked_equivalence.trans ih1 ih2

omit [Finite D] in
private theorem faces_dual : M.dual.faces = M.vertices := by
  show {O | ∃ x ∈ M.darts, {y | M.dual.SameFace x y} = O} = {O | ∃ x ∈ M.darts, {y | M.SameVertex x y} = O}
  simp only [sameFace_dual]

omit [Finite D] in
private theorem components_dual : M.dual.components = M.components := by
  show {O | ∃ x ∈ M.darts, {y | M.dual.Linked x y} = O} = {O | ∃ x ∈ M.darts, {y | M.Linked x y} = O}
  simp only [linked_dual]

omit [Finite D] in
private theorem vertices_dual : M.dual.vertices = M.faces := rfl

omit [Finite D] in
private theorem edges_dual : M.dual.edges = M.edges := rfl

omit [Finite D] in
private theorem eulerChar_dual : M.dual.eulerChar = M.eulerChar := by
  unfold eulerChar
  rw [faces_dual, vertices_dual, edges_dual]
  omega

omit [Finite D] in
private theorem eulerGenus_dual : M.dual.eulerGenus = M.eulerGenus := by
  unfold eulerGenus
  rw [eulerChar_dual, components_dual]

/-! ### Deletion and contraction as first returns -/

omit [Finite D] in
private theorem mem_keep_iff {T : Set D} {x : D} : x ∈ M.keep T ↔ x ∉ T ∧ M.rev x ∉ T := Iff.rfl

open scoped Classical in
private theorem rev_delete_apply (T : Set D) (x : D) :
    (M.delete T).rev x = if x ∈ M.keep T then M.rev x else x := M.firstReturn_rev_apply T x

private theorem rev_firstReturn_mem (T : Set D) :
    ∀ x ∈ M.keep T, M.rev.firstReturn (M.keep T) x ∈ M.keep T :=
  fun _ hx => Equiv.Perm.firstReturn_mem _ hx

private theorem rev_firstReturn_notMem (T : Set D) :
    ∀ x, x ∉ M.keep T → M.rev.firstReturn (M.keep T) x = x :=
  fun _ hx => Equiv.Perm.firstReturn_apply_of_notMem _ hx

open scoped Classical in
/-- After a deletion, the face permutation turns at each vertex past the removed darts. -/
private theorem face_delete (T : Set D) :
    (M.delete T).face = (M.rot * M.rev.firstReturn (M.keep T)).firstReturn (M.keep T) := by
  rw [Equiv.Perm.firstReturn_mul _ _ (rev_firstReturn_mem T) (rev_firstReturn_notMem T)]
  rfl

open scoped Classical in
private theorem face_contract (T : Set D) : (M.contract T).face = M.face.firstReturn (M.keep T) := by
  ext x
  show M.face.firstReturn (M.keep T) (M.rev.firstReturn (M.keep T) (M.rev.firstReturn (M.keep T) x)) = _
  rw [M.firstReturn_rev_involutive]

open scoped Classical in
/-- After a contraction, the rotation crosses the removed edges. -/
private theorem rot_contract (T : Set D) :
    (M.contract T).rot = (M.face * M.rev.firstReturn (M.keep T)).firstReturn (M.keep T) := by
  rw [Equiv.Perm.firstReturn_mul _ _ (rev_firstReturn_mem T) (rev_firstReturn_notMem T)]
  rfl

private theorem keep_inter_keep_delete (T T' : Set D) :
    M.keep T ∩ (M.delete T).keep T' = M.keep (T ∪ T') := by
  ext x
  rw [Set.mem_inter_iff, mem_keep_iff, mem_keep_iff, mem_keep_iff, rev_delete_apply]
  simp only [Set.mem_union, not_or]
  by_cases hx : x ∈ M.keep T
  · simp only [hx, ↓reduceIte]
    rw [mem_keep_iff] at hx
    tauto
  · simp only [hx, ↓reduceIte]
    rw [mem_keep_iff] at hx
    tauto

omit [Finite D] in
private theorem keep_union (T T' : Set D) : M.keep (T ∪ T') = M.keep T ∩ M.keep T' := by
  ext x
  simp only [Set.mem_inter_iff, mem_keep_iff, Set.mem_union, not_or]
  tauto

private theorem darts_delete' (T : Set D) : (M.delete T).darts = M.darts ∩ M.keep T := by
  classical
  ext x
  show (M.delete T).rev x ≠ x ↔ M.rev x ≠ x ∧ x ∈ M.keep T
  rw [rev_delete_apply]
  by_cases hx : x ∈ M.keep T <;> simp [hx]

open scoped Classical in
private theorem sameVertex_delete_iff' (T : Set D) {x y : D} (hx : x ∈ M.keep T) (hy : y ∈ M.keep T) :
    (M.delete T).SameVertex x y ↔ M.SameVertex x y :=
  Equiv.Perm.sameCycle_firstReturn_iff _ hx hy

open scoped Classical in
private theorem delete_delete' (T T' : Set D) : (M.delete T).delete T' = M.delete (T ∪ T') := by
  apply ext'
  · show (M.rot.firstReturn (M.keep T)).firstReturn ((M.delete T).keep T') = M.rot.firstReturn (M.keep (T ∪ T'))
    rw [Equiv.Perm.firstReturn_firstReturn, keep_inter_keep_delete]
  · show (M.rev.firstReturn (M.keep T)).firstReturn ((M.delete T).keep T') = M.rev.firstReturn (M.keep (T ∪ T'))
    rw [Equiv.Perm.firstReturn_firstReturn, keep_inter_keep_delete]

omit [Finite D] in
private theorem sameVertex_rot (u : D) : M.SameVertex u (M.rot u) :=
  Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)

omit [Finite D] in
private theorem sameFace_face (u : D) : M.SameFace u (M.face u) :=
  Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)

omit [Finite D] in
private theorem sameVertex_of_rot_eq {u v : D} (h : M.rot u = v) : M.SameVertex u v := by
  subst h
  exact sameVertex_rot u

omit [Finite D] in
private theorem sameFace_of_face_eq {u v : D} (h : M.face u = v) : M.SameFace u v := by
  subst h
  exact sameFace_face u

open scoped Classical in
theorem contract_eq_dual_delete_dual (T : Set D) : M.contract T = (M.dual.delete T).dual := by
  rfl

omit [Finite D] in
theorem isPlanar_dual_iff : M.dual.IsPlanar ↔ M.IsPlanar := by
  unfold IsPlanar
  rw [eulerChar_dual, components_dual]

/-! ### Deleting one edge -/

section DeleteOne

variable {x : D}

omit [Finite D] in
private theorem sameVertex_equivalence (N : CombinatorialMap D) : Equivalence N.SameVertex :=
  Equiv.Perm.SameCycle.equivalence N.rot

omit [Finite D] in
private theorem sameFace_equivalence (N : CombinatorialMap D) : Equivalence N.SameFace :=
  Equiv.Perm.SameCycle.equivalence N.face

omit [Finite D] in
private theorem mem_keep_singleton {u : D} : u ∈ M.keep {x} ↔ u ≠ x ∧ u ≠ M.rev x := by
  rw [mem_keep_iff, Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 (by rw [h, M.rev_rev])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 (by rw [← h, M.rev_rev])⟩

omit [Finite D] in
private theorem keep_rev_singleton : M.keep {M.rev x} = M.keep {x} := by
  ext u
  rw [mem_keep_singleton, mem_keep_singleton, M.rev_rev]
  exact and_comm

open scoped Classical in
/-- After deleting the edge of `x`, the face permutation is `face * swap x (rev x)` with `x` and `rev x` cut out. -/
private theorem face_delete_singleton :
    (M.delete {x}).face = (M.face * Equiv.swap x (M.rev x)).firstReturn (M.keep {x}) := by
  rw [face_delete]
  congr 1
  rw [face, mul_assoc]
  congr 1
  ext u
  simp only [Equiv.Perm.mul_apply, M.firstReturn_rev_apply, mem_keep_singleton]
  by_cases h1 : u = x
  · subst h1
    simp [M.rev_rev]
  by_cases h2 : u = M.rev x
  · subst h2
    simp
  · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

open scoped Classical in
private theorem sameFace_delete_singleton_iff {u v : D} (hu : u ∈ M.keep {x}) (hv : v ∈ M.keep {x}) :
    (M.delete {x}).SameFace u v ↔ (M.face * Equiv.swap x (M.rev x)).SameCycle u v := by
  unfold SameFace
  rw [face_delete_singleton]
  exact Equiv.Perm.sameCycle_firstReturn_iff _ hu hv

private theorem sameFace_delete_singleton_of_notMem {u : D} (hu : u ∉ M.keep {x}) (v : D) :
    (M.delete {x}).SameFace u v ↔ u = v := by
  unfold SameFace
  rw [face_delete_singleton]
  exact Equiv.Perm.sameCycle_firstReturn_of_notMem _ hu v

open scoped Classical in
private theorem sameVertex_rot_delete (T : Set D) (b : D) : M.SameVertex b ((M.delete T).rot b) := by
  show M.rot.SameCycle b (M.rot.firstReturn (M.keep T) b)
  by_cases hb : b ∈ M.keep T
  · rw [Equiv.Perm.firstReturn_apply _ hb]
    exact Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)
  · rw [Equiv.Perm.firstReturn_apply_of_notMem _ hb]

private theorem linked_of_linked_delete {T : Set D} {u v : D} (h : (M.delete T).Linked u v) : M.Linked u v := by
  classical
  rw [linked_iff] at h
  induction h with
  | refl => exact linked_equivalence.refl _
  | tail _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact linked_equivalence.trans ih (linked_of_sameVertex (sameVertex_rot_delete T _))
    · refine linked_equivalence.trans ih ?_
      rw [rev_delete_apply]
      split_ifs
      · exact linked_rev _
      · exact linked_equivalence.refl _

open scoped Classical in
/-- A step between remaining darts is a step after the deletion. -/
private theorem linked_delete_of_step {T : Set D} {a c : D} (ha : a ∈ M.keep T) (hc : c ∈ M.keep T)
    (h : c = M.rot a ∨ c = M.rev a) : (M.delete T).Linked a c := by
  rcases h with rfl | rfl
  · have e : (M.delete T).rot a = M.rot a := Equiv.Perm.firstReturn_apply_of_mem _ ha hc
    rw [← e]
    exact linked_rot (M := M.delete T) a
  · have e : (M.delete T).rev a = M.rev a := by simp [rev_delete_apply, ha]
    rw [← e]
    exact linked_rev (M := M.delete T) a

/-- A component that avoids the deleted darts stays. -/
private theorem setOf_linked_delete {T : Set D} {u : D} (hu : ∀ w, M.Linked u w → w ∈ M.keep T) :
    {w | (M.delete T).Linked u w} = {w | M.Linked u w} := by
  ext w
  simp only [Set.mem_ofPred_eq]
  refine ⟨linked_of_linked_delete, fun h => ?_⟩
  rw [linked_iff] at h
  induction h with
  | refl => exact linked_equivalence.refl _
  | tail hab hbc ih =>
    exact linked_equivalence.trans ih
      (linked_delete_of_step (hu _ (linked_iff.2 hab)) (hu _ (linked_iff.2 (hab.tail hbc))) hbc)

/-- The steps of a walk that does not cross the edge of `x`. -/
private def AvoidStep (M : CombinatorialMap D) (x a b : D) : Prop :=
  b = M.rot a ∨ (b = M.rev a ∧ a ≠ x ∧ a ≠ M.rev x)

omit [Finite D] in
private theorem isBridge_iff_avoid : M.IsBridge x ↔ ¬ Relation.ReflTransGen (M.AvoidStep x) x (M.rev x) :=
  Iff.rfl

private theorem avoid_of_sameVertex {u v : D} (h : M.SameVertex u v) :
    Relation.ReflTransGen (M.AvoidStep x) u v := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    exact (ih (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _))).tail
      (Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))

/-- A loop is not a bridge. -/
private theorem not_isBridge_of_sameVertex (h : M.SameVertex x (M.rev x)) : ¬ M.IsBridge x :=
  fun hb => hb (avoid_of_sameVertex h)

omit [Finite D] in
/-- An edge with an end of degree one is a bridge. -/
private theorem isBridge_of_rot_eq (hx : x ∈ M.darts) (h : M.rot x = x ∨ M.rot (M.rev x) = M.rev x) :
    M.IsBridge x := by
  rw [isBridge_iff_avoid]
  intro hp
  rcases h with h | h
  · have key : ∀ w, Relation.ReflTransGen (M.AvoidStep x) x w → w = x := by
      intro w hw
      induction hw with
      | refl => rfl
      | tail _ hbc ih =>
        subst ih
        rcases hbc with rfl | ⟨-, h1, -⟩
        · exact h
        · exact absurd rfl h1
    exact hx (key _ hp)
  · have key : ∀ w, Relation.ReflTransGen (M.AvoidStep x) x w → w ≠ M.rev x := by
      intro w hw
      induction hw with
      | refl => exact fun h' => hx h'.symm
      | tail _ hbc ih =>
        rcases hbc with rfl | ⟨rfl, h1, -⟩
        · intro h'
          rw [← h] at h'
          exact ih (M.rot.injective h')
        · intro h'
          exact h1 (M.rev.injective h')
    exact key _ hp rfl

/-- Both darts of a bridge lie on one face: otherwise the face of `rev x` leads from `rot x` back to `rev x` without
crossing the edge of `x`. -/
private theorem sameFace_of_isBridge (h : M.IsBridge x) : M.SameFace x (M.rev x) := by
  by_contra hf
  rw [isBridge_iff_avoid] at h
  apply h
  set n := Function.minimalPeriod M.face (M.rev x)
  have hn0 : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts (M.face.injective.mem_periodicPts _)
  have hnq : (M.face ^ n) (M.rev x) = M.rev x := Function.isPeriodicPt_minimalPeriod M.face (M.rev x)
  have hmin : ∀ i, 0 < i → i < n → (M.face ^ i) (M.rev x) ≠ M.rev x := fun i hi hlt =>
    Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hi.ne' hlt
  have step : ∀ i, 0 < i → i ≤ n → Relation.ReflTransGen (M.AvoidStep x) x ((M.face ^ i) (M.rev x)) := by
    intro i hi hin
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · refine Relation.ReflTransGen.single (Or.inl ?_)
        simp [face, M.rev_rev]
      · have h1 := ih hi' (by omega)
        have hw1 : (M.face ^ i) (M.rev x) ≠ M.rev x := hmin i hi' (by omega)
        have hw2 : (M.face ^ i) (M.rev x) ≠ x := by
          intro hwx
          have := (Equiv.Perm.sameCycle_pow_right (n := i)).2 (Equiv.Perm.SameCycle.refl M.face (M.rev x))
          rw [hwx] at this
          exact hf this.symm
        refine (h1.tail (Or.inr ⟨rfl, hw2, hw1⟩)).tail (Or.inl ?_)
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
  have := step n hn0 le_rfl
  rwa [hnq] at this

/-- A dart linked to `x` is linked, after the deletion of the edge of `x`, to a dart that turns into `x` or `rev x`. -/
private theorem exists_linked_delete_rot {u : D} (hu : u ∈ M.keep {x}) (hux : M.Linked u x) :
    ∃ c ∈ M.keep {x}, (M.rot c = x ∨ M.rot c = M.rev x) ∧ (M.delete {x}).Linked u c := by
  rw [linked_iff] at hux
  induction hux using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl (mem_keep_singleton.1 hu).1
  | head hac hcb ih =>
    rename_i a c
    by_cases hc : c ∈ M.keep {x}
    · obtain ⟨d, hd, hrd, hcd⟩ := ih hc
      exact ⟨d, hd, hrd, linked_equivalence.trans (linked_delete_of_step hu hc hac) hcd⟩
    · rw [mem_keep_singleton] at hc
      have hc' : c = x ∨ c = M.rev x := by tauto
      rcases hac with rfl | rfl
      · exact ⟨a, hu, hc', linked_equivalence.refl _⟩
      · exfalso
        have ha := mem_keep_singleton.1 hu
        rcases hc' with h' | h'
        · exact ha.2 (by rw [← h', M.rev_rev])
        · exact ha.1 (M.rev.injective h')

/-- Without a bridge, and for an edge that is not a loop, the two ends stay linked after the deletion. -/
private theorem exists_linked_delete_of_not_isBridge (hx : x ∈ M.darts) (hl : ¬ M.SameVertex x (M.rev x))
    (hb : ¬ M.IsBridge x) : ∃ c ∈ M.keep {x}, M.rot c = M.rev x ∧ (M.delete {x}).Linked (M.rot x) c := by
  rw [isBridge_iff_avoid, not_not] at hb
  have key : ∀ v, Relation.ReflTransGen (M.AvoidStep x) x v →
      (∃ c ∈ M.keep {x}, M.rot c = M.rev x ∧ (M.delete {x}).Linked (M.rot x) c) ∨ v = x ∨
        (v ∈ M.keep {x} ∧ (M.delete {x}).Linked (M.rot x) v) := by
    intro v hv
    induction hv with
    | refl => exact Or.inr (Or.inl rfl)
    | @tail b c _ hbc ih =>
      rcases ih with h | hbx | ⟨hb', hl'⟩
      · exact Or.inl h
      · subst hbx
        rcases hbc with rfl | ⟨-, h1, -⟩
        · by_cases hk : M.rot b ∈ M.keep {b}
          · exact Or.inr (Or.inr ⟨hk, linked_equivalence.refl _⟩)
          · rw [mem_keep_singleton] at hk
            by_cases h1 : M.rot b = b
            · exact Or.inr (Or.inl h1)
            · have h2 : M.rot b = M.rev b := by tauto
              refine absurd ?_ hl
              rw [← h2]
              exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
        · exact absurd rfl h1
      · rcases hbc with rfl | ⟨rfl, -, -⟩
        · by_cases hk : M.rot b ∈ M.keep {x}
          · exact Or.inr (Or.inr ⟨hk, linked_equivalence.trans hl' (linked_delete_of_step hb' hk (Or.inl rfl))⟩)
          · rw [mem_keep_singleton] at hk
            by_cases h1 : M.rot b = x
            · exact Or.inr (Or.inl h1)
            · exact Or.inl ⟨b, hb', by tauto, hl'⟩
        · have hk : M.rev b ∈ M.keep {x} := M.rev_mem_keep_iff.2 hb'
          exact Or.inr (Or.inr ⟨hk, linked_equivalence.trans hl' (linked_delete_of_step hb' hk (Or.inr rfl))⟩)
  rcases key _ hb with h | h | ⟨h, -⟩
  · exact h
  · exact absurd h hx
  · exact absurd rfl (mem_keep_singleton.1 h).2

/-- After deleting a bridge, its two ends are not linked. -/
private theorem not_linked_delete_of_isBridge (hbr : M.IsBridge x) {u v : D} (hux : M.SameVertex x u)
    (hvx : M.SameVertex (M.rev x) v) : ¬ (M.delete {x}).Linked u v := by
  classical
  intro huv
  rw [isBridge_iff_avoid] at hbr
  apply hbr
  have key : ∀ w, Relation.ReflTransGen (fun a b => b = (M.delete {x}).rot a ∨ b = (M.delete {x}).rev a) u w →
      Relation.ReflTransGen (M.AvoidStep x) u w := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with rfl | rfl
      · exact ih.trans (avoid_of_sameVertex (sameVertex_rot_delete _ _))
      · rw [rev_delete_apply]
        split_ifs with hb
        · exact ih.tail (Or.inr ⟨rfl, (mem_keep_singleton.1 hb).1, (mem_keep_singleton.1 hb).2⟩)
        · exact ih
  exact ((avoid_of_sameVertex hux).trans (key v (linked_iff.1 huv))).trans (avoid_of_sameVertex hvx.symm)

open scoped Classical in
omit [Finite D] in
/-- The classes of an equivalence at the points of `S` related to `p` or `q`: two, less one if `p` and `q` are
related. -/
private theorem ncard_classes_two {r : D → D → Prop} (hr : Equivalence r) {S : Set D} {p q : D} (hp : p ∈ S)
    (hq : q ∈ S) :
    ((fun u => {w | r u w}) '' (S ∩ {u | r p u ∨ r q u})).ncard + (if r p q then 1 else 0) = 2 := by
  have e : S ∩ {u | r p u ∨ r q u} = {u | u ∈ S ∧ r p u} ∪ {u | u ∈ S ∧ r q u} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have h := Set.ncard_image_setOf_union_add hr (A := {u | u ∈ S ∧ r p u}) (B := {u | u ∈ S ∧ r q u})
    (fun u hu w hw => hr.trans (hr.symm hu.2) hw.2) (fun u hu w hw => hr.trans (hr.symm hu.2) hw.2)
  have hA : ({u | u ∈ S ∧ r p u} : Set D).Nonempty := ⟨p, hp, hr.refl p⟩
  have hB : ({u | u ∈ S ∧ r q u} : Set D).Nonempty := ⟨q, hq, hr.refl q⟩
  have hc : (∃ u ∈ {u | u ∈ S ∧ r p u}, ∃ w ∈ {u | u ∈ S ∧ r q u}, r u w) ↔ r p q :=
    ⟨fun ⟨u, hu, w, hw, huw⟩ => hr.trans hu.2 (hr.trans huw (hr.symm hw.2)),
      fun h => ⟨p, ⟨hp, hr.refl p⟩, q, ⟨hq, hr.refl q⟩, h⟩⟩
  rw [e]
  simp only [hA, hB, ↓reduceIte, hc] at h
  omega

open scoped Classical in
/-- Deleting the edge of `x` changes the classes of a relation as the classes at the ends of the edge. -/
private theorem ncard_delete_one {r r' : D → D → Prop} (hr : Equivalence r) (hr' : Equivalence r')
    (hx : x ∈ M.darts)
    (hout : ∀ u ∈ M.darts, u ∈ M.keep {x} → ¬ r x u → ¬ r (M.rev x) u → {w | r' u w} = {w | r u w}) :
    ((fun u => {w | r' u w}) '' (M.darts ∩ M.keep {x})).ncard + 2 =
      ((fun u => {w | r u w}) '' M.darts).ncard +
      ((fun u => {w | r' u w}) '' (M.darts ∩ M.keep {x} ∩ {u | r x u ∨ r (M.rev x) u})).ncard +
      (if r x (M.rev x) then 1 else 0) := by
  have hrx : M.rev x ∈ M.darts := rev_mem_darts_iff.2 hx
  have h := Set.ncard_image_setOf_add_eq (r := r) (r' := r') (S := M.darts) (S' := M.darts ∩ M.keep {x})
    (E := {u | r x u ∨ r (M.rev x) u}) (fun u _ => hr.refl u) (fun u _ => hr'.refl u) Set.inter_subset_left ?_ ?_
  · have h2 := ncard_classes_two hr hx hrx
    omega
  · intro u _ w huw
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      exacts [Or.inl (hr.trans h huw), Or.inr (hr.trans h huw)]
    · rintro (h | h)
      exacts [Or.inl (hr.trans h (hr.symm huw)), Or.inr (hr.trans h (hr.symm huw))]
  · intro u hu huE
    simp only [Set.mem_ofPred_eq, not_or] at huE
    have hk : u ∈ M.keep {x} := mem_keep_singleton.2
      ⟨fun h => huE.1 (by rw [h]; exact hr.refl x), fun h => huE.2 (by rw [h]; exact hr.refl _)⟩
    exact ⟨⟨hu, hk⟩, hout u hu hk huE.1 huE.2⟩

omit [Finite D] in
private theorem image_setOf_eq_of_cover {r : D → D → Prop} (hr : Equivalence r) {X Y : Set D} (hYX : Y ⊆ X)
    (hcov : ∀ u ∈ X, ∃ c ∈ Y, r u c) : (fun u => {w | r u w}) '' X = (fun u => {w | r u w}) '' Y := by
  apply Set.Subset.antisymm
  · rintro O ⟨u, hu, rfl⟩
    obtain ⟨c, hc, huc⟩ := hcov u hu
    exact ⟨c, hc, ((Set.setOf_eq_setOf_iff hr).2 huc).symm⟩
  · exact Set.image_mono hYX

/-- The darts other than `x` and `rev x` at the vertex of `e`. -/
private def endDarts (M : CombinatorialMap D) (x e : D) : Set D :=
  {u | u ∈ M.darts ∩ M.keep {x} ∧ M.SameVertex e u}

open scoped Classical in
private theorem vertices_delete_one (hx : x ∈ M.darts) :
    (M.delete {x}).vertices.ncard + 2 +
      (if (M.endDarts x x).Nonempty ∧ (M.endDarts x (M.rev x)).Nonempty ∧ M.SameVertex x (M.rev x) then 1 else 0) =
    M.vertices.ncard + (if (M.endDarts x x).Nonempty then 1 else 0) +
      (if (M.endDarts x (M.rev x)).Nonempty then 1 else 0) + (if M.SameVertex x (M.rev x) then 1 else 0) := by
  have h := ncard_delete_one (r := M.SameVertex) (r' := (M.delete {x}).SameVertex) (sameVertex_equivalence M)
    (sameVertex_equivalence _) hx ?_
  · have e1 : (M.delete {x}).vertices =
        (fun u => {w | (M.delete {x}).SameVertex u w}) '' (M.darts ∩ M.keep {x}) := by
      rw [← darts_delete']
      rfl
    have e2 : M.darts ∩ M.keep {x} ∩ {u | M.SameVertex x u ∨ M.SameVertex (M.rev x) u} =
        M.endDarts x x ∪ M.endDarts x (M.rev x) := by
      ext u
      simp only [endDarts, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
      tauto
    have h2 := Set.ncard_image_setOf_union_add (sameVertex_equivalence (M.delete {x}))
      (A := M.endDarts x x) (B := M.endDarts x (M.rev x))
      (fun u hu w hw => (sameVertex_delete_iff' _ hu.1.2 hw.1.2).2 (hu.2.symm.trans hw.2))
      (fun u hu w hw => (sameVertex_delete_iff' _ hu.1.2 hw.1.2).2 (hu.2.symm.trans hw.2))
    have hc : (∃ u ∈ M.endDarts x x, ∃ w ∈ M.endDarts x (M.rev x), (M.delete {x}).SameVertex u w) ↔
        (M.endDarts x x).Nonempty ∧ (M.endDarts x (M.rev x)).Nonempty ∧ M.SameVertex x (M.rev x) := by
      constructor
      · rintro ⟨u, hu, w, hw, huw⟩
        rw [sameVertex_delete_iff' _ hu.1.2 hw.1.2] at huw
        exact ⟨⟨u, hu⟩, ⟨w, hw⟩, hu.2.trans (huw.trans hw.2.symm)⟩
      · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩, h⟩
        exact ⟨u, hu, w, hw, (sameVertex_delete_iff' _ hu.1.2 hw.1.2).2 (hu.2.symm.trans (h.trans hw.2))⟩
    rw [e2] at h
    rw [hc] at h2
    rw [e1]
    show _ + 2 + _ = ((fun u => {w | M.SameVertex u w}) '' M.darts).ncard + _ + _ + _
    split_ifs at h h2 ⊢ <;> omega
  · intro u _ huk hxu hxu'
    ext w
    simp only [Set.mem_ofPred_eq]
    by_cases hw : w ∈ M.keep {x}
    · exact sameVertex_delete_iff' _ huk hw
    · have hw2 : w = x ∨ w = M.rev x := by
        rw [mem_keep_singleton] at hw
        tauto
      constructor
      · intro h
        exact absurd (h.eq_of_right (Equiv.Perm.firstReturn_apply_of_notMem _ hw) ▸ huk) hw
      · intro h
        rcases hw2 with h' | h' <;> rw [h'] at h
        · exact absurd h.symm hxu
        · exact absurd h.symm hxu'

private theorem setOf_sameFace_delete_one {u : D} (huk : u ∈ M.keep {x}) (hxu : ¬ M.SameFace x u)
    (hxu' : ¬ M.SameFace (M.rev x) u) : {w | (M.delete {x}).SameFace u w} = {w | M.SameFace u w} := by
  classical
  ext w
  simp only [Set.mem_ofPred_eq]
  by_cases hw : w ∈ M.keep {x}
  · rw [sameFace_delete_singleton_iff huk hw]
    refine Equiv.Perm.sameCycle_iff_of_eqOn (fun y hy => ?_) w
    have hyx : y ≠ x := by
      rintro rfl
      exact hxu hy.symm
    have hyx' : y ≠ M.rev x := by
      rintro rfl
      exact hxu' hy.symm
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyx hyx']
  · have hw2 : w = x ∨ w = M.rev x := by
      rw [mem_keep_singleton] at hw
      tauto
    constructor
    · intro h
      have := (sameFace_delete_singleton_of_notMem hw u).1 h.symm
      exact absurd (this ▸ huk) hw
    · intro h
      rcases hw2 with h' | h' <;> rw [h'] at h
      · exact absurd h.symm hxu
      · exact absurd h.symm hxu'

open scoped Classical in
private theorem faces_delete_one_of_not_sameFace (hx : x ∈ M.darts) (hxf : ¬ M.SameFace x (M.rev x)) :
    (M.delete {x}).faces.ncard + 2 =
      M.faces.ncard + (if M.rot x = M.rev x ∧ M.rot (M.rev x) = x then 0 else 1) := by
  have h := ncard_delete_one (r := M.SameFace) (r' := (M.delete {x}).SameFace) (sameFace_equivalence M)
    (sameFace_equivalence _) hx (fun u _ huk hxu hxu' => setOf_sameFace_delete_one huk hxu hxu')
  have e1 : (M.delete {x}).faces =
      (fun u => {w | (M.delete {x}).SameFace u w}) '' (M.darts ∩ M.keep {x}) := by
    rw [← darts_delete']
    rfl
  set X := M.darts ∩ M.keep {x} ∩ {u | M.SameFace x u ∨ M.SameFace (M.rev x) u} with hX
  have hrel : ∀ u ∈ X, ∀ w ∈ X, (M.delete {x}).SameFace u w := by
    intro u hu w hw
    rw [sameFace_delete_singleton_iff hu.1.2 hw.1.2,
      Equiv.Perm.sameCycle_mul_swap_iff_of_not_sameCycle hxf]
    right
    exact ⟨hu.2.imp (fun h => h.symm) (fun h => h.symm), hw.2.imp (fun h => h.symm) (fun h => h.symm)⟩
  have h2 := Set.ncard_image_setOf_union_add (sameFace_equivalence (M.delete {x})) (A := X) (B := ∅) hrel
    (by simp)
  have hXne : X.Nonempty ↔ ¬ (M.rot x = M.rev x ∧ M.rot (M.rev x) = x) := by
    constructor
    · rintro ⟨u, ⟨hu, hk⟩, hf⟩ ⟨h1, h2⟩
      rw [mem_keep_singleton] at hk
      have hfx : M.face x = x := by show M.rot (M.rev x) = x; exact h2
      have hfx' : M.face (M.rev x) = M.rev x := by show M.rot (M.rev (M.rev x)) = _; rw [M.rev_rev]; exact h1
      rcases hf with hf | hf
      · exact hk.1 (hf.eq_of_left hfx).symm
      · exact hk.2 (hf.eq_of_left hfx').symm
    · intro hI
      by_cases hfx : M.face x = x
      · have hfx' : M.face (M.rev x) ≠ M.rev x := by
          intro h'
          apply hI
          refine ⟨?_, hfx⟩
          have : M.rot (M.rev (M.rev x)) = M.rev x := h'
          rwa [M.rev_rev] at this
        exact ⟨M.face (M.rev x), ⟨face_mem_darts_iff.2 (rev_mem_darts_iff.2 hx),
          mem_keep_singleton.2 ⟨fun h' => hxf (sameFace_of_face_eq h').symm, hfx'⟩⟩,
          Or.inr (sameFace_face (M.rev x))⟩
      · exact ⟨M.face x, ⟨face_mem_darts_iff.2 hx, mem_keep_singleton.2 ⟨hfx, fun h' => hxf (sameFace_of_face_eq h')⟩⟩,
          Or.inl (sameFace_face x)⟩
  rw [e1]
  show _ + 2 = ((fun u => {w | M.SameFace u w}) '' M.darts).ncard + _
  have h3 : (if X.Nonempty then 1 else 0) = (if M.rot x = M.rev x ∧ M.rot (M.rev x) = x then 0 else 1) := by
    by_cases hI : M.rot x = M.rev x ∧ M.rot (M.rev x) = x
    · have : ¬ X.Nonempty := fun h' => hXne.1 h' hI
      simp [this, hI]
    · have : X.Nonempty := hXne.2 hI
      simp [this, hI]
  simp only [Set.union_empty] at h2
  split_ifs at h h2 h3 ⊢ <;> simp_all

open scoped Classical in
private theorem faces_delete_one_of_sameFace (hx : x ∈ M.darts) (hxf : M.SameFace x (M.rev x)) :
    (M.delete {x}).faces.ncard + 1 =
      M.faces.ncard + (if M.rot x = x then 0 else 1) + (if M.rot (M.rev x) = M.rev x then 0 else 1) := by
  have hne : x ≠ M.rev x := fun h => hx h.symm
  have h := ncard_delete_one (r := M.SameFace) (r' := (M.delete {x}).SameFace) (sameFace_equivalence M)
    (sameFace_equivalence _) hx (fun u _ huk hxu hxu' => setOf_sameFace_delete_one huk hxu hxu')
  have e1 : (M.delete {x}).faces =
      (fun u => {w | (M.delete {x}).SameFace u w}) '' (M.darts ∩ M.keep {x}) := by
    rw [← darts_delete']
    rfl
  have hp : ∀ w, (M.face * Equiv.swap x (M.rev x)).SameCycle x w ↔ w = x ∨ w ∈ M.face.between (M.rev x) x :=
    Equiv.Perm.sameCycle_mul_swap_left_iff hne hxf
  have hq : ∀ w, (M.face * Equiv.swap x (M.rev x)).SameCycle (M.rev x) w ↔
      w = M.rev x ∨ w ∈ M.face.between x (M.rev x) := by
    intro w
    rw [Equiv.swap_comm]
    exact Equiv.Perm.sameCycle_mul_swap_left_iff hne.symm hxf.symm w
  have hmemA : ∀ u ∈ M.face.between (M.rev x) x, u ∈ M.darts ∩ M.keep {x} := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := Equiv.Perm.mem_between hu
    exact ⟨(mem_darts_of_sameFace h1).1 (rev_mem_darts_iff.2 hx), mem_keep_singleton.2 ⟨h2, h3⟩⟩
  have hmemB : ∀ u ∈ M.face.between x (M.rev x), u ∈ M.darts ∩ M.keep {x} := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := Equiv.Perm.mem_between hu
    exact ⟨(mem_darts_of_sameFace h1).1 hx, mem_keep_singleton.2 ⟨h3, h2⟩⟩
  have e2 : M.darts ∩ M.keep {x} ∩ {u | M.SameFace x u ∨ M.SameFace (M.rev x) u} =
      M.face.between (M.rev x) x ∪ M.face.between x (M.rev x) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hu, hk⟩, hf⟩
      have hk' := mem_keep_singleton.1 hk
      have hfx : M.SameFace x u := hf.elim id (fun h' => hxf.trans h')
      rcases Equiv.Perm.sameCycle_mul_swap_or (q := M.rev x) hfx with h1 | h1
      · exact Or.inl (((hp u).1 h1).resolve_left hk'.1)
      · exact Or.inr (((hq u).1 h1).resolve_left hk'.2)
    · rintro (hu | hu)
      · exact ⟨hmemA u hu, Or.inr (Equiv.Perm.mem_between hu).1⟩
      · exact ⟨hmemB u hu, Or.inl (Equiv.Perm.mem_between hu).1⟩
  have h2 := Set.ncard_image_setOf_union_add (sameFace_equivalence (M.delete {x}))
    (A := M.face.between (M.rev x) x) (B := M.face.between x (M.rev x))
    (fun u hu w hw => (sameFace_delete_singleton_iff (hmemA u hu).2 (hmemA w hw).2).2
      (((hp u).2 (Or.inr hu)).symm.trans ((hp w).2 (Or.inr hw))))
    (fun u hu w hw => (sameFace_delete_singleton_iff (hmemB u hu).2 (hmemB w hw).2).2
      (((hq u).2 (Or.inr hu)).symm.trans ((hq w).2 (Or.inr hw))))
  have hc : ¬ ∃ u ∈ M.face.between (M.rev x) x, ∃ w ∈ M.face.between x (M.rev x),
      (M.delete {x}).SameFace u w := by
    rintro ⟨u, hu, w, hw, huw⟩
    rw [sameFace_delete_singleton_iff (hmemA u hu).2 (hmemB w hw).2] at huw
    exact Equiv.Perm.not_sameCycle_mul_swap hne hxf
      ((((hp u).2 (Or.inr hu)).trans huw).trans ((hq w).2 (Or.inr hw)).symm)
  have hA : (if (M.face.between (M.rev x) x).Nonempty then 1 else 0) = (if M.rot x = x then 0 else 1) := by
    have e : M.face.between (M.rev x) x = ∅ ↔ M.rot x = x := by
      rw [Equiv.Perm.between_eq_empty_iff hxf.symm]
      show M.rot (M.rev (M.rev x)) = x ↔ _
      rw [M.rev_rev]
    by_cases h' : M.rot x = x
    · have : ¬ (M.face.between (M.rev x) x).Nonempty := by
        rw [Set.not_nonempty_iff_eq_empty]
        exact e.2 h'
      simp [this, h']
    · have : (M.face.between (M.rev x) x).Nonempty := by
        rw [← Set.ne_empty_iff_nonempty]
        exact fun h'' => h' (e.1 h'')
      simp [this, h']
  have hB : (if (M.face.between x (M.rev x)).Nonempty then 1 else 0) =
      (if M.rot (M.rev x) = M.rev x then 0 else 1) := by
    have e : M.face.between x (M.rev x) = ∅ ↔ M.rot (M.rev x) = M.rev x :=
      Equiv.Perm.between_eq_empty_iff hxf
    by_cases h' : M.rot (M.rev x) = M.rev x
    · have : ¬ (M.face.between x (M.rev x)).Nonempty := by
        rw [Set.not_nonempty_iff_eq_empty]
        exact e.2 h'
      simp [this, h']
    · have : (M.face.between x (M.rev x)).Nonempty := by
        rw [← Set.ne_empty_iff_nonempty]
        exact fun h'' => h' (e.1 h'')
      simp [this, h']
  rw [e2] at h
  rw [e1]
  show _ + 1 = ((fun u => {w | M.SameFace u w}) '' M.darts).ncard + _ + _
  split_ifs at h h2 hA hB ⊢ <;> simp_all

open scoped Classical in
private theorem components_delete_one (hx : x ∈ M.darts) :
    (M.delete {x}).components.ncard + 1 +
      (if ∃ u ∈ M.endDarts x x, ∃ w ∈ M.endDarts x (M.rev x), (M.delete {x}).Linked u w then 1 else 0) =
    M.components.ncard + (if (M.endDarts x x).Nonempty then 1 else 0) +
      (if (M.endDarts x (M.rev x)).Nonempty then 1 else 0) := by
  have h := ncard_delete_one (r := M.Linked) (r' := (M.delete {x}).Linked) linked_equivalence
    linked_equivalence hx ?_
  · have e1 : (M.delete {x}).components =
        (fun u => {w | (M.delete {x}).Linked u w}) '' (M.darts ∩ M.keep {x}) := by
      rw [← darts_delete']
      rfl
    have e2 : (fun u => {w | (M.delete {x}).Linked u w}) ''
          (M.darts ∩ M.keep {x} ∩ {u | M.Linked x u ∨ M.Linked (M.rev x) u}) =
        (fun u => {w | (M.delete {x}).Linked u w}) '' (M.endDarts x x ∪ M.endDarts x (M.rev x)) := by
      apply image_setOf_eq_of_cover linked_equivalence
      · rintro u (hu | hu)
        · exact ⟨hu.1, Or.inl (linked_of_sameVertex hu.2)⟩
        · exact ⟨hu.1, Or.inr (linked_of_sameVertex hu.2)⟩
      · rintro u ⟨⟨hu, hk⟩, hl⟩
        have hux : M.Linked u x := by
          rcases hl with hl | hl
          · exact linked_equivalence.symm hl
          · exact linked_equivalence.trans (linked_equivalence.symm hl) (linked_equivalence.symm (linked_rev x))
        obtain ⟨c, hc, hrc, huc⟩ := exists_linked_delete_rot hk hux
        have hcd : c ∈ M.darts := by
          rw [← M.rot_mem_darts_iff]
          rcases hrc with h' | h' <;> rw [h']
          exacts [hx, rev_mem_darts_iff.2 hx]
        refine ⟨c, ?_, huc⟩
        rcases hrc with h' | h'
        · exact Or.inl ⟨⟨hcd, hc⟩, (sameVertex_of_rot_eq h').symm⟩
        · exact Or.inr ⟨⟨hcd, hc⟩, (sameVertex_of_rot_eq h').symm⟩
    have hsv : ∀ u ∈ M.endDarts x x ∪ M.endDarts x (M.rev x), ∀ w, M.SameVertex u w →
        w ∈ M.keep {x} → (M.delete {x}).Linked u w := by
      intro u hu w huw hw
      have hk : u ∈ M.keep {x} := by rcases hu with hu | hu <;> exact hu.1.2
      exact linked_of_sameVertex ((sameVertex_delete_iff' _ hk hw).2 huw)
    have h2 := Set.ncard_image_setOf_union_add (linked_equivalence (M := M.delete {x}))
      (A := M.endDarts x x) (B := M.endDarts x (M.rev x))
      (fun u hu w hw => hsv u (Or.inl hu) w (hu.2.symm.trans hw.2) hw.1.2)
      (fun u hu w hw => hsv u (Or.inr hu) w (hu.2.symm.trans hw.2) hw.1.2)
    have hxx : M.Linked x (M.rev x) := linked_rev x
    rw [e2] at h
    simp only [hxx, ↓reduceIte] at h
    rw [e1]
    show _ + 1 + _ = ((fun u => {w | M.Linked u w}) '' M.darts).ncard + _ + _
    split_ifs at h h2 ⊢ <;> omega
  · intro u _ huk hxu hxu'
    apply setOf_linked_delete
    intro w huw
    rw [mem_keep_singleton]
    constructor
    · rintro rfl
      exact hxu (linked_equivalence.symm huw)
    · rintro rfl
      exact hxu' (linked_equivalence.symm huw)

private theorem edges_delete_one (hx : x ∈ M.darts) : (M.delete {x}).edges.ncard + 1 = M.edges.ncard := by
  have hrev : ∀ u ∈ M.keep {x}, (M.delete {x}).rev u = M.rev u := fun u hu => by
    simp [rev_delete_apply, hu]
  have e : M.edges = insert {x, M.rev x} (M.delete {x}).edges := by
    ext O
    simp only [edges, Set.mem_insert_iff, Set.mem_ofPred_eq, darts_delete']
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases hk : u ∈ M.keep {x}
      · exact Or.inr ⟨u, ⟨hu, hk⟩, by rw [hrev u hk]⟩
      · left
        rw [mem_keep_singleton] at hk
        have hk' : u = x ∨ u = M.rev x := by tauto
        rcases hk' with rfl | rfl
        · rfl
        · rw [M.rev_rev, Set.pair_comm]
    · rintro (rfl | ⟨u, ⟨hu, hk⟩, rfl⟩)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨u, hu, by rw [hrev u hk]⟩
  have hn : {x, M.rev x} ∉ (M.delete {x}).edges := by
    rintro ⟨u, hu, hO⟩
    rw [darts_delete'] at hu
    have hu' : u ∈ ({x, M.rev x} : Set D) := hO ▸ Set.mem_insert u _
    have hk := mem_keep_singleton.1 hu.2
    rcases hu' with h' | h'
    · exact hk.1 h'
    · exact hk.2 h'
  rw [e, Set.ncard_insert_of_notMem hn]

private theorem endDarts_nonempty_iff (hx : x ∈ M.darts) :
    (M.endDarts x x).Nonempty ↔ M.rot x ≠ x ∧ ¬ (M.rot x = M.rev x ∧ M.rot (M.rev x) = x) := by
  constructor
  · rintro ⟨u, ⟨hu, hk⟩, hxu⟩
    rw [mem_keep_singleton] at hk
    constructor
    · intro h
      exact hk.1 (hxu.eq_of_left h).symm
    · rintro ⟨h1, h2⟩
      obtain ⟨n, rfl⟩ := hxu.exists_nat_pow_eq
      have key : ∀ n, (M.rot ^ n) x = x ∨ (M.rot ^ n) x = M.rev x := by
        intro n
        induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          exacts [Or.inr h1, Or.inl h2]
      rcases key n with h | h
      exacts [hk.1 h, hk.2 h]
  · rintro ⟨h1, h2⟩
    by_cases h3 : M.rot x = M.rev x
    · have h4 : M.rot (M.rev x) ≠ x := fun h => h2 ⟨h3, h⟩
      refine ⟨M.rot (M.rev x), ⟨M.rot_mem_darts_iff.2 (rev_mem_darts_iff.2 hx),
        mem_keep_singleton.2 ⟨h4, ?_⟩⟩, ?_⟩
      · intro h
        rw [← h3] at h
        exact h1 (M.rot.injective h)
      · rw [← h3]
        exact Equiv.Perm.sameCycle_apply_right.2
          (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
    · exact ⟨M.rot x, ⟨M.rot_mem_darts_iff.2 hx, mem_keep_singleton.2 ⟨h1, h3⟩⟩,
        Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)⟩

private theorem endDarts_rev_nonempty_iff (hx : x ∈ M.darts) :
    (M.endDarts x (M.rev x)).Nonempty ↔
      M.rot (M.rev x) ≠ M.rev x ∧ ¬ (M.rot x = M.rev x ∧ M.rot (M.rev x) = x) := by
  have h := endDarts_nonempty_iff (x := M.rev x) (rev_mem_darts_iff.2 hx)
  have e : M.endDarts (M.rev x) (M.rev x) = M.endDarts x (M.rev x) := by
    unfold endDarts
    rw [keep_rev_singleton]
  rw [e, M.rev_rev] at h
  rw [h]
  tauto

open scoped Classical in
/-- Deleting one edge keeps the Euler genus, but for an edge whose darts lie on one face and that is not a bridge,
which lowers it by two. -/
private theorem eulerGenus_delete_one (hx : x ∈ M.darts) :
    (M.delete {x}).eulerGenus + (if M.SameFace x (M.rev x) ∧ ¬ M.IsBridge x then 2 else 0) = M.eulerGenus := by
  have hV := vertices_delete_one hx
  have hE := edges_delete_one hx
  have hC := components_delete_one hx
  have hA := endDarts_nonempty_iff hx
  have hB := endDarts_rev_nonempty_iff hx
  have hne : x ≠ M.rev x := fun h => hx h.symm
  have hlnk_sv : M.SameVertex x (M.rev x) →
      ((∃ u ∈ M.endDarts x x, ∃ w ∈ M.endDarts x (M.rev x), (M.delete {x}).Linked u w) ↔
        (M.endDarts x x).Nonempty) := by
    intro hsv
    constructor
    · rintro ⟨u, hu, -⟩
      exact ⟨u, hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, hu, u, ⟨hu.1, hsv.symm.trans hu.2⟩, linked_equivalence.refl u⟩
  have hlnk_br : M.IsBridge x →
      ¬ ∃ u ∈ M.endDarts x x, ∃ w ∈ M.endDarts x (M.rev x), (M.delete {x}).Linked u w := by
    rintro hbr ⟨u, hu, w, hw, huw⟩
    exact not_linked_delete_of_isBridge hbr hu.2 hw.2 huw
  have hlnk_nb : ¬ M.SameVertex x (M.rev x) → ¬ M.IsBridge x →
      ∃ u ∈ M.endDarts x x, ∃ w ∈ M.endDarts x (M.rev x), (M.delete {x}).Linked u w := by
    intro hsv hbr
    obtain ⟨c, hc, hrc, hl⟩ := exists_linked_delete_of_not_isBridge hx hsv hbr
    have h1 : M.rot x ≠ x := fun h => hbr (isBridge_of_rot_eq hx (Or.inl h))
    have h2 : M.rot x ≠ M.rev x := fun h => hsv (sameVertex_of_rot_eq h)
    have hcd : c ∈ M.darts := by
      rw [← M.rot_mem_darts_iff, hrc]
      exact rev_mem_darts_iff.2 hx
    exact ⟨M.rot x, ⟨⟨M.rot_mem_darts_iff.2 hx, mem_keep_singleton.2 ⟨h1, h2⟩⟩, sameVertex_rot x⟩, c,
      ⟨⟨hcd, hc⟩, (sameVertex_of_rot_eq hrc).symm⟩, hl⟩
  have hIsv : M.rot x = M.rev x → M.SameVertex x (M.rev x) := sameVertex_of_rot_eq
  have hIsf : (M.rot x = M.rev x ∧ M.rot (M.rev x) = x) → ¬ M.SameFace x (M.rev x) := by
    rintro ⟨-, h2⟩ hf
    exact hne (hf.eq_of_left (show M.rot (M.rev x) = x from h2))
  have hPsf : M.rot x = x → M.SameFace x (M.rev x) := by
    intro h
    have : M.face (M.rev x) = x := by
      show M.rot (M.rev (M.rev x)) = x
      rw [M.rev_rev, h]
    exact (sameFace_of_face_eq this).symm
  have hP'sf : M.rot (M.rev x) = M.rev x → M.SameFace x (M.rev x) := fun h => sameFace_of_face_eq h
  have hsvP : M.SameVertex x (M.rev x) → M.rot x ≠ x := fun h h' => hne (h.eq_of_left h')
  have hsvP' : M.SameVertex x (M.rev x) → M.rot (M.rev x) ≠ M.rev x := fun h h' => hne (h.eq_of_right h')
  unfold eulerGenus eulerChar
  by_cases hsf : M.SameFace x (M.rev x)
  · have hF := faces_delete_one_of_sameFace hx hsf
    have hI : ¬ (M.rot x = M.rev x ∧ M.rot (M.rev x) = x) := fun hI => hIsf hI hsf
    by_cases hbr : M.IsBridge x
    · have hsv : ¬ M.SameVertex x (M.rev x) := fun h => not_isBridge_of_sameVertex h hbr
      have ha : (if (M.endDarts x x).Nonempty then 1 else 0) = (if M.rot x = x then 0 else 1) := by
        by_cases h' : M.rot x = x <;> simp [h', hA, hI]
      have hb : (if (M.endDarts x (M.rev x)).Nonempty then 1 else 0) =
          (if M.rot (M.rev x) = M.rev x then 0 else 1) := by
        by_cases h' : M.rot (M.rev x) = M.rev x <;> simp [h', hB, hI]
      simp only [hsv, and_false, ↓reduceIte, hlnk_br hbr, hsf, hbr, not_true_eq_false] at hV hC ⊢
      omega
    · have hP : M.rot x ≠ x := fun h => hbr (isBridge_of_rot_eq hx (Or.inl h))
      have hP' : M.rot (M.rev x) ≠ M.rev x := fun h => hbr (isBridge_of_rot_eq hx (Or.inr h))
      have hAn : (M.endDarts x x).Nonempty := hA.2 ⟨hP, hI⟩
      have hBn : (M.endDarts x (M.rev x)).Nonempty := hB.2 ⟨hP', hI⟩
      by_cases hsv : M.SameVertex x (M.rev x)
      · have hl := (hlnk_sv hsv).2 hAn
        simp only [hAn, hBn, hsv, hl, hP, hP', hsf, hbr, and_self, not_false_eq_true, ↓reduceIte]
          at hV hC hF ⊢
        omega
      · have hl := hlnk_nb hsv hbr
        simp only [hAn, hBn, hsv, hl, hP, hP', hsf, hbr, and_false, not_false_eq_true, and_self, ↓reduceIte]
          at hV hC hF ⊢
        omega
  · have hF := faces_delete_one_of_not_sameFace hx hsf
    have hbr : ¬ M.IsBridge x := fun h => hsf (sameFace_of_isBridge h)
    by_cases hI : M.rot x = M.rev x ∧ M.rot (M.rev x) = x
    · have hsv := hIsv hI.1
      have hAn : ¬ (M.endDarts x x).Nonempty := fun h => (hA.1 h).2 hI
      have hBn : ¬ (M.endDarts x (M.rev x)).Nonempty := fun h => (hB.1 h).2 hI
      have hl : ¬ ∃ u ∈ M.endDarts x x, ∃ w ∈ M.endDarts x (M.rev x), (M.delete {x}).Linked u w :=
        fun h => hAn ((hlnk_sv hsv).1 h)
      simp only [hAn, hBn, hsv, hl, hI, hsf, false_and, and_self, ↓reduceIte] at hV hC hF ⊢
      omega
    · have hP : M.rot x ≠ x := fun h => hsf (hPsf h)
      have hP' : M.rot (M.rev x) ≠ M.rev x := fun h => hsf (hP'sf h)
      have hAn : (M.endDarts x x).Nonempty := hA.2 ⟨hP, hI⟩
      have hBn : (M.endDarts x (M.rev x)).Nonempty := hB.2 ⟨hP', hI⟩
      by_cases hsv : M.SameVertex x (M.rev x)
      · have hl := (hlnk_sv hsv).2 hAn
        simp only [hAn, hBn, hsv, hl, hI, hsf, false_and, and_self, ↓reduceIte] at hV hC hF ⊢
        omega
      · have hl := hlnk_nb hsv hbr
        simp only [hAn, hBn, hsv, hl, hI, hsf, false_and, and_false, ↓reduceIte] at hV hC hF ⊢
        omega

end DeleteOne

open scoped Classical in
/-- Contracting an edge that is not a loop keeps the Euler genus: it is the deletion, in the dual, of an edge whose
darts lie on two faces. -/
private theorem eulerGenus_contract_one {x : D} (hx : x ∈ M.darts) (hl : ¬ M.SameVertex x (M.rev x)) :
    (M.contract {x}).eulerGenus = M.eulerGenus := by
  have h := eulerGenus_delete_one (M := M.dual) (x := x) hx
  have hf : ¬ M.dual.SameFace x (M.dual.rev x) := by
    rw [sameFace_dual]
    exact hl
  simp only [hf, false_and, ↓reduceIte, add_zero] at h
  rw [contract_eq_dual_delete_dual, eulerGenus_dual, h, eulerGenus_dual]

open scoped Classical in
/-- The genus is nonnegative: `V - E + F ≤ 2C`. By induction on the number of darts: contracting an edge that is not
a loop keeps the genus (`eulerGenus_contract_of_not_sameVertex`); when every edge is a loop, the map is a bouquet of
loops at each vertex, and deleting a loop does not increase the genus; the map without darts has genus `0`. -/
theorem eulerChar_le : M.eulerChar ≤ 2 * M.components.ncard := by
  suffices h : ∀ n : ℕ, ∀ N : CombinatorialMap D, N.darts.ncard ≤ n → 0 ≤ N.eulerGenus by
    have := h _ M le_rfl
    unfold eulerGenus at this
    omega
  have hempty : ∀ N : CombinatorialMap D, N.darts = ∅ → N.eulerGenus = 0 := by
    intro N hd
    simp [eulerGenus, eulerChar, vertices, edges, faces, components, hd]
  intro n
  induction n with
  | zero =>
    intro N hN
    rw [hempty N ((Set.ncard_eq_zero (Set.toFinite _)).1 (by omega))]
  | succ n ih =>
    intro N hN
    rcases N.darts.eq_empty_or_nonempty with hd | ⟨x0, hx0⟩
    · rw [hempty N hd]
    have hlt : ∀ x ∈ N.darts, (N.darts ∩ N.keep {x}).ncard ≤ n := by
      intro x hx
      have : (N.darts ∩ N.keep {x}).ncard < N.darts.ncard :=
        Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun h => (mem_keep_singleton.1 (h hx).2).1 rfl⟩
      omega
    by_cases hb : ∃ x ∈ N.darts, ¬ N.SameVertex x (N.rev x)
    · obtain ⟨x, hx, hl⟩ := hb
      rw [← eulerGenus_contract_one hx hl]
      have e : (N.contract {x}).darts = N.darts ∩ N.keep {x} := darts_delete' {x}
      exact ih _ (by rw [e]; exact hlt x hx)
    · have h := eulerGenus_delete_one hx0
      have := ih _ (by rw [darts_delete']; exact hlt x0 hx0)
      split_ifs at h <;> omega

/-- Both darts of a bridge lie on one face. -/
theorem IsBridge.sameFace {x : D} (h : M.IsBridge x) : M.SameFace x (M.rev x) :=
  sameFace_of_isBridge h

open scoped Classical in
/-- In a planar map, an edge is a bridge iff its two darts lie on one face. Conversely to `IsBridge.sameFace`:
deleting an edge whose darts lie on one face and that is not a bridge would lower the genus below `0`. -/
theorem isBridge_iff_sameFace (hM : M.IsPlanar) {x : D} (hx : x ∈ M.darts) :
    M.IsBridge x ↔ M.SameFace x (M.rev x) := by
  refine ⟨IsBridge.sameFace, fun hf => ?_⟩
  by_contra hb
  have h := eulerGenus_delete_one hx
  simp only [hf, hb, not_false_eq_true, and_self, ↓reduceIte] at h
  have h1 := eulerChar_le (M := M.delete {x})
  unfold IsPlanar at hM
  unfold eulerGenus at h
  omega

theorem darts_delete (T : Set D) : (M.delete T).darts = M.darts ∩ M.keep T :=
  darts_delete' T

theorem darts_contract (T : Set D) : (M.contract T).darts = M.darts ∩ M.keep T :=
  darts_delete T

/-- After a deletion, two remaining darts lie at one vertex iff they did before. -/
theorem sameVertex_delete_iff (T : Set D) {x y : D} (hx : x ∈ M.keep T) (hy : y ∈ M.keep T) :
    (M.delete T).SameVertex x y ↔ M.SameVertex x y :=
  Equiv.Perm.sameCycle_firstReturn_iff _ hx hy

/-- After a contraction, two remaining darts lie on one face iff they did before. -/
theorem sameFace_contract_iff (T : Set D) {x y : D} (hx : x ∈ M.keep T) (hy : y ∈ M.keep T) :
    (M.contract T).SameFace x y ↔ M.SameFace x y := by
  unfold SameFace
  rw [face_contract]
  exact Equiv.Perm.sameCycle_firstReturn_iff _ hx hy

/-- Deleting an edge whose darts lie on two different faces merges these two faces and keeps the others. -/
theorem sameFace_delete_iff {x : D} (hxf : ¬ M.SameFace x (M.rev x)) {y z : D}
    (hy : y ∈ M.keep {x}) (hz : z ∈ M.keep {x}) :
    (M.delete {x}).SameFace y z ↔ M.SameFace y z ∨
      ((M.SameFace y x ∨ M.SameFace y (M.rev x)) ∧ (M.SameFace z x ∨ M.SameFace z (M.rev x))) := by
  rw [sameFace_delete_singleton_iff hy hz]
  exact Equiv.Perm.sameCycle_mul_swap_iff_of_not_sameCycle hxf y z

/-- Contracting an edge that is not a loop merges its two ends into one vertex and keeps the other vertices. -/
theorem sameVertex_contract_iff {x : D} (hxv : ¬ M.SameVertex x (M.rev x)) {y z : D}
    (hy : y ∈ M.keep {x}) (hz : z ∈ M.keep {x}) :
    (M.contract {x}).SameVertex y z ↔ M.SameVertex y z ∨
      ((M.SameVertex y x ∨ M.SameVertex y (M.rev x)) ∧ (M.SameVertex z x ∨ M.SameVertex z (M.rev x))) := by
  have h := sameFace_delete_iff (M := M.dual) (x := x) (by rw [sameFace_dual]; exact hxv) (y := y) (z := z) hy hz
  have e : M.dual.rev = M.rev := rfl
  rw [e] at h
  simp only [sameFace_dual] at h
  exact h

/-! ### The Euler genus -/

omit [Finite D] in
theorem isPlanar_iff_eulerGenus_eq_zero : M.IsPlanar ↔ M.eulerGenus = 0 := by
  unfold IsPlanar eulerGenus
  omega

variable (M) in
theorem eulerGenus_nonneg : 0 ≤ M.eulerGenus := by
  have := M.eulerChar_le
  unfold eulerGenus
  omega

private theorem delete_eq_self {T : Set D} (h : ∀ u, u ∉ M.keep T → M.rev u = u) : M.delete T = M := by
  apply ext'
  · exact Equiv.Perm.firstReturn_eq_self _ fun u hu => M.rot_eq_self u (h u hu)
  · exact Equiv.Perm.firstReturn_eq_self _ h

open scoped Classical in
/-- Deletion does not increase the Euler genus. The edges are deleted one at a time: deleting one edge keeps the genus,
or lowers it by two for an edge whose darts lie on one face and that is not a bridge. -/
theorem eulerGenus_delete_le (T : Set D) : (M.delete T).eulerGenus ≤ M.eulerGenus := by
  refine Set.Finite.induction_on (motive := fun T _ => (M.delete T).eulerGenus ≤ M.eulerGenus) T
    (Set.toFinite T) ?_ ?_
  · rw [delete_eq_self fun u hu => absurd (by simp [mem_keep_iff]) hu]
  · intro a S _ _ ih
    rw [Set.insert_eq, Set.union_comm, ← delete_delete']
    refine le_trans ?_ ih
    by_cases ha : a ∈ (M.delete S).darts
    · have h := eulerGenus_delete_one ha
      split_ifs at h <;> omega
    · rw [delete_eq_self fun u hu => ?_]
      rw [mem_keep_iff, Set.mem_singleton_iff, Set.mem_singleton_iff] at hu
      by_cases hua : u = a
      · rw [hua]
        exact not_not.1 ha
      · have hr : (M.delete S).rev u = a := by tauto
        have ha' : (M.delete S).rev a = a := not_not.1 ha
        exact absurd (show u = a by rw [← (M.delete S).rev_rev u, hr, ha']) hua

/-- Contraction does not increase the Euler genus: it is deletion in the dual. -/
theorem eulerGenus_contract_le (T : Set D) : (M.contract T).eulerGenus ≤ M.eulerGenus := by
  rw [contract_eq_dual_delete_dual, eulerGenus_dual, ← eulerGenus_dual (M := M)]
  exact eulerGenus_delete_le T

open scoped Classical in
/-- Deleting an edge whose darts lie on two faces keeps the Euler genus. -/
theorem eulerGenus_delete_of_not_sameFace {x : D} (hx : x ∈ M.darts) (hxf : ¬ M.SameFace x (M.rev x)) :
    (M.delete {x}).eulerGenus = M.eulerGenus := by
  have h := eulerGenus_delete_one hx
  simp only [hxf, false_and, ↓reduceIte, add_zero] at h
  exact h

open scoped Classical in
/-- Deleting a bridge keeps the Euler genus. -/
theorem eulerGenus_delete_of_isBridge {x : D} (hx : x ∈ M.darts) (hb : M.IsBridge x) :
    (M.delete {x}).eulerGenus = M.eulerGenus := by
  have h := eulerGenus_delete_one hx
  simp only [hb, not_true_eq_false, and_false, ↓reduceIte, add_zero] at h
  exact h

/-- Contracting an edge that is not a loop keeps the Euler genus. -/
theorem eulerGenus_contract_of_not_sameVertex {x : D} (hx : x ∈ M.darts) (hxv : ¬ M.SameVertex x (M.rev x)) :
    (M.contract {x}).eulerGenus = M.eulerGenus :=
  eulerGenus_contract_one hx hxv

/-- Deletion keeps a map planar. -/
theorem isPlanar_delete (hM : M.IsPlanar) (T : Set D) : (M.delete T).IsPlanar := by
  rw [isPlanar_iff_eulerGenus_eq_zero] at hM ⊢
  have h1 := eulerGenus_delete_le (M := M) T
  have h2 := (M.delete T).eulerGenus_nonneg
  omega

/-- Contraction keeps a map planar. -/
theorem isPlanar_contract (hM : M.IsPlanar) (T : Set D) : (M.contract T).IsPlanar := by
  rw [isPlanar_iff_eulerGenus_eq_zero] at hM ⊢
  have h1 := eulerGenus_contract_le (M := M) T
  have h2 := (M.contract T).eulerGenus_nonneg
  omega

/-! ### Composition -/

theorem delete_delete (T T' : Set D) : (M.delete T).delete T' = M.delete (T ∪ T') :=
  delete_delete' T T'

theorem contract_contract (T T' : Set D) : (M.contract T).contract T' = M.contract (T ∪ T') := by
  simp only [contract_eq_dual_delete_dual, dual_dual, delete_delete]

/-- Deletion and contraction of disjoint sets of edges commute. -/
theorem contract_delete_comm {T T' : Set D} (h : ∀ x ∈ T, x ∉ T' ∧ M.rev x ∉ T') :
    (M.delete T').contract T = (M.contract T).delete T' := by
  have hK : ∀ u, u ∉ M.keep T → u ∈ M.keep T' := by
    intro u hu
    rw [mem_keep_iff] at hu ⊢
    by_cases hT : u ∈ T
    · exact h u hT
    · have hr : M.rev u ∈ T := by tauto
      have := (h _ hr).2
      rw [M.rev_rev] at this
      exact ⟨this, (h _ hr).1⟩
  have hsub : M.keep (T ∪ T') ⊆ M.keep T' := by
    rw [keep_union]
    exact Set.inter_subset_right
  have hrev : (M.delete T').rev.firstReturn ((M.delete T').keep T) =
      M.rev.firstReturn (M.keep (T ∪ T')) := by
    show (M.rev.firstReturn (M.keep T')).firstReturn _ = _
    rw [Equiv.Perm.firstReturn_firstReturn, keep_inter_keep_delete, Set.union_comm]
  apply ext'
  · have hL : ((M.delete T').contract T).rot = (M.rot * M.rev.firstReturn (M.keep T') *
        M.rev.firstReturn (M.keep (T ∪ T'))).firstReturn (M.keep (T ∪ T')) := by
      rw [rot_contract, face_delete, hrev, ← Equiv.Perm.firstReturn_mul _ _ ?_ ?_,
        Equiv.Perm.firstReturn_firstReturn, keep_inter_keep_delete, Set.union_comm]
      · intro x hx
        rw [M.firstReturn_rev_apply]
        split_ifs with hS
        · exact hsub (M.rev_mem_keep_iff.2 hS)
        · exact hx
      · intro x hx
        exact Equiv.Perm.firstReturn_apply_of_notMem _ fun hS => hx (hsub hS)
    have hR : ((M.contract T).delete T').rot =
        (M.face * M.rev.firstReturn (M.keep T)).firstReturn (M.keep (T ∪ T')) := by
      show ((M.contract T).rot).firstReturn ((M.delete T).keep T') = _
      rw [rot_contract, Equiv.Perm.firstReturn_firstReturn, keep_inter_keep_delete]
    rw [hL, hR]
    congr 1
    rw [face, mul_assoc, mul_assoc]
    congr 1
    ext u
    simp only [Equiv.Perm.mul_apply, M.firstReturn_rev_apply]
    by_cases hS : u ∈ M.keep (T ∪ T')
    · have hS' := hS
      rw [keep_union] at hS'
      have hr : M.rev u ∈ M.keep T' := M.rev_mem_keep_iff.2 hS'.2
      simp [hS, hS'.1, hr, M.rev_rev]
    · by_cases hK' : u ∈ M.keep T'
      · have hK0 : u ∉ M.keep T := fun hK0 => hS (by rw [keep_union]; exact ⟨hK0, hK'⟩)
        simp [hS, hK0, hK']
      · have hK0 : u ∈ M.keep T := by
          by_contra hK0
          exact hK' (hK u hK0)
        simp [hS, hK0, hK', M.rev_rev]
  · show (M.rev.firstReturn (M.keep T')).firstReturn ((M.delete T').keep T) =
      (M.rev.firstReturn (M.keep T)).firstReturn ((M.delete T).keep T')
    rw [Equiv.Perm.firstReturn_firstReturn, Equiv.Perm.firstReturn_firstReturn, keep_inter_keep_delete,
      keep_inter_keep_delete, Set.union_comm]

/-! ### Faces under deletion and contraction -/

/-- The face of a remaining dart after a contraction: its face before, without the removed darts. -/
theorem setOf_sameFace_contract {T : Set D} {x : D} (hx : x ∈ M.keep T) :
    {y | (M.contract T).SameFace x y} = {y | M.SameFace x y} ∩ M.keep T := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  by_cases hy : y ∈ M.keep T
  · rw [sameFace_contract_iff T hx hy]
    simp [hy]
  · simp only [hy, and_false, iff_false]
    intro h
    unfold SameFace at h
    rw [face_contract] at h
    obtain rfl := (Equiv.Perm.sameCycle_firstReturn_of_notMem _ hy x).1 h.symm
    exact hy hx

/-- Deleting an edge whose two darts lie on one face, a bridge for instance (`IsBridge.sameFace`): that face splits
into the darts strictly between `x` and `rev x` along it and those strictly between `rev x` and `x`, one of which is
empty for an edge with an end of degree one; the other faces stay. -/
theorem sameFace_delete_of_sameFace_iff {x : D} (hx : x ∈ M.darts) (hxf : M.SameFace x (M.rev x)) {y z : D}
    (hy : y ∈ M.keep {x}) (hz : z ∈ M.keep {x}) :
    (M.delete {x}).SameFace y z ↔ (M.SameFace y z ∧ ¬ M.SameFace x y) ∨
      (y ∈ M.face.between x (M.rev x) ∧ z ∈ M.face.between x (M.rev x)) ∨
      (y ∈ M.face.between (M.rev x) x ∧ z ∈ M.face.between (M.rev x) x) := by
  have hne : x ≠ M.rev x := fun h => hx h.symm
  rw [sameFace_delete_singleton_iff hy hz, Equiv.Perm.sameCycle_mul_swap_iff_of_sameCycle hne hxf]
  have hy1 := mem_keep_singleton.1 hy
  have hz1 := mem_keep_singleton.1 hz
  simp only [hy1.1, hy1.2, hz1.1, hz1.2, false_or]
  unfold SameFace
  tauto

/-- Removing a digon: deleting the edge of `x`, where the face of `x` is the digon `x, y` of two parallel edges, merges
the digon into the face of `rev x`, where `y` takes the place of `rev x`; the other faces stay. -/
theorem sameFace_delete_of_digon {x y : D} (hx : x ∈ M.darts) (hxy : M.face x = y) (hyx : M.face y = x)
    (hy : y ≠ M.rev x) {z w : D} (hz : z ∈ M.keep {x}) (hw : w ∈ M.keep {x}) :
    (M.delete {x}).SameFace z w ↔
      M.SameFace z w ∨ ((z = y ∨ M.SameFace z (M.rev x)) ∧ (w = y ∨ M.SameFace w (M.rev x))) := by
  have hcyc : ∀ u, M.SameFace x u → u = x ∨ u = y := by
    intro u hu
    obtain ⟨n, rfl⟩ := hu.exists_nat_pow_eq
    clear hu
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      exacts [Or.inr hxy, Or.inl hyx]
  have hxf : ¬ M.SameFace x (M.rev x) := by
    intro h
    rcases hcyc _ h with h' | h'
    exacts [hx h', hy h'.symm]
  have key : ∀ u ∈ M.keep {x}, (M.SameFace u x ↔ u = y) := by
    intro u hu
    constructor
    · intro h
      rcases hcyc u h.symm with h' | h'
      exacts [absurd h' (mem_keep_singleton.1 hu).1, h']
    · rintro rfl
      exact sameFace_of_face_eq hyx
  rw [sameFace_delete_iff hxf hz hw, key z hz, key w hw]

/-! ### Pulling back along an injection -/

section Comap

variable {D' : Type*} [Finite D'] {f : D' → D} {hf : Function.Injective f} {h : M.darts ⊆ Set.range f}

omit [Finite D] [Finite D'] in
theorem apply_rot_comap (x : D') : f ((M.comap f hf h).rot x) = M.rot (f x) := by
  simp [comap, Equiv.apply_ofInjective_symm]

omit [Finite D] [Finite D'] in
theorem apply_rev_comap (x : D') : f ((M.comap f hf h).rev x) = M.rev (f x) := by
  simp [comap, Equiv.apply_ofInjective_symm]

private theorem sameCycle_comap_aux (hf' : Function.Injective f) {σ : Equiv.Perm D} {σ' : Equiv.Perm D'}
    (hσ : ∀ x, f (σ' x) = σ (f x)) {x y : D'} : σ'.SameCycle x y ↔ σ.SameCycle (f x) (f y) := by
  have hpow : ∀ n : ℕ, ∀ x, f ((σ' ^ n) x) = (σ ^ n) (f x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  constructor
  · intro hxy
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    rw [hpow]
    exact Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)
  · intro hxy
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    rw [← hpow] at hn
    rw [← hf' hn]
    exact Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)

theorem sameVertex_comap_iff {x y : D'} : (M.comap f hf h).SameVertex x y ↔ M.SameVertex (f x) (f y) :=
  sameCycle_comap_aux hf apply_rot_comap

omit [Finite D] [Finite D'] in
private theorem apply_face_comap (x : D') : f ((M.comap f hf h).face x) = M.face (f x) := by
  show f ((M.comap f hf h).rot ((M.comap f hf h).rev x)) = M.rot (M.rev (f x))
  rw [apply_rot_comap (M := M) (hf := hf) (h := h), apply_rev_comap (M := M) (hf := hf) (h := h)]

theorem sameFace_comap_iff {x y : D'} : (M.comap f hf h).SameFace x y ↔ M.SameFace (f x) (f y) :=
  sameCycle_comap_aux hf apply_face_comap

omit [Finite D] [Finite D'] in
private theorem darts_comap : (M.comap f hf h).darts = f ⁻¹' M.darts := by
  ext x
  show (M.comap f hf h).rev x ≠ x ↔ M.rev (f x) ≠ f x
  rw [← apply_rev_comap (M := M) (hf := hf) (h := h), hf.ne_iff]

omit [Finite D'] in
private theorem linked_comap_aux {x : D'} {w : D} (hw : M.Linked (f x) w) :
    ∃ y, f y = w ∧ (M.comap f hf h).Linked x y := by
  rw [linked_iff] at hw
  induction hw with
  | refl => exact ⟨x, rfl, linked_equivalence.refl x⟩
  | tail _ hbc ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    rcases hbc with rfl | rfl
    · exact ⟨_, apply_rot_comap y, linked_equivalence.trans hy (linked_rot y)⟩
    · exact ⟨_, apply_rev_comap y, linked_equivalence.trans hy (linked_rev y)⟩

private theorem linked_comap_iff {x y : D'} : (M.comap f hf h).Linked x y ↔ M.Linked (f x) (f y) := by
  constructor
  · intro hxy
    rw [linked_iff] at hxy
    induction hxy with
    | refl => exact linked_equivalence.refl _
    | tail _ hbc ih =>
      rcases hbc with rfl | rfl
      · rw [apply_rot_comap (M := M) (hf := hf) (h := h)]
        exact linked_equivalence.trans ih (linked_rot _)
      · rw [apply_rev_comap (M := M) (hf := hf) (h := h)]
        exact linked_equivalence.trans ih (linked_rev _)
  · intro hxy
    obtain ⟨z, hz, hxz⟩ := linked_comap_aux hxy
    rw [← hf hz]
    exact hxz

theorem eulerChar_comap : (M.comap f hf h).eulerChar = M.eulerChar := by
  unfold eulerChar
  have hV : (M.comap f hf h).vertices.ncard = M.vertices.ncard := by
    show ((fun x => {y | (M.comap f hf h).SameVertex x y}) '' (M.comap f hf h).darts).ncard =
      ((fun x => {y | M.SameVertex x y}) '' M.darts).ncard
    rw [darts_comap]
    exact Set.ncard_image_setOf_comap hf h (fun x y => sameVertex_comap_iff)
      (fun x hx y hy => h ((mem_darts_of_sameVertex hy).1 hx))
  have hF : (M.comap f hf h).faces.ncard = M.faces.ncard := by
    show ((fun x => {y | (M.comap f hf h).SameFace x y}) '' (M.comap f hf h).darts).ncard =
      ((fun x => {y | M.SameFace x y}) '' M.darts).ncard
    rw [darts_comap]
    exact Set.ncard_image_setOf_comap hf h (fun x y => sameFace_comap_iff)
      (fun x hx y hy => h ((mem_darts_of_sameFace hy).1 hx))
  have hE : (M.comap f hf h).edges.ncard = M.edges.ncard := by
    show ((fun x => {y | y = x ∨ y = (M.comap f hf h).rev x}) '' (M.comap f hf h).darts).ncard =
      ((fun x => {y | y = x ∨ y = M.rev x}) '' M.darts).ncard
    rw [darts_comap]
    refine Set.ncard_image_setOf_comap hf h (fun x y => ?_) (fun x hx y hy => h ?_)
    · rw [← apply_rev_comap (M := M) (hf := hf) (h := h), hf.eq_iff, hf.eq_iff]
    · rcases hy with rfl | rfl
      · exact hx
      · exact rev_mem_darts_iff.2 hx
  rw [hV, hF, hE]

theorem components_ncard_comap : (M.comap f hf h).components.ncard = M.components.ncard := by
  show ((fun x => {y | (M.comap f hf h).Linked x y}) '' (M.comap f hf h).darts).ncard =
    ((fun x => {y | M.Linked x y}) '' M.darts).ncard
  rw [darts_comap]
  exact Set.ncard_image_setOf_comap hf h (fun x y => linked_comap_iff)
    (fun x hx y hy => h ((mem_darts_of_linked hy).1 hx))

theorem isPlanar_comap_iff : (M.comap f hf h).IsPlanar ↔ M.IsPlanar := by
  unfold IsPlanar
  rw [eulerChar_comap, components_ncard_comap]

end Comap

/-! ### Inserting an edge and splitting a vertex -/

section Insert

variable {a b y z : D} {ha : M.rev a = a} {hb : M.rev b = b} {hab : a ≠ b}

omit [Finite D] in
private theorem ne_of_mem_darts {u c : D} (hu : u ∈ M.darts) (hc : M.rev c = c) : u ≠ c := by
  rintro rfl
  exact hu hc

open scoped Classical in
omit [Finite D] in
private theorem swap_rev_apply_of_mem_darts (ha : M.rev a = a) (hb : M.rev b = b) {u : D} (hu : u ∈ M.darts) :
    (Equiv.swap a b * M.rev) u = M.rev u := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_darts (rev_mem_darts_iff.2 hu) ha)
    (ne_of_mem_darts (rev_mem_darts_iff.2 hu) hb)]

open scoped Classical in
omit [Finite D] in
private theorem setOf_swap_rev (ha : M.rev a = a) (hb : M.rev b = b) (hab : a ≠ b) :
    {u | (Equiv.swap a b * M.rev) u ≠ u} = insert a (insert b M.darts) := by
  ext u
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  by_cases hua : u = a
  · subst hua
    simp [ha, hab.symm]
  by_cases hub : u = b
  · subst hub
    simp [hb, hab]
  have h1 : M.rev u ≠ a := fun h' => hua (by rw [← M.rev_rev u, h', ha])
  have h2 : M.rev u ≠ b := fun h' => hub (by rw [← M.rev_rev u, h', hb])
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [hua, hub, false_or]
  rfl

omit [Finite D] in
theorem darts_insertEdge {hy : y ∈ M.darts ∨ y = a} {hz : z ∈ M.darts ∨ z = b} :
    (M.insertEdge a b y z ha hb hab hy hz).darts = insert a (insert b M.darts) :=
  M.setOf_swap_rev ha hb hab

open scoped Classical in
omit [Finite D] in
private theorem keep_swap_rev (hb : M.rev b = b) {N : CombinatorialMap D}
    (hN : N.rev = Equiv.swap a b * M.rev) : N.keep {a} = {b}ᶜ ∩ {a}ᶜ := by
  ext u
  simp only [mem_keep_iff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, hN,
    Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hub => h2 ?_, h1⟩
    subst hub
    simp [hb]
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun h3 => ?_⟩
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h3
    exact h1 (by rw [← M.rev_rev u, h3, hb])

open scoped Classical in
omit [Finite D] in
private theorem mem_keep_swap_rev (ha : M.rev a = a) (hb : M.rev b = b) {N : CombinatorialMap D}
    (hN : N.rev = Equiv.swap a b * M.rev) {u : D} (hu : u ∈ M.darts) : u ∈ N.keep {a} := by
  rw [keep_swap_rev hb hN]
  exact ⟨ne_of_mem_darts hu hb, ne_of_mem_darts hu ha⟩

/-- Deleting the inserted edge gives back the map. -/
theorem delete_insertEdge {hy : y ∈ M.darts ∨ y = a} {hz : z ∈ M.darts ∨ z = b} :
    (M.insertEdge a b y z ha hb hab hy hz).delete {a} = M := by
  classical
  have hkeep := keep_swap_rev hb (N := M.insertEdge a b y z ha hb hab hy hz) rfl
  have hyb : y ≠ b := by
    rcases hy with hy | rfl
    · exact ne_of_mem_darts hy hb
    · exact hab
  apply ext'
  · show (M.rot * Equiv.swap y a * Equiv.swap z b).firstReturn ((M.insertEdge a b y z ha hb hab hy hz).keep {a}) =
      M.rot
    rw [hkeep, ← Equiv.Perm.firstReturn_firstReturn, Equiv.Perm.firstReturn_mul_swap_compl _ ?_ z,
      Equiv.Perm.firstReturn_mul_swap_compl _ (M.rot_eq_self a ha) y]
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyb.symm hab.symm, M.rot_eq_self b hb]
  · ext u
    show (M.insertEdge a b y z ha hb hab hy hz).rev.firstReturn _ u = M.rev u
    rw [firstReturn_rev_apply, hkeep]
    by_cases hua : u = a
    · subst hua
      simp [ha]
    by_cases hub : u = b
    · subst hub
      simp [hb]
    have h1 : M.rev u ≠ a := fun h' => hua (by rw [← M.rev_rev u, h', ha])
    have h2 : M.rev u ≠ b := fun h' => hub (by rw [← M.rev_rev u, h', hb])
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, hua, hub, not_false_eq_true,
      and_self, ↓reduceIte]
    show (Equiv.swap a b) (M.rev u) = M.rev u
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

open scoped Classical in
omit [Finite D] in
private theorem swap_three {p q c d : D} (hpq : p ≠ q) (hpc : p ≠ c) (hpd : p ≠ d) (hqc : q ≠ c) (hqd : q ≠ d)
    (hcd : c ≠ d) :
    Equiv.swap p c * Equiv.swap q d * Equiv.swap c d = Equiv.swap p q * Equiv.swap p c * Equiv.swap q d := by
  have h1 := hpq.symm
  have h2 := hpc.symm
  have h3 := hpd.symm
  have h4 := hqc.symm
  have h5 := hqd.symm
  have h6 := hcd.symm
  ext v
  simp only [Equiv.Perm.mul_apply]
  by_cases hvc : v = c
  · subst hvc
    simp [Equiv.swap_apply_def, *]
  by_cases hvd : v = d
  · subst hvd
    simp [Equiv.swap_apply_def, *]
  by_cases hvp : v = p
  · subst hvp
    simp [Equiv.swap_apply_def, *]
  by_cases hvq : v = q
  · subst hvq
    simp [Equiv.swap_apply_def, *]
  simp [Equiv.swap_apply_def, *]

open scoped Classical in
omit [Finite D] in
private theorem swap_rev_apply' {p q w : D} (hq : M.rev q = q) :
    Equiv.swap p q (M.rev w) = M.rev (Equiv.swap (M.rev p) q w) := by
  by_cases h1 : w = M.rev p
  · subst h1
    simp [M.rev_rev, hq]
  by_cases h2 : w = q
  · subst h2
    simp [M.rev_rev, hq]
  have h1' : M.rev w ≠ p := fun h => h1 (by rw [← h, M.rev_rev])
  have h2' : M.rev w ≠ q := fun h => h2 (by rw [← M.rev_rev w, h, hq])
  rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]

open scoped Classical in
omit [Finite D] in
private theorem face_insertEdge {hy : y ∈ M.darts ∨ y = a} {hz : z ∈ M.darts ∨ z = b} :
    (M.insertEdge a b y z ha hb hab hy hz).face =
      M.face * Equiv.swap (M.rev y) a * Equiv.swap (M.rev z) b * Equiv.swap a b := by
  ext u
  show M.rot (Equiv.swap y a (Equiv.swap z b (Equiv.swap a b (M.rev u)))) =
    M.rot (M.rev (Equiv.swap (M.rev y) a (Equiv.swap (M.rev z) b (Equiv.swap a b u))))
  rw [swap_rev_apply' hb, ha, swap_rev_apply' hb, swap_rev_apply' ha]

/-- Inserting an edge in two corners of one face, or with a new end, keeps the Euler genus. The corner after `y` lies
on the face of `rev y`. -/
theorem eulerGenus_insertEdge {hy : y ∈ M.darts ∨ y = a} {hz : z ∈ M.darts ∨ z = b}
    (hyz : y = a ∨ z = b ∨ M.SameFace (M.rev y) (M.rev z)) :
    (M.insertEdge a b y z ha hb hab hy hz).eulerGenus = M.eulerGenus := by
  classical
  set N := M.insertEdge a b y z ha hb hab hy hz with hN
  have hNa : a ∈ N.darts := by
    rw [hN, darts_insertEdge]
    exact Set.mem_insert a _
  have hNrev : N.rev a = b := by
    show (Equiv.swap a b * M.rev) a = b
    rw [Equiv.Perm.mul_apply, ha, Equiv.swap_apply_left]
  have h := eulerGenus_delete_one (M := N) hNa
  rw [hN, delete_insertEdge, ← hN] at h
  suffices hs : ¬ (N.SameFace a (N.rev a) ∧ ¬ N.IsBridge a) by
    simp only [hs, ↓reduceIte, add_zero] at h
    exact h.symm
  rintro ⟨hsf, hnb⟩
  have hza : z ≠ a := by
    rcases hz with hz | rfl
    exacts [ne_of_mem_darts hz ha, hab.symm]
  have hyb : y ≠ b := by
    rcases hy with hy | rfl
    exacts [ne_of_mem_darts hy hb, hab]
  by_cases hya : y = a
  · apply hnb
    apply isBridge_of_rot_eq hNa
    left
    show M.rot (Equiv.swap y a (Equiv.swap z b a)) = a
    rw [Equiv.swap_apply_of_ne_of_ne hza.symm hab, Equiv.swap_apply_right, hya, M.rot_eq_self a ha]
  by_cases hzb : z = b
  · apply hnb
    apply isBridge_of_rot_eq hNa
    right
    rw [hNrev]
    show M.rot (Equiv.swap y a (Equiv.swap z b b)) = b
    rw [Equiv.swap_apply_right, hzb, Equiv.swap_apply_of_ne_of_ne hyb.symm hab.symm, M.rot_eq_self b hb]
  have hyd : y ∈ M.darts := hy.resolve_right hya
  have hzd : z ∈ M.darts := hz.resolve_right hzb
  have hf : M.SameFace (M.rev y) (M.rev z) := (hyz.resolve_left hya).resolve_left hzb
  rw [hNrev] at hsf
  unfold SameFace at hsf
  rw [hN, face_insertEdge] at hsf
  have hya' : M.rev y ≠ a := ne_of_mem_darts (rev_mem_darts_iff.2 hyd) ha
  have hyb' : M.rev y ≠ b := ne_of_mem_darts (rev_mem_darts_iff.2 hyd) hb
  have hzb' : M.rev z ≠ b := ne_of_mem_darts (rev_mem_darts_iff.2 hzd) hb
  have hfa : M.face a = a := by
    show M.rot (M.rev a) = a
    rw [ha, M.rot_eq_self a ha]
  have hfb : M.face b = b := by
    show M.rot (M.rev b) = b
    rw [hb, M.rot_eq_self b hb]
  have h1 : ¬ M.face.SameCycle (M.rev y) a := fun h => hya' (h.eq_of_right hfa)
  have hτ1 := Equiv.Perm.sameCycle_mul_swap_iff_of_not_sameCycle h1
  have h2 : ¬ (M.face * Equiv.swap (M.rev y) a).SameCycle (M.rev z) b := by
    rw [hτ1]
    have hb1 : ¬ M.face.SameCycle b (M.rev y) := fun h => hyb' (h.eq_of_left hfb).symm
    have hb2 : ¬ M.face.SameCycle b a := fun h => hab (h.eq_of_left hfb).symm
    have hb3 : ¬ M.face.SameCycle (M.rev z) b := fun h => hzb' (h.eq_of_right hfb)
    tauto
  have h3 : (M.face * Equiv.swap (M.rev y) a * Equiv.swap (M.rev z) b).SameCycle a b := by
    rw [Equiv.Perm.sameCycle_mul_swap_iff_of_not_sameCycle h2]
    refine Or.inr ⟨Or.inl ?_, Or.inr (Equiv.Perm.SameCycle.refl _ _)⟩
    rw [hτ1]
    exact Or.inr ⟨Or.inr (Equiv.Perm.SameCycle.refl _ _), Or.inl hf.symm⟩
  exact Equiv.Perm.not_sameCycle_mul_swap hab h3 hsf

theorem isPlanar_insertEdge {hy : y ∈ M.darts ∨ y = a} {hz : z ∈ M.darts ∨ z = b} (hM : M.IsPlanar)
    (hyz : y = a ∨ z = b ∨ M.SameFace (M.rev y) (M.rev z)) :
    (M.insertEdge a b y z ha hb hab hy hz).IsPlanar := by
  rw [isPlanar_iff_eulerGenus_eq_zero] at hM ⊢
  rw [eulerGenus_insertEdge hyz, hM]

/-- Inserting an edge in two distinct corners of one face splits it: `a` joins the darts from `rot z` to `rev y`, and
`b` those from `rot y` to `rev z`; the other faces stay. -/
theorem sameFace_insertEdge_iff (hy : y ∈ M.darts) (hz : z ∈ M.darts) (hyz : y ≠ z)
    (hf : M.SameFace (M.rev y) (M.rev z)) {u w : D} (hu : u ∈ M.darts) (hw : w ∈ M.darts) :
    (M.insertEdge a b y z ha hb hab (Or.inl hy) (Or.inl hz)).SameFace u w ↔
      (M.SameFace u w ∧ ¬ M.SameFace (M.rev y) u) ∨
      (u ∈ M.face.between (M.rev z) (M.rot y) ∧ w ∈ M.face.between (M.rev z) (M.rot y)) ∨
      (u ∈ M.face.between (M.rev y) (M.rot z) ∧ w ∈ M.face.between (M.rev y) (M.rot z)) := by
  classical
  have hne : M.rev y ≠ M.rev z := fun h => hyz (M.rev.injective h)
  have hya' : M.rev y ≠ a := ne_of_mem_darts (rev_mem_darts_iff.2 hy) ha
  have hyb' : M.rev y ≠ b := ne_of_mem_darts (rev_mem_darts_iff.2 hy) hb
  have hza' : M.rev z ≠ a := ne_of_mem_darts (rev_mem_darts_iff.2 hz) ha
  have hzb' : M.rev z ≠ b := ne_of_mem_darts (rev_mem_darts_iff.2 hz) hb
  have hface : (M.insertEdge a b y z ha hb hab (Or.inl hy) (Or.inl hz)).face =
      M.face * Equiv.swap (M.rev y) (M.rev z) * Equiv.swap (M.rev y) a * Equiv.swap (M.rev z) b := by
    rw [face_insertEdge]
    calc M.face * Equiv.swap (M.rev y) a * Equiv.swap (M.rev z) b * Equiv.swap a b
        = M.face * (Equiv.swap (M.rev y) a * Equiv.swap (M.rev z) b * Equiv.swap a b) := by
          simp only [mul_assoc]
      _ = M.face * (Equiv.swap (M.rev y) (M.rev z) * Equiv.swap (M.rev y) a * Equiv.swap (M.rev z) b) := by
          rw [swap_three hne hya' hyb' hza' hzb' hab]
      _ = _ := by simp only [mul_assoc]
  have hσa : (M.face * Equiv.swap (M.rev y) (M.rev z)) a = a := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hya'.symm hza'.symm]
    show M.rot (M.rev a) = a
    rw [ha, M.rot_eq_self a ha]
  have hσb : (M.face * Equiv.swap (M.rev y) (M.rev z) * Equiv.swap (M.rev y) a) b = b := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyb'.symm hab.symm, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hyb'.symm hzb'.symm]
    show M.rot (M.rev b) = b
    rw [hb, M.rot_eq_self b hb]
  unfold SameFace
  rw [hface, Equiv.Perm.sameCycle_mul_swap_iff_of_apply_eq hσb hzb' (ne_of_mem_darts hu hb)
      (ne_of_mem_darts hw hb),
    Equiv.Perm.sameCycle_mul_swap_iff_of_apply_eq hσa hya' (ne_of_mem_darts hu ha) (ne_of_mem_darts hw ha),
    Equiv.Perm.sameCycle_mul_swap_iff_of_sameCycle hne hf]
  have hroty : M.rot y = M.face (M.rev y) := by
    show _ = M.rot (M.rev (M.rev y))
    rw [M.rev_rev]
  have hrotz : M.rot z = M.face (M.rev z) := by
    show _ = M.rot (M.rev (M.rev z))
    rw [M.rev_rev]
  rw [hroty, hrotz]
  simp only [Equiv.Perm.mem_between_apply_iff hne hf.symm, Equiv.Perm.mem_between_apply_iff hne.symm hf]

omit [Finite D] in
theorem darts_splitVertex {hy : y ∈ M.darts} {hz : z ∈ M.darts} :
    (M.splitVertex a b y z ha hb hab hy hz).darts = insert a (insert b M.darts) :=
  M.setOf_swap_rev ha hb hab

open scoped Classical in
omit [Finite D] in
private theorem swap_four {y z a b : D} (hyz : y ≠ z) (hya : y ≠ a) (hyb : y ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (hab : a ≠ b) (v : D) :
    Equiv.swap y z (Equiv.swap z a (Equiv.swap y b (Equiv.swap a b v))) = Equiv.swap z a (Equiv.swap y b v) := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all

omit [Finite D] in
/-- Splitting a vertex is inserting an edge in the dual, across the face of the dual that is the vertex. -/
private theorem splitVertex_dual {hy : y ∈ M.darts} {hz : z ∈ M.darts} (hyz : y ≠ z) :
    (M.splitVertex a b y z ha hb hab hy hz).dual =
      M.dual.insertEdge a b (M.rev z) (M.rev y) (show M.dual.rev a = a from ha) (show M.dual.rev b = b from hb)
        hab (Or.inl (show M.rev z ∈ M.dual.darts from rev_mem_darts_iff.2 hz))
        (Or.inl (show M.rev y ∈ M.dual.darts from rev_mem_darts_iff.2 hy)) := by
  classical
  apply ext'
  · ext u
    show M.rot (Equiv.swap y z (Equiv.swap z a (Equiv.swap y b (Equiv.swap a b (M.rev u))))) =
      M.rot (M.rev (Equiv.swap (M.rev z) a (Equiv.swap (M.rev y) b u)))
    congr 1
    obtain ⟨v, rfl⟩ : ∃ v, u = M.rev v := ⟨M.rev u, (M.rev_rev u).symm⟩
    rw [M.rev_rev, swap_rev_apply' hb, M.rev_rev, swap_rev_apply' ha, M.rev_rev, M.rev_rev]
    exact swap_four hyz (ne_of_mem_darts hy ha) (ne_of_mem_darts hy hb) (ne_of_mem_darts hz ha)
      (ne_of_mem_darts hz hb) hab v
  · rfl

/-- Contracting the new edge gives back the map. -/
theorem contract_splitVertex {hy : y ∈ M.darts} {hz : z ∈ M.darts} (hyz : y ≠ z) :
    (M.splitVertex a b y z ha hb hab hy hz).contract {a} = M := by
  rw [contract_eq_dual_delete_dual, splitVertex_dual hyz, delete_insertEdge, dual_dual]

/-- Splitting a vertex keeps the faces, each with a new dart in a corner of the split. -/
theorem sameFace_splitVertex_iff {hy : y ∈ M.darts} {hz : z ∈ M.darts} (hyz : y ≠ z) {u w : D} (hu : u ∈ M.darts)
    (hw : w ∈ M.darts) :
    (M.splitVertex a b y z ha hb hab hy hz).SameFace u w ↔ M.SameFace u w := by
  have := sameFace_contract_iff (M := M.splitVertex a b y z ha hb hab hy hz) {a}
    (mem_keep_swap_rev ha hb rfl hu) (mem_keep_swap_rev ha hb rfl hw)
  rw [contract_splitVertex hyz] at this
  exact this.symm

/-- Splitting a vertex: the darts from `rot y` to `z` form one vertex, those from `rot z` to `y` the other, and the
other vertices stay. -/
theorem sameVertex_splitVertex_iff {hy : y ∈ M.darts} {hz : z ∈ M.darts} (hyz : y ≠ z) (hv : M.SameVertex y z)
    {u w : D} (hu : u ∈ M.darts) (hw : w ∈ M.darts) :
    (M.splitVertex a b y z ha hb hab hy hz).SameVertex u w ↔
      (M.SameVertex u w ∧ ¬ M.SameVertex y u) ∨
      (u ∈ M.rot.between y (M.rot z) ∧ w ∈ M.rot.between y (M.rot z)) ∨
      (u ∈ M.rot.between z (M.rot y) ∧ w ∈ M.rot.between z (M.rot y)) := by
  have e1 : (M.splitVertex a b y z ha hb hab hy hz).SameVertex u w ↔
      (M.splitVertex a b y z ha hb hab hy hz).dual.SameFace u w := sameFace_dual.symm
  have hf : M.dual.SameFace (M.dual.rev (M.rev z)) (M.dual.rev (M.rev y)) := by
    show M.dual.SameFace (M.rev (M.rev z)) (M.rev (M.rev y))
    rw [M.rev_rev, M.rev_rev, sameFace_dual]
    exact hv.symm
  rw [e1, splitVertex_dual hyz, sameFace_insertEdge_iff (M := M.dual) (y := M.rev z) (z := M.rev y)
    (rev_mem_darts_iff.2 hz) (rev_mem_darts_iff.2 hy) (fun h => hyz (M.rev.injective h).symm) hf hu hw]
  have e2 : ∀ c, M.dual.rev (M.rev c) = c := fun c => M.rev_rev c
  have e3 : ∀ c, M.dual.rot (M.rev c) = M.rot c := fun c => by
    show M.rot (M.rev (M.rev c)) = _
    rw [M.rev_rev]
  have e4 : M.SameVertex z u ↔ M.SameVertex y u := ⟨hv.trans, hv.symm.trans⟩
  rw [e2, e2, e3, e3, face_dual, sameFace_dual, sameFace_dual, e4]

/-- Splitting a vertex keeps the Euler genus. -/
theorem eulerGenus_splitVertex {hy : y ∈ M.darts} {hz : z ∈ M.darts} (hyz : y ≠ z) (hv : M.SameVertex y z) :
    (M.splitVertex a b y z ha hb hab hy hz).eulerGenus = M.eulerGenus := by
  have hf : M.dual.SameFace (M.dual.rev (M.rev z)) (M.dual.rev (M.rev y)) := by
    show M.dual.SameFace (M.rev (M.rev z)) (M.rev (M.rev y))
    rw [M.rev_rev, M.rev_rev, sameFace_dual]
    exact hv.symm
  rw [← eulerGenus_dual (M := M.splitVertex a b y z ha hb hab hy hz), splitVertex_dual hyz,
    eulerGenus_insertEdge (M := M.dual) (y := M.rev z) (z := M.rev y) (Or.inr (Or.inr hf)), eulerGenus_dual]

theorem isPlanar_splitVertex {hy : y ∈ M.darts} {hz : z ∈ M.darts} (hyz : y ≠ z) (hv : M.SameVertex y z)
    (hM : M.IsPlanar) : (M.splitVertex a b y z ha hb hab hy hz).IsPlanar := by
  rw [isPlanar_iff_eulerGenus_eq_zero] at hM ⊢
  rw [eulerGenus_splitVertex hyz hv, hM]

end Insert

end CombinatorialMap
