module

public import Nanuq.SplitsGraphs.Theorem34.ContractedSides
public import Nanuq.SplitsGraphs.Theorem34.Corners

/-!
# Theorem 34: the dart of a cycle in `dartGraph`

The vertices of `dartGraph` (`Nanuq.dartGraph`) on a cycle `C` of `N⁻` of size `m ≥ 4`, with its attachments
`b 0, …, b (m - 1)` in their order around it (`CycleOrder`), are read as the positions `0, …, 4(m - 3) - 1` along the
frontier of an `m`-dart: "Replace any `m`-cycle, `m ≥ 5`, with the frontier of an `m`-dart so that the point is at the
hybrid node and with the `m` cut edges incident to the cycle connected to the corners of the dart in the same circular
ordering as in the cycle" (lines 1572-1574).

* `Nanuq.T34.DartAt`: the vertex at the position `a`: the attachment `b i` at the corner `dartPos m i`, and the new
  vertex on the edge from `b i` to `b (i + 1)` at `a - dartPos m i` edges from `b i` between them.
* `Nanuq.T34.exists_dartAt`, `Nanuq.T34.DartAt.lt`, `Nanuq.T34.DartAt.eq_pos`, `Nanuq.T34.DartAt.eq`: each position
  has one vertex, and each vertex one position.
* `Nanuq.T34.DartAt.adj`: **the vertices at consecutive positions are adjacent**, the last one to the first.
* `Nanuq.T34.DartAt.adj_cases`: **these are all the neighbours of a vertex of the dart, but one**: the neighbour of the
  corner `b i` off the cycle. A new vertex has two neighbours (`Nanuq.DG.ncard_neighborSet_inr`), and `b i` three
  (`Nanuq.T34.ncard_neighborSet_attachment`).
* `Nanuq.T34.exists_dartAt_inr`: the new vertices on the edges of the cycle are on the dart.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.T34

/-! ### The positions of the corners -/

section Arith

variable {m : ℕ}

/-- The position of the next corner. -/
theorem dartPos_succ (i : ℕ) : dartPos m (i + 1) = dartPos m i + dartGap m i := Finset.sum_range_succ _ _

/-- The positions of the corners increase. -/
theorem dartPos_le_dartPos (h4 : 4 ≤ m) {i j : ℕ} (hij : i ≤ j) : dartPos m i ≤ dartPos m j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (dartPos_lt_dartPos h4 h).le
  · exact le_rfl

/-- **A position before the end lies between two consecutive corners.** -/
theorem exists_block (h4 : 4 ≤ m) {a : ℕ} (ha : a < dartPos m m) :
    ∃ i, i < m ∧ dartPos m i ≤ a ∧ a < dartPos m (i + 1) := by
  have hex : ∃ j, a < dartPos m (j + 1) := ⟨m, (dartPos_lt_dartPos h4 (Nat.lt_succ_self m)).trans' ha⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra hge
    push Not at hge
    have := Nat.find_min hex (show m - 1 < Nat.find hex by omega)
    rw [show m - 1 + 1 = m by omega] at this
    exact this ha
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      simp [dartPos]
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      omega

/-- The two consecutive corners around a position are unique. -/
theorem eq_of_block (h4 : 4 ≤ m) {i i' a : ℕ} (h₁ : dartPos m i ≤ a) (h₂ : a < dartPos m (i + 1))
    (h₁' : dartPos m i' ≤ a) (h₂' : a < dartPos m (i' + 1)) : i = i' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := dartPos_le_dartPos h4 (show i + 1 ≤ i' by omega)
    omega
  · have := dartPos_le_dartPos h4 (show i' + 1 ≤ i by omega)
    omega

/-- **The position after the last but one corner**, read around the frontier: the next corner, the point after the
last one. -/
theorem dartPos_add_dartGap_mod [NeZero m] (h4 : 4 ≤ m) (i : Fin m) :
    (dartPos m i + dartGap m i) % dartPos m m = dartPos m ((i + 1 : Fin m) : ℕ) := by
  rw [← dartPos_succ, Fin.val_add_one_of_neZero]
  have hi := i.isLt
  split_ifs with h
  · rw [h, Nat.mod_self]
    simp [dartPos]
  · exact Nat.mod_eq_of_lt (dartPos_lt_dartPos h4 (by omega))

/-- The frontier of an `m`-dart has at least four edges. -/
theorem four_le_dartPos (h4 : 4 ≤ m) : 4 ≤ dartPos m m := by
  rw [sum_dartGap h4]
  omega

/-- The position after `a` along the frontier, read around it. -/
private theorem mod_succ_eq {L a : ℕ} (ha : a < L) : (a + 1) % L = if a + 1 = L then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The position before `a` along the frontier, read around it. -/
private theorem mod_pred_eq {L a : ℕ} (ha : a < L) : (a + L - 1) % L = if a = 0 then L - 1 else a - 1 := by
  split_ifs with h
  · subst h
    rw [Nat.mod_eq_of_lt (by omega : 0 + L - 1 < L)]
    omega
  · rw [show a + L - 1 = (a - 1) + L by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

end Arith

/-! ### The vertices of the dart -/

section Dart

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : 2 ≤ Fintype.card X)
  {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m)
  {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t)
  {cv : Fin m → DG.CV N} (hcv : ∀ i, (cv i).1.1 = Quot.mk _ (b i))

/-- **The vertex of `dartGraph` at the position `a` along the dart of a cycle**, its attachments `cv i` in their
order around it: the attachment `cv i` at the corner `dartPos m i`, and the new vertex on the edge from `cv i` to
`cv (i + 1)` at `a - dartPos m i` edges from `cv i`. -/
def DartAt (hN : N.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) {m : ℕ} [NeZero m] (cv : Fin m → DG.CV N) (a : ℕ)
    (x : DartVertex hN hX) : Prop :=
  (∃ i : Fin m, a = dartPos m i ∧ x = Sum.inl (cv i)) ∨
    ∃ (i : Fin m) (p : DG.Mid (DG.CG N) (dartLength N)), x = Sum.inr p ∧ p.1.1 = s(cv i, cv (i + 1)) ∧
      a = dartPos m i + DG.posFrom p (cv i)

omit [DecidableEq X] [Fintype E] in
/-- `dartGraph` is the subdivision of `N_c^u` by the lengths `dartLength`. -/
theorem dartGraph_eq : dartGraph hN hX = DG.subdiv (DG.CG N) (dartLength N) := rfl

include hN hBin hLevel hC hm h4 hO hcv

omit [DecidableEq X] in
/-- The attachments are distinct vertices of `N_c^u`. -/
theorem cv_injective : Function.Injective cv := fun i j he =>
  DG.index_eq hN hBin hLevel hC hm h4 hO (hcv i) (he ▸ hcv j)

omit [DecidableEq X] in
/-- Consecutive attachments are adjacent. -/
theorem cv_adj (i : Fin m) : (DG.CG N).Adj (cv i) (cv (i + 1)) :=
  DG.adj_succ hN hBin hLevel hC hm h4 hO i (hcv i) (hcv (i + 1))

omit [DecidableEq X] in
/-- The edge between consecutive attachments is replaced by the gap of the dart. -/
theorem dartLength_cv (i : Fin m) : dartLength N s(cv i, cv (i + 1)) = dartGap m i :=
  dartLength_eq hN hBin hLevel hC hm h4 hO i (hcv i) (hcv (i + 1))

omit [DecidableEq X] in
/-- The edge between consecutive attachments determines them. -/
theorem eq_of_edge_eq {i j : Fin m} (he : s(cv i, cv (i + 1)) = s(cv j, cv (j + 1))) : i = j := by
  have hinj := cv_injective hN hBin hLevel hC hm h4 hO hcv
  rcases Sym2.eq_iff.1 he with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · exact hinj h₁
  · have e₁ := hinj h₁
    have e₂ := hinj h₂
    subst e₁
    exact absurd e₂ (DG.fin_ne_of_three_le (by omega) (Or.inr (Or.inl rfl)) |>.symm)

omit [DecidableEq X] [Fintype E] hN hBin hLevel hC [NeZero m] hm h4 hO hcv in
/-- The positions of a new vertex from the two ends of its edge add up to its length. -/
theorem posFrom_add_posFrom_of_eq (p : DG.Mid (DG.CG N) (dartLength N)) {u w : DG.CV N} (hp : p.1.1 = s(u, w)) :
    DG.posFrom p u + DG.posFrom p w = dartLength N p.1.1 := by
  have hout : s((Quot.out p.1.1).1, (Quot.out p.1.1).2) = s(u, w) := (DG.out_eq _).trans hp
  have hsum := DG.posFrom_add_posFrom p
  rcases Sym2.eq_iff.1 hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rwa [h₁, h₂] at hsum
  · rw [h₁, h₂] at hsum
    omega

omit [DecidableEq X] in
/-- **A vertex of the dart is before the end.** -/
theorem DartAt.lt {a : ℕ} {x : DartVertex hN hX} (hx : DartAt hN hX cv a x) : a < dartPos m m := by
  rcases hx with ⟨i, rfl, -⟩ | ⟨i, p, -, hp, rfl⟩
  · exact dartPos_lt_dartPos h4 i.isLt
  · have hlt := DG.posFrom_lt p (cv i)
    rw [hp, dartLength_cv hN hBin hLevel hC hm h4 hO hcv i] at hlt
    have := dartPos_le_dartPos h4 (show i.val + 1 ≤ m by omega)
    rw [dartPos_succ] at this
    omega

omit [DecidableEq X] in
/-- A new vertex of the dart is strictly between two consecutive corners. -/
private theorem DartAt.between {i : Fin m} {p : DG.Mid (DG.CG N) (dartLength N)} (hp : p.1.1 = s(cv i, cv (i + 1))) :
    dartPos m i < dartPos m i + DG.posFrom p (cv i) ∧ dartPos m i + DG.posFrom p (cv i) < dartPos m (i.val + 1) := by
  have hpos := DG.posFrom_pos p (cv i)
  have hlt := DG.posFrom_lt p (cv i)
  rw [hp, dartLength_cv hN hBin hLevel hC hm h4 hO hcv i] at hlt
  rw [dartPos_succ]
  omega

omit [DecidableEq X] in
/-- **A vertex of the dart has one position.** -/
theorem DartAt.eq_pos {a a' : ℕ} {x : DartVertex hN hX} (hx : DartAt hN hX cv a x) (hx' : DartAt hN hX cv a' x) :
    a = a' := by
  rcases hx with ⟨i, rfl, rfl⟩ | ⟨i, p, rfl, hp, rfl⟩ <;> rcases hx' with ⟨i', rfl, he⟩ | ⟨i', p', he, hp', rfl⟩
  · rw [cv_injective hN hBin hLevel hC hm h4 hO hcv (Sum.inl.inj he)]
  · exact absurd he (by simp)
  · exact absurd he (by simp)
  · obtain rfl := Sum.inr.inj he
    rw [eq_of_edge_eq hN hBin hLevel hC hm h4 hO hcv (hp.symm.trans hp')]

omit [DecidableEq X] in
/-- **A position has one vertex of the dart.** -/
theorem DartAt.eq {a : ℕ} {x y : DartVertex hN hX} (hx : DartAt hN hX cv a x) (hy : DartAt hN hX cv a y) : x = y := by
  rcases hx with ⟨i, rfl, rfl⟩ | ⟨i, p, rfl, hp, rfl⟩ <;> rcases hy with ⟨i', he, rfl⟩ | ⟨i', p', rfl, hp', he⟩
  · have hmono : StrictMono (dartPos m) := fun _ _ hij => dartPos_lt_dartPos h4 hij
    rw [Fin.ext (hmono.injective he)]
  · exfalso
    obtain ⟨h₁, h₂⟩ := DartAt.between hN hBin hLevel hC hm h4 hO hcv hp'
    by_cases hii : i.val ≤ i'.val
    · have := dartPos_le_dartPos h4 hii
      omega
    · have := dartPos_le_dartPos h4 (show i'.val + 1 ≤ i.val by omega)
      omega
  · exfalso
    obtain ⟨h₁, h₂⟩ := DartAt.between hN hBin hLevel hC hm h4 hO hcv hp
    by_cases hii : i'.val ≤ i.val
    · have := dartPos_le_dartPos h4 hii
      omega
    · have := dartPos_le_dartPos h4 (show i.val + 1 ≤ i'.val by omega)
      omega
  · have hb := DartAt.between hN hBin hLevel hC hm h4 hO hcv hp
    have hb' := DartAt.between hN hBin hLevel hC hm h4 hO hcv hp'
    have hii : i = i' := Fin.ext (eq_of_block h4 hb.1.le hb.2 (he ▸ hb'.1.le) (he ▸ hb'.2))
    subst hii
    have hk : DG.posFrom p (cv i) = DG.posFrom p' (cv i) := by omega
    rw [DG.eq_of_posFrom_eq (hp.trans hp'.symm) hk]

omit [DecidableEq X] in
/-- **Each position before the end has a vertex of the dart**: a corner, or a new vertex on the edge between the
corners around it (`Nanuq.DG.exists_posFrom_eq`). -/
theorem exists_dartAt {a : ℕ} (ha : a < dartPos m m) : ∃ x, DartAt hN hX cv a x := by
  obtain ⟨i, hi, h₁, h₂⟩ := exists_block h4 ha
  let i' : Fin m := ⟨i, hi⟩
  by_cases hai : a = dartPos m i
  · exact ⟨Sum.inl (cv i'), Or.inl ⟨i', hai, rfl⟩⟩
  · have hlen : dartLength N s(cv i', cv (i' + 1)) = dartGap m i := dartLength_cv hN hBin hLevel hC hm h4 hO hcv i'
    rw [dartPos_succ] at h₂
    obtain ⟨p, hp, hk⟩ := DG.exists_posFrom_eq (len := dartLength N)
      ((DG.CG N).mem_edgeSet.2 (cv_adj hN hBin hLevel hC hm h4 hO hcv i')) (cv i') (k := a - dartPos m i) (by omega)
      (by rw [hlen]; omega)
    exact ⟨Sum.inr p, Or.inr ⟨i', p, rfl, hp, by rw [hk]; show a = dartPos m i + (a - dartPos m i); omega⟩⟩

omit [DecidableEq X] in
/-- **Vertices of the dart at consecutive positions are adjacent**, the last one to the first. -/
theorem DartAt.adj {a : ℕ} {x y : DartVertex hN hX} (hx : DartAt hN hX cv a x)
    (hy : DartAt hN hX cv ((a + 1) % dartPos m m) y) : (dartGraph hN hX).Adj x y := by
  have hL := hx.lt hN hBin hLevel hX hC hm h4 hO hcv
  rw [dartGraph_eq]
  rcases hx with ⟨i, rfl, rfl⟩ | ⟨i, p, rfl, hp, rfl⟩
  · -- at a corner
    by_cases hg : dartGap m i = 1
    · have hy' : DartAt hN hX cv ((dartPos m i + 1) % dartPos m m) (Sum.inl (cv (i + 1))) := by
        refine Or.inl ⟨i + 1, ?_, rfl⟩
        rw [← hg]
        exact dartPos_add_dartGap_mod h4 i
      rw [hy.eq hN hBin hLevel hX hC hm h4 hO hcv hy']
      exact DG.adj_inl_inl.2 ⟨cv_adj hN hBin hLevel hC hm h4 hO hcv i,
        by rw [dartLength_cv hN hBin hLevel hC hm h4 hO hcv i, hg]⟩
    · have hg1 := DG.one_le_dartGap h4 i
      have hlen := dartLength_cv hN hBin hLevel hC hm h4 hO hcv i
      obtain ⟨q, hq, hk⟩ := DG.exists_posFrom_eq (len := dartLength N)
        ((DG.CG N).mem_edgeSet.2 (cv_adj hN hBin hLevel hC hm h4 hO hcv i)) (cv i) (k := 1) one_pos
        (by rw [hlen]; omega)
      have hmod : (dartPos m i + 1) % dartPos m m = dartPos m i + 1 := by
        refine Nat.mod_eq_of_lt (lt_of_lt_of_le ?_ (dartPos_le_dartPos h4 (show i.val + 1 ≤ m by omega)))
        rw [dartPos_succ]
        omega
      have hy' : DartAt hN hX cv ((dartPos m i + 1) % dartPos m m) (Sum.inr q) :=
        Or.inr ⟨i, q, rfl, hq, by rw [hmod, hk]⟩
      rw [hy.eq hN hBin hLevel hX hC hm h4 hO hcv hy']
      exact DG.adj_inl_inr.2 ⟨by rw [hq]; exact Sym2.mem_mk_left _ _, hk⟩
  · -- at a new vertex
    have hpos := DG.posFrom_pos p (cv i)
    have hlt := DG.posFrom_lt p (cv i)
    have hlen := dartLength_cv hN hBin hLevel hC hm h4 hO hcv i
    rw [hp, hlen] at hlt
    by_cases hk : DG.posFrom p (cv i) + 1 = dartGap m i
    · have hy' : DartAt hN hX cv ((dartPos m i + DG.posFrom p (cv i) + 1) % dartPos m m)
          (Sum.inl (cv (i + 1))) := by
        refine Or.inl ⟨i + 1, ?_, rfl⟩
        rw [add_assoc, hk]
        exact dartPos_add_dartGap_mod h4 i
      rw [hy.eq hN hBin hLevel hX hC hm h4 hO hcv hy']
      have hsum := posFrom_add_posFrom_of_eq p hp
      rw [hp, hlen] at hsum
      refine (DG.adj_inl_inr.2 ⟨by rw [hp]; exact Sym2.mem_mk_right _ _, by omega⟩).symm
    · have hlen' : DG.posFrom p (cv i) + 1 < dartLength N s(cv i, cv (i + 1)) := by
        rw [hlen]
        omega
      obtain ⟨q, hq, hk'⟩ := DG.exists_posFrom_eq (len := dartLength N)
        ((DG.CG N).mem_edgeSet.2 (cv_adj hN hBin hLevel hC hm h4 hO hcv i)) (cv i) (k := DG.posFrom p (cv i) + 1)
        (by omega) hlen'
      have hmod : (dartPos m i + DG.posFrom p (cv i) + 1) % dartPos m m = dartPos m i + DG.posFrom p (cv i) + 1 := by
        refine Nat.mod_eq_of_lt (lt_of_lt_of_le ?_ (dartPos_le_dartPos h4 (show i.val + 1 ≤ m by omega)))
        rw [dartPos_succ]
        omega
      have hy' : DartAt hN hX cv ((dartPos m i + DG.posFrom p (cv i) + 1) % dartPos m m) (Sum.inr q) :=
        Or.inr ⟨i, q, rfl, hq, by rw [hmod, hk', add_assoc]⟩
      rw [hy.eq hN hBin hLevel hX hC hm h4 hO hcv hy']
      exact (DG.adj_inr_inr_iff (cv i)).2 ⟨hp.trans hq.symm, Or.inl hk'⟩

omit [DecidableEq X] in
/-- **The new vertices on the edges of the cycle are on the dart.** -/
theorem exists_dartAt_inr (p : DG.Mid (DG.CG N) (dartLength N)) {j : Fin m} {w : DG.CV N}
    (hp : p.1.1 = s(cv j, w)) (hw : (DG.CB N).Adj (cv j) w) : ∃ a, DartAt hN hX cv a (Sum.inr p) := by
  rcases (DG.chainAdj_iff hN hBin hLevel hC hm h4 hO j (hcv j) w).1 hw with h₁ | h₁
  · obtain rfl : w = cv (j + 1) := DG.eq_of_val_eq (h₁.trans (hcv _).symm)
    exact ⟨_, Or.inr ⟨j, p, rfl, hp, rfl⟩⟩
  · obtain rfl : w = cv (j - 1) := DG.eq_of_val_eq (h₁.trans (hcv _).symm)
    refine ⟨_, Or.inr ⟨j - 1, p, rfl, ?_, rfl⟩⟩
    rw [hp, sub_add_cancel, Sym2.eq_swap]

omit [DecidableEq X] in
/-- **The neighbours of a vertex of the dart** are the vertices at the next and the previous positions, and, at the
corner `cv i`, its neighbour off the cycle. Both neighbours on the dart are adjacent to it (`DartAt.adj`), distinct
since the frontier has four edges at least; a new vertex has two neighbours (`Nanuq.DG.ncard_neighborSet_inr`), and
the corner `cv i` has three (`Nanuq.T34.ncard_neighborSet_attachment`), its neighbour off the cycle being on no
position, joined to it by a bridge. -/
theorem DartAt.adj_cases {a : ℕ} {x y : DartVertex hN hX} (hx : DartAt hN hX cv a x)
    (hxy : (dartGraph hN hX).Adj x y) :
    (∃ a', DartAt hN hX cv a' y ∧ (a' = (a + 1) % dartPos m m ∨ a = (a' + 1) % dartPos m m)) ∨
      ∃ i, x = Sum.inl (cv i) ∧ ∃ v, y = Sum.inl v ∧ (DG.CG N).Adj (cv i) v ∧ ¬ (DG.CB N).Adj (cv i) v := by
  have ha := hx.lt hN hBin hLevel hX hC hm h4 hO hcv
  set L := dartPos m m with hLdef
  have hL4 : 4 ≤ L := four_le_dartPos h4
  -- the next and the previous vertices
  obtain ⟨y₁, hy₁⟩ := exists_dartAt hN hBin hLevel hX hC hm h4 hO hcv (Nat.mod_lt (a + 1) (by omega : 0 < L))
  obtain ⟨y₂, hy₂⟩ := exists_dartAt hN hBin hLevel hX hC hm h4 hO hcv (Nat.mod_lt (a + L - 1) (by omega : 0 < L))
  have hprev : ((a + L - 1) % L + 1) % L = a := by
    rw [mod_pred_eq ha]
    split_ifs with h
    · rw [show L - 1 + 1 = L by omega, Nat.mod_self, h]
    · rw [show a - 1 + 1 = a by omega]
      exact Nat.mod_eq_of_lt ha
  have h₁ : (dartGraph hN hX).Adj x y₁ := hx.adj hN hBin hLevel hX hC hm h4 hO hcv hy₁
  have h₂ : (dartGraph hN hX).Adj x y₂ := (hy₂.adj hN hBin hLevel hX hC hm h4 hO hcv (by rw [hprev]; exact hx)).symm
  have h12 : y₁ ≠ y₂ := by
    intro he
    have := hy₁.eq_pos hN hBin hLevel hX hC hm h4 hO hcv (he ▸ hy₂)
    rw [mod_succ_eq ha, mod_pred_eq ha] at this
    split_ifs at this <;> omega
  have hsub₁₂ : ({y₁, y₂} : Set (DartVertex hN hX)) ⊆ (dartGraph hN hX).neighborSet x := by
    rintro z (rfl | rfl)
    · exact h₁
    · exact h₂
  have hleft : y ∈ ({y₁, y₂} : Set (DartVertex hN hX)) →
      ∃ a', DartAt hN hX cv a' y ∧ (a' = (a + 1) % L ∨ a = (a' + 1) % L) := by
    rintro (rfl | rfl)
    · exact ⟨_, hy₁, Or.inl rfl⟩
    · exact ⟨_, hy₂, Or.inr hprev.symm⟩
  rcases hx with ⟨i, rfl, rfl⟩ | ⟨i, p, rfl, -, -⟩
  · -- at a corner: three neighbours
    obtain ⟨v, hv, hvb⟩ := exists_pendant hN hBin hLevel hC hm h4 hO hX i (hcv i)
    have h₃ : (dartGraph hN hX).Adj (Sum.inl (cv i)) (Sum.inl v) := by
      rw [dartGraph_eq]
      exact DG.adj_inl_inl.2 ⟨hv, by rw [DG.dartLength_of_not_chainAdj hN hBin hLevel hvb]⟩
    -- the neighbour off the cycle is on no position
    have hoff : ∀ a' z, DartAt hN hX cv a' z → z ≠ Sum.inl v := by
      rintro a' z (⟨j, -, rfl⟩ | ⟨j, q, rfl, -, -⟩) he
      · obtain rfl := Sum.inl.inj he
        have hbr := (isBridge_iff_not_chainAdj hN hBin hLevel hX hv).2 hvb
        have hr : (blobGraph (DG.CG N)).Reachable (cv i) (cv j) := by
          rw [blobGraph_CG hN hBin hLevel hX]
          exact (DG.reachable_iff hN hBin hLevel hC hm h4 hO i (hcv i) (cv j)).2 ⟨j, hcv j⟩
        exact SimpleGraph.isBridge_iff.1 hbr (reachable_deleteEdges_of_blob hbr hr)
      · exact absurd he (by simp)
    have hcard : ({y₁, y₂, Sum.inl v} : Set (DartVertex hN hX)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, hoff _ _ hy₁]), Set.ncard_pair (hoff _ _ hy₂)]
    have hsub : ({y₁, y₂, Sum.inl v} : Set (DartVertex hN hX)) ⊆ (dartGraph hN hX).neighborSet (Sum.inl (cv i)) := by
      rintro z (rfl | rfl | rfl)
      · exact h₁
      · exact h₂
      · exact h₃
    have hn : ((dartGraph hN hX).neighborSet (Sum.inl (cv i))).ncard = 3 := by
      rw [dartGraph_eq]
      exact (DG.ncard_neighborSet_inl (G := DG.CG N) (len := dartLength N) (cv i)).trans
        (ncard_neighborSet_attachment hN hBin hLevel hC hm h4 hO hX i (hcv i))
    have heq := Set.eq_of_subset_of_ncard_le hsub (le_of_eq (hn.trans hcard.symm))
      (Set.finite_of_ncard_ne_zero (fun h0 => by have := hn.symm.trans h0; omega))
    have hy : y ∈ ({y₁, y₂, Sum.inl v} : Set (DartVertex hN hX)) := heq ▸ hxy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl ⟨_, hy₁, Or.inl rfl⟩
    · exact Or.inl ⟨_, hy₂, Or.inr hprev.symm⟩
    · exact Or.inr ⟨i, rfl, v, rfl, hv, hvb⟩
  · -- at a new vertex: two neighbours
    have hn : ((dartGraph hN hX).neighborSet (Sum.inr p)).ncard = 2 := by
      rw [dartGraph_eq]
      exact DG.ncard_neighborSet_inr p
    have heq := Set.eq_of_subset_of_ncard_le hsub₁₂ (le_of_eq (hn.trans (Set.ncard_pair h12).symm))
      (Set.finite_of_ncard_ne_zero (fun h0 => by have := hn.symm.trans h0; omega))
    exact Or.inl (hleft (heq ▸ hxy))

end Dart

end Nanuq.T34
