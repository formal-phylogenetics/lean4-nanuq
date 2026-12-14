module

public import Nanuq.Basic.Planar.RotationSystem
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Facial walks

The darts of a face of a rotation system, in the order of the face permutation, form a closed walk of the graph, its
facial walk (Mohar, Thomassen, *Graphs on Surfaces*, Chapter 3, the face traversal procedure). In a planar rotation
system of a 2-connected graph every facial walk is a cycle. A closed walk crosses a set of vertices as often outwards
as inwards, and a walk between a vertex of the set and a vertex outside it crosses it; read on facial walks, these say
that a cut separating two vertices of a face has a dart on that face, and has an even number of them.

## Main definitions

* `SimpleGraph.RotationSystem.faceWalk d`: the facial walk of the face of `d`, from the tail of `d`.

## Main results

* `darts_faceWalk`, `mem_darts_faceWalk_iff`: its darts are those of the face, in order.
* `isCycle_faceWalk`: in a planar rotation system of a 2-connected graph, facial walks are cycles.
* `SimpleGraph.Walk.countP_darts_out_eq_in`: a closed walk leaves a set of vertices as often as it enters it.
* `exists_sameFace_fst_mem_snd_notMem`, `ncard_sameFace_out_eq_in`: the same on a face of a rotation system.
-/

@[expose] public noncomputable section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

open scoped Classical in
/-- Along a walk from `u` to `w`, the darts leaving `S`, with `w` if it lies in `S`, are as many as the darts entering
`S`, with `u` if it lies in `S`. -/
private theorem Walk.countP_darts_out_add {u w : V} (p : G.Walk u w) (S : Set V) :
    p.darts.countP (fun d => decide (d.fst ∈ S ∧ d.snd ∉ S)) + (if w ∈ S then 1 else 0) =
      p.darts.countP (fun d => decide (d.fst ∉ S ∧ d.snd ∈ S)) + (if u ∈ S then 1 else 0) := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    simp only [Walk.darts_cons, List.countP_cons]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv] at ih ⊢ <;> omega

open scoped Classical in
/-- A closed walk leaves a set of vertices as often as it enters it. -/
theorem Walk.countP_darts_out_eq_in {u : V} (p : G.Walk u u) (S : Set V) :
    p.darts.countP (fun d => decide (d.fst ∈ S ∧ d.snd ∉ S)) =
      p.darts.countP (fun d => decide (d.fst ∉ S ∧ d.snd ∈ S)) := by
  have h := Walk.countP_darts_out_add p S
  omega

namespace RotationSystem

variable (R : G.RotationSystem)

/-- The walk along the darts `x, φ x, …, φ^(n-1) x` of the face permutation `φ`, from the tail of `x` to the tail of
`φ^n x`. -/
def faceWalkAux : (n : ℕ) → (x : G.Dart) → G.Walk x.fst ((⇑R.toMap.face)^[n] x).fst
  | 0, _ => Walk.nil
  | n + 1, x => Walk.cons x.adj ((faceWalkAux n (R.toMap.face x)).copy (R.fst_face_toMap x) rfl)

/-- The facial walk of the face of `d`: the closed walk along the darts `d, φ d, φ² d, …` of its face, once around. -/
def faceWalk (d : G.Dart) : G.Walk d.fst d.fst :=
  (R.faceWalkAux (Function.minimalPeriod R.toMap.face d) d).copy rfl
    (congrArg (fun x : G.Dart => x.fst) Function.iterate_minimalPeriod)

/-- The darts of `faceWalkAux n x` are `x, φ x, …, φ^(n-1) x`. -/
private theorem darts_faceWalkAux (n : ℕ) (x : G.Dart) :
    (R.faceWalkAux n x).darts = (List.range n).map fun i => (⇑R.toMap.face)^[i] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [faceWalkAux, Walk.darts_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact (Walk.darts_copy _ _ _).trans (ih _)

variable [Finite V]

/-- Every dart lies on a cycle of the face permutation, of positive length. -/
private theorem minimalPeriod_face_pos (d : G.Dart) : 0 < Function.minimalPeriod R.toMap.face d := by
  apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos R.toMap.face)
  show (⇑R.toMap.face)^[orderOf R.toMap.face] d = d
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]

set_option linter.unusedSectionVars false in
/-- The darts of a facial walk are those of the face, in the order of the face permutation. -/
theorem darts_faceWalk (d : G.Dart) :
    (R.faceWalk d).darts =
      (List.range (Function.minimalPeriod R.toMap.face d)).map fun i => (⇑R.toMap.face)^[i] d := by
  rw [faceWalk, Walk.darts_copy, darts_faceWalkAux]

/-- The darts of the facial walk of `d` are the darts of the face of `d`. -/
theorem mem_darts_faceWalk_iff {d x : G.Dart} : x ∈ (R.faceWalk d).darts ↔ R.toMap.SameFace d x := by
  rw [darts_faceWalk, List.mem_map]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  · intro h
    obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    refine ⟨k % Function.minimalPeriod R.toMap.face d,
      List.mem_range.2 (Nat.mod_lt _ (R.minimalPeriod_face_pos d)), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.coe_pow]

/-- A facial walk passes through each dart of its face once. -/
private theorem nodup_darts_faceWalk (d : G.Dart) : (R.faceWalk d).darts.Nodup := by
  rw [darts_faceWalk]
  exact List.nodup_range.map_on fun i hi j hj h =>
    Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hj) h

/-! ### Facial walks of 2-connected planar rotation systems -/

/-- The map of `R` with two more points, fixed by the rotation and the reversal: room for the darts of a new edge. -/
private def extend : CombinatorialMap (G.Dart ⊕ Bool) where
  rot := Equiv.sumCongr R.rot (Equiv.refl Bool)
  rev := Equiv.sumCongr (Function.Involutive.toPerm Dart.symm Dart.symm_involutive) (Equiv.refl Bool)
  rev_rev := by rintro (x | x) <;> simp
  rot_eq_self := by
    rintro (x | x) h
    · exact absurd (Sum.inl_injective h) (Dart.symm_ne x)
    · rfl

omit [Finite V] in
/-- The darts of `R.extend` are those of `R`. -/
private theorem darts_extend : R.extend.darts = Set.range Sum.inl := by
  ext x
  rcases x with x | c
  · exact ⟨fun _ => ⟨x, rfl⟩, fun _ (h : Sum.inl x.symm = Sum.inl x) => Dart.symm_ne x (Sum.inl_injective h)⟩
  · exact ⟨fun h => absurd rfl h, fun ⟨_, h⟩ => absurd h Sum.inl_ne_inr⟩

omit [Finite V] in
/-- Pulled back to the darts of `R`, the map `R.extend` is the map of `R`. -/
private theorem comap_extend : R.extend.comap Sum.inl Sum.inl_injective R.darts_extend.le = R.toMap := by
  have hext : ∀ M₁ M₂ : CombinatorialMap G.Dart, M₁.rot = M₂.rot → M₁.rev = M₂.rev → M₁ = M₂ := by
    rintro ⟨⟩ ⟨⟩ h₁ h₂
    cases h₁
    cases h₂
    rfl
  refine hext _ _ (Equiv.ext fun x => Sum.inl_injective (β := Bool) ?_)
    (Equiv.ext fun x => Sum.inl_injective (β := Bool) ?_)
  · exact CombinatorialMap.apply_rot_comap x
  · exact CombinatorialMap.apply_rev_comap x

/-- `R.extend` is planar when `R` is. -/
private theorem isPlanar_extend (hR : R.IsPlanar) : R.extend.IsPlanar := by
  have h := CombinatorialMap.isPlanar_comap_iff (M := R.extend) (f := Sum.inl) (hf := Sum.inl_injective)
    (h := R.darts_extend.le)
  rw [R.comap_extend] at h
  exact h.1 hR

/-- The faces of `R.extend` are those of `R`. -/
private theorem sameFace_extend_iff {x y : G.Dart} :
    R.extend.SameFace (.inl x) (.inl y) ↔ R.toMap.SameFace x y := by
  have h := CombinatorialMap.sameFace_comap_iff (M := R.extend) (f := Sum.inl) (hf := Sum.inl_injective)
    (h := R.darts_extend.le) (x := x) (y := y)
  rw [R.comap_extend] at h
  exact h.symm

/-- The vertices of `R.extend` are those of `R`. -/
private theorem sameVertex_extend_iff {x y : G.Dart} :
    R.extend.SameVertex (.inl x) (.inl y) ↔ R.toMap.SameVertex x y := by
  have h := CombinatorialMap.sameVertex_comap_iff (M := R.extend) (f := Sum.inl) (hf := Sum.inl_injective)
    (h := R.darts_extend.le) (x := x) (y := y)
  rw [R.comap_extend] at h
  exact h.symm

omit [Finite V] in
/-- A 2-connected graph has no bridge: for an edge `uw` and a third vertex `t`, a path from `u` to `t` avoiding `w`
and a path from `t` to `w` avoiding `u` do not use `uw`. -/
private theorem not_isBridge_of_isTwoConnected (hG : G.IsTwoConnected) (u w : V) : ¬ G.IsBridge s(u, w) := by
  obtain ⟨⟨a, b, c, hab, hac, hbc⟩, -, hcut⟩ := hG
  intro hb
  rw [isBridge_iff] at hb
  by_cases huw : u = w
  · subst huw
    exact hb (Reachable.refl _)
  obtain ⟨t, htu, htw⟩ : ∃ t, t ≠ u ∧ t ≠ w := by
    by_contra! h
    have h' : ∀ t, t = u ∨ t = w := fun t => (eq_or_ne t u).elim Or.inl fun ht => Or.inr (h t ht)
    rcases h' a with h1 | h1 <;> rcases h' b with h2 | h2 <;> rcases h' c with h3 | h3 <;> simp_all
  have hadj : ∀ x, x = u ∨ x = w → ∀ {p q : V}, p ≠ x → q ≠ x → G.Adj p q →
      (G.deleteEdges {s(u, w)}).Adj p q := by
    intro x hx p q hp hq hpq
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hpq, ?_⟩
    rcases hx with rfl | rfl <;> tauto
  let f (x : V) (hx : x = u ∨ x = w) : G.induce {x}ᶜ →g G.deleteEdges {s(u, w)} :=
    ⟨Subtype.val, fun {p q} h => hadj x hx p.2 q.2 h⟩
  have r₁ : (G.deleteEdges {s(u, w)}).Reachable u t :=
    ((hcut w).preconnected ⟨u, huw⟩ ⟨t, htw⟩).map (f w (Or.inr rfl))
  have r₂ : (G.deleteEdges {s(u, w)}).Reachable t w :=
    ((hcut u).preconnected ⟨t, htu⟩ ⟨w, Ne.symm huw⟩).map (f u (Or.inl rfl))
  exact hb (r₁.trans r₂)

/-- Two distinct darts leaving a vertex `v` on one face of a planar rotation system: `G - v` is not connected.
Split `v` at the corners before the two darts (`CombinatorialMap.splitVertex`, in `R.extend`, which has room for the
new edge). The split keeps the genus and the faces (`CombinatorialMap.isPlanar_splitVertex`,
`CombinatorialMap.sameFace_splitVertex_iff`), and the two darts of the new edge lie on the face of the two darts, so
the new edge is a bridge of a planar map (`CombinatorialMap.isBridge_iff_sameFace`). A path in `G - v` from the head
of one dart to the head of the other would link the two ends of the new edge without it. -/
private theorem not_preconnected_of_sameFace (hR : R.IsPlanar) {x₁ x₂ : G.Dart} (hne : x₁ ≠ x₂)
    (hv : x₁.fst = x₂.fst) (hf : R.toMap.SameFace x₁ x₂) : ¬ (G.induce {x₁.fst}ᶜ).Preconnected := by
  classical
  intro hc
  set v := x₁.fst with hv_def
  set y₀ := R.rot.symm x₁
  set z₀ := R.rot.symm x₂
  have hy₀ : R.rot y₀ = x₁ := Equiv.apply_symm_apply _ _
  have hz₀ : R.rot z₀ = x₂ := Equiv.apply_symm_apply _ _
  have hfy : y₀.fst = v := by rw [← R.fst_rot y₀, hy₀]
  have hfz : z₀.fst = v := by rw [← R.fst_rot z₀, hz₀, ← hv]
  let a : G.Dart ⊕ Bool := .inr false
  let b : G.Dart ⊕ Bool := .inr true
  let y : G.Dart ⊕ Bool := .inl y₀
  let z : G.Dart ⊕ Bool := .inl z₀
  have hab : a ≠ b := fun h => Bool.false_ne_true (Sum.inr_injective h)
  have hyz : y ≠ z := fun h => hne (by rw [← hy₀, ← hz₀, Sum.inl_injective h])
  have hya : y ≠ a := Sum.inl_ne_inr
  have hsv : R.extend.SameVertex y z := R.sameVertex_extend_iff.2 ((R.isCycleOn v).2 hfy hfz)
  have hwd : ∀ w : G.Dart, (Sum.inl w : G.Dart ⊕ Bool) ∈ R.extend.darts := fun w => by
    rw [R.darts_extend]
    exact ⟨w, rfl⟩
  set S := R.extend.splitVertex a b y z rfl rfl hab (hwd y₀) (hwd z₀) with hS_def
  have hS : S.IsPlanar := CombinatorialMap.isPlanar_splitVertex hyz hsv (R.isPlanar_extend hR)
  have hSrot : ∀ p, S.rot p = R.extend.rot (Equiv.swap y z (Equiv.swap z a (Equiv.swap y b p))) := fun _ => by
    rw [hS_def]
    unfold CombinatorialMap.splitVertex
    simp only [Equiv.Perm.mul_apply]
    convert rfl
  have hSrev : ∀ p, S.rev p = Equiv.swap a b (R.extend.rev p) := fun _ => by
    rw [hS_def]
    unfold CombinatorialMap.splitVertex
    simp only [Equiv.Perm.mul_apply]
    convert rfl
  have hrot_a : S.rot a = .inl x₁ := by
    rw [hSrot, Equiv.swap_apply_of_ne_of_ne hya.symm hab, Equiv.swap_apply_right, Equiv.swap_apply_right]
    exact congrArg Sum.inl hy₀
  have hrot_b : S.rot b = .inl x₂ := by
    rw [hSrot, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyz hya, Equiv.swap_apply_left]
    exact congrArg Sum.inl hz₀
  have hrot_w : ∀ w : G.Dart, w.fst ≠ v → S.rot (.inl w) = .inl (R.rot w) := by
    intro w hw
    have hwy : (Sum.inl w : G.Dart ⊕ Bool) ≠ y := fun h => hw (by rw [Sum.inl_injective h, hfy])
    have hwz : (Sum.inl w : G.Dart ⊕ Bool) ≠ z := fun h => hw (by rw [Sum.inl_injective h, hfz])
    rw [hSrot, Equiv.swap_apply_of_ne_of_ne hwy Sum.inl_ne_inr, Equiv.swap_apply_of_ne_of_ne hwz Sum.inl_ne_inr,
      Equiv.swap_apply_of_ne_of_ne hwy hwz]
    rfl
  have hrev_a : S.rev a = b := by
    rw [hSrev]
    exact Equiv.swap_apply_left _ _
  have hrev_b : S.rev b = a := by
    rw [hSrev]
    exact Equiv.swap_apply_right _ _
  have hrev_w : ∀ w : G.Dart, S.rev (.inl w) = .inl w.symm := fun w => by
    rw [hSrev]
    exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
  -- the two darts of the new edge lie on one face
  have had : a ∈ S.darts := by
    show S.rev a ≠ a
    rw [hrev_a]
    exact hab.symm
  have hfab : S.SameFace a b := by
    have h₁ : S.SameFace a (.inl x₂) := by
      have hface : S.face a = .inl x₂ := by
        show S.rot (S.rev a) = _
        rw [hrev_a, hrot_b]
      rw [← hface]
      exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have h₂ : S.SameFace b (.inl x₁) := by
      have hface : S.face b = .inl x₁ := by
        show S.rot (S.rev b) = _
        rw [hrev_b, hrot_a]
      rw [← hface]
      exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have h₃ : S.SameFace (.inl x₂) (.inl x₁) :=
      (CombinatorialMap.sameFace_splitVertex_iff hyz (hwd x₂) (hwd x₁)).2 (R.sameFace_extend_iff.2 hf.symm)
    exact h₁.trans (h₃.trans h₂.symm)
  have hbr : S.IsBridge a := (CombinatorialMap.isBridge_iff_sameFace hS had).2 (by rw [hrev_a]; exact hfab)
  -- a path avoiding `v` links the ends of the new edge without it
  let r : G.Dart ⊕ Bool → G.Dart ⊕ Bool → Prop := fun p q => q = S.rot p ∨ (q = S.rev p ∧ p ≠ a ∧ p ≠ b)
  have hpow : ∀ (n : ℕ) (p), Relation.ReflTransGen r p ((S.rot ^ n) p) := by
    intro n p
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.tail (Or.inl rfl)
  have hcross : ∀ w : G.Dart, Relation.ReflTransGen r (.inl w) (.inl w.symm) := fun w =>
    .single (Or.inr ⟨(hrev_w w).symm, Sum.inl_ne_inr, Sum.inl_ne_inr⟩)
  have hat : ∀ x y : G.Dart, x.fst = y.fst → x.fst ≠ v → Relation.ReflTransGen r (.inl x) (.inl y) := by
    intro x y hxy hxv
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq ((R.isCycleOn x.fst).2 rfl hxy.symm)
    suffices h : ∀ n : ℕ, ((R.rot ^ n) x).fst = x.fst ∧ (S.rot ^ n) (.inl x) = .inl ((R.rot ^ n) x) by
      rw [← (h n).2]
      exact hpow n _
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.2, R.fst_rot,
        hrot_w _ (ih.1.trans_ne hxv)]
      exact ⟨ih.1, rfl⟩
  have hwalk : ∀ {p q : ↑({v}ᶜ : Set V)} (W : (G.induce {v}ᶜ).Walk p q) (x y : G.Dart), x.fst = p.1 →
      y.fst = q.1 → Relation.ReflTransGen r (.inl x) (.inl y) := by
    intro p q W
    induction W with
    | @nil p =>
      intro x y hx hy
      exact hat x y (hx.trans hy.symm) (by rw [hx]; exact p.2)
    | @cons p p' q h W ih =>
      intro x y hx hy
      have e : G.Adj p.1 p'.1 := h
      exact ((hat x ⟨(p.1, p'.1), e⟩ hx (by rw [hx]; exact p.2)).trans (hcross _)).trans (ih _ y rfl hy)
  obtain ⟨W⟩ := hc ⟨x₁.snd, x₁.snd_ne_fst⟩ ⟨x₂.snd, fun h => x₂.snd_ne_fst (h.trans hv)⟩
  have h₄ : Relation.ReflTransGen r (.inl x₂.symm) (.inl x₂) := by
    have h := hcross x₂.symm
    rwa [Dart.symm_symm] at h
  have h₅ : Relation.ReflTransGen r (.inl x₂) b := by
    have hsc : S.rot.SameCycle (.inl x₂) b := by
      rw [← hrot_b]
      exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    rw [← hn]
    exact hpow n _
  apply hbr
  rw [hrev_a]
  exact (Relation.ReflTransGen.single (r := r) (Or.inl hrot_a.symm)).trans
    ((hcross x₁).trans ((hwalk W x₁.symm x₂.symm rfl rfl).trans (h₄.trans h₅)))

/-- In a planar rotation system of a 2-connected graph, every facial walk is a cycle. No edge is passed twice: an edge
with both darts on one face is a bridge (`isBridge_iff_sameFace`), and a 2-connected graph has none. No vertex is
passed twice: two darts leaving a vertex `v` on one face would make `v` a cut vertex, by splitting `v` at the two
corners of the face, which keeps the genus and makes the new edge a bridge. -/
theorem isCycle_faceWalk (hG : G.IsTwoConnected) (hR : R.IsPlanar) (d : G.Dart) : (R.faceWalk d).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, fun h => ?_, ?_⟩
  · refine (R.nodup_darts_faceWalk d).map_on fun x hx y hy he => ?_
    rcases (dart_edge_eq_iff x y).1 he with h | h
    · exact h
    · rw [R.mem_darts_faceWalk_iff] at hx hy
      subst h
      exact absurd ((R.isBridge_iff_sameFace hR y).2 (hy.symm.trans hx)) (not_isBridge_of_isTwoConnected hG _ _)
  · have h₁ := R.darts_faceWalk d
    rw [h, Walk.darts_nil] at h₁
    have h₂ := congrArg List.length h₁
    simp only [List.length_nil, List.length_map, List.length_range] at h₂
    have := R.minimalPeriod_face_pos d
    omega
  · rw [← Walk.map_snd_darts]
    refine (R.nodup_darts_faceWalk d).map_on fun x hx y hy hxy => ?_
    by_contra hne
    rw [R.mem_darts_faceWalk_iff] at hx hy
    have hne' : R.toMap.face x ≠ R.toMap.face y := fun h => hne (R.toMap.face.injective h)
    have hv : (R.toMap.face x).fst = (R.toMap.face y).fst := by
      rw [R.fst_face_toMap, R.fst_face_toMap, hxy]
    have hf : R.toMap.SameFace (R.toMap.face x) (R.toMap.face y) :=
      Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.sameCycle_apply_right.2 (hx.symm.trans hy))
    exact R.not_preconnected_of_sameFace hR hne' hv hf (hG.2.2 _).preconnected

/-- A set of vertices that contains the tail of a dart of a face, and misses the tail of another, is left by a dart of
that face: an edge cut separating two vertices of a face has an edge on it. -/
theorem exists_sameFace_fst_mem_snd_notMem (S : Set V) {d x y : G.Dart} (hx : R.toMap.SameFace d x)
    (hy : R.toMap.SameFace d y) (hxS : x.fst ∈ S) (hyS : y.fst ∉ S) :
    ∃ z, R.toMap.SameFace d z ∧ z.fst ∈ S ∧ z.snd ∉ S := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (hx.symm.trans hy)
  suffices h : ∀ k : ℕ, R.toMap.SameFace d ((R.toMap.face ^ k) x) ∧ ((R.toMap.face ^ k) x).fst ∈ S from
    hyS (h k).2
  intro k
  induction k with
  | zero => exact ⟨hx, hxS⟩
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, R.fst_face_toMap]
    exact ⟨Equiv.Perm.sameCycle_apply_right.2 ih.1, hcon _ ih.1 ih.2⟩

open scoped Classical in
/-- A face leaves a set of vertices by as many of its darts as it enters it by: the darts of a face in an edge cut
come in pairs. -/
theorem ncard_sameFace_out_eq_in (S : Set V) (d : G.Dart) :
    {z | R.toMap.SameFace d z ∧ z.fst ∈ S ∧ z.snd ∉ S}.ncard =
      {z | R.toMap.SameFace d z ∧ z.fst ∉ S ∧ z.snd ∈ S}.ncard := by
  have hcount : ∀ P : G.Dart → Prop, {z | R.toMap.SameFace d z ∧ P z}.ncard =
      (R.faceWalk d).darts.countP (fun z => decide (P z)) := by
    intro P
    have hset : {z | R.toMap.SameFace d z ∧ P z} =
        ↑((R.faceWalk d).darts.filter (fun z => decide (P z))).toFinset := by
      ext z
      simp [R.mem_darts_faceWalk_iff]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((R.nodup_darts_faceWalk d).filter _),
      List.countP_eq_length_filter]
  rw [hcount (fun z => z.fst ∈ S ∧ z.snd ∉ S), hcount (fun z => z.fst ∉ S ∧ z.snd ∈ S)]
  convert Walk.countP_darts_out_eq_in (R.faceWalk d) S using 4

end RotationSystem

end SimpleGraph
