module

public import Nanuq.Basic.Planar.Realization.Target

/-!
# The corners of a new edge

Adding the edge `uv` of `G` to a spanning subgraph `H`, the restricted rotation puts the dart `a = (u, v)` after a dart
`y` of `H` at `u`: in the directions `omega`, the direction of `a` is strictly between that of `y` and that of the next
dart of `H` (`corner_spec`). When `H` is connected and the rotation system planar, the corners of the two new darts lie
on one face of the restricted rotation (`sameFace_corners`): in the planar map with the edge, the edge is not a bridge,
so its two darts lie on two faces, which deleting it merges.
-/

@[expose] public noncomputable section

open Set SimpleGraph Complex

namespace SimpleGraph.RotationSystem

variable {V : Type*} {G : SimpleGraph V}

/-- The edges of `H ⊔ edge u v` are those of `H` and `uv`. -/
theorem _root_.SimpleGraph.mem_edgeSet_sup_edge {H : SimpleGraph V} {u v : V} (huv : u ≠ v) {e : Sym2 V} :
    e ∈ (H ⊔ edge u v).edgeSet ↔ e ∈ H.edgeSet ∨ e = s(u, v) := by
  rw [edgeSet_sup, edgeSet_edge, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by simpa [Sym2.mem_diagSet] using huv⟩

/-- Adding an edge of `G` to a subgraph of `G` gives a subgraph of `G`. -/
theorem _root_.SimpleGraph.sup_edge_le {H : SimpleGraph V} (hH : H ≤ G) {u v : V} (huv : G.Adj u v) :
    H ⊔ edge u v ≤ G := by
  refine sup_le hH fun x y h => ?_
  rw [edge_adj] at h
  obtain ⟨h | h, -⟩ := h
  · rw [h.1, h.2]; exact huv
  · rw [h.1, h.2]; exact huv.symm

/-- Two maps with the same rotation and reversal are equal. -/
private theorem combinatorialMap_ext {D : Type*} {M₁ M₂ : CombinatorialMap D} (h₁ : M₁.rot = M₂.rot)
    (h₂ : M₁.rev = M₂.rev) : M₁ = M₂ := by
  cases M₁; cases M₂; cases h₁; cases h₂; rfl

variable [Finite V] (R : G.RotationSystem)

/-- A deletion depends only on the darts it keeps. -/
private theorem delete_congr {M : CombinatorialMap G.Dart} {T₁ T₂ : Set G.Dart} (h : M.keep T₁ = M.keep T₂) :
    M.delete T₁ = M.delete T₂ :=
  combinatorialMap_ext (by show M.rot.firstReturn _ = M.rot.firstReturn _; rw [h])
    (by show M.rev.firstReturn _ = M.rev.firstReturn _; rw [h])

omit [Finite V] in
/-- A dart is kept by the restriction to `H` iff its edge is an edge of `H`. -/
private theorem mem_keep_restrict {H : SimpleGraph V} {x : G.Dart} :
    x ∈ R.toMap.keep {x : G.Dart | x.edge ∉ H.edgeSet} ↔ x.edge ∈ H.edgeSet := by
  rw [keep_restrict]; rfl

/-- Two darts of `H` at one vertex are at one vertex of the restricted map. -/
private theorem sameVertex_restrict {H : SimpleGraph V} {x x' : G.Dart} (hx : x.edge ∈ H.edgeSet)
    (hx' : x'.edge ∈ H.edgeSet) (h : x.fst = x'.fst) : (restrict R H).SameVertex x x' := by
  unfold restrict
  rw [CombinatorialMap.sameVertex_delete_iff _ ((mem_keep_restrict R).2 hx) ((mem_keep_restrict R).2 hx')]
  exact (R.isCycleOn x.fst).2 rfl h.symm

/-- The dart `y` of `H` after which the restricted rotation puts the new dart `(u, v)`: the direction of the new dart
lies strictly between that of `y` and that of the next dart of `H`. -/
theorem corner_spec {H : SimpleGraph V} {u v : V} (huv : G.Adj u v) (hn : ¬ H.Adj u v) {y₀ : G.Dart}
    (hy₀ : y₀.fst = u) (hy₀e : y₀.edge ∈ H.edgeSet) {y : G.Dart}
    (hy : (restrict R (H ⊔ edge u v)).rot y = ⟨(u, v), huv⟩) :
    y.fst = u ∧ y.edge ∈ H.edgeSet ∧
      gap (omega R y) (omega R ⟨(u, v), huv⟩) < gap (omega R y) (omega R ((restrict R H).rot y)) := by
  set H' := H ⊔ edge u v
  set a : G.Dart := ⟨(u, v), huv⟩
  have hne : u ≠ v := huv.ne
  have haH : a.edge ∉ H.edgeSet := fun h => hn h
  have haH' : a.edge ∈ H'.edgeSet := (mem_edgeSet_sup_edge hne).2 (Or.inr rfl)
  have hHH' : ∀ {e}, e ∈ H.edgeSet → e ∈ H'.edgeSet := fun h => (mem_edgeSet_sup_edge hne).2 (Or.inl h)
  -- `y` is a dart of `H'` at `u`
  have hyH' : y.edge ∈ H'.edgeSet := by
    by_contra hy'
    have : (restrict R H').rot y = y :=
      Equiv.Perm.firstReturn_apply_of_notMem _ (fun h => hy' ((mem_keep_restrict R).1 h))
    rw [hy] at this
    exact hy' (this ▸ haH')
  have hyu : y.fst = u := by
    have := fst_rot_restrict R H' hyH'
    rw [hy] at this
    exact this.symm
  have hya : y ≠ a := by
    intro h
    rw [h] at hy
    have hfix : Function.IsFixedPt (restrict R H').rot a := hy
    have := (sameVertex_restrict R haH' (hHH' hy₀e) (show a.fst = y₀.fst from hy₀.symm)).eq_of_left hfix
    exact haH (this ▸ hy₀e)
  have hyH : y.edge ∈ H.edgeSet := by
    rcases (mem_edgeSet_sup_edge hne).1 hyH' with h | h
    · exact h
    · rcases (dart_edge_eq_iff y a).1 h with h' | h'
      · exact absurd h' hya
      · exact absurd (hyu.symm.trans (congrArg (fun d : G.Dart => d.fst) h')) hne
  refine ⟨hyu, hyH, ?_⟩
  set y'' := (restrict R H).rot y
  have hy''f : y''.fst = y.fst := fst_rot_restrict R H hyH
  have hy''e : y''.edge ∈ H.edgeSet := edge_rot_restrict R H hyH
  have hle := gap_rot_restrict_le R H' hyH' hy''f (hHH' hy''e)
  rw [hy] at hle
  refine lt_of_le_of_ne hle fun h => ?_
  have := eq_of_gap_omega_eq R (d := y) (d' := a) (d'' := y'') hyu.symm hy''f h
  exact haH (this ▸ hy''e)

/-- In the map of a connected spanning subgraph with the edge `uv` added, the new edge is not a bridge. -/
private theorem not_isBridge_restrict {H : SimpleGraph V} (hH : H ≤ G) (hconn : H.Preconnected) {u v : V}
    (huv : G.Adj u v) (hn : ¬ H.Adj u v) : ¬ (restrict R (H ⊔ edge u v)).IsBridge ⟨(u, v), huv⟩ := by
  set H' := H ⊔ edge u v
  set M' := restrict R H'
  set a : G.Dart := ⟨(u, v), huv⟩
  have hne : u ≠ v := huv.ne
  have haH : a.edge ∉ H.edgeSet := fun h => hn h
  have hHH' : ∀ {e}, e ∈ H.edgeSet → e ∈ H'.edgeSet := fun h => (mem_edgeSet_sup_edge hne).2 (Or.inl h)
  have haH' : a.edge ∈ H'.edgeSet := (mem_edgeSet_sup_edge hne).2 (Or.inr rfl)
  have hreva : M'.rev a = a.symm := rev_restrict R H' haH'
  set r : G.Dart → G.Dart → Prop := fun p q => q = M'.rot p ∨ (q = M'.rev p ∧ p ≠ a ∧ p ≠ M'.rev a)
  -- steps around a vertex
  have hrot : ∀ x x' : G.Dart, x.edge ∈ H'.edgeSet → x'.edge ∈ H'.edgeSet → x.fst = x'.fst →
      Relation.ReflTransGen r x x' := by
    intro x x' hx hx' hxx'
    obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (sameVertex_restrict R hx hx' hxx')
    clear hx' hxx'
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.tail (Or.inl rfl)
  -- steps along a walk of `H`
  have hwalk : ∀ {w₁ w₂ : V} (p : H.Walk w₁ w₂) (x x' : G.Dart), x.fst = w₁ → x'.fst = w₂ →
      x.edge ∈ H'.edgeSet → x'.edge ∈ H'.edgeSet → Relation.ReflTransGen r x x' := by
    intro w₁ w₂ p
    induction p with
    | nil => intro x x' hx hx' hxe hx'e; exact hrot x x' hxe hx'e (hx.trans hx'.symm)
    | @cons w₁ w w₂ hadj p ih =>
      intro x x' hx hx' hxe hx'e
      set d : G.Dart := ⟨(w₁, w), hH hadj⟩
      have hdH : d.edge ∈ H.edgeSet := hadj
      have hda : d ≠ a := fun h => haH (h ▸ hdH)
      have hdb : d ≠ M'.rev a := by
        rw [hreva]
        intro h
        exact haH (by rw [← Dart.edge_symm, ← h]; exact hdH)
      have hrevd : M'.rev d = d.symm := rev_restrict R H' (hHH' hdH)
      refine ((hrot x d hxe (hHH' hdH) hx).tail (Or.inr ⟨rfl, hda, hdb⟩)).trans ?_
      rw [hrevd]
      exact ih d.symm x' rfl hx' (by rw [Dart.edge_symm]; exact hHH' hdH) hx'e
  intro hb
  obtain ⟨p⟩ := hconn u v
  refine hb ?_
  have h := hwalk p a a.symm rfl rfl haH' (by rw [Dart.edge_symm]; exact haH')
  rw [← hreva] at h
  exact h

/-- In a planar rotation system, the corners of the two darts of a new edge `uv` of a connected spanning subgraph
lie on one face of its restricted rotation: the corner after `y` at `u` and the corner after `z` at `v`. -/
theorem sameFace_corners (hR : R.IsPlanar) {H : SimpleGraph V} (hH : H ≤ G) (hconn : H.Preconnected) {u v : V}
    (huv : G.Adj u v) (hn : ¬ H.Adj u v) {y z : G.Dart}
    (hy : (restrict R (H ⊔ edge u v)).rot y = ⟨(u, v), huv⟩)
    (hz : (restrict R (H ⊔ edge u v)).rot z = ⟨(v, u), huv.symm⟩)
    (hyH : y.edge ∈ H.edgeSet) (hzH : z.edge ∈ H.edgeSet) :
    (restrict R H).SameFace ((restrict R H).rot y) ((restrict R H).rot z) := by
  set H' := H ⊔ edge u v
  set M' := restrict R H'
  set a : G.Dart := ⟨(u, v), huv⟩
  have hne : u ≠ v := huv.ne
  have haH : a.edge ∉ H.edgeSet := fun h => hn h
  have hHH' : ∀ {e}, e ∈ H.edgeSet → e ∈ H'.edgeSet := fun h => (mem_edgeSet_sup_edge hne).2 (Or.inl h)
  have haH' : a.edge ∈ H'.edgeSet := (mem_edgeSet_sup_edge hne).2 (Or.inr rfl)
  have hreva : M'.rev a = a.symm := rev_restrict R H' haH'
  have hM' : M'.IsPlanar := CombinatorialMap.isPlanar_delete hR _
  have ha : a ∈ M'.darts := by
    show a ∈ (R.toMap.delete _).darts
    rw [CombinatorialMap.darts_delete, RotationSystem.darts_toMap]
    exact ⟨trivial, (mem_keep_restrict R).2 haH'⟩
  have hnf : ¬ M'.SameFace a (M'.rev a) := fun h =>
    not_isBridge_restrict R hH hconn huv hn ((CombinatorialMap.isBridge_iff_sameFace hM' ha).2 h)
  have hrevy : M'.rev y = y.symm := rev_restrict R H' (hHH' hyH)
  have hrevz : M'.rev z = z.symm := rev_restrict R H' (hHH' hzH)
  have hface : ∀ x, M'.face (M'.rev x) = M'.rot x := fun x => by
    show M'.rot (M'.rev (M'.rev x)) = _
    rw [M'.rev_rev]
  have hyf : M'.SameFace (M'.rev y) a := by
    have := (Equiv.Perm.sameCycle_apply_right (f := M'.face)).2 (Equiv.Perm.SameCycle.refl M'.face (M'.rev y))
    rwa [hface, hy] at this
  have hzf : M'.SameFace (M'.rev z) (M'.rev a) := by
    have := (Equiv.Perm.sameCycle_apply_right (f := M'.face)).2 (Equiv.Perm.SameCycle.refl M'.face (M'.rev z))
    rw [hface, hz] at this
    rw [hreva]
    exact this
  have hdne : ∀ x : G.Dart, x.edge ∈ H.edgeSet → x ≠ a := fun x hx h => haH (h ▸ hx)
  have hdne' : ∀ x : G.Dart, x.edge ∈ H.edgeSet → x.symm ≠ a := fun x hx h =>
    haH (by rw [← h, Dart.edge_symm]; exact hx)
  have hky : M'.rev y ∈ M'.keep {a} := by
    refine ⟨?_, ?_⟩
    · rw [hrevy]; exact hdne' y hyH
    · rw [M'.rev_rev]; exact hdne y hyH
  have hkz : M'.rev z ∈ M'.keep {a} := by
    refine ⟨?_, ?_⟩
    · rw [hrevz]; exact hdne' z hzH
    · rw [M'.rev_rev]; exact hdne z hzH
  have hdel := (CombinatorialMap.sameFace_delete_iff hnf hky hkz).2 (Or.inr ⟨Or.inl hyf, Or.inr hzf⟩)
  -- deleting the new edge gives the restriction to `H`
  have hM : M'.delete {a} = restrict R H := by
    show (R.toMap.delete _).delete {a} = R.toMap.delete _
    rw [CombinatorialMap.delete_delete]
    apply delete_congr
    ext x
    rw [keep_restrict]
    simp only [CombinatorialMap.keep, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or,
      RotationSystem.rev_toMap, Dart.edge_symm, not_not]
    constructor
    · rintro ⟨⟨hx, hxa⟩, -, hxa'⟩
      rcases (mem_edgeSet_sup_edge hne).1 hx with h | h
      · exact h
      · rcases (dart_edge_eq_iff x a).1 h with h' | h'
        · exact absurd h' hxa
        · exact absurd (by rw [h', Dart.symm_symm]) hxa'
    · intro hx
      exact ⟨⟨hHH' hx, hdne x hx⟩, hHH' hx, hdne' x hx⟩
  rw [hM, hrevy, hrevz] at hdel
  have hfaceH : ∀ x : G.Dart, x.edge ∈ H.edgeSet → (restrict R H).face x.symm = (restrict R H).rot x := by
    intro x hx
    show (restrict R H).rot ((restrict R H).rev x.symm) = _
    rw [rev_restrict R H (by rw [Dart.edge_symm]; exact hx), Dart.symm_symm]
  rw [← hfaceH y hyH, ← hfaceH z hzH]
  exact (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.sameCycle_apply_right.2 hdel))

end SimpleGraph.RotationSystem
