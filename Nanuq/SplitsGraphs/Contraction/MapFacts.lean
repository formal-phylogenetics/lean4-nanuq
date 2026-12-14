module

public import Nanuq.Basic.Planar.RotationSystem

/-!
# Deletion and contraction in the map of a rotation system

Facts on the combinatorial map of a rotation system of a simple graph that the contraction of a split uses.

* `Nanuq.SGC.delete_congr`, `Nanuq.SGC.contract_congr`, `Nanuq.SGC.delete_empty`, `Nanuq.SGC.contract_empty`:
  deletion and contraction depend only on the darts they keep, and removing nothing changes nothing.
* `Nanuq.SGC.sameVertex_toMap_iff`: the vertices of the map of a rotation system are those of the graph.
* `Nanuq.SGC.sameVertex_contract_matching_iff`: contracting a matching identifies the two ends of each of its edges and
  nothing else, by contracting its edges one at a time (`CombinatorialMap.sameVertex_contract_iff`).
-/

@[expose] public noncomputable section

open scoped Classical

namespace Nanuq.SGC

open SimpleGraph

section Map

variable {D : Type*} {M : CombinatorialMap D}

/-- Two maps with the same rotation and reversal are equal. -/
theorem map_ext {N : CombinatorialMap D} (h1 : M.rot = N.rot) (h2 : M.rev = N.rev) : M = N := by
  cases M
  cases N
  cases h1
  cases h2
  rfl

variable [Finite D]

/-- A deletion depends only on the darts it keeps. -/
theorem delete_congr {T T' : Set D} (h : M.keep T = M.keep T') : M.delete T = M.delete T' := by
  refine map_ext ?_ ?_
  · show M.rot.firstReturn (M.keep T) = M.rot.firstReturn (M.keep T')
    rw [h]
  · show M.rev.firstReturn (M.keep T) = M.rev.firstReturn (M.keep T')
    rw [h]

/-- A contraction depends only on the darts it keeps. -/
theorem contract_congr {T T' : Set D} (h : M.keep T = M.keep T') : M.contract T = M.contract T' := by
  refine map_ext ?_ ?_
  · show M.face.firstReturn (M.keep T) * M.rev.firstReturn (M.keep T) =
      M.face.firstReturn (M.keep T') * M.rev.firstReturn (M.keep T')
    rw [h]
  · show M.rev.firstReturn (M.keep T) = M.rev.firstReturn (M.keep T')
    rw [h]

omit [Finite D] in
/-- Nothing removed keeps every dart. -/
theorem keep_empty : M.keep ∅ = Set.univ := by
  ext x
  simp [CombinatorialMap.keep]

/-- Deleting nothing gives the map back. -/
theorem delete_empty : M.delete ∅ = M := by
  refine map_ext ?_ ?_
  · show M.rot.firstReturn (M.keep ∅) = M.rot
    exact Equiv.Perm.firstReturn_eq_self _ fun x hx => absurd (keep_empty ▸ Set.mem_univ x) hx
  · show M.rev.firstReturn (M.keep ∅) = M.rev
    exact Equiv.Perm.firstReturn_eq_self _ fun x hx => absurd (keep_empty ▸ Set.mem_univ x) hx

/-- Contracting nothing gives the map back. -/
theorem contract_empty : M.contract ∅ = M := by
  refine map_ext ?_ ?_
  · show M.face.firstReturn (M.keep ∅) * M.rev.firstReturn (M.keep ∅) = M.rot
    rw [Equiv.Perm.firstReturn_eq_self _ fun x hx => absurd (keep_empty ▸ Set.mem_univ x) hx,
      Equiv.Perm.firstReturn_eq_self _ fun x hx => absurd (keep_empty ▸ Set.mem_univ x) hx]
    ext x
    simp [CombinatorialMap.face, M.rev_rev]
  · show M.rev.firstReturn (M.keep ∅) = M.rev
    exact Equiv.Perm.firstReturn_eq_self _ fun x hx => absurd (keep_empty ▸ Set.mem_univ x) hx

/-- The reversal after a contraction or deletion is the reversal on the darts kept. -/
theorem rev_firstReturn_of_mem {T : Set D} {x : D} (hx : x ∈ M.keep T) :
    M.rev.firstReturn (M.keep T) x = M.rev x := by
  rw [M.firstReturn_rev_apply, ite_eq_left_iff.2 fun h => absurd hx h]

end Map

variable {V : Type*} {G : SimpleGraph V}

/-- Two rotation systems with the same rotation are equal. -/
theorem rotationSystem_ext {R R' : G.RotationSystem} (h : R.rot = R'.rot) : R = R' := by
  cases R
  cases R'
  cases h
  rfl

/-- The powers of the rotation keep the tail of a dart. -/
theorem fst_rot_pow (R : G.RotationSystem) (n : ℕ) (d : G.Dart) : ((R.rot ^ n) d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rot, ih]

/-- The darts kept by the removal of the darts of a set of edges are those of the other edges. -/
theorem keep_toMap_edge (R : G.RotationSystem) (F : Set (Sym2 V)) :
    R.toMap.keep {d | d.edge ∈ F} = {d | d.edge ∉ F} := by
  ext d
  simp [CombinatorialMap.keep]

variable [Finite V]

/-- The darts of a finite graph are finite. -/
theorem finite_dart : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective

/-- Two darts lie at one vertex of the map of a rotation system iff they have the same tail. -/
theorem sameVertex_toMap_iff (R : G.RotationSystem) {x y : G.Dart} : R.toMap.SameVertex x y ↔ x.fst = y.fst := by
  have := finite_dart (G := G)
  refine ⟨fun h => ?_, fun h => (R.isCycleOn x.fst).2 rfl h.symm⟩
  obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
  rw [← hn]
  exact (fst_rot_pow R n x).symm

/-- **Contracting a matching** `F` in the map of a rotation system identifies the two ends of each edge of `F`: two
darts of the other edges lie at one vertex of the contraction iff their tails are equal or joined by an edge of `F`.
The edges are contracted one at a time (`CombinatorialMap.contract_contract`); none is a loop when its turn comes,
since no edge of `F` meets another. -/
theorem sameVertex_contract_matching_iff (R : G.RotationSystem) (F : Finset (Sym2 V)) (hF : ↑F ⊆ G.edgeSet)
    (hm : ∀ e ∈ F, ∀ e' ∈ F, ∀ v, v ∈ e → v ∈ e' → e = e') {x y : G.Dart} (hx : x.edge ∉ F) (hy : y.edge ∉ F) :
    (R.toMap.contract {d | d.edge ∈ F}).SameVertex x y ↔ x.fst = y.fst ∨ s(x.fst, y.fst) ∈ F := by
  have := finite_dart (G := G)
  induction F using Finset.induction_on generalizing x y with
  | empty =>
    have h0 : {d : G.Dart | d.edge ∈ (∅ : Finset (Sym2 V))} = ∅ := by ext; simp
    rw [h0, contract_empty, sameVertex_toMap_iff]
    simp
  | @insert e F heF ih =>
    have hF' : ↑F ⊆ G.edgeSet := fun a ha => hF (Finset.mem_insert_of_mem ha)
    have hm' : ∀ e ∈ F, ∀ e' ∈ F, ∀ v, v ∈ e → v ∈ e' → e = e' := fun a ha b hb =>
      hm a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have ih' : ∀ {x y : G.Dart}, x.edge ∉ F → y.edge ∉ F →
        ((R.toMap.contract {d | d.edge ∈ F}).SameVertex x y ↔ x.fst = y.fst ∨ s(x.fst, y.fst) ∈ F) :=
      fun hx hy => ih hF' hm' hx hy
    have he : e ∈ G.edgeSet := hF (Finset.mem_insert_self e F)
    -- a dart of `e`
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := by
      induction e using Sym2.ind with
      | h u v => exact ⟨u, v, rfl⟩
    set xe : G.Dart := ⟨(u, v), he⟩
    set M := R.toMap
    set MF := M.contract {d | d.edge ∈ F}
    have hxF : xe.edge ∉ F := heF
    have hkF : ∀ d : G.Dart, d ∈ M.keep {d | d.edge ∈ F} ↔ d.edge ∉ F := fun d => by
      simp [M, CombinatorialMap.keep]
    have hrev : ∀ d : G.Dart, d.edge ∉ F → MF.rev d = d.symm := fun d hd => by
      show M.rev.firstReturn _ d = _
      rw [rev_firstReturn_of_mem ((hkF d).2 hd)]
      rfl
    -- the contraction of `F ∪ {e}` is that of `F` followed by that of `e`
    have hde : ∀ d : G.Dart, d.edge = s(u, v) ↔ d = xe ∨ d.symm = xe := fun d => by
      rw [show s(u, v) = xe.edge from rfl, dart_edge_eq_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by rw [h, Dart.symm_symm])
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by rw [← h, Dart.symm_symm])
    have hcc : M.contract {d | d.edge ∈ insert s(u, v) F} = MF.contract {xe} := by
      rw [CombinatorialMap.contract_contract]
      refine contract_congr ?_
      ext d
      simp only [CombinatorialMap.keep, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        RotationSystem.rev_toMap, Finset.mem_insert, Dart.edge_symm, not_or, M, hde]
      tauto
    rw [hcc]
    have hxd : xe ∈ MF.darts := by
      rw [CombinatorialMap.darts_contract, RotationSystem.darts_toMap, Set.univ_inter]
      exact (hkF xe).2 hxF
    have hxv : ¬ MF.SameVertex xe (MF.rev xe) := by
      rw [hrev xe hxF, ih' hxF (by rwa [Dart.edge_symm])]
      rintro (h | h)
      · exact (G.mem_edgeSet.1 he).ne h
      · exact heF h
    have hk1 : ∀ d : G.Dart, d.edge ∉ insert s(u, v) F → d ∈ MF.keep {xe} := by
      intro d hd
      rw [Finset.mem_insert, not_or] at hd
      refine ⟨fun h => hd.1 ?_, fun h => hd.1 ?_⟩
      · rw [Set.mem_singleton_iff.1 h]; rfl
      · rw [hrev d hd.2] at h
        rw [← Dart.edge_symm, Set.mem_singleton_iff.1 h]
        rfl
    have hxF' : ∀ d : G.Dart, d.edge ∉ insert s(u, v) F → d.edge ∉ F := fun d hd h =>
      hd (Finset.mem_insert_of_mem h)
    rw [CombinatorialMap.sameVertex_contract_iff hxd hxv (hk1 x hx) (hk1 y hy), hrev xe hxF,
      ih' (hxF' x hx) (hxF' y hy), ih' (hxF' x hx) hxF, ih' (hxF' x hx) (by rwa [Dart.edge_symm]),
      ih' (hxF' y hy) hxF, ih' (hxF' y hy) (by rwa [Dart.edge_symm])]
    -- a vertex of `e` meets no edge of `F`
    have hnot : ∀ w a, a ∈ s(u, v) → s(w, a) ∉ F := by
      intro w a ha h
      have := hm _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem h) a ha (Sym2.mem_mk_right _ _)
      exact heF (this ▸ h)
    have hu : u ∈ s(u, v) := Sym2.mem_mk_left u v
    have hv : v ∈ s(u, v) := Sym2.mem_mk_right u v
    simp only [Finset.mem_insert, show xe.fst = u from rfl, show xe.symm.fst = v from rfl]
    have h1 := hnot x.fst u hu
    have h2 := hnot x.fst v hv
    have h3 := hnot y.fst u hu
    have h4 := hnot y.fst v hv
    constructor
    · rintro (h | ⟨h5, h6⟩)
      · tauto
      · have h5' : x.fst = u ∨ x.fst = v := by tauto
        have h6' : y.fst = u ∨ y.fst = v := by tauto
        rcases h5' with h5' | h5' <;> rcases h6' with h6' | h6' <;> rw [h5', h6'] <;> simp [Sym2.eq_swap]
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · rcases Sym2.eq_iff.1 h with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · exact Or.inr ⟨Or.inl (Or.inl h5), Or.inr (Or.inl h6)⟩
        · exact Or.inr ⟨Or.inr (Or.inl h5), Or.inl (Or.inl h6)⟩
      · exact Or.inl (Or.inr h)

end Nanuq.SGC
