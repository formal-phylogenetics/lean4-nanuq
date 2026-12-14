module

public import Nanuq.Basic.Planar.CombinatorialMap
public import Nanuq.Basic.Planar.Connectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# Rotation systems of simple graphs

A rotation system of a graph `G` gives, at each vertex, a cyclic order of the edges at that vertex (Mohar, Thomassen,
*Graphs on Surfaces*, Chapter 3). For a simple graph it is a permutation of the darts that preserves their tails and
is a single cycle on the darts at each vertex. With the reversal of darts it is a combinatorial map (`toMap`), whose
faces are the faces of the embedding the rotation system describes.

## Main definitions

* `SimpleGraph.RotationSystem`, `toMap`, `IsPlanar`; `map`, the rotation system transported along an isomorphism,
  with `SimpleGraph.Iso.dartEquiv`, the correspondence of darts.

## Main results

* `vertices_ncard_toMap_eq`, `edges_ncard_toMap`, `components_ncard_toMap_add`: the vertices, edges and components of
  the map are those of the graph, isolated vertices aside; `vertices_ncard_toMap`, `components_ncard_toMap`, the cases
  without isolated vertices and of a connected graph.
* `isPlanar_iff`: for a connected graph with at least two vertices, planar means `V - E + F = 2`.
* `isBridge_toMap_iff`, `isBridge_iff_sameFace`: an edge is a bridge of the map iff it is one of the graph; in a planar
  rotation system, an edge is a bridge iff its two darts lie on one face.
* `exists_toMap_eq_comap`: a map whose darts correspond to those of `G`, reversal and vertices included, comes from a
  rotation system of `G`.
-/

@[expose] public noncomputable section

namespace SimpleGraph

variable {V : Type*}

/-- The darts of isomorphic graphs correspond. -/
def Iso.dartEquiv {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') : G.Dart ≃ G'.Dart where
  toFun := e.toHom.mapDart
  invFun := e.symm.toHom.mapDart
  left_inv d := by
    ext <;> simp [Hom.mapDart_apply]
  right_inv d := by
    ext <;> simp [Hom.mapDart_apply]

/-- A rotation system of `G` (Mohar, Thomassen, Chapter 3): a permutation of the darts that keeps the tail of each
dart and is cyclic on the darts at each vertex, giving the next dart anticlockwise. -/
structure RotationSystem (G : SimpleGraph V) where
  /-- The next dart at the same vertex. -/
  rot : Equiv.Perm G.Dart
  fst_rot : ∀ d, (rot d).fst = d.fst
  isCycleOn : ∀ v, rot.IsCycleOn {d | d.fst = v}

namespace RotationSystem

variable {G : SimpleGraph V} (R : G.RotationSystem)

/-- The combinatorial map of a rotation system: its rotation, and the reversal of darts. -/
def toMap : CombinatorialMap G.Dart where
  rot := R.rot
  rev := Function.Involutive.toPerm Dart.symm Dart.symm_involutive
  rev_rev := Dart.symm_symm
  rot_eq_self x h := absurd h (Dart.symm_ne x)

/-- The rotation system is planar, that of an embedding in the sphere. -/
def IsPlanar : Prop := R.toMap.IsPlanar

@[simp]
theorem rot_toMap : R.toMap.rot = R.rot := rfl

@[simp]
theorem rev_toMap (d : G.Dart) : R.toMap.rev d = d.symm := rfl

@[simp]
theorem darts_toMap : R.toMap.darts = Set.univ := by
  ext d
  simpa [CombinatorialMap.darts] using Dart.symm_ne d

theorem face_toMap_apply (d : G.Dart) : R.toMap.face d = R.rot d.symm := rfl

/-- The dart after `d` on its face leaves the head of `d`. -/
theorem fst_face_toMap (d : G.Dart) : (R.toMap.face d).fst = d.snd := R.fst_rot d.symm

/-- A permutation that is a cycle on `s`, transported along `f`, is a cycle on `f '' s`. -/
private theorem isCycleOn_permCongr {α β : Type*} (f : α ≃ β) {p : Equiv.Perm α} {s : Set α}
    (h : p.IsCycleOn s) : (f.permCongr p).IsCycleOn (f '' s) := by
  refine ⟨?_, ?_⟩
  · have hc : ⇑(f.permCongr p) = f ∘ p ∘ f.symm := rfl
    rw [hc]
    exact (f.bijOn_image.comp h.1).comp f.bijOn_symm_image
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := h.2 hx hy
    refine ⟨i, ?_⟩
    rw [← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, hi]

/-- The rotation system transported along an isomorphism of graphs. -/
def map {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') : G'.RotationSystem where
  rot := e.dartEquiv.permCongr R.rot
  fst_rot d := by
    simp [Equiv.permCongr_apply, Iso.dartEquiv, Hom.mapDart_apply, R.fst_rot]
  isCycleOn v := by
    have h := isCycleOn_permCongr e.dartEquiv (R.isCycleOn (e.symm v))
    convert h using 1
    ext d
    rw [Set.mem_image_equiv]
    simp only [Set.mem_ofPred_eq, Iso.dartEquiv, Equiv.coe_fn_symm_mk, Hom.mapDart_apply]
    exact ⟨fun h => h ▸ rfl, fun h => by simpa using congrArg e h⟩

variable [Finite V]

omit [Finite V] in
/-- Every component of the graph contains a vertex. -/
private theorem connectedComponentMk_surjective : Function.Surjective G.connectedComponentMk :=
  fun C => C.ind fun v => ⟨v, rfl⟩

omit [Finite V] in
/-- The powers of the rotation keep the tail of a dart. -/
private theorem fst_rot_pow (n : ℕ) (d : G.Dart) : ((R.rot ^ n) d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rot, ih]

/-- Two darts lie at one vertex of the map iff they have the same tail. -/
private theorem sameVertex_toMap_iff {x y : G.Dart} : R.toMap.SameVertex x y ↔ x.fst = y.fst := by
  refine ⟨fun h => ?_, fun h => (R.isCycleOn x.fst).2 rfl h.symm⟩
  obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
  rw [← hn]
  exact (R.fst_rot_pow n x).symm

/-- Steps along the rotation lead from a dart to every dart with the same tail. -/
private theorem reflTransGen_of_fst_eq {r : G.Dart → G.Dart → Prop} (hr : ∀ a, r a (R.rot a))
    {x y : G.Dart} (h : x.fst = y.fst) : Relation.ReflTransGen r x y := by
  obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq ((R.sameVertex_toMap_iff).2 h)
  clear h
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.tail (hr _)

/-- Two darts lie in one component of the map iff their tails lie in one component of the graph. -/
private theorem linked_toMap_iff {x y : G.Dart} : R.toMap.Linked x y ↔ G.Reachable x.fst y.fst := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · rw [rot_toMap, R.fst_rot]
      · exact a.adj.reachable
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro ⟨p⟩
    suffices key : ∀ {u w : V} (p : G.Walk u w) (x y : G.Dart), x.fst = u → y.fst = w → R.toMap.Linked x y from
      key p x y rfl rfl
    intro u w p
    induction p with
    | nil =>
      intro x y hx hy
      exact Relation.reflTransGen_le_eqvGen _ _ _
        (R.reflTransGen_of_fst_eq (fun a => Or.inl rfl) (hx.trans hy.symm))
    | @cons u v w h p ih =>
      intro x y hx hy
      have h₁ : R.toMap.Linked x ⟨(u, v), h⟩ :=
        Relation.reflTransGen_le_eqvGen _ _ _ (R.reflTransGen_of_fst_eq (fun a => Or.inl rfl) hx)
      exact .trans _ _ _ h₁ (.trans _ _ _ (.rel _ _ (Or.inr rfl)) (ih _ y rfl hy))

/-- The components of the map: for each component of the graph with an edge, the darts with their tails in it. -/
private theorem components_toMap_eq :
    R.toMap.components = (fun C => {y : G.Dart | G.connectedComponentMk y.fst = C}) ''
      (G.connectedComponentMk '' G.support) := by
  have hset : ∀ x : G.Dart,
      {y | R.toMap.Linked x y} = {y : G.Dart | G.connectedComponentMk y.fst = G.connectedComponentMk x.fst} := by
    intro x
    ext y
    exact R.linked_toMap_iff.trans (ConnectedComponent.eq.symm.trans eq_comm)
  ext O
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨_, ⟨x.fst, G.mem_support.2 ⟨x.snd, x.adj⟩, rfl⟩, (hset x).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨w, h⟩ := G.mem_support.1 hv
    exact ⟨⟨(v, w), h⟩, by simp, hset _⟩

/-- The components of the map are as many as the components of the graph that contain a vertex that is not
isolated. -/
private theorem components_ncard_toMap_eq :
    R.toMap.components.ncard = (G.connectedComponentMk '' G.support).ncard := by
  rw [R.components_toMap_eq]
  refine Set.InjOn.ncard_image ?_
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, -, rfl⟩ h
  obtain ⟨u, hu⟩ := G.mem_support.1 hv
  exact (Set.ext_iff.1 h ⟨(v, u), hu⟩).1 rfl

/-- The vertices of the map are the vertices of the graph that are not isolated. -/
theorem vertices_ncard_toMap_eq : R.toMap.vertices.ncard = G.support.ncard := by
  have hv : R.toMap.vertices = (fun v => {d : G.Dart | d.fst = v}) '' G.support := by
    ext O
    constructor
    · rintro ⟨x, -, rfl⟩
      refine ⟨x.fst, G.mem_support.2 ⟨x.snd, x.adj⟩, ?_⟩
      ext y
      exact eq_comm.trans R.sameVertex_toMap_iff.symm
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, h⟩ := G.mem_support.1 hv
      refine ⟨⟨(v, w), h⟩, by simp, ?_⟩
      ext y
      exact R.sameVertex_toMap_iff.trans eq_comm
  rw [hv]
  refine Set.InjOn.ncard_image ?_
  intro v hv w _ h
  obtain ⟨u, hu⟩ := G.mem_support.1 hv
  exact (Set.ext_iff.1 h ⟨(v, u), hu⟩).1 rfl

/-- When no vertex is isolated, the vertices of the map are those of the graph. -/
theorem vertices_ncard_toMap (h : ∀ v, ∃ w, G.Adj v w) : R.toMap.vertices.ncard = Nat.card V := by
  rw [R.vertices_ncard_toMap_eq, Set.eq_univ_of_forall fun v => G.mem_support.2 (h v), Set.ncard_univ]

set_option linter.unusedSectionVars false in
/-- The edges of the map are those of the graph. -/
theorem edges_ncard_toMap : R.toMap.edges.ncard = G.edgeSet.ncard := by
  have hpair : ∀ x : G.Dart, ({x, R.toMap.rev x} : Set G.Dart) = {d | d.edge = x.edge} := by
    intro x
    ext y
    simp only [rev_toMap, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, dart_edge_eq_iff]
  have hdart : ∀ e ∈ G.edgeSet, ∃ x : G.Dart, x.edge = e := by
    intro e he
    induction e using Sym2.ind with
    | h u w => exact ⟨⟨(u, w), he⟩, rfl⟩
  have he : R.toMap.edges = (fun e => {d : G.Dart | d.edge = e}) '' G.edgeSet := by
    ext O
    constructor
    · rintro ⟨x, -, rfl⟩
      exact ⟨x.edge, x.edge_mem, (hpair x).symm⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, rfl⟩ := hdart e he
      exact ⟨x, by simp, hpair x⟩
  rw [he]
  refine Set.InjOn.ncard_image ?_
  intro e he e' _ h
  obtain ⟨x, rfl⟩ := hdart e he
  exact (Set.ext_iff.1 h x).1 rfl

/-- The map of a connected graph with at least two vertices is connected. -/
theorem components_ncard_toMap [Nontrivial V] (hG : G.Connected) : R.toMap.components.ncard = 1 := by
  rw [R.components_ncard_toMap_eq, hG.preconnected.support_eq_univ,
    Set.image_univ_of_surjective connectedComponentMk_surjective, Set.ncard_univ]
  have := hG.preconnected.subsingleton_connectedComponent
  have := hG.nonempty
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- The components of the map are the components of the graph that are not isolated vertices. -/
theorem components_ncard_toMap_add : R.toMap.components.ncard + G.supportᶜ.ncard = Nat.card G.ConnectedComponent := by
  have hiso : ∀ v w, v ∉ G.support → G.Reachable v w → v = w := by
    rintro v w hv ⟨p⟩
    cases p with
    | nil => rfl
    | cons h _ => exact absurd (G.mem_support.2 ⟨_, h⟩) hv
  have hinj : Set.InjOn G.connectedComponentMk G.supportᶜ :=
    fun v hv w _ h => hiso v w hv (ConnectedComponent.eq.1 h)
  have hdisj : Disjoint (G.connectedComponentMk '' G.support) (G.connectedComponentMk '' G.supportᶜ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    exact hw ((hiso w v hw (ConnectedComponent.eq.1 h)) ▸ hv)
  rw [R.components_ncard_toMap_eq, ← hinj.ncard_image, ← Set.ncard_union_eq hdisj, ← Set.image_union,
    Set.union_compl_self, Set.image_univ_of_surjective connectedComponentMk_surjective, Set.ncard_univ]

/-- For a connected graph with at least two vertices, planar means `V - E + F = 2`. -/
theorem isPlanar_iff [Nontrivial V] (hG : G.Connected) :
    R.IsPlanar ↔ (Nat.card V : ℤ) - G.edgeSet.ncard + R.toMap.faces.ncard = 2 := by
  have hsupp : ∀ v, ∃ w, G.Adj v w := fun v => G.mem_support.1 (by simp [hG.preconnected.support_eq_univ])
  unfold IsPlanar CombinatorialMap.IsPlanar CombinatorialMap.eulerChar
  rw [R.vertices_ncard_toMap hsupp, R.edges_ncard_toMap, R.components_ncard_toMap hG]
  norm_num

/-- An edge is a bridge of the map iff it is a bridge of the graph. -/
theorem isBridge_toMap_iff (d : G.Dart) : R.toMap.IsBridge d ↔ G.IsBridge d.edge := by
  let r : G.Dart → G.Dart → Prop := fun a b =>
    b = R.toMap.rot a ∨ (b = R.toMap.rev a ∧ a ≠ d ∧ a ≠ R.toMap.rev d)
  have hne : ∀ a : G.Dart, a.edge ≠ d.edge → a ≠ d ∧ a ≠ R.toMap.rev d := by
    intro a ha
    refine ⟨fun h => ha (h ▸ rfl), fun h => ha ?_⟩
    rw [h, rev_toMap, Dart.edge_symm]
  have key : Relation.ReflTransGen r d (R.toMap.rev d) ↔ (G.deleteEdges {d.edge}).Reachable d.fst d.snd := by
    constructor
    · intro h
      suffices hy : ∀ y, Relation.ReflTransGen r d y → (G.deleteEdges {d.edge}).Reachable d.fst y.fst from
        hy _ h
      intro y hy
      induction hy with
      | refl => rfl
      | @tail a b _ hab ih =>
        rcases hab with rfl | ⟨rfl, h₁, h₂⟩
        · rwa [rot_toMap, R.fst_rot]
        · refine ih.trans (Adj.reachable ?_)
          rw [deleteEdges_adj]
          refine ⟨a.adj, fun hmem => ?_⟩
          rcases (dart_edge_eq_iff a d).1 (Set.mem_singleton_iff.1 hmem) with h | h
          · exact h₁ h
          · exact h₂ h
    · rintro ⟨p⟩
      suffices key : ∀ {u w : V} (p : (G.deleteEdges {d.edge}).Walk u w) (x y : G.Dart), x.fst = u →
          y.fst = w → Relation.ReflTransGen r x y from key p d _ rfl rfl
      intro u w p
      induction p with
      | nil =>
        intro x y hx hy
        exact R.reflTransGen_of_fst_eq (fun a => Or.inl rfl) (hx.trans hy.symm)
      | @cons u v w h p ih =>
        intro x y hx hy
        rw [deleteEdges_adj] at h
        have h₁ : Relation.ReflTransGen r x ⟨(u, v), h.1⟩ := R.reflTransGen_of_fst_eq (fun a => Or.inl rfl) hx
        refine (h₁.tail (Or.inr ⟨rfl, hne _ fun he => h.2 he⟩)).trans (ih _ y rfl hy)
  unfold CombinatorialMap.IsBridge
  rw [key]
  exact isBridge_iff.symm

/-- In a planar rotation system, an edge is a bridge iff its two darts lie on one face. -/
theorem isBridge_iff_sameFace (hR : R.IsPlanar) (d : G.Dart) : G.IsBridge d.edge ↔ R.toMap.SameFace d d.symm := by
  rw [← isBridge_toMap_iff]
  exact CombinatorialMap.isBridge_iff_sameFace hR (by simp)

/-- A map whose darts correspond to the darts of `G`, reversal to reversal, with the darts at a vertex of `G` forming
one vertex of the map, comes from a rotation system of `G`. This gives the rotation system of a simple graph from a
map, for instance from a contraction whose parallel edges have been removed. -/
theorem exists_toMap_eq_comap {D : Type*} [Finite D] (M : CombinatorialMap D) (f : G.Dart → D)
    (hf : Function.Injective f) (hrange : Set.range f = M.darts) (hrev : ∀ d, f d.symm = M.rev (f d))
    (hvert : ∀ d d', d.fst = d'.fst ↔ M.SameVertex (f d) (f d')) :
    ∃ R : G.RotationSystem, R.toMap = M.comap f hf hrange.ge := by
  set N := M.comap f hf hrange.ge
  have hrev' : ∀ d, N.rev d = d.symm := fun d => hf (by
    rw [CombinatorialMap.apply_rev_comap (M := M) (f := f) (hf := hf) (h := hrange.ge), hrev])
  have hsv : ∀ d d', N.SameVertex d d' ↔ d.fst = d'.fst := fun d d' => by
    rw [CombinatorialMap.sameVertex_comap_iff, hvert]
  have hfst : ∀ d, (N.rot d).fst = d.fst := fun d =>
    ((hsv _ _).1 (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))).symm
  refine ⟨⟨N.rot, hfst, fun v => ⟨N.rot.bijOn' (fun d hd => (hfst d).trans hd) (fun d hd => ?_),
    fun x hx y hy => (hsv x y).2 (hx.trans hy.symm)⟩⟩, ?_⟩
  · have h := hfst (N.rot.symm d)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans hd
  · have hext : ∀ M₁ M₂ : CombinatorialMap G.Dart, M₁.rot = M₂.rot → M₁.rev = M₂.rev → M₁ = M₂ := by
      rintro ⟨⟩ ⟨⟩ h₁ h₂
      cases h₁
      cases h₂
      rfl
    exact hext _ _ rfl (Equiv.ext fun d => (hrev' d).symm)

end RotationSystem

end SimpleGraph
