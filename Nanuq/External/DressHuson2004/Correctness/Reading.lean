module

public import Nanuq.External.DressHuson2004.Correctness.Walks
public import Nanuq.External.DressHuson2004.Correctness.Finite
public import Nanuq.Basic.Planar.Bridge

/-!
# Reading a map on `ℕ` as a simple graph

`MapReading M G R f`: the map `M` on `ℕ` is the rotation system `R` of the simple graph `G` on `Fin n`, through the
bijection `f` of the darts of `G` with those of `M` (the part of `IsReading` of `Correctness.lean` that concerns the
map). A map without loops and parallel edges, with finitely many darts, has such a reading, every vertex of `G` having
a dart (`exists_mapReading`); and the vertices, faces, walks, cycles, degrees, edges and planarity of `M` are those of
`G` and `R`. With a drawing of `G` inducing `R`, the frontier edges are the edges with a dart on the face of the map
that is the outer face (`SimpleGraph.PlaneDrawing.exists_dartFace_eq_outerFace`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

/-- The map `M` on `ℕ` is the rotation system `R` of the simple graph `G`, through the bijection `f` of the darts of
`G` with the darts of `M`: `f` sends the next dart at a vertex to the next dart, and the reverse dart to the reverse
dart. -/
structure MapReading (M : CombinatorialMap ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (R : G.RotationSystem)
    (f : G.Dart → ℕ) : Prop where
  injective : Function.Injective f
  range_eq : Set.range f = M.darts
  rot : ∀ d, f (R.rot d) = M.rot (f d)
  rev : ∀ d, f d.symm = M.rev (f d)

variable {M : CombinatorialMap ℕ}

/-- The reverse of a dart is a dart. -/
private theorem reading_rev_mem {k : ℕ} (hk : k ∈ M.darts) : M.rev k ∈ M.darts := fun h =>
  hk (by rw [M.rev_rev] at h; exact h.symm)

/-- Two maps with the same rotation and reversal are equal. -/
private theorem reading_map_ext {D : Type*} {M₁ M₂ : CombinatorialMap D} (hrot : ∀ x, M₁.rot x = M₂.rot x)
    (hrev : ∀ x, M₁.rev x = M₂.rev x) : M₁ = M₂ := by
  obtain ⟨r₁, v₁, _, _⟩ := M₁
  obtain ⟨r₂, v₂, _, _⟩ := M₂
  obtain rfl : r₁ = r₂ := Equiv.ext hrot
  obtain rfl : v₁ = v₂ := Equiv.ext hrev
  rfl

/-- A list of darts, each leaving the vertex where the previous one arrives, is a walk. -/
private theorem dartWalk_of_getD {a b : ℕ} (l : List ℕ) (hmem : ∀ k ∈ l, k ∈ M.darts)
    (hstart : M.SameVertex a (l.getD 0 b))
    (hstep : ∀ i, i + 1 < l.length → M.SameVertex (M.rev (l.getD i 0)) (l.getD (i + 1) 0))
    (hend : ∀ i, i + 1 = l.length → M.SameVertex (M.rev (l.getD i 0)) b) : DartWalk M a l b := by
  induction l generalizing a with
  | nil => exact hstart
  | cons k l ih =>
    refine ⟨hmem k List.mem_cons_self, hstart, ih (fun k hk => hmem k (List.mem_cons_of_mem _ hk)) ?_
      (fun i hi => hstep (i + 1) (by simp only [List.length_cons]; omega))
      (fun i hi => hend (i + 1) (by simp only [List.length_cons]; omega))⟩
    cases l with
    | nil => exact hend 0 rfl
    | cons k' l => exact hstep 0 (by simp)

/-- **A map without loops and parallel edges is the rotation system of a simple graph**: its vertices are the orbits
of the rotation, numbered by `Fin n`, two of them adjacent when an edge joins them, and every vertex has a dart. -/
theorem exists_mapReading {N : ℕ} (hN : ∀ k ∈ M.darts, k < N)
    (hloop : ∀ k ∈ M.darts, ¬ M.SameVertex k (M.rev k))
    (hmulti : ∀ k ∈ M.darts, ∀ k' ∈ M.darts, M.SameVertex k k' → M.SameVertex (M.rev k) (M.rev k') → k = k') :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (R : G.RotationSystem) (f : G.Dart → ℕ),
      MapReading M G R f ∧ ∀ v, ∃ d : G.Dart, d.fst = v := by
  have hN' : ∀ k, N ≤ k → M.rev k = k := fun k hk => by
    by_contra h
    exact absurd (hN k h) (not_lt.2 hk)
  have hfin : M.vertices.Finite := by
    have hV : M.vertices = (fun x => {y | M.SameVertex x y}) '' M.darts := rfl
    rw [hV]
    exact ((Set.finite_Iio N).subset fun k hk => hN k hk).image _
  have := hfin.to_subtype
  -- the vertices of the map, numbered
  obtain ⟨vtx, hvtx, hsurj⟩ : ∃ vtx : (k : ℕ) → k ∈ M.darts → Fin (Nat.card M.vertices),
      (∀ a ha b hb, vtx a ha = vtx b hb ↔ M.SameVertex a b) ∧ ∀ v, ∃ k hk, vtx k hk = v := by
    refine ⟨fun k hk => Finite.equivFin M.vertices ⟨{y | M.SameVertex k y}, k, hk, rfl⟩, fun a ha b hb => ?_,
      fun v => ?_⟩
    · simp only [EmbeddingLike.apply_eq_iff_eq]
      constructor
      · intro h
        have h' : {y | M.SameVertex a y} = {y | M.SameVertex b y} := congrArg Subtype.val h
        have hb' : b ∈ {y | M.SameVertex b y} := Equiv.Perm.SameCycle.refl _ _
        rw [← h'] at hb'
        exact hb'
      · intro h
        ext y
        exact ⟨fun hy => Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm h) hy,
          fun hy => Equiv.Perm.SameCycle.trans h hy⟩
    · obtain ⟨⟨O, k, hk, rfl⟩, hO⟩ := (Finite.equivFin M.vertices).surjective v
      exact ⟨k, hk, hO⟩
  have hrr : ∀ k (hk : k ∈ M.darts), vtx (M.rev (M.rev k)) (reading_rev_mem (reading_rev_mem hk)) = vtx k hk :=
    fun k hk => (hvtx _ _ _ _).2 (by rw [M.rev_rev]; exact Equiv.Perm.SameCycle.refl _ _)
  -- the graph: two vertices are adjacent when an edge joins them
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin (Nat.card M.vertices)), ∀ u v,
      G.Adj u v ↔ ∃ k, ∃ hk : k ∈ M.darts, vtx k hk = u ∧ vtx (M.rev k) (reading_rev_mem hk) = v :=
    ⟨{ Adj := fun u v => ∃ k, ∃ hk : k ∈ M.darts, vtx k hk = u ∧ vtx (M.rev k) (reading_rev_mem hk) = v
       symm := ⟨fun _ _ ⟨k, hk, hu, hv⟩ => ⟨M.rev k, reading_rev_mem hk, hv, (hrr k hk).trans hu⟩⟩
       loopless := ⟨fun _ ⟨k, hk, hu, hv⟩ => hloop k hk ((hvtx _ _ _ _).1 (hu.trans hv.symm))⟩ },
      fun _ _ => Iff.rfl⟩
  -- the dart of the map of each dart of the graph
  choose f hfd hf1 hf2 using fun d : G.Dart => (hG d.fst d.snd).1 d.adj
  have huniq : ∀ (d : G.Dart) k (hk : k ∈ M.darts), vtx k hk = d.fst →
      vtx (M.rev k) (reading_rev_mem hk) = d.snd → f d = k := fun d k hk h1 h2 =>
    hmulti _ (hfd d) _ hk ((hvtx _ _ _ _).1 ((hf1 d).trans h1.symm))
      ((hvtx _ _ _ _).1 ((hf2 d).trans h2.symm))
  have hinj : Function.Injective f := by
    intro d d' h
    have h1 : M.SameVertex (f d) (f d') := h ▸ Equiv.Perm.SameCycle.refl _ _
    have h2 : M.SameVertex (M.rev (f d)) (M.rev (f d')) := h ▸ Equiv.Perm.SameCycle.refl _ _
    exact SimpleGraph.Dart.ext _ _ (Prod.ext ((hf1 d).symm.trans (((hvtx _ _ _ _).2 h1).trans (hf1 d')))
      ((hf2 d).symm.trans (((hvtx _ _ _ _).2 h2).trans (hf2 d'))))
  have hrev : ∀ d : G.Dart, f d.symm = M.rev (f d) := fun d =>
    huniq d.symm (M.rev (f d)) (reading_rev_mem (hfd d)) (hf2 d) ((hrr _ (hfd d)).trans (hf1 d))
  have hrange : Set.range f = M.darts := by
    ext k
    constructor
    · rintro ⟨d, rfl⟩
      exact hfd d
    · intro hk
      exact ⟨⟨(vtx k hk, vtx (M.rev k) (reading_rev_mem hk)), (hG _ _).2 ⟨k, hk, rfl, rfl⟩⟩,
        huniq _ k hk rfl rfl⟩
  -- the rotation system, from the map read on `Fin N`
  let f' : G.Dart → Fin N := fun d => ⟨f d, hN _ (hfd d)⟩
  have hf' : Function.Injective f' := fun d d' h => hinj (congrArg Fin.val h)
  have hrange' : Set.range f' = (toFin M N).darts := by
    ext i
    rw [mem_darts_toFin_iff hN' i]
    constructor
    · rintro ⟨d, rfl⟩
      exact hfd d
    · intro hi
      rw [← hrange] at hi
      obtain ⟨d, hd⟩ := hi
      exact ⟨d, Fin.ext hd⟩
  have hrev' : ∀ d, f' d.symm = (toFin M N).rev (f' d) := fun d => Fin.ext (by
    rw [val_rev_toFin hN']
    exact hrev d)
  have hvert' : ∀ d d', d.fst = d'.fst ↔ (toFin M N).SameVertex (f' d) (f' d') := fun d d' => by
    rw [sameVertex_toFin_iff hN']
    show d.fst = d'.fst ↔ M.SameVertex (f d) (f d')
    rw [← hvtx _ (hfd d) _ (hfd d'), hf1, hf1]
  obtain ⟨R, hR⟩ := SimpleGraph.RotationSystem.exists_toMap_eq_comap (toFin M N) f' hf' hrange' hrev' hvert'
  refine ⟨Nat.card M.vertices, G, R, f, ⟨hinj, hrange, fun d => ?_, hrev⟩, fun v => ?_⟩
  · have h1 := CombinatorialMap.apply_rot_comap (M := toFin M N) (hf := hf') (h := hrange'.ge) d
    rw [← hR] at h1
    have h2 := congrArg Fin.val h1
    rw [val_rot_toFin hN'] at h2
    exact h2
  · obtain ⟨k, hk, rfl⟩ := hsurj v
    exact ⟨⟨(vtx k hk, vtx (M.rev k) (reading_rev_mem hk)), (hG _ _).2 ⟨k, hk, rfl, rfl⟩⟩, rfl⟩

namespace MapReading

variable {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem} {f : G.Dart → ℕ}

/-- The image of a dart is a dart. -/
theorem mem_darts (h : MapReading M G R f) (d : G.Dart) : f d ∈ M.darts := by
  rw [← h.range_eq]
  exact ⟨d, rfl⟩

/-- Every dart of the map is the image of a dart. -/
theorem exists_eq (h : MapReading M G R f) {k : ℕ} (hk : k ∈ M.darts) : ∃ d, f d = k := by
  rw [← h.range_eq] at hk
  exact hk

/-- The face permutation of the map is that of the rotation system. -/
theorem face_apply (h : MapReading M G R f) (d : G.Dart) : f (R.toMap.face d) = M.face (f d) := by
  rw [SimpleGraph.RotationSystem.face_toMap_apply, h.rot, h.rev]
  rfl

/-- Two darts are at one vertex of the map iff they leave one vertex of the graph. -/
theorem sameVertex_iff (h : MapReading M G R f) (d d' : G.Dart) : M.SameVertex (f d) (f d') ↔ d.fst = d'.fst := by
  show M.rot.SameCycle (f d) (f d') ↔ d.fst = d'.fst
  rw [← finite_sameCycle_iff_of_semiconj h.injective h.rot]
  constructor
  · rintro ⟨i, rfl⟩
    have := finite_apply_zpow_of_semiconj (f := fun x : G.Dart => x.fst) (σ' := R.rot)
      (σ := (1 : Equiv.Perm (Fin n))) (fun x => R.fst_rot x) i d
    rw [one_zpow] at this
    exact this.symm
  · intro hd
    exact (R.isCycleOn d.fst).2 rfl hd.symm

/-- The faces of the map are those of the rotation system. -/
theorem sameFace_iff (h : MapReading M G R f) (d d' : G.Dart) : M.SameFace (f d) (f d') ↔ R.toMap.SameFace d d' := by
  exact (finite_sameCycle_iff_of_semiconj h.injective h.face_apply).symm

/-- The rotation system is planar when the map read on `Fin N` is (`CombinatorialMap.isPlanar_comap_iff`). -/
theorem isPlanar (h : MapReading M G R f) {N : ℕ} (hN : ∀ k, N ≤ k → M.rev k = k) (hM : (toFin M N).IsPlanar) :
    R.IsPlanar := by
  have hlt : ∀ d, f d < N := fun d => by
    by_contra hc
    exact h.mem_darts d (hN _ (not_lt.1 hc))
  let f' : G.Dart → Fin N := fun d => ⟨f d, hlt d⟩
  have hf' : Function.Injective f' := fun d d' e => h.injective (congrArg Fin.val e)
  have hrange : (toFin M N).darts ⊆ Set.range f' := fun i hi => by
    obtain ⟨d, hd⟩ := h.exists_eq ((mem_darts_toFin_iff hN i).1 hi)
    exact ⟨d, Fin.ext hd⟩
  have heq : R.toMap = (toFin M N).comap f' hf' hrange := by
    apply reading_map_ext
    · intro d
      apply hf'
      rw [CombinatorialMap.apply_rot_comap (M := toFin M N) (f := f') (hf := hf') (h := hrange)]
      apply Fin.ext
      rw [val_rot_toFin hN]
      exact h.rot d
    · intro d
      apply hf'
      rw [CombinatorialMap.apply_rev_comap (M := toFin M N) (f := f') (hf := hf') (h := hrange)]
      apply Fin.ext
      rw [val_rev_toFin hN]
      exact h.rev d
  unfold SimpleGraph.RotationSystem.IsPlanar
  rw [heq, CombinatorialMap.isPlanar_comap_iff]
  exact hM

/-- The graph has half as many edges as the map has darts. -/
theorem two_mul_ncard_edgeSet (h : MapReading M G R f) : 2 * G.edgeSet.ncard = M.darts.ncard := by
  rw [← h.range_eq, Set.ncard_range_of_injective h.injective, Nat.card_eq_fintype_card,
    SimpleGraph.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- A dart alone at its vertex leaves a vertex of degree one. -/
theorem ncard_neighborSet (h : MapReading M G R f) (d : G.Dart) (hrot : M.rot (f d) = f d) :
    (G.neighborSet d.fst).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨d.snd, ?_⟩
  ext w
  rw [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
  constructor
  · intro hw
    have hs : M.SameVertex (f d) (f ⟨(d.fst, w), hw⟩) := (h.sameVertex_iff _ _).2 rfl
    have hdd := h.injective (Equiv.Perm.SameCycle.eq_of_left hs hrot)
    exact (congrArg (fun x : G.Dart => x.snd) hdd).symm
  · rintro rfl
    exact d.adj

/-- A walk of the map is the image of a walk of the graph. -/
theorem exists_walk (h : MapReading M G R f) (d₀ d₁ : G.Dart) {w : List ℕ} (hw : DartWalk M (f d₀) w (f d₁)) :
    ∃ p : G.Walk d₀.fst d₁.fst, p.darts.map f = w := by
  induction w generalizing d₀ with
  | nil => exact ⟨SimpleGraph.Walk.nil.copy rfl ((h.sameVertex_iff d₀ d₁).1 hw), by simp⟩
  | cons k w ih =>
    obtain ⟨hk, hsv, hw⟩ := hw
    obtain ⟨d, rfl⟩ := h.exists_eq hk
    rw [← h.rev] at hw
    obtain ⟨p, hp⟩ := ih d.symm hw
    refine ⟨(SimpleGraph.Walk.cons d.adj (p.copy (SimpleGraph.Dart.fst_symm d) rfl)).copy
      ((h.sameVertex_iff d₀ d).1 hsv).symm rfl, ?_⟩
    rw [SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_copy, List.map_cons, hp]

/-- A cycle of the map is the image of a cycle of the graph. -/
theorem exists_isCycle (h : MapReading M G R f) {w : List ℕ} (hw : DartCycle M w) :
    ∃ (u : Fin n) (c : G.Walk u u), c.IsCycle ∧ c.darts.map f = w := by
  obtain ⟨hlen, hmem, hcons, hpw⟩ := hw
  obtain ⟨k₀, rest, rfl⟩ : ∃ k₀ rest, w = k₀ :: rest := by
    cases w with
    | nil => simp at hlen
    | cons k₀ rest => exact ⟨k₀, rest, rfl⟩
  obtain ⟨d₀, hd₀⟩ := h.exists_eq (hmem k₀ List.mem_cons_self)
  have hwalk : DartWalk M (f d₀) (k₀ :: rest) (f d₀) := by
    refine dartWalk_of_getD _ hmem ?_ (fun i hi => ?_) (fun i hi => ?_)
    · rw [hd₀]
      exact Equiv.Perm.SameCycle.refl _ _
    · have := hcons i (by omega)
      rwa [Nat.mod_eq_of_lt hi] at this
    · have := hcons i (by omega)
      rw [hi, Nat.mod_self, List.getD_cons_zero] at this
      rw [hd₀]
      exact this
  obtain ⟨c, hc⟩ := h.exists_walk d₀ d₀ hwalk
  refine ⟨d₀.fst, c, ?_, hc⟩
  have hclen : c.length = (k₀ :: rest).length := by
    rw [← SimpleGraph.Walk.length_darts, ← hc, List.length_map]
  rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length, SimpleGraph.Walk.isPath_def,
    SimpleGraph.Walk.support_dropLast (SimpleGraph.Walk.not_nil_iff_lt_length.2 (by omega)),
    ← SimpleGraph.Walk.map_fst_darts]
  refine ⟨?_, by omega⟩
  rw [← hc, List.pairwise_map] at hpw
  exact List.pairwise_map.2 (hpw.imp fun hne heq => hne ((h.sameVertex_iff _ _).2 heq))

/-- In a planar rotation system, an edge whose two darts lie on one face is a bridge
(`SimpleGraph.RotationSystem.isBridge_iff_sameFace`). -/
theorem isBridge (h : MapReading M G R f) (hR : R.IsPlanar) (d : G.Dart) (hd : M.SameFace (f d) (M.rev (f d))) :
    G.IsBridge d.edge := by
  rw [R.isBridge_iff_sameFace hR d, ← h.sameFace_iff, h.rev]
  exact hd

/-! ### Drawings -/

variable {D : G.PlaneDrawing}

/-- The frontier edges of a drawing inducing the map are the edges with a dart on the face of the map of a dart `d₀`
whose face on the right is the outer face (`SimpleGraph.PlaneDrawing.exists_dartFace_eq_outerFace`). -/
theorem frontierEdges_eq (h : MapReading M G D.rotationSystem f) (hG : G.Connected) {d₀ : G.Dart}
    (hd₀ : D.dartFace d₀ = D.outerFace) :
    D.frontierEdges = {e | ∃ d : G.Dart, d.edge = e ∧ M.SameFace (f d₀) (f d)} := by
  have : Nontrivial (Fin n) := ⟨⟨d₀.fst, d₀.snd, d₀.adj.ne⟩⟩
  obtain ⟨d₁, hd₁, hE, -⟩ := D.exists_dartFace_eq_outerFace hG
  have h01 : D.rotationSystem.toMap.SameFace d₀ d₁ :=
    (D.dartFace_eq_dartFace_iff hG d₀ d₁).1 (hd₀.trans hd₁.symm)
  ext e
  rw [hE e, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, hde, hd⟩
    exact ⟨d, hde, (h.sameFace_iff d₀ d).2 (Equiv.Perm.SameCycle.trans h01 hd)⟩
  · rintro ⟨d, hde, hd⟩
    exact ⟨d, hde, Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm h01) ((h.sameFace_iff d₀ d).1 hd)⟩

/-- The frontier vertices of a drawing inducing the map are the tails of the darts on the face of the map of a dart
`d₀` whose face on the right is the outer face. -/
theorem frontierVerts_eq (h : MapReading M G D.rotationSystem f) (hG : G.Connected) {d₀ : G.Dart}
    (hd₀ : D.dartFace d₀ = D.outerFace) :
    D.frontierVerts = {v | ∃ d : G.Dart, d.fst = v ∧ M.SameFace (f d₀) (f d)} := by
  have : Nontrivial (Fin n) := ⟨⟨d₀.fst, d₀.snd, d₀.adj.ne⟩⟩
  obtain ⟨d₁, hd₁, -, hV⟩ := D.exists_dartFace_eq_outerFace hG
  have h01 : D.rotationSystem.toMap.SameFace d₀ d₁ :=
    (D.dartFace_eq_dartFace_iff hG d₀ d₁).1 (hd₀.trans hd₁.symm)
  ext v
  rw [hV v, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, hdv, hd⟩
    exact ⟨d, hdv, (h.sameFace_iff d₀ d).2 (Equiv.Perm.SameCycle.trans h01 hd)⟩
  · rintro ⟨d, hdv, hd⟩
    exact ⟨d, hdv, Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm h01) ((h.sameFace_iff d₀ d).1 hd)⟩

/-- The edges of the boundary of the face on the right of a dart `d` are those with a dart on the face of the map of
`f d` (`SimpleGraph.PlaneDrawing.boundary_adj_iff`). -/
theorem boundary_adj_iff (h : MapReading M G D.rotationSystem f) (hG : G.Connected) (d : G.Dart) (u v : Fin n) :
    (D.boundary (D.dartFace d)).Adj u v ↔ ∃ d' : G.Dart, d'.edge = s(u, v) ∧ M.SameFace (f d) (f d') := by
  rw [D.boundary_adj_iff (D.dartFace_mem_faces d)]
  constructor
  · rintro ⟨d', he, hf⟩
    exact ⟨d', he, (h.sameFace_iff d d').2 ((D.dartFace_eq_dartFace_iff hG d d').1 hf.symm)⟩
  · rintro ⟨d', he, hf⟩
    exact ⟨d', he, ((D.dartFace_eq_dartFace_iff hG d d').2 ((h.sameFace_iff d d').1 hf)).symm⟩

end MapReading

end External.DressHuson2004.CNA
