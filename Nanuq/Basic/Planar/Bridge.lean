module

public import Nanuq.Basic.Planar.Subgraph
public import Nanuq.Basic.Planar.FaceWalk
public import Nanuq.Basic.Planar.Bridge.Rotation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The rotation system of a plane graph

A polygonal drawing of a graph gives a rotation system: at each vertex, the darts in the anticlockwise order of the
first segments of their arcs. It is planar, and for a connected graph its faces are those of the drawing: each dart
`d` has a face on its right near its tail, `dartFace d`; two darts have the same one iff they lie on the same face of
the rotation system, every face arises, and the edges on the frontier of a face are those with a dart on it.

## Main definitions

* `dir d`: the direction in which the arc of `d` leaves the point of its tail.
* `rotationSystem`: the rotation system of the drawing.
* `dartFace d`: the face on the right of `d` near its tail.

## Main results

* `gap_rot_le`, `rot_rotationSystem_eq_of`: the rotation sends each dart to the dart at its tail at the least angle
  anticlockwise from it.
* `isPlanar_rotationSystem`: the rotation system of a drawing is planar.
* `dartFace_mem_faces`, `dartFace_face`, `dartFace_eq_dartFace_iff`, `exists_dartFace_eq`: the faces of the drawing
  correspond to the faces of the rotation system.
* `arc_subset_frontier_iff`, `boundary_adj_iff`, `pos_mem_frontier_iff`: the edges and vertices on the frontier of a
  face are those of the darts on the corresponding face of the rotation system.
* `exists_dartFace_eq_outerFace`: the frontier edges and vertices are those of the darts of one face of the rotation
  system, the outer face.
* `boundary_connected`: the boundary of a face of a connected plane graph is connected.
* `mem_edgeSet_of_dartFace_eq`, `exists_dartFace_eq_of_mem_edgeSet`: the darts on a face bounded by the point set of a
  subgraph are those of its edges; `dartFace_ne_symm`: the two darts of an edge of a cycle lie on different faces.
* `mapDart_rot_rotationSystem_mono`, `rot_rotationSystem_map`: the rotation system of the drawing of a spanning
  subgraph is a deletion, and transport along an isomorphism commutes with taking rotation systems.

## Proofs

Near the point of a vertex, the drawing is the union of the first segments of the arcs at the vertex, and the rest of
a small disc consists of sectors between consecutive darts (`Complex.fan`); the sector just clockwise of `d` lies
in `dartFace d`. Along the arc of `d`, sectors on the right of its corners and thin strips on the right of its
segments link the sector clockwise of `d` at its tail with the sector anticlockwise of `d.symm` at its head
(`Complex.fan_subset_chain`), which gives `dartFace_face`. For a connected graph every face of the drawing is on
the right of a dart, so the faces of the rotation system map onto those of the drawing; Euler's formula for the
drawing (`euler`) against the bound `V - E + F ≤ 2C` for the map (`CombinatorialMap.eulerChar_le`) makes this map
injective and the rotation system planar. A disconnected graph is planar component by component.
-/

@[expose] public noncomputable section

open Set Topology Filter Metric Complex

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing)

/-- The direction in which the arc of the dart `d` leaves the point of its tail `d.fst`: the direction of the first
segment of the arc from that end. -/
def dir (d : G.Dart) : ℂ :=
  if (D.arc d.edge).start = D.pos d.fst then (D.arc d.edge).startDir else (D.arc d.edge).reverse.startDir

/-- The darts at `v`, in the anticlockwise order of their directions, starting from the least argument. -/
def dartsAt [Finite V] (v : V) : List {d : G.Dart // d.fst = v} :=
  letI := Fintype.ofFinite {d : G.Dart // d.fst = v}
  Finset.univ.toList.mergeSort fun a b => decide (Complex.arg (D.dir a.1) ≤ Complex.arg (D.dir b.1))

/-- The list of the darts at `v` has each of them once. -/
theorem nodup_dartsAt [Finite V] (v : V) : (D.dartsAt v).Nodup := by
  unfold dartsAt
  exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

/-- The list of the darts at `v` has all of them. -/
theorem mem_dartsAt [Finite V] {v : V} (x : {d : G.Dart // d.fst = v}) : x ∈ D.dartsAt v := by
  unfold dartsAt
  exact (List.mergeSort_perm _ _).mem_iff.2 (Finset.mem_toList.2 (@Finset.mem_univ _ (Fintype.ofFinite _) x))

open scoped Classical in
/-- The rotation system of the drawing: each dart goes to the next dart anticlockwise at its tail. -/
def rotationSystem [Finite V] : G.RotationSystem where
  rot := (Equiv.sigmaFiberEquiv fun d : G.Dart => d.fst).permCongr
    (Equiv.Perm.sigmaCongrRight fun v => (D.dartsAt v).formPerm)
  fst_rot d := ((D.dartsAt d.fst).formPerm ⟨d, rfl⟩).2
  isCycleOn v := Equiv.Perm.isCycleOn_permCongr_sigmaCongrRight _ _ v fun x y =>
    (List.Nodup.isCycleOn_formPerm (D.nodup_dartsAt v)).2 (D.mem_dartsAt x) (D.mem_dartsAt y)

open scoped Classical in
theorem rot_rotationSystem_apply [Finite V] (d : G.Dart) :
    D.rotationSystem.rot d = ((D.dartsAt d.fst).formPerm ⟨d, rfl⟩).1 :=
  rfl

/-- The face on the right of the dart `d` near its tail: the face that contains the points
`pos d.fst + r e^{-ir} dir d` for all small `r > 0`, which lie just clockwise of the first segment of the arc of `d`. -/
def dartFace (d : G.Dart) : Set ℂ :=
  {z | ∀ᶠ r : ℝ in 𝓝[>] 0, z ∈ connectedComponentIn D.pointsᶜ
    (D.pos d.fst + (r : ℂ) * Complex.exp (-((r : ℂ) * Complex.I)) * D.dir d)}

/-- The arc of a dart, run from the point of its tail: it starts at the tail, finishes at the head, leaves in the
direction `dir d`, and, run backwards, leaves the head in the direction `dir d.symm`. -/
theorem exists_orientedArc (d : G.Dart) : ∃ γ : PolygonalArc, γ.carrier = (D.arc d.edge).carrier ∧
    γ.inner = (D.arc d.edge).inner ∧ γ.start = D.pos d.fst ∧ γ.finish = D.pos d.snd ∧
    γ.startDir = D.dir d ∧ γ.reverse.startDir = D.dir d.symm := by
  have he : d.edge = s(d.fst, d.snd) := (Dart.sym2Mk_fst_snd d).symm
  have hm : s(D.pos d.fst, D.pos d.snd) = s((D.arc d.edge).start, (D.arc d.edge).finish) := by
    have := D.map_eq d.edge d.edge_mem
    rwa [he, Sym2.map_mk, ← he] at this
  have hne : D.pos d.fst ≠ D.pos d.snd := D.pos_injective.ne d.adj.ne
  have hsymm : D.arc d.symm.edge = D.arc d.edge := by rw [Dart.edge_symm]
  rcases Sym2.eq_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨D.arc d.edge, rfl, rfl, h1.symm, h2.symm, ?_, ?_⟩
    · rw [dir, ite_eq_left h1.symm]
    · have : (D.arc d.edge).start ≠ D.pos d.symm.fst := by
        rw [← h1]
        exact hne
      rw [dir, hsymm, ite_eq_right this]
  · refine ⟨(D.arc d.edge).reverse, by simp, by simp, by simp [h1], by simp [h2], ?_, ?_⟩
    · have : (D.arc d.edge).start ≠ D.pos d.fst := by
        rw [← h2]
        exact hne.symm
      rw [dir, ite_eq_right this]
    · have : (D.arc d.edge).start = D.pos d.symm.fst := by
        rw [← h2]
        rfl
      rw [dir, hsymm, ite_eq_left this]
      simp only [PolygonalArc.startDir, PolygonalArc.reverse, PolygonalArc.start, Function.comp_apply,
        Fin.rev_rev]
      show _ - (D.arc d.edge).corner (Fin.rev (Fin.rev 0)) = _
      rw [Fin.rev_rev]

theorem dir_ne_zero (d : G.Dart) : D.dir d ≠ 0 := by
  obtain ⟨γ, -, -, -, -, h, -⟩ := D.exists_orientedArc d
  rw [← h]
  exact γ.startDir_ne_zero

/-- Near the point of its tail, the arc of a dart is the ray in its direction. -/
private theorem exists_ball_inter_arc (d : G.Dart) : ∃ ε > 0, Metric.ball (D.pos d.fst) ε ∩ (D.arc d.edge).carrier =
    Metric.ball (D.pos d.fst) ε ∩ {z | ∃ t : ℝ, 0 ≤ t ∧ z = D.pos d.fst + t * D.dir d} := by
  obtain ⟨γ, hc, -, hs, -, hd, -⟩ := D.exists_orientedArc d
  rw [← hc, ← hs, ← hd]
  exact γ.exists_ball_inter_carrier

/-- The points of the ray of a dart near its tail are inner points of its arc. -/
private theorem exists_ray_mem_inner (d : G.Dart) : ∃ τ > 0, ∀ t : ℝ, 0 < t → t < τ →
    D.pos d.fst + t * D.dir d ∈ (D.arc d.edge).inner := by
  obtain ⟨γ, hc, hi, hs, hf, hd, -⟩ := D.exists_orientedArc d
  obtain ⟨ε, hε, hb⟩ := D.exists_ball_inter_arc d
  have hn := norm_pos_iff.2 (D.dir_ne_zero d)
  have hne : 0 < ‖D.pos d.snd - D.pos d.fst‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (D.pos_injective.ne d.adj.ne).symm)
  refine ⟨min ε ‖D.pos d.snd - D.pos d.fst‖ / ‖D.dir d‖, by positivity, fun t ht0 htτ => ?_⟩
  rw [lt_div_iff₀ hn] at htτ
  have hnorm : ‖(t : ℂ) * D.dir d‖ = t * ‖D.dir d‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hball : D.pos d.fst + t * D.dir d ∈ Metric.ball (D.pos d.fst) ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
    exact htτ.trans_le (min_le_left _ _)
  have hcar := ((Set.ext_iff.1 hb _).2 ⟨hball, t, ht0.le, rfl⟩).2
  rw [← hi]
  refine ⟨hc ▸ hcar, ?_⟩
  rintro (h | h)
  · rw [hs] at h
    have : (t : ℂ) * D.dir d = 0 := by linear_combination h
    simp [ht0.ne', D.dir_ne_zero d] at this
  · rw [hf] at h
    have : ‖D.pos d.snd - D.pos d.fst‖ = t * ‖D.dir d‖ := by rw [← h, add_sub_cancel_left, hnorm]
    linarith [min_le_right ε ‖D.pos d.snd - D.pos d.fst‖]

/-- Distinct darts at a vertex leave it in distinct directions. -/
theorem arg_dir_injOn (v : V) : InjOn (fun d => Complex.arg (D.dir d)) {d : G.Dart | d.fst = v} := by
  intro x hx y hy hxy
  simp only [mem_ofPred_eq] at hx hy hxy
  by_contra hne
  have hedge : x.edge ≠ y.edge := by
    intro h
    rcases (dart_edge_eq_iff x y).1 h with h | h
    · exact hne h
    · have : y.symm.fst = y.fst := by rw [← h, hx, hy]
      exact y.adj.ne (by simpa using this.symm)
  obtain ⟨τ, hτ, hin⟩ := D.exists_ray_mem_inner x
  obtain ⟨ε, hε, hb⟩ := D.exists_ball_inter_arc y
  have hnx := norm_pos_iff.2 (D.dir_ne_zero x)
  have hny := norm_pos_iff.2 (D.dir_ne_zero y)
  set t := min τ (ε / ‖D.dir x‖) / 2 with htdef
  have ht0 : 0 < t := by positivity
  have htτ : t < τ := by have := min_le_left τ (ε / ‖D.dir x‖); linarith
  have htε : t * ‖D.dir x‖ < ε := by
    have : t < ε / ‖D.dir x‖ := by have := min_le_right τ (ε / ‖D.dir x‖); linarith
    rwa [lt_div_iff₀ hnx] at this
  -- the two rays coincide
  have hg : gap (D.dir x) (D.dir y) = 2 * Real.pi := by
    rw [gap, hxy, sub_self, toIocMod_eq_iff]
    exact ⟨⟨Real.two_pi_pos, by simp⟩, -1, by simp⟩
  obtain ⟨μ, hμ, hdy⟩ : ∃ μ : ℝ, 0 < μ ∧ D.dir y = μ * D.dir x := by
    refine ⟨‖D.dir y‖ / ‖D.dir x‖, by positivity, ?_⟩
    conv_lhs => rw [eq_mul_exp_gap (D.dir y) (D.dir_ne_zero x)]
    rw [hg]
    push_cast
    rw [exp_two_pi_mul_I, mul_one]
  have hzx := hin t ht0 htτ
  have hzy : D.pos x.fst + t * D.dir x ∈ (D.arc y.edge).carrier := by
    have hball : D.pos x.fst + t * D.dir x ∈ Metric.ball (D.pos y.fst) ε := by
      rw [hy, ← hx, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le]
      exact htε
    refine ((Set.ext_iff.1 hb _).2 ⟨hball, t / μ, by positivity, ?_⟩).2
    rw [hy, ← hx, hdy]
    have : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    push_cast
    field_simp
  exact Set.disjoint_left.1 (D.disjoint_inner _ x.edge_mem _ y.edge_mem hedge) hzx hzy

variable [Finite V]

/-! ### The rotation at a vertex -/

/-- The rotation sends each dart to the dart at its tail at the least gap anticlockwise from it. -/
theorem gap_rot_le (d x : G.Dart) (hx : x.fst = d.fst) :
    gap (D.dir d) (D.dir (D.rotationSystem.rot d)) ≤ gap (D.dir d) (D.dir x) := by
  classical
  have h1 : (D.dartsAt d.fst).Pairwise fun a b => arg (D.dir a.1) ≤ arg (D.dir b.1) := by
    unfold dartsAt
    exact (List.pairwise_mergeSort
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
      (fun a b => by simpa using le_total _ _) _).imp fun h => by simpa using h
  have hs : (D.dartsAt d.fst).Pairwise fun a b => arg (D.dir a.1) < arg (D.dir b.1) :=
    (h1.and (D.nodup_dartsAt d.fst)).imp fun {a b} h => lt_of_le_of_ne h.1 fun he =>
      h.2 (Subtype.ext (D.arg_dir_injOn d.fst a.2 b.2 he))
  exact gap_formPerm_le (D.nodup_dartsAt _) (fun a => D.dir a.1) hs (D.mem_dartsAt ⟨d, rfl⟩)
    (D.mem_dartsAt ⟨x, hx⟩)

/-- A dart at the tail of `d` at the least gap anticlockwise from `d` is the next dart of the rotation. -/
theorem rot_rotationSystem_eq_of {d y : G.Dart} (hy : y.fst = d.fst)
    (h : ∀ x : G.Dart, x.fst = d.fst → gap (D.dir d) (D.dir y) ≤ gap (D.dir d) (D.dir x)) :
    D.rotationSystem.rot d = y :=
  D.arg_dir_injOn d.fst (D.rotationSystem.fst_rot d) hy
    (arg_eq_of_gap_eq (le_antisymm (D.gap_rot_le d y hy) (h _ (D.rotationSystem.fst_rot d))))

/-! ### Sectors at a vertex -/

/-- Near the point of `v`, the drawing is the union of the rays of the darts at `v`. -/
private theorem eventually_mem_points_iff (v : V) : ∀ᶠ z in 𝓝 (D.pos v),
    (z ∈ D.points ↔ z = D.pos v ∨ ∃ x : G.Dart, x.fst = v ∧ ∃ t : ℝ, 0 < t ∧ z = D.pos v + t * D.dir x) := by
  have h1 : ∀ x : G.Dart, ∀ᶠ z in 𝓝 (D.pos v), x.fst = v →
      (z ∈ (D.arc x.edge).carrier ↔ ∃ t : ℝ, 0 ≤ t ∧ z = D.pos v + t * D.dir x) := by
    intro x
    by_cases hx : x.fst = v
    · subst hx
      obtain ⟨ε, hε, hb⟩ := D.exists_ball_inter_arc x
      filter_upwards [Metric.ball_mem_nhds _ hε] with z hz _
      have := Set.ext_iff.1 hb z
      simp only [mem_inter_iff, mem_ofPred_eq] at this
      exact ⟨fun h => (this.1 ⟨hz, h⟩).2, fun h => (this.2 ⟨hz, h⟩).2⟩
    · exact Filter.Eventually.of_forall fun z h => absurd h hx
  have h2 : ∀ e : Sym2 V, ∀ᶠ z in 𝓝 (D.pos v), e ∈ G.edgeSet → v ∉ e → z ∉ (D.arc e).carrier := by
    intro e
    by_cases he : e ∈ G.edgeSet ∧ v ∉ e
    · have hpv : D.pos v ∉ (D.arc e).carrier := by
        intro hp
        have hin : D.pos v ∈ ({(D.arc e).start, (D.arc e).finish} : Set ℂ) := by
          by_contra hc
          exact D.pos_notMem_inner e he.1 v ⟨hp, hc⟩
        have hm : D.pos v ∈ e.map D.pos := by
          rw [D.map_eq e he.1]
          rcases hin with h | h
          · rw [h]
            exact Sym2.mem_mk_left _ _
          · rw [mem_singleton_iff.1 h]
            exact Sym2.mem_mk_right _ _
        obtain ⟨u, hu, huv⟩ := Sym2.mem_map.1 hm
        exact he.2 (D.pos_injective huv ▸ hu)
      filter_upwards [(D.arc e).isCompact_carrier.isClosed.isOpen_compl.mem_nhds hpv] with z hz _ _
      exact hz
    · exact Filter.Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ he
  have h3 : ∀ w : V, ∀ᶠ z in 𝓝 (D.pos v), w ≠ v → z ≠ D.pos w := by
    intro w
    by_cases hw : w = v
    · exact Filter.Eventually.of_forall fun z h => absurd hw h
    · have : D.pos v ∈ ({D.pos w} : Set ℂ)ᶜ := fun h => hw (D.pos_injective (mem_singleton_iff.1 h)).symm
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds this] with z hz _
      exact hz
  filter_upwards [Filter.eventually_all.2 h1, Filter.eventually_all.2 h2, Filter.eventually_all.2 h3]
    with z h1 h2 h3
  constructor
  · rintro (⟨w, rfl⟩ | hz)
    · by_cases hw : w = v
      · exact Or.inl (by rw [hw])
      · exact absurd rfl (h3 w hw)
    · simp only [mem_iUnion] at hz
      obtain ⟨e, he, hz⟩ := hz
      by_cases hv : v ∈ e
      · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
        obtain ⟨t, ht, rfl⟩ := (h1 ⟨(v, w), he⟩ rfl).1 hz
        rcases ht.lt_or_eq with ht | rfl
        · exact Or.inr ⟨⟨(v, w), he⟩, rfl, t, ht, rfl⟩
        · left
          simp
      · exact absurd hz (h2 e he hv)
  · rintro (rfl | ⟨x, hx, t, ht, rfl⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨x.edge, x.edge_mem, (h1 x hx).2 ⟨t, ht.le, rfl⟩⟩)

/-- The sector anticlockwise from a dart `x` at its tail, up to the next dart of the rotation, misses the drawing near
the tail. -/
private theorem exists_fan_subset_compl (x : G.Dart) : ∃ ρ > 0,
    fan (D.pos x.fst) (D.dir x) ρ 0 (gap (D.dir x) (D.dir (D.rotationSystem.rot x))) ⊆ D.pointsᶜ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (D.eventually_mem_points_iff x.fst)
  have hdx := norm_pos_iff.2 (D.dir_ne_zero x)
  refine ⟨ε / ‖D.dir x‖, by positivity, ?_⟩
  intro z hz hzp
  obtain ⟨t, ⟨ht0, htρ⟩, θ, ⟨hθ0, hθg⟩, rfl⟩ := mem_fan.1 hz
  have hzb : D.pos x.fst + t * exp (θ * I) * D.dir x ∈ Metric.ball (D.pos x.fst) ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_one]
    rwa [lt_div_iff₀ hdx] at htρ
  rcases (hball _ hzb).1 hzp with h | ⟨y, hy, τ, hτ, h⟩
  · have : (t : ℂ) * exp (θ * I) * D.dir x = 0 := by linear_combination h
    simp [ht0.ne', exp_ne_zero, D.dir_ne_zero x] at this
  · have hdy := eq_mul_exp_gap (D.dir y) (D.dir_ne_zero x)
    rw [hdy] at h
    have h' : (t : ℂ) * exp (θ * I) * D.dir x =
        ((τ * (‖D.dir y‖ / ‖D.dir x‖) : ℝ) : ℂ) * exp (gap (D.dir x) (D.dir y) * I) * D.dir x := by
      push_cast at h ⊢
      linear_combination h
    obtain ⟨k, hk⟩ := exists_int_of_mul_exp_eq ht0 (by positivity) (D.dir_ne_zero x) h'
    have hspec := D.gap_rot_le x y hy
    have := Real.int_eq_zero_of_mul_two_pi (x := θ - gap (D.dir x) (D.dir y)) (k := k) (by linarith)
      (by linarith [gap_le (D.dir x) (D.dir y)]) (by linarith [Real.pi_pos])
    rw [this] at hk
    simp at hk
    linarith

/-- The sector anticlockwise from `x` up to the next dart is the sector clockwise from the next dart. -/
private theorem fan_eq_fan_rot (x : G.Dart) (ρ : ℝ) :
    fan (D.pos x.fst) (D.dir x) ρ 0 (gap (D.dir x) (D.dir (D.rotationSystem.rot x))) =
      fan (D.pos (D.rotationSystem.rot x).fst) (D.dir (D.rotationSystem.rot x))
        (ρ / (‖D.dir (D.rotationSystem.rot x)‖ / ‖D.dir x‖)) (-gap (D.dir x) (D.dir (D.rotationSystem.rot x))) 0 := by
  have hμ : 0 < ‖D.dir (D.rotationSystem.rot x)‖ / ‖D.dir x‖ :=
    div_pos (norm_pos_iff.2 (D.dir_ne_zero _)) (norm_pos_iff.2 (D.dir_ne_zero _))
  rw [D.rotationSystem.fst_rot, fan_rebase' hμ (eq_mul_exp_gap _ (D.dir_ne_zero x)), neg_add_cancel, zero_add,
    div_mul_cancel₀ _ hμ.ne']

omit [Finite V] in
/-- `dartFace d` is the face of any point of a connected subset of the complement that contains the points defining
it. -/
private theorem dartFace_eq_of {d : G.Dart} {S : Set ℂ} (hS : IsPreconnected S) (hSX : S ⊆ D.pointsᶜ)
    (hev : ∀ᶠ r : ℝ in 𝓝[>] 0, D.pos d.fst + (r : ℂ) * exp (-((r : ℂ) * I)) * D.dir d ∈ S) {y : ℂ}
    (hy : y ∈ S) : D.dartFace d = connectedComponentIn D.pointsᶜ y := by
  have key : ∀ᶠ r : ℝ in 𝓝[>] 0, connectedComponentIn D.pointsᶜ
      (D.pos d.fst + (r : ℂ) * exp (-((r : ℂ) * I)) * D.dir d) = connectedComponentIn D.pointsᶜ y := by
    filter_upwards [hev] with r hr
    exact (connectedComponentIn_eq (hS.subset_connectedComponentIn hy hSX hr)).symm
  ext z
  constructor
  · intro h
    obtain ⟨r, h1, h2⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, z ∈ connectedComponentIn D.pointsᶜ
      (D.pos d.fst + (r : ℂ) * exp (-((r : ℂ) * I)) * D.dir d) from h).and key).exists
    rwa [h2] at h1
  · intro h
    show ∀ᶠ r : ℝ in 𝓝[>] 0, z ∈ connectedComponentIn D.pointsᶜ
      (D.pos d.fst + (r : ℂ) * exp (-((r : ℂ) * I)) * D.dir d)
    filter_upwards [key] with r hr
    rwa [hr]

/-- The sector clockwise from `d` at its tail, up to the previous dart, misses the drawing and lies in `dartFace d`. -/
private theorem exists_cfan (d : G.Dart) : ∃ ρ > 0, ∃ κ > 0, fan (D.pos d.fst) (D.dir d) ρ (-κ) 0 ⊆ D.pointsᶜ ∧
    ∀ y ∈ fan (D.pos d.fst) (D.dir d) ρ (-κ) 0, D.dartFace d = connectedComponentIn D.pointsᶜ y := by
  set x := D.rotationSystem.rot.symm d
  have hx : D.rotationSystem.rot x = d := Equiv.apply_symm_apply _ _
  obtain ⟨ρ, hρ, hsub⟩ := D.exists_fan_subset_compl x
  have heq := D.fan_eq_fan_rot x ρ
  rw [hx] at heq hsub
  rw [heq] at hsub
  have hμ : 0 < ‖D.dir d‖ / ‖D.dir x‖ :=
    div_pos (norm_pos_iff.2 (D.dir_ne_zero _)) (norm_pos_iff.2 (D.dir_ne_zero _))
  refine ⟨ρ / (‖D.dir d‖ / ‖D.dir x‖), div_pos hρ hμ, gap (D.dir x) (D.dir d), gap_pos _ _, hsub, fun y hy => ?_⟩
  exact D.dartFace_eq_of (isPreconnected_fan _ _ _ _ _) hsub
    (eventually_mem_fan _ _ (div_pos hρ hμ) (gap_pos _ _)) hy

/-- The sector anticlockwise from `x` at its tail, up to the next dart, misses the drawing and lies in the face on the
right of the next dart. -/
private theorem exists_afan (x : G.Dart) : ∃ ρ > 0,
    fan (D.pos x.fst) (D.dir x) ρ 0 (gap (D.dir x) (D.dir (D.rotationSystem.rot x))) ⊆ D.pointsᶜ ∧
    ∀ y ∈ fan (D.pos x.fst) (D.dir x) ρ 0 (gap (D.dir x) (D.dir (D.rotationSystem.rot x))),
      D.dartFace (D.rotationSystem.rot x) = connectedComponentIn D.pointsᶜ y := by
  obtain ⟨ρ, hρ, hsub⟩ := D.exists_fan_subset_compl x
  refine ⟨ρ, hρ, hsub, fun y hy => ?_⟩
  have heq := D.fan_eq_fan_rot x ρ
  have hμ : 0 < ‖D.dir (D.rotationSystem.rot x)‖ / ‖D.dir x‖ :=
    div_pos (norm_pos_iff.2 (D.dir_ne_zero _)) (norm_pos_iff.2 (D.dir_ne_zero _))
  rw [heq] at hsub hy
  exact D.dartFace_eq_of (isPreconnected_fan _ _ _ _ _) hsub
    (eventually_mem_fan _ _ (div_pos hρ hμ) (gap_pos _ _)) hy

omit [Finite V] in
/-- A face is the component of each of its points. -/
private theorem eq_cc_of_mem_faces {F : Set ℂ} (hF : F ∈ D.faces) {z : ℂ} (hz : z ∈ F) :
    F = connectedComponentIn D.pointsᶜ z := by
  obtain ⟨x, -, rfl⟩ := hF
  exact connectedComponentIn_eq hz

omit [Finite V] in
private theorem subset_compl_of_mem_faces {F : Set ℂ} (hF : F ∈ D.faces) : F ⊆ D.pointsᶜ := by
  obtain ⟨x, -, rfl⟩ := hF
  exact connectedComponentIn_subset _ _

/-- `dartFace d` is the component of each of its points. -/
private theorem dartFace_eq_cc {d : G.Dart} {z : ℂ} (hz : z ∈ D.dartFace d) :
    D.dartFace d = connectedComponentIn D.pointsᶜ z := by
  obtain ⟨ρ, hρ, κ, hκ, -, hface⟩ := D.exists_cfan d
  have hy := mem_fan_of_lt (c := D.pos d.fst) (w := D.dir d) (ρ := ρ) (κ := κ) (r := min ρ κ / 2) (by positivity)
    (by linarith [min_le_left ρ κ, lt_min hρ hκ]) (by linarith [min_le_right ρ κ, lt_min hρ hκ])
  rw [hface _ hy] at hz ⊢
  exact connectedComponentIn_eq hz

/-- Near the point of a vertex that is not isolated, every point off the drawing lies in `dartFace d` for a dart `d`
at the vertex: the dart that comes next anticlockwise. -/
private theorem eventually_mem_dartFace (v : V) (hv : ∃ w, G.Adj v w) : ∀ᶠ z in 𝓝 (D.pos v), z ∉ D.points →
    ∃ d : G.Dart, d.fst = v ∧ z ∈ D.dartFace d := by
  choose ρ hρ hsub hface using fun x => D.exists_afan x
  have hrad : ∀ x : G.Dart, ∀ᶠ z in 𝓝 (D.pos v), ‖z - D.pos v‖ < ρ x * ‖D.dir x‖ := fun x => by
    have : 0 < ρ x * ‖D.dir x‖ := mul_pos (hρ x) (norm_pos_iff.2 (D.dir_ne_zero x))
    filter_upwards [Metric.ball_mem_nhds _ this] with z hz
    rwa [Metric.mem_ball, dist_eq_norm] at hz
  filter_upwards [Filter.eventually_all.2 hrad, D.eventually_mem_points_iff v] with z hrz hpts hz
  have hzv : z ≠ D.pos v := fun h => hz (hpts.2 (Or.inl h))
  have hw0 : z - D.pos v ≠ 0 := sub_ne_zero.2 hzv
  have hwn : 0 < ‖z - D.pos v‖ := norm_pos_iff.2 hw0
  -- no dart at `v` points towards `z`
  have hdir : ∀ y : G.Dart, y.fst = v → gap (D.dir y) (z - D.pos v) < 2 * Real.pi := by
    intro y hy
    have hyn := norm_pos_iff.2 (D.dir_ne_zero y)
    refine lt_of_le_of_ne (gap_le _ _) fun h => hz (hpts.2 (Or.inr ⟨y, hy, ‖z - D.pos v‖ / ‖D.dir y‖,
      by positivity, ?_⟩))
    have e := eq_mul_exp_gap (z - D.pos v) (D.dir_ne_zero y)
    rw [h] at e
    push_cast at e
    rw [exp_two_pi_mul_I, mul_one] at e
    push_cast
    linear_combination e
  have : Nonempty {y : G.Dart // y.fst = v} := ⟨⟨⟨(v, hv.choose), hv.choose_spec⟩, rfl⟩⟩
  obtain ⟨⟨x, hx⟩, hmin⟩ := Finite.exists_min fun y : {y : G.Dart // y.fst = v} => gap (D.dir y.1) (z - D.pos v)
  have hrx : (D.rotationSystem.rot x).fst = v := (D.rotationSystem.fst_rot x).trans hx
  have hφ : gap (D.dir x) (z - D.pos v) < gap (D.dir x) (D.dir (D.rotationSystem.rot x)) := by
    by_contra hcon
    push Not at hcon
    rcases hcon.lt_or_eq with hlt | heq
    · have h1 := gap_eq_sub hlt
      have hm := hmin ⟨D.rotationSystem.rot x, hrx⟩
      simp only at hm
      linarith [gap_pos (D.dir x) (D.dir (D.rotationSystem.rot x))]
    · exact (hdir _ hrx).ne (gap_eq_of_arg_eq (arg_eq_of_gap_eq heq))
  have hzf : z ∈ fan (D.pos x.fst) (D.dir x) (ρ x) 0 (gap (D.dir x) (D.dir (D.rotationSystem.rot x))) := by
    have hxn := norm_pos_iff.2 (D.dir_ne_zero x)
    refine mem_fan.2 ⟨‖z - D.pos v‖ / ‖D.dir x‖, ⟨by positivity, ?_⟩, gap (D.dir x) (z - D.pos v),
      ⟨gap_pos _ _, hφ⟩, ?_⟩
    · rw [div_lt_iff₀ hxn]
      exact hrz x
    · rw [hx]
      have e := eq_mul_exp_gap (z - D.pos v) (D.dir_ne_zero x)
      linear_combination e
  exact ⟨_, hrx, by rw [hface x z hzf]; exact mem_connectedComponentIn hz⟩

/-- A point of the frontier of a face at a vertex that is not isolated: the face is on the right of a dart at the
vertex. -/
private theorem exists_dartFace_of_pos_mem_frontier {F : Set ℂ} (hF : F ∈ D.faces) {v : V} (hv : ∃ w, G.Adj v w)
    (h : D.pos v ∈ frontier F) : ∃ d : G.Dart, d.fst = v ∧ D.dartFace d = F := by
  obtain ⟨z, hz, hzF⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure h) _ (D.eventually_mem_dartFace v hv)
  obtain ⟨d, hd, hzd⟩ := hz (D.subset_compl_of_mem_faces hF hzF)
  exact ⟨d, hd, by rw [D.dartFace_eq_cc hzd, D.eq_cc_of_mem_faces hF hzF]⟩

theorem dartFace_mem_faces (d : G.Dart) : D.dartFace d ∈ D.faces := by
  obtain ⟨ρ, hρ, κ, hκ, hsub, hface⟩ := D.exists_cfan d
  have hy := mem_fan_of_lt (c := D.pos d.fst) (w := D.dir d) (ρ := ρ) (κ := κ) (r := min ρ κ / 2) (by positivity)
    (by linarith [min_le_left ρ κ, lt_min hρ hκ]) (by linarith [min_le_right ρ κ, lt_min hρ hκ])
  exact ⟨_, hsub hy, (hface _ hy).symm⟩

/-- The next dart on the boundary walk of a face has the same face on its right. The right side of the arc of `d`,
from the sector clockwise of `d` at its tail to the sector anticlockwise of `d.symm` at its head, lies in one face:
sectors at the corners of the arc and strips along its segments link them (`Complex.fan_subset_chain`). -/
theorem dartFace_face (d : G.Dart) : D.dartFace (D.rotationSystem.toMap.face d) = D.dartFace d := by
  rw [RotationSystem.face_toMap_apply]
  obtain ⟨γ, hc, hi, hs, hf, hd, hd'⟩ := D.exists_orientedArc d
  obtain ⟨ρ, hρ, κ, hκ, hsub, hface⟩ := D.exists_cfan d
  obtain ⟨ρ', hρ', hsub', hface'⟩ := D.exists_afan d.symm
  have hn : 0 < γ.n := γ.pos
  set n := γ.n with hndef
  set c : ℕ → ℂ := fun k => γ.corner ⟨min k n, by omega⟩ with hcdef
  have hck : ∀ k (hk : k ≤ n), c k = γ.corner ⟨k, by omega⟩ := fun k hk => by
    simp only [hcdef, min_eq_left hk]
  have hc0 : c 0 = D.pos d.fst := by
    rw [hck 0 (by omega), ← hs]
    rfl
  have hcn : c n = D.pos d.snd := by
    rw [hck n le_rfl, ← hf]
    rfl
  have hc1 : c 1 - c 0 = D.dir d := by
    rw [hck 1 hn, hck 0 (by omega), ← hd]
    rfl
  have hcn1 : c (n - 1) - c n = D.dir d.symm := by
    rw [hck (n - 1) (by omega), hck n le_rfl, ← hd']
    simp only [PolygonalArc.startDir, PolygonalArc.reverse, PolygonalArc.start, Function.comp_apply]
    congr 2
  have hseg : ∀ k (hk : k < n), segment ℝ (c k) (c (k + 1)) = γ.seg ⟨k, hk⟩ := fun k hk => by
    rw [hck k hk.le, hck (k + 1) hk]
    rfl
  have hunion : (⋃ k ∈ Iio n, segment ℝ (c k) (c (k + 1))) = (D.arc d.edge).carrier := by
    rw [← hc]
    ext z
    simp only [mem_iUnion, mem_Iio, PolygonalArc.carrier]
    constructor
    · rintro ⟨k, hk, hz⟩
      exact ⟨⟨k, hk⟩, by rwa [← hseg]⟩
    · rintro ⟨⟨k, hk⟩, hz⟩
      exact ⟨k, hk, by rwa [hseg]⟩
  set Y := range D.pos ∪ ⋃ e ∈ {e | e ∈ G.edgeSet ∧ e ≠ d.edge}, (D.arc e).carrier with hYdef
  have hY : IsClosed Y :=
    (Set.finite_range D.pos).isClosed.union
      ((Set.toFinite _).isClosed_biUnion fun e _ => (D.arc e).isCompact_carrier.isClosed)
  have hX : D.points ⊆ (⋃ k ∈ Iio n, segment ℝ (c k) (c (k + 1))) ∪ Y := by
    rintro z (hz | hz)
    · exact Or.inr (Or.inl hz)
    · simp only [mem_iUnion] at hz
      obtain ⟨e, he, hz⟩ := hz
      by_cases hed : e = d.edge
      · subst hed
        exact Or.inl (hunion ▸ hz)
      · exact Or.inr (Or.inr (mem_biUnion (x := e) ⟨he, hed⟩ hz))
  have hYd : ∀ k < n, ∀ x ∈ segment ℝ (c k) (c (k + 1)), x ≠ c 0 → x ≠ c n → x ∉ Y := by
    intro k hk x hx h0 hn' hxY
    have hxi : x ∈ (D.arc d.edge).inner := by
      rw [← hi]
      refine ⟨mem_iUnion.2 ⟨⟨k, hk⟩, by rwa [← hseg]⟩, ?_⟩
      rintro (h | h)
      · exact h0 (h.trans (by rw [hck 0 (by omega)]; rfl))
      · exact hn' ((mem_singleton_iff.1 h).trans (by rw [hck n le_rfl]; rfl))
    rcases hxY with ⟨w, rfl⟩ | hxY
    · exact D.pos_notMem_inner _ d.edge_mem w hxi
    · simp only [mem_iUnion] at hxY
      obtain ⟨e, ⟨he, hed⟩, hxe⟩ := hxY
      exact Set.disjoint_left.1 (D.disjoint_inner _ d.edge_mem _ he (Ne.symm hed)) hxi hxe
  have hinj : ∀ j ≤ n, ∀ k ≤ n, c j = c k → j = k := by
    intro j hj k hk h
    rw [hck j hj, hck k hk] at h
    exact congrArg Fin.val (γ.injective h)
  have hint : ∀ j < n, ∀ k < n, j ≠ k →
      segment ℝ (c j) (c (j + 1)) ∩ segment ℝ (c k) (c (k + 1)) ⊆ {c j, c (j + 1)} := by
    intro j hj k hk hjk
    rw [hseg j hj, hseg k hk, hck j hj.le, hck (j + 1) hj]
    exact γ.inter_subset ⟨j, hj⟩ ⟨k, hk⟩ fun h => hjk (congrArg Fin.val h)
  have hA : fan (c 0) (c 1 - c 0) ρ (-κ) 0 ⊆ D.pointsᶜ := by
    rw [hc1, hc0]
    exact hsub
  have hB : fan (c n) (c (n - 1) - c n) ρ' 0 (gap (D.dir d.symm) (D.dir (D.rotationSystem.rot d.symm))) ⊆
      D.pointsᶜ := by
    rw [hcn1, hcn]
    exact hsub'
  have hy₀ := mem_fan_of_lt (c := D.pos d.fst) (w := D.dir d) (ρ := ρ) (κ := κ) (r := min ρ κ / 2) (by positivity)
    (by linarith [min_le_left ρ κ, lt_min hρ hκ]) (by linarith [min_le_right ρ κ, lt_min hρ hκ])
  have hchain := fan_subset_chain hn c hinj hint hY hX hYd hρ hκ hρ' (gap_pos _ _) hA hB
    (by rw [hc1, hc0]; exact hy₀)
  set κ' := gap (D.dir d.symm) (D.dir (D.rotationSystem.rot d.symm)) with hκ'def
  have hκ' : 0 < κ' := gap_pos _ _
  have hy₁ : D.pos d.symm.fst + ((ρ' / 2 : ℝ) : ℂ) * exp (((κ' / 2 : ℝ) : ℂ) * I) * D.dir d.symm ∈
      fan (D.pos d.symm.fst) (D.dir d.symm) ρ' 0 κ' :=
    mem_fan.2 ⟨ρ' / 2, ⟨by positivity, by linarith⟩, κ' / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have h₁ : D.pos d.symm.fst + ((ρ' / 2 : ℝ) : ℂ) * exp (((κ' / 2 : ℝ) : ℂ) * I) * D.dir d.symm ∈
      connectedComponentIn D.pointsᶜ (D.pos d.fst + ((min ρ κ / 2 : ℝ) : ℂ) *
        exp (-(((min ρ κ / 2 : ℝ) : ℂ) * I)) * D.dir d) := by
    apply hchain
    rw [hcn1, hcn]
    exact hy₁
  rw [hface' _ hy₁, hface _ hy₀]
  exact (connectedComponentIn_eq h₁).symm

/-- Darts on one face of the rotation system have the same face on their right. -/
theorem dartFace_eq_of_sameFace {d d' : G.Dart} (h : D.rotationSystem.toMap.SameFace d d') :
    D.dartFace d' = D.dartFace d := by
  obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, D.dartFace_face, ih]

/-- A face meets the drawing in the point of some vertex. -/
private theorem exists_pos_mem_frontier [Nonempty V] {F : Set ℂ} (hF : F ∈ D.faces) : ∃ v, D.pos v ∈ frontier F := by
  have hFc := D.subset_compl_of_mem_faces hF
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := hF
    exact ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hFu : F ≠ univ := fun h => hFc (h ▸ mem_univ (D.pos v₀)) (Or.inl ⟨v₀, rfl⟩)
  obtain ⟨p, hp⟩ : (frontier F).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hc
    rcases hc with h | h
    exacts [hFne.ne_empty h, hFu h]
  rcases D.frontier_subset_points hF hp with ⟨v, rfl⟩ | hp'
  · exact ⟨v, hp⟩
  · simp only [mem_iUnion] at hp'
    obtain ⟨e, he, hpe⟩ := hp'
    rcases D.arc_subset_frontier_or_disjoint hF he with h | h
    · have : (D.arc e).start ∈ e.map D.pos := by
        rw [D.map_eq e he]
        exact Sym2.mem_mk_left _ _
      obtain ⟨u, -, hu⟩ := Sym2.mem_map.1 this
      exact ⟨u, hu ▸ h (D.arc e).start_mem_carrier⟩
    · have hnot : p ∉ (D.arc e).inner := fun h' => Set.disjoint_left.1 h h' hp
      have : p ∈ e.map D.pos := by
        rw [D.map_eq e he, Sym2.mem_iff]
        by_contra hc
        push Not at hc
        exact hnot ⟨hpe, by simpa using hc⟩
      obtain ⟨u, -, hu⟩ := Sym2.mem_map.1 this
      exact ⟨u, hu ▸ hp⟩

/-- For a connected graph with at least two vertices, every face is on the right of some dart. -/
private theorem exists_dartFace_eq_of_connected [Nontrivial V] (hG : G.Connected) {F : Set ℂ} (hF : F ∈ D.faces) :
    ∃ d : G.Dart, D.dartFace d = F := by
  obtain ⟨v, hv⟩ := D.exists_pos_mem_frontier hF
  have hadj : ∃ w, G.Adj v w := G.mem_support.1 (by rw [hG.preconnected.support_eq_univ]; exact mem_univ v)
  obtain ⟨d, -, hd⟩ := D.exists_dartFace_of_pos_mem_frontier hF hadj hv
  exact ⟨d, hd⟩

/-- The faces of the rotation system sent to the faces of the drawing on their right. -/
private theorem iUnion_dartFace_sameFace (x : G.Dart) :
    (⋃ d ∈ {y | D.rotationSystem.toMap.SameFace x y}, D.dartFace d) = D.dartFace x := by
  apply subset_antisymm
  · exact iUnion₂_subset fun d hd => (D.dartFace_eq_of_sameFace hd).le
  · exact subset_iUnion₂_of_subset x (Equiv.Perm.SameCycle.refl _ _) le_rfl

/-- **Planarity and injectivity by counting.** For a connected graph with at least two vertices, the faces of the
rotation system are sent onto the faces of the drawing, by `dartFace`, and injectively: Euler's formula for the drawing
(`euler`) against the bound `V - E + F ≤ 2` for the map (`CombinatorialMap.eulerChar_le`) leaves no room for two faces
of the rotation system on one face of the drawing. -/
private theorem injOn_faces_and_ncard [Nontrivial V] (hG : G.Connected) :
    InjOn (fun O : Set G.Dart => ⋃ d ∈ O, D.dartFace d) D.rotationSystem.toMap.faces ∧
      D.rotationSystem.toMap.faces.ncard = D.faces.ncard := by
  set R := D.rotationSystem
  set Φ := fun O : Set G.Dart => ⋃ d ∈ O, D.dartFace d with hΦ
  have himage : Φ '' R.toMap.faces = D.faces := by
    ext F
    constructor
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
      rw [hΦ]
      simp only
      rw [D.iUnion_dartFace_sameFace x]
      exact D.dartFace_mem_faces x
    · intro hF
      obtain ⟨d, rfl⟩ := D.exists_dartFace_eq_of_connected hG hF
      exact ⟨_, ⟨d, by simp, rfl⟩, D.iUnion_dartFace_sameFace d⟩
  have hfin : R.toMap.faces.Finite := Set.toFinite _
  have hle : (Φ '' R.toMap.faces).ncard ≤ R.toMap.faces.ncard := Set.ncard_image_le hfin
  have heuler := D.euler hG
  have hchar := R.toMap.eulerChar_le
  have hsupp : ∀ v, ∃ w, G.Adj v w := fun v =>
    G.mem_support.1 (by rw [hG.preconnected.support_eq_univ]; exact mem_univ v)
  unfold CombinatorialMap.eulerChar at hchar
  rw [R.vertices_ncard_toMap hsupp, R.edges_ncard_toMap, R.components_ncard_toMap hG] at hchar
  rw [himage] at hle
  have heq : R.toMap.faces.ncard = D.faces.ncard := by omega
  refine ⟨Set.injOn_of_ncard_image_eq ?_ hfin, heq⟩
  rw [himage, heq]

/-- For a connected graph, two darts have the same face on their right iff they lie on the same face of the rotation
system. -/
theorem dartFace_eq_dartFace_iff (hG : G.Connected) (d d' : G.Dart) :
    D.dartFace d = D.dartFace d' ↔ D.rotationSystem.toMap.SameFace d d' := by
  refine ⟨fun h => ?_, fun h => (D.dartFace_eq_of_sameFace h).symm⟩
  have : Nontrivial V := ⟨⟨d.fst, d.snd, d.adj.ne⟩⟩
  have hO : ∀ x, {y | D.rotationSystem.toMap.SameFace x y} ∈ D.rotationSystem.toMap.faces :=
    fun x => ⟨x, by simp, rfl⟩
  have := (D.injOn_faces_and_ncard hG).1 (hO d) (hO d')
    (by simp only; rw [D.iUnion_dartFace_sameFace, D.iUnion_dartFace_sameFace, h])
  have hd' : d' ∈ {y | D.rotationSystem.toMap.SameFace d y} := by
    rw [this]
    exact Equiv.Perm.SameCycle.refl _ _
  exact hd'

/-- For a connected graph with at least two vertices, every face is on the right of some dart. -/
theorem exists_dartFace_eq [Nontrivial V] (hG : G.Connected) {F : Set ℂ} (hF : F ∈ D.faces) :
    ∃ d : G.Dart, D.dartFace d = F :=
  D.exists_dartFace_eq_of_connected hG hF

/-- An edge lies on the frontier of a face iff the face is on the right of one of its two darts. -/
theorem arc_subset_frontier_iff {F : Set ℂ} (hF : F ∈ D.faces) (d : G.Dart) :
    (D.arc d.edge).carrier ⊆ frontier F ↔ D.dartFace d = F ∨ D.dartFace d.symm = F := by
  have hFo : IsOpen F := D.isOpen_of_mem_faces hF
  have hFc := D.subset_compl_of_mem_faces hF
  have hcar : ∀ e ∈ G.edgeSet, (D.arc e).carrier ⊆ D.points := fun e he z hz =>
    Or.inr (mem_iUnion₂.2 ⟨e, he, hz⟩)
  -- the face on the right of one dart
  have aux : ∀ d' : G.Dart, D.dartFace d' = F → (D.arc d'.edge).carrier ⊆ frontier F := by
    intro d' hd'
    obtain ⟨ρ, hρ, κ, hκ, hsub, hface⟩ := D.exists_cfan d'
    obtain ⟨τ, hτ, hin⟩ := D.exists_ray_mem_inner d'
    set t := min ρ τ / 2 with htdef
    have ht0 : 0 < t := by positivity
    have htρ : t < ρ := by linarith [min_le_left ρ τ, lt_min hρ hτ]
    have hty := hin t ht0 (by linarith [min_le_right ρ τ, lt_min hρ hτ])
    have hcl : D.pos d'.fst + t * D.dir d' ∈ closure F := by
      have hlim : Tendsto (fun θ : ℝ => D.pos d'.fst + (t : ℂ) * exp (θ * I) * D.dir d') (𝓝[<] 0)
          (𝓝 (D.pos d'.fst + t * D.dir d')) := by
        refine (?_ : Tendsto _ (𝓝 (0 : ℝ)) _).mono_left nhdsWithin_le_nhds
        have hc : Continuous fun θ : ℝ => D.pos d'.fst + (t : ℂ) * exp (θ * I) * D.dir d' := by fun_prop
        simpa using hc.tendsto 0
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (show -κ < 0 by linarith)] with θ hθ
      have hmem : D.pos d'.fst + (t : ℂ) * exp (θ * I) * D.dir d' ∈ fan (D.pos d'.fst) (D.dir d') ρ (-κ) 0 :=
        mem_fan.2 ⟨t, ⟨ht0, htρ⟩, θ, hθ, rfl⟩
      rw [← hd', hface _ hmem]
      exact mem_connectedComponentIn (hsub hmem)
    have hfr : D.pos d'.fst + t * D.dir d' ∈ frontier F := by
      rw [frontier, hFo.interior_eq]
      exact ⟨hcl, fun h => hFc h (hcar _ d'.edge_mem hty.1)⟩
    rcases D.arc_subset_frontier_or_disjoint hF d'.edge_mem with h | h
    · exact h
    · exact absurd hfr (Set.disjoint_left.1 h hty)
  constructor
  · intro h
    obtain ⟨ρ, hρ, κ, hκ, hsub, hface⟩ := D.exists_cfan d
    obtain ⟨ρ', hρ', hsub', hface'⟩ := D.exists_afan d
    obtain ⟨ε, hε, hb⟩ := D.exists_ball_inter_arc d
    obtain ⟨τ, hτ, hin⟩ := D.exists_ray_mem_inner d
    have hdn := norm_pos_iff.2 (D.dir_ne_zero d)
    set B := min (min ρ ρ') (ε / ‖D.dir d‖) with hBdef
    have hB : 0 < B := by positivity
    have hBρ : B ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
    have hBρ' : B ≤ ρ' := (min_le_left _ _).trans (min_le_right _ _)
    have hBε : B ≤ ε / ‖D.dir d‖ := min_le_right _ _
    set t := min B τ / 2 with htdef
    have ht0 : 0 < t := by positivity
    have htB : t < B := by linarith [min_le_left B τ, lt_min hB hτ]
    have hty := hin t ht0 (by linarith [min_le_right B τ, lt_min hB hτ])
    have hy : D.pos d.fst + t * D.dir d ∈ closure F := frontier_subset_closure (h hty.1)
    set f : ℂ → ℂ := fun z => (z - D.pos d.fst) / D.dir d with hfdef
    have hf : Continuous f := by fun_prop
    have hfy : f (D.pos d.fst + t * D.dir d) = t := by
      simp only [hfdef, add_sub_cancel_left]
      field_simp [D.dir_ne_zero d]
    have hev1 : ∀ᶠ z in 𝓝 (D.pos d.fst + t * D.dir d),
        arg (f z) ∈ Ioo (-κ) (gap (D.dir d) (D.dir (D.rotationSystem.rot d))) := by
      have hc : ContinuousAt (fun z => arg (f z)) (D.pos d.fst + t * D.dir d) :=
        (continuousAt_arg (by rw [hfy]; exact ofReal_mem_slitPlane.2 ht0)).comp hf.continuousAt
      have h0 : arg (f (D.pos d.fst + t * D.dir d)) = 0 := by rw [hfy, arg_ofReal_of_nonneg ht0.le]
      exact hc.eventually_mem (by rw [h0]; exact Ioo_mem_nhds (by linarith) (gap_pos _ _))
    have hev2 : ∀ᶠ z in 𝓝 (D.pos d.fst + t * D.dir d), ‖f z‖ < B := by
      have hc : ContinuousAt (fun z => ‖f z‖) (D.pos d.fst + t * D.dir d) := hf.norm.continuousAt
      have h0 : ‖f (D.pos d.fst + t * D.dir d)‖ = t := by
        rw [hfy, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact hc.eventually_lt continuousAt_const (by rw [h0]; exact htB)
    obtain ⟨z, ⟨h1, h2⟩, hzF⟩ := mem_closure_iff_nhds.1 hy _ (hev1.and hev2)
    have hzp : z ∉ D.points := hFc hzF
    have hfz : f z ≠ 0 := by
      intro h0
      apply hzp
      have : z = D.pos d.fst := by
        simp only [hfdef, div_eq_zero_iff, D.dir_ne_zero d, or_false, sub_eq_zero] at h0
        exact h0
      exact Or.inl ⟨d.fst, this.symm⟩
    have hz : z = D.pos d.fst + (‖f z‖ : ℂ) * exp (arg (f z) * I) * D.dir d := by
      have e : f z * D.dir d = z - D.pos d.fst := by
        simp only [hfdef]
        field_simp [D.dir_ne_zero d]
      rw [← norm_mul_exp_arg_mul_I (f z)] at e
      linear_combination -e
    rcases lt_trichotomy (arg (f z)) 0 with hneg | hzero | hpos
    · left
      have hm : z ∈ fan (D.pos d.fst) (D.dir d) ρ (-κ) 0 :=
        mem_fan.2 ⟨‖f z‖, ⟨norm_pos_iff.2 hfz, h2.trans_le hBρ⟩, arg (f z), ⟨h1.1, hneg⟩, hz⟩
      rw [hface z hm, D.eq_cc_of_mem_faces hF hzF]
    · exfalso
      apply hzp
      rw [hzero, ofReal_zero, zero_mul, exp_zero, mul_one] at hz
      have hball : z ∈ Metric.ball (D.pos d.fst) ε := by
        rw [Metric.mem_ball, dist_eq_norm, hz, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_norm]
        have := h2.trans_le hBε
        rwa [lt_div_iff₀ hdn] at this
      exact hcar _ d.edge_mem ((Set.ext_iff.1 hb z).2 ⟨hball, ‖f z‖, norm_nonneg _, hz⟩).2
    · right
      have hm : z ∈ fan (D.pos d.fst) (D.dir d) ρ' 0 (gap (D.dir d) (D.dir (D.rotationSystem.rot d))) :=
        mem_fan.2 ⟨‖f z‖, ⟨norm_pos_iff.2 hfz, h2.trans_le hBρ'⟩, arg (f z), ⟨hpos, h1.2⟩, hz⟩
      have e1 : D.dartFace (D.rotationSystem.rot d) = F := by
        rw [hface' z hm, D.eq_cc_of_mem_faces hF hzF]
      have e2 := D.dartFace_face d.symm
      rw [RotationSystem.face_toMap_apply, Dart.symm_symm] at e2
      rw [← e2, e1]
  · rintro (h | h)
    · exact aux d h
    · have := aux d.symm h
      rwa [Dart.edge_symm] at this

/-- The edges of the boundary of a face are those with a dart that has the face on its right. -/
theorem boundary_adj_iff {F : Set ℂ} (hF : F ∈ D.faces) {u v : V} :
    (D.boundary F).Adj u v ↔ ∃ d : G.Dart, d.edge = s(u, v) ∧ D.dartFace d = F := by
  constructor
  · rintro ⟨hadj, hsub⟩
    rcases (D.arc_subset_frontier_iff hF ⟨(u, v), hadj⟩).1 hsub with h | h
    · exact ⟨⟨(u, v), hadj⟩, rfl, h⟩
    · exact ⟨_, (Dart.edge_symm _).trans rfl, h⟩
  · rintro ⟨d, hd, hdF⟩
    have hadj : G.Adj u v := by
      rw [← mem_edgeSet, ← hd]
      exact d.edge_mem
    refine ⟨hadj, ?_⟩
    have := (D.arc_subset_frontier_iff hF d).2 (Or.inl hdF)
    rwa [hd] at this

/-- A vertex that is not isolated lies on the frontier of a face iff the face is on the right of a dart at it. -/
theorem pos_mem_frontier_iff {F : Set ℂ} (hF : F ∈ D.faces) {v : V} (hv : ∃ w, G.Adj v w) :
    D.pos v ∈ frontier F ↔ ∃ d : G.Dart, d.fst = v ∧ D.dartFace d = F := by
  refine ⟨D.exists_dartFace_of_pos_mem_frontier hF hv, ?_⟩
  rintro ⟨d, rfl, rfl⟩
  obtain ⟨ρ, hρ, κ, hκ, hsub, hface⟩ := D.exists_cfan d
  have hlim : Tendsto (fun r : ℝ => D.pos d.fst + (r : ℂ) * exp (-((r : ℂ) * I)) * D.dir d) (𝓝[>] 0)
      (𝓝 (D.pos d.fst)) := by
    refine (?_ : Tendsto _ (𝓝 (0 : ℝ)) _).mono_left nhdsWithin_le_nhds
    have hc : Continuous fun r : ℝ => D.pos d.fst + (r : ℂ) * exp (-((r : ℂ) * I)) * D.dir d := by fun_prop
    simpa using hc.tendsto 0
  have hcl : D.pos d.fst ∈ closure (D.dartFace d) := by
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [eventually_mem_fan (D.pos d.fst) (D.dir d) hρ hκ] with r hr
    rw [hface _ hr]
    exact mem_connectedComponentIn (hsub hr)
  rw [frontier, (D.isOpen_of_mem_faces hF).interior_eq]
  exact ⟨hcl, fun h => D.subset_compl_of_mem_faces hF h (Or.inl ⟨d.fst, rfl⟩)⟩

/-! ### Planarity by components -/

/-- The rotation system of a drawing of a connected graph with at least two vertices is planar: it has as many faces
as the drawing, by `injOn_faces_and_ncard`, and the drawing satisfies Euler's formula. -/
private theorem isPlanar_rotationSystem_of_connected [Nontrivial V] (hG : G.Connected) : D.rotationSystem.IsPlanar := by
  rw [RotationSystem.isPlanar_iff _ hG, (D.injOn_faces_and_ncard hG).2]
  exact D.euler hG

omit [Finite V] in
/-- A map `φ` that sends `p` to `q` sends the orbits of `p` onto orbits of `q`. -/
private theorem image_setOf_sameCycle {α β : Type*} [Finite α] [Finite β] {φ : α → β} {p : Equiv.Perm α}
    {q : Equiv.Perm β} (h : ∀ a, φ (p a) = q (φ a)) (a : α) :
    φ '' {b | p.SameCycle a b} = {z | q.SameCycle (φ a) z} := by
  have hpow : ∀ n : ℕ, φ ((p ^ n) a) = (q ^ n) (φ a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih, pow_succ', Equiv.Perm.mul_apply]
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hb
    exact ⟨n, by rw [zpow_natCast, hpow]⟩
  · intro hz
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hz
    exact ⟨(p ^ n) a, ⟨n, by rw [zpow_natCast]⟩, hpow n⟩

/-- The components of `G` with an edge are as many as the components of the map of its rotation systems. -/
private theorem ncard_components_eq :
    D.rotationSystem.toMap.components.ncard = (G.connectedComponentMk '' G.support).ncard := by
  have h := D.rotationSystem.components_ncard_toMap_add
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
  have hsurj : Function.Surjective G.connectedComponentMk := fun C => C.ind fun v => ⟨v, rfl⟩
  have h2 : (G.connectedComponentMk '' G.support).ncard + (G.connectedComponentMk '' G.supportᶜ).ncard =
      Nat.card G.ConnectedComponent := by
    rw [← Set.ncard_union_eq hdisj, ← Set.image_union, Set.union_compl_self, Set.image_univ_of_surjective hsurj,
      Set.ncard_univ]
  rw [← hinj.ncard_image] at h
  omega

omit [Finite V] in
/-- The darts with their tails in the component `C`. -/
private theorem range_mapDart_induce (C : G.ConnectedComponent) :
    range (Embedding.induce (G := G) C.supp).toHom.mapDart = {y : G.Dart | G.connectedComponentMk y.fst = C} := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact (ConnectedComponent.mem_supp_iff _ _).1 a.fst.2
  · intro hy
    have h1 : y.fst ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).2 hy
    have h2 : y.snd ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at h1 ⊢
      rw [← ConnectedComponent.connectedComponentMk_eq_of_adj y.adj]
      exact h1
    exact ⟨⟨(⟨y.fst, h1⟩, ⟨y.snd, h2⟩), y.adj⟩, rfl⟩

/-- The rotation system of the drawing of a component is that of `G`, restricted to the darts of the component. -/
private theorem mapDart_rot_comap_induce (C : G.ConnectedComponent) (y : (G.induce C.supp).Dart) :
    (Embedding.induce (G := G) C.supp).toHom.mapDart
        ((D.comap (Embedding.induce (G := G) C.supp).toHom
          (Embedding.induce (G := G) C.supp).injective).rotationSystem.rot y) =
      D.rotationSystem.rot ((Embedding.induce (G := G) C.supp).toHom.mapDart y) := by
  set ι := (Embedding.induce (G := G) C.supp).toHom
  set DC := D.comap ι (Embedding.induce (G := G) C.supp).injective
  symm
  apply D.rot_rotationSystem_eq_of
  · show ι (DC.rotationSystem.rot y).fst = ι y.fst
    rw [DC.rotationSystem.fst_rot]
  · intro z hz
    have h1 : z.fst ∈ C.supp := by
      rw [hz]
      exact y.fst.2
    have h2 : z.snd ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at h1 ⊢
      rw [← ConnectedComponent.connectedComponentMk_eq_of_adj z.adj]
      exact h1
    have hz' : ι.mapDart ⟨(⟨z.fst, h1⟩, ⟨z.snd, h2⟩), z.adj⟩ = z := rfl
    rw [← hz']
    exact DC.gap_rot_le y ⟨(⟨z.fst, h1⟩, ⟨z.snd, h2⟩), z.adj⟩ (Subtype.ext hz)

omit [Finite V] in
/-- A set of nonempty sets of darts, each with its tails in one component: its size is the sum over the components of
the sizes of its parts. -/
private theorem ncard_eq_sum (S : Set (Set G.Dart)) (hne : ∀ O ∈ S, O.Nonempty)
    (hS : ∀ O ∈ S, ∃ C ∈ G.connectedComponentMk '' G.support, O ⊆ {y | G.connectedComponentMk y.fst = C})
    (hfin : S.Finite) (h𝒞 : (G.connectedComponentMk '' G.support).Finite) :
    S.ncard = ∑ C ∈ h𝒞.toFinset, {O ∈ S | O ⊆ {y | G.connectedComponentMk y.fst = C}}.ncard := by
  have hfin' : ∀ C, {O ∈ S | O ⊆ {y | G.connectedComponentMk y.fst = C}}.Finite :=
    fun C => hfin.subset fun O hO => hO.1
  have hS' : hfin.toFinset = h𝒞.toFinset.biUnion fun C => (hfin' C).toFinset := by
    ext O
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion]
    constructor
    · intro hO
      obtain ⟨C, hC, hOC⟩ := hS O hO
      exact ⟨C, hC, hO, hOC⟩
    · rintro ⟨C, -, hO, -⟩
      exact hO
  rw [Set.ncard_eq_toFinset_card S hfin, hS', Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun C _ => ?_
    rw [Set.ncard_eq_toFinset_card _ (hfin' C)]
  · intro C₁ _ C₂ _ hC
    rw [Function.onFun, Finset.disjoint_left]
    intro O h₁ h₂
    simp only [Set.Finite.mem_toFinset] at h₁ h₂
    obtain ⟨y, hy⟩ := hne O h₁.1
    exact hC ((h₁.2 hy).symm.trans (h₂.2 hy))

/-- The rotation system of a drawing is planar. Each component of the graph with an edge is drawn by the restricted
drawing, whose rotation system is planar (`isPlanar_rotationSystem_of_connected`) and is the restriction of the
rotation system of `G` (`mapDart_rot_comap_induce`); the vertices, edges and faces of the map of `G` are those of its
components. -/
theorem isPlanar_rotationSystem : D.rotationSystem.IsPlanar := by
  set R := D.rotationSystem
  set M := R.toMap
  set 𝒞 := G.connectedComponentMk '' G.support with h𝒞def
  have h𝒞 : 𝒞.Finite := Set.toFinite _
  set K : G.ConnectedComponent → Set G.Dart := fun C => {y | G.connectedComponentMk y.fst = C} with hKdef
  have hcc : ∀ (p : Equiv.Perm G.Dart), (∀ z, G.connectedComponentMk (p z).fst = G.connectedComponentMk z.fst) →
      ∀ x y, p.SameCycle x y → G.connectedComponentMk y.fst = G.connectedComponentMk x.fst := by
    intro p hp x y hy
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hy
    clear hy
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hp, ih]
  have hrot : ∀ z, G.connectedComponentMk (M.rot z).fst = G.connectedComponentMk z.fst := fun z => by
    rw [show M.rot z = R.rot z from rfl, R.fst_rot]
  have hface : ∀ z, G.connectedComponentMk (M.face z).fst = G.connectedComponentMk z.fst := fun z => by
    rw [R.fst_face_toMap]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj z.adj).symm
  have hmem : ∀ x : G.Dart, G.connectedComponentMk x.fst ∈ 𝒞 := fun x =>
    ⟨x.fst, G.mem_support.2 ⟨x.snd, x.adj⟩, rfl⟩
  have hV := ncard_eq_sum M.vertices
    (fun O ⟨x, _, hO⟩ => by rw [← hO]; exact ⟨x, Equiv.Perm.SameCycle.refl _ _⟩)
    (fun O ⟨x, _, hO⟩ => ⟨_, hmem x, by rw [← hO]; exact fun y hy => hcc _ hrot x y hy⟩) (Set.toFinite _) h𝒞
  have hE := ncard_eq_sum M.edges
    (fun O ⟨x, _, hO⟩ => by rw [← hO]; exact ⟨x, mem_insert _ _⟩)
    (fun O ⟨x, _, hO⟩ => ⟨_, hmem x, by
      rw [← hO]
      rintro y (rfl | hy)
      · rfl
      · rw [mem_singleton_iff.1 hy]
        exact (ConnectedComponent.connectedComponentMk_eq_of_adj x.adj).symm⟩) (Set.toFinite _) h𝒞
  have hF := ncard_eq_sum M.faces
    (fun O ⟨x, _, hO⟩ => by rw [← hO]; exact ⟨x, Equiv.Perm.SameCycle.refl _ _⟩)
    (fun O ⟨x, _, hO⟩ => ⟨_, hmem x, by rw [← hO]; exact fun y hy => hcc _ hface x y hy⟩) (Set.toFinite _) h𝒞
  -- each component
  have hcomp : ∀ C ∈ 𝒞, ({O ∈ M.vertices | O ⊆ K C}.ncard : ℤ) - {O ∈ M.edges | O ⊆ K C}.ncard +
      {O ∈ M.faces | O ⊆ K C}.ncard = 2 := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hvw⟩ := G.mem_support.1 hv
    set C := G.connectedComponentMk v
    set ι := (Embedding.induce (G := G) C.supp).toHom
    set φ := ι.mapDart
    set DC := D.comap ι (Embedding.induce (G := G) C.supp).injective
    set RC := DC.rotationSystem
    have hφ : Function.Injective φ := fun a b h => by
      apply Dart.ext
      exact Prod.ext (Subtype.ext (congrArg (fun d => d.fst) h)) (Subtype.ext (congrArg (fun d => d.snd) h))
    have hrange : range φ = K C := range_mapDart_induce C
    have hrot' : ∀ a, φ (RC.rot a) = R.rot (φ a) := D.mapDart_rot_comap_induce C
    have hface' : ∀ a, φ (RC.toMap.face a) = M.face (φ a) := fun a => by
      rw [RotationSystem.face_toMap_apply, RotationSystem.face_toMap_apply, hrot']
      rfl
    have hVC : {O ∈ M.vertices | O ⊆ K C} = Set.image φ '' RC.toMap.vertices := by
      ext O
      constructor
      · rintro ⟨⟨x, -, rfl⟩, hO⟩
        obtain ⟨a, rfl⟩ : x ∈ range φ := hrange ▸ hO (Equiv.Perm.SameCycle.refl _ _)
        exact ⟨{b | RC.toMap.SameVertex a b}, ⟨a, by rw [RotationSystem.darts_toMap]; exact mem_univ _, rfl⟩,
          image_setOf_sameCycle hrot' a⟩
      · rintro ⟨_, ⟨a, -, rfl⟩, rfl⟩
        refine ⟨⟨φ a, by rw [RotationSystem.darts_toMap]; exact mem_univ _, (image_setOf_sameCycle hrot' a).symm⟩, ?_⟩
        rw [← hrange]
        exact image_subset_range _ _
    have hFC : {O ∈ M.faces | O ⊆ K C} = Set.image φ '' RC.toMap.faces := by
      ext O
      constructor
      · rintro ⟨⟨x, -, rfl⟩, hO⟩
        obtain ⟨a, rfl⟩ : x ∈ range φ := hrange ▸ hO (Equiv.Perm.SameCycle.refl _ _)
        exact ⟨{b | RC.toMap.SameFace a b}, ⟨a, by rw [RotationSystem.darts_toMap]; exact mem_univ _, rfl⟩,
          image_setOf_sameCycle hface' a⟩
      · rintro ⟨_, ⟨a, -, rfl⟩, rfl⟩
        refine ⟨⟨φ a, by rw [RotationSystem.darts_toMap]; exact mem_univ _, (image_setOf_sameCycle hface' a).symm⟩, ?_⟩
        rw [← hrange]
        exact image_subset_range _ _
    have hEC : {O ∈ M.edges | O ⊆ K C} = Set.image φ '' RC.toMap.edges := by
      ext O
      constructor
      · rintro ⟨⟨x, -, rfl⟩, hO⟩
        obtain ⟨a, rfl⟩ : x ∈ range φ := hrange ▸ hO (mem_insert _ _)
        exact ⟨{a, RC.toMap.rev a}, ⟨a, by rw [RotationSystem.darts_toMap]; exact mem_univ _, rfl⟩,
          by rw [image_pair]; rfl⟩
      · rintro ⟨_, ⟨a, -, rfl⟩, rfl⟩
        refine ⟨⟨φ a, by rw [RotationSystem.darts_toMap]; exact mem_univ _, by rw [image_pair]; rfl⟩, ?_⟩
        rw [← hrange]
        exact image_subset_range _ _
    have hH : (G.induce C.supp).Connected := C.connected_toSimpleGraph
    have : Nontrivial C.supp := ⟨⟨⟨v, rfl⟩, ⟨w, (ConnectedComponent.connectedComponentMk_eq_of_adj hvw).symm⟩,
      fun h => hvw.ne (congrArg Subtype.val h)⟩⟩
    have hP := DC.isPlanar_rotationSystem_of_connected hH
    unfold RotationSystem.IsPlanar CombinatorialMap.IsPlanar CombinatorialMap.eulerChar at hP
    rw [RC.components_ncard_toMap hH] at hP
    have himg := Set.image_injective.2 hφ
    rw [hVC, hEC, hFC, Set.ncard_image_of_injective _ himg, Set.ncard_image_of_injective _ himg,
      Set.ncard_image_of_injective _ himg]
    push_cast at hP
    linarith
  show M.eulerChar = 2 * M.components.ncard
  unfold CombinatorialMap.eulerChar
  rw [hV, hE, hF, D.ncard_components_eq, Set.ncard_eq_toFinset_card _ h𝒞]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun C hC => hcomp C (h𝒞.mem_toFinset.1 hC), Finset.sum_const, nsmul_eq_mul]
  ring

/-- The boundary of a face of a connected plane graph is connected. -/
theorem boundary_connected (hG : G.Connected) {F : Set ℂ} (hF : F ∈ D.faces) : (D.boundary F).Connected := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨v, hv⟩ := D.exists_pos_mem_frontier hF
    rw [Subgraph.connected_iff]
    refine ⟨⟨fun a b => ?_⟩, ⟨v, hv⟩⟩
    have : a = b := Subtype.ext (Subsingleton.elim _ _)
    subst this
    exact Reachable.refl _
  · set R := D.rotationSystem
    obtain ⟨d, hd⟩ := D.exists_dartFace_eq hG hF
    have hsupp : ∀ v, ∃ w, G.Adj v w := fun v =>
      G.mem_support.1 (by rw [hG.preconnected.support_eq_univ]; exact mem_univ v)
    have key : ∀ x, D.dartFace x = F ↔ R.toMap.SameFace d x := fun x => by
      rw [← D.dartFace_eq_dartFace_iff hG, hd, eq_comm]
    suffices h : D.boundary F = (R.faceWalk d).toSubgraph by
      rw [h]
      exact Walk.toSubgraph_connected _
    refine Subgraph.ext ?_ ?_
    · ext v
      rw [Walk.verts_toSubgraph]
      show D.pos v ∈ frontier F ↔ v ∈ (R.faceWalk d).support
      rw [D.pos_mem_frontier_iff hF (hsupp v)]
      constructor
      · rintro ⟨x, rfl, hx⟩
        exact Walk.dart_fst_mem_support_of_mem_darts _ (R.mem_darts_faceWalk_iff.2 ((key x).1 hx))
      · intro hv
        rcases (Walk.mem_support_iff _).1 hv with rfl | hv
        · exact ⟨d, rfl, hd⟩
        · rw [← Walk.map_snd_darts, List.mem_map] at hv
          obtain ⟨x, hx, rfl⟩ := hv
          exact ⟨R.toMap.face x, R.fst_face_toMap x,
            (key _).2 (Equiv.Perm.sameCycle_apply_right.2 (R.mem_darts_faceWalk_iff.1 hx))⟩
    · ext u w
      rw [Walk.adj_toSubgraph_iff_mem_edges, D.boundary_adj_iff hF]
      simp only [Walk.edges, List.mem_map]
      constructor
      · rintro ⟨x, hx, hxF⟩
        exact ⟨x, R.mem_darts_faceWalk_iff.2 ((key x).1 hxF), hx⟩
      · rintro ⟨x, hx, hxe⟩
        exact ⟨x, hxe, (key x).2 (R.mem_darts_faceWalk_iff.1 hx)⟩

/-- The frontier is the outer face of the rotation system: for a connected graph with at least two vertices, some dart
`d₀` has the outer face on its right, and the frontier edges and vertices are those of the darts on the face of `d₀`. -/
theorem exists_dartFace_eq_outerFace [Nontrivial V] (hG : G.Connected) :
    ∃ d₀ : G.Dart, D.dartFace d₀ = D.outerFace ∧
      (∀ e, e ∈ D.frontierEdges ↔ ∃ d : G.Dart, d.edge = e ∧ D.rotationSystem.toMap.SameFace d₀ d) ∧
      ∀ v, v ∈ D.frontierVerts ↔ ∃ d : G.Dart, d.fst = v ∧ D.rotationSystem.toMap.SameFace d₀ d := by
  have hO := D.outerFace_mem_faces
  obtain ⟨d₀, hd₀⟩ := D.exists_dartFace_eq hG hO
  have hsupp : ∀ v, ∃ w, G.Adj v w := fun v =>
    G.mem_support.1 (by rw [hG.preconnected.support_eq_univ]; exact mem_univ v)
  have key : ∀ d, D.dartFace d = D.outerFace ↔ D.rotationSystem.toMap.SameFace d₀ d := fun d => by
    rw [← D.dartFace_eq_dartFace_iff hG, hd₀, eq_comm]
  refine ⟨d₀, hd₀, fun e => ?_, fun v => ?_⟩
  · constructor
    · rintro ⟨he, hsub⟩
      induction e using Sym2.ind with
      | h u w =>
        obtain ⟨d, hd, hdF⟩ := (D.boundary_adj_iff hO).1 ⟨he, hsub⟩
        exact ⟨d, hd, (key d).1 hdF⟩
    · rintro ⟨d, rfl, hd⟩
      exact ⟨d.edge_mem, (D.arc_subset_frontier_iff hO d).2 (Or.inl ((key d).2 hd))⟩
  · constructor
    · intro hv
      obtain ⟨d, hd, hdF⟩ := (D.pos_mem_frontier_iff hO (hsupp v)).1 hv
      exact ⟨d, hd, (key d).1 hdF⟩
    · rintro ⟨d, rfl, hd⟩
      exact (D.pos_mem_frontier_iff hO (hsupp _)).2 ⟨d, rfl, (key d).2 hd⟩

/-- The rotation system of the drawing of a spanning subgraph `H` is that of `G` with the other edges deleted. -/
theorem mapDart_rot_rotationSystem_mono {H : SimpleGraph V} (h : H ≤ G) (d : H.Dart) :
    (Hom.ofLE h).mapDart ((D.mono h).rotationSystem.rot d) =
      (D.rotationSystem.toMap.delete {x | x.edge ∉ H.edgeSet}).rot ((Hom.ofLE h).mapDart d) := by
  set R := D.rotationSystem
  set f := Hom.ofLE h
  set T : Set G.Dart := {x | x.edge ∉ H.edgeSet}
  set K := R.toMap.keep T
  have hK : ∀ x : G.Dart, x ∈ K ↔ x.edge ∈ H.edgeSet := fun x => by
    simp only [K, CombinatorialMap.keep, T, mem_ofPred_eq, not_not, RotationSystem.rev_toMap, Dart.edge_symm,
      and_self]
  have hdir : ∀ x : H.Dart, (D.mono h).dir x = D.dir (f.mapDart x) := fun x => rfl
  have hyK : f.mapDart d ∈ K := (hK _).2 d.edge_mem
  obtain ⟨hk, hkK, hmin⟩ := Equiv.Perm.returnTime_spec R.toMap.rot hyK
  have hfr : (R.toMap.delete T).rot (f.mapDart d) =
      (R.rot ^ Equiv.Perm.returnTime R.toMap.rot K (f.mapDart d)) (f.mapDart d) := by
    show R.toMap.rot.firstReturn K (f.mapDart d) = _
    simp only [Equiv.Perm.firstReturn, Equiv.ofBijective_apply, hyK, ite_true]
    rfl
  rw [hfr]
  set k := Equiv.Perm.returnTime R.toMap.rot K (f.mapDart d)
  have hzK : ((R.rot ^ k) (f.mapDart d)).edge ∈ H.edgeSet := (hK _).1 hkK
  set z' : H.Dart := ⟨((R.rot ^ k) (f.mapDart d)).toProd, hzK⟩
  have hz' : f.mapDart z' = (R.rot ^ k) (f.mapDart d) := rfl
  rw [← hz']
  congr 1
  have hfst : ∀ n : ℕ, ((R.rot ^ n) (f.mapDart d)).fst = d.fst := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rot, ih]
  apply (D.mono h).rot_rotationSystem_eq_of (hfst k)
  intro x hx
  rw [hdir, hdir, hdir, hz']
  exact gap_pow_le D.dir (R.isCycleOn d.fst) (fun a ha b hb hab => D.arg_dir_injOn d.fst ha hb hab)
    (fun a ha b hb => D.gap_rot_le a b (hb.trans ha.symm)) (y := f.mapDart d) rfl hyK hk hmin (x := f.mapDart x) hx
    ((hK _).2 x.edge_mem)

/-- The rotation system of a drawing transported along an isomorphism is the transported rotation system. -/
theorem rot_rotationSystem_map {W : Type*} [Finite W] {G' : SimpleGraph W} (e : G ≃g G') :
    (D.map e).rotationSystem.rot = (D.rotationSystem.map e).rot := by
  have hdir : ∀ x : G'.Dart, (D.map e).dir x = D.dir (e.symm.toHom.mapDart x) := fun x => rfl
  refine Equiv.ext fun x => ?_
  show _ = e.toHom.mapDart (D.rotationSystem.rot (e.symm.toHom.mapDart x))
  have hinv : ∀ y : G.Dart, e.symm.toHom.mapDart (e.toHom.mapDart y) = y := e.dartEquiv.left_inv
  apply (D.map e).rot_rotationSystem_eq_of
  · simp [Hom.mapDart_apply, RotationSystem.fst_rot]
  · intro z hz
    rw [hdir, hdir, hdir, hinv]
    exact D.gap_rot_le _ _ (by simp [Hom.mapDart_apply, hz])

/-! ### Faces bounded by a subgraph -/

/-- The darts with a face `F` bounded by the point set of a subgraph `K` on their right are darts of edges of `K`: the
arc of such a dart lies on the frontier of `F` (`arc_subset_frontier_iff`), and an edge off `K` meets the point set of
`K` only in its ends. -/
theorem mem_edgeSet_of_dartFace_eq {K : G.Subgraph} {F : Set ℂ} (hF : F ∈ D.faces)
    (hfr : frontier F = D.subgraphPoints K) {d : G.Dart} (hd : D.dartFace d = F) : d.edge ∈ K.edgeSet := by
  by_contra hdc
  have hsub := (D.arc_subset_frontier_iff hF d).2 (Or.inl hd)
  rw [hfr] at hsub
  obtain ⟨y, hy⟩ := (D.arc d.edge).inner_nonempty
  exact (disjoint_inner_subgraphPoints K d.edge_mem hdc).le_bot ⟨hy, hsub ((D.arc d.edge).inner_subset_carrier hy)⟩

/-- Each edge of a subgraph `K` whose point set bounds a face `F` has a dart with `F` on its right. -/
theorem exists_dartFace_eq_of_mem_edgeSet {K : G.Subgraph} {F : Set ℂ} (hF : F ∈ D.faces)
    (hfr : frontier F = D.subgraphPoints K) {e : Sym2 V} (he : e ∈ K.edgeSet) :
    ∃ d : G.Dart, d.edge = e ∧ D.dartFace d = F := by
  have he' := K.edgeSet_subset he
  induction e using Sym2.ind with
  | h u v =>
  set d : G.Dart := ⟨(u, v), he'⟩
  have hsub : (D.arc d.edge).carrier ⊆ frontier F := by
    rw [hfr]
    exact (D.carrier_subset_subgraphPoints_iff K he').2 he
  rcases (D.arc_subset_frontier_iff hF d).1 hsub with h | h
  · exact ⟨d, rfl, h⟩
  · exact ⟨d.symm, by rw [Dart.edge_symm]; rfl, h⟩

/-- The two darts of an edge of a cycle of a connected plane graph have different faces on their right: an edge with
both darts on one face is a bridge (`SimpleGraph.RotationSystem.isBridge_iff_sameFace`), and a bridge is on no cycle. -/
theorem dartFace_ne_symm (hG : G.Connected) {u : V} {c : G.Walk u u} (hc : c.IsCycle) {d : G.Dart}
    (hd : d.edge ∈ c.edges) : D.dartFace d ≠ D.dartFace d.symm := by
  intro h
  have hsf := (D.dartFace_eq_dartFace_iff hG d d.symm).1 h
  have hbr := (D.rotationSystem.isBridge_iff_sameFace D.isPlanar_rotationSystem d).2 hsf
  exact (isBridge_iff_forall_cycle_notMem d.edge_mem).1 hbr c hc hd

end SimpleGraph.PlaneDrawing
