module

public import Nanuq.Basic.Planar.Realization.Steps

/-!
# Drawing a planar rotation system

Every planar rotation system of a connected finite simple graph is the rotation system of a polygonal drawing, and any
face of it can be made the outer face. With `Nanuq/Basic/Planar/Bridge.lean`, the plane graphs of a connected graph
are, up to their faces and frontiers, its planar rotation systems with a chosen face.

## Main results

* `SimpleGraph.RotationSystem.exists_planeDrawing`: a planar rotation system with a chosen dart `d₀` has a drawing
  that induces it, with the face on the right of `d₀` unbounded.

The drawing is built one edge at a time (`Nanuq/Basic/Planar/Realization/`). Each dart gets a direction in advance: at
a vertex with `n` darts, consecutive darts of the rotation are `2π/n` apart anticlockwise. The arcs of the darts at a
vertex leave it in these directions, turned by a common factor, so the drawing of a spanning subgraph has the rotation
restricted to its edges. Pendant edges come first, each a short segment to a vertex moved next to its neighbour, until
the subgraph is connected; then each other edge is drawn inside the face of the restricted rotation that contains the
corners of its two darts, which planarity provides. A ray from the tail of `d₀` into the corner on the right of `d₀`
is kept free of the drawing, so that the face on the right of `d₀` is unbounded.
-/

@[expose] public noncomputable section

open Set Complex

namespace SimpleGraph.RotationSystem

variable {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}

/-- A planar rotation system of a connected graph with at least two vertices is induced by a polygonal drawing, in
which the face on the right of any chosen dart `d₀` is the outer face. The statement is the planar case of the rotation
principle of Heffter, Edmonds and Ringel (Mohar and Thomassen, *Graphs on Surfaces*, Chapter 3); the proof is the
formalization's own.

The proof draws the graph edge by edge. Each dart gets a direction `omega` in advance, which realizes the rotation at
each vertex; pendant steps draw a spanning tree (`exists_realizationInv_reachable`), and face steps draw each other
edge inside the face of the corners of its two darts (`exists_realizationInv_top`), while the ray from the tail of `d₀`
in a direction `w` between the dart before `d₀` and `d₀` stays off the drawing. The induced rotation is that of `R`
(`toG_rot_rotationSystem`), and the face on the right of `d₀` contains the ray, so it is the unbounded face. -/
theorem exists_planeDrawing (hG : G.Connected) (R : G.RotationSystem) (hR : R.IsPlanar) (d₀ : G.Dart) :
    ∃ D : G.PlaneDrawing, D.rotationSystem.rot = R.rot ∧ D.dartFace d₀ = D.outerFace := by
  -- the ray from `u₀` into the corner of the chosen face
  set u₀ := d₀.fst
  set y₀ := R.rot.symm d₀
  have hy₀ : R.rot y₀ = d₀ := Equiv.apply_symm_apply _ _
  have hy₀f : y₀.fst = u₀ := by rw [← R.fst_rot y₀, hy₀]
  set n := deg (G := G) y₀.fst
  have hn : (0 : ℝ) < n := by exact_mod_cast deg_pos y₀
  set w := omega R y₀ * exp (((Real.pi / n : ℝ) : ℂ) * I)
  have hw : w ≠ 0 := mul_ne_zero (omega_ne_zero R y₀) (exp_ne_zero _)
  have hθ : Real.pi / n ∈ Ioc 0 (2 * Real.pi) := by
    refine ⟨div_pos Real.pi_pos hn, ?_⟩
    rw [div_le_iff₀ hn]
    have : (1 : ℝ) ≤ n := by exact_mod_cast deg_pos y₀
    nlinarith [Real.pi_pos]
  have hgw : gap (omega R y₀) w = Real.pi / n := gap_mul_exp (omega_ne_zero R y₀) hθ
  have hwdir : ∀ a : G.Dart, a.fst = u₀ → ∀ s : ℝ, 0 < s → w ≠ s * omega R a := by
    intro a ha s hs h
    obtain ⟨m, hm, hmn, rfl⟩ := exists_pow_eq R y₀ a (ha.trans hy₀f.symm)
    have := hgw
    rw [h, gap_ofReal_mul_right hs, gap_omega_pow R y₀ hm hmn] at this
    change 2 * Real.pi * m / n = Real.pi / n at this
    have hm' : (2 * m : ℝ) = 1 := by
      field_simp at this
      nlinarith [Real.pi_pos]
    have : 2 * m = 1 := by exact_mod_cast hm'
    omega
  -- the drawing
  obtain ⟨k, ⟨eqv⟩⟩ := Finite.exists_equiv_fin V
  have he : Function.Injective fun v => (eqv v : ℕ) := Fin.val_injective.comp eqv.injective
  obtain ⟨H₁, D₁, hI₁, hall⟩ :=
    exists_realizationInv_reachable hG hw hwdir _ ⊥ (drawBot u₀ hw _ he) (realizationInv_bot hw _ he)
    (fun x => Or.inr fun y h => h) le_rfl
  have hconn : H₁.Connected := (connected_iff _).2 ⟨fun x y => (hall x).symm.trans (hall y), ⟨u₀⟩⟩
  obtain ⟨D, h, c, hc0, hcu₀, hdir, hpos, hray⟩ := exists_realizationInv_top hR hw hwdir _ H₁ D₁ hI₁ hconn le_rfl
  have htoG : ∀ x : G.Dart, toG h x = x := fun x => rfl
  -- the rotation
  have hrot : ∀ x : G.Dart, D.rotationSystem.rot x = R.rot x := by
    intro x
    have := toG_rot_rotationSystem R hc0 hdir x
    rw [htoG, htoG] at this
    rw [this]
    show R.toMap.rot.firstReturn _ x = _
    have hk : ∀ z : G.Dart, z ∈ R.toMap.keep {x : G.Dart | x.edge ∉ G.edgeSet} := fun z => by
      rw [keep_restrict]; exact z.edge_mem
    exact Equiv.Perm.firstReturn_apply_of_mem _ (hk x) (hk _)
  refine ⟨D, Equiv.ext hrot, ?_⟩
  -- the chosen face contains the ray, so it is unbounded
  have hdy₀ : gap (D.dir y₀) w = Real.pi / n := by
    obtain ⟨r, hr, hD⟩ := hdir y₀
    rw [hD, gap_ofReal_mul_left hr, htoG, hy₀f, hcu₀, one_mul, hgw]
  have hdd₀ : gap (D.dir y₀) (D.dir (D.rotationSystem.rot y₀)) = 2 * Real.pi / n := by
    rw [gap_dir_eq R hc0 hdir (D.rotationSystem.fst_rot y₀), htoG, htoG, hrot, ← pow_one R.rot]
    exact (gap_omega_pow R y₀ one_pos (deg_pos y₀)).trans (by simp [n])
  have hlt : gap (D.dir y₀) w < gap (D.dir y₀) (D.dir (D.rotationSystem.rot y₀)) := by
    rw [hdy₀, hdd₀]
    gcongr
    linarith [Real.pi_pos]
  obtain ⟨ε, hε, hsec⟩ := PlaneDrawing.exists_ray_mem_dartFace D hw hlt
  rw [hrot, hy₀, hy₀f, hpos] at hsec
  set L : Set ℂ := (fun t : ℝ => (t : ℂ) * w) '' Ioi 0
  have hLpre : IsPreconnected L := isPreconnected_Ioi.image _ (by fun_prop)
  have hLp : L ⊆ D.pointsᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hz
    have := hray _ hz ⟨t, le_of_lt ht, rfl⟩
    simp only [mul_eq_zero, ofReal_eq_zero] at this
    rcases this with h' | h'
    · exact (ne_of_gt ht) h'
    · exact hw h'
  have hεL : (ε : ℂ) * w ∈ D.dartFace d₀ := by
    have := hsec ε hε le_rfl
    rwa [zero_add] at this
  have hLF : L ⊆ D.dartFace d₀ :=
    hLpre.subset_of_mem_regions (D.dartFace_mem_faces d₀) hLp ⟨_, ⟨ε, hε, rfl⟩, hεL⟩
  refine D.eq_outerFace_of_not_isBounded (D.dartFace_mem_faces d₀) fun hb => ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hLF)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set t := (|C| + 1) / ‖w‖
  have ht : 0 < t := div_pos (by positivity) hwn
  have := hC _ ⟨t, ht, rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_mul_cancel₀ _ hwn.ne'] at this
  linarith [le_abs_self C]

end SimpleGraph.RotationSystem
