module

public import Nanuq.Basic.Planar.Realization.Local

/-!
# Directions that realize a rotation system

For a rotation system `R` of `G`, `omega R d` is a unit complex number for each dart, the direction in which the
realization draws the arc of `d`: at a vertex with `n` darts, consecutive darts of the rotation are `2π/n` apart
anticlockwise. The rotation of `R` restricted to the darts of a spanning subgraph `H`, the deletion `restrict R H` of
the other edges, then turns each dart to the dart of `H` at the least anticlockwise angle. A drawing of `H` whose arcs
leave each vertex in these directions, up to a common turn at each vertex, has the restricted rotation
(`toG_rot_rotationSystem`) and its faces (`sameFace_of_restrict`).
-/

@[expose] public noncomputable section

open Set Complex SimpleGraph

namespace SimpleGraph.RotationSystem

variable {V : Type*} {G : SimpleGraph V}

/-! ### A base dart at each vertex -/

/-- A dart at `v`, given that there is one. -/
def baseAt (v : V) (h : ∃ d : G.Dart, d.fst = v) : G.Dart := Classical.choose h

/-- A dart at the tail of `d`, the same for all darts with that tail. -/
def base (d : G.Dart) : G.Dart := baseAt d.fst ⟨d, rfl⟩

/-- The base dart of `d` has the tail of `d`. -/
private theorem fst_base (d : G.Dart) : (base d).fst = d.fst :=
  Classical.choose_spec (⟨d, rfl⟩ : ∃ d' : G.Dart, d'.fst = d.fst)

/-- The base dart depends only on the vertex. -/
private theorem baseAt_congr {v v' : V} (h : v = v') (hv : ∃ d : G.Dart, d.fst = v) (hv' : ∃ d : G.Dart, d.fst = v') :
    baseAt v hv = baseAt v' hv' := by
  subst h; rfl

/-- Darts with one tail have one base dart. -/
private theorem base_congr {d d' : G.Dart} (h : d.fst = d'.fst) : base d = base d' := baseAt_congr h _ _

variable (R : G.RotationSystem)

/-- The powers of the rotation keep the tail of a dart. -/
private theorem fst_rot_pow (m : ℕ) (d : G.Dart) : ((R.rot ^ m) d).fst = d.fst := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rot, ih]

variable [Finite V]

/-- The darts at `v`. -/
def dartsFin (v : V) : Finset G.Dart := (Set.toFinite {d : G.Dart | d.fst = v}).toFinset

/-- The finset of the darts at `v` has the darts at `v`. -/
private theorem coe_dartsFin (v : V) : (dartsFin (G := G) v : Set G.Dart) = {d : G.Dart | d.fst = v} :=
  Set.Finite.coe_toFinset _

/-- A dart is in the finset of the darts at `v` iff its tail is `v`. -/
private theorem mem_dartsFin {v : V} {d : G.Dart} : d ∈ dartsFin (G := G) v ↔ d.fst = v := by
  rw [← Finset.mem_coe, coe_dartsFin]; rfl

/-- The number of darts at `v`. -/
def deg (v : V) : ℕ := (dartsFin (G := G) v).card

/-- A vertex with a dart has a positive number of darts. -/
theorem deg_pos (d : G.Dart) : 0 < deg (G := G) d.fst :=
  Finset.card_pos.2 ⟨d, mem_dartsFin.2 rfl⟩

/-- A power of the rotation fixes a dart iff the number of darts at its tail divides the exponent. -/
private theorem pow_apply_eq_self_iff {d : G.Dart} {m : ℕ} : (R.rot ^ m) d = d ↔ deg (G := G) d.fst ∣ m := by
  have hc : R.rot.IsCycleOn (dartsFin (G := G) d.fst : Set G.Dart) := by rw [coe_dartsFin]; exact R.isCycleOn d.fst
  exact hc.pow_apply_eq (mem_dartsFin.2 rfl)

/-- Two powers of the rotation agree on a dart iff their exponents agree modulo the number of darts at its tail. -/
private theorem pow_apply_eq_pow_apply_iff {d : G.Dart} {j k : ℕ} (hjk : j ≤ k) :
    (R.rot ^ j) d = (R.rot ^ k) d ↔ deg (G := G) d.fst ∣ k - j := by
  have hk : (R.rot ^ k) d = (R.rot ^ (k - j)) ((R.rot ^ j) d) := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hjk]
  rw [hk, eq_comm, pow_apply_eq_self_iff, fst_rot_pow]

/-- The turn `e^{2πi/n}` at a vertex with `n` darts. -/
def zeta (v : V) : ℂ := exp (2 * Real.pi * I / deg (G := G) v)

/-- The turn at a vertex with `n` darts has order dividing `n`. -/
private theorem zeta_pow_deg {v : V} (hv : 0 < deg (G := G) v) : zeta (G := G) v ^ deg (G := G) v = 1 := by
  unfold zeta
  rw [← exp_natCast_mul]
  have : (deg (G := G) v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [mul_div_cancel₀ _ this, exp_two_pi_mul_I]

/-- Powers of the turn at `v` with exponents congruent modulo the number of darts agree. -/
private theorem zeta_pow_eq {v : V} (hv : 0 < deg (G := G) v) {j k : ℕ} (hjk : j ≤ k) (h : deg (G := G) v ∣ k - j) :
    zeta (G := G) v ^ j = zeta (G := G) v ^ k := by
  obtain ⟨q, hq⟩ := h
  have : k = j + deg (G := G) v * q := by omega
  rw [this, pow_add, pow_mul, zeta_pow_deg hv, one_pow, mul_one]

/-- Powers of the rotation that agree on a dart give equal powers of the turn at its tail. -/
private theorem zeta_pow_eq_of_apply_eq {d : G.Dart} {j k : ℕ} (h : (R.rot ^ j) d = (R.rot ^ k) d) :
    zeta (G := G) d.fst ^ j = zeta (G := G) d.fst ^ k := by
  rcases le_total j k with hjk | hjk
  · exact zeta_pow_eq (deg_pos d) hjk ((pow_apply_eq_pow_apply_iff R hjk).1 h)
  · exact (zeta_pow_eq (deg_pos d) hjk ((pow_apply_eq_pow_apply_iff R hjk).1 h.symm)).symm

/-- Every dart is a power of the rotation applied to its base dart. -/
theorem exists_pow_base (d : G.Dart) : ∃ k, (R.rot ^ k) (base d) = d :=
  Equiv.Perm.SameCycle.exists_nat_pow_eq ((R.isCycleOn d.fst).2 (fst_base d) rfl)

open scoped Classical in
/-- The position of `d` in the rotation at its tail, counted from the base dart. -/
def idx (d : G.Dart) : ℕ := Nat.find (exists_pow_base R d)

open scoped Classical in
/-- The position of `d` counts the steps from the base dart to `d`. -/
private theorem pow_idx (d : G.Dart) : (R.rot ^ idx R d) (base d) = d := Nat.find_spec (exists_pow_base R d)

/-- The direction of the dart `d`: `e^{2πik/n}` for the `k`-th of the `n` darts at its tail. -/
def omega (d : G.Dart) : ℂ := zeta (G := G) d.fst ^ idx R d

/-- The prescribed direction of a dart is not zero. -/
theorem omega_ne_zero (d : G.Dart) : omega R d ≠ 0 := pow_ne_zero _ (exp_ne_zero _)

/-- Turning `m` times in the rotation turns the direction by `e^{2πim/n}`. -/
private theorem omega_pow_apply (d : G.Dart) (m : ℕ) :
    omega R ((R.rot ^ m) d) = omega R d * zeta (G := G) d.fst ^ m := by
  unfold omega
  rw [fst_rot_pow, ← pow_add]
  have hb : base ((R.rot ^ m) d) = base d := base_congr (fst_rot_pow R m d)
  have h₁ := pow_idx R ((R.rot ^ m) d)
  rw [hb] at h₁
  have h₂ : (R.rot ^ (idx R d + m)) (base d) = (R.rot ^ m) d := by
    rw [add_comm, pow_add, Equiv.Perm.mul_apply, pow_idx]
  have h := zeta_pow_eq_of_apply_eq R (h₁.trans h₂.symm)
  rwa [fst_base] at h

/-- The `m`-th power of the turn at a vertex with `n` darts is `e^{2πim/n}`. -/
private theorem zeta_pow_eq_exp (v : V) (m : ℕ) :
    zeta (G := G) v ^ m = exp (((2 * Real.pi * m / deg (G := G) v : ℝ) : ℂ) * I) := by
  unfold zeta
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The dart `m` steps after `d`, for `0 < m ≤ n`, is at the angle `2πm/n` from it. -/
theorem gap_omega_pow (d : G.Dart) {m : ℕ} (hm : 0 < m) (hmn : m ≤ deg (G := G) d.fst) :
    gap (omega R d) (omega R ((R.rot ^ m) d)) = 2 * Real.pi * m / deg (G := G) d.fst := by
  have hn : (0 : ℝ) < deg (G := G) d.fst := by exact_mod_cast deg_pos d
  rw [omega_pow_apply, zeta_pow_eq_exp, gap_mul_exp (omega_ne_zero R d)]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hn]
  have : (m : ℝ) ≤ deg (G := G) d.fst := by exact_mod_cast hmn
  nlinarith [Real.pi_pos]

/-- Every dart at the tail of `d` is `m` steps after `d` for some `0 < m ≤ n`. -/
theorem exists_pow_eq (d d' : G.Dart) (h : d'.fst = d.fst) :
    ∃ m, 0 < m ∧ m ≤ deg (G := G) d.fst ∧ (R.rot ^ m) d = d' := by
  obtain ⟨j, hj⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq ((R.isCycleOn d.fst).2 rfl h)
  have hn := deg_pos d
  by_cases hj0 : j % deg (G := G) d.fst = 0
  · refine ⟨deg (G := G) d.fst, hn, le_rfl, ?_⟩
    have h1 : (R.rot ^ deg (G := G) d.fst) d = d := (pow_apply_eq_self_iff R).2 dvd_rfl
    have h2 : (R.rot ^ j) d = d := (pow_apply_eq_self_iff R).2 (Nat.dvd_of_mod_eq_zero hj0)
    rw [h1, ← h2, hj]
  · refine ⟨j % deg (G := G) d.fst, Nat.pos_of_ne_zero hj0, (Nat.mod_lt _ hn).le, ?_⟩
    rw [← hj]
    exact (pow_apply_eq_pow_apply_iff R (Nat.mod_le _ _)).2 (Nat.dvd_sub_mod j)

/-- Distinct darts at a vertex are at distinct angles from any dart there. -/
theorem eq_of_gap_omega_eq {d d' d'' : G.Dart} (h' : d'.fst = d.fst) (h'' : d''.fst = d.fst)
    (h : gap (omega R d) (omega R d') = gap (omega R d) (omega R d'')) : d' = d'' := by
  obtain ⟨m', hm', hm'n, rfl⟩ := exists_pow_eq R d d' h'
  obtain ⟨m'', hm'', hm''n, rfl⟩ := exists_pow_eq R d d'' h''
  rw [gap_omega_pow R d hm' hm'n, gap_omega_pow R d hm'' hm''n] at h
  have hn : (0 : ℝ) < deg (G := G) d.fst := by exact_mod_cast deg_pos d
  have : (m' : ℝ) = m'' := by
    field_simp at h
    nlinarith [Real.pi_pos]
  rw [show m' = m'' by exact_mod_cast this]

/-! ### The rotation restricted to a spanning subgraph -/

/-- The rotation system restricted to the edges of `H`: the deletion of the other edges. -/
def restrict (H : SimpleGraph V) : CombinatorialMap G.Dart := R.toMap.delete {x | x.edge ∉ H.edgeSet}

omit [Finite V] in
/-- The darts kept by the restriction to `H` are those of the edges of `H`. -/
theorem keep_restrict (H : SimpleGraph V) :
    R.toMap.keep {x : G.Dart | x.edge ∉ H.edgeSet} = {x | x.edge ∈ H.edgeSet} := by
  ext x
  simp [CombinatorialMap.keep]

/-- The restricted rotation of a dart of `H` is the first dart of `H` that the rotation reaches. -/
private theorem rot_restrict_spec (H : SimpleGraph V) {d : G.Dart} (hd : d.edge ∈ H.edgeSet) :
    ∃ t, 0 < t ∧ (restrict R H).rot d = (R.rot ^ t) d ∧ ((R.rot ^ t) d).edge ∈ H.edgeSet ∧
      ∀ k, 0 < k → k < t → ((R.rot ^ k) d).edge ∉ H.edgeSet := by
  have hkeep : ∀ y, y ∈ R.toMap.keep {x : G.Dart | x.edge ∉ H.edgeSet} ↔ y.edge ∈ H.edgeSet := fun y => by
    rw [keep_restrict]; rfl
  have hk : d ∈ R.toMap.keep {x : G.Dart | x.edge ∉ H.edgeSet} := (hkeep d).2 hd
  obtain ⟨h0, hmem, hmin⟩ := Equiv.Perm.returnTime_spec R.toMap.rot hk
  refine ⟨_, h0, ?_, ?_, fun k hk0 hkt => ?_⟩
  · show (R.toMap.rot.firstReturn (R.toMap.keep _)) d = _
    unfold Equiv.Perm.firstReturn
    rw [Equiv.ofBijective_apply, ite_eq_left hk]
    rfl
  · exact (hkeep _).1 hmem
  · exact fun h => hmin k hk0 hkt ((hkeep _).2 h)

/-- The restricted rotation keeps the tail of a dart of `H`. -/
theorem fst_rot_restrict (H : SimpleGraph V) {d : G.Dart} (hd : d.edge ∈ H.edgeSet) :
    ((restrict R H).rot d).fst = d.fst := by
  obtain ⟨t, -, h, -⟩ := rot_restrict_spec R H hd
  rw [h, fst_rot_pow]

/-- The restricted rotation maps a dart of `H` to a dart of `H`. -/
theorem edge_rot_restrict (H : SimpleGraph V) {d : G.Dart} (hd : d.edge ∈ H.edgeSet) :
    ((restrict R H).rot d).edge ∈ H.edgeSet := by
  obtain ⟨t, -, h, h', -⟩ := rot_restrict_spec R H hd
  rw [h]; exact h'

/-- The restricted rotation turns a dart of `H` to the dart of `H` at its tail at the least angle. -/
theorem gap_rot_restrict_le (H : SimpleGraph V) {d d' : G.Dart} (hd : d.edge ∈ H.edgeSet) (h' : d'.fst = d.fst)
    (hd' : d'.edge ∈ H.edgeSet) :
    gap (omega R d) (omega R ((restrict R H).rot d)) ≤ gap (omega R d) (omega R d') := by
  obtain ⟨t, ht0, hrot, hmem, hmin⟩ := rot_restrict_spec R H hd
  obtain ⟨m, hm0, hmn, rfl⟩ := exists_pow_eq R d d' h'
  have htm : t ≤ m := by
    by_contra hlt
    exact hmin m hm0 (not_le.1 hlt) hd'
  rw [hrot, gap_omega_pow R d ht0 (htm.trans hmn), gap_omega_pow R d hm0 hmn]
  have hn : (0 : ℝ) < deg (G := G) d.fst := by exact_mod_cast deg_pos d
  have : (t : ℝ) ≤ m := by exact_mod_cast htm
  gcongr

/-- The restricted reversal of a dart of `H` is its reverse. -/
theorem rev_restrict (H : SimpleGraph V) {d : G.Dart} (hd : d.edge ∈ H.edgeSet) :
    (restrict R H).rev d = d.symm := by
  show R.toMap.rev.firstReturn _ d = _
  rw [CombinatorialMap.firstReturn_rev_apply, keep_restrict,
    ite_eq_left (show d ∈ {x : G.Dart | x.edge ∈ H.edgeSet} from hd)]
  rfl

/-! ### Drawings with the prescribed directions -/

/-- A dart of a spanning subgraph `H ≤ G` as a dart of `G`. -/
def toG {H : SimpleGraph V} (h : H ≤ G) (x : H.Dart) : G.Dart := ⟨x.toProd, h x.adj⟩

omit [Finite V] in
/-- Distinct darts of `H` are distinct darts of `G`. -/
private theorem toG_injective {H : SimpleGraph V} (h : H ≤ G) : Function.Injective (toG h) := fun _ _ hxy =>
  Dart.ext _ _ (congrArg (fun d : G.Dart => d.toProd) hxy)

omit [Finite V] in
/-- The edge of a dart of `H`, seen in `G`, is an edge of `H`. -/
theorem edge_toG {H : SimpleGraph V} (h : H ≤ G) (x : H.Dart) : (toG h x).edge ∈ H.edgeSet := x.edge_mem

/-- A dart of `G` whose edge is in `H`, as a dart of `H`. -/
def ofG {H : SimpleGraph V} (d : G.Dart) (hd : d.edge ∈ H.edgeSet) : H.Dart := ⟨d.toProd, hd⟩

omit [Finite V] in
/-- A dart of `G` on an edge of `H`, seen in `H` and back in `G`, is itself. -/
private theorem toG_ofG {H : SimpleGraph V} (h : H ≤ G) (d : G.Dart) (hd : d.edge ∈ H.edgeSet) :
    toG h (ofG d hd) = d := rfl

/-- The arcs of the drawing `D` of `H` leave each vertex `v` in the directions `omega` turned by `c v`. -/
def DirectionInv {H : SimpleGraph V} (h : H ≤ G) (D : H.PlaneDrawing) (c : V → ℂ) : Prop :=
  ∀ x : H.Dart, ∃ r : ℝ, 0 < r ∧ D.dir x = r * (c x.fst * omega R (toG h x))

/-- In a drawing with the prescribed directions, the angle between two darts at a vertex is that between their
prescribed directions. -/
theorem gap_dir_eq {H : SimpleGraph V} {h : H ≤ G} {D : H.PlaneDrawing} {c : V → ℂ} (hc : ∀ v, c v ≠ 0)
    (hD : DirectionInv R h D c) {x y : H.Dart} (hy : y.fst = x.fst) :
    gap (D.dir x) (D.dir y) = gap (omega R (toG h x)) (omega R (toG h y)) := by
  obtain ⟨r, hr, hx⟩ := hD x
  obtain ⟨s, hs, hy'⟩ := hD y
  rw [hx, hy', gap_ofReal_mul_left hr, gap_ofReal_mul_right hs, hy,
    gap_mul_mul (hc _) (omega_ne_zero R _) (omega_ne_zero R _)]

/-- A drawing with the prescribed directions has the restricted rotation. -/
theorem toG_rot_rotationSystem {H : SimpleGraph V} {h : H ≤ G} {D : H.PlaneDrawing} {c : V → ℂ}
    (hc : ∀ v, c v ≠ 0) (hD : DirectionInv R h D c) (x : H.Dart) :
    toG h (D.rotationSystem.rot x) = (restrict R H).rot (toG h x) := by
  set y := D.rotationSystem.rot x
  have hy : y.fst = x.fst := D.rotationSystem.fst_rot x
  set y' := (restrict R H).rot (toG h x)
  have hy'e : y'.edge ∈ H.edgeSet := edge_rot_restrict R H (edge_toG h x)
  have hy'f : y'.fst = x.fst := fst_rot_restrict R H (edge_toG h x)
  have h1 := D.gap_rot_le x (ofG y' hy'e) hy'f
  rw [gap_dir_eq R hc hD hy, gap_dir_eq R hc hD hy'f, toG_ofG] at h1
  have h2 := gap_rot_restrict_le R H (edge_toG h x) (d' := toG h y) hy (edge_toG h y)
  exact eq_of_gap_omega_eq R (d := toG h x) (d' := toG h y) (d'' := y') hy hy'f (le_antisymm h1 h2)

/-- A drawing with the prescribed directions has the faces of the restricted rotation. -/
theorem sameFace_of_restrict {H : SimpleGraph V} {h : H ≤ G} {D : H.PlaneDrawing} {c : V → ℂ}
    (hc : ∀ v, c v ≠ 0) (hD : DirectionInv R h D c) {x x' : H.Dart}
    (hs : (restrict R H).SameFace (toG h x) (toG h x')) : D.rotationSystem.toMap.SameFace x x' := by
  have hface : ∀ z : H.Dart, toG h (D.rotationSystem.toMap.face z) = (restrict R H).face (toG h z) := by
    intro z
    rw [RotationSystem.face_toMap_apply, toG_rot_rotationSystem R hc hD]
    show _ = (restrict R H).rot ((restrict R H).rev (toG h z))
    rw [rev_restrict R H (edge_toG h z)]
    rfl
  have hpow : ∀ k : ℕ, ∀ z, toG h ((D.rotationSystem.toMap.face ^ k) z) = ((restrict R H).face ^ k) (toG h z) := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply, hface, ih, pow_succ', Equiv.Perm.mul_apply]
  obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hs
  rw [← hpow] at hk
  exact ⟨k, by rw [zpow_natCast]; exact toG_injective h hk⟩

end SimpleGraph.RotationSystem
