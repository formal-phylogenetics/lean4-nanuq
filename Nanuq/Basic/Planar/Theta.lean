module

public import Nanuq.Basic.Planar.Jordan
public import Nanuq.Basic.Planar.Theta.Parity
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Regions of unions of arcs

Two lemmas of Diestel, *Graph Theory* (GTM 173), Section 4.1, on the regions of the complement of a union of
polygonal arcs, which the proofs on plane graphs (`Nanuq/Basic/Planar/PlaneGraph.lean`) use.

## Main results

* `PolygonalArc.regions_compl_theta`: **Lemma 4.1.2 (i)**. Three arcs between the same two ends, otherwise disjoint:
  the complement of their union has exactly three regions, with frontiers `P₁ ∪ P₂`, `P₂ ∪ P₃` and `P₁ ∪ P₃`.
* `PolygonalArc.inner_inter_nonempty_theta`: **Lemma 4.1.2 (ii)**. An arc from the interior of `P₁` to the interior of
  `P₃`, whose interior lies in the region of `ℂ \ (P₁ ∪ P₃)` that contains the interior of `P₂`, meets the interior
  of `P₂`.
* `PolygonalArc.diff_inner_mem_regions`: **Lemma 4.1.3**. An arc `P` between disjoint finite unions of segments `X₁`
  and `X₂`, whose interior lies in a region `O` of `ℂ \ (X₁ ∪ X₂)`: `O \ P̊` is a region of `ℂ \ (X₁ ∪ P ∪ X₂)`.

## The arguments

Diestel states these lemmas without proof: Section 4.1 collects topological facts with "easy and well-known proofs",
which it does not repeat, noting only that Lemma 4.1.2 is not difficult to prove with Theorem 4.1.1. The proofs here
are the following.

* Lemma 4.1.2 (i), by Theorem 4.1.1 applied to the three polygons `Pᵢ ∪ Pⱼ`: the region of `ℂ \ (Pᵢ ∪ Pⱼ)` that
  misses `P̊ₖ` is a region of the complement of the three arcs, with frontier `Pᵢ ∪ Pⱼ`. Any region of the complement
  has a frontier point inside one of the arcs, say in `P̊ᵢ`; in a small disc about it the points off the arcs form two
  sectors (`PolygonalArc.Theta.exists_sectors`), and the two regions found with `Pᵢ` in their frontiers contain one
  sector each, so the region is one of them.
* Lemma 4.1.2 (ii), from (i): if `P̊` missed `P̊₂`, it would lie in the region with frontier `P₁ ∪ P₃`, which would
  then lie in the region `O` of `ℂ \ (P₁ ∪ P₃)` containing `P̊₂`, as do the other two regions, whose frontiers meet
  `P̊₂`; so `O` would be all of `ℂ \ (P₁ ∪ P₃)`, against Theorem 4.1.1.
* Lemma 4.1.3, by a parity argument. A locally constant function on `O \ P̊` is constant off `P` near every inner point
  of `P`, or near none (the two sets are open in the connected `P̊`). In the first case it extends to a locally
  constant function on the connected `O`. The second case is impossible (`PolygonalArc.Theta.false_of_jump`): along `P`,
  the arc crosses the boundary of the squares of a fine grid that meet `X₁` an odd number of times, and along that
  boundary, where the function is defined, it crosses `P` an even number of times.
-/

@[expose] public section

open Set Filter Topology Metric Bornology

namespace PolygonalArc

/-! ### Regions -/

section Regions

variable {F R R' : Set ℂ}

/-- Two regions of the same set that meet are equal. -/
private theorem region_eq_of_mem (hR : R ∈ F.regions) (hR' : R' ∈ F.regions) {z : ℂ} (hz : z ∈ R) (hz' : z ∈ R') :
    R = R' := by
  obtain ⟨x, -, rfl⟩ := hR
  obtain ⟨x', -, rfl⟩ := hR'
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

/-- A connected subset of `F` that meets a region of `F` lies in it. -/
private theorem subset_region (hR : R ∈ F.regions) {S : Set ℂ} (hS : IsPreconnected S) (hSF : S ⊆ F) {z : ℂ}
    (hz : z ∈ S) (hzR : z ∈ R) : S ⊆ R := by
  obtain ⟨x, -, rfl⟩ := hR
  rw [connectedComponentIn_eq hzR]
  exact hS.subset_connectedComponentIn hz hSF

private theorem region_subset (hR : R ∈ F.regions) : R ⊆ F := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_subset F x

private theorem isOpen_region (hF : IsOpen F) (hR : R ∈ F.regions) : IsOpen R := by
  obtain ⟨x, -, rfl⟩ := hR
  exact hF.connectedComponentIn

private theorem isPreconnected_region (hR : R ∈ F.regions) : IsPreconnected R := by
  obtain ⟨x, -, rfl⟩ := hR
  exact isPreconnected_connectedComponentIn

private theorem region_nonempty (hR : R ∈ F.regions) : R.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact ⟨x, mem_connectedComponentIn hx⟩

/-- A region of `F` that lies in a smaller set `F'` is a region of `F'`. -/
private theorem mem_regions_of_subset (hR : R ∈ F.regions) {F' : Set ℂ} (hF' : F' ⊆ F) (hRF' : R ⊆ F') :
    R ∈ F'.regions := by
  obtain ⟨x, hx, rfl⟩ := hR
  refine ⟨x, hRF' (mem_connectedComponentIn hx), subset_antisymm (connectedComponentIn_mono x hF') ?_⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx) hRF'

/-- A point of the closure of a region of an open set `F`, not in the region, is not in `F`. -/
private theorem notMem_of_mem_closure (hF : IsOpen F) (hR : R ∈ F.regions) {p : ℂ} (hp : p ∈ closure R)
    (hpR : p ∉ R) : p ∉ F := by
  intro hpF
  have hK : connectedComponentIn F p ∈ F.regions := ⟨p, hpF, rfl⟩
  obtain ⟨z, hz⟩ := _root_.mem_closure_iff.1 hp _ (hF.connectedComponentIn) (mem_connectedComponentIn hpF)
  exact hpR (region_eq_of_mem hK hR hz.1 hz.2 ▸ mem_connectedComponentIn hpF)

end Regions

/-! ### The regions of the complement of a polygon and a connected set -/

/-- Two arcs between the same ends, otherwise disjoint: the complement of their union has two distinct regions, each
with the union as its frontier (Theorem 4.1.1, `Polygon.IsSimple.regions_compl`, for the polygon of
`PolygonalArc.exists_isSimple_union`). -/
private theorem jordan_union {γ δ : PolygonalArc} (hs : δ.start = γ.start) (hf : δ.finish = γ.finish)
    (hd : Disjoint γ.inner δ.inner) :
    ∃ I O : Set ℂ, (γ.carrier ∪ δ.carrier)ᶜ.regions = {I, O} ∧ I ≠ O ∧
      frontier I = γ.carrier ∪ δ.carrier ∧ frontier O = γ.carrier ∪ δ.carrier := by
  obtain ⟨n, Q, hQ, hb⟩ := exists_isSimple_union hs hf hd
  obtain ⟨I, O, hr, hI, hO, hfI, hfO⟩ := hQ.regions_compl
  refine ⟨I, O, hb ▸ hr, ?_, hb ▸ hfI, hb ▸ hfO⟩
  rintro rfl
  exact hO hI

private theorem exists_region_compl_aux {C S A B : Set ℂ} (hreg : Cᶜ.regions = {A, B}) (hAB : A ≠ B)
    (hfB : frontier B = C) (hS : IsPreconnected S) (hSC : S ⊆ Cᶜ) {s : ℂ} (hs : s ∈ S) (hsA : s ∈ A) :
    ∃ R, R ∈ (C ∪ S)ᶜ.regions ∧ frontier R = C ∧ R ∈ Cᶜ.regions := by
  have hA : A ∈ Cᶜ.regions := hreg ▸ Or.inl rfl
  have hB : B ∈ Cᶜ.regions := hreg ▸ Or.inr rfl
  have hSA : S ⊆ A := subset_region hA hS hSC hs hsA
  refine ⟨B, mem_regions_of_subset hB (compl_subset_compl.2 subset_union_left) ?_, hfB, hB⟩
  intro z hzB hzCS
  rcases hzCS with hzC | hzS
  · exact region_subset hB hzB hzC
  · exact hAB (region_eq_of_mem hA hB (hSA hzS) hzB)

/-- In the complement of a polygon `C`, the region not containing a connected set `S` off `C` is a region of the
complement of `C ∪ S`, with frontier `C`. -/
private theorem exists_region_compl {C S : Set ℂ}
    (hJ : ∃ I O : Set ℂ, Cᶜ.regions = {I, O} ∧ I ≠ O ∧ frontier I = C ∧ frontier O = C)
    (hS : IsPreconnected S) (hSne : S.Nonempty) (hSC : S ⊆ Cᶜ) :
    ∃ R, R ∈ (C ∪ S)ᶜ.regions ∧ frontier R = C ∧ R ∈ Cᶜ.regions := by
  obtain ⟨I, O, hreg, hIO, hfI, hfO⟩ := hJ
  obtain ⟨s, hs⟩ := hSne
  have hK : connectedComponentIn Cᶜ s ∈ Cᶜ.regions := ⟨s, hSC hs, rfl⟩
  rw [hreg] at hK
  rcases hK with hK | hK
  · exact exists_region_compl_aux hreg hIO hfO hS hSC hs (hK ▸ mem_connectedComponentIn (hSC hs))
  · rw [pair_comm] at hreg
    exact exists_region_compl_aux hreg hIO.symm hfI hS hSC hs (hK ▸ mem_connectedComponentIn (hSC hs))

/-- **The local step.** Let `p` be an inner point of an arc `P` near which a closed set `X ⊇ P` is `P`. If `A ≠ B`
are regions of `ℂ \ X` with `p` in their closures, every region of `ℂ \ X` with `p` in its closure is `A` or `B`:
in a small disc about `p`, the points off `X` form two connected sectors (`PolygonalArc.Theta.exists_sectors`), and
each of these regions contains one of them. -/
private theorem eq_or_eq_of_mem_closure {X : Set ℂ} (P : PolygonalArc) {p : ℂ} (hp : p ∈ P.inner) {U : Set ℂ}
    (hU : U ∈ 𝓝 p) (hXU : X ∩ U ⊆ P.carrier) (hPX : P.carrier ⊆ X) {A B W : Set ℂ} (hA : A ∈ Xᶜ.regions)
    (hB : B ∈ Xᶜ.regions) (hAB : A ≠ B) (hW : W ∈ Xᶜ.regions) (hpA : p ∈ closure A) (hpB : p ∈ closure B)
    (hpW : p ∈ closure W) : W = A ∨ W = B := by
  obtain ⟨r, hr, hrU, S₁, S₂, h₁, h₂, hS, -⟩ := Theta.exists_sectors P hp hU
  have hS' : S₁ ∪ S₂ = ball p r \ X := by
    rw [hS]
    ext z
    simp only [Set.mem_sdiff]
    exact ⟨fun ⟨hz, hzP⟩ => ⟨hz, fun hzX => hzP (hXU ⟨hzX, hrU hz⟩)⟩, fun ⟨hz, hzX⟩ => ⟨hz, fun hzP => hzX (hPX hzP)⟩⟩
  have hsec : ∀ R ∈ Xᶜ.regions, p ∈ closure R → (S₁ ⊆ R ∧ S₁.Nonempty) ∨ (S₂ ⊆ R ∧ S₂.Nonempty) := by
    intro R hR hpR
    obtain ⟨z, hz⟩ := _root_.mem_closure_iff.1 hpR _ isOpen_ball (mem_ball_self hr)
    have hz' : z ∈ S₁ ∪ S₂ := hS' ▸ ⟨hz.1, region_subset hR hz.2⟩
    have hSX : S₁ ∪ S₂ ⊆ Xᶜ := hS' ▸ fun w hw => hw.2
    rcases hz' with hz' | hz'
    · exact Or.inl ⟨subset_region hR h₁ (subset_union_left.trans hSX) hz' hz.2, z, hz'⟩
    · exact Or.inr ⟨subset_region hR h₂ (subset_union_right.trans hSX) hz' hz.2, z, hz'⟩
  have meet : ∀ {R R' : Set ℂ}, R ∈ Xᶜ.regions → R' ∈ Xᶜ.regions → ∀ {S : Set ℂ}, S ⊆ R → S ⊆ R' → S.Nonempty →
      R = R' := fun hR hR' _ hSR hSR' ⟨z, hz⟩ => region_eq_of_mem hR hR' (hSR hz) (hSR' hz)
  rcases hsec A hA hpA with ⟨hA', hne⟩ | ⟨hA', hne⟩ <;> rcases hsec B hB hpB with ⟨hB', -⟩ | ⟨hB', -⟩ <;>
    rcases hsec W hW hpW with ⟨hW', hneW⟩ | ⟨hW', hneW⟩
  all_goals first
    | exact absurd (meet hA hB hA' hB' hne) hAB
    | exact Or.inl (meet hW hA hW' hA' hneW)
    | exact Or.inr (meet hW hB hW' hB' hneW)

/-- The interior of an arc misses an arc with the same ends whose interior it misses. -/
private theorem disjoint_inner_carrier {γ δ : PolygonalArc} (hs : δ.start = γ.start) (hf : δ.finish = γ.finish)
    (h : Disjoint γ.inner δ.inner) : Disjoint γ.inner δ.carrier := by
  rw [Theta.carrier_eq_inner_union δ, hs, hf]
  exact disjoint_union_right.2 ⟨h, Set.subset_compl_iff_disjoint_right.1 fun z hz => hz.2⟩

/-! ### Diestel's Lemmas 4.1.2 and 4.1.3 -/

/-- **Lemma 4.1.2 (i)** (Diestel). Let `P₁, P₂, P₃` be three arcs between the same two ends but otherwise disjoint.
Then `ℂ \ (P₁ ∪ P₂ ∪ P₃)` has exactly three regions, with frontiers `P₁ ∪ P₂`, `P₂ ∪ P₃` and `P₁ ∪ P₃`.

Diestel gives no proof. The proof here applies Theorem 4.1.1 to the polygons `P₁ ∪ P₂`, `P₂ ∪ P₃` and `P₁ ∪ P₃`, and
the two sectors about an inner point of an arc (see the module docstring). -/
theorem regions_compl_theta {P₁ P₂ P₃ : PolygonalArc} (hs₂ : P₂.start = P₁.start) (hf₂ : P₂.finish = P₁.finish)
    (hs₃ : P₃.start = P₁.start) (hf₃ : P₃.finish = P₁.finish) (h₁₂ : Disjoint P₁.inner P₂.inner)
    (h₁₃ : Disjoint P₁.inner P₃.inner) (h₂₃ : Disjoint P₂.inner P₃.inner) :
    ∃ R₁₂ R₂₃ R₁₃ : Set ℂ, (P₁.carrier ∪ P₂.carrier ∪ P₃.carrier)ᶜ.regions = {R₁₂, R₂₃, R₁₃} ∧
      R₁₂ ≠ R₂₃ ∧ R₁₂ ≠ R₁₃ ∧ R₂₃ ≠ R₁₃ ∧
      frontier R₁₂ = P₁.carrier ∪ P₂.carrier ∧ frontier R₂₃ = P₂.carrier ∪ P₃.carrier ∧
      frontier R₁₃ = P₁.carrier ∪ P₃.carrier := by
  set x := P₁.start
  set y := P₁.finish
  have hc₁ : P₁.carrier = P₁.inner ∪ {x, y} := Theta.carrier_eq_inner_union P₁
  have hc₂ : P₂.carrier = P₂.inner ∪ {x, y} := by rw [Theta.carrier_eq_inner_union P₂, hs₂, hf₂]
  have hc₃ : P₃.carrier = P₃.inner ∪ {x, y} := by rw [Theta.carrier_eq_inner_union P₃, hs₃, hf₃]
  have hxy₁ : ({x, y} : Set ℂ) ⊆ P₁.carrier := by rw [hc₁]; exact subset_union_right
  have hxy₂ : ({x, y} : Set ℂ) ⊆ P₂.carrier := by rw [hc₂]; exact subset_union_right
  -- an inner point of one arc is on no other arc
  have hd : ∀ {γ δ : PolygonalArc}, Disjoint γ.inner δ.inner → δ.carrier = δ.inner ∪ {x, y} →
      γ.inner ⊆ ({x, y} : Set ℂ)ᶜ → Disjoint γ.inner δ.carrier := by
    intro γ δ hγδ hδ hγ
    rw [hδ]
    exact disjoint_union_right.2 ⟨hγδ, Set.subset_compl_iff_disjoint_right.1 hγ⟩
  have hi₁ : P₁.inner ⊆ ({x, y} : Set ℂ)ᶜ := fun z hz => hz.2
  have hi₂ : P₂.inner ⊆ ({x, y} : Set ℂ)ᶜ := fun z hz => by simpa [hs₂, hf₂] using hz.2
  have hi₃ : P₃.inner ⊆ ({x, y} : Set ℂ)ᶜ := fun z hz => by simpa [hs₃, hf₃] using hz.2
  have d₁₂ := hd h₁₂ hc₂ hi₁
  have d₁₃ := hd h₁₃ hc₃ hi₁
  have d₂₁ := hd h₁₂.symm hc₁ hi₂
  have d₂₃ := hd h₂₃ hc₃ hi₂
  have d₃₁ := hd h₁₃.symm hc₁ hi₃
  have d₃₂ := hd h₂₃.symm hc₂ hi₃
  set X := P₁.carrier ∪ P₂.carrier ∪ P₃.carrier with hX
  have L : ∀ {D A K : Set ℂ}, K ⊆ D → D ∪ (A ∪ K) = D ∪ A := fun hK => by
    rw [← union_assoc]
    exact union_eq_left.2 (hK.trans subset_union_left)
  have hX₁₂ : X = (P₁.carrier ∪ P₂.carrier) ∪ P₃.inner := by
    rw [hX, hc₃]
    exact L (hxy₁.trans subset_union_left)
  have hX₂₃ : X = (P₂.carrier ∪ P₃.carrier) ∪ P₁.inner := by
    rw [show X = (P₂.carrier ∪ P₃.carrier) ∪ P₁.carrier by ext; simp only [hX, mem_union]; tauto, hc₁]
    exact L (hxy₂.trans subset_union_left)
  have hX₁₃ : X = (P₁.carrier ∪ P₃.carrier) ∪ P₂.inner := by
    rw [show X = (P₁.carrier ∪ P₃.carrier) ∪ P₂.carrier by ext; simp only [hX, mem_union]; tauto, hc₂]
    exact L (hxy₁.trans subset_union_left)
  have hsub : ∀ {γ δ ε : PolygonalArc}, Disjoint ε.inner γ.carrier → Disjoint ε.inner δ.carrier →
      ε.inner ⊆ (γ.carrier ∪ δ.carrier)ᶜ := fun h₁ h₂ z hz hz' =>
    hz'.elim (fun h => h₁.ne_of_mem hz h rfl) (fun h => h₂.ne_of_mem hz h rfl)
  obtain ⟨R₁₂, hR₁₂, hfR₁₂, -⟩ := exists_region_compl (jordan_union hs₂ hf₂ h₁₂) (Theta.isPreconnected_inner P₃)
    (Theta.inner_nonempty P₃) (hsub d₃₁ d₃₂)
  obtain ⟨R₂₃, hR₂₃, hfR₂₃, -⟩ := exists_region_compl
    (jordan_union (hs₃.trans hs₂.symm) (hf₃.trans hf₂.symm) h₂₃) (Theta.isPreconnected_inner P₁)
    (Theta.inner_nonempty P₁) (hsub d₁₂ d₁₃)
  obtain ⟨R₁₃, hR₁₃, hfR₁₃, -⟩ := exists_region_compl (jordan_union hs₃ hf₃ h₁₃) (Theta.isPreconnected_inner P₂)
    (Theta.inner_nonempty P₂) (hsub d₂₁ d₂₃)
  rw [← hX₁₂] at hR₁₂
  rw [← hX₂₃] at hR₂₃
  rw [← hX₁₃] at hR₁₃
  obtain ⟨p₁, hp₁⟩ := Theta.inner_nonempty P₁
  obtain ⟨p₂, hp₂⟩ := Theta.inner_nonempty P₂
  have hne : ∀ {R R' : Set ℂ} {C C' : Set ℂ} {p : ℂ}, frontier R = C → frontier R' = C' → p ∈ C → p ∉ C' →
      R ≠ R' := by
    rintro R R' C C' p hR hR' hp hp' rfl
    exact hp' (hR' ▸ hR ▸ hp)
  have hXc : IsClosed X :=
    ((P₁.isCompact_carrier.union P₂.isCompact_carrier).union P₃.isCompact_carrier).isClosed
  refine ⟨R₁₂, R₂₃, R₁₃, ?_, hne hfR₁₂ hfR₂₃ (Or.inl (Theta.inner_subset_carrier P₁ hp₁))
    (fun h => h.elim (d₁₂.ne_of_mem hp₁ · rfl) (d₁₃.ne_of_mem hp₁ · rfl)),
    hne hfR₁₂ hfR₁₃ (Or.inr (Theta.inner_subset_carrier P₂ hp₂))
    (fun h => h.elim (d₂₁.ne_of_mem hp₂ · rfl) (d₂₃.ne_of_mem hp₂ · rfl)),
    hne hfR₂₃ hfR₁₃ (Or.inl (Theta.inner_subset_carrier P₂ hp₂))
    (fun h => h.elim (d₂₁.ne_of_mem hp₂ · rfl) (d₂₃.ne_of_mem hp₂ · rfl)), hfR₁₂, hfR₂₃, hfR₁₃⟩
  have hR₁₂₂₃ : R₁₂ ≠ R₂₃ := hne hfR₁₂ hfR₂₃ (Or.inl (Theta.inner_subset_carrier P₁ hp₁))
    (fun h => h.elim (d₁₂.ne_of_mem hp₁ · rfl) (d₁₃.ne_of_mem hp₁ · rfl))
  have hR₁₂₁₃ : R₁₂ ≠ R₁₃ := hne hfR₁₂ hfR₁₃ (Or.inr (Theta.inner_subset_carrier P₂ hp₂))
    (fun h => h.elim (d₂₁.ne_of_mem hp₂ · rfl) (d₂₃.ne_of_mem hp₂ · rfl))
  have hR₂₃₁₃ : R₂₃ ≠ R₁₃ := hne hfR₂₃ hfR₁₃ (Or.inl (Theta.inner_subset_carrier P₂ hp₂))
    (fun h => h.elim (d₂₁.ne_of_mem hp₂ · rfl) (d₂₃.ne_of_mem hp₂ · rfl))
  ext W
  simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hW => ?_, ?_⟩
  swap
  · rintro (rfl | rfl | rfl) <;> assumption
  -- a frontier point of `W` inside one of the arcs
  have hWo : IsOpen W := isOpen_region hXc.isOpen_compl hW
  obtain ⟨w, hwX, hwW⟩ : ∃ w, w ∉ X ∧ w ∈ W := by
    obtain ⟨w, hw⟩ := region_nonempty hW
    exact ⟨w, region_subset hW hw, hw⟩
  have hxyX : ({x, y} : Set ℂ) ⊆ X := hxy₁.trans (subset_union_left.trans subset_union_left)
  obtain ⟨p, hpW, hpxy⟩ : ∃ p ∈ frontier W, p ∉ ({x, y} : Set ℂ) := by
    by_contra hcon
    push Not at hcon
    have hconn : IsPreconnected ({x, y} : Set ℂ)ᶜ := by
      refine (Set.Countable.isConnected_compl_of_one_lt_rank ?_
        (Set.Finite.countable (Set.toFinite ({x, y} : Set ℂ)))).isPreconnected
      rw [Complex.rank_real_complex]
      norm_num
    rcases isPreconnected_iff_subset_of_disjoint.1 hconn W (closure W)ᶜ hWo isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hzW : z ∈ W
        · exact Or.inl hzW
        · refine Or.inr fun hzc => hz (hcon z ⟨hzc, fun h => hzW (interior_subset h)⟩))
      (by
        ext z
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun _ hzW => subset_closure hzW) with h | h
    · exact region_subset hW (h (hi₁ hp₁)) (subset_union_left.trans subset_union_left
        (Theta.inner_subset_carrier P₁ hp₁))
    · exact h (fun h' => hwX (hxyX h')) (subset_closure hwW)
  have hpX : p ∈ X := by
    by_contra hpX
    exact notMem_of_mem_closure hXc.isOpen_compl hW (frontier_subset_closure hpW)
      (fun h => (hWo.frontier_eq ▸ hpW).2 h) hpX
  have hpWc : p ∈ closure W := frontier_subset_closure hpW
  have hcl : ∀ {R : Set ℂ} {C : Set ℂ}, frontier R = C → p ∈ C → p ∈ closure R :=
    fun hR hp => frontier_subset_closure (hR ▸ hp)
  -- the inner points of the arcs
  have hp' : p ∈ P₁.inner ∨ p ∈ P₂.inner ∨ p ∈ P₃.inner := by
    rcases hpX with (h | h) | h
    · exact Or.inl ⟨h, hpxy⟩
    · exact Or.inr (Or.inl ⟨h, by simpa [hs₂, hf₂] using hpxy⟩)
    · exact Or.inr (Or.inr ⟨h, by simpa [hs₃, hf₃] using hpxy⟩)
  rcases hp' with hp | hp | hp
  · have hU : (P₂.carrier ∪ P₃.carrier)ᶜ ∈ 𝓝 p :=
      (P₂.isCompact_carrier.union P₃.isCompact_carrier).isClosed.isOpen_compl.mem_nhds
        (hsub d₁₂ d₁₃ hp)
    rcases eq_or_eq_of_mem_closure P₁ hp hU
      (fun z ⟨hzX, hzU⟩ => by
        rcases hzX with (h | h) | h
        · exact h
        · exact absurd (Or.inl h) hzU
        · exact absurd (Or.inr h) hzU)
      (subset_union_left.trans subset_union_left) hR₁₂ hR₁₃ hR₁₂₁₃ hW
      (hcl hfR₁₂ (Or.inl hp.1)) (hcl hfR₁₃ (Or.inl hp.1)) hpWc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · have hU : (P₁.carrier ∪ P₃.carrier)ᶜ ∈ 𝓝 p :=
      (P₁.isCompact_carrier.union P₃.isCompact_carrier).isClosed.isOpen_compl.mem_nhds
        (hsub d₂₁ d₂₃ hp)
    rcases eq_or_eq_of_mem_closure P₂ hp hU
      (fun z ⟨hzX, hzU⟩ => by
        rcases hzX with (h | h) | h
        · exact absurd (Or.inl h) hzU
        · exact h
        · exact absurd (Or.inr h) hzU)
      (subset_union_right.trans subset_union_left) hR₁₂ hR₂₃ hR₁₂₂₃ hW
      (hcl hfR₁₂ (Or.inr hp.1)) (hcl hfR₂₃ (Or.inl hp.1)) hpWc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hU : (P₁.carrier ∪ P₂.carrier)ᶜ ∈ 𝓝 p :=
      (P₁.isCompact_carrier.union P₂.isCompact_carrier).isClosed.isOpen_compl.mem_nhds
        (hsub d₃₁ d₃₂ hp)
    rcases eq_or_eq_of_mem_closure P₃ hp hU
      (fun z ⟨hzX, hzU⟩ => by
        rcases hzX with (h | h) | h
        · exact absurd (Or.inl h) hzU
        · exact absurd (Or.inr h) hzU
        · exact h)
      subset_union_right hR₂₃ hR₁₃ hR₂₃₁₃ hW
      (hcl hfR₂₃ (Or.inr hp.1)) (hcl hfR₁₃ (Or.inr hp.1)) hpWc with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **Lemma 4.1.2 (ii)** (Diestel). Let `P₁, P₂, P₃` be three arcs between the same two ends but otherwise disjoint.
If `P` is an arc between a point of `P̊₁` and a point of `P̊₃` whose interior lies in the region of
`ℂ \ (P₁ ∪ P₃)` that contains `P̊₂` (the region of any point `z` of `P̊₂`), then `P̊ ∩ P̊₂ ≠ ∅`.

Diestel gives no proof. The proof here derives it from (i) and Theorem 4.1.1 (see the module docstring). -/
theorem inner_inter_nonempty_theta {P₁ P₂ P₃ : PolygonalArc} (hs₂ : P₂.start = P₁.start)
    (hf₂ : P₂.finish = P₁.finish) (hs₃ : P₃.start = P₁.start) (hf₃ : P₃.finish = P₁.finish)
    (h₁₂ : Disjoint P₁.inner P₂.inner) (h₁₃ : Disjoint P₁.inner P₃.inner) (h₂₃ : Disjoint P₂.inner P₃.inner)
    (P : PolygonalArc) (hs : P.start ∈ P₁.inner) (hf : P.finish ∈ P₃.inner) {z : ℂ} (hz : z ∈ P₂.inner)
    (hP : P.inner ⊆ connectedComponentIn (P₁.carrier ∪ P₃.carrier)ᶜ z) :
    (P.inner ∩ P₂.inner).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨R₁₂, R₂₃, R₁₃, hreg, -, -, -, hf₁₂, hf₂₃, hf₁₃⟩ := regions_compl_theta hs₂ hf₂ hs₃ hf₃ h₁₂ h₁₃ h₂₃
  set X := P₁.carrier ∪ P₂.carrier ∪ P₃.carrier with hX
  set C := P₁.carrier ∪ P₃.carrier with hC
  set O := connectedComponentIn Cᶜ z with hOdef
  have d₂₁ := disjoint_inner_carrier hs₂.symm hf₂.symm h₁₂.symm
  have d₂₃ := disjoint_inner_carrier (hs₃.trans hs₂.symm) (hf₃.trans hf₂.symm) h₂₃
  have d₁₂ := disjoint_inner_carrier hs₂ hf₂ h₁₂
  have d₃₁ := disjoint_inner_carrier hs₃.symm hf₃.symm h₁₃.symm
  have d₃₂ := disjoint_inner_carrier (hs₂.trans hs₃.symm) (hf₂.trans hf₃.symm) h₂₃.symm
  have d₁₃ := disjoint_inner_carrier hs₃ hf₃ h₁₃
  have hP₂C : P₂.inner ⊆ Cᶜ := fun w hw hwC =>
    hwC.elim (d₂₁.ne_of_mem hw · rfl) (d₂₃.ne_of_mem hw · rfl)
  have hzC : z ∈ Cᶜ := hP₂C hz
  have hO : O ∈ Cᶜ.regions := ⟨z, hzC, rfl⟩
  have hCc : IsClosed C := (P₁.isCompact_carrier.union P₃.isCompact_carrier).isClosed
  have hXc : IsClosed X :=
    ((P₁.isCompact_carrier.union P₂.isCompact_carrier).union P₃.isCompact_carrier).isClosed
  have hc₂ : P₂.carrier = P₂.inner ∪ {P₁.start, P₁.finish} := by
    rw [Theta.carrier_eq_inner_union P₂, hs₂, hf₂]
  have hxyC : ({P₁.start, P₁.finish} : Set ℂ) ⊆ C := by
    rintro w (rfl | rfl)
    exacts [Or.inl P₁.start_mem_carrier, Or.inl P₁.finish_mem_carrier]
  -- the interior of `P` misses the three arcs
  have hPX : P.inner ⊆ Xᶜ := by
    intro w hw hwX
    have hwO : w ∈ O := hP hw
    have hwC : w ∉ C := region_subset hO hwO
    rcases hwX with (h | h) | h
    · exact hwC (Or.inl h)
    · rw [hc₂] at h
      rcases h with h | h
      · exact (eq_empty_iff_forall_notMem.1 hne) w ⟨hw, h⟩
      · exact hwC (hxyC h)
    · exact hwC (Or.inr h)
  obtain ⟨p₀, hp₀⟩ := Theta.inner_nonempty P
  set R := connectedComponentIn Xᶜ p₀ with hRdef
  have hR : R ∈ Xᶜ.regions := ⟨p₀, hPX hp₀, rfl⟩
  have hPR : P.inner ⊆ R :=
    subset_region hR (Theta.isPreconnected_inner P) hPX hp₀ (mem_connectedComponentIn (hPX hp₀))
  have hfr : ∀ {w : ℂ}, w ∈ closure P.inner → w ∈ X → w ∈ frontier R := fun hw hwX =>
    ⟨closure_mono hPR hw, fun h => region_subset hR (interior_subset h) hwX⟩
  have hsfr : P.start ∈ frontier R :=
    hfr (Theta.start_mem_closure_inner P) (Or.inl (Or.inl (Theta.inner_subset_carrier P₁ hs)))
  have hffr : P.finish ∈ frontier R :=
    hfr (Theta.finish_mem_closure_inner P) (Or.inr (Theta.inner_subset_carrier P₃ hf))
  -- the region of `P̊` is the one with frontier `P₁ ∪ P₃`
  have hR₁₃ : R = R₁₃ := by
    have hR' : R ∈ ({R₁₂, R₂₃, R₁₃} : Set (Set ℂ)) := hreg ▸ hR
    rcases hR' with h | h | h
    · rw [h, hf₁₂] at hffr
      exact hffr.elim (fun h' => (d₃₁.ne_of_mem hf h' rfl).elim) (fun h' => (d₃₂.ne_of_mem hf h' rfl).elim)
    · rw [h, hf₂₃] at hsfr
      exact hsfr.elim (fun h' => (d₁₂.ne_of_mem hs h' rfl).elim) (fun h' => (d₁₃.ne_of_mem hs h' rfl).elim)
    · exact h
  -- all three regions of the theta lie in `O`
  have hXC : Xᶜ ⊆ Cᶜ := compl_subset_compl.2 fun w hw => hw.elim (Or.inl ∘ Or.inl) Or.inr
  have hRO : ∀ {R' : Set ℂ}, R' ∈ Xᶜ.regions → ∀ {w : ℂ}, w ∈ R' → w ∈ O → R' ⊆ O :=
    fun hR' _ hw hwO => subset_region hO (isPreconnected_region hR') ((region_subset hR').trans hXC) hw hwO
  have hreg₁₂ : R₁₂ ∈ Xᶜ.regions := hreg ▸ Or.inl rfl
  have hreg₂₃ : R₂₃ ∈ Xᶜ.regions := hreg ▸ Or.inr (Or.inl rfl)
  have hreg₁₃ : R₁₃ ∈ Xᶜ.regions := hreg ▸ Or.inr (Or.inr rfl)
  have hnear : ∀ {R' : Set ℂ}, R' ∈ Xᶜ.regions → z ∈ frontier R' → R' ⊆ O := by
    intro R' hR' hzR'
    obtain ⟨w, hw⟩ := _root_.mem_closure_iff.1 (frontier_subset_closure hzR') O
      (isOpen_region hCc.isOpen_compl hO) (mem_connectedComponentIn hzC)
    exact hRO hR' hw.2 hw.1
  have h₁₂O : R₁₂ ⊆ O := hnear hreg₁₂ (hf₁₂ ▸ Or.inr (Theta.inner_subset_carrier P₂ hz))
  have h₂₃O : R₂₃ ⊆ O := hnear hreg₂₃ (hf₂₃ ▸ Or.inl (Theta.inner_subset_carrier P₂ hz))
  have h₁₃O : R₁₃ ⊆ O := hRO hreg₁₃ (hR₁₃ ▸ mem_connectedComponentIn (hPX hp₀)) (hP hp₀)
  have hP₂O : P₂.inner ⊆ O := subset_region hO (Theta.isPreconnected_inner P₂) hP₂C hz (mem_connectedComponentIn hzC)
  have hall : Cᶜ ⊆ O := by
    intro w hw
    by_cases hwX : w ∈ X
    · have hw₂ : w ∈ P₂.carrier := by
        rcases hwX with (h | h) | h
        · exact absurd (Or.inl h) hw
        · exact h
        · exact absurd (Or.inr h) hw
      rw [hc₂] at hw₂
      rcases hw₂ with h | h
      · exact hP₂O h
      · exact absurd (hxyC h) hw
    · have hK : connectedComponentIn Xᶜ w ∈ Xᶜ.regions := ⟨w, hwX, rfl⟩
      have hwK := mem_connectedComponentIn (show w ∈ Xᶜ from hwX)
      rw [hreg] at hK
      rcases hK with h | h | h <;> rw [h] at hwK
      exacts [h₁₂O hwK, h₂₃O hwK, h₁₃O hwK]
  -- but `ℂ \ (P₁ ∪ P₃)` has two regions (Theorem 4.1.1)
  obtain ⟨I, O', hreg', hIO', -, -⟩ := jordan_union hs₃ hf₃ h₁₃
  have hI : I ∈ Cᶜ.regions := hreg' ▸ Or.inl rfl
  have hO' : O' ∈ Cᶜ.regions := hreg' ▸ Or.inr rfl
  obtain ⟨i, hi⟩ := region_nonempty hI
  obtain ⟨o, ho⟩ := region_nonempty hO'
  exact hIO' ((region_eq_of_mem hI hO hi (hall (region_subset hI hi))).trans
    (region_eq_of_mem hO' hO ho (hall (region_subset hO' ho))).symm)

/-- **Lemma 4.1.3** (Diestel). Let `X₁, X₂` be disjoint sets, each the union of finitely many points and arcs, and let
`P` be an arc between a point of `X₁` and a point of `X₂` whose interior `P̊` lies in a region `O` of
`ℂ \ (X₁ ∪ X₂)`. Then `O \ P̊` is a region of `ℂ \ (X₁ ∪ P ∪ X₂)`.

Diestel gives no proof. The proof here shows that `O \ P̊` is connected by the parity argument of
`PolygonalArc.Theta.false_of_jump` (see the module docstring). -/
theorem diff_inner_mem_regions {X₁ X₂ O : Set ℂ} (h₁ : X₁.IsSegmentUnion) (h₂ : X₂.IsSegmentUnion)
    (hd : Disjoint X₁ X₂) (P : PolygonalArc) (hs : P.start ∈ X₁) (hf : P.finish ∈ X₂)
    (hO : O ∈ (X₁ ∪ X₂)ᶜ.regions) (hPO : P.inner ⊆ O) :
    O \ P.inner ∈ (X₁ ∪ P.carrier ∪ X₂)ᶜ.regions := by
  classical
  have hcpt : ∀ {X : Set ℂ}, X.IsSegmentUnion → IsCompact X := by
    rintro X ⟨S, rfl⟩
    exact S.isCompact_biUnion fun p _ => Polygon.Jordan.isCompact_segment _ _
  have hXc : IsClosed (X₁ ∪ X₂) := ((hcpt h₁).union (hcpt h₂)).isClosed
  have hOo : IsOpen O := isOpen_region hXc.isOpen_compl hO
  have hOX : O ⊆ (X₁ ∪ X₂)ᶜ := region_subset hO
  have hOP : O \ P.inner = O \ P.carrier := by
    ext z
    constructor
    · rintro ⟨hz, hzi⟩
      refine ⟨hz, fun hzc => hzi ⟨hzc, ?_⟩⟩
      rintro (h | h)
      · exact hOX hz (Or.inl (h ▸ hs))
      · exact hOX hz (Or.inr ((mem_singleton_iff.1 h) ▸ hf))
    · rintro ⟨hz, hzc⟩
      exact ⟨hz, fun h => hzc h.1⟩
  have hU : IsOpen (O \ P.carrier) := hOo.sdiff (Theta.isClosed_carrier P)
  -- `O \ P̊` is connected
  have hconn : IsPreconnected (O \ P.inner) := by
    rw [hOP]
    refine isPreconnected_of_forall_constant fun G hG x hx y hy => ?_
    -- the points near which `G` is constant off `P`
    set J := {q : ℂ | ∃ c : Bool, ∀ᶠ z in 𝓝 q, z ∉ P.carrier → G z = c} with hJ
    have hJo : IsOpen J := by
      refine isOpen_iff_mem_nhds.2 fun q ⟨c, hc⟩ => ?_
      filter_upwards [eventually_eventually_nhds.2 hc] with q' hq' using ⟨c, hq'⟩
    -- about an inner point where `G` changes across `P`, it changes across `P` at every inner point
    have hV : ∀ q ∈ P.inner, q ∉ J → ∃ r > 0, ∀ q' ∈ ball q r, q' ∈ P.inner → q' ∉ J := by
      intro q hq hqJ
      obtain ⟨r, hr, hrO, S₁, S₂, h₁', h₂', hS, hcl⟩ := Theta.exists_sectors P hq (hOo.mem_nhds (hPO hq))
      have hSU : S₁ ∪ S₂ ⊆ O \ P.carrier := hS ▸ fun z hz => ⟨hrO hz.1, hz.2⟩
      have hq₁ := (hcl ⟨mem_ball_self hr, Theta.inner_subset_carrier P hq⟩).1
      have hq₂ := (hcl ⟨mem_ball_self hr, Theta.inner_subset_carrier P hq⟩).2
      obtain ⟨z₁, hz₁⟩ := closure_nonempty_iff.1 ⟨q, hq₁⟩
      obtain ⟨z₂, hz₂⟩ := closure_nonempty_iff.1 ⟨q, hq₂⟩
      have hG₁ : ∀ z ∈ S₁, G z = G z₁ := fun z hz =>
        h₁'.constant (hG.mono (subset_union_left.trans hSU)) hz hz₁
      have hG₂ : ∀ z ∈ S₂, G z = G z₂ := fun z hz =>
        h₂'.constant (hG.mono (subset_union_right.trans hSU)) hz hz₂
      have hne : G z₁ ≠ G z₂ := by
        intro he
        refine hqJ ⟨G z₁, ?_⟩
        filter_upwards [ball_mem_nhds q hr] with z hz hzc
        have : z ∈ S₁ ∪ S₂ := hS ▸ ⟨hz, hzc⟩
        rcases this with h | h
        · exact hG₁ z h
        · rw [hG₂ z h, he]
      refine ⟨r, hr, fun q' hq' hq'i ⟨c, hc⟩ => hne ?_⟩
      have hq'c := hcl ⟨hq', Theta.inner_subset_carrier P hq'i⟩
      obtain ⟨w₁, hw₁, hw₁S⟩ := _root_.mem_closure_iff_nhds.1 hq'c.1 _ hc
      obtain ⟨w₂, hw₂, hw₂S⟩ := _root_.mem_closure_iff_nhds.1 hq'c.2 _ hc
      rw [← hG₁ w₁ hw₁S, ← hG₂ w₂ hw₂S, hw₁ (hSU (Or.inl hw₁S)).2, hw₂ (hSU (Or.inr hw₂S)).2]
    set V := ⋃ q ∈ {q | q ∈ P.inner ∧ q ∉ J},
      ⋃ r ∈ {r : ℝ | 0 < r ∧ ∀ q' ∈ ball q r, q' ∈ P.inner → q' ∉ J}, ball q r with hVdef
    have hVo : IsOpen V := isOpen_biUnion fun _ _ => isOpen_biUnion fun _ _ => isOpen_ball
    have hVJ : ∀ q ∈ P.inner, q ∈ V → q ∉ J := by
      intro q hq hqV
      simp only [hVdef, mem_iUnion, exists_prop] at hqV
      obtain ⟨q₀, -, r, ⟨-, hr⟩, hq₀⟩ := hqV
      exact hr q hq₀ hq
    rcases isPreconnected_iff_subset_of_disjoint.1 (Theta.isPreconnected_inner P) J V hJo hVo
      (fun q hq => by
        by_cases hqJ : q ∈ J
        · exact Or.inl hqJ
        · obtain ⟨r, hr, hrJ⟩ := hV q hq hqJ
          exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, hqJ⟩, mem_iUnion₂.2 ⟨r, ⟨hr, hrJ⟩, mem_ball_self hr⟩⟩))
      (eq_empty_iff_forall_notMem.2 fun q ⟨hq, hqJ, hqV⟩ => hVJ q hq hqV hqJ) with hPJ | hPV
    · -- `G` extends over `P̊` to a locally constant function on `O`, which is constant
      set G' : ℂ → Bool := fun z => if h : z ∈ P.inner then Classical.choose (hPJ h) else G z with hG'
      have hG'P : ∀ q (hq : q ∈ P.inner), ∀ᶠ z in 𝓝 q, z ∉ P.carrier → G z = G' q := by
        intro q hq
        simp only [hG', hq, ↓reduceDIte]
        exact Classical.choose_spec (hPJ hq)
      have hG'off : ∀ z, z ∉ P.inner → G' z = G z := fun z hz => by simp only [hG', hz, ↓reduceDIte]
      have hloc : ∀ z ∈ O, ∀ᶠ w in 𝓝 z, G' w = G' z := by
        intro z hzO
        by_cases hzi : z ∈ P.inner
        · have h1 := eventually_eventually_nhds.2 (hG'P z hzi)
          filter_upwards [h1, hOo.mem_nhds hzO] with w hw hwO
          by_cases hwi : w ∈ P.inner
          · obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := ((hw.and (hG'P w hwi)).and_frequently
              (Theta.frequently_notMem_carrier P hwi)).exists
            rw [← hu2 hu, hu1 hu]
          · have hwU : w ∈ O \ P.carrier := hOP ▸ (show w ∈ O \ P.inner from ⟨hwO, hwi⟩)
            have hwc : w ∉ P.carrier := hwU.2
            rw [hG'off w hwi, hw.self_of_nhds hwc]
        · have hzU : z ∈ O \ P.carrier := hOP ▸ ⟨hzO, hzi⟩
          have hGz : ∀ᶠ w in 𝓝 z, G w = G z :=
            (hG.continuousAt (hU.mem_nhds hzU)).eventually (isOpen_discrete {G z} |>.mem_nhds rfl)
          filter_upwards [hGz, hU.mem_nhds hzU] with w hw hwU
          simp only [hG'off w fun h => hwU.2 h.1, hG'off z hzi, hw]
      have hcont : ContinuousOn G' O := fun z hz =>
        ContinuousAt.continuousWithinAt (show ContinuousAt G' z from
          (tendsto_pure.2 (hloc z hz)).mono_right (pure_le_nhds _))
      have hxi : x ∉ P.inner := fun h => hx.2 h.1
      have hyi : y ∉ P.inner := fun h => hy.2 h.1
      rw [← hG'off x hxi, ← hG'off y hyi]
      exact (isPreconnected_region hO).constant hcont hx.1 hy.1
    · -- `G` changes across `P` everywhere: the parity argument
      exact (Theta.false_of_jump h₁ h₂ hd P hs hf hO ⟨hOo, hPO, hG, fun q hq c hc =>
        hVJ q hq (hPV hq) ⟨c, hc⟩⟩).elim
  -- `O \ P̊` is not empty
  obtain ⟨q, hq⟩ := Theta.inner_nonempty P
  obtain ⟨z₀, hz₀O, hz₀c⟩ : ∃ z, z ∈ O ∧ z ∉ P.carrier :=
    ((Theta.frequently_notMem_carrier P hq).and_eventually (hOo.mem_nhds (hPO hq))).exists.imp
      fun z h => ⟨h.2, h.1⟩
  have hz₀ : z₀ ∈ O \ P.inner := ⟨hz₀O, fun h => hz₀c h.1⟩
  -- and it is a region
  have hY : O \ P.inner ⊆ (X₁ ∪ P.carrier ∪ X₂)ᶜ := by
    rw [hOP]
    rintro z ⟨hzO, hzc⟩ ((h | h) | h)
    · exact hOX hzO (Or.inl h)
    · exact hzc h
    · exact hOX hzO (Or.inr h)
  refine ⟨z₀, hY hz₀, subset_antisymm ?_ (hconn.subset_connectedComponentIn hz₀ hY)⟩
  intro z hz
  have hzO : z ∈ O := by
    obtain ⟨x, -, rfl⟩ := hO
    rw [connectedComponentIn_eq hz₀O]
    refine connectedComponentIn_mono z₀ (compl_subset_compl.2 ?_) hz
    intro w hw
    rcases hw with h | h
    exacts [Or.inl (Or.inl h), Or.inr h]
  refine ⟨hzO, fun hzi => ?_⟩
  exact connectedComponentIn_subset _ _ hz (Or.inl (Or.inr hzi.1))

end PolygonalArc
