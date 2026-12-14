module

public import Nanuq.SplitSystems.Grove
public import Nanuq.External.Gambette2012.Theorem2
public import Allman2023.Networks.TrdTree

/-!
# A tree displayed on a semidirected network is contained in its network

Definition 13 (`def:grove`) displays a tree on a semidirected network `S` by deleting arcs `D`
(`Nanuq.IsDisplayedTree`). This module proves that each side of a split of such a tree is a side of a split of an
unrooted phylogenetic tree of Gambette et al. contained in the network of `S` with its vertices of degree two
suppressed (`Allman2023.suppressDegreeTwo`), when the taxa are distinct vertices of degree one, no vertex has degree
more than three, and `S` is connected: `exists_contained_of_isDisplayedTree`. It is the step "`𝒮(N⁻) ⊆ 𝒮(N^u)`" of
Corollary 16, on `N⁻` and on `N_c⁻`.

* `IsEss`: the essential arcs, kept with taxa on both sides. They join the taxa (`walks_ess_leaf`) and form a tree
  (`essGraph`, `essGraph_isTree`) whose leaves are the taxa (`nodeDegree_essGraph_cases`).
* `treeNet`: that tree with its vertices of degree two suppressed, an unrooted phylogenetic tree
  (`treeNet_isPhylogeneticTree`) with the sides of `D` (`isSplitOfTree_treeNet`).
* `phi0`: on a tree rooted at a vertex, the vertex of degree other than two reached away from the root through vertices
  of degree two. `exists_extend`: a map from a part of a connected graph with connected fibers extends to the whole
  graph with connected fibers.
* `isContained_treeNet`: the vertices of the tree go to themselves, its vertices of degree two to the next vertex of
  degree other than two away from a taxon, and the vertices off it to the fiber of a neighbour.

Helper declarations of `Nanuq/SplitSystems/Circular.lean`, in the namespace `Nanuq.CC`.
-/

@[expose] public noncomputable section

open Phylogenetics Finset
open Allman2023 (nodeDegree suppressDegreeTwo ChainLink)
open Allman2023.TreeSuppression
open External.Gambette2012
open scoped Classical

namespace Nanuq.CC

variable {W F X : Type*} {H : DirectedMultigraph W F}

/-- A walk from outside a set into it, when a single allowed arc `f` crosses it, reaches the end of `f` outside the set
without `f`. -/
theorem walks_exit {A : Set F} {R : Set W} {f : F} {p q : W} (hR : ∀ g ∈ A, g ≠ f → ¬ H.Crosses g R)
    (hf : Ends H f p q) (hq : q ∈ R) {a b : W} (h : H.Walks A a b) (ha : a ∉ R) (hb : b ∈ R) :
    H.Walks (A \ {f}) a p := by
  have key : ∀ u, H.Walks A a u → (u ∉ R ∧ H.Walks (A \ {f}) a u) ∨ H.Walks (A \ {f}) a p := by
    intro u hu
    induction hu with
    | refl => exact Or.inl ⟨ha, .refl⟩
    | @tail u u' _ hstep ih =>
      rcases ih with ⟨hu, hw⟩ | hw
      · obtain ⟨g, hgA, hg⟩ := hstep
        by_cases hgf : g = f
        · subst hgf
          have hg' : Ends H g u u' := hg
          rcases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hg' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
          · exact Or.inr (by rw [← h₃.symm.trans h₁]; exact hw)
          · exact False.elim (hu (by rw [h₄.symm.trans h₂]; exact hq))
          · exact False.elim (hu (by rw [h₃.symm.trans h₁]; exact hq))
          · exact Or.inr (by rw [← h₄.symm.trans h₂]; exact hw)
        · have hnc := hR g hgA hgf
          have hu' : u' ∉ R := by
            intro hu'
            apply hnc
            rcases hg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · exact Or.inr ⟨h₂ ▸ hu', h₁ ▸ hu⟩
            · exact Or.inl ⟨h₁ ▸ hu', h₂ ▸ hu⟩
          exact Or.inl ⟨hu', hw.tail ⟨g, ⟨hgA, hgf⟩, hg⟩⟩
      · exact Or.inr hw
  rcases key b h with ⟨hb', -⟩ | hw
  · exact absurd hb hb'
  · exact hw

variable (H) (ℓ : X → W) (D : Set F)

/-- An essential arc: kept, with taxa on both sides when it is removed from the arcs kept. -/
def IsEss (e : F) : Prop :=
  e ∉ D ∧ (∃ x, H.Walks (Dᶜ \ {e}) (H.source e) (ℓ x)) ∧ ∃ y, H.Walks (Dᶜ \ {e}) (H.target e) (ℓ y)

/-- The conditions of Definition 13 on the arcs `D` deleted, other than the choice of the hybrid edges: the arcs kept join
the taxa, and each of them joining a taxon is the only connection between its ends. -/
structure Good : Prop where
  conn : ∀ x y, H.Walks Dᶜ (ℓ x) (ℓ y)
  bridge : ∀ e, e ∉ D → (∃ x, H.Walks Dᶜ (H.source e) (ℓ x)) → ¬ H.Walks (Dᶜ \ {e}) (H.source e) (H.target e)

variable {H ℓ D}

/-- An essential arc is kept. -/
theorem IsEss.not_mem {e : F} (he : IsEss H ℓ D e) : e ∉ D := he.1

/-- An arc kept but not essential has a side without taxa. -/
theorem dead_of_not_isEss {e : F} (heD : e ∉ D) (he : ¬ IsEss H ℓ D e) {u u' : W} (hu : Ends H e u u') :
    (∀ z, ¬ H.Walks (Dᶜ \ {e}) u (ℓ z)) ∨ ∀ z, ¬ H.Walks (Dᶜ \ {e}) u' (ℓ z) := by
  simp only [IsEss, not_and, not_exists] at he
  by_cases h₁ : ∃ x, H.Walks (Dᶜ \ {e}) (H.source e) (ℓ x)
  · have h₂ := he heD h₁
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr h₂
    · exact Or.inl h₂
  · push Not at h₁
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h₁
    · exact Or.inr h₁

/-- The essential arcs are among the arcs kept other than a non-essential one. -/
theorem ess_subset {f : F} (hf : ¬ IsEss H ℓ D f) : {e | IsEss H ℓ D e} ⊆ Dᶜ \ {f} :=
  fun _ he => ⟨he.1, fun h => hf (h ▸ he)⟩

/-- **Walks from a taxon, along the arcs kept**: they stay on the essential arcs, or are in a side without taxa of an arc
kept, beyond its end on the essential arcs. -/
theorem walks_ess_or_dead (x : X) {u : W} (h : H.Walks Dᶜ (ℓ x) u) :
    H.Walks {e | IsEss H ℓ D e} (ℓ x) u ∨ ∃ f p q, f ∉ D ∧ ¬ IsEss H ℓ D f ∧ Ends H f p q ∧
      H.Walks {e | IsEss H ℓ D e} (ℓ x) p ∧ H.Walks (Dᶜ \ {f}) q u ∧ ∀ z, ¬ H.Walks (Dᶜ \ {f}) q (ℓ z) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail u u' _ hstep ih =>
    obtain ⟨g, hgD, hgl⟩ := hstep
    have hg' : Ends H g u u' := hgl
    rcases ih with hK | ⟨f, p, q, hfD, hfK, hf, hKp, hqu, hdead⟩
    · by_cases hess : IsEss H ℓ D g
      · exact Or.inl (hK.tail ⟨g, hess, hgl⟩)
      · rcases dead_of_not_isEss hgD hess hg' with hdu | hdu'
        · exact absurd (H.walks_symm (DirectedMultigraph.walks_mono (ess_subset hess) hK)) (hdu x)
        · exact Or.inr ⟨g, u, u', hgD, hess, hg', hK, .refl, hdu'⟩
    · by_cases hgf : g = f
      · subst hgf
        rcases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hg' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
        · refine Or.inr ⟨g, p, q, hfD, hfK, Or.inl ⟨h₁, h₂⟩, hKp, ?_, hdead⟩
          rw [show u' = q from h₄.symm.trans h₂]
          exact .refl
        · exact Or.inl (by rw [show u' = p from h₃.symm.trans h₁]; exact hKp)
        · exact Or.inl (by rw [show u' = p from h₄.symm.trans h₂]; exact hKp)
        · refine Or.inr ⟨g, p, q, hfD, hfK, Or.inr ⟨h₁, h₂⟩, hKp, ?_, hdead⟩
          rw [show u' = q from h₃.symm.trans h₁]
          exact .refl
      · exact Or.inr ⟨f, p, q, hfD, hfK, hf, hKp, hqu.tail ⟨g, ⟨hgD, hgf⟩, hgl⟩, hdead⟩

/-- **The essential arcs join the taxa.** -/
theorem walks_ess_leaf (hG : Good H ℓ D) (x y : X) : H.Walks {e | IsEss H ℓ D e} (ℓ x) (ℓ y) := by
  rcases walks_ess_or_dead x (hG.conn x y) with h | ⟨f, p, q, -, -, -, -, hqu, hdead⟩
  · exact h
  · exact absurd hqu (hdead y)

/-- The source of an essential arc is joined to a taxon by the arcs kept. -/
theorem IsEss.walks_source {e : F} (he : IsEss H ℓ D e) : ∃ x, H.Walks Dᶜ (H.source e) (ℓ x) := by
  obtain ⟨-, ⟨x, hx⟩, -⟩ := he
  exact ⟨x, DirectedMultigraph.walks_mono Set.sdiff_subset hx⟩

/-- No walk of the arcs kept other than an essential arc joins its ends. -/
theorem IsEss.not_walks (hG : Good H ℓ D) {e : F} (he : IsEss H ℓ D e) :
    ¬ H.Walks (Dᶜ \ {e}) (H.source e) (H.target e) :=
  hG.bridge e he.1 he.walks_source

/-- **The source of an essential arc is joined to a taxon by essential arcs.** Otherwise it lies in a side without taxa of
another arc, and both its ends would reach the end of that arc outside the side without it. -/
theorem exists_walks_ess_source (hG : Good H ℓ D) {e : F} (he : IsEss H ℓ D e) :
    ∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) (H.source e) := by
  obtain ⟨heD, ⟨s, hs⟩, ⟨t, ht⟩⟩ := he
  rcases walks_ess_or_dead s (H.walks_symm (DirectedMultigraph.walks_mono Set.sdiff_subset hs)) with hK |
    ⟨f, p, q, -, hfK, hf, -, hqu, hdead⟩
  · exact ⟨s, hK⟩
  · exfalso
    have hfe : f ≠ e := by
      rintro rfl
      exact hfK ⟨heD, ⟨s, hs⟩, ⟨t, ht⟩⟩
    have hR : ∀ g ∈ Dᶜ \ {e}, g ≠ f → ¬ H.Crosses g {w | H.Walks (Dᶜ \ {f}) q w} :=
      fun g hg hgf => H.not_crosses_walk_component _ q ⟨hg.1, hgf⟩
    have htR : H.Walks (Dᶜ \ {f}) q (H.target e) := hqu.tail ⟨e, ⟨heD, hfe.symm⟩, Or.inl ⟨rfl, rfl⟩⟩
    have h₁ := walks_exit hR hf .refl (H.walks_symm hs) (hdead s) hqu
    have h₂ := walks_exit hR hf .refl (H.walks_symm ht) (hdead t) htR
    have : H.Walks (Dᶜ \ {e}) (H.source e) (H.target e) :=
      (hs.trans (DirectedMultigraph.walks_mono Set.sdiff_subset h₁)).trans
        (H.walks_symm (ht.trans (DirectedMultigraph.walks_mono Set.sdiff_subset h₂)))
    exact hG.bridge e heD ⟨s, DirectedMultigraph.walks_mono Set.sdiff_subset hs⟩ this

/-- The ends of an essential arc are joined to a taxon by essential arcs. -/
theorem exists_walks_ess_of_ends (hG : Good H ℓ D) {e : F} (he : IsEss H ℓ D e) {v : W}
    (hv : H.source e = v ∨ H.target e = v) : ∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) v := by
  obtain ⟨x, hx⟩ := exists_walks_ess_source hG he
  rcases hv with rfl | rfl
  · exact ⟨x, hx⟩
  · exact ⟨x, hx.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- Two ends of one arc: the other end is determined. -/
theorem ends_eq_or_eq {e : F} {p q u u' : W} (he : Ends H e p q) (hu : Ends H e u u') :
    (u = p ∧ u' = q) ∨ (u = q ∧ u' = p) := by
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hu with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact Or.inl ⟨h₃.symm.trans h₁, h₄.symm.trans h₂⟩
  · exact Or.inr ⟨h₄.symm.trans h₂, h₃.symm.trans h₁⟩
  · exact Or.inr ⟨h₃.symm.trans h₁, h₄.symm.trans h₂⟩
  · exact Or.inl ⟨h₄.symm.trans h₂, h₃.symm.trans h₁⟩

/-- An arc at a vertex has an other end. -/
theorem ends_of_at {e : F} {v : W} (h : H.source e = v ∨ H.target e = v) : ∃ c, Ends H e v c := by
  rcases h with h | h
  · exact ⟨H.target e, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨H.source e, Or.inr ⟨rfl, h⟩⟩

/-- The arc with the ends `v` and `c` is at `v`. -/
theorem ends_at_left {e : F} {v c : W} (h : Ends H e v c) : H.source e = v ∨ H.target e = v := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **The arc at a taxon is essential**, when there is another taxon. -/
theorem exists_isEss_leaf [Finite F] (hG : Good H ℓ D) (hinj : Function.Injective ℓ) {x y : X} (hxy : x ≠ y)
    (hdeg : nodeDegree H (ℓ x) = 1) :
    ∃ g, IsEss H ℓ D g ∧ (H.source g = ℓ x ∨ H.target g = ℓ x) ∧
      ∀ f, (H.source f = ℓ x ∨ H.target f = ℓ x) → f = g := by
  obtain ⟨g, hloop, hg, huniq⟩ := (Allman2023.nodeDegree_eq_one_iff (G := H)).1 hdeg
  obtain ⟨z, hz⟩ := ends_of_at hg
  have hzx : z ≠ ℓ x := by
    intro h
    rcases hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hloop (h₁.trans (h₂.trans h).symm)
    · exact hloop (h₁.trans (h.trans h₂.symm))
  have key : ∀ u, H.Walks Dᶜ (ℓ x) u → u = ℓ x ∨ (g ∉ D ∧ H.Walks (Dᶜ \ {g}) z u) := by
    intro u hu
    induction hu with
    | refl => exact Or.inl rfl
    | @tail u u' _ hstep ih =>
      obtain ⟨h, hhD, hhl⟩ := hstep
      have hh' : Ends H h u u' := hhl
      rcases ih with rfl | ⟨hgD, hw⟩
      · have hhg := huniq h (ends_at_left hh')
        subst hhg
        rcases ends_eq_or_eq hz hh' with ⟨-, rfl⟩ | ⟨h₁, -⟩
        · exact Or.inr ⟨hhD, .refl⟩
        · exact absurd h₁.symm hzx
      · by_cases hhg : h = g
        · subst hhg
          rcases ends_eq_or_eq hz hh' with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr ⟨hgD, .refl⟩
          · exact Or.inl rfl
        · exact Or.inr ⟨hgD, hw.tail ⟨h, ⟨hhD, hhg⟩, hhl⟩⟩
  rcases key _ (hG.conn x y) with h | ⟨hgD, hw⟩
  · exact absurd (hinj h) (Ne.symm hxy)
  · refine ⟨g, ⟨hgD, ?_, ?_⟩, hg, huniq⟩
    · rcases hz with ⟨h₁, -⟩ | ⟨h₁, -⟩
      · exact ⟨x, by rw [h₁]; exact .refl⟩
      · exact ⟨y, by rw [h₁]; exact hw⟩
    · rcases hz with ⟨-, h₂⟩ | ⟨-, h₂⟩
      · exact ⟨y, by rw [h₂]; exact hw⟩
      · exact ⟨x, by rw [h₂]; exact .refl⟩

/-- **A vertex joined to the taxa by essential arcs, other than a taxon, is at two essential arcs.** With one, the side
of that arc at the vertex would reach its taxa through another arc at the vertex, whose other side has taxa too. -/
theorem exists_two_isEss (hG : Good H ℓ D) {w : W} (hw : ∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) w)
    (hnl : ∀ x, ℓ x ≠ w) :
    ∃ e e', e ≠ e' ∧ IsEss H ℓ D e ∧ IsEss H ℓ D e' ∧ (H.source e = w ∨ H.target e = w) ∧
      (H.source e' = w ∨ H.target e' = w) := by
  obtain ⟨x, hx⟩ := hw
  obtain ⟨e, o, he, heo⟩ : ∃ e o, IsEss H ℓ D e ∧ Ends H e w o := by
    rcases Relation.ReflTransGen.cases_tail hx with h | ⟨c, -, f, hf, hfl⟩
    · exact absurd h.symm (hnl x)
    · exact ⟨f, c, hf, Ends.symm hfl⟩
  by_contra hall
  push Not at hall
  have hone : ∀ f, IsEss H ℓ D f → (H.source f = w ∨ H.target f = w) → f = e := by
    intro f hf hfw
    by_contra hfe
    have := hall f e hfe hf he hfw
    rcases ends_at_left heo with h | h
    · exact this.1 h
    · exact this.2 h
  -- the taxa on the two sides of `e`
  obtain ⟨heD, hsrc, htgt⟩ := he
  obtain ⟨⟨z, hz⟩, ⟨t, ht⟩⟩ : (∃ z, H.Walks (Dᶜ \ {e}) w (ℓ z)) ∧ ∃ t, H.Walks (Dᶜ \ {e}) o (ℓ t) := by
    rcases heo with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁ ▸ hsrc, h₂ ▸ htgt⟩
    · exact ⟨h₂ ▸ htgt, h₁ ▸ hsrc⟩
  have hbr := (IsEss.not_walks hG ⟨heD, hsrc, htgt⟩)
  have hwo : ¬ H.Walks (Dᶜ \ {e}) o w := by
    intro h
    rcases heo with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂] at hbr
      exact hbr (H.walks_symm h)
    · rw [h₁, h₂] at hbr
      exact hbr h
  -- the walk from `w` to `ℓ z` leaves `w` by an arc other than `e`
  have key : ∀ u, H.Walks (Dᶜ \ {e}) w u → u = w ∨
      ∃ f c, f ∉ D ∧ f ≠ e ∧ Ends H f w c ∧ H.Walks (Dᶜ \ {f}) c u := by
    intro u hu
    induction hu with
    | refl => exact Or.inl rfl
    | @tail u u' _ hstep ih =>
      obtain ⟨g, ⟨hgD, hge⟩, hgl⟩ := hstep
      have hg' : Ends H g u u' := hgl
      rcases ih with rfl | ⟨f, c, hfD, hfe, hf, hcu⟩
      · exact Or.inr ⟨g, u', hgD, hge, hg', .refl⟩
      · by_cases hgf : g = f
        · subst hgf
          rcases ends_eq_or_eq hf hg' with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr ⟨g, u', hfD, hfe, hf, .refl⟩
          · exact Or.inl rfl
        · exact Or.inr ⟨f, c, hfD, hfe, hf, hcu.tail ⟨g, ⟨hgD, hgf⟩, hgl⟩⟩
  rcases key _ hz with h | ⟨f, c, hfD, hfe, hf, hcz⟩
  · exact hnl z h
  have hfK : ¬ IsEss H ℓ D f := fun hf' => hfe (hone f hf' (ends_at_left hf))
  rcases dead_of_not_isEss hfD hfK hf with hd | hd
  · -- the side of `f` at `w` reaches `ℓ t` through `e`
    apply hd t
    have havoid : ∀ u, H.Walks (Dᶜ \ {e}) o u → H.Walks (Dᶜ \ {f}) o u := by
      intro u hu
      induction hu with
      | refl => exact .refl
      | @tail u u' hprev hstep ih =>
        obtain ⟨g, ⟨hgD, hge⟩, hgl⟩ := hstep
        have hgf : g ≠ f := by
          rintro rfl
          rcases ends_eq_or_eq hf (hgl : Ends H g u u') with ⟨rfl, -⟩ | ⟨-, rfl⟩
          · exact hwo hprev
          · exact hwo (hprev.tail ⟨g, ⟨hgD, hge⟩, hgl⟩)
        exact ih.tail ⟨g, ⟨hgD, hgf⟩, hgl⟩
    have hwo' : H.AdjOn (Dᶜ \ {f}) w o := ⟨e, ⟨heD, fun h => hfe h.symm⟩, heo⟩
    exact (Relation.ReflTransGen.single hwo').trans (havoid _ ht)
  · exact hd z hcz

/-! ### The tree of the essential arcs -/

variable (H ℓ D)

/-- The vertices joined to the taxa by essential arcs. -/
abbrev EssV := {w : W // ∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) w}

/-- The essential arcs. -/
abbrev EssE := {e : F // IsEss H ℓ D e}

/-- The graph of the essential arcs, on the vertices that they join to the taxa: the tree left on the taxa. -/
def essGraph (hG : Good H ℓ D) : DirectedMultigraph (EssV H ℓ D) (EssE H ℓ D) where
  source e := ⟨H.source e.1, exists_walks_ess_of_ends hG e.2 (Or.inl rfl)⟩
  target e := ⟨H.target e.1, exists_walks_ess_of_ends hG e.2 (Or.inr rfl)⟩

variable {H ℓ D}

/-- The source of an arc of the tree is its source in `H`. -/
@[simp] theorem essGraph_source_val (hG : Good H ℓ D) (e : EssE H ℓ D) : ((essGraph H ℓ D hG).source e).1 = H.source e.1 :=
  rfl

/-- The target of an arc of the tree is its target in `H`. -/
@[simp] theorem essGraph_target_val (hG : Good H ℓ D) (e : EssE H ℓ D) : ((essGraph H ℓ D hG).target e).1 = H.target e.1 :=
  rfl

/-- A walk of essential arcs from a vertex of the tree is a walk of the tree. -/
theorem essGraph_walks_of (hG : Good H ℓ D) {a : W} (ha : ∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) a) {b : W}
    (h : H.Walks {e | IsEss H ℓ D e} a b) :
    ∃ hb, (essGraph H ℓ D hG).Walks Set.univ ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl => exact ⟨ha, .refl⟩
  | @tail b c hab hbc ih =>
    obtain ⟨hb, hw⟩ := ih
    obtain ⟨e, he, hel⟩ := hbc
    have hc : ∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) c := by
      obtain ⟨x, hx⟩ := ha
      exact ⟨x, (hx.trans hab).tail ⟨e, he, hel⟩⟩
    refine ⟨hc, hw.tail ⟨⟨e, he⟩, Set.mem_univ _, ?_⟩⟩
    rcases hel with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩
    · exact Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩

/-- A walk of the tree is a walk of `H` on the same arcs. -/
theorem essGraph_walks_val (hG : Good H ℓ D) {S : Set (EssE H ℓ D)} {a b : EssV H ℓ D}
    (h : (essGraph H ℓ D hG).Walks S a b) : H.Walks (Subtype.val '' S) a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨e, he, hel⟩ := hbc
    refine ih.tail ⟨e.1, ⟨e, he, rfl⟩, ?_⟩
    rcases hel with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
    · exact Or.inr ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩

/-- **The essential arcs form a tree.** -/
theorem essGraph_isTree (hG : Good H ℓ D) : (essGraph H ℓ D hG).IsTree := by
  refine ⟨fun a b => ?_, fun e he => ?_⟩
  · obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    have hw : H.Walks {e | IsEss H ℓ D e} a.1 b.1 :=
      ((H.walks_symm hx).trans (walks_ess_leaf hG x y)).trans hy
    obtain ⟨hb, hw'⟩ := essGraph_walks_of hG a.2 hw
    exact hw'
  · have := essGraph_walks_val hG he
    refine IsEss.not_walks hG e.2 (DirectedMultigraph.walks_mono ?_ this)
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f.2.1, fun h => hf (Subtype.ext h)⟩

/-- The arcs of the tree at a vertex are among those of `H`. -/
theorem nodeDegree_essGraph_le [Finite F] (hG : Good H ℓ D) (v : EssV H ℓ D) :
    nodeDegree (essGraph H ℓ D hG) v ≤ nodeDegree H v.1 := by
  rw [nodeDegree_eq_ncard_edgesAt (essGraph_isTree hG)]
  have h₁ : (edgesAt (essGraph H ℓ D hG) v).ncard ≤ {e : F | H.source e = v.1 ∨ H.target e = v.1}.ncard := by
    refine Set.ncard_le_ncard_of_injOn Subtype.val (fun e he => ?_) Subtype.val_injective.injOn (Set.toFinite _)
    rcases he with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have h₂ : {e : F | H.source e = v.1 ∨ H.target e = v.1}.ncard ≤ nodeDegree H v.1 := by
    have : {e : F | H.source e = v.1 ∨ H.target e = v.1} = {e | H.target e = v.1} ∪ {e | H.source e = v.1} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact or_comm
    rw [this, nodeDegree]
    exact Set.ncard_union_le _ _
  exact h₁.trans h₂

/-- **A taxon is a leaf of the tree.** -/
theorem nodeDegree_essGraph_leaf [Finite F] (hG : Good H ℓ D) (hinj : Function.Injective ℓ) {x y : X} (hxy : x ≠ y)
    (hdeg : nodeDegree H (ℓ x) = 1) (hv : ∃ z, H.Walks {e | IsEss H ℓ D e} (ℓ z) (ℓ x)) :
    nodeDegree (essGraph H ℓ D hG) ⟨ℓ x, hv⟩ = 1 := by
  obtain ⟨g, hg, hgx, huniq⟩ := exists_isEss_leaf hG hinj hxy hdeg
  rw [nodeDegree_eq_ncard_edgesAt (essGraph_isTree hG), Set.ncard_eq_one]
  refine ⟨⟨g, hg⟩, Set.ext fun e => ⟨fun he => Subtype.ext (huniq e.1 ?_), ?_⟩⟩
  · rcases he with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro rfl
    rcases hgx with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- **A vertex of the tree other than a taxon has at least two arcs.** -/
theorem two_le_nodeDegree_essGraph [Finite F] (hG : Good H ℓ D) (v : EssV H ℓ D) (hnl : ∀ x, ℓ x ≠ v.1) :
    2 ≤ nodeDegree (essGraph H ℓ D hG) v := by
  obtain ⟨e, e', hne, he, he', hev, hev'⟩ := exists_two_isEss hG v.2 hnl
  rw [nodeDegree_eq_ncard_edgesAt (essGraph_isTree hG)]
  have hsub : ({⟨e, he⟩, ⟨e', he'⟩} : Set (EssE H ℓ D)) ⊆ edgesAt (essGraph H ℓ D hG) v := by
    rintro f (rfl | rfl)
    · rcases hev with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rcases hev' with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  refine le_trans (le_of_eq ?_) (Set.ncard_le_ncard hsub (Set.toFinite _))
  rw [Set.ncard_pair]
  exact fun h => hne (congrArg Subtype.val h)

/-! ### A tree rooted at a vertex: the arc towards the root, and the chains away from it -/

section Rooted

variable {V E : Type*} {T : DirectedMultigraph V E}

/-- The two sides of an arc of a tree are disjoint. -/
theorem sideAt_disjoint_ends (hT : T.IsTree) {e : E} {v x : V} (he : Ends T e v x) :
    Disjoint (sideAt T e v) (sideAt T e x) := by
  refine Set.disjoint_left.2 fun u hu hu' => ?_
  exact (Ends.not_mem_sideAt hT he) (hu.trans (T.walks_symm hu'))

/-- A walk from the far end of an arc, without it, avoids every arc at its near end. -/
theorem walks_avoid (hT : T.IsTree) {g g' : E} {x v u : V} (hg : Ends T g x v)
    (hg' : T.source g' = v ∨ T.target g' = v) (h : T.Walks {g}ᶜ x u) : T.Walks {g'}ᶜ x u := by
  have hv : v ∉ sideAt T g x := Ends.not_mem_sideAt hT hg
  induction h with
  | refl => exact .refl
  | @tail a b hab hstep ih =>
    obtain ⟨f, hf, hfl⟩ := hstep
    have hfg : f ≠ g' := by
      rintro rfl
      have hb : T.Walks {g}ᶜ x b := hab.tail ⟨f, hf, hfl⟩
      rcases hfl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hg' with h₃ | h₃
      · exact hv (by rw [← h₃, h₁]; exact hab)
      · exact hv (by rw [← h₃, h₂]; exact hb)
      · exact hv (by rw [← h₃, h₁]; exact hb)
      · exact hv (by rw [← h₃, h₂]; exact hab)
    exact ih.tail ⟨f, hfg, hfl⟩

variable (hT : T.IsTree) (r : V)
include hT

/-- **The arc at a vertex towards the root.** -/
theorem exists_toward {v : V} (hne : v ≠ r) : ∃ e x, Ends T e v x ∧ r ∈ sideAt T e x := by
  have key : ∀ b, T.Walks Set.univ v b → b = v ∨ ∃ e x, Ends T e v x ∧ b ∈ sideAt T e x := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      by_cases hbv : b = v
      · exact Or.inl hbv
      · obtain ⟨f, -, hf⟩ := hab
        exact Or.inr (exists_edge_step hT hf hbv ih)
  rcases key r (hT.1 v r) with h | h
  · exact absurd h.symm hne
  · exact h

/-- The arc at a vertex towards the root is unique. -/
theorem toward_unique {v : V} {e e' : E} {x x' : V} (he : Ends T e v x) (hr : r ∈ sideAt T e x)
    (he' : Ends T e' v x') (hr' : r ∈ sideAt T e' x') : e = e' := by
  by_contra hne
  exact Set.disjoint_left.1 (sideAt_disjoint hT he he' hne) hr hr'

/-- The arc at `v` towards the root. -/
def parArc {v : V} (hne : v ≠ r) : E := Classical.choose (exists_toward hT r hne)

/-- Its other end. -/
def parEnd {v : V} (hne : v ≠ r) : V := Classical.choose (Classical.choose_spec (exists_toward hT r hne))

/-- The arc towards the root has the root beyond it. -/
theorem parArc_spec {v : V} (hne : v ≠ r) :
    Ends T (parArc hT r hne) v (parEnd hT r hne) ∧ r ∈ sideAt T (parArc hT r hne) (parEnd hT r hne) :=
  Classical.choose_spec (Classical.choose_spec (exists_toward hT r hne))

/-- An arc at `v` with the root beyond it is the arc towards the root. -/
theorem parArc_eq {v : V} (hne : v ≠ r) {e : E} {x : V} (he : Ends T e v x) (hr : r ∈ sideAt T e x) :
    parArc hT r hne = e :=
  toward_unique hT r (parArc_spec hT r hne).1 (parArc_spec hT r hne).2 he hr

/-- The vertices beyond `v`, away from the root. -/
def awaySide (v : V) : Set V := if h : v ≠ r then sideAt T (parArc hT r h) v else Set.univ

/-- The side away from the root, at a vertex other than the root. -/
theorem awaySide_of_ne {v : V} (hne : v ≠ r) : awaySide hT r v = sideAt T (parArc hT r hne) v := by
  simp only [awaySide, dite_eq_left hne]

/-- At a vertex of degree two other than the root, the next vertex away from the root. -/
theorem exists_next [Finite E] {v : V} (hne : v ≠ r) (hd : nodeDegree T v = 2) :
    ∃ c n, c ≠ parArc hT r hne ∧ Ends T c v n ∧
      ∀ g, (T.source g = v ∨ T.target g = v) → g = parArc hT r hne ∨ g = c := by
  have hp := (parArc_spec hT r hne).1
  obtain ⟨c, hc, hcv, hall⟩ := exists_other_edge hT (by
    rcases hp with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h) hd
  rcases hcv with h | h
  · exact ⟨c, T.target c, hc, Or.inl ⟨h, rfl⟩, hall⟩
  · exact ⟨c, T.source c, hc, Or.inr ⟨rfl, h⟩, hall⟩

/-- The next vertex away from the root, at a vertex of degree two; the vertex itself elsewhere. -/
def nextV [Finite E] (v : V) : V :=
  if h : v ≠ r ∧ nodeDegree T v = 2 then Classical.choose (Classical.choose_spec (exists_next hT r h.1 h.2)) else v

/-- The next vertex away from the root is the other end of the arc at `v` other than the arc towards the root. -/
theorem nextV_spec [Finite E] {v : V} (hne : v ≠ r) (hd : nodeDegree T v = 2) :
    ∃ c, c ≠ parArc hT r hne ∧ Ends T c v (nextV hT r v) ∧
      ∀ g, (T.source g = v ∨ T.target g = v) → g = parArc hT r hne ∨ g = c := by
  have h : v ≠ r ∧ nodeDegree T v = 2 := ⟨hne, hd⟩
  have := Classical.choose_spec (Classical.choose_spec (exists_next hT r h.1 h.2))
  rw [nextV, dite_eq_left h]
  exact ⟨_, this⟩

/-- **Moving to the next vertex away from the root shrinks the side away from the root.** -/
theorem awaySide_nextV_lt [Finite V] [Finite E] {v : V} (hne : v ≠ r) (hd : nodeDegree T v = 2) :
    (awaySide hT r (nextV hT r v)).ncard < (awaySide hT r v).ncard := by
  obtain ⟨c, hcp, hc, -⟩ := nextV_spec hT r hne hd
  set n := nextV hT r v
  obtain ⟨hp, hrp⟩ := parArc_spec hT r hne
  set p := parArc hT r hne
  set x := parEnd hT r hne
  -- `n` is on the side of `p` at `v`, and `r` on the other
  have hnv : n ∈ sideAt T p v := Relation.ReflTransGen.single ⟨c, hcp, hc⟩
  have hnr : n ≠ r := by
    rintro hn
    exact Set.disjoint_left.1 (sideAt_disjoint_ends hT hp) hnv (hn ▸ hrp)
  -- `r` is on the side of `c` at `v`
  have hrc : r ∈ sideAt T c v := by
    have h₁ : T.Walks {c}ᶜ v x := Relation.ReflTransGen.single ⟨p, fun h => hcp h.symm, hp⟩
    have h₂ : T.Walks {c}ᶜ x r := walks_avoid hT (Ends.symm hp) (by
      rcases hc with ⟨h, -⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h) hrp
    exact h₁.trans h₂
  have hpar : parArc hT r hnr = c := parArc_eq hT r hnr (Ends.symm hc) hrc
  rw [awaySide_of_ne hT r hnr, awaySide_of_ne hT r hne, hpar]
  refine Set.ncard_lt_ncard ⟨fun u hu => ?_, fun hsub => ?_⟩ (Set.toFinite _)
  · have h₁ : T.Walks {p}ᶜ v n := hnv
    have h₂ : T.Walks {p}ᶜ n u := walks_avoid hT hc.symm (by
      rcases hp with ⟨h, -⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h) hu
    exact h₁.trans h₂
  · exact Ends.not_mem_sideAt hT (Ends.symm hc) (hsub (mem_sideAt_self p v))

omit hT in
/-- The root, of degree other than two, is no vertex of degree two. -/
theorem ne_root_of_two (hr : nodeDegree T r ≠ 2) {v : V} (hd : nodeDegree T v = 2) : v ≠ r := fun h => hr (h ▸ hd)

omit hT in
/-- **The vertex of degree other than two reached from `v` away from the root, through vertices of degree two.** -/
def phi0 [Finite V] [Finite E] (hT : T.IsTree) (r : V) (hr : nodeDegree T r ≠ 2) (v : V) : {w // nodeDegree T w ≠ 2} :=
  if h : nodeDegree T v ≠ 2 then ⟨v, h⟩ else phi0 hT r hr (nextV hT r v)
termination_by (awaySide hT r v).ncard
decreasing_by exact awaySide_nextV_lt hT r (ne_root_of_two r hr (not_not.1 h)) (not_not.1 h)

variable (hr : nodeDegree T r ≠ 2)

/-- `phi0` fixes the vertices of degree other than two. -/
theorem phi0_of_ne [Finite V] [Finite E] {v : V} (h : nodeDegree T v ≠ 2) : phi0 hT r hr v = ⟨v, h⟩ := by
  rw [phi0, dite_eq_left h]

/-- `phi0` is constant from a vertex of degree two to the next vertex away from the root. -/
theorem phi0_of_two [Finite V] [Finite E] {v : V} (h : nodeDegree T v = 2) : phi0 hT r hr v = phi0 hT r hr (nextV hT r v) := by
  rw [phi0, dite_eq_right (not_not.2 h)]

end Rooted


/-! ### Extending a map with connected fibers -/

/-- A chain of steps from a vertex with a property to one without it has a step from one to the other. -/
theorem exists_step_out {V : Type*} {R : V → V → Prop} {P : V → Prop} {a b : V} (h : Relation.ReflTransGen R a b)
    (ha : P a) (hb : ¬ P b) : ∃ x y, R x y ∧ P x ∧ ¬ P y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b c _ hbc ih =>
    by_cases hP : P b
    · exact ⟨b, c, hbc, hP, hb⟩
    · exact ih hP

/-- **A map onto `U` from a part of a connected graph, whose fibers are connected, extends to the whole graph with
connected fibers**: each vertex outside joins the fiber of a neighbour. -/
theorem exists_extend {V U : Type*} [Finite V] [Nonempty U] (G : SimpleGraph V) (hG : G.Preconnected)
    (S : Set V) (φ₀ : V → U) (base : U → V) (hbase : ∀ u, base u ∈ S ∧ φ₀ (base u) = u)
    (hfib : ∀ a ∈ S, Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S ∧ φ₀ x = φ₀ a ∧ φ₀ y = φ₀ a) a
      (base (φ₀ a))) :
    ∃ φ : V → U, (∀ a ∈ S, φ a = φ₀ a) ∧
      ∀ a, Relation.ReflTransGen (fun x y => G.Adj x y ∧ φ x = φ a ∧ φ y = φ a) a (base (φ a)) := by
  induction hn : Sᶜ.ncard generalizing S φ₀ with
  | zero =>
    have hS : ∀ a, a ∈ S := by
      intro a
      by_contra ha
      have : Sᶜ.Nonempty := ⟨a, ha⟩
      have := this.ncard_pos (Set.toFinite _)
      omega
    refine ⟨φ₀, fun _ _ => rfl, fun a => ?_⟩
    exact Relation.ReflTransGen.mono (fun x y h => ⟨h.1, h.2.2.2⟩) _ _ (hfib a (hS a))
  | succ n ih =>
    obtain ⟨w₀, hw₀⟩ : Sᶜ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨u₀⟩ := (inferInstance : Nonempty U)
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hG (base u₀) w₀)
    obtain ⟨s, w, hsw, hs, hw⟩ := exists_step_out (P := fun v => v ∈ S) hr (hbase u₀).1 hw₀
    let φ₁ := Function.update φ₀ w (φ₀ s)
    have hφ₁ : ∀ a ∈ S, φ₁ a = φ₀ a := fun a ha => Function.update_of_ne (fun h => hw (by rw [← h]; exact ha)) _ _
    have hφ₁w : φ₁ w = φ₀ s := Function.update_self _ _ _
    have hcard : (insert w S)ᶜ.ncard = n := by
      have : (insert w S)ᶜ = Sᶜ \ {w} := by
        ext v
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      rw [this, Set.ncard_sdiff_singleton_of_mem (show w ∈ Sᶜ from hw), hn]
      rfl
    -- the fibers of `φ₀` in `S` are fibers of `φ₁`
    have hlift : ∀ a ∈ S, Relation.ReflTransGen
        (fun x y => G.Adj x y ∧ x ∈ insert w S ∧ y ∈ insert w S ∧ φ₁ x = φ₁ a ∧ φ₁ y = φ₁ a) a (base (φ₁ a)) := by
      intro a ha
      rw [hφ₁ a ha]
      refine Relation.ReflTransGen.mono (fun x y h => ?_) _ _ (hfib a ha)
      obtain ⟨hxy, hx, hy, hxa, hya⟩ := h
      exact ⟨hxy, Or.inr hx, Or.inr hy, by rw [hφ₁ x hx]; exact hxa, by rw [hφ₁ y hy]; exact hya⟩
    obtain ⟨φ, hφ, hfib'⟩ := ih (insert w S) φ₁ (fun u => ⟨Or.inr (hbase u).1, by rw [hφ₁ _ (hbase u).1, (hbase u).2]⟩)
      (fun a ha => by
        rcases ha with rfl | ha
        · rw [hφ₁w]
          have h₁ := hlift s hs
          rw [hφ₁ s hs] at h₁
          refine Relation.ReflTransGen.head ⟨hsw.symm, Or.inl rfl, Or.inr hs, by rw [hφ₁w], by rw [hφ₁ s hs]⟩ ?_
          refine Relation.ReflTransGen.mono (fun x y h => ?_) _ _ h₁
          obtain ⟨hxy, hx, hy, hxa, hya⟩ := h
          exact ⟨hxy, hx, hy, hxa, hya⟩
        · exact hlift a ha) hcard
    exact ⟨φ, fun a ha => by rw [hφ a (Or.inr ha), hφ₁ a ha], hfib'⟩

/-- Fibers joined to a vertex of them inside them are connected. -/
theorem connected_induce_fiber {V U : Type*} (G : SimpleGraph V) (φ : V → U) (base : U → V)
    (hbase : ∀ u, φ (base u) = u)
    (hfib : ∀ a, Relation.ReflTransGen (fun x y => G.Adj x y ∧ φ x = φ a ∧ φ y = φ a) a (base (φ a))) (t : U) :
    (G.induce {v | φ v = t}).Connected := by
  have key : ∀ a (ha : φ a = t), (G.induce {v | φ v = t}).Reachable ⟨a, ha⟩ ⟨base t, hbase t⟩ := by
    intro a ha
    have h := hfib a
    rw [ha] at h
    have : ∀ b, Relation.ReflTransGen (fun x y => G.Adj x y ∧ φ x = t ∧ φ y = t) a b → ∀ hb : φ b = t,
        (G.induce {v | φ v = t}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro b hab
      induction hab with
      | refl => exact fun _ => .refl _
      | @tail b c _ hbc ih =>
        intro hc
        exact (ih hbc.2.1).trans (SimpleGraph.Adj.reachable (by simpa using hbc.1))
    refine this _ (Relation.ReflTransGen.mono (fun x y h => ?_) _ _ h) _
    obtain ⟨hxy, hx, hy⟩ := h
    exact ⟨hxy, ha ▸ hx, ha ▸ hy⟩
  have : Nonempty {v | φ v = t} := ⟨⟨base t, hbase t⟩⟩
  refine ⟨fun a b => (key a.1 a.2).trans (key b.1 b.2).symm⟩


/-! ### The tree, its vertices of degree two suppressed -/

variable (H ℓ D) in
/-- The hypotheses on the graph `H`, its taxa and the arcs `D` deleted: Definition 13's conditions, the taxa are distinct
vertices of degree one, and no vertex has degree more than three. -/
structure Setup : Prop where
  good : Good H ℓ D
  inj : Function.Injective ℓ
  leafDeg : ∀ x, nodeDegree H (ℓ x) = 1
  deg : ∀ w, nodeDegree H w ≤ 3

section Displayed

variable [Finite W] [Finite F] [Nontrivial X]

/-- The vertices of the tree of degree other than two. -/
abbrev TreeV (hS : Setup H ℓ D) := {v : EssV H ℓ D // nodeDegree (essGraph H ℓ D hS.good) v ≠ 2}

omit [Finite W] in
/-- A taxon is a leaf of the tree. -/
theorem nodeDegree_essGraph_leaf' (hS : Setup H ℓ D) (x : X) :
    nodeDegree (essGraph H ℓ D hS.good) ⟨ℓ x, ⟨x, .refl⟩⟩ = 1 := by
  obtain ⟨y, hy⟩ := exists_ne x
  exact nodeDegree_essGraph_leaf hS.good hS.inj hy.symm (hS.leafDeg x) _

/-- The vertex of a taxon in the tree. -/
def treeLeaf (hS : Setup H ℓ D) (x : X) : TreeV hS :=
  ⟨⟨ℓ x, ⟨x, .refl⟩⟩, by rw [nodeDegree_essGraph_leaf' hS x]; omega⟩

omit [Finite W] in
/-- The degree of a vertex of the tree: one at the taxa, two or three elsewhere. -/
theorem nodeDegree_essGraph_cases (hS : Setup H ℓ D) (v : EssV H ℓ D) :
    (nodeDegree (essGraph H ℓ D hS.good) v = 1 ∧ ∃ x, ℓ x = v.1) ∨
      ((nodeDegree (essGraph H ℓ D hS.good) v = 2 ∨ nodeDegree (essGraph H ℓ D hS.good) v = 3) ∧
        ∀ x, ℓ x ≠ v.1) := by
  have hle := (nodeDegree_essGraph_le hS.good v).trans (hS.deg v.1)
  by_cases h : ∃ x, ℓ x = v.1
  · obtain ⟨x, hx⟩ := h
    have : v = ⟨ℓ x, ⟨x, .refl⟩⟩ := Subtype.ext hx.symm
    subst this
    exact Or.inl ⟨nodeDegree_essGraph_leaf' hS x, x, rfl⟩
  · push Not at h
    have := two_le_nodeDegree_essGraph hS.good v h
    exact Or.inr ⟨by omega, h⟩

variable (H ℓ D) in
/-- **The tree displayed**: the tree of the essential arcs, its vertices of degree two suppressed. -/
def treeNet (hS : Setup H ℓ D) : UnrootedNetwork (TreeV hS) X where
  graph := suppressDegreeTwo (essGraph H ℓ D hS.good)
  leaf := treeLeaf hS

/-- The degree of a vertex of the tree displayed is its degree in the tree of the essential arcs. -/
theorem treeNet_degree (hS : Setup H ℓ D) [Fintype (TreeV hS)] (v : TreeV hS) :
    (treeNet H ℓ D hS).graph.degree v = nodeDegree (essGraph H ℓ D hS.good) v.1 := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact ncard_neighborSet_suppressDegreeTwo (essGraph_isTree hS.good) v

/-- **The tree displayed is an unrooted phylogenetic tree.** -/
theorem treeNet_isPhylogeneticTree (hS : Setup H ℓ D) [Fintype (TreeV hS)] :
    (treeNet H ℓ D hS).IsPhylogeneticTree := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have : Nonempty (TreeV hS) := ⟨treeLeaf hS x⟩
  refine ⟨⟨fun v => ?_, fun x y hxy => ?_, fun v => ?_⟩, isTree_suppressDegreeTwo (essGraph_isTree hS.good)⟩
  · rw [treeNet_degree]
    rcases nodeDegree_essGraph_cases hS v.1 with ⟨h, -⟩ | ⟨h | h, -⟩
    · exact Or.inr h
    · exact absurd h v.2
    · exact Or.inl h
  · exact hS.inj (congrArg (fun v : TreeV hS => v.1.1) hxy)
  · rw [treeNet_degree]
    constructor
    · intro h
      rcases nodeDegree_essGraph_cases hS v.1 with ⟨-, x, hx⟩ | ⟨h' | h', -⟩
      · exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
      · omega
      · omega
    · rintro ⟨x, rfl⟩
      exact nodeDegree_essGraph_leaf' hS x

/-- **A side of a kept arc, with taxa on both sides, is a side of a split of the tree displayed.** -/
theorem isSplitOfTree_treeNet [Fintype X] [DecidableEq X] (hS : Setup H ℓ D) {e : F} (heD : e ∉ D) {v o : W} (heo : Ends H e v o)
    {A : Finset X} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hAe : ∀ x, x ∈ A ↔ H.Walks (Dᶜ \ {e}) v (ℓ x)) :
    UnrootedNetwork.IsSplitOfTree (treeNet H ℓ D hS) A := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hAc
  rw [Finset.mem_compl] at hb
  have hva := (hAe a).1 ha
  have hvb : ¬ H.Walks (Dᶜ \ {e}) v (ℓ b) := fun h => hb ((hAe b).2 h)
  have hR : ∀ g ∈ Dᶜ, g ≠ e → ¬ H.Crosses g {w | H.Walks (Dᶜ \ {e}) v w} :=
    fun g hg hge => H.not_crosses_walk_component _ v ⟨hg, hge⟩
  have hob : H.Walks (Dᶜ \ {e}) (ℓ b) o :=
    walks_exit hR (Ends.symm heo) .refl (hS.good.conn b a) hvb hva
  have he : IsEss H ℓ D e := by
    refine ⟨heD, ?_, ?_⟩
    · rcases heo with ⟨h₁, -⟩ | ⟨h₁, -⟩
      · exact ⟨a, by rw [h₁]; exact hva⟩
      · exact ⟨b, by rw [h₁]; exact H.walks_symm hob⟩
    · rcases heo with ⟨-, h₂⟩ | ⟨-, h₂⟩
      · exact ⟨b, by rw [h₂]; exact H.walks_symm hob⟩
      · exact ⟨a, by rw [h₂]; exact hva⟩
  have hvo : ¬ H.Walks (Dᶜ \ {e}) v o := by
    have := IsEss.not_walks hS.good he
    rcases heo with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂] at this
      exact this
    · rw [h₁, h₂] at this
      exact fun h => this (H.walks_symm h)
  let S : Set (EssV H ℓ D) := {w | H.Walks (Dᶜ \ {e}) v w.1}
  have hside : IsSideOf (essGraph H ℓ D hS.good) ⟨e, he⟩ S := by
    intro f
    constructor
    · intro hc
      by_contra hfe
      have hfe' : f.1 ≠ e := fun h => hfe (Subtype.ext h)
      apply hR f.1 f.2.1 hfe'
      rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₁, h₂⟩
    · rintro rfl
      rcases heo with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine Or.inl ⟨?_, ?_⟩
        · change H.Walks (Dᶜ \ {e}) v (H.source e)
          rw [h₁]
          exact .refl
        · change ¬ H.Walks (Dᶜ \ {e}) v (H.target e)
          rw [h₂]
          exact hvo
      · refine Or.inr ⟨?_, ?_⟩
        · change H.Walks (Dᶜ \ {e}) v (H.target e)
          rw [h₂]
          exact .refl
        · change ¬ H.Walks (Dᶜ \ {e}) v (H.source e)
          rw [h₁]
          exact hvo
  have hpre : (fun x => (treeLeaf hS x).1) ⁻¹' S = (A : Set X) := by
    ext x
    exact (hAe x).symm
  have := (_root_.Allman2023.TreeSuppression.hasSide_iff (essGraph_isTree hS.good) (treeLeaf hS) (A : Set X)).2
    ⟨_, S, hside, hpre⟩
  obtain ⟨u, w, hadj, hA⟩ := this
  exact ⟨u, w, hadj, fun x => hA x⟩

/-! ### The tree displayed is contained in the network -/


omit [Finite W] [Finite F] [Nontrivial X] in
/-- A chain through vertices of degree two goes on through one more. -/
theorem chainLink_extend {a b c : W} (h : ChainLink H a b) (hb : nodeDegree H b = 2) (hbc : H.AdjOn Set.univ b c) :
    ChainLink H a c := by
  obtain ⟨x, hx, hxb⟩ := h
  exact ⟨b, hx.tail ⟨hxb, hb⟩, hbc⟩

omit [Finite W] [Finite F] [Nontrivial X] in
/-- An arc of the tree is an arc of `H`. -/
theorem essGraph_adjOn (hG : Good H ℓ D) {v n : EssV H ℓ D} (h : (essGraph H ℓ D hG).AdjOn Set.univ v n) :
    H.AdjOn Set.univ v.1 n.1 := by
  obtain ⟨e, -, he⟩ := h
  refine ⟨e.1, Set.mem_univ _, ?_⟩
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  · exact Or.inr ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩

omit [Finite W] in
/-- A vertex of the tree of degree other than two is one of `H`. -/
theorem nodeDegree_ne_two_of_treeV (hS : Setup H ℓ D) (t : TreeV hS) : nodeDegree H t.1.1 ≠ 2 := by
  rcases nodeDegree_essGraph_cases hS t.1 with ⟨-, x, hx⟩ | ⟨h | h, -⟩
  · rw [← hx, hS.leafDeg x]
    omega
  · exact absurd h t.2
  · have := nodeDegree_essGraph_le hS.good t.1
    omega

omit [Finite W] in
/-- A vertex of the tree of degree two in `H` has degree two in the tree. -/
theorem nodeDegree_essGraph_of_two (hS : Setup H ℓ D) {v : EssV H ℓ D} (h : nodeDegree H v.1 = 2) :
    nodeDegree (essGraph H ℓ D hS.good) v = 2 := by
  have hle := nodeDegree_essGraph_le hS.good v
  rcases nodeDegree_essGraph_cases hS v with ⟨-, x, hx⟩ | ⟨h' | h', -⟩
  · rw [← hx, hS.leafDeg x] at h
    omega
  · exact h'
  · omega

variable (H ℓ) in
/-- The network of `H`, its vertices of degree two suppressed, with the taxa at their vertices. -/
def suppressNet (hdeg : ∀ x, nodeDegree H (ℓ x) = 1) : UnrootedNetwork {w // nodeDegree H w ≠ 2} X :=
  ⟨suppressDegreeTwo H, fun x => ⟨ℓ x, by rw [hdeg x]; omega⟩⟩

/-- The root of the tree: the vertex of a taxon. -/
def rootV (hS : Setup H ℓ D) (x₀ : X) : EssV H ℓ D := (treeLeaf hS x₀).1

/-- The map of the vertices of the tree onto its vertices of degree other than two, away from the root. -/
def phiT (hS : Setup H ℓ D) (x₀ : X) : EssV H ℓ D → TreeV hS :=
  phi0 (essGraph_isTree hS.good) (rootV hS x₀) (treeLeaf hS x₀).2

/-- The map of the vertices of the network in the tree. -/
def phiS (hS : Setup H ℓ D) (x₀ : X) (g : {w // nodeDegree H w ≠ 2}) : TreeV hS :=
  if h : ∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) g.1 then phiT hS x₀ ⟨g.1, h⟩ else treeLeaf hS x₀

/-- A vertex of the tree of degree other than two, as a vertex of the network. -/
def baseV (hS : Setup H ℓ D) (t : TreeV hS) : {w // nodeDegree H w ≠ 2} :=
  ⟨t.1.1, nodeDegree_ne_two_of_treeV hS t⟩

/-- On the vertices of the tree, the map is `phiT`. -/
theorem phiS_of_mem (hS : Setup H ℓ D) (x₀ : X) {g : {w // nodeDegree H w ≠ 2}}
    (h : ∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) g.1) : phiS hS x₀ g = phiT hS x₀ ⟨g.1, h⟩ := by
  rw [phiS, dite_eq_left h]

/-- `phiT` fixes the vertices of the tree displayed. -/
theorem phiT_treeV (hS : Setup H ℓ D) (x₀ : X) (t : TreeV hS) : phiT hS x₀ t.1 = t :=
  phi0_of_ne _ _ _ t.2

/-- The map fixes the vertices of the tree displayed. -/
theorem phiS_baseV (hS : Setup H ℓ D) (x₀ : X) (t : TreeV hS) : phiS hS x₀ (baseV hS t) = t := by
  rw [phiS_of_mem hS x₀ t.1.2]
  exact phiT_treeV hS x₀ t

/-- **The fibers of the vertices of the tree are connected**: from a vertex, the next vertices away from the root lead,
through vertices of degree two of `H`, to a vertex of the network in the same fiber. -/
theorem fiber_walk (hS : Setup H ℓ D) (x₀ : X) (v : EssV H ℓ D) (hv : nodeDegree H v.1 ≠ 2) :
    Relation.ReflTransGen (fun a b => (suppressDegreeTwo H).Adj a b ∧
        (∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) a.1) ∧ (∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) b.1) ∧
        phiS hS x₀ a = phiT hS x₀ v ∧ phiS hS x₀ b = phiT hS x₀ v)
      (⟨v.1, hv⟩ : {w // nodeDegree H w ≠ 2}) (baseV hS (phiT hS x₀ v)) := by
  set hT := essGraph_isTree hS.good
  set r := rootV hS x₀
  have hr : nodeDegree (essGraph H ℓ D hS.good) r ≠ 2 := (treeLeaf hS x₀).2
  induction hn : (awaySide hT r v).ncard using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hd : nodeDegree (essGraph H ℓ D hS.good) v = 2
    · -- the next vertex of the network away from the root
      have hvr := ne_root_of_two r hr hd
      have key : ∀ m, ∀ v' : EssV H ℓ D, (awaySide hT r v').ncard = m → m < n →
          phiT hS x₀ v' = phiT hS x₀ v → ChainLink H v.1 v'.1 →
          ∃ v'' : EssV H ℓ D, nodeDegree H v''.1 ≠ 2 ∧ (awaySide hT r v'').ncard < n ∧
            phiT hS x₀ v'' = phiT hS x₀ v ∧ ChainLink H v.1 v''.1 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ihm =>
          intro v' hm hmn hφ hl
          by_cases hv' : nodeDegree H v'.1 = 2
          · have hd' := nodeDegree_essGraph_of_two hS hv'
            have hv'r := ne_root_of_two r hr hd'
            obtain ⟨c, -, hc, -⟩ := nextV_spec hT r hv'r hd'
            have hlt := awaySide_nextV_lt hT r hv'r hd'
            refine ihm _ (hm ▸ hlt) _ rfl (by omega) ?_ ?_
            · rw [← hφ]
              exact (phi0_of_two hT r hr hd').symm
            · exact chainLink_extend hl hv' (essGraph_adjOn hS.good (Ends.adjOn hc))
          · exact ⟨v', hv', hm ▸ hmn, hφ, hl⟩
      obtain ⟨c, -, hc, -⟩ := nextV_spec hT r hvr hd
      obtain ⟨v'', hv'', hlt, hφ, hl⟩ := key _ _ rfl (hn ▸ awaySide_nextV_lt hT r hvr hd)
        (phi0_of_two hT r hr hd).symm ⟨v.1, .refl, essGraph_adjOn hS.good (Ends.adjOn hc)⟩
      have hne : v ≠ v'' := by
        rintro rfl
        omega
      have hrest := ih _ hlt v'' hv'' rfl
      rw [hφ] at hrest
      refine Relation.ReflTransGen.head ⟨?_, v.2, v''.2, ?_, ?_⟩ hrest
      · refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hne (Subtype.ext ?_), Or.inl hl⟩
        exact congrArg (fun w : {w // nodeDegree H w ≠ 2} => w.1) h
      · exact phiS_of_mem hS x₀ v.2
      · rw [phiS_of_mem hS x₀ v''.2]
        exact hφ
    · have : baseV hS (phiT hS x₀ v) = ⟨v.1, hv⟩ := by
        unfold phiT
        rw [phi0_of_ne hT r hr hd]
        rfl
      rw [this]

/-- **An edge of the tree is the image of an edge of the network.** Along the chain of the tree from `t'` to `t`, the
vertices of the network go to `t'` or to `t`, and the last one going to `t'` is joined to the next one. -/
theorem lift_edge (hS : Setup H ℓ D) (x₀ : X) {t t' : TreeV hS} (hne : t ≠ t')
    (hl : ChainLink (essGraph H ℓ D hS.good) t.1 t'.1) :
    ∃ a b : {w // nodeDegree H w ≠ 2}, (∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) a.1) ∧
      (∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) b.1) ∧ (suppressDegreeTwo H).Adj a b ∧
      phiS hS x₀ a = t' ∧ phiS hS x₀ b = t := by
  set hT := essGraph_isTree hS.good
  set r := rootV hS x₀
  have hr : nodeDegree (essGraph H ℓ D hS.good) r ≠ 2 := (treeLeaf hS x₀).2
  obtain ⟨g, z, hgz, hch⟩ := exists_side_of_chainLink hne hl
  have hTz := Ends.isSideOf_sideAt hT hgz
  have hzT : z ∈ sideAt (essGraph H ℓ D hS.good) g z := mem_sideAt_self g z
  have ht'T := Ends.not_mem_sideAt hT hgz
  -- the vertices of the chain go to `t` or `t'`
  have C1 : ∀ n, ∀ b, (awaySide hT r b).ncard = n → ChainIn (essGraph H ℓ D hS.good)
      (sideAt (essGraph H ℓ D hS.good) g z) z b → phiT hS x₀ b = t ∨ phiT hS x₀ b = t' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b hbn hb
      have hbT := hb.mem_right hzT
      by_cases hd : nodeDegree (essGraph H ℓ D hS.good) b = 2
      · have hbr := ne_root_of_two r hr hd
        obtain ⟨c, -, hc, -⟩ := nextV_spec hT r hbr hd
        have hφ : phiT hS x₀ b = phiT hS x₀ (nextV hT r b) := phi0_of_two hT r hr hd
        rw [hφ]
        by_cases hnT : nextV hT r b ∈ sideAt (essGraph H ℓ D hS.good) g z
        · exact ih _ (hbn ▸ awaySide_nextV_lt hT r hbr hd) _ rfl (hb.tail ⟨Ends.adjOn hc, hd, hbT, hnT⟩)
        · have hcg : c = g := hTz.eq_of_ends hc hbT hnT
          subst hcg
          rcases ends_eq_or_eq hgz hc with ⟨-, h⟩ | ⟨h, -⟩
          · right
            rw [h]
            exact phiT_treeV hS x₀ t'
          · exact absurd (h ▸ hbT) ht'T
      · left
        have hbt : b = t.1 := eq_of_chainIn hT hTz hgz hzT ht'T hb hch hd t.2
        rw [hbt]
        exact phiT_treeV hS x₀ t
  -- the last vertex of the network going to `t'`
  let Found : Prop := ∃ a b : {w // nodeDegree H w ≠ 2}, (∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) a.1) ∧
      (∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) b.1) ∧ (suppressDegreeTwo H).Adj a b ∧
      phiS hS x₀ a = t' ∧ phiS hS x₀ b = t
  let Inv : EssV H ℓ D → Prop := fun b => Found ∨ ∃ a : EssV H ℓ D, nodeDegree H a.1 ≠ 2 ∧ phiT hS x₀ a = t' ∧
    (a = b ∨ (nodeDegree H b.1 = 2 ∧ ChainLink H a.1 b.1))
  have arrive : ∀ b b', Inv b → (essGraph H ℓ D hS.good).AdjOn Set.univ b b' →
      (phiT hS x₀ b' = t ∨ phiT hS x₀ b' = t') → Inv b' := by
    rintro b b' (hF | ⟨a, ha, hat, hab⟩) hbb' hφ
    · exact Or.inl hF
    · have hlink : ChainLink H a.1 b'.1 := by
        rcases hab with rfl | ⟨hb2, hl⟩
        · exact ⟨a.1, .refl, essGraph_adjOn hS.good hbb'⟩
        · exact chainLink_extend hl hb2 (essGraph_adjOn hS.good hbb')
      by_cases hb' : nodeDegree H b'.1 = 2
      · exact Or.inr ⟨a, ha, hat, Or.inr ⟨hb', hlink⟩⟩
      · rcases hφ with hφ | hφ
        · by_cases hab' : a = b'
          · subst hab'
            exact absurd (hφ.symm.trans hat) hne
          · refine Or.inl ⟨⟨a.1, ha⟩, ⟨b'.1, hb'⟩, a.2, b'.2, ?_, ?_, ?_⟩
            · refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hab' (Subtype.ext ?_), Or.inl hlink⟩
              exact congrArg (fun w : {w // nodeDegree H w ≠ 2} => w.1) h
            · rw [phiS_of_mem hS x₀ a.2]
              exact hat
            · rw [phiS_of_mem hS x₀ b'.2]
              exact hφ
        · exact Or.inr ⟨b', hb', hφ, Or.inl rfl⟩
  have hstart : Inv t'.1 := Or.inr ⟨t'.1, nodeDegree_ne_two_of_treeV hS t', phiT_treeV hS x₀ t', Or.inl rfl⟩
  have hz : Inv z := arrive _ _ hstart (Ends.adjOn (Ends.symm hgz)) (C1 _ z rfl .refl)
  have halong : ∀ b, ChainIn (essGraph H ℓ D hS.good) (sideAt (essGraph H ℓ D hS.good) g z) z b → Inv b := by
    intro b hb
    induction hb with
    | refl => exact hz
    | @tail b b' hb hstep ih => exact arrive _ _ ih hstep.1 (C1 _ b' rfl (hb.tail hstep))
  rcases halong _ hch with hF | ⟨a, ha, hat, rfl | ⟨h2, -⟩⟩
  · exact hF
  · exact absurd ((phiT_treeV hS x₀ t).symm.trans hat) hne
  · exact absurd h2 (nodeDegree_ne_two_of_treeV hS t)

/-- **The tree displayed is contained in the network of `H`.** -/
theorem isContained_treeNet [Fintype W] (hS : Setup H ℓ D) (hconn : H.IsConnected) :
    (suppressNet H ℓ hS.leafDeg).IsContained (treeNet H ℓ D hS) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have : Nonempty (TreeV hS) := ⟨treeLeaf hS x₀⟩
  let S : Set {w // nodeDegree H w ≠ 2} := {g | ∃ x, H.Walks {e | IsEss H ℓ D e} (ℓ x) g.1}
  have hbase : ∀ u, baseV hS u ∈ S ∧ phiS hS x₀ (baseV hS u) = u := fun u => ⟨u.1.2, phiS_baseV hS x₀ u⟩
  have hfib : ∀ a ∈ S, Relation.ReflTransGen (fun x y => (suppressDegreeTwo H).Adj x y ∧ x ∈ S ∧ y ∈ S ∧
      phiS hS x₀ x = phiS hS x₀ a ∧ phiS hS x₀ y = phiS hS x₀ a) a (baseV hS (phiS hS x₀ a)) := by
    intro a ha
    rw [phiS_of_mem hS x₀ ha]
    exact fiber_walk hS x₀ ⟨a.1, ha⟩ a.2
  obtain ⟨φ, hφ, hfib'⟩ := exists_extend (suppressDegreeTwo H) (preconnected_suppressDegreeTwo hconn) S
    (phiS hS x₀) (baseV hS) hbase hfib
  have hφbase : ∀ u, φ (baseV hS u) = u := fun u => by rw [hφ _ (hbase u).1, (hbase u).2]
  refine ⟨φ, fun t => ⟨_, hφbase t⟩, connected_induce_fiber _ φ (baseV hS) hφbase hfib', fun x => ?_,
    fun t t' htt' => ?_⟩
  · have hx : (suppressNet H ℓ hS.leafDeg).leaf x ∈ S := ⟨x, .refl⟩
    rw [hφ _ hx, phiS_of_mem hS x₀ hx]
    exact phiT_treeV hS x₀ (treeLeaf hS x)
  · obtain ⟨hne, hlink⟩ := (SimpleGraph.fromRel_adj _ _ _).1 htt'
    rcases hlink with hl | hl
    · obtain ⟨a, b, ha, hb, hab, hat, hbt⟩ := lift_edge hS x₀ hne hl
      exact ⟨b, a, hab.symm, by rw [hφ b hb, hbt], by rw [hφ a ha, hat]⟩
    · obtain ⟨a, b, ha, hb, hab, hat, hbt⟩ := lift_edge hS x₀ (Ne.symm hne) hl
      exact ⟨a, b, hab, by rw [hφ a ha, hat], by rw [hφ b hb, hbt]⟩

end Displayed

/-! ### Renaming the vertices of the tree -/

section Rename

variable {U U' X' : Type*}

/-- An isomorphism of graphs maps the graph with some edges deleted to the graph with their images deleted. -/
def isoDeleteEdges' {G : SimpleGraph U} {G' : SimpleGraph U'} (ι : G ≃g G') (R : Set (Sym2 U)) :
    G.deleteEdges R ≃g G'.deleteEdges (Sym2.map ι '' R) where
  toEquiv := ι.toEquiv
  map_rel_iff' := by
    intro a b
    have hinj : Function.Injective (Sym2.map ι) := Sym2.map.injective ι.injective
    rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj]
    change G'.Adj (ι a) (ι b) ∧ s(ι a, ι b) ∉ Sym2.map ι '' R ↔ G.Adj a b ∧ s(a, b) ∉ R
    rw [ι.map_adj_iff, ← Sym2.map_mk, hinj.mem_set_image]

/-- An isomorphism of graphs keeps the degrees. -/
theorem degree_iso [Fintype U] [Fintype U'] {G : SimpleGraph U} {G' : SimpleGraph U'} (ι : G ≃g G') (v : U) :
    G'.degree (ι v) = G.degree v := by
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet]
  have : G'.neighborSet (ι v) = ι '' G.neighborSet v := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro h
      exact ⟨ι.symm w, by rwa [← ι.map_adj_iff, ι.apply_symm_apply], ι.apply_symm_apply w⟩
    · rintro ⟨w, hw, rfl⟩
      exact ι.map_adj_iff.2 hw
  rw [this, Set.ncard_image_of_injective _ ι.injective]

variable [Fintype U] {n : ℕ}

/-- The tree with its vertices renamed by `e`. -/
def renameNet (T : UnrootedNetwork U X') (e : U ≃ Fin n) : UnrootedNetwork (Fin n) X' :=
  ⟨T.graph.map e.toEmbedding, fun x => e (T.leaf x)⟩

/-- The renaming, as an isomorphism of graphs. -/
def renameIso (T : UnrootedNetwork U X') (e : U ≃ Fin n) : T.graph ≃g (renameNet T e).graph :=
  SimpleGraph.Iso.map e T.graph

omit [Fintype U] in
/-- The renaming isomorphism is the renaming. -/
theorem renameIso_apply (T : UnrootedNetwork U X') (e : U ≃ Fin n) (a : U) : renameIso T e a = e a := rfl

omit [Fintype U] in
/-- The renamed vertices are adjacent when the vertices are. -/
theorem renameNet_adj (T : UnrootedNetwork U X') (e : U ≃ Fin n) (a b : U) :
    (renameNet T e).graph.Adj (e a) (e b) ↔ T.graph.Adj a b :=
  (renameIso T e).map_adj_iff

/-- Renaming the vertices keeps an unrooted phylogenetic tree. -/
theorem renameNet_isPhylogeneticTree {T : UnrootedNetwork U X'} (e : U ≃ Fin n) (hT : T.IsPhylogeneticTree) :
    (renameNet T e).IsPhylogeneticTree := by
  obtain ⟨⟨hdeg, hinj, hleaves⟩, htree⟩ := hT
  have hd : ∀ v, (renameNet T e).graph.degree (e v) = T.graph.degree v := fun v =>
    degree_iso (renameIso T e) v
  refine ⟨⟨fun v => ?_, fun x y hxy => hinj (e.injective hxy), fun v => ?_⟩,
    (renameIso T e).isTree_iff.1 htree⟩
  · rw [← e.apply_symm_apply v, hd]
    exact hdeg _
  · rw [← e.apply_symm_apply v, hd, hleaves]
    exact exists_congr fun x => ⟨fun h => by rw [← h]; rfl, fun h => e.injective h⟩

omit [Fintype U] in
/-- Renaming the vertices of a tree contained in a network keeps it contained. -/
theorem renameNet_isContained {W' : Type*} {M : UnrootedNetwork W' X'} {T : UnrootedNetwork U X'} (e : U ≃ Fin n)
    (h : M.IsContained T) : M.IsContained (renameNet T e) := by
  obtain ⟨φ, hsurj, hconn, hleaf, hadj⟩ := h
  refine ⟨fun v => e (φ v), e.surjective.comp hsurj, fun t => ?_, fun x => by simp [renameNet, hleaf],
    fun t t' htt' => ?_⟩
  · have : {v | e (φ v) = t} = {v | φ v = e.symm t} := by
      ext v
      simp [Equiv.eq_symm_apply]
    rw [this]
    exact hconn _
  · rw [← e.apply_symm_apply t, ← e.apply_symm_apply t', renameNet_adj] at htt'
    obtain ⟨u, v, huv, hu, hv⟩ := hadj _ _ htt'
    refine ⟨u, v, huv, ?_, ?_⟩
    · show e (φ u) = t
      rw [hu, e.apply_symm_apply]
    · show e (φ v) = t'
      rw [hv, e.apply_symm_apply]

omit [Fintype U] in
/-- Renaming the vertices keeps the sides of the splits of a tree. -/
theorem renameNet_isSplitOfTree [DecidableEq X'] {T : UnrootedNetwork U X'} (e : U ≃ Fin n) {A : Finset X'}
    (h : UnrootedNetwork.IsSplitOfTree T A) : UnrootedNetwork.IsSplitOfTree (renameNet T e) A := by
  obtain ⟨u, v, huv, hA⟩ := h
  have himg : Sym2.map (renameIso T e) '' {s(u, v)} = {s(e u, e v)} := by simp [renameIso_apply]
  refine ⟨e u, e v, (renameNet_adj T e u v).2 huv, fun x => (hA x).trans ?_⟩
  rw [← himg]
  exact ((isoDeleteEdges' (renameIso T e) {s(u, v)}).reachable_iff (u := u) (v := T.leaf x)).symm

end Rename

/-! ### The result -/

/-- **Each side of a split of a tree displayed on a semidirected network, by Definition 13 as printed, is a side of a
split of an unrooted phylogenetic tree contained in its network with the vertices of degree two suppressed**, when the
taxa are distinct vertices of degree one, no vertex has degree more than three, and the network is connected. The tree
is that of the arcs kept with taxa on both sides; its vertices go to themselves, the others of degree two in it to the
next vertex of degree other than two away from a taxon, and the vertices off it to a neighbour. -/
theorem exists_contained_of_isDisplayedTree [Fintype W] [Fintype F] [Fintype X] [DecidableEq X]
    (S : SemidirectedNetwork W F X) (hinj : Function.Injective S.leaf) (hleaf : ∀ x, nodeDegree S.graph (S.leaf x) = 1)
    (hdeg : ∀ w, nodeDegree S.graph w ≤ 3) (hconn : S.graph.IsConnected) {T : Finset (Finset X)}
    (hT : IsDisplayedTree S T) {A : Finset X} (hA : A ∈ T) :
    ∃ (n : ℕ) (T' : UnrootedNetwork (Fin n) X), T'.IsPhylogeneticTree ∧
      (suppressNet S.graph S.leaf hleaf).IsContained T' ∧ UnrootedNetwork.IsSplitOfTree T' A := by
  obtain ⟨D, -, hconnD, hbr, rfl⟩ := hT
  have hS : Setup S.graph S.leaf D := ⟨⟨hconnD, hbr⟩, hinj, hleaf, hdeg⟩
  simp only [minusTreeSides, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  obtain ⟨hAn, hAc, e, heD, hside⟩ := hA
  have : Nontrivial X := by
    obtain ⟨a, ha⟩ := hAn
    obtain ⟨b, hb⟩ := hAc
    exact ⟨a, b, fun h => (Finset.mem_compl.1 hb) (h ▸ ha)⟩
  have hsplit : UnrootedNetwork.IsSplitOfTree (treeNet S.graph S.leaf D hS) A := by
    rcases hside with h | h
    · exact isSplitOfTree_treeNet hS heD (Or.inr ⟨rfl, rfl⟩) hAn hAc h
    · exact isSplitOfTree_treeNet hS heD (Or.inl ⟨rfl, rfl⟩) hAn hAc h
  let eq := Fintype.equivFin (TreeV hS)
  exact ⟨_, renameNet (treeNet S.graph S.leaf D hS) eq,
    renameNet_isPhylogeneticTree eq (treeNet_isPhylogeneticTree hS),
    renameNet_isContained eq (isContained_treeNet hS hconn), renameNet_isSplitOfTree eq hsplit⟩

end Nanuq.CC
