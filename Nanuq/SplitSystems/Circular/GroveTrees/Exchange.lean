module

public import Nanuq.SplitSystems.GroveBridge

/-!
# Exchanging an edge of a tree of kept edges

The edges kept off a set `D` of edges of a multigraph form a spanning tree when they join every two vertices and each of
them is the only connection between its ends; the edges of a parent choice of `N⁺` do so in `N⁻`
(`GB.walks_rootChild`, `GB.not_walks_of_notMem`). This module exchanges a deleted edge `t` for a kept edge `g`.

* `GT.walks_target_or_of_not_walks`: the edge `g` of the tree separates two vertices not joined without it, and one of
  them is on the side of its target.
* `GT.exchange`: when `g` separates the ends of `t`, keeping `t` and deleting `g` leaves a spanning tree again.
* `GT.walks_iff_of_walks`: when `g` does not separate the ends of `t`, the tree obtained by exchanging `t` for an edge
  `k` that separates them has the same sides of `g`.
* `GT.not_walks_of_exchange`: so an edge `g` whose sides change in that exchange separates the ends of `t`.
* `GT.walks_target_iff_or`: then the target of `g` is joined without `g` to an end of `t`, and the side of `t` at that
  end, after exchanging `t` for `g`, is the side of `g` at its target.

Helper declarations of `Nanuq/SplitSystems/Circular/GroveTrees.lean`, in the namespace `Nanuq.GT`.
-/

@[expose] public noncomputable section

open Phylogenetics

namespace Nanuq.GT

variable {W F : Type*} {H : DirectedMultigraph W F} {D : Set F}

/-- A walk on `A` is a walk on `B` when the ends of each arc of `A` are joined on `B`. -/
theorem walks_of_forall {A B : Set F} (hstep : ∀ f ∈ A, H.Walks B (H.source f) (H.target f)) {u v : W}
    (h : H.Walks A u v) : H.Walks B u v := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨f, hf, hl⟩ := hab
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.trans (hstep f hf)
    · exact ih.trans (H.walks_symm (hstep f hf))

/-- An arc of `A` joins its ends on `A`. -/
theorem walks_single {A : Set F} {f : F} (hf : f ∈ A) : H.Walks A (H.source f) (H.target f) :=
  .single ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩

/-- When the kept edges join every two vertices, every vertex is joined to an end of a kept edge `g` without it. -/
theorem walks_source_or_target (hconn : ∀ u v, H.Walks Dᶜ u v) (g : F) (u : W) :
    H.Walks (Dᶜ \ {g}) u (H.source g) ∨ H.Walks (Dᶜ \ {g}) u (H.target g) := by
  rcases GB.walks_diff_or g (hconn u (H.source g)) with h | h | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

/-- **Two vertices not joined without a kept edge `g` are on its two sides**: one of them is joined to its target
without it. -/
theorem walks_target_or_of_not_walks (hconn : ∀ u v, H.Walks Dᶜ u v) (g : F) {a b : W}
    (hab : ¬ H.Walks (Dᶜ \ {g}) a b) :
    H.Walks (Dᶜ \ {g}) (H.target g) a ∨ H.Walks (Dᶜ \ {g}) (H.target g) b := by
  rcases walks_source_or_target hconn g a with ha | ha
  · rcases walks_source_or_target hconn g b with hb | hb
    · exact absurd (ha.trans (H.walks_symm hb)) hab
    · exact Or.inr (H.walks_symm hb)
  · exact Or.inl (H.walks_symm ha)

/-- Two vertices not joined on `A` without the arc `e` are joined to its two ends: a walk between them on `A`
reaches an end of `e` without `e`, from either side. -/
theorem walks_ends_of_walks {A : Set F} (e : F) {a b : W} (h : H.Walks A a b) (hab : ¬ H.Walks (A \ {e}) a b) :
    (H.Walks (A \ {e}) a (H.source e) ∧ H.Walks (A \ {e}) (H.target e) b) ∨
      (H.Walks (A \ {e}) a (H.target e) ∧ H.Walks (A \ {e}) (H.source e) b) := by
  rcases GB.walks_diff_or e h with h₁ | h₁ | h₁
  · exact absurd h₁ hab
  · rcases GB.walks_diff_or e (H.walks_symm h) with h₂ | h₂ | h₂
    · exact absurd (H.walks_symm h₂) hab
    · exact absurd (h₁.trans (H.walks_symm h₂)) hab
    · exact Or.inl ⟨h₁, H.walks_symm h₂⟩
  · rcases GB.walks_diff_or e (H.walks_symm h) with h₂ | h₂ | h₂
    · exact absurd (H.walks_symm h₂) hab
    · exact Or.inr ⟨h₁, H.walks_symm h₂⟩
    · exact absurd (h₁.trans (H.walks_symm h₂)) hab

/-- **Exchanging an edge of a spanning tree**: when the kept edges join every two vertices, each of them the only
connection between its ends, and the kept edge `g` separates the ends of the deleted edge `t`, keeping `t` and deleting
`g` keeps both properties. The ends of `g` are joined through `t`; an edge `e` kept by both joined to its ends otherwise
would join them through `t`, and so join the ends of `t` without `g`. -/
theorem exchange (hconn : ∀ u v, H.Walks Dᶜ u v)
    (hbr : ∀ e, e ∉ D → ¬ H.Walks (Dᶜ \ {e}) (H.source e) (H.target e)) {t g : F} (ht : t ∈ D) (hg : g ∉ D)
    (hsep : ¬ H.Walks (Dᶜ \ {g}) (H.source t) (H.target t)) :
    (∀ u v, H.Walks (insert g (D \ {t}))ᶜ u v) ∧
      ∀ e, e ∉ insert g (D \ {t}) → ¬ H.Walks ((insert g (D \ {t}))ᶜ \ {e}) (H.source e) (H.target e) := by
  have htg : t ≠ g := fun h => hg (h ▸ ht)
  have hmem : ∀ f, f ∈ (insert g (D \ {t}))ᶜ ↔ f ≠ g ∧ (f ∉ D ∨ f = t) := fun f => by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or, not_and,
      not_not]
    tauto
  have hsub : Dᶜ \ {g} ⊆ (insert g (D \ {t}))ᶜ := fun f hf => (hmem f).2 ⟨hf.2, Or.inl hf.1⟩
  have htm : t ∈ (insert g (D \ {t}))ᶜ := (hmem t).2 ⟨htg, Or.inr rfl⟩
  have hdel : (insert g (D \ {t}))ᶜ \ {t} = Dᶜ \ {g} := by
    ext f
    rw [Set.mem_sdiff, hmem, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hfg, hf | rfl⟩, hft⟩
      · exact ⟨hf, hfg⟩
      · exact absurd rfl hft
    · rintro ⟨hf, hfg⟩
      exact ⟨⟨hfg, Or.inl hf⟩, fun h => hf (h ▸ ht)⟩
  -- the ends of `g` are joined through `t`
  have hgg : H.Walks (insert g (D \ {t}))ᶜ (H.source g) (H.target g) := by
    have hT := walks_single (H := H) htm
    rcases walks_source_or_target hconn g (H.source t) with h₁ | h₁ <;>
      rcases walks_source_or_target hconn g (H.target t) with h₂ | h₂
    · exact absurd (h₁.trans (H.walks_symm h₂)) hsep
    · exact ((DirectedMultigraph.walks_mono hsub (H.walks_symm h₁)).trans hT).trans
        (DirectedMultigraph.walks_mono hsub h₂)
    · exact ((DirectedMultigraph.walks_mono hsub (H.walks_symm h₂)).trans (H.walks_symm hT)).trans
        (DirectedMultigraph.walks_mono hsub h₁)
    · exact absurd (h₁.trans (H.walks_symm h₂)) hsep
  refine ⟨fun u v => walks_of_forall (fun f hf => ?_) (hconn u v), fun e he hw => ?_⟩
  · by_cases hfg : f = g
    · subst hfg
      exact hgg
    · exact walks_single (hsub ⟨hf, hfg⟩)
  by_cases het : e = t
  · subst het
    rw [hdel] at hw
    exact hsep hw
  have heD : e ∉ D := fun h => he (Set.mem_insert_of_mem _ ⟨h, het⟩)
  have heg : e ≠ g := fun h => he (h ▸ Set.mem_insert _ _)
  have hsub' : ((insert g (D \ {t}))ᶜ \ {e}) \ {t} ⊆ Dᶜ \ {e} := by
    rintro f ⟨⟨hf, hfe⟩, hft⟩
    rcases ((hmem f).1 hf).2 with hf' | hf'
    · exact ⟨hf', hfe⟩
    · exact absurd hf' hft
  have hsub'' : ((insert g (D \ {t}))ᶜ \ {e}) \ {t} ⊆ Dᶜ \ {g} := by
    rintro f ⟨⟨hf, -⟩, hft⟩
    rw [← hdel]
    exact ⟨hf, hft⟩
  have hnot : ¬ H.Walks (((insert g (D \ {t}))ᶜ \ {e}) \ {t}) (H.source e) (H.target e) := fun h =>
    hbr e heD (DirectedMultigraph.walks_mono hsub' h)
  have he' : H.Walks (Dᶜ \ {g}) (H.source e) (H.target e) := walks_single ⟨heD, heg⟩
  rcases walks_ends_of_walks t hw hnot with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hsep (((DirectedMultigraph.walks_mono hsub'' (H.walks_symm h₁)).trans he').trans
      (DirectedMultigraph.walks_mono hsub'' (H.walks_symm h₂)))
  · exact hsep (H.walks_symm (((DirectedMultigraph.walks_mono hsub'' (H.walks_symm h₁)).trans he').trans
      (DirectedMultigraph.walks_mono hsub'' (H.walks_symm h₂))))

/-- **The sides of an edge `g` are those of the tree exchanged at a cycle not through `g`**: when the kept edge `k`
separates the ends of the deleted edge `t` and `g` does not, the walks without `g` on the edges kept off `D` and on
those kept after exchanging `t` for `k` join the same vertices. The ends of `k` are joined through `t` without `g`, and
the ends of `t` without `g` by hypothesis. -/
theorem walks_iff_of_walks {t k g : F} (ht : t ∈ D) (hk : k ∉ D) (hg : g ∉ D) (hgk : g ≠ k)
    (hkt : ¬ H.Walks (Dᶜ \ {k}) (H.source t) (H.target t)) (hW : H.Walks (Dᶜ \ {g}) (H.source t) (H.target t))
    (u w : W) : H.Walks (Dᶜ \ {g}) u w ↔ H.Walks ((insert k (D \ {t}))ᶜ \ {g}) u w := by
  have htk : t ≠ k := fun h => hk (h ▸ ht)
  have htg : t ≠ g := fun h => hg (h ▸ ht)
  have hmem : ∀ f, f ∈ (insert k (D \ {t}))ᶜ \ {g} ↔ f ≠ g ∧ f ≠ k ∧ (f ∉ D ∨ f = t) := fun f => by
    simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, not_and,
      not_not]
    tauto
  have hsub : (Dᶜ \ {g}) \ {k} ⊆ (insert k (D \ {t}))ᶜ \ {g} := fun f hf => (hmem f).2 ⟨hf.1.2, hf.2, Or.inl hf.1.1⟩
  have htm : t ∈ (insert k (D \ {t}))ᶜ \ {g} := (hmem t).2 ⟨htg, htk, Or.inr rfl⟩
  have hnot : ¬ H.Walks ((Dᶜ \ {g}) \ {k}) (H.source t) (H.target t) := fun h =>
    hkt (DirectedMultigraph.walks_mono (F := (Dᶜ \ {g}) \ {k}) (F' := Dᶜ \ {k})
      (fun f hf => ⟨hf.1.1, hf.2⟩) h)
  constructor
  · refine walks_of_forall fun f hf => ?_
    by_cases hfk : f = k
    · subst hfk
      have hT := walks_single (H := H) htm
      rcases walks_ends_of_walks f hW hnot with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ((DirectedMultigraph.walks_mono hsub (H.walks_symm h₁)).trans hT).trans
          (DirectedMultigraph.walks_mono hsub (H.walks_symm h₂))
      · exact H.walks_symm (((DirectedMultigraph.walks_mono hsub (H.walks_symm h₁)).trans hT).trans
          (DirectedMultigraph.walks_mono hsub (H.walks_symm h₂)))
    · exact walks_single (hsub ⟨hf, hfk⟩)
  · refine walks_of_forall fun f hf => ?_
    obtain ⟨hfg, -, hf' | rfl⟩ := (hmem f).1 hf
    · exact walks_single ⟨hf', hfg⟩
    · exact hW

/-- With `t ∈ D`, the edges kept after exchanging `t` for `g`, other than `t`, are the edges kept off `D` other than
`g`. -/
theorem compl_insert_sdiff {t g : F} (ht : t ∈ D) : (insert g (D \ {t}))ᶜ \ {t} = Dᶜ \ {g} := by
  ext f
  simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, not_and,
    not_not]
  constructor
  · rintro ⟨⟨hfg, hf⟩, hft⟩
    exact ⟨fun hD => hft (hf hD), hfg⟩
  · rintro ⟨hf, hfg⟩
    exact ⟨⟨hfg, fun hD => absurd hD hf⟩, fun hft => hf (hft ▸ ht)⟩

/-- **An edge `g` whose sides change in an exchange separates the ends of the edge put back.** When the kept edge `k`
separates the ends of the deleted edge `t` and the walks without `g` before and after exchanging `t` for `k` differ,
`g` separates the ends of `t`: else they would be the same (`walks_iff_of_walks`). -/
theorem not_walks_of_exchange {t k g : F} (ht : t ∈ D) (hk : k ∉ D) (hg : g ∉ D) (hgk : g ≠ k)
    (hkt : ¬ H.Walks ((insert k (D \ {t}))ᶜ \ {t}) (H.source t) (H.target t)) {u w : W}
    (hne : ¬ (H.Walks (Dᶜ \ {g}) u w ↔ H.Walks ((insert k (D \ {t}))ᶜ \ {g}) u w)) :
    ¬ H.Walks (Dᶜ \ {g}) (H.source t) (H.target t) := fun hW => by
  rw [compl_insert_sdiff ht] at hkt
  exact hne (walks_iff_of_walks ht hk hg hgk hkt hW u w)

/-- **The target of a kept edge `g` separating the ends of a deleted edge `t` is joined without `g` to one end of
`t`**, and so joined without `g` to the same vertices (`walks_target_or_of_not_walks`). -/
theorem walks_target_iff_or (hconn : ∀ u v, H.Walks Dᶜ u v) {t g : F}
    (hsep : ¬ H.Walks (Dᶜ \ {g}) (H.source t) (H.target t)) :
    (∀ w, H.Walks (Dᶜ \ {g}) (H.target g) w ↔ H.Walks (Dᶜ \ {g}) (H.source t) w) ∨
      ∀ w, H.Walks (Dᶜ \ {g}) (H.target g) w ↔ H.Walks (Dᶜ \ {g}) (H.target t) w := by
  rcases walks_target_or_of_not_walks hconn g hsep with h | h
  · exact Or.inl fun w => ⟨fun hw => (H.walks_symm h).trans hw, fun hw => h.trans hw⟩
  · exact Or.inr fun w => ⟨fun hw => (H.walks_symm h).trans hw, fun hw => h.trans hw⟩

end Nanuq.GT
