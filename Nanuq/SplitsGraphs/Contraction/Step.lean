module

public import Nanuq.SplitsGraphs.Contraction.Square
public import Nanuq.SplitsGraphs.Contraction.Refines
public import Nanuq.SplitsGraphs.Contraction.Digon
public import Nanuq.SplitsGraphs.Contraction.Lift
public import Nanuq.Basic.Planar.Realization

/-!
# Contracting one split

The contraction of one split `s` of an outer-labelled planar splits graph (Huson, Rupp, Scornavacca 2010, Section 5.10)
is an outer-labelled planar splits graph on the other splits (`Nanuq.SGC.exists_contract_one`).

## The argument

The argument is the plan of `Nanuq.exists_contract`, on the combinatorial map of the drawing
(`SimpleGraph.PlaneDrawing.rotationSystem`). The colour class of `s` is a matching, so its classes are its edges and the
other vertices (`External.HusonRuppScornavacca2010.contractRel_iff`). Contracting its edges in the map keeps the faces,
without the contracted darts (`CombinatorialMap.setOf_sameFace_contract`), and identifies the ends of each contracted
edge (`Nanuq.SGC.sameVertex_contract_matching_iff`). Two edges then joining the same two classes form a square with two
edges of colour `s`, so they have one colour (`External.HusonRuppScornavacca2010.color_eq_of_square`) and bound a digon
(`Nanuq.SGC.exists_square_face`); one edge of each such pair is removed (`Nanuq.SGC.digon_deletions`). The result is the
map of a rotation system of the contracted graph of Huson, Rupp and Scornavacca
(`SimpleGraph.RotationSystem.exists_toMap_eq_comap`), planar, which is drawn with the face of the outer face of the
splits graph unbounded (`SimpleGraph.RotationSystem.exists_planeDrawing`). It is a splits graph on the other splits
(`External.HusonRuppScornavacca2010.isSplitNetwork_contractSplit`); its frontier edges come from frontier edges of the
same pair of classes, and the frontier edges of the splits graph give frontier edges. A labelled vertex has a dart on
the outer face whose edge is not contracted, unless the graph is a single edge of colour `s`
(`Nanuq.SGC.exists_sameFace_notMem`), so its class lies on the new frontier. Cycles lift (`Nanuq.SGC.inSameBlob_lift`).
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace Nanuq.SGC

open SimpleGraph External.HusonRuppScornavacca2010

/-- On the outer face (or any face) of the map of a rotation system, a dart of a contracted edge of a matching `P` is
followed, within two steps along the face, by a dart of an edge that is not contracted, at the same or the matched
vertex, unless the graph is a single contracted edge (every two vertices are equal or matched). -/
theorem exists_sameFace_notMem {V : Type*} [Finite V] {G : SimpleGraph V} (R : G.RotationSystem)
    (hc : G.Connected) (P : Sym2 V → Prop)
    (hm : ∀ u v w, G.Adj u v → G.Adj u w → P s(u, v) → P s(u, w) → v = w)
    (hns : ∃ u v, ¬ (u = v ∨ (G.Adj u v ∧ P s(u, v)))) (d : G.Dart) :
    ∃ z : G.Dart, ¬ P z.edge ∧ R.toMap.SameFace d z ∧ (z.fst = d.fst ∨ (G.Adj z.fst d.fst ∧ P s(z.fst, d.fst))) := by
  have : Finite G.Dart := finite_dart
  by_cases hd : P d.edge
  swap
  · exact ⟨d, hd, Equiv.Perm.SameCycle.refl _ _, Or.inl rfl⟩
  set d₁ := R.toMap.face d with hd₁
  have h1f : d₁.fst = d.snd := R.fst_face_toMap d
  have hs1 : R.toMap.SameFace d d₁ := Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have hdP : P s(d.snd, d.fst) := by rw [Sym2.eq_swap]; exact hd
  by_cases hd1 : P d₁.edge
  swap
  · exact ⟨d₁, hd1, hs1, Or.inr ⟨by rw [h1f]; exact d.adj.symm, by rw [h1f]; exact hdP⟩⟩
  have hd1' : d₁ = d.symm := by
    have h' : d₁.snd = d.fst := by
      refine hm d.snd _ _ (h1f ▸ d₁.adj) d.adj.symm ?_ hdP
      have : d₁.edge = s(d.snd, d₁.snd) := by rw [← h1f]; rfl
      rw [← this]; exact hd1
    exact Dart.toProd_injective (Prod.ext h1f h')
  have hrot1 : R.rot d.symm = d.symm := by
    have : R.rot d.symm = d₁ := rfl
    rw [this, hd1']
  set d₂ := R.toMap.face d₁ with hd₂
  have h2f : d₂.fst = d.fst := by rw [hd₂, R.fst_face_toMap, hd1']; rfl
  have hs2 : R.toMap.SameFace d d₂ := hs1.trans (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
  by_cases hd2 : P d₂.edge
  swap
  · exact ⟨d₂, hd2, hs2, Or.inl h2f⟩
  have hd2' : d₂ = d := by
    have h' : d₂.snd = d.snd := by
      refine hm d.fst _ _ (h2f ▸ d₂.adj) d.adj ?_ hd
      have : d₂.edge = s(d.fst, d₂.snd) := by rw [← h2f]; rfl
      rw [← this]; exact hd2
    exact Dart.toProd_injective (Prod.ext h2f h')
  have hrot0 : R.rot d = d := by
    have : d₂ = R.rot d := by rw [hd₂, RotationSystem.face_toMap_apply, hd1', Dart.symm_symm]
    rw [← this, hd2']
  -- the graph is the single edge of `d`
  have hnb : ∀ (x : G.Dart), R.rot x = x → ∀ w, G.Adj x.fst w → w = x.snd := by
    intro x hx w hw
    have hsc : R.rot.SameCycle x ⟨(x.fst, w), hw⟩ := (R.isCycleOn x.fst).2 rfl rfl
    have := hsc.eq_of_left hx
    rw [this]
  have key : ∀ {a b : V} (q : G.Walk a b), (a = d.fst ∨ a = d.snd) → b = d.fst ∨ b = d.snd := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (hnb d hrot0 b hab))
      · exact ih (Or.inl (hnb d.symm hrot1 b hab))
  have hall : ∀ v, v = d.fst ∨ v = d.snd := fun v => key (hc.preconnected d.fst v).some (Or.inl rfl)
  obtain ⟨u, v, huv⟩ := hns
  apply huv.elim
  rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨d.adj, hd⟩
  · exact Or.inr ⟨d.adj.symm, hdP⟩
  · exact Or.inl rfl

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [Finite W] {S : Set (Nanuq.Split X)}
  {G : SimpleGraph W} {σ : Sym2 W → Nanuq.Split X} {lab : X → W} {D : G.PlaneDrawing}

/-- **Contracting one split** `s` of an outer-labelled planar splits graph on `S` gives an outer-labelled planar splits
graph on `S ∖ {s}`, with the properties of `Nanuq.SGC.Refines`: the argument of the module docstring. -/
theorem exists_contract_one (h : Nanuq.IsOuterLabelledPlanarSplitsGraph S G σ lab D) {s : Nanuq.Split X}
    (hs : s ∈ S) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Nanuq.Split X) (lab' : X → Fin n)
      (D' : G'.PlaneDrawing) (π : W → Fin n) (ι : Sym2 (Fin n) → Sym2 W),
      Nanuq.IsOuterLabelledPlanarSplitsGraph (S \ {s}) G' σ' lab' D' ∧ Refines {s} G σ lab D G' σ' lab' D' π ι := by
  let _ : Fintype W := Fintype.ofFinite W
  set κ := Nanuq.splitToHRS ∘ σ with hκdef
  have hN := h.splitNetwork
  have hc := hN.connected
  have hb := hN.bipartite
  have hi : IsIsometricColoring G κ := hN.isometric
  have hκ : ∀ e e', κ e = κ e' ↔ σ e = σ e' := fun _ _ => Nanuq.splitToHRS.injective.eq_iff
  set sH := Nanuq.splitToHRS s with hsHdef
  have hsH : ∀ e, κ e = sH ↔ σ e = s := fun _ => Nanuq.splitToHRS.injective.eq_iff
  -- the classes of the contraction
  set cls : W → Quotient (contractSetoid G κ sH) := Quotient.mk (contractSetoid G κ sH) with hclsdef
  have hcls : ∀ u w, cls u = cls w ↔ u = w ∨ (G.Adj u w ∧ σ s(u, w) = s) := by
    intro u w
    rw [Quotient.eq]
    show contractRel G κ sH u w ↔ _
    rw [contractRel_iff hb hi, hsH]
  have hm : ∀ u v w, G.Adj u v → G.Adj u w → σ s(u, v) = s → σ s(u, w) = s → v = w := by
    intro u v w huv huw h1 h2
    by_contra hvw
    exact color_ne_of_adj_adj hb hi huv huw hvw ((hκ _ _).2 (h1.trans h2.symm))
  -- the contracted graph of Huson, Rupp and Scornavacca
  set GQ := (contractSplit G κ lab sH).1 with hGQdef
  set σQ : Sym2 (Quotient (contractSetoid G κ sH)) → Nanuq.Split X :=
    Nanuq.splitToHRS.symm ∘ (contractSplit G κ lab sH).2.1 with hσQdef
  set labQ := (contractSplit G κ lab sH).2.2 with hlabQdef
  have hNQ : IsSplitNetwork GQ (Nanuq.splitToHRS ∘ σQ) labQ (Nanuq.splitToHRS '' (S \ {s})) := by
    have h1 : Nanuq.splitToHRS ∘ σQ = (contractSplit G κ lab sH).2.1 := by
      funext e
      simp [σQ]
    have h2 : Nanuq.splitToHRS '' (S \ {s}) = Nanuq.splitToHRS '' S \ {sH} := by
      rw [Set.image_sdiff Nanuq.splitToHRS.injective, Set.image_singleton]
    rw [h1, h2]
    exact isSplitNetwork_contractSplit hN (Set.mem_image_of_mem _ hs)
  have hGQ : ∀ A B, GQ.Adj A B ↔ A ≠ B ∧ ∃ u v, G.Adj u v ∧ σ s(u, v) ≠ s ∧ cls u = A ∧ cls v = B := by
    intro A B
    show (SimpleGraph.fromRel _).Adj A B ↔ _
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, ⟨u, v, huv, hσ, rfl, rfl⟩ | ⟨u, v, huv, hσ, rfl, rfl⟩⟩
      · exact ⟨hne, u, v, huv, fun h' => hσ ((hsH _).2 h'), rfl, rfl⟩
      · refine ⟨hne, v, u, huv.symm, fun h' => hσ ((hsH _).2 (by rwa [Sym2.eq_swap])), rfl, rfl⟩
    · rintro ⟨hne, u, v, huv, hσ, rfl, rfl⟩
      exact ⟨hne, Or.inl ⟨u, v, huv, fun h' => hσ ((hsH _).1 h'), rfl, rfl⟩⟩
  have hadj : ∀ u v, G.Adj u v → σ s(u, v) ≠ s → GQ.Adj (cls u) (cls v) := by
    intro u v huv hσ
    refine (hGQ _ _).2 ⟨fun h' => ?_, u, v, huv, hσ, rfl, rfl⟩
    rcases (hcls u v).1 h' with h'' | ⟨-, h''⟩
    · exact huv.ne h''
    · exact hσ h''
  -- two edges joining the same two classes
  have hsq : ∀ u v u' v', G.Adj u v → G.Adj u' v' → σ s(u, v) ≠ s → σ s(u', v') ≠ s → cls u = cls u' →
      cls v = cls v' → (u = u' ∧ v = v') ∨
        (G.Adj u u' ∧ G.Adj v v' ∧ σ s(u, u') = s ∧ σ s(v, v') = s) := by
    intro u v u' v' huv huv' hσ hσ' h1 h2
    rcases (hcls u u').1 h1 with rfl | ⟨ha, hsa⟩ <;> rcases (hcls v v').1 h2 with rfl | ⟨hb', hsb⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd huv' (not_adj_of_adj_adj hb huv hb')
    · exact absurd huv' (not_adj_of_adj_adj hb ha.symm huv)
    · exact Or.inr ⟨ha, hb', hsa, hsb⟩
  have hpar : ∀ u v u' v', G.Adj u v → G.Adj u' v' → σ s(u, v) ≠ s → σ s(u', v') ≠ s → cls u = cls u' →
      cls v = cls v' → σ s(u, v) = σ s(u', v') := by
    intro u v u' v' huv huv' hσ hσ' h1 h2
    rcases hsq u v u' v' huv huv' hσ hσ' h1 h2 with ⟨rfl, rfl⟩ | ⟨ha, hb', hsa, hsb⟩
    · rfl
    · refine (hκ _ _).1 (color_eq_of_square hb hi huv ha hb' huv' ?_ ((hκ _ _).2 (hsa.trans hsb.symm)))
      rw [Ne, hκ, hsa]
      exact hσ
  set E₀ : Set (Sym2 W) := {e | e ∈ G.edgeSet ∧ σ e ≠ s} with hE₀
  have hpar' : ∀ e ∈ E₀, ∀ e' ∈ E₀, Sym2.map cls e = Sym2.map cls e' → σ e = σ e' := by
    intro e he e' he' hee
    induction e using Sym2.ind with
    | h u v =>
    induction e' using Sym2.ind with
    | h u' v' =>
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hee
    rcases hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpar u v u' v' he.1 he'.1 he.2 he'.2 h1 h2
    · rw [Sym2.eq_swap (a := u')]
      exact hpar u v v' u' he.1 (G.adj_symm he'.1) he.2 (by rw [Sym2.eq_swap]; exact he'.2) h1 h2
  have hσQ : ∀ u v, G.Adj u v → σ s(u, v) ≠ s → σQ s(cls u, cls v) = σ s(u, v) := by
    intro u v huv hσ
    have hex : ∃ v' w', G.Adj v' w' ∧ κ s(v', w') ≠ sH ∧ Sym2.map cls s(v', w') = s(cls u, cls v) :=
      ⟨u, v, huv, fun h' => hσ ((hsH _).1 h'), rfl⟩
    show Nanuq.splitToHRS.symm ((contractSplit G κ lab sH).2.1 s(cls u, cls v)) = _
    simp only [contractSplit]
    split_ifs with hh
    · obtain ⟨h1, h2, h3⟩ := hh.choose_spec.choose_spec
      show Nanuq.splitToHRS.symm (Nanuq.splitToHRS (σ _)) = _
      rw [Equiv.symm_apply_apply]
      exact hpar' _ ⟨h1, fun h' => h2 ((hsH _).2 h')⟩ _ ⟨huv, hσ⟩ h3
    · exact absurd hex hh
  -- an edge kept for each pair of classes, and an edge of the frontier when there is one
  have : Nonempty W := hc.nonempty
  obtain ⟨w₀⟩ := this
  have hrep₀ : ∀ ē : Sym2 (Quotient (contractSetoid G κ sH)), ∃ e : Sym2 W,
      (∃ e' ∈ E₀, Sym2.map cls e' = ē) → e ∈ E₀ ∧ Sym2.map cls e = ē := by
    intro ē
    by_cases hex : ∃ e' ∈ E₀, Sym2.map cls e' = ē
    · obtain ⟨e', he', hee⟩ := hex
      exact ⟨e', fun _ => ⟨he', hee⟩⟩
    · exact ⟨s(w₀, w₀), fun h' => absurd h' hex⟩
  choose rep hrep using hrep₀
  have hι₀ : ∀ ē : Sym2 (Quotient (contractSetoid G κ sH)), ∃ e : Sym2 W,
      (∃ e' ∈ E₀, Sym2.map cls e' = ē) → e ∈ E₀ ∧ Sym2.map cls e = ē ∧
        (e ∈ D.frontierEdges ∨ ¬ ∃ e' ∈ D.frontierEdges, σ e' ≠ s ∧ Sym2.map cls e' = ē) := by
    intro ē
    by_cases hf : ∃ e' ∈ D.frontierEdges, σ e' ≠ s ∧ Sym2.map cls e' = ē
    · obtain ⟨e', he', hσ', hee⟩ := hf
      exact ⟨e', fun _ => ⟨⟨he'.1, hσ'⟩, hee, Or.inl he'⟩⟩
    · exact ⟨rep ē, fun h' => ⟨(hrep ē h').1, (hrep ē h').2, Or.inr hf⟩⟩
  choose ιQ hιQ using hι₀
  have hGQe : ∀ ē ∈ GQ.edgeSet, ∃ e ∈ E₀, Sym2.map cls e = ē := by
    intro ē hē
    induction ē using Sym2.ind with
    | h A B =>
    obtain ⟨-, u, v, huv, hσ, rfl, rfl⟩ := (hGQ A B).1 hē
    exact ⟨s(u, v), ⟨huv, hσ⟩, rfl⟩
  have hιadj : ∀ A B, GQ.Adj A B → ∃ x y, G.Adj x y ∧ cls x = A ∧ cls y = B ∧ ιQ s(A, B) = s(x, y) ∧
      ¬ σ s(x, y) = s := by
    intro A B hAB
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := hιQ _ (hGQe s(A, B) hAB)
    revert h1 h2 h3
    induction ιQ s(A, B) using Sym2.ind with
    | h x y =>
      intro h1 h2 h3
      rw [Sym2.map_mk, Sym2.eq_iff] at h3
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨x, y, h1, h3, h4, rfl, h2⟩
      · exact ⟨y, x, G.adj_symm h1, h4, h3, Sym2.eq_swap, by rwa [Sym2.eq_swap]⟩
  have hιmap : ∀ e ∈ GQ.edgeSet, Sym2.map cls (ιQ e) = e := fun e he => (hιQ e (hGQe e he)).2.1
  have hclsc : ∀ u w, cls u = cls w → u = w ∨ (G.Adj u w ∧ σ s(u, w) = s) := fun u w h' => (hcls u w).1 h'
  -- the properties of the contraction, for a drawing of the contracted graph
  have hRef : ∀ DQ : GQ.PlaneDrawing,
      (∀ u v, G.Adj u v → σ s(u, v) ≠ s → s(u, v) ∈ D.frontierEdges → s(cls u, cls v) ∈ DQ.frontierEdges) →
      (∀ e ∈ DQ.frontierEdges, ιQ e ∈ D.frontierEdges) → Refines {s} G σ lab D GQ σQ labQ DQ cls ιQ := by
    intro DQ hfwd hback
    refine ⟨Quotient.mk_surjective, fun _ => rfl, fun u v huv hσ => (hcls u v).2 (Or.inr ⟨huv, hσ⟩),
      fun u v huv hσ => ⟨hadj u v huv hσ, hσQ u v huv hσ⟩, fun u v huv hσ => hfwd u v huv hσ, ?_, hback,
      fun e _ f _ hef => inSameBlob_lift (Con := fun e => σ e = s) hιadj hclsc hιmap hef⟩
    intro e he
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := hιQ e (hGQe e he)
    refine ⟨h1, ?_, h3⟩
    revert h1 h2 h3
    induction ιQ e using Sym2.ind with
    | h x y =>
      intro h1 h2 h3
      rw [← h3, Sym2.map_mk, hσQ x y h1 h2]
  -- the final step: the contracted graph moved to the vertices `Fin n`
  have hfin : ∀ DQ : GQ.PlaneDrawing, (∀ x, labQ x ∈ DQ.frontierVerts) →
      (∀ u v, G.Adj u v → σ s(u, v) ≠ s → s(u, v) ∈ D.frontierEdges → s(cls u, cls v) ∈ DQ.frontierEdges) →
      (∀ e ∈ DQ.frontierEdges, ιQ e ∈ D.frontierEdges) →
      ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (σ' : Sym2 (Fin n) → Nanuq.Split X) (lab' : X → Fin n)
        (D' : G'.PlaneDrawing) (π : W → Fin n) (ι : Sym2 (Fin n) → Sym2 W),
        Nanuq.IsOuterLabelledPlanarSplitsGraph (S \ {s}) G' σ' lab' D' ∧
          Refines {s} G σ lab D G' σ' lab' D' π ι := by
    intro DQ hlab hfwd hback
    have hout : Nanuq.IsOuterLabelledPlanarSplitsGraph (S \ {s}) GQ σQ labQ DQ := ⟨hNQ, hlab⟩
    obtain ⟨n, G', σ', lab', D', π, ι, hout', href'⟩ := exists_fin hout
    exact ⟨n, G', σ', lab', D', π ∘ cls, ιQ ∘ ι, hout', (hRef DQ hfwd hback).trans href' (by simp)⟩
  rcases subsingleton_or_nontrivial (Quotient (contractSetoid G κ sH)) with hQ | hQ
  · -- the contraction is a single vertex
    obtain ⟨DQ, hDQ⟩ := exists_planeDrawing_of_subsingleton GQ
    refine hfin DQ (fun x => hDQ _) (fun u v huv hσ _ => absurd (Subsingleton.elim _ _) (hadj u v huv hσ).ne)
      fun e he => ?_
    have he' := he.1
    induction e using Sym2.ind with
    | h A B => exact absurd (Subsingleton.elim A B) (GQ.mem_edgeSet.1 he').ne
  -- the contraction has two vertices at least
  obtain ⟨A₀, B₀, hAB₀⟩ := exists_pair_ne (Quotient (contractSetoid G κ sH))
  obtain ⟨u₀, rfl⟩ := Quotient.mk_surjective A₀
  obtain ⟨v₀, rfl⟩ := Quotient.mk_surjective B₀
  have hWn : Nontrivial W := ⟨⟨u₀, v₀, fun h' => hAB₀ (by rw [h'])⟩⟩
  have hns : ∃ u v, ¬ (u = v ∨ (G.Adj u v ∧ σ s(u, v) = s)) := ⟨u₀, v₀, fun h' => hAB₀ ((hcls u₀ v₀).2 h')⟩
  -- the map of the drawing
  set R := D.rotationSystem with hRdef
  set M := R.toMap with hMdef
  have hM : M.IsPlanar := D.isPlanar_rotationSystem
  obtain ⟨dO, hdO, hfrE, hfrV⟩ := D.exists_dartFace_eq_outerFace hc
  have : Finite G.Dart := finite_dart
  have hface : ∀ d d' : G.Dart, M.SameFace d d' ↔ D.dartFace d = D.dartFace d' := fun d d' =>
    (D.dartFace_eq_dartFace_iff hc d d').symm
  -- contracting the colour `s`
  set FS : Finset (Sym2 W) := (Set.toFinite {e | e ∈ G.edgeSet ∧ σ e = s}).toFinset with hFS
  have hFSm : ∀ e, e ∈ FS ↔ e ∈ G.edgeSet ∧ σ e = s := fun e => Set.Finite.mem_toFinset _
  have hdE : ∀ d : G.Dart, d.edge ∈ E₀ ↔ d.edge ∉ FS := fun d => by
    rw [hFSm]
    simp [E₀, d.edge_mem]
  set M₁ := M.contract {d | d.edge ∈ FS} with hM₁def
  have hkeepM : ∀ d : G.Dart, d.edge ∈ E₀ → d ∈ M.keep {d | d.edge ∈ FS} := fun d hd => by
    simp only [M, CombinatorialMap.keep, Set.mem_ofPred_eq, RotationSystem.rev_toMap, Dart.edge_symm, and_self]
    exact (hdE d).1 hd
  have hM₁d : ∀ d, d ∈ M₁.darts ↔ d.edge ∈ E₀ := by
    intro d
    rw [CombinatorialMap.darts_contract, RotationSystem.darts_toMap, Set.univ_inter, hdE]
    simp [M, CombinatorialMap.keep]
  have hM₁rev : ∀ d : G.Dart, d.edge ∈ E₀ → M₁.rev d = d.symm := fun d hd => by
    show M.rev.firstReturn _ d = _
    rw [rev_firstReturn_of_mem (hkeepM d hd)]
    rfl
  have hFSmatch : ∀ e ∈ FS, ∀ e' ∈ FS, ∀ v, v ∈ e → v ∈ e' → e = e' := by
    intro e he e' he' v hv hv'
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hv
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hv'
    obtain ⟨h1, h2⟩ := (hFSm _).1 he
    obtain ⟨h3, h4⟩ := (hFSm _).1 he'
    rw [hm v a b h1 h3 h2 h4]
  have hM₁v : ∀ x y : G.Dart, x.edge ∈ E₀ → y.edge ∈ E₀ → (M₁.SameVertex x y ↔ cls x.fst = cls y.fst) := by
    intro x y hx hy
    rw [sameVertex_contract_matching_iff R FS (fun e he => ((hFSm e).1 he).1) hFSmatch ((hdE x).1 hx)
      ((hdE y).1 hy), hcls, hFSm, mem_edgeSet]
  have hM₁f : ∀ x y : G.Dart, x.edge ∈ E₀ → y.edge ∈ E₀ → (M₁.SameFace x y ↔ M.SameFace x y) := fun x y hx hy =>
    CombinatorialMap.sameFace_contract_iff _ (hkeepM x hx) (hkeepM y hy)
  -- the edges removed: those of a pair of classes other than the one kept
  set Del : Finset (Sym2 W) := (Set.toFinite {e | e ∈ E₀ ∧ rep (Sym2.map cls e) ≠ e}).toFinset with hDel
  have hDelm : ∀ e, e ∈ Del ↔ e ∈ E₀ ∧ rep (Sym2.map cls e) ≠ e := fun e => Set.Finite.mem_toFinset _
  have hrepE : ∀ e ∈ E₀, rep (Sym2.map cls e) ∈ E₀ ∧ Sym2.map cls (rep (Sym2.map cls e)) = Sym2.map cls e :=
    fun e he => hrep _ ⟨e, he, rfl⟩
  have hrepnD : ∀ e ∈ E₀, rep (Sym2.map cls e) ∉ Del := by
    intro e he hD
    obtain ⟨-, hne⟩ := (hDelm _).1 hD
    rw [(hrepE e he).2] at hne
    exact hne rfl
  have hDelE : ↑Del ⊆ E₀ := fun e he => ((hDelm e).1 he).1
  -- the digon of each edge removed
  have hdig₀ : ∀ e, ∃ x y : G.Dart, e ∈ Del → x.edge = e ∧ y.edge = rep (Sym2.map cls e) ∧
      D.dartFace y = D.dartFace x ∧ D.dartFace x ≠ D.outerFace ∧
      ∀ z : G.Dart, z.edge ∈ E₀ → D.dartFace z = D.dartFace x → z = x ∨ z = y := by
    intro e
    by_cases he : e ∈ Del
    swap
    · exact ⟨dO, dO, fun h' => absurd h' he⟩
    obtain ⟨heE, hne⟩ := (hDelm e).1 he
    obtain ⟨he'E, hee⟩ := hrepE e heE
    suffices key : ∀ e' : Sym2 W, e' ∈ E₀ → Sym2.map cls e' = Sym2.map cls e → e' ≠ e →
        ∃ x y : G.Dart, x.edge = e ∧ y.edge = e' ∧ D.dartFace y = D.dartFace x ∧ D.dartFace x ≠ D.outerFace ∧
          ∀ z : G.Dart, z.edge ∈ E₀ → D.dartFace z = D.dartFace x → z = x ∨ z = y by
      obtain ⟨x, y, h1, h2, h3⟩ := key _ he'E hee hne
      exact ⟨x, y, fun _ => ⟨h1, h2, h3⟩⟩
    intro e' he'E hee hne'
    have hsquare : ∀ u v u' v', e = s(u, v) → e' = s(u', v') → cls u' = cls u → cls v' = cls v →
        ∃ x y : G.Dart, x.edge = e ∧ y.edge = e' ∧ D.dartFace y = D.dartFace x ∧ D.dartFace x ≠ D.outerFace ∧
          ∀ z : G.Dart, z.edge ∈ E₀ → D.dartFace z = D.dartFace x → z = x ∨ z = y := by
      intro u v u' v' hu hu' h1 h2
      subst hu hu'
      rcases hsq u v u' v' heE.1 he'E.1 heE.2 he'E.2 h1.symm h2.symm with ⟨rfl, rfl⟩ | ⟨ha, hb', hsa, hsb⟩
      · exact absurd rfl hne'
      obtain ⟨x, y, hx, hy, hyx, hxO, hz⟩ := exists_square_face h heE.1 ha hb' he'E.1 (hsa.trans hsb.symm)
        (by rw [hsa]; exact heE.2)
      refine ⟨x, y, hx, hy, hyx, hxO, fun z hzE hzx => ?_⟩
      rcases hz z hzx with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd (h' ▸ hsa) hzE.2
      · exact absurd (h' ▸ hsb) hzE.2
    induction e using Sym2.ind with
    | h u v =>
    induction e' using Sym2.ind with
    | h u' v' =>
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hee
    rcases hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsquare u v u' v' rfl rfl h1 h2
    · exact hsquare u v v' u' rfl Sym2.eq_swap h2 h1
  choose xd yd hxyd using hdig₀
  have hxd : ∀ e ∈ Del, (xd e).edge = e := fun e he => (hxyd e he).1
  have hyd : ∀ e ∈ Del, (yd e).edge ∈ E₀ ∧ (yd e).edge ∉ Del ∧ Sym2.map cls (yd e).edge = Sym2.map cls e := by
    intro e he
    rw [(hxyd e he).2.1]
    have heE := ((hDelm e).1 he).1
    exact ⟨(hrepE e heE).1, hrepnD e heE, (hrepE e heE).2⟩
  have hdig : ∀ e ∈ Del, ∀ w : G.Dart, w.edge ∈ E₀ → (M₁.SameFace (xd e) w ↔ w = xd e ∨ w = yd e) := by
    intro e he w hw
    obtain ⟨h1, -, h3, -, h5⟩ := hxyd e he
    have hxE : (xd e).edge ∈ E₀ := by rw [h1]; exact hDelE he
    rw [hM₁f _ _ hxE hw, hface]
    constructor
    · intro h'
      exact h5 w hw h'.symm
    · rintro (h' | h')
      · rw [h']
      · rw [h', h3]
  -- a base dart on the outer face, of an edge not contracted
  have hK2 := exists_sameFace_notMem R hc (fun e => σ e = s) hm hns
  obtain ⟨z₀, hz₀E, hz₀O, -⟩ := hK2 dO
  have hz₀E' : z₀.edge ∈ E₀ := ⟨z₀.edge_mem, hz₀E⟩
  have hz₀x : ∀ e ∈ Del, ¬ M₁.SameFace z₀ (xd e) := by
    intro e he h'
    have hxE : (xd e).edge ∈ E₀ := by rw [(hxyd e he).1]; exact hDelE he
    rw [hM₁f _ _ hz₀E' hxE, hface] at h'
    rw [hface] at hz₀O
    exact (hxyd e he).2.2.2.1 (h'.symm.trans (hz₀O.symm.trans hdO))
  have hz₀G : ∀ w : G.Dart, w.edge ∈ E₀ → M₁.SameFace z₀ w →
      ∃ e ∈ D.frontierEdges, σ e ≠ s ∧ Sym2.map cls e = Sym2.map cls w.edge := by
    intro w hw h'
    rw [hM₁f _ _ hz₀E' hw] at h'
    exact ⟨w.edge, (hfrE w.edge).2 ⟨w, rfl, hz₀O.trans h'⟩, hw.2, rfl⟩
  obtain ⟨z₁, hz₁E, hz₁D, hgood, hkeepO⟩ := digon_deletions M₁ E₀ cls hM₁d hM₁rev hM₁v Del hDelE xd yd hxd hyd hdig
    (fun d => ∃ e ∈ D.frontierEdges, σ e ≠ s ∧ Sym2.map cls e = Sym2.map cls d.edge)
    (fun d d' hdd ⟨e, he, hσ, hee⟩ => ⟨e, he, hσ, hee.trans hdd⟩) z₀ hz₀E' hz₀x hz₀G
  -- the map after the removals
  set N := M₁.delete {d | d.edge ∈ Del} with hNdef
  have hkeep₁ : ∀ d : G.Dart, d.edge ∈ E₀ → (d ∈ M₁.keep {d | d.edge ∈ Del} ↔ d.edge ∉ Del) := by
    intro d hd
    simp only [CombinatorialMap.keep, Set.mem_ofPred_eq, hM₁rev d hd, Dart.edge_symm, and_self]
  have hNd : ∀ d, d ∈ N.darts ↔ d.edge ∈ E₀ ∧ d.edge ∉ Del := by
    intro d
    rw [CombinatorialMap.darts_delete, Set.mem_inter_iff, hM₁d]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hkeep₁ d h1).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hkeep₁ d h1).2 h2⟩
  have hNrev : ∀ d ∈ N.darts, N.rev d = d.symm := by
    intro d hd
    obtain ⟨h1, h2⟩ := (hNd d).1 hd
    show M₁.rev.firstReturn _ d = _
    rw [rev_firstReturn_of_mem ((hkeep₁ d h1).2 h2), hM₁rev d h1]
  have hNv : ∀ x ∈ N.darts, ∀ y ∈ N.darts, (N.SameVertex x y ↔ cls x.fst = cls y.fst) := by
    intro x hx y hy
    obtain ⟨h1, h2⟩ := (hNd x).1 hx
    obtain ⟨h3, h4⟩ := (hNd y).1 hy
    rw [CombinatorialMap.sameVertex_delete_iff _ ((hkeep₁ x h1).2 h2) ((hkeep₁ y h3).2 h4), hM₁v x y h1 h3]
  have hsurv : ∀ z : G.Dart, z ∈ N.darts ↔ z.edge ∈ E₀ ∧ rep (Sym2.map cls z.edge) = z.edge := by
    intro z
    rw [hNd, hDelm]
    tauto
  have hclsne : ∀ z : G.Dart, z.edge ∈ E₀ → cls z.fst ≠ cls z.snd := by
    intro z hz h'
    rcases (hcls _ _).1 h' with h'' | ⟨-, h''⟩
    · exact z.adj.ne h''
    · exact hz.2 h''
  -- the darts of the contracted graph
  have hfex : ∀ d' : GQ.Dart, ∃ z : G.Dart, z ∈ N.darts ∧ cls z.fst = d'.fst ∧ cls z.snd = d'.snd := by
    intro d'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hrep _ (hGQe d'.edge d'.edge_mem)
    have h4 : rep (Sym2.map cls (rep d'.edge)) = rep d'.edge := by rw [h3]
    generalize rep d'.edge = r at h1 h2 h3 h4
    induction r using Sym2.ind with
    | h p q =>
      change s(cls p, cls q) = s(d'.fst, d'.snd) at h3
      rcases Sym2.eq_iff.1 h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exact ⟨⟨(p, q), h1⟩, (hsurv _).2 ⟨⟨h1, h2⟩, h4⟩, h5, h6⟩
      · refine ⟨⟨(q, p), G.adj_symm h1⟩, (hsurv _).2 ⟨⟨G.adj_symm h1, ?_⟩, ?_⟩, h6, h5⟩
        · show σ s(q, p) ≠ s
          rwa [Sym2.eq_swap]
        · show rep (Sym2.map cls s(q, p)) = s(q, p)
          rwa [Sym2.eq_swap]
  choose f hf using hfex
  have hfuniq : ∀ z₁ z₂ : G.Dart, z₁ ∈ N.darts → z₂ ∈ N.darts → cls z₁.fst = cls z₂.fst → cls z₁.snd = cls z₂.snd →
      z₁ = z₂ := by
    intro a b ha hb h1 h2
    have hm' : Sym2.map cls a.edge = Sym2.map cls b.edge := by
      change s(cls a.fst, cls a.snd) = s(cls b.fst, cls b.snd)
      rw [h1, h2]
    have hab : a.edge = b.edge := by
      rw [← ((hsurv a).1 ha).2, ← ((hsurv b).1 hb).2, hm']
    rcases (dart_edge_eq_iff a b).1 hab with h' | h'
    · exact h'
    · subst h'
      exact absurd h2 (hclsne b ((hsurv b).1 hb).1)
  have hf_inj : Function.Injective f := by
    intro d₁ d₂ h'
    have h1 := (hf d₁).2.1
    have h2 := (hf d₁).2.2
    rw [h'] at h1 h2
    exact Dart.toProd_injective (Prod.ext (h1.symm.trans (hf d₂).2.1) (h2.symm.trans (hf d₂).2.2))
  have hf_range : Set.range f = N.darts := by
    ext z
    constructor
    · rintro ⟨d', rfl⟩
      exact (hf d').1
    · intro hz
      have hzE := ((hsurv z).1 hz).1
      refine ⟨⟨(cls z.fst, cls z.snd), hadj z.fst z.snd z.adj hzE.2⟩, ?_⟩
      exact hfuniq _ _ (hf _).1 hz (hf _).2.1 (hf _).2.2
  have hf_rev : ∀ d', f d'.symm = N.rev (f d') := by
    intro d'
    rw [hNrev _ (hf d').1]
    have hs' : (f d').symm ∈ N.darts := by
      rw [hsurv, Dart.edge_symm]
      exact (hsurv _).1 (hf d').1
    exact hfuniq _ _ (hf _).1 hs' ((hf _).2.1.trans (hf d').2.2.symm) ((hf _).2.2.trans (hf d').2.1.symm)
  have hf_vert : ∀ d₁ d₂, d₁.fst = d₂.fst ↔ N.SameVertex (f d₁) (f d₂) := by
    intro d₁ d₂
    rw [hNv _ (hf d₁).1 _ (hf d₂).1, (hf d₁).2.1, (hf d₂).2.1]
  obtain ⟨R', hR'⟩ := RotationSystem.exists_toMap_eq_comap N f hf_inj hf_range hf_rev hf_vert
  have hR'p : R'.IsPlanar := by
    show R'.toMap.IsPlanar
    rw [hR', CombinatorialMap.isPlanar_comap_iff]
    exact CombinatorialMap.isPlanar_delete (CombinatorialMap.isPlanar_contract hM _) _
  -- the drawing of the contracted graph
  have hz₁N : z₁ ∈ N.darts := (hNd z₁).2 ⟨hz₁E, hz₁D⟩
  obtain ⟨d₀', hd₀'⟩ : z₁ ∈ Set.range f := hf_range ▸ hz₁N
  have hconnQ : GQ.Connected := hNQ.connected
  obtain ⟨DQ, hrot, hout⟩ := R'.exists_planeDrawing hconnQ hR'p d₀'
  have hRS : DQ.rotationSystem = R' := rotationSystem_ext hrot
  obtain ⟨d₁, hd₁, hfrQE, hfrQV⟩ := DQ.exists_dartFace_eq_outerFace hconnQ
  have hfaceQ : ∀ d : GQ.Dart, DQ.rotationSystem.toMap.SameFace d₁ d ↔ N.SameFace z₁ (f d) := by
    intro d
    have h01 : DQ.rotationSystem.toMap.SameFace d₁ d₀' :=
      (DQ.dartFace_eq_dartFace_iff hconnQ d₁ d₀').1 (hd₁.trans hout.symm)
    have key : DQ.rotationSystem.toMap.SameFace d₀' d ↔ N.SameFace (f d₀') (f d) := by
      rw [hRS, hR', CombinatorialMap.sameFace_comap_iff]
    rw [← hd₀']
    constructor
    · intro h'
      exact key.1 (h01.symm.trans h')
    · intro h'
      exact h01.trans (key.2 h')
  have hrange : ∀ w : G.Dart, w.edge ∈ E₀ → w.edge ∉ Del → ∃ dw : GQ.Dart, f dw = w := by
    intro w h1 h2
    have : w ∈ Set.range f := hf_range ▸ (hNd w).2 ⟨h1, h2⟩
    exact this
  refine hfin DQ ?_ ?_ ?_
  · -- the labelled vertices
    intro x
    rw [hfrQV]
    obtain ⟨d, hd, hdO'⟩ := (hfrV (lab x)).1 (h.outerLabelled x)
    obtain ⟨z, hzE, hzO, hzc⟩ := hK2 d
    have hzE' : z.edge ∈ E₀ := ⟨z.edge_mem, hzE⟩
    have hzz : M₁.SameFace z₀ z := (hM₁f _ _ hz₀E' hzE').2 (hz₀O.symm.trans (hdO'.trans hzO))
    obtain ⟨w, hwE, hwD, hzw, hw1, -⟩ := hkeepO z hzE' hzz
    obtain ⟨dw, rfl⟩ := hrange w hwE hwD
    refine ⟨dw, ?_, (hfaceQ dw).2 hzw⟩
    rw [← (hf dw).2.1, hw1]
    show cls z.fst = cls (lab x)
    rw [← hd]
    exact (hcls _ _).2 hzc
  · -- the frontier edges of the splits graph give frontier edges
    intro u v huv hσ hfr
    obtain ⟨d, hd, hdO'⟩ := (hfrE s(u, v)).1 hfr
    have hdE : d.edge ∈ E₀ := hd ▸ ⟨huv, hσ⟩
    obtain ⟨w, hwE, hwD, hzw, hw1, hw2⟩ := hkeepO d hdE ((hM₁f _ _ hz₀E' hdE).2 (hz₀O.symm.trans hdO'))
    obtain ⟨dw, rfl⟩ := hrange w hwE hwD
    rw [hfrQE]
    refine ⟨dw, ?_, (hfaceQ dw).2 hzw⟩
    have h3 : Sym2.map cls d.edge = Sym2.map cls s(u, v) := by rw [hd]
    change s(dw.fst, dw.snd) = s(cls u, cls v)
    rw [← (hf dw).2.1, ← (hf dw).2.2, hw1, hw2]
    exact h3
  · -- the new frontier edges come from frontier edges
    intro e he
    obtain ⟨d, rfl, hd⟩ := (hfrQE e).1 he
    obtain ⟨h1, h2⟩ := (hNd _).1 (hf d).1
    obtain ⟨e', he', hσ', hee⟩ := hgood (f d) h1 h2 ((hfaceQ d).1 hd)
    have hcl : Sym2.map cls (f d).edge = d.edge := by
      change s(cls (f d).fst, cls (f d).snd) = s(d.fst, d.snd)
      rw [(hf d).2.1, (hf d).2.2]
    rcases (hιQ d.edge (hGQe _ d.edge_mem)).2.2 with h' | h'
    · exact h'
    · exact absurd ⟨e', he', hσ', hee.trans hcl⟩ h'

end Nanuq.SGC
