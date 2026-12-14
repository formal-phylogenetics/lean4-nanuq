module

public import Nanuq.SplitsGraphs.Contraction.MapFacts

/-!
# Removing one edge of each digon

After the contraction of a colour of a splits graph, two edges joining the same two vertices bound a digon. Removing
one edge of each such pair merges the digon into the face beyond the removed edge
(`CombinatorialMap.sameFace_delete_of_digon`), so the face that holds the outer face of the splits graph only gains the
other edge of a pair whose removed edge it held.

* `Nanuq.SGC.digon_deletions`: the face of the outer darts after all the removals. A property `Good` of the darts that
  depends only on the pair of classes joined, true on that face before, stays true on it after; and each outer dart
  keeps a dart on that face joining the same two classes.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Nanuq.SGC

open SimpleGraph

variable {V Q : Type*} [Finite V] {G : SimpleGraph V}

/-- **Removing one edge of each digon.** In a map on the darts of `G` whose darts are those of the edges `E₀`, with the
reversal of `G` and with vertices given by the classes `c`, remove the edges `Del`: each `e ∈ Del` has a dart `xd e`
bounding a digon with a dart `yd e` of an edge kept, joining the same two classes. The face of a dart `z₀` off these
digons gives a face of the result whose darts satisfy every property `Good` of the pair of classes joined that the face
of `z₀` satisfied, and which holds, for each dart on the face of `z₀`, a dart joining the same two classes. -/
theorem digon_deletions (M : CombinatorialMap G.Dart) (E₀ : Set (Sym2 V)) (c : V → Q)
    (hdarts : ∀ d, d ∈ M.darts ↔ d.edge ∈ E₀) (hrev : ∀ d, d.edge ∈ E₀ → M.rev d = d.symm)
    (hvert : ∀ x y : G.Dart, x.edge ∈ E₀ → y.edge ∈ E₀ → (M.SameVertex x y ↔ c x.fst = c y.fst))
    (Del : Finset (Sym2 V)) (hDel : ↑Del ⊆ E₀) (xd yd : Sym2 V → G.Dart)
    (hxd : ∀ e ∈ Del, (xd e).edge = e)
    (hyd : ∀ e ∈ Del, (yd e).edge ∈ E₀ ∧ (yd e).edge ∉ Del ∧ Sym2.map c (yd e).edge = Sym2.map c e)
    (hdig : ∀ e ∈ Del, ∀ w : G.Dart, w.edge ∈ E₀ → (M.SameFace (xd e) w ↔ w = xd e ∨ w = yd e))
    (Good : G.Dart → Prop) (hGood : ∀ d d' : G.Dart, Sym2.map c d.edge = Sym2.map c d'.edge → Good d → Good d')
    (z₀ : G.Dart) (hz₀ : z₀.edge ∈ E₀) (hz₀x : ∀ e ∈ Del, ¬ M.SameFace z₀ (xd e))
    (hz₀G : ∀ w : G.Dart, w.edge ∈ E₀ → M.SameFace z₀ w → Good w) :
    ∃ z₁ : G.Dart, z₁.edge ∈ E₀ ∧ z₁.edge ∉ Del ∧
      (∀ w : G.Dart, w.edge ∈ E₀ → w.edge ∉ Del → (M.delete {d | d.edge ∈ Del}).SameFace z₁ w → Good w) ∧
      ∀ z : G.Dart, z.edge ∈ E₀ → M.SameFace z₀ z → ∃ w : G.Dart, w.edge ∈ E₀ ∧ w.edge ∉ Del ∧
        (M.delete {d | d.edge ∈ Del}).SameFace z₁ w ∧ c w.fst = c z.fst ∧ c w.snd = c z.snd := by
  have : Finite G.Dart := finite_dart
  -- the maps along the way
  set N : Finset (Sym2 V) → CombinatorialMap G.Dart := fun F => M.delete {d | d.edge ∈ F} with hN
  have hkeep : ∀ (F : Finset (Sym2 V)) (d : G.Dart), d.edge ∈ E₀ →
      (d ∈ M.keep {d | d.edge ∈ F} ↔ d.edge ∉ F) := by
    intro F d hd
    simp only [CombinatorialMap.keep, Set.mem_ofPred_eq, hrev d hd, Dart.edge_symm, and_self]
  have hNd : ∀ F d, d ∈ (N F).darts ↔ d.edge ∈ E₀ ∧ d.edge ∉ F := by
    intro F d
    rw [hN, CombinatorialMap.darts_delete, Set.mem_inter_iff, hdarts]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hkeep F d h1).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hkeep F d h1).2 h2⟩
  have hNrev : ∀ F (d : G.Dart), d.edge ∈ E₀ → d.edge ∉ F → (N F).rev d = d.symm := by
    intro F d h1 h2
    show M.rev.firstReturn _ d = _
    rw [rev_firstReturn_of_mem ((hkeep F d h1).2 h2), hrev d h1]
  have hNv : ∀ F (x y : G.Dart), x.edge ∈ E₀ → x.edge ∉ F → y.edge ∈ E₀ → y.edge ∉ F →
      ((N F).SameVertex x y ↔ c x.fst = c y.fst) := by
    intro F x y h1 h2 h3 h4
    rw [hN, CombinatorialMap.sameVertex_delete_iff _ ((hkeep F x h1).2 h2) ((hkeep F y h3).2 h4), hvert x y h1 h3]
  have hNins : ∀ (F : Finset (Sym2 V)) e, ↑F ⊆ E₀ → e ∈ Del → N (insert e F) = (N F).delete {xd e} := by
    intro F e hF he
    rw [hN, CombinatorialMap.delete_delete]
    refine delete_congr ?_
    ext d
    by_cases hd : d.edge ∈ E₀
    · have hde : d.edge = e ↔ d = xd e ∨ d.symm = xd e := by
        have h0 := dart_edge_eq_iff d (xd e)
        rw [hxd e he] at h0
        rw [h0]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by rw [h, Dart.symm_symm])
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by rw [← h, Dart.symm_symm])
      simp only [CombinatorialMap.keep, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, hrev d hd,
        Dart.edge_symm, Finset.mem_insert, not_or, hde]
      tauto
    · have hfix : M.rev d = d := by
        by_contra h'
        exact hd ((hdarts d).1 h')
      have h1 : d.edge ∉ F := fun h' => hd (hF h')
      have h2 : d.edge ≠ e := fun h' => hd (h' ▸ hDel he)
      have h3 : d ≠ xd e := fun h' => hd (h' ▸ (hxd e he).symm ▸ hDel he)
      simp only [CombinatorialMap.keep, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, hfix,
        Finset.mem_insert, not_or]
      tauto
  -- the induction on the edges removed
  suffices key : ∀ F : Finset (Sym2 V), F ⊆ Del → ∃ z₁ : G.Dart, z₁.edge ∈ E₀ ∧ z₁.edge ∉ F ∧
      (∀ e ∈ Del, e ∉ F → ∀ w : G.Dart, w.edge ∈ E₀ → w.edge ∉ F →
        ((N F).SameFace (xd e) w ↔ w = xd e ∨ w = yd e)) ∧
      (∀ w : G.Dart, w.edge ∈ E₀ → w.edge ∉ F → (N F).SameFace z₁ w → Good w) ∧
      (∀ z : G.Dart, z.edge ∈ E₀ → M.SameFace z₀ z → ∃ w : G.Dart, w.edge ∈ E₀ ∧ w.edge ∉ F ∧
        (N F).SameFace z₁ w ∧ c w.fst = c z.fst ∧ c w.snd = c z.snd) ∧
      (∀ e ∈ Del, e ∉ F → ¬ (N F).SameFace z₁ (xd e)) by
    obtain ⟨z₁, h1, h2, -, h4, h5, -⟩ := key Del subset_rfl
    exact ⟨z₁, h1, h2, h4, h5⟩
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    have h0 : N ∅ = M := by
      have : {d : G.Dart | d.edge ∈ (∅ : Finset (Sym2 V))} = ∅ := by ext; simp
      show M.delete {d : G.Dart | d.edge ∈ (∅ : Finset (Sym2 V))} = M
      rw [this, delete_empty]
    rw [h0]
    refine ⟨z₀, hz₀, Finset.notMem_empty _, fun e he _ w hw _ => hdig e he w hw, fun w hw _ h' => hz₀G w hw h',
      fun z hz hz' => ⟨z, hz, Finset.notMem_empty _, hz', rfl, rfl⟩, fun e he _ => hz₀x e he⟩
  | @insert e F heF ih =>
    intro hsub
    have he : e ∈ Del := hsub (Finset.mem_insert_self e F)
    have hF : F ⊆ Del := fun a ha => hsub (Finset.mem_insert_of_mem ha)
    have hFE : ↑F ⊆ E₀ := fun a ha => hDel (hF ha)
    obtain ⟨z₁, hz₁E, hz₁F, ha, hb, hc, hd⟩ := ih hF
    set x := xd e with hx
    set y := yd e with hy
    have hxe : x.edge = e := hxd e he
    have hxE : x.edge ∈ E₀ := hxe ▸ hDel he
    obtain ⟨hyE, hyDel, hyc⟩ := hyd e he
    have hye : y.edge ≠ e := fun h' => hyDel (by rw [h']; exact he)
    have hyF : y.edge ∉ F := fun h' => hyDel (hF h')
    have hxsE : x.symm.edge ∈ E₀ := by rwa [Dart.edge_symm]
    have hxsF : x.symm.edge ∉ F := by rw [Dart.edge_symm, hxe]; exact heF
    set P := N F
    set P' := N (insert e F)
    have hP' : P' = P.delete {x} := hNins F e hFE he
    have hxN : x ∈ P.darts := (hNd F x).2 ⟨hxE, hxe ▸ heF⟩
    have hyN : y ∈ P.darts := (hNd F y).2 ⟨hyE, hyF⟩
    have hxy_ne : x ≠ y := fun h' => hye (h' ▸ hxe)
    have hdigP := ha e he heF
    have hfm : ∀ d ∈ P.darts, P.face d ∈ P.darts := by
      intro d hd'
      obtain ⟨h1, h2⟩ := (hNd F d).1 hd'
      show P.rot (P.rev d) ∈ P.darts
      rw [CombinatorialMap.rot_mem_darts_iff, hNrev F d h1 h2]
      exact (hNd F _).2 ⟨by rwa [Dart.edge_symm], by rwa [Dart.edge_symm]⟩
    have hxy : P.face x = y := by
      obtain ⟨h1, h2⟩ := (hNd F _).1 (hfm x hxN)
      rcases (hdigP _ h1 h2).1 (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)) with h' | h'
      · exact absurd ((((hdigP y hyE hyF).2 (Or.inr rfl))).eq_of_left h') hxy_ne
      · exact h'
    have hyx : P.face y = x := by
      obtain ⟨h1, h2⟩ := (hNd F _).1 (hfm y hyN)
      have hxy' : P.SameFace x y := (hdigP y hyE hyF).2 (Or.inr rfl)
      rcases (hdigP _ h1 h2).1 (Equiv.Perm.sameCycle_apply_right.2 hxy') with h' | h'
      · exact h'
      · exact absurd (hxy'.symm.eq_of_left h').symm hxy_ne
    have hyrev : y ≠ P.rev x := by
      rw [hNrev F x hxE (hxe ▸ heF)]
      intro h'
      apply hye
      rw [h', Dart.edge_symm, hxe]
    have hP'd : ∀ d, d ∈ P'.darts ↔ d.edge ∈ E₀ ∧ d.edge ∉ insert e F := hNd _
    have hkx : ∀ d ∈ P'.darts, d ∈ P.keep {x} := by
      intro d hd'
      rw [hP', CombinatorialMap.darts_delete] at hd'
      exact hd'.2
    have hform : ∀ z w, z ∈ P'.darts → w ∈ P'.darts → (P'.SameFace z w ↔ P.SameFace z w ∨
        ((z = y ∨ P.SameFace z x.symm) ∧ (w = y ∨ P.SameFace w x.symm))) := by
      intro z w hz hw
      have := CombinatorialMap.sameFace_delete_of_digon hxN hxy hyx hyrev (hkx z hz) (hkx w hw)
      rw [hNrev F x hxE (hxe ▸ heF)] at this
      rw [hP']
      exact this
    have hxF' : x ∉ P'.darts := fun h' => ((hP'd x).1 h').2 (hxe ▸ Finset.mem_insert_self e F)
    have hyP' : y ∈ P'.darts := (hP'd y).2 ⟨hyE, by
      rw [Finset.mem_insert, not_or]; exact ⟨hye, hyF⟩⟩
    have hsxy : P.SameFace x y := (hdigP y hyE hyF).2 (Or.inr rfl)
    have hz₁x : ¬ P.SameFace z₁ x := hd e he heF
    -- the new base dart
    obtain ⟨z₂, hz₂E, hz₂F, hK, hK1, hK2⟩ : ∃ z₂ : G.Dart, z₂.edge ∈ E₀ ∧ z₂.edge ∉ insert e F ∧
        (∀ w, w ∈ P'.darts → P'.SameFace z₂ w → P.SameFace z₁ w ∨ (P.SameFace z₁ x.symm ∧ w = y)) ∧
        (∀ w, w ∈ P'.darts → P.SameFace z₁ w → P'.SameFace z₂ w) ∧
        (P.SameFace z₁ x.symm → P'.SameFace z₂ y) := by
      by_cases hz : z₁.edge = e
      · have hz' : z₁ = x.symm := by
          rcases (dart_edge_eq_iff z₁ x).1 (hz.trans hxe.symm) with h' | h'
          · exact absurd (h' ▸ Equiv.Perm.SameCycle.refl _ _) hz₁x
          · exact h'
        refine ⟨y, hyE, (hP'd y).1 hyP' |>.2, fun w hw hzw => ?_, fun w hw hzw => ?_, fun _ => ?_⟩
        · rcases (hform y w hyP' hw).1 hzw with h' | ⟨-, h' | h'⟩
          · have := (ha e he heF w ((hP'd w).1 hw).1 (fun h'' => ((hP'd w).1 hw).2
              (Finset.mem_insert_of_mem h''))).1 (hsxy.trans h')
            rcases this with rfl | rfl
            · exact absurd hw hxF'
            · exact Or.inr ⟨hz' ▸ Equiv.Perm.SameCycle.refl _ _, rfl⟩
          · exact Or.inr ⟨hz' ▸ Equiv.Perm.SameCycle.refl _ _, h'⟩
          · exact Or.inl (hz' ▸ h'.symm)
        · exact (hform y w hyP' hw).2 (Or.inr ⟨Or.inl rfl, Or.inr (hz' ▸ hzw).symm⟩)
        · exact Equiv.Perm.SameCycle.refl _ _
      · have hz₁P' : z₁ ∈ P'.darts := (hP'd z₁).2 ⟨hz₁E, by rw [Finset.mem_insert, not_or]; exact ⟨hz, hz₁F⟩⟩
        refine ⟨z₁, hz₁E, (hP'd z₁).1 hz₁P' |>.2, fun w hw hzw => ?_, fun w hw hzw => ?_, fun h' => ?_⟩
        · rcases (hform z₁ w hz₁P' hw).1 hzw with h' | ⟨h1, h2⟩
          · exact Or.inl h'
          · have h1' : P.SameFace z₁ x.symm := by
              rcases h1 with rfl | h1
              · exact absurd hsxy.symm hz₁x
              · exact h1
            rcases h2 with h2 | h2
            · exact Or.inr ⟨h1', h2⟩
            · exact Or.inl (h1'.trans h2.symm)
        · exact (hform z₁ w hz₁P' hw).2 (Or.inl hzw)
        · exact (hform z₁ y hz₁P' hyP').2 (Or.inr ⟨Or.inr h', Or.inl rfl⟩)
    refine ⟨z₂, hz₂E, hz₂F, ?_, ?_, ?_, ?_⟩
    · -- the other digons stay
      intro e₂ he₂ he₂F w hw hwF
      have he₂F' : e₂ ∉ F := fun h' => he₂F (Finset.mem_insert_of_mem h')
      have hx₂ : (xd e₂).edge = e₂ := hxd e₂ he₂
      have hx₂P' : xd e₂ ∈ P'.darts := (hP'd _).2 ⟨by rw [hx₂]; exact hDel he₂, by rw [hx₂]; exact he₂F⟩
      have hwP' : w ∈ P'.darts := (hP'd w).2 ⟨hw, hwF⟩
      have hwF' : w.edge ∉ F := fun h' => hwF (Finset.mem_insert_of_mem h')
      rw [hform _ _ hx₂P' hwP']
      have hne1 : xd e₂ ≠ y := fun h' => hyDel (by
        have h3 : (yd e).edge = (xd e₂).edge := congrArg Dart.edge h'.symm
        rw [h3, hx₂]; exact he₂)
      have hne2 : ¬ P.SameFace (xd e₂) x.symm := by
        rw [ha e₂ he₂ he₂F' _ hxsE hxsF]
        rintro (h' | h')
        · apply he₂F
          rw [← hx₂, ← h', Dart.edge_symm, hxe]
          exact Finset.mem_insert_self e F
        · apply (hyd e₂ he₂).2.1
          rw [← h', Dart.edge_symm, hxe]
          exact he
      rw [ha e₂ he₂ he₂F' w hw hwF']
      constructor
      · rintro (h' | ⟨h' | h', -⟩)
        · exact h'
        · exact absurd h' hne1
        · exact absurd h' hne2
      · exact Or.inl
    · -- the property stays on the face
      intro w hw hwF hzw
      have hwP' : w ∈ P'.darts := (hP'd w).2 ⟨hw, hwF⟩
      rcases hK w hwP' hzw with h' | ⟨h1, rfl⟩
      · exact hb w hw (fun h'' => hwF (Finset.mem_insert_of_mem h'')) h'
      · refine hGood x.symm _ ?_ (hb x.symm hxsE hxsF h1)
        rw [Dart.edge_symm, hxe, hyc]
    · -- each outer dart keeps a dart joining the same classes
      intro z hz hz'
      obtain ⟨w, hwE, hwF, hzw, hw1, hw2⟩ := hc z hz hz'
      by_cases hwe : w.edge = e
      · have hw' : w = x.symm := by
          rcases (dart_edge_eq_iff w x).1 (hwe.trans hxe.symm) with h' | h'
          · exact absurd (h' ▸ hzw) hz₁x
          · exact h'
        subst hw'
        have hv : P.SameVertex x.symm y := by
          rw [← hxy]
          show P.rot.SameCycle x.symm (P.rot (P.rev x))
          rw [hNrev F x hxE (hxe ▸ heF)]
          exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
        have h1 : c y.fst = c x.symm.fst :=
          ((hNv F x.symm y hxsE hxsF hyE hyF).1 hv).symm
        have h2 : c y.snd = c x.symm.snd := by
          have h3 : Sym2.map c y.edge = Sym2.map c x.symm.edge := by rw [Dart.edge_symm, hxe, hyc]
          change s(c y.fst, c y.snd) = s(c x.symm.fst, c x.symm.snd) at h3
          rw [h1] at h3
          exact Sym2.congr_right.1 h3
        exact ⟨y, hyE, (hP'd y).1 hyP' |>.2, hK2 hzw, h1.trans hw1, h2.trans hw2⟩
      · have hwP' : w ∈ P'.darts := (hP'd w).2 ⟨hwE, by rw [Finset.mem_insert, not_or]; exact ⟨hwe, hwF⟩⟩
        exact ⟨w, hwE, (hP'd w).1 hwP' |>.2, hK1 w hwP' hzw, hw1, hw2⟩
    · -- the base dart stays off the other digons
      intro e₂ he₂ he₂F h'
      have he₂F' : e₂ ∉ F := fun h'' => he₂F (Finset.mem_insert_of_mem h'')
      have hx₂ : (xd e₂).edge = e₂ := hxd e₂ he₂
      have hx₂P' : xd e₂ ∈ P'.darts := (hP'd _).2 ⟨by rw [hx₂]; exact hDel he₂, by rw [hx₂]; exact he₂F⟩
      rcases hK _ hx₂P' h' with h'' | ⟨-, h''⟩
      · exact hd e₂ he₂ he₂F' h''
      · exact hyDel (by
          have h3 : (yd e).edge = (xd e₂).edge := congrArg Dart.edge h''.symm
          rw [h3, hx₂]; exact he₂)

end Nanuq.SGC
