module

public import Nanuq.SplitsGraphs.PlaneSplitsGraph
public import Nanuq.External.DressHuson2004.Correctness

/-!
# Lemma 28: the frontier and the blobs of the output

Properties (1)-(3) of Lemma 28 for every drawing of the output of the Circular Network Algorithm, read off the
invariant of its induction (`External.DressHuson2004.CNA.inv_run`), which is the paper's argument (lines 1354-1375):
the star has the properties; a split incompatible with earlier ones "makes the frontier grow by 2 edges colored by `s`,
and ensures that any splits incompatible with `s` previously coloring only one frontier edge in `G_i`, now color two
frontier edges in `G_{i+1}`" (`External.DressHuson2004.CNA.outer_step`); "Then any two edges colored by the same split
lie in the same blob, as do frontier edges coloring incompatible splits" (`External.DressHuson2004.CNA.blob_step`,
`External.DressHuson2004.CNA.blob_pair_step`); a split compatible with all others is "a single new edge", a bridge,
"not in a blob".

The frontier edges are the edges with a dart on the outer face of the map
(`External.DressHuson2004.CNA.MapReading.frontierEdges_eq`); on it a split compatible with all others has the two
darts of one edge (`External.DressHuson2004.CNA.Inv.outer_compatible`), a bridge
(`External.DressHuson2004.CNA.MapReading.isBridge`), so on no cycle (`SimpleGraph.isBridge_iff_forall_cycle_notMem`);
any other split has two darts of two edges (`External.DressHuson2004.CNA.Inv.outer_incompatible`). Blobs of the map
are blobs of the graph (`External.DressHuson2004.CNA.MapReading.exists_isCycle`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq.L28

open External.HusonRuppScornavacca2010 (IsSplitNetwork)
open External.DressHuson2004 (IsTrivialSplit IsCircularFor IsProcessingOrder IsDrawing run)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Two edges in one blob of the map read as a graph are in one blob of the graph. -/
theorem inSameBlob_of_dartBlob {M : CombinatorialMap ℕ} {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem}
    {f : G.Dart → ℕ} (h : External.DressHuson2004.CNA.MapReading M G R f) {d d' : G.Dart}
    (hb : External.DressHuson2004.CNA.DartBlob M (f d) (f d')) : InSameBlob G d.edge d'.edge := by
  -- a cycle of the map through the darts of two edges is a cycle of the graph through these edges
  have hstep : ∀ {k k' : ℕ}, External.DressHuson2004.CNA.OnDartCycle M k k' → ∀ d d' : G.Dart, f d = k →
      f d' = k' → OnCommonCycle G d.edge d'.edge := by
    rintro k k' ⟨w, hw, hk, hk'⟩ d d' rfl rfl
    obtain ⟨u, c, hc, hcw⟩ := h.exists_isCycle hw
    have hmem : ∀ d : G.Dart, (f d ∈ w ∨ M.rev (f d) ∈ w) → d.edge ∈ c.edges := by
      intro d hd
      rw [← hcw, ← h.rev] at hd
      rcases hd with hd | hd
      · obtain ⟨d₁, hd₁, he⟩ := List.mem_map.1 hd
        rw [h.injective he] at hd₁
        exact SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd₁
      · obtain ⟨d₁, hd₁, he⟩ := List.mem_map.1 hd
        rw [h.injective he] at hd₁
        rw [← d.edge_symm]
        exact SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd₁
    exact ⟨u, c, hc, hmem d hk, hmem d' hk'⟩
  -- the darts on a cycle of the map are images of darts of the graph
  have hdart : ∀ {k k' : ℕ}, External.DressHuson2004.CNA.OnDartCycle M k k' → ∃ d, f d = k := by
    rintro k k' ⟨w, hw, hk, -⟩
    rcases hk with hk | hk
    · exact h.exists_eq (hw.2.1 k hk)
    · obtain ⟨d, hd⟩ := h.exists_eq (hw.2.1 _ hk)
      exact ⟨d.symm, by rw [h.rev, hd, M.rev_rev]⟩
  -- along the chain of cycles
  suffices ∀ k k', External.DressHuson2004.CNA.DartBlob M k k' → ∀ d d' : G.Dart, f d = k → f d' = k' →
      InSameBlob G d.edge d'.edge from this _ _ hb d d' rfl rfl
  intro k k' hkk'
  induction hkk' with
  | single hab => exact fun d d' hd hd' => Relation.TransGen.single (hstep hab d d' hd hd')
  | tail _ hbc ih =>
    intro d d' hd hd'
    obtain ⟨d₁, hd₁⟩ := hdart hbc
    exact (ih d d₁ hd hd₁).tail (hstep hbc d₁ d' hd₁ hd')

/-- **Properties (1)-(3) of Lemma 28** for every drawing of the output of the Circular Network Algorithm on a circular
system `S` with the trivial splits. -/
theorem hasFrontierProperties {σ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)}
    (hσ : IsCircularFor σ (splitToHRS '' S)) (hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S)
    (h3 : 3 ≤ Fintype.card X) {L : List (Split X)}
    (hL : IsProcessingOrder σ (splitToHRS '' S) (L.map splitToHRS)) {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing}
    (hD : IsDrawing (run σ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D) : HasFrontierProperties S G col D := by
  obtain ⟨f, hR, hout⟩ := hD
  have hI := External.DressHuson2004.CNA.inv_run h3 hσ hL
  have hM := hR.toMapReading
  set st := run σ (L.map splitToHRS)
  set T : Set (External.HusonRuppScornavacca2010.Split X) := {s | s ∈ L.map splitToHRS}
  -- the frontier edges are those with a dart on the face of the map of `leaf x₁`
  obtain ⟨d₀, hd₀, hd₀out⟩ := hout (σ ⟨0, by omega⟩)
  have h0 : External.DressHuson2004.leafAt σ st 0 = f d₀ := by
    rw [External.DressHuson2004.leafAt, dite_eq_left (by omega : 0 < Fintype.card X), hd₀]
  have hF := hM.frontierEdges_eq (External.DressHuson2004.theorem3 h3 hσ hL hR).connected hd₀out
  have hcol : ∀ d : G.Dart, st.color (f d) = some (splitToHRS (col d.edge)) := hR.color
  -- the splits represented are those of `S`, which holds the trivial ones
  have hsplits : External.DressHuson2004.CNA.withTrivial T = splitToHRS '' S := by
    rw [← External.DressHuson2004.outputSplits_eq_withTrivial hL]
    refine Set.union_eq_left.2 fun t ht => ⟨splitToHRS.symm t, hO _ ?_, splitToHRS.apply_symm_apply t⟩
    rwa [splitToHRS.apply_symm_apply]
  have hmemS : ∀ s ∈ S, splitToHRS s ∈ External.DressHuson2004.CNA.withTrivial T := fun s hs =>
    hsplits ▸ ⟨s, hs, rfl⟩
  -- a split incompatible with another is nontrivial, so processed by the algorithm
  have hincT : ∀ s ∈ incompatibleSplits S, splitToHRS s ∈ T := by
    rintro s ⟨hs, t, ht, hst⟩
    refine (hL.2.1 _).2 ⟨⟨s, hs, rfl⟩, fun htriv => hst ?_⟩
    exact compatible_splitToHRS.1
      (External.DressHuson2004.CNA.compatible_of_isTrivialSplit htriv (splitToHRS t)).2
  have hsymm : ∀ s t : Split X, ¬ s.Compatible t → ¬ t.Compatible s := by
    rintro s t hst ⟨A, hA, B, hB, hAB⟩
    exact hst ⟨B, hB, A, hA, hAB.symm⟩
  -- the frontier edges of the colour of a split, through their darts on the outer face of the map
  have hfront : ∀ (s : Split X) (e : Sym2 (Fin n)), e ∈ D.frontierEdges → col e = s →
      ∃ d : G.Dart, d.edge = e ∧ f d ∈ {k | k ∈ st.map.darts ∧
        st.map.SameFace (External.DressHuson2004.leafAt σ st 0) k ∧ st.color k = some (splitToHRS s)} := by
    intro s e he hes
    rw [hF] at he
    obtain ⟨d, rfl, hd⟩ := he
    exact ⟨d, rfl, hM.mem_darts d, h0 ▸ hd, by rw [hcol, hes]⟩
  have hback : ∀ (s : Split X) (d : G.Dart), f d ∈ {k | k ∈ st.map.darts ∧
      st.map.SameFace (External.DressHuson2004.leafAt σ st 0) k ∧ st.color k = some (splitToHRS s)} →
      d.edge ∈ D.frontierEdges ∧ col d.edge = s := by
    rintro s d ⟨-, hsf, hc⟩
    rw [hcol] at hc
    exact ⟨hF ▸ ⟨d, rfl, h0 ▸ hsf⟩, splitToHRS.injective (Option.some_injective _ hc)⟩
  -- two darts of the colour of a split incompatible with another are in one blob of the map
  have hblob : ∀ s ∈ incompatibleSplits S, ∀ d d' : G.Dart, col d.edge = s → col d'.edge = s →
      External.DressHuson2004.CNA.DartBlob st.map (f d) (f d') := by
    rintro s ⟨hs, t, ht, hst⟩ d d' hd hd'
    refine hI.blob _ (hM.mem_darts d) _ (hM.mem_darts d') (by rw [hcol, hcol, hd, hd'])
      ⟨_, hcol d, splitToHRS t, hincT t ⟨ht, s, hs, hsymm _ _ hst⟩, ?_⟩
    rw [hd, compatible_splitToHRS]
    exact hst
  refine ⟨fun s hs => ?_, fun s hs => ⟨?_, ?_⟩, fun s hs s' hs' hss' => ?_⟩
  · -- (1): the two darts of one edge, a bridge
    obtain ⟨k, hk⟩ := hI.outer_compatible (hmemS s hs.1) fun t ht => by
      rw [hsplits] at ht
      obtain ⟨t, ht, rfl⟩ := ht
      exact compatible_splitToHRS.2 (hs.2 t ht)
    have hkmem := hk ▸ Set.mem_insert k {st.map.rev k}
    have hrmem := hk ▸ Set.mem_insert_of_mem k (Set.mem_singleton (st.map.rev k))
    obtain ⟨d, rfl⟩ := hM.exists_eq hkmem.1
    refine ⟨d.edge, ?_, ?_⟩
    · ext e
      refine ⟨fun ⟨he, hes⟩ => ?_, fun he => ?_⟩
      · obtain ⟨d', rfl, hd'⟩ := hfront s e he hes
        rw [hk] at hd'
        rcases hd' with hd' | hd'
        · rw [hR.injective hd']
          rfl
        · rw [← hM.rev] at hd'
          rw [hR.injective hd', SimpleGraph.Dart.edge_symm]
          rfl
      · rw [Set.mem_singleton_iff.1 he]
        exact hback s d hkmem
    · rintro ⟨u, c, hc, he, -⟩
      refine (hM.isBridge D.isPlanar_rotationSystem d ?_).notMem_edges_of_isCycle hc he
      exact (hkmem.2.1.symm).trans hrmem.2.1
  · -- (2): two darts of two edges on the outer face
    obtain ⟨k, k', hne, hne', hkk⟩ := hI.outer_incompatible (hmemS s hs.1) (by
      obtain ⟨t, ht, hst⟩ := hs.2
      exact ⟨splitToHRS t, hmemS t ht, by rwa [compatible_splitToHRS]⟩)
    have hkmem := hkk ▸ Set.mem_insert k {k'}
    have hk'mem := hkk ▸ Set.mem_insert_of_mem k (Set.mem_singleton k')
    obtain ⟨d, rfl⟩ := hM.exists_eq hkmem.1
    obtain ⟨d', rfl⟩ := hM.exists_eq hk'mem.1
    have hedge : {e | e ∈ D.frontierEdges ∧ col e = s} = {d.edge, d'.edge} := by
      ext e
      refine ⟨fun ⟨he, hes⟩ => ?_, fun he => ?_⟩
      · obtain ⟨d'', rfl, hd''⟩ := hfront s e he hes
        rw [hkk] at hd''
        rcases hd'' with hd'' | hd''
        · exact Or.inl (by rw [hR.injective hd''])
        · exact Or.inr (Set.mem_singleton_iff.2 (by rw [hR.injective hd'']))
      · rcases he with rfl | rfl
        · exact hback s d hkmem
        · exact hback s d' hk'mem
    rw [hedge, Set.ncard_pair]
    intro h
    rcases (SimpleGraph.dart_edge_eq_iff _ _).1 h with h | h
    · exact hne (by rw [h])
    · exact hne' (by rw [h, hM.rev, st.map.rev_rev])
  · -- (2): the edges of the colour lie in one blob
    intro e he hes e' he' hes'
    obtain ⟨d, rfl, -⟩ := hfront s e he hes
    obtain ⟨d', rfl, -⟩ := hfront s e' he' hes'
    exact inSameBlob_of_dartBlob hM (hblob s hs d d' hes hes')
  · -- (3): two incompatible splits colour edges in one blob, and so do their frontier edges
    intro e he hes e' he' hes'
    obtain ⟨d, rfl, -⟩ := hfront s e he hes
    obtain ⟨d', rfl, -⟩ := hfront s' e' he' hes'
    obtain ⟨k₁, hk₁, k₂, hk₂, hc₁, hc₂, hb⟩ := hI.blob_pair _ (hincT s hs) _ (hincT s' hs')
      (by rwa [compatible_splitToHRS])
    obtain ⟨d₁, rfl⟩ := hM.exists_eq hk₁
    obtain ⟨d₂, rfl⟩ := hM.exists_eq hk₂
    rw [hcol] at hc₁ hc₂
    have h₁ := splitToHRS.injective (Option.some_injective _ hc₁)
    have h₂ := splitToHRS.injective (Option.some_injective _ hc₂)
    exact inSameBlob_of_dartBlob hM ((hblob s hs d d₁ hes h₁).trans (hb.trans (hblob s' hs' d₂ d' h₂ hes')))

end Nanuq.L28
