module

public import Nanuq.SplitsGraphs.Theorem34.AssemblyMap

/-!
# Theorem 34: the isomorphism of the frontier with `dartGraph`

The last step of the proof of Theorem 34 (lines 1577-1613): "the frontier of `G` must have the form described". A map
`ψ` from the vertices of `dartGraph` to those of a frontier-minimal splits graph `G` for `𝒮(N⁻)`, sending the vertex at
the position `a` along the dart of a cycle to the vertex at the position `a` along the frontier of its blob, and a
vertex of `N_c^u` off the cycles to the common end of the bridges of the cut splits of its edges, is an isomorphism of
`dartGraph` with the boundary of the outer face. The lemmas `Nanuq.T34.DartMap.*` are about such a map.

* `Nanuq.T34.DartMap.reachable_of_reachable`: a vertex `w` of `N_c^u` on the side of `b` of a bridge `ab` goes to a
  vertex of `G` joined to a taxon of the far side of `ab` from `a`, without the colour of `ab`.
* `Nanuq.T34.DartMap.eq_of_eq`: distinct vertices of `N_c^u` go to distinct vertices of `G`.
* `Nanuq.T34.DartMap.injective`, `Nanuq.T34.DartMap.mem_frontierVerts`, `Nanuq.T34.DartMap.mem_frontierEdges`,
  `Nanuq.T34.DartMap.exists_adj`, `Nanuq.T34.DartMap.leaf`: the map is injective, into the frontier vertices, sends the
  edges of `dartGraph` to frontier edges, every frontier edge at the image of a vertex is the image of an edge, and a
  leaf goes to its label.
* `Nanuq.T34.exists_dartMap`: the map exists.
* `Nanuq.T34.exists_iso_of_map`: a map with these properties gives the isomorphism, the boundary of the outer face being
  connected (`SimpleGraph.PlaneDrawing.boundary_connected`).

## The argument

The argument is the formalization's: the paper reads the isomorphism off the identification of the trees of blobs. A
vertex `w` of `N_c^u` goes to a vertex `ψ w` of `G` on the side of `A` of the bridge of every cut split `A | X ∖ A` of
an edge of `N_c^u` with `w` on the side of `A` (`DartMap.reachable_of_reachable`): the far side `X ∖ A` lies beyond a
bridge leaving the blob of `w` (`Nanuq.T34.exists_exit`), and `ψ w` is on the near side of that bridge. Two vertices of
`N_c^u` in different blobs are separated by a bridge (`Nanuq.T34.exists_isBridge_sep_of_not_reachable`), so their
images are distinct; two attachments of one cycle go to distinct corners (`Nanuq.T34.IsDartFrontier.injective`). An
edge of `G` at a vertex of the frontier `Z_C` of the blob of a cycle `C` coloured by no split of `C` is the bridge at a
corner (`Nanuq.T34.exists_isDartFrontier`), and an edge at the common end of a star is one of its bridges
(`Nanuq.T34.exists_eq_of_adj_common_end`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.T34

open External.HusonRuppScornavacca2010 (IsSplitNetwork)

/-! ### Generic facts -/

section Generic

variable {X : Type*} [Fintype X] [DecidableEq X] {U : Type*} {H : SimpleGraph U}

/-- The far sides of a bridge from its two ends are complementary. -/
theorem farSide_swap (hH : H.Connected) (ℓ : X → U) {u v : U} (hb : H.IsBridge s(u, v)) :
    farSide H ℓ v u = (farSide H ℓ u v)ᶜ := by
  ext x
  rw [mem_compl, mem_farSide, mem_farSide, Sym2.eq_swap]
  constructor
  · exact fun h₁ h₂ => not_reachable_and_reachable hb h₁ h₂
  · intro h
    exact (hH.reachable_or_reachable_deleteEdges u v (ℓ x)).resolve_right h

variable {W : Type*} {G : SimpleGraph W} {D : G.PlaneDrawing}

/-- An end of a frontier edge is a frontier vertex. -/
theorem mem_frontierVerts_of_mem {e : Sym2 W} (he : e ∈ D.frontierEdges) {z : W} (hz : z ∈ e) :
    z ∈ D.frontierVerts := by
  rw [SimpleGraph.PlaneDrawing.frontierEdges_eq_edgeSet_boundary] at he
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact (D.boundary D.outerFace).edge_vert he
    · exact (D.boundary D.outerFace).edge_vert (SimpleGraph.Subgraph.Adj.symm he)

end Generic

/-! ### The map -/

section Map

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : 2 ≤ Fintype.card X)
  {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}
  (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D)
  (cd : ∀ h, h ∈ bigCycles N → CycleDart N G) (hcd : ∀ h hh, (cd h hh).Spec σ lab D h)

/-! #### The cycles -/

omit [Finite W] in
include hN hBin hLevel hcd in
/-- An attachment of two cycles is an attachment of one cycle. -/
theorem eq_of_cv_eq {h h' : V} {hh : h ∈ bigCycles N} {hh' : h' ∈ bigCycles N} {i : Fin (cd h hh).m}
    {i' : Fin (cd h' hh').m} (he : (cd h hh).cv i = (cd h' hh').cv i') : h = h' := by
  obtain ⟨hm, h4, hC, hO, hcv, -⟩ := hcd h hh
  obtain ⟨hm', h4', hC', hO', hcv', -⟩ := hcd h' hh'
  have hbb : (cd h' hh').b i' = (cd h hh).b i := DG.eq_of_mk_eq hm h4 (DG.blob_b hO i)
    (DG.isKept_of_blob hN hBin hLevel hC (DG.blob_b hO i)) (DG.isKept_of_blob hN hBin hLevel hC' (DG.blob_b hO' i'))
    (by rw [← hcv', ← hcv, he])
  exact reticulation_unique hN hLevel (v := h) .refl hC.1
    (sameBlob_trans (DG.blob_b hO i) (sameBlob_symm (hbb ▸ DG.blob_b hO' i'))) hC'.1

omit [Finite W] in
include hN hBin hLevel hX hcd in
/-- **A vertex of `N_c^u` with an edge off bridges is an attachment of a cycle of size at least `4`**
(`Nanuq.DG.exists_cycleOrder_of_chainAdj`), in the order of its data (`Nanuq.DG.cycleOrder_unique`). -/
theorem exists_cv_of_chainAdj {u w : DG.CV N} (huw : (DG.CB N).Adj u w) :
    ∃ h, ∃ hh : h ∈ bigCycles N, ∃ i, u = (cd h hh).cv i := by
  obtain ⟨h, hC, h4', m, _, b, P, t, hm, hO, j, hj⟩ := DG.exists_cycleOrder_of_chainAdj hN hBin hLevel
    (Fintype.one_lt_card_iff_nontrivial.1 (by omega)) huw
  have hh : h ∈ bigCycles N := mem_filter.2 ⟨mem_univ _, hC, h4'⟩
  obtain ⟨hm', h4c, -, hO', hcv', -⟩ := hcd h hh
  obtain rfl : m = (cd h hh).m := hm.symm.trans hm'
  rcases DG.cycleOrder_unique hN hBin hLevel hC hm' h4c hO' hO with hb | hb
  · exact ⟨h, hh, j, DG.eq_of_val_eq (hj.trans (by rw [hb j]; exact (hcv' j).symm))⟩
  · exact ⟨h, hh, -j, DG.eq_of_val_eq (hj.trans (by rw [hb j]; exact (hcv' (-j)).symm))⟩

omit [Finite W] in
include hN hBin hLevel hcd in
/-- The blob of an attachment is the set of the attachments of its cycle (`Nanuq.DG.reachable_iff`). -/
theorem chainReachable_cv_iff {h : V} {hh : h ∈ bigCycles N} (i : Fin (cd h hh).m) (w : DG.CV N) :
    (DG.CB N).Reachable ((cd h hh).cv i) w ↔ ∃ j, w = (cd h hh).cv j := by
  obtain ⟨hm, h4, hC, hO, hcv, -⟩ := hcd h hh
  rw [DG.reachable_iff hN hBin hLevel hC hm h4 hO i (hcv i) w]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, DG.eq_of_val_eq (hj.trans (hcv j).symm)⟩, fun ⟨j, hj⟩ => ⟨j, hj ▸ hcv j⟩⟩

omit [Finite W] in
include hN hBin hLevel hcd in
/-- An attachment has an edge off bridges. -/
theorem chainAdj_cv {h : V} {hh : h ∈ bigCycles N} (i : Fin (cd h hh).m) :
    (DG.CB N).Adj ((cd h hh).cv i) ((cd h hh).cv (i + 1)) := by
  obtain ⟨hm, h4, hC, hO, hcv, -⟩ := hcd h hh
  exact DG.chainAdj_succ hN hBin hLevel hC hm h4 hO i (hcv i) (hcv (i + 1))

omit [Finite W] in
include hN hBin hLevel hX hcd in
/-- **A vertex of the dart of two cycles is a vertex of the dart of one cycle.** -/
theorem eq_of_dartAt {h h' : V} {hh : h ∈ bigCycles N} {hh' : h' ∈ bigCycles N} {a a' : ℕ} {x : DartVertex hN hX}
    (hx : DartAt hN hX (cd h hh).cv a x) (hx' : DartAt hN hX (cd h' hh').cv a' x) : h = h' := by
  rcases hx with ⟨i, -, rfl⟩ | ⟨i, p, rfl, hp, -⟩ <;> rcases hx' with ⟨i', -, he⟩ | ⟨i', p', he, hp', -⟩
  · exact eq_of_cv_eq hN hBin hLevel cd hcd (Sum.inl.inj he)
  · exact absurd he (by simp)
  · exact absurd he (by simp)
  · obtain rfl := Sum.inr.inj he
    rcases Sym2.eq_iff.1 (hp.symm.trans hp') with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact eq_of_cv_eq hN hBin hLevel cd hcd h₁
    · exact eq_of_cv_eq hN hBin hLevel cd hcd h₁

omit [Finite W] in
include hN hBin hLevel hX hcd in
/-- **A new vertex of `dartGraph` is on the dart of a cycle**: its edge, of length at least `2`, is off bridges
(`Nanuq.DG.dartLength_of_not_chainAdj`). -/
theorem exists_dartAt_of_inr (p : DG.Mid (DG.CG N) (dartLength N)) :
    ∃ h, ∃ hh : h ∈ bigCycles N, ∃ a, DartAt hN hX (cd h hh).cv a (Sum.inr p) := by
  have hout : p.1.1 = s((Quot.out p.1.1).1, (Quot.out p.1.1).2) := (DG.out_eq _).symm
  have hadj : (DG.CG N).Adj (Quot.out p.1.1).1 (Quot.out p.1.1).2 := by
    have := p.2.1
    rw [hout] at this
    exact this
  have hcb : (DG.CB N).Adj (Quot.out p.1.1).1 (Quot.out p.1.1).2 := by
    by_contra hn
    have h1 := DG.dartLength_of_not_chainAdj hN hBin hLevel hn
    rw [← hout] at h1
    have := p.2.2
    omega
  obtain ⟨h, hh, j, hj⟩ := exists_cv_of_chainAdj hN hBin hLevel hX cd hcd hcb
  obtain ⟨hm, h4, hC, hO, hcv, -⟩ := hcd h hh
  rw [hj] at hout hcb
  exact ⟨h, hh, exists_dartAt_inr hN hBin hLevel hX hC hm h4 hO hcv p hout hcb⟩

omit [Finite W] in
include hN hBin hLevel hcd in
/-- A vertex of `N_c^u` off the cycles is on no dart. -/
theorem not_dartAt_inl {u : DG.CV N} (hu : ∀ w, ¬ (DG.CB N).Adj u w) {h : V} {hh : h ∈ bigCycles N} {a : ℕ} :
    ¬ DartAt hN hX (cd h hh).cv a (Sum.inl u) := by
  rintro (⟨i, -, he⟩ | ⟨i, p, he, -, -⟩)
  · rw [Sum.inl.inj he] at hu
    exact hu _ (chainAdj_cv hN hBin hLevel cd hcd i)
  · exact absurd he (by simp)

include hN hBin hLevel hmin hcd in
/-- **The frontiers of the blobs of two cycles have no common vertex** (`Nanuq.T34.ne_of_isCycleSplitAt`). -/
theorem eq_of_mem_support {h h' : V} {hh : h ∈ bigCycles N} {hh' : h' ∈ bigCycles N} {z : W}
    (hz : z ∈ (cd h hh).c.support) (hz' : z ∈ (cd h' hh').c.support) : h = h' := by
  have hd := (hcd h hh).dart
  have hd' := (hcd h' hh').dart
  obtain ⟨e, he, hze⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hd.1.not_nil).1 hz
  obtain ⟨f, hf, hzf⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hd'.1.not_nil).1 hz'
  have he' := ((hcd h hh).edges e).1 he
  have hf' := ((hcd h' hh').edges f).1 hf
  by_contra hne
  exact ne_of_isCycleSplitAt hN hBin hLevel hmin hh hh' hne he'.1.1 hf'.1.1 he'.2 hf'.2 z hze z hzf rfl

include hN hBin hLevel in
/-- A cut split is a split of no cycle (`Nanuq.isCycleSplit_iff_not_isCutSplit`). -/
theorem not_isCycleSplitAt_of_isCutSplit {s : Split X} (hcut : IsCutSplit N s) {h : V} : ¬ IsCycleSplitAt N h s := by
  rintro ⟨c, e, -, hI⟩
  have hs := mem_minusSplits_of_isCycleSplit_or_isCutSplit (N := N) (Or.inr hcut)
  exact (isCycleSplit_iff_not_isCutSplit hN hBin hLevel hs).1 ⟨c, e, hI⟩ hcut

omit [Finite W] in
include hN hBin hLevel hX hcd in
/-- **A vertex of `dartGraph` is on the dart of a cycle, or a vertex of `N_c^u` off the cycles.** -/
theorem dartVertex_cases (x : DartVertex hN hX) :
    (∃ h, ∃ hh : h ∈ bigCycles N, ∃ a, DartAt hN hX (cd h hh).cv a x) ∨
      ∃ u, x = Sum.inl u ∧ ∀ w, ¬ (DG.CB N).Adj u w := by
  rcases x with u | p
  · by_cases hu : ∀ w, ¬ (DG.CB N).Adj u w
    · exact Or.inr ⟨u, rfl, hu⟩
    · push Not at hu
      obtain ⟨w, huw⟩ := hu
      obtain ⟨h, hh, i, rfl⟩ := exists_cv_of_chainAdj hN hBin hLevel hX cd hcd huw
      exact Or.inl ⟨h, hh, _, Or.inl ⟨i, rfl, rfl⟩⟩
  · exact Or.inl (exists_dartAt_of_inr hN hBin hLevel hX cd hcd p)

omit [Finite W] [Fintype E] in
/-- A vertex of the frontier of the blob of a cycle is on a frontier edge coloured by a split of the cycle. -/
theorem exists_adj_of_mem_support {h : V} {hh : h ∈ bigCycles N} (hs : (cd h hh).Spec σ lab D h) {z : W}
    (hz : z ∈ (cd h hh).c.support) :
    ∃ z', G.Adj z z' ∧ IsCycleSplitAt N h (σ s(z, z')) ∧ s(z, z') ∈ D.frontierEdges := by
  obtain ⟨e, he, hze⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hs.dart.1.not_nil).1 hz
  obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.1 hze
  have he' := (hs.edges _).1 he
  exact ⟨z', he'.1.1, he'.2, he'.1⟩

variable (ψ : DartVertex hN hX → W)
  (hψ₁ : ∀ h hh a x, DartAt hN hX (cd h hh).cv a x → ψ x = (cd h hh).c.getVert a)
  (hψ₂ : ∀ u : DG.CV N, (∀ w, ¬ (DG.CB N).Adj u w) → ∀ v, (DG.CG N).Adj u v → ∀ s : Split X,
    farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v ∈ s.val → IsCutSplit N s →
      ∃ p, G.Adj p (ψ (Sum.inl u)) ∧ σ s(p, ψ (Sum.inl u)) = s ∧
        ∀ x ∈ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v,
          (G.deleteEdges {e | σ e = s}).Reachable p (lab x))

omit [Finite W] [Fintype E] in
include hψ₁ in
/-- The image of an attachment is its corner. -/
theorem DartMap.cv {h : V} {hh : h ∈ bigCycles N} (hs : (cd h hh).Spec σ lab D h) (i : Fin (cd h hh).m) :
    ψ (Sum.inl ((cd h hh).cv i)) = (cd h hh).κ i := by
  rw [hψ₁ h hh _ _ (Or.inl ⟨i, rfl, rfl⟩), hs.dart.2.2 i]

omit [Finite W] in
include hN hBin hLevel hcd hψ₁ hψ₂ in
/-- **The image of a vertex of `N_c^u` is an end of the bridge of each of its edges that are bridges**, the end away
from the far side of the edge: by the choice of the image off the cycles, and at an attachment `b i` by the corner
`κ i` (`Nanuq.T34.exists_isDartFrontier`), the far side of the edge leaving the cycle being `X_i`
(`Nanuq.T34.farSide_eq_cycleBlock`). -/
theorem DartMap.bridge {u v : DG.CV N} (huv : (DG.CG N).Adj u v) (hnb : ¬ (DG.CB N).Adj u v) {s : Split X}
    (hs : farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v ∈ s.val) (hcut : IsCutSplit N s) :
    ∃ p, G.Adj p (ψ (Sum.inl u)) ∧ σ s(p, ψ (Sum.inl u)) = s ∧
      ∀ x ∈ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v,
        (G.deleteEdges {e | σ e = s}).Reachable p (lab x) := by
  by_cases hu : ∀ w, ¬ (DG.CB N).Adj u w
  · exact hψ₂ u hu v huv s hs hcut
  push Not at hu
  obtain ⟨w, huw⟩ := hu
  obtain ⟨h, hh, i, rfl⟩ := exists_cv_of_chainAdj hN hBin hLevel hX cd hcd huw
  have hsp := hcd h hh
  rw [DartMap.cv hN hX cd ψ hψ₁ hsp i]
  rw [farSide_eq_cycleBlock hN hBin hLevel hsp.minus hsp.size hsp.four hsp.order hX i (hsp.cv_eq i) huv hnb]
    at hs ⊢
  exact hsp.bridge i s hs

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **An edge of `N_c^u` that is a bridge goes to the bridge of its cut split**, a frontier edge, the only edge of its
colour (`Nanuq.T34.exists_frontier_of_isCutSplit`): its two ends go to the two ends of that bridge (`DartMap.bridge`),
on its two sides. -/
theorem DartMap.isCutSplit_bridge {u v : DG.CV N} (huv : (DG.CG N).Adj u v) (hnb : ¬ (DG.CB N).Adj u v) :
    ∃ s, IsCutSplit N s ∧ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v ∈ s.val ∧
      σ s(ψ (Sum.inl u), ψ (Sum.inl v)) = s ∧ s(ψ (Sum.inl u), ψ (Sum.inl v)) ∈ D.frontierEdges ∧
      ∀ e ∈ G.edgeSet, σ e = s → e = s(ψ (Sum.inl u), ψ (Sum.inl v)) := by
  have hnet := hmin.1.splitNetwork
  obtain ⟨s, hcut, hs⟩ := exists_isCutSplit_farSide hN hBin hLevel hX huv hnb
  have hbr := (isBridge_iff_not_chainAdj hN hBin hLevel hX huv).2 hnb
  have hswap := farSide_swap (connected_CG hN hBin hLevel hX) (contractedUnderlying hN hX).leaf hbr
  have hs' : farSide (DG.CG N) (contractedUnderlying hN hX).leaf v u ∈ s.val := hswap ▸ Split.compl_mem hs
  obtain ⟨p₁, hp₁, hσ₁, hr₁⟩ := DartMap.bridge hN hBin hLevel hX cd hcd ψ hψ₁ hψ₂ huv hnb hs hcut
  obtain ⟨p₂, hp₂, hσ₂, hr₂⟩ := DartMap.bridge hN hBin hLevel hX cd hcd ψ hψ₁ hψ₂ huv.symm
    (fun h => hnb h.symm) hs' hcut
  obtain ⟨e₀, hfr, -, hcls⟩ := exists_frontier_of_isCutSplit hN hBin hLevel hmin hcut
  have hin : ∀ f ∈ G.edgeSet, σ f = s → f = e₀ := fun f hf hσ => by
    have : f ∈ {f | f ∈ G.edgeSet ∧ σ f = s} := ⟨hf, hσ⟩
    rwa [hcls] at this
  have he₀ : e₀ ∈ D.frontierEdges := by
    have : e₀ ∈ ({e₀} : Set (Sym2 W)) := rfl
    rw [← hfr] at this
    exact this.1
  have e₁ := hin _ (G.mem_edgeSet.2 hp₁) hσ₁
  have e₂ := hin _ (G.mem_edgeSet.2 hp₂) hσ₂
  have hsS : s ∈ (minusSplits N : Set (Split X)) :=
    mem_coe.2 (mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inr hcut))
  rcases Sym2.eq_iff.1 (e₁.trans e₂.symm) with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · -- the two ends would be joined without the bridge
    exfalso
    obtain ⟨a, ha⟩ := (nonempty_of_mem hs).1
    obtain ⟨y, hy⟩ := (nonempty_of_mem hs).2
    have hy' : y ∈ farSide (DG.CG N) (contractedUnderlying hN hX).leaf v u := by rw [hswap]; exact hy
    have := (hr₁ a ha).symm.trans (h₁ ▸ hr₂ y hy')
    exact mem_compl.1 hy (((reachable_iff hnet hsS hs a y).1 this).1 ha)
  · have heq : s(ψ (Sum.inl u), ψ (Sum.inl v)) = e₀ := by rw [← e₁, h₁, Sym2.eq_swap]
    refine ⟨s, hcut, hs, by rw [heq, ← e₁]; exact hσ₁, heq ▸ he₀, fun f hf hσ => (hin f hf hσ).trans heq.symm⟩

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **The image of a vertex `w` of `N_c^u` is away from the far side of each bridge leaving its blob**: off the cycles,
it is the end of the bridge away from the far side (`DartMap.bridge`, `Nanuq.T34.reachable_compl_of_bridge`); at an
attachment `b i`, it is the corner `κ i`, a vertex of the frontier `Z_C` of the blob of the cycle, joined to a taxon
outside each block `X_k` without the bridge of `X_k` (`Nanuq.T34.exists_reachable_of_isCycleSplitAt`). -/
theorem DartMap.away {w c v : DG.CV N} (hwc : (DG.CB N).Reachable w c) (hcv : (DG.CG N).Adj c v)
    (hnb : ¬ (DG.CB N).Adj c v) {s : Split X} (hs : farSide (DG.CG N) (contractedUnderlying hN hX).leaf c v ∈ s.val)
    (hcut : IsCutSplit N s) :
    ∃ y ∉ farSide (DG.CG N) (contractedUnderlying hN hX).leaf c v,
      (G.deleteEdges {e | σ e = s}).Reachable (ψ (Sum.inl w)) (lab y) := by
  have hnet := hmin.1.splitNetwork
  by_cases hw : ∀ w', ¬ (DG.CB N).Adj w w'
  · -- off the cycles, `c = w`
    have hcw : c = w := by
      by_contra hne
      obtain ⟨p⟩ := hwc
      cases p with
      | nil => exact hne rfl
      | cons hadj _ => exact hw _ hadj
    subst hcw
    obtain ⟨p, hp, hσ, hr⟩ := DartMap.bridge hN hBin hLevel hX cd hcd ψ hψ₁ hψ₂ hcv hnb hs hcut
    have hA : farSide (DG.CG N) (contractedUnderlying hN hX).leaf c v ∈ (σ s(p, ψ (Sum.inl c))).val := hσ ▸ hs
    obtain ⟨y, hy⟩ := (nonempty_of_mem hs).2
    refine ⟨y, mem_compl.1 hy, ?_⟩
    have := reachable_compl_of_bridge hnet hp hA (fun x hx => hσ ▸ hr x hx) y (mem_compl.1 hy)
    rwa [hσ] at this
  · push Not at hw
    obtain ⟨w', hww'⟩ := hw
    obtain ⟨h, hh, i, rfl⟩ := exists_cv_of_chainAdj hN hBin hLevel hX cd hcd hww'
    obtain ⟨k, rfl⟩ := (chainReachable_cv_iff hN hBin hLevel cd hcd i c).1 hwc
    have hsp := hcd h hh
    rw [farSide_eq_cycleBlock hN hBin hLevel hsp.minus hsp.size hsp.four hsp.order hX k (hsp.cv_eq k) hcv hnb]
      at hs ⊢
    rw [hψ₁ h hh _ _ (Or.inl ⟨i, rfl, rfl⟩)]
    obtain ⟨z', hz', hcs, -⟩ := exists_adj_of_mem_support cd hsp ((cd h hh).c.getVert_mem_support (dartPos _ i))
    exact exists_reachable_of_isCycleSplitAt hN hBin hLevel hmin hsp.minus hsp.four hsp.order hz' hcs k hs

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **The image keeps the sides of the bridges of `N_c^u`**: a vertex `w` on the side of `b` of a bridge `ab` goes to a
vertex joined to a taxon of the far side of `ab` from `a` without the colour of `ab`. The far side from `b` lies
beyond a bridge `cv` leaving the blob of `w` (`Nanuq.T34.exists_exit`), the image of `w` is away from the far side of
`cv` (`DartMap.away`), and so on the side away from every split with a side inside it
(`Nanuq.T34.reachable_colour_of_subset`). -/
theorem DartMap.reachable_of_reachable {a b w : DG.CV N} (hab : (DG.CG N).Adj a b) (hnb : ¬ (DG.CB N).Adj a b)
    (hw : ((DG.CG N).deleteEdges {s(a, b)}).Reachable b w) {s : Split X}
    (hs : farSide (DG.CG N) (contractedUnderlying hN hX).leaf a b ∈ s.val) (hcut : IsCutSplit N s) :
    ∃ y ∈ farSide (DG.CG N) (contractedUnderlying hN hX).leaf a b,
      (G.deleteEdges {e | σ e = s}).Reachable (ψ (Sum.inl w)) (lab y) := by
  have hnet := hmin.1.splitNetwork
  have hconn := connected_CG hN hBin hLevel hX
  have hbr := (isBridge_iff_not_chainAdj hN hBin hLevel hX hab).2 hnb
  obtain ⟨c, v, hwc, hcv, hcvb, hsub⟩ := exists_exit hbr hconn hw
  rw [blobGraph_CG hN hBin hLevel hX] at hwc
  have hcvnb : ¬ (DG.CB N).Adj c v := (isBridge_iff_not_chainAdj hN hBin hLevel hX hcv).1 hcvb
  obtain ⟨sc, hsccut, hsc⟩ := exists_isCutSplit_farSide hN hBin hLevel hX hcv hcvnb
  obtain ⟨y, hy, hry⟩ := DartMap.away hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hwc hcv hcvnb hsc hsccut
  -- the bridge of `sc`
  obtain ⟨p, q, hpq, hσ, hbS, -, -⟩ := exists_bridge_ends_of_isCutSplit hN hBin hLevel hmin hsccut hsc
  have hbS' : ∀ e ∈ G.edgeSet, σ e = σ s(p, q) → e = s(p, q) := fun e he he' => hbS e he (he'.trans hσ)
  rw [← hσ, deleteEdges_eq_of_unique hbS'] at hry
  have hswap := farSide_swap hconn (contractedUnderlying hN hX).leaf hbr
  have hRA : farSide (DG.CG N) (contractedUnderlying hN hX).leaf b a ⊆
      farSide (DG.CG N) (contractedUnderlying hN hX).leaf c v := fun x hx => by
    rw [mem_farSide, Sym2.eq_swap] at hx
    exact mem_farSide.2 (hsub _ hx)
  have hR : farSide (DG.CG N) (contractedUnderlying hN hX).leaf b a ∈ s.val := hswap ▸ Split.compl_mem hs
  have hsS : s ∈ (minusSplits N : Set (Split X)) :=
    mem_coe.2 (mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inr hcut))
  have key := reachable_colour_of_subset hnet (G.mem_edgeSet.2 hpq) hbS' (hσ ▸ hsc) hy hry hsS hR hRA
  refine ⟨y, ?_, key⟩
  have : y ∉ farSide (DG.CG N) (contractedUnderlying hN hX).leaf b a := fun h => hy (hRA h)
  rwa [hswap, mem_compl, not_not] at this

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **Vertices of `N_c^u` with one image are in one blob**: otherwise a bridge `ab` separates them
(`Nanuq.T34.exists_isBridge_sep_of_not_reachable`), and their images are on the two sides of its colour
(`DartMap.reachable_of_reachable`). -/
theorem DartMap.chainReachable_of_eq {u w : DG.CV N} (heq : ψ (Sum.inl u) = ψ (Sum.inl w)) :
    (DG.CB N).Reachable u w := by
  have hnet := hmin.1.splitNetwork
  have hconn := connected_CG hN hBin hLevel hX
  by_contra hr
  rw [← blobGraph_CG hN hBin hLevel hX] at hr
  obtain ⟨a, b, hab, hbr, hua, hbw⟩ := exists_isBridge_sep_of_not_reachable hconn hr
  have hnb := (isBridge_iff_not_chainAdj hN hBin hLevel hX hab).1 hbr
  obtain ⟨s, hcut, hs⟩ := exists_isCutSplit_farSide hN hBin hLevel hX hab hnb
  have hswap := farSide_swap hconn (contractedUnderlying hN hX).leaf hbr
  have hsS : s ∈ (minusSplits N : Set (Split X)) :=
    mem_coe.2 (mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inr hcut))
  obtain ⟨y, hy, hry⟩ := DartMap.reachable_of_reachable hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hab hnb hbw hs hcut
  have hs' : farSide (DG.CG N) (contractedUnderlying hN hX).leaf b a ∈ s.val := hswap ▸ Split.compl_mem hs
  have hua' : ((DG.CG N).deleteEdges {s(b, a)}).Reachable a u := by
    rw [Sym2.eq_swap]
    exact hua.symm
  obtain ⟨y', hy', hry'⟩ := DartMap.reachable_of_reachable hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hab.symm
    (fun h => hnb h.symm) hua' hs' hcut
  rw [heq] at hry'
  have := (reachable_iff hnet hsS hs y' y).1 (hry'.symm.trans hry)
  rw [hswap] at hy'
  exact mem_compl.1 hy' (this.2 hy)

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **Distinct vertices of `N_c^u` have distinct images**: they would be in one blob (`DartMap.chainReachable_of_eq`),
attachments of one cycle, going to distinct corners (`Nanuq.T34.IsDartFrontier.injective`). -/
theorem DartMap.eq_of_eq {u w : DG.CV N} (heq : ψ (Sum.inl u) = ψ (Sum.inl w)) : u = w := by
  have hr := DartMap.chainReachable_of_eq hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ heq
  by_cases hu : ∀ w', ¬ (DG.CB N).Adj u w'
  · obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (hu _)
  · push Not at hu
    obtain ⟨w', huw'⟩ := hu
    obtain ⟨h, hh, i, rfl⟩ := exists_cv_of_chainAdj hN hBin hLevel hX cd hcd huw'
    obtain ⟨j, rfl⟩ := (chainReachable_cv_iff hN hBin hLevel cd hcd i w).1 hr
    have hsp := hcd h hh
    rw [DartMap.cv hN hX cd ψ hψ₁ hsp, DartMap.cv hN hX cd ψ hψ₁ hsp] at heq
    rw [IsDartFrontier.injective hsp.four hsp.dart heq]

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **A vertex of `N_c^u` off the cycles goes off the frontiers of the blobs**: its image is an end of a bridge, so on
such a frontier only at a corner (`Nanuq.T34.exists_isDartFrontier`), the image of an attachment
(`DartMap.eq_of_eq`). -/
theorem DartMap.notMem_support {u : DG.CV N} (hu : ∀ w, ¬ (DG.CB N).Adj u w) {h : V} {hh : h ∈ bigCycles N} :
    ψ (Sum.inl u) ∉ (cd h hh).c.support := by
  intro hz
  obtain ⟨v, hv⟩ : ∃ v, (DG.CG N).Adj u v := by
    have : ((DG.CG N).neighborSet u).ncard ≠ 0 := by
      rcases ncard_neighborSet_CG hN hBin hLevel hX u with ⟨h3, -⟩ | ⟨h1, -⟩ <;> omega
    exact Set.nonempty_of_ncard_ne_zero this
  obtain ⟨s, hcut, hs⟩ := exists_isCutSplit_farSide hN hBin hLevel hX hv (hu v)
  obtain ⟨p, hp, hσ, -⟩ := DartMap.bridge hN hBin hLevel hX cd hcd ψ hψ₁ hψ₂ hv (hu v) hs hcut
  have hnc : ¬ IsCycleSplitAt N h (σ s(ψ (Sum.inl u), p)) := by
    rw [Sym2.eq_swap, hσ]
    exact not_isCycleSplitAt_of_isCutSplit hN hBin hLevel hcut
  have hsp := hcd h hh
  obtain ⟨i, hi, -⟩ := hsp.corner _ hz p hp.symm hnc
  rw [← DartMap.cv hN hX cd ψ hψ₁ hsp i] at hi
  have := DartMap.eq_of_eq hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hi
  rw [this] at hu
  exact hu _ (chainAdj_cv hN hBin hLevel cd hcd i)

omit [DecidableEq X] in
include hN hBin hLevel hX in
/-- A vertex of `N_c^u` has a neighbour. -/
theorem exists_adj_CG (u : DG.CV N) : ∃ v, (DG.CG N).Adj u v := by
  have : ((DG.CG N).neighborSet u).ncard ≠ 0 := by
    rcases ncard_neighborSet_CG hN hBin hLevel hX u with ⟨h3, -⟩ | ⟨h1, -⟩ <;> omega
  exact Set.nonempty_of_ncard_ne_zero this

omit [Finite W] in
include hN hBin hLevel hcd hψ₁ in
/-- The image of a vertex on the dart of a cycle is the vertex at its position along the frontier of the blob. -/
theorem DartMap.of_dartAt {h : V} {hh : h ∈ bigCycles N} {a : ℕ} {x : DartVertex hN hX}
    (hx : DartAt hN hX (cd h hh).cv a x) : ψ x = (cd h hh).c.getVert a ∧ a < (cd h hh).c.length := by
  have hsp := hcd h hh
  refine ⟨hψ₁ h hh a x hx, ?_⟩
  rw [hsp.dart.2.1]
  exact hx.lt hN hBin hLevel hX hsp.minus hsp.size hsp.four hsp.order hsp.cv_eq

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **The map goes into the frontier vertices**: the image of a vertex is an end of a frontier edge, an edge of the
frontier of the blob of a cycle, or the bridge of an edge (`DartMap.isCutSplit_bridge`). -/
theorem DartMap.mem_frontierVerts (x : DartVertex hN hX) : ψ x ∈ D.frontierVerts := by
  rcases dartVertex_cases hN hBin hLevel hX cd hcd x with ⟨h, hh, a, hx⟩ | ⟨u, rfl, hu⟩
  · rw [hψ₁ h hh a x hx]
    obtain ⟨z', -, -, hfr⟩ := exists_adj_of_mem_support cd (hcd h hh) ((cd h hh).c.getVert_mem_support a)
    exact mem_frontierVerts_of_mem hfr (Sym2.mem_mk_left _ _)
  · obtain ⟨v, hv⟩ := exists_adj_CG hN hBin hLevel hX u
    obtain ⟨s, -, -, -, hfr, -⟩ := DartMap.isCutSplit_bridge hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hv (hu v)
    exact mem_frontierVerts_of_mem hfr (Sym2.mem_mk_left _ _)

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **The map is injective**: two vertices on darts go to distinct positions along the frontiers of the blobs, which
have no common vertex (`eq_of_mem_support`); a vertex of `N_c^u` off the cycles goes off these frontiers
(`DartMap.notMem_support`); and distinct vertices of `N_c^u` go to distinct vertices (`DartMap.eq_of_eq`). -/
theorem DartMap.injective : Function.Injective ψ := by
  intro x y hxy
  rcases dartVertex_cases hN hBin hLevel hX cd hcd x with ⟨h, hh, a, hx⟩ | ⟨u, rfl, hu⟩ <;>
    rcases dartVertex_cases hN hBin hLevel hX cd hcd y with ⟨h', hh', a', hy⟩ | ⟨w, rfl, hw⟩
  · obtain ⟨hψx, hax⟩ := DartMap.of_dartAt hN hBin hLevel hX cd hcd ψ hψ₁ hx
    obtain ⟨hψy, hay⟩ := DartMap.of_dartAt hN hBin hLevel hX cd hcd ψ hψ₁ hy
    obtain rfl : h = h' := eq_of_mem_support hN hBin hLevel hmin cd hcd
      (hψx ▸ (cd h hh).c.getVert_mem_support a) (hxy ▸ hψy ▸ (cd h' hh').c.getVert_mem_support a')
    have hsp := hcd h hh
    obtain rfl : a = a' := (cycle_getVert_eq_iff hsp.dart.1 hax hay).1 (hψx.symm.trans (hxy.trans hψy))
    exact hx.eq hN hBin hLevel hX hsp.minus hsp.size hsp.four hsp.order hsp.cv_eq hy
  · obtain ⟨hψx, -⟩ := DartMap.of_dartAt hN hBin hLevel hX cd hcd ψ hψ₁ hx
    exact absurd (hxy ▸ hψx ▸ (cd h hh).c.getVert_mem_support a)
      (DartMap.notMem_support hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hw)
  · obtain ⟨hψy, -⟩ := DartMap.of_dartAt hN hBin hLevel hX cd hcd ψ hψ₁ hy
    exact absurd (hxy.symm ▸ hψy ▸ (cd h' hh').c.getVert_mem_support a')
      (DartMap.notMem_support hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hu)
  · rw [DartMap.eq_of_eq hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hxy]

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **The map sends the edges of `dartGraph` to frontier edges**: the edges of a dart join consecutive positions
(`Nanuq.T34.DartAt.adj_cases`), consecutive along the frontier of the blob; the other edges are bridges of `N_c^u`,
going to bridges of `G` (`DartMap.isCutSplit_bridge`). -/
theorem DartMap.mem_frontierEdges {x y : DartVertex hN hX} (hxy : (dartGraph hN hX).Adj x y) :
    s(ψ x, ψ y) ∈ D.frontierEdges := by
  have key : ∀ {x y : DartVertex hN hX} {h : V} {hh : h ∈ bigCycles N} {a : ℕ},
      DartAt hN hX (cd h hh).cv a x → (dartGraph hN hX).Adj x y → s(ψ x, ψ y) ∈ D.frontierEdges := by
    intro x y h hh a hx hxy
    have hsp := hcd h hh
    obtain ⟨hψx, hax⟩ := DartMap.of_dartAt hN hBin hLevel hX cd hcd ψ hψ₁ hx
    rcases hx.adj_cases hN hBin hLevel hX hsp.minus hsp.size hsp.four hsp.order hsp.cv_eq hxy with
      ⟨a', hy, ha'⟩ | ⟨i, rfl, v, rfl, hv, hvb⟩
    · obtain ⟨hψy, hay⟩ := DartMap.of_dartAt hN hBin hLevel hX cd hcd ψ hψ₁ hy
      rw [hψx, hψy]
      rw [← hsp.dart.2.1] at ha'
      rcases ha' with rfl | rfl
      · exact ((hsp.edges _).1 (mem_edges_getVert_succ hax)).1
      · rw [Sym2.eq_swap]
        exact ((hsp.edges _).1 (mem_edges_getVert_succ hay)).1
    · exact (DartMap.isCutSplit_bridge hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hv hvb).choose_spec.2.2.2.1
  rcases dartVertex_cases hN hBin hLevel hX cd hcd x with ⟨h, hh, a, hx⟩ | ⟨u, rfl, hu⟩
  · exact key hx hxy
  rcases dartVertex_cases hN hBin hLevel hX cd hcd y with ⟨h, hh, a, hy⟩ | ⟨w, rfl, -⟩
  · rw [Sym2.eq_swap]
    exact key hy hxy.symm
  · rw [dartGraph_eq] at hxy
    exact (DartMap.isCutSplit_bridge hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ (DG.adj_inl_inl.1 hxy).1
      (hu w)).choose_spec.2.2.2.1

/-- The position before `a`, then the next one, is `a`. -/
private theorem mod_pred_succ {L a : ℕ} (ha : a < L) : ((a + L - 1) % L + 1) % L = a := by
  by_cases h0 : a = 0
  · subst h0
    rw [Nat.mod_eq_of_lt (by omega : 0 + L - 1 < L), show 0 + L - 1 + 1 = L by omega, Nat.mod_self]
  · rw [show a + L - 1 = (a - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - 1 < L),
      show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]

include hN hBin hLevel hmin hcd hψ₁ hψ₂ in
/-- **Every frontier edge at the image of a vertex is the image of an edge**: an edge coloured by a split of a cycle is
an edge of the frontier of its blob (`Nanuq.T34.exists_isCycle_frontier`), joining consecutive positions
(`eq_of_mem_edges`); an edge coloured by a cut split at a vertex of such a frontier is the bridge at a corner
(`Nanuq.T34.exists_isDartFrontier`), and at the common end of a star one of its bridges
(`Nanuq.T34.exists_eq_of_adj_common_end`), the image of an edge of `N_c^u` (`DartMap.isCutSplit_bridge`). -/
theorem DartMap.exists_adj {x : DartVertex hN hX} {z : W} (hz : s(ψ x, z) ∈ D.frontierEdges) :
    ∃ y, ψ y = z ∧ (dartGraph hN hX).Adj x y := by
  rcases mem_frontierEdges_cases hN hBin hLevel hmin hz with ⟨hcut, -, -⟩ | ⟨h', hh', hcs⟩
  · -- the colour is a cut split
    rcases dartVertex_cases hN hBin hLevel hX cd hcd x with ⟨h, hh, a, hx⟩ | ⟨u, rfl, hu⟩
    · have hsp := hcd h hh
      obtain ⟨hψx, hax⟩ := DartMap.of_dartAt hN hBin hLevel hX cd hcd ψ hψ₁ hx
      have hzs : ψ x ∈ (cd h hh).c.support := hψx ▸ (cd h hh).c.getVert_mem_support a
      obtain ⟨i, hi, hXi⟩ := hsp.corner _ hzs z (G.mem_edgeSet.1 hz.1)
        (not_isCycleSplitAt_of_isCutSplit hN hBin hLevel hcut)
      -- `x` is the corner `cv i`
      have hxi : x = Sum.inl ((cd h hh).cv i) := by
        have hlt : dartPos (cd h hh).m i < (cd h hh).c.length := by
          rw [hsp.dart.2.1]
          exact dartPos_lt_dartPos hsp.four i.isLt
        have hai : a = dartPos (cd h hh).m i :=
          (cycle_getVert_eq_iff hsp.dart.1 hax hlt).1 (hψx.symm.trans (hi.trans (hsp.dart.2.2 i).symm))
        exact hx.eq hN hBin hLevel hX hsp.minus hsp.size hsp.four hsp.order hsp.cv_eq (hai ▸ Or.inl ⟨i, rfl, rfl⟩)
      subst hxi
      obtain ⟨v, hv, hvb⟩ := exists_pendant hN hBin hLevel hsp.minus hsp.size hsp.four hsp.order hX i (hsp.cv_eq i)
      obtain ⟨s', -, hs', -, -, hun'⟩ := DartMap.isCutSplit_bridge hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hv hvb
      rw [farSide_eq_cycleBlock hN hBin hLevel hsp.minus hsp.size hsp.four hsp.order hX i (hsp.cv_eq i) hv hvb]
        at hs'
      have he := hun' _ hz.1 (eq_of_mem_of_mem hXi hs')
      refine ⟨Sum.inl v, (Sym2.congr_right.1 he).symm, ?_⟩
      rw [dartGraph_eq]
      exact DG.adj_inl_inl.2 ⟨hv, by rw [DG.dartLength_of_not_chainAdj hN hBin hLevel hvb]⟩
    · -- off the cycles: the edge is a bridge at the common end of the star
      obtain ⟨sA, hsA, hsub, -, -, -⟩ := exists_star hN hBin hLevel hX hu
      have hzc : ∀ j : {v // (DG.CG N).Adj u v}, ∃ p, G.Adj p (ψ (Sum.inl u)) ∧ σ s(p, ψ (Sum.inl u)) = sA j ∧
          (∀ e ∈ G.edgeSet, σ e = sA j → e = s(p, ψ (Sum.inl u))) ∧
          ∀ x ∈ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u j.1,
            (G.deleteEdges {e | σ e = sA j}).Reachable p (lab x) := by
        intro j
        obtain ⟨p, hp, hσ, hr⟩ := hψ₂ u hu j.1 j.2 (sA j) (hsA j).1 (hsA j).2
        refine ⟨p, hp, hσ, fun e he hσe => ?_, hr⟩
        obtain ⟨e₀, -, -, hcls⟩ := exists_frontier_of_isCutSplit hN hBin hLevel hmin (hsA j).2
        have h₁ : e ∈ {f | f ∈ G.edgeSet ∧ σ f = sA j} := ⟨he, hσe⟩
        have h₂ : s(p, ψ (Sum.inl u)) ∈ {f | f ∈ G.edgeSet ∧ σ f = sA j} := ⟨G.mem_edgeSet.2 hp, hσ⟩
        rw [hcls] at h₁ h₂
        exact h₁.trans h₂.symm
      obtain ⟨j, hj⟩ := exists_eq_of_adj_common_end hmin
        (fun v : {v // (DG.CG N).Adj u v} => farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v.1) sA
        (fun v => (hsA v).1) hsub hzc (G.mem_edgeSet.1 hz.1)
      obtain ⟨s', -, hs', -, -, hun'⟩ := DartMap.isCutSplit_bridge hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ j.2 (hu j.1)
      have he := hun' _ hz.1 (hj.trans (eq_of_mem_of_mem (hsA j).1 hs'))
      refine ⟨Sum.inl j.1, (Sym2.congr_right.1 he).symm, ?_⟩
      rw [dartGraph_eq]
      exact DG.adj_inl_inl.2 ⟨j.2, by rw [DG.dartLength_of_not_chainAdj hN hBin hLevel (hu j.1)]⟩
  · -- the colour is a split of a cycle: the edge is on the frontier of its blob
    have hsp' := hcd h' hh'
    have hzc : s(ψ x, z) ∈ (cd h' hh').c.edges := (hsp'.edges _).2 ⟨hz, hcs⟩
    have hxs : ψ x ∈ (cd h' hh').c.support := (cd h' hh').c.fst_mem_support_of_mem_edges hzc
    rcases dartVertex_cases hN hBin hLevel hX cd hcd x with ⟨h, hh, a, hx⟩ | ⟨u, rfl, hu⟩
    · obtain ⟨hψx, hax⟩ := DartMap.of_dartAt hN hBin hLevel hX cd hcd ψ hψ₁ hx
      obtain rfl : h = h' := eq_of_mem_support hN hBin hLevel hmin cd hcd (hψx ▸ (cd h hh).c.getVert_mem_support a)
        hxs
      have hsp := hcd h hh
      rw [hψx] at hzc
      have hL := hsp.dart.2.1
      have hLpos : 0 < (cd h hh).c.length := by omega
      rcases eq_of_mem_edges hsp.dart.1 hax hzc with rfl | rfl
      · obtain ⟨y, hy⟩ := exists_dartAt hN hBin hLevel hX hsp.minus hsp.size hsp.four hsp.order hsp.cv_eq
          (show (a + 1) % (cd h hh).c.length < dartPos (cd h hh).m (cd h hh).m from hL ▸ Nat.mod_lt _ hLpos)
        refine ⟨y, hψ₁ h hh _ y hy, hx.adj hN hBin hLevel hX hsp.minus hsp.size hsp.four hsp.order hsp.cv_eq ?_⟩
        rwa [← hL]
      · obtain ⟨y, hy⟩ := exists_dartAt hN hBin hLevel hX hsp.minus hsp.size hsp.four hsp.order hsp.cv_eq
          (show (a + (cd h hh).c.length - 1) % (cd h hh).c.length < dartPos (cd h hh).m (cd h hh).m from
            hL ▸ Nat.mod_lt _ hLpos)
        refine ⟨y, hψ₁ h hh _ y hy, (hy.adj hN hBin hLevel hX hsp.minus hsp.size hsp.four hsp.order hsp.cv_eq ?_).symm⟩
        rw [← hL, mod_pred_succ hax]
        exact hx
    · exact absurd hxs (DartMap.notMem_support hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ hu)

include hN hBin hLevel hmin hcd hψ₂ in
/-- **A leaf goes to its label**: the leaf is off the cycles, and its label is away from the far side `X ∖ {x}` of its
edge, as is the image of the leaf (`Nanuq.T34.eq_of_away`). -/
theorem DartMap.leaf (x : X) : ψ (Sum.inl ((contractedUnderlying hN hX).leaf x)) = lab x := by
  have hnet := hmin.1.splitNetwork
  set u := (contractedUnderlying hN hX).leaf x with hudef
  have hu : ∀ w, ¬ (DG.CB N).Adj u w := by
    intro w huw
    obtain ⟨h, hh, i, hi⟩ := exists_cv_of_chainAdj hN hBin hLevel hX cd hcd huw
    have hsp := hcd h hh
    have h3 := ncard_neighborSet_attachment hN hBin hLevel hsp.minus hsp.size hsp.four hsp.order hX i (hsp.cv_eq i)
    rw [← hi] at h3
    rcases ncard_neighborSet_CG hN hBin hLevel hX u with ⟨-, hnl⟩ | ⟨h1, -⟩
    · exact hnl x rfl
    · omega
  obtain ⟨sA, hsA, hsub, -, -, -⟩ := exists_star hN hBin hLevel hX hu
  refine eq_of_away hN hBin hLevel hmin
    (fun v : {v // (DG.CG N).Adj u v} => farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v.1) sA
    (fun v => (hsA v).1) (fun v => (hsA v).2) hsub (fun j => ?_) (fun j => ?_)
  · obtain ⟨p, hp, hσ, hr⟩ := hψ₂ u hu j.1 j.2 (sA j) (hsA j).1 (hsA j).2
    obtain ⟨y, hy⟩ := (nonempty_of_mem (hsA j).1).2
    refine ⟨y, mem_compl.1 hy, ?_⟩
    have hA : farSide (DG.CG N) (contractedUnderlying hN hX).leaf u j.1 ∈ (σ s(p, ψ (Sum.inl u))).val :=
      hσ ▸ (hsA j).1
    have := reachable_compl_of_bridge hnet hp hA (fun x hx => hσ ▸ hr x hx) y (mem_compl.1 hy)
    rwa [hσ] at this
  · exact ⟨x, notMem_farSide_leaf hN hBin hLevel hX j.2, .rfl⟩

end Map

/-! ### The existence of the map -/

section Exists

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : 2 ≤ Fintype.card X)
  {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing}
  (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D)
  (cd : ∀ h, h ∈ bigCycles N → CycleDart N G) (hcd : ∀ h hh, (cd h hh).Spec σ lab D h)

include hN hBin hLevel hmin hcd in
/-- **The map exists**: the vertex at the position `a` along the dart of a cycle goes to the vertex at the position `a`
along the frontier of its blob, the cycle and the position being unique (`eq_of_dartAt`,
`Nanuq.T34.DartAt.eq_pos`); a vertex of `N_c^u` off the cycles goes to the common end of the bridges of the cut splits
of its edges, which form a star (`Nanuq.T34.exists_star`, `Nanuq.T34.exists_common_end`). -/
theorem exists_dartMap : ∃ ψ : DartVertex hN hX → W,
    (∀ h hh a x, DartAt hN hX (cd h hh).cv a x → ψ x = (cd h hh).c.getVert a) ∧
    ∀ u : DG.CV N, (∀ w, ¬ (DG.CB N).Adj u w) → ∀ v, (DG.CG N).Adj u v → ∀ s : Split X,
      farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v ∈ s.val → IsCutSplit N s →
        ∃ p, G.Adj p (ψ (Sum.inl u)) ∧ σ s(p, ψ (Sum.inl u)) = s ∧
          ∀ x ∈ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v,
            (G.deleteEdges {e | σ e = s}).Reachable p (lab x) := by
  -- the common ends of the stars
  have hce : ∀ u : DG.CV N, (∀ w, ¬ (DG.CB N).Adj u w) → ∃ z : W, ∀ v, (DG.CG N).Adj u v → ∀ s : Split X,
      farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v ∈ s.val → IsCutSplit N s →
        ∃ p, G.Adj p z ∧ σ s(p, z) = s ∧ ∀ x ∈ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v,
          (G.deleteEdges {e | σ e = s}).Reachable p (lab x) := by
    intro u hu
    obtain ⟨sA, hsA, hsub, hdisj, hne, ⟨j₀⟩⟩ := exists_star hN hBin hLevel hX hu
    obtain ⟨z, hz⟩ := exists_common_end hN hBin hLevel hmin
      (fun v : {v // (DG.CG N).Adj u v} => farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v.1) sA
      (fun v => (hsA v).1) (fun v => (hsA v).2) hsub hdisj hne j₀
    refine ⟨z, fun v hv s hs hcut => ?_⟩
    obtain ⟨p, hp, hσ, -, hr⟩ := hz ⟨v, hv⟩
    have hss : sA ⟨v, hv⟩ = s := eq_of_mem_of_mem (hsA ⟨v, hv⟩).1 hs
    exact ⟨p, hp, hσ.trans hss, fun x hx => hss ▸ hr x hx⟩
  choose ce hce using hce
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  -- the vertices on the darts
  let Q : DartVertex hN hX → W → Prop := fun x z =>
    ∃ h, ∃ hh : h ∈ bigCycles N, ∃ a, DartAt hN hX (cd h hh).cv a x ∧ z = (cd h hh).c.getVert a
  refine ⟨fun x => if hx : ∃ z, Q x z then hx.choose else
    Sum.elim (fun u => if hu : ∀ w, ¬ (DG.CB N).Adj u w then ce u hu else lab x₀) (fun _ => lab x₀) x,
    fun h hh a x hx => ?_, fun u hu => ?_⟩
  · have hQ : ∃ z, Q x z := ⟨_, h, hh, a, hx, rfl⟩
    dsimp only
    rw [dite_eq_left hQ]
    obtain ⟨h', hh', a', hx', he⟩ := hQ.choose_spec
    rw [he]
    obtain rfl : h' = h := eq_of_dartAt hN hBin hLevel hX cd hcd hx' hx
    have hsp := hcd h' hh'
    obtain rfl : a' = a := hx'.eq_pos hN hBin hLevel hX hsp.minus hsp.size hsp.four hsp.order hsp.cv_eq hx
    rfl
  · have hQ : ¬ ∃ z, Q (Sum.inl u) z := fun ⟨_, _, _, _, hx, _⟩ =>
      not_dartAt_inl hN hBin hLevel hX cd hcd hu hx
    dsimp only
    rw [dite_eq_right hQ, Sum.elim_inl, dite_eq_left hu]
    exact hce u hu

end Exists

/-! ### The isomorphism -/

/-- **A map onto the frontier vertices matching the edges gives the isomorphism** with the boundary of the outer face:
the map is onto the frontier vertices, the boundary being connected (`SimpleGraph.PlaneDrawing.boundary_connected`) and
every frontier edge at an image being the image of an edge. -/
theorem exists_iso_of_map {W U : Type*} [Finite W] {G : SimpleGraph W} {D : G.PlaneDrawing} (hG : G.Connected)
    {K : SimpleGraph U} [Nonempty U] (ψ : U → W) (hinj : Function.Injective ψ)
    (hfront : ∀ x, ψ x ∈ D.frontierVerts) (hadj : ∀ x y, K.Adj x y → s(ψ x, ψ y) ∈ D.frontierEdges)
    (hadj' : ∀ x z, s(ψ x, z) ∈ D.frontierEdges → ∃ y, ψ y = z ∧ K.Adj x y) :
    ∃ φ : (D.boundary D.outerFace).coe ≃g K, ∀ x (hx : ψ x ∈ (D.boundary D.outerFace).verts), φ ⟨ψ x, hx⟩ = x := by
  set B := D.boundary D.outerFace with hB
  have hBadj : ∀ a b, B.Adj a b ↔ s(a, b) ∈ D.frontierEdges := fun a b => by
    rw [SimpleGraph.PlaneDrawing.frontierEdges_eq_edgeSet_boundary]
    rfl
  -- the map is onto the frontier vertices
  have hsurj : ∀ z : B.verts, ∃ x, ψ x = z.1 := by
    intro z
    obtain ⟨x₀⟩ := ‹Nonempty U›
    have hBc := D.boundary_connected hG D.outerFace_mem_faces
    obtain ⟨p⟩ := hBc.coe.preconnected ⟨ψ x₀, hfront x₀⟩ z
    suffices ∀ (a b : B.verts) (q : B.coe.Walk a b), (∃ x, ψ x = a.1) → ∃ x, ψ x = b.1 from
      this _ _ p ⟨x₀, rfl⟩
    intro a b q
    induction q with
    | nil => exact id
    | cons hab q ih =>
      rintro ⟨x, hx⟩
      apply ih
      obtain ⟨y, hy, -⟩ := hadj' x _ (by rw [hx]; exact (hBadj _ _).1 hab)
      exact ⟨y, hy⟩
  let e : U ≃ B.verts := Equiv.ofBijective (fun x => ⟨ψ x, hfront x⟩)
    ⟨fun x y h => hinj (congrArg Subtype.val h), fun z => by
      obtain ⟨x, hx⟩ := hsurj z
      exact ⟨x, Subtype.ext hx⟩⟩
  let iso : K ≃g B.coe := ⟨e, fun {x y} => by
    show B.Adj (ψ x) (ψ y) ↔ K.Adj x y
    rw [hBadj]
    refine ⟨fun h => ?_, hadj x y⟩
    obtain ⟨y', hy', hxy'⟩ := hadj' x _ h
    rwa [← hinj hy']⟩
  refine ⟨iso.symm, fun x hx => ?_⟩
  rw [RelIso.symm_apply_eq]
  rfl

end Nanuq.T34
