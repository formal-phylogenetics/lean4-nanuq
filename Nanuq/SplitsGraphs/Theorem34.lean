module

public import Nanuq.SplitsGraphs.DartGraph
public import Nanuq.SplitsGraphs.Theorem34.Bridges
public import Nanuq.SplitsGraphs.Theorem34.Classes
public import Nanuq.SplitsGraphs.Theorem34.Frontier
public import Nanuq.SplitsGraphs.Theorem34.Corners
public import Nanuq.SplitsGraphs.Theorem34.ContractedSides
public import Nanuq.SplitsGraphs.Theorem34.AssemblyProfile
public import Nanuq.SplitsGraphs.Theorem34.AssemblyDart
public import Nanuq.SplitsGraphs.Theorem34.AssemblyMap
public import Nanuq.SplitsGraphs.Theorem34.AssemblyIso

/-!
# Reading `N⁻` off the frontier: Theorem 34

* `theorem34_blobs`: the step of the proof of Theorem 34 matching the blobs of a frontier-minimal splits graph with the
  cycles of `N⁻` of size at least 4 (lines 1584-1600).
* `theorem34`: **Theorem 34** (`thm:splitsgraphinterp`), on the graph `dartGraph` of `Nanuq/SplitsGraphs/DartGraph.lean`.

The steps of the proofs are in `Nanuq/SplitsGraphs/Theorem34/`: `Bridges.lean` on the colour classes and the bridges
of a splits graph, `Classes.lean` on the cut splits, the cycle splits and the blocks of a cycle, `Frontier.lean` on the
frontier of the blob of a cycle, `Corners.lean` on its corners, `ContractedSides.lean` on the sides of the edges of
`N_c^u`, `AssemblyProfile.lean` on the vertices of a splits graph at its bridges, `AssemblyDart.lean` on the darts of
`dartGraph`, `AssemblyMap.lean` on the data of the cycles and the stars of cut splits, and `AssemblyIso.lean` on the
map from `dartGraph` to the frontier and the isomorphism.

## Representations

* **The frontier of a splits graph is the boundary of the outer face**, `D.boundary D.outerFace`: its vertices are the
  frontier vertices and its edges the frontier edges (`SimpleGraph.PlaneDrawing.frontierEdges_eq_edgeSet_boundary`).
  Theorem 34 is a label-preserving isomorphism of this graph with `dartGraph`.

## Figure 6

Figure 6 (`cl:fig-nanuq`, lines 1615-1628) draws a network with a 4-cycle, a 5-cycle and a 6-cycle, and its
frontier-minimal splits graph with "a 4-cycle, a 5-dart, and a 6-dart, arising from the 4-, 5-, and 6-cycles of `N⁻`".
The network is the one of Table 1 (lines 2148-2167), in extended Newick; the claim is Theorem 34 on it, in
`Nanuq/SplitsGraphs/Figure6.lean`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {V E : Type*} [Fintype V] [Fintype E]

/-! ### Theorem 34 -/

/-! ### Blobs -/

section Blobs

variable {W : Type*} {G : SimpleGraph W}

/-- Being in one blob is symmetric. -/
private theorem T34.inSameBlob_symm {e f : Sym2 W} (hef : InSameBlob G e f) : InSameBlob G f e := by
  have hs : ∀ {e f : Sym2 W}, OnCommonCycle G e f → OnCommonCycle G f e :=
    fun ⟨u, c, hc, he, hf⟩ => ⟨u, c, hc, hf, he⟩
  induction hef with
  | single h => exact .single (hs h)
  | tail _ h ih => exact Relation.TransGen.head (hs h) ih

end Blobs

variable {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)

include hN hBin hLevel in
/-- **The blobs of a frontier-minimal splits graph for `𝒮(N⁻)`**, the step of the proof of Theorem 34 (lines
1584-1600): a frontier edge is in a blob exactly when its colour is a cycle split of a cycle of size at least `4`, and
two such frontier edges are in the same blob exactly when their colours are cycle splits of the same cycle: "This
establishes a one-to-one correspondence between cycles in `N⁻` and blobs in `G`, according to the coloring of frontier
edges".

The paper's argument, with the identification of the trees of blobs (Corollary 31) taken through its ingredients,
Lemma 26 and Proposition 30 (1) (see `theorem34`): by Lemma 26 the cut splits are `S_c` and the cycle splits `S_i`
(`Nanuq.T34.mem_compatibleSplits_iff`, `Nanuq.T34.mem_incompatibleSplits_iff`), so Proposition 30 puts the frontier
edges of cut splits in no blob and those of cycle splits in blobs; two cycle splits of one cycle have their frontier
edges in one blob, "since Lemma 32 shows two such cycle splits are either incompatible, or both incompatible with a
third". Departure from the paper: that reason is false as printed, and the step holds through the connectedness of the
incompatibility graph on the splits of one cycle (`rel_of_isCycleSplitAt`), as in `lemma33`. The tree of blobs
separates the cycles. For two cycles `C ≠ C'`, the splits of `C'` are compatible with those of `C` (Lemma 32), so a
split of `C'` has a side inside a block `X_k` of `C` (`Nanuq.T34.exists_subset_block`); `X_k | X ∖ X_k` is the split of
the cut edge leaving `C` at the attachment of `X_k`, an edge of the tree of blobs, and colours a single frontier edge, a
bridge of `G` (`isBridge_of_frontier_eq_singleton`); the splits of `C` have a side outside `X_k`
(`Nanuq.T34.exists_isCutSplit_block`).
An edge `uv` of a splits graph joins the two parts left by deleting its colour class
(`Nanuq.T34.not_reachable_deleteEdges`), so the edges of a colour with a side inside a side `A` of the bridge lie on the
side of the bridge holding `A` (`Nanuq.T34.exists_reachable_of_subset`), and the edges of one blob lie on one side
(`Nanuq.T34.reachable_of_inSameBlob`). -/
theorem theorem34_blobs {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X} {lab : X → W}
    {D : G.PlaneDrawing} (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) :
    ∀ e ∈ D.frontierEdges, (InBlob G e ↔ ∃ h ∈ bigCycles N, IsCycleSplitAt N h (σ e)) ∧
      ∀ f ∈ D.frontierEdges, InBlob G e → InBlob G f →
        (InSameBlob G e f ↔ ∃ h ∈ bigCycles N, IsCycleSplitAt N h (σ e) ∧ IsCycleSplitAt N h (σ f)) := by
  have hS := corollary16 hN hBin hLevel
  have hP := proposition30 hS hmin
  have hnet := hmin.1.splitNetwork
  set S := (minusSplits N : Set (Split X))
  have hcol : ∀ e ∈ D.frontierEdges, σ e ∈ S := fun e he => T34.color_mem hnet he.1
  have hcut := T34.mem_compatibleSplits_iff hN hBin hLevel
  have hcyc := T34.mem_incompatibleSplits_iff hN hBin hLevel
  have hdisj : ∀ s, s ∈ compatibleSplits S → s ∉ incompatibleSplits S :=
    fun s ⟨_, hall⟩ ⟨_, t, ht, hnc⟩ => hnc (hall t ht)
  -- by Proposition 30, a frontier edge is in a blob exactly when its colour is in `S_i`
  have hinb : ∀ e ∈ D.frontierEdges, InBlob G e ↔ σ e ∈ incompatibleSplits S := by
    intro e he
    constructor
    · intro hb
      by_contra hni
      have hc : σ e ∈ compatibleSplits S := ⟨hcol e he, fun t ht => by
        by_contra hnc
        exact hni ⟨hcol e he, t, ht, hnc⟩⟩
      obtain ⟨e₀, he₀, hnb⟩ := hP.compatible _ hc
      have : e ∈ ({e₀} : Set (Sym2 W)) := he₀ ▸ ⟨he, rfl⟩
      exact hnb (Set.mem_singleton_iff.1 this ▸ hb)
    · intro hi
      exact T34.inBlob_of_inSameBlob ((hP.incompatible _ hi).2 e he rfl e he rfl)
  intro e he
  refine ⟨(hinb e he).trans (hcyc _), fun f hf heb hfb => ⟨fun hef => ?_, fun ⟨h, hh, hse, hsf⟩ => ?_⟩⟩
  · -- the tree of blobs separates the cycles
    obtain ⟨h, hh, hse⟩ := (hcyc _).1 ((hinb e he).1 heb)
    obtain ⟨h', hh', hsf⟩ := (hcyc _).1 ((hinb f hf).1 hfb)
    by_contra hno
    have hnf : ¬ IsCycleSplitAt N h (σ f) := fun hf' => hno ⟨h, hh, hse, hf'⟩
    obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
    obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
    have h4' : 4 ≤ m := hm ▸ h4
    -- the colour of `f` has a side inside a block `X_k` of the cycle of `h`
    obtain ⟨k, D₁, hD₁, hD₁k⟩ := T34.exists_subset_block hN hBin hLevel hC hm h4' hO (s' := σ f)
      fun s hs => (lemma32_compatible hN hBin hLevel hC hm h4' hO).2.2.2 s (σ f) hs (hcol f hf) hnf
    -- `X_k | X ∖ X_k` is a cut split, the colour of a bridge
    obtain ⟨sc, hkc, hsc, hside⟩ := T34.exists_isCutSplit_block hN hBin hLevel hC hm h4' hO k
    obtain ⟨D₂, hD₂, hD₂k⟩ := hside _ hse
    have hscc := (hcut sc).2 hsc
    obtain ⟨eb, heb₀, -⟩ := hP.compatible _ hscc
    obtain ⟨hbr, hcls⟩ := isBridge_of_frontier_eq_singleton hmin.1 hscc.1 heb₀
    have hebm : eb ∈ G.edgeSet ∧ σ eb = sc := by
      have : eb ∈ ({eb} : Set (Sym2 W)) := rfl
      rw [← hcls] at this
      exact this
    have hbS : ∀ e' ∈ G.edgeSet, σ e' = σ eb → e' = eb := fun e' he' hσ => by
      have : e' ∈ {f | f ∈ G.edgeSet ∧ σ f = sc} := ⟨he', hσ.trans hebm.2⟩
      rwa [hcls] at this
    have hσb : σ eb ∈ S := T34.color_mem hnet hebm.1
    have hne : ∀ s ∈ incompatibleSplits S, s ≠ σ eb := fun s hs hseq =>
      hdisj _ hscc (hebm.2 ▸ hseq ▸ hs)
    -- the edges `e` and `f` are on the two sides of the bridge
    induction e using Sym2.ind with
    | _ u v =>
    induction f using Sym2.ind with
    | _ u' v' =>
    obtain ⟨a, ha, hra⟩ := T34.exists_reachable_of_subset hnet hebm.1 hbS (hcol _ he)
      (hne _ ((hinb _ he).1 heb)) (hebm.2 ▸ T34.compl_mem_val hkc) hD₂ hD₂k he.1 rfl
    obtain ⟨a', ha', hra'⟩ := T34.exists_reachable_of_subset hnet hebm.1 hbS (hcol _ hf)
      (hne _ ((hinb _ hf).1 hfb)) (hebm.2 ▸ hkc) hD₁ hD₁k hf.1 rfl
    have hj := (T34.reachable_of_inSameBlob hbr hef ⟨u, Sym2.mem_mk_left _ _, hra⟩ u'
      (Sym2.mem_mk_left _ _)).trans hra'.symm
    rw [← T34.deleteEdges_eq_of_unique hbS, T34.reachable_iff hnet hσb (hebm.2 ▸ hkc)] at hj
    exact mem_compl.1 ha (hj.2 ha')
  · -- the incompatibility graph on the splits of one cycle is connected
    obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
    obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
    have hmem : ∀ s, IsCycleSplitAt N h s → s ∈ incompatibleSplits S := fun s hs => (hcyc s).2 ⟨h, hh, hs⟩
    refine rel_of_isCycleSplitAt hN hBin hLevel hC hm (hm ▸ h4) hO
      (fun s s' => ∀ e ∈ D.frontierEdges, σ e = s → ∀ f ∈ D.frontierEdges, σ f = s' → InSameBlob G e f)
      (fun s s' hR e he hes f hf hfs => T34.inSameBlob_symm (hR f hf hfs e he hes))
      (fun s s' s'' hs' hR hR' e he hes f hf hfs => ?_)
      (fun s s' hs hs' hnc => hP.pair s (hmem s hs) s' (hmem s' hs') hnc) hse hsf e he rfl f hf rfl
    obtain ⟨g, hg, hgs⟩ : ∃ g ∈ D.frontierEdges, σ g = s' := by
      have h2 := (hP.incompatible _ (hmem s' hs')).1
      obtain ⟨g, hg⟩ := Set.nonempty_of_ncard_ne_zero (s := {f | f ∈ D.frontierEdges ∧ σ f = s'}) (by omega)
      exact ⟨g, hg.1, hg.2⟩
    exact (hR e he hes g hg hgs).trans (hR' g hg hgs f hf hfs)

include hBin hLevel in
/-- **Theorem 34** (`thm:splitsgraphinterp`): "Given a level-1 unrooted network `N⁻`, the frontier of any
frontier-minimal splits graph for `𝒮(N⁻)` is the graph obtained from `N⁻` by the following steps: 1. Contract any 2- and
3-cycles, 2. Undirect the hybrid edges in any 4-cycles, 3. Replace any `m`-cycle, `m ≥ 5`, with the frontier of an
`m`-dart so that the point is at the hybrid node and with the `m` cut edges incident to the cycle connected to the
corners of the dart in the same circular ordering as in the cycle" (lines 1566-1574): the boundary of the outer face is
isomorphic to `dartGraph`, by an isomorphism sending the vertex labelled by each taxon to its leaf. Correction of the
statement: `dartGraph` is built on `N_c^u`, which also suppresses the vertex of degree two that the contraction of a
2-cycle leaves, as Lemma 25's `N_c⁻` does (lines 1242-1244); the two edges at that vertex have one split, which the
frontier colours once (`Nanuq/SplitsGraphs/DartGraph.lean`, "Representations").

The paper's proof (lines 1577-1613): "By Lemma 25, we may assume `N⁻` has no 2- or 3-cycles"; "the tree of blobs of
`N⁻` and the tree of blobs of `G` are isomorphic, so we identify them" (Corollary 31); the blobs of `G` with frontier
edges match the cycles of size at least `4` (`theorem34_blobs`), and "contracting all edges of `G` not labeled by
splits associated to `C` preserves the frontier of the blob of `G` corresponding to `C`", a frontier-minimal splits
graph for `𝒮(C)`, whose frontier is that of an `m`-dart with the corners `X_0, …, X_{m-1}` in the order of the cycle,
the point at the hybrid node (Lemma 33, `Nanuq.T34.exists_isDartFrontier`). "Thus both `C` in `N⁻` and the blob of `G`
associated to `C` must map to the same multifurcation in the tree of blobs, and the frontier of `G` must have the form
described."

Departure from the paper: the proof uses neither Lemma 25 nor Corollary 31. The reduction "we may assume `N⁻` has no
2- or 3-cycles" would replace `N` by `N_c⁻` (`contractedMinus`), a semidirected network and not a `RootedNetwork`, on
which Lemma 26, Lemma 32 and the cycles of `N⁻` are not stated; so the proof keeps `N`, works with its cycles of size at
least `4` (`bigCycles`), and reads the bridges of `N_c^u` as cut splits of `N`: the bridges of `G` are those of the cut
splits, the far sides of the bridges of `N_c^u` (`Nanuq.T34.exists_isCutSplit_farSide`). Corollary 31's statement, that
the two trees of blobs have the same sides, does not say which bridge of `G` carries which split, so the proof uses its
two ingredients: by Lemma 26 the cut splits are `S_c` (`Nanuq.T34.mem_compatibleSplits_iff`), and by Proposition 30 (1)
each colours a single frontier edge, a bridge of `G` and the only edge of its colour
(`isBridge_of_frontier_eq_singleton`).

The isomorphism read off this identification is the formalization's. A vertex of `N_c^u` off the cycles goes to the
common end of the bridges of the cut splits of its edges (`Nanuq.T34.exists_common_end`), and the dart of a cycle goes
to the frontier of its blob, position by position (`Nanuq.T34.exists_dartMap`). The map keeps the sides of the bridges
of `N_c^u` (`Nanuq.T34.DartMap.reachable_of_reachable`), so it is injective (`Nanuq.T34.DartMap.injective`); it sends
the edges of `dartGraph` to frontier edges (`Nanuq.T34.DartMap.mem_frontierEdges`), and every frontier edge at an
image, a bridge or an edge of the frontier of a blob (`Nanuq.T34.mem_frontierEdges_cases`), is the image of an edge
(`Nanuq.T34.DartMap.exists_adj`). The boundary of the outer face is connected, so the map is onto its vertices
(`Nanuq.T34.exists_iso_of_map`). -/
theorem theorem34 (hX : 2 ≤ Fintype.card X) {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X}
    {lab : X → W} {D : G.PlaneDrawing} (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) :
    ∃ φ : (D.boundary D.outerFace).coe ≃g dartGraph hN hX,
      ∀ x (hx : lab x ∈ (D.boundary D.outerFace).verts), φ ⟨lab x, hx⟩ = dartLeaf hN hX x := by
  -- the data of the cycles of size at least `4`: their attachments in order, and the frontiers of their blobs
  have hcd : ∀ h, h ∈ bigCycles N → ∃ cd : T34.CycleDart N G, cd.Spec σ lab D h :=
    fun h hh => T34.exists_cycleDart hN hBin hLevel hmin hh
  choose cd hcd using hcd
  -- the map from `dartGraph` to `G`
  obtain ⟨ψ, hψ₁, hψ₂⟩ := T34.exists_dartMap hN hBin hLevel hX hmin cd hcd
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty (DartVertex hN hX) := ⟨dartLeaf hN hX x₀⟩
  obtain ⟨φ, hφ⟩ := T34.exists_iso_of_map hmin.1.splitNetwork.connected ψ
    (T34.DartMap.injective hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂)
    (T34.DartMap.mem_frontierVerts hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂)
    (fun x y h => T34.DartMap.mem_frontierEdges hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ h)
    (fun x z h => T34.DartMap.exists_adj hN hBin hLevel hX hmin cd hcd ψ hψ₁ hψ₂ h)
  refine ⟨φ, fun x hx => ?_⟩
  have hleaf : ψ (dartLeaf hN hX x) = lab x := T34.DartMap.leaf hN hBin hLevel hX hmin cd hcd ψ hψ₂ x
  have := hφ (dartLeaf hN hX x) (hleaf ▸ hx)
  convert this using 2
  exact Subtype.ext hleaf.symm

end Nanuq
