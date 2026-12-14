module

public import Nanuq.SplitsGraphs.Proposition30
public import Nanuq.SplitsGraphs.NetworkSplits
public import Nanuq.SplitSystems.Circular

/-!
# The tree of blobs: Corollary 31

* `graphTreeOfBlobs_eq_of_isFrontierMinimal`: the tree of blobs of a frontier-minimal splits graph for a circular system
  `S` has the splits `S_c`.
* `treeOfBlobs_eq_compatibleSplits`: the tree of blobs of `N⁻` has the splits of `𝒮(N⁻)` compatible with all others.
* `corollary31`: **Corollary 31** (`lem:treeofblobs`).

The trees are compared by the sides of their splits (`Nanuq/SplitsGraphs/PlaneSplitsGraph.lean`, "Representations"), as
the paper's proof does: "The tree of blobs of `N⁻` displays precisely those splits associated to cut edges of `N⁻`. By
Lemma 26, these are precisely the splits compatible with all others in `𝒮(N⁻)`, and by Proposition 30, the tree of blobs
of a frontier-minimal splits graph displays the same set" (lines 1453-1457).
-/

@[expose] public noncomputable section

open Phylogenetics Finset
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Sides of splits and bridges -/

/-- A split is the pair of a side and its complement. -/
private theorem C31.val_eq {s : Split X} {A : Finset X} (hA : A ∈ s.val) : s.val = {A, Aᶜ} := by
  obtain ⟨B, -, -, hs⟩ := s.property
  rw [hs] at hA ⊢
  rcases mem_insert.1 hA with rfl | h
  · rfl
  · rw [mem_singleton.1 h, compl_compl, pair_comm]

/-- The sides of a split are a side and its complement. -/
private theorem C31.mem_iff {s : Split X} {A C : Finset X} (hA : A ∈ s.val) : C ∈ s.val ↔ C = A ∨ C = Aᶜ := by
  rw [C31.val_eq hA, mem_insert, mem_singleton]

/-- The sides of a split are nonempty. -/
private theorem C31.nonempty {s : Split X} {A : Finset X} (hA : A ∈ s.val) : A.Nonempty := by
  obtain ⟨A₀, h₁, h₂, hs⟩ := s.property
  rw [hs] at hA
  rcases mem_insert.1 hA with rfl | hA
  · exact h₁
  · rw [mem_singleton.1 hA]
    exact h₂

/-- The complement of a side is a side. -/
private theorem C31.compl_mem {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val :=
  (C31.mem_iff hA).2 (Or.inr rfl)

/-- Without the edge `uv`, every vertex of a connected graph is reachable from `u` or from `v`. -/
private theorem C31.reachable_or {W : Type*} {G : SimpleGraph W} (hG : G.Connected) {u v : W} (w : W) :
    (G.deleteEdges {s(u, v)}).Reachable u w ∨ (G.deleteEdges {s(u, v)}).Reachable v w := by
  obtain ⟨q⟩ := hG.preconnected u w
  suffices ∀ x (p : G.Walk x w), ((G.deleteEdges {s(u, v)}).Reachable u x ∨
      (G.deleteEdges {s(u, v)}).Reachable v x) →
      (G.deleteEdges {s(u, v)}).Reachable u w ∨ (G.deleteEdges {s(u, v)}).Reachable v w from
    this u q (Or.inl .rfl)
  intro x p
  clear q
  induction p with
  | nil => exact id
  | @cons x y z hxy p ih =>
    intro hx
    apply ih
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have hadj : (G.deleteEdges {s(u, v)}).Adj x y := SimpleGraph.deleteEdges_adj.2 ⟨hxy, he⟩
      exact hx.imp (fun h => h.trans hadj.reachable) (fun h => h.trans hadj.reachable)

/-- The colours of the edges of an outer-labelled planar splits graph on `S` are in `S`. -/
private theorem C31.color_mem {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing} (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D)
    {e : Sym2 W} (he : e ∈ G.edgeSet) : σ e ∈ S := by
  obtain ⟨s, hs, hse⟩ := h.splitNetwork.colors e he
  rwa [show σ e = s from splitToHRS.injective hse.symm]

/-- Deleting the edges of the colour `s ∈ S` leaves the labels of one side of `s` in one component and those of the
other in another. -/
private theorem C31.separates {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing} (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D)
    {s : Split X} (hs : s ∈ S) :
    ∃ A ∈ s.val, ∀ x y, (G.deleteEdges {e | σ e = s}).Reachable (lab x) (lab y) ↔ (x ∈ A ↔ y ∈ A) := by
  obtain ⟨A, hA, hsep⟩ := h.splitNetwork.separates (splitToHRS s) ⟨s, hs, rfl⟩
  refine ⟨A, hA, fun x y => ?_⟩
  rw [← hsep x y]
  simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

/-- **The side of an edge alone in its colour class**: if `uv` is the only edge of its colour, the taxa whose labels
`u` reaches without it are a side of its colour. -/
private theorem C31.mem_val_of_unique {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing} (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D)
    {u v : W} (hadj : G.Adj u v) (hcls : ∀ f ∈ G.edgeSet, σ f = σ s(u, v) → f = s(u, v)) :
    (univ.filter fun x => (G.deleteEdges {s(u, v)}).Reachable u (lab x)) ∈ (σ s(u, v)).val := by
  have hs : σ s(u, v) ∈ S := C31.color_mem h hadj
  have hdel : G.deleteEdges {e | σ e = σ s(u, v)} = G.deleteEdges {s(u, v)} := by
    rw [SimpleGraph.deleteEdges_eq_inter_edgeSet, SimpleGraph.deleteEdges_eq_inter_edgeSet {s(u, v)}]
    congr 1
    ext f
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hf, he⟩ => ⟨hcls f he hf, he⟩, fun ⟨hf, he⟩ => ⟨hf ▸ rfl, he⟩⟩
  obtain ⟨A, hA, hsep⟩ := C31.separates h hs
  rw [hdel] at hsep
  set G' := G.deleteEdges {s(u, v)}
  have hor := C31.reachable_or h.splitNetwork.connected (u := u) (v := v)
  -- some label is reachable from `u`, else all labels would be reachable from `v`, on one side of `s`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, G'.Reachable u (lab x₀) := by
    by_contra! hno
    obtain ⟨y, hy⟩ := C31.nonempty hA
    obtain ⟨z, hz⟩ := C31.nonempty (C31.compl_mem hA)
    have hyz : G'.Reachable (lab y) (lab z) :=
      ((hor (lab y)).resolve_left (hno y)).symm.trans ((hor (lab z)).resolve_left (hno z))
    exact (mem_compl.1 hz) (((hsep y z).1 hyz).1 hy)
  have hkey : ∀ x, G'.Reachable u (lab x) ↔ (x₀ ∈ A ↔ x ∈ A) := fun x => by
    rw [← hsep]
    exact ⟨fun hx => hx₀.symm.trans hx, fun hx => hx₀.trans hx⟩
  by_cases hx₀A : x₀ ∈ A
  · convert hA using 1
    ext x
    simp [hkey, hx₀A]
  · convert C31.compl_mem hA using 1
    ext x
    simp [hkey, hx₀A]

/-- The bridges of a frontier-minimal splits graph for a circular system `S` carry the splits of `S_c`: each colours one
frontier edge, a bridge (Proposition 30 (1)), and the colour of a bridge is in `S_c`
(`mem_compatibleSplits_of_isBridge`), its two sides being the components it leaves
(`isBridge_of_frontier_eq_singleton`). -/
theorem graphTreeOfBlobs_eq_of_isFrontierMinimal {W : Type*} [Finite W] {S : Set (Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Split X} {lab : X → W} {D : G.PlaneDrawing} (hS : IsCircular S)
    (hmin : IsFrontierMinimal S G σ lab D) :
    graphTreeOfBlobs G lab = univ.filter fun A => ∃ s ∈ compatibleSplits S, A ∈ s.val := by
  have hO := hmin.1
  have hP := proposition30 hS hmin
  -- the colour of a bridge, in `S_c`, colours no other edge
  have hcls : ∀ s ∈ compatibleSplits S, ∃ u v, G.Adj u v ∧ G.IsBridge s(u, v) ∧ σ s(u, v) = s ∧
      ∀ f ∈ G.edgeSet, σ f = s → f = s(u, v) := fun s hs => by
    obtain ⟨e, he, -⟩ := hP.compatible s hs
    obtain ⟨hbr, hset⟩ := isBridge_of_frontier_eq_singleton hO hs.1 he
    have hemem : e ∈ {f | f ∈ G.edgeSet ∧ σ f = s} := hset ▸ rfl
    induction e using Sym2.ind with
    | h u v =>
      refine ⟨u, v, hemem.1, hbr, hemem.2, fun f hf hfs => ?_⟩
      have : f ∈ {f | f ∈ G.edgeSet ∧ σ f = s} := ⟨hf, hfs⟩
      rwa [hset] at this
  ext A
  simp only [graphTreeOfBlobs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, -, u, v, hadj, hbr, hA⟩
    have hc := mem_compatibleSplits_of_isBridge hO hadj hbr
    obtain ⟨u', v', -, -, -, hcl'⟩ := hcls _ hc
    have huv : s(u', v') = s(u, v) := (hcl' _ hadj rfl).symm
    refine ⟨_, hc, ?_⟩
    convert C31.mem_val_of_unique hO hadj fun f hf hfs => (hcl' f hf hfs).trans huv using 1
    ext x
    simp [hA]
  · rintro ⟨s, hs, hA⟩
    obtain ⟨u, v, hadj, hbr, rfl, hcl⟩ := hcls s hs
    refine ⟨C31.nonempty hA, C31.nonempty (C31.compl_mem hA), ?_⟩
    have h₀ := C31.mem_val_of_unique hO hadj fun f hf hfs => hcl f hf hfs
    rcases (C31.mem_iff h₀).1 hA with rfl | rfl
    · exact ⟨u, v, hadj, hbr, fun x => by simp⟩
    · have hvu : s(v, u) = s(u, v) := Sym2.eq_swap
      refine ⟨v, u, hadj.symm, hvu ▸ hbr, fun x => ?_⟩
      rw [hvu]
      simp only [mem_compl, mem_filter, mem_univ, true_and]
      have hnr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := SimpleGraph.isBridge_iff.1 hbr
      rcases C31.reachable_or hO.splitNetwork.connected (u := u) (v := v) (lab x) with h' | h'
      · exact ⟨fun hn => absurd h' hn, fun hv => absurd (h'.trans hv.symm) hnr⟩
      · exact ⟨fun _ => h', fun hv hu => hnr (hu.trans hv.symm)⟩

/-- The tree of blobs of `N⁻` has the splits of the cut edges of `N⁻`, which are the splits of `𝒮(N⁻)` compatible with
all others (Lemma 26, `lemma26`, `isCutSplit_iff`). -/
theorem treeOfBlobs_eq_compatibleSplits {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
    (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) :
    treeOfBlobs N = univ.filter fun A => ∃ s ∈ compatibleSplits (minusSplits N : Set (Split X)), A ∈ s.val := by
  ext A
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hA
    obtain ⟨h₁, h₂, -⟩ := (mem_filter.1 hA).2
    let s : Split X := ⟨{A, Aᶜ}, A, h₁, h₂, rfl⟩
    have hAs : A ∈ s.val := mem_insert_self _ _
    -- the split of a cut edge, a split of the tree of blobs
    have hsT : s ∈ splitsOf (treeOfBlobs N) := mem_filter.2 ⟨mem_univ _, A, hAs, hA⟩
    have hsN : s ∈ minusSplits N :=
      mem_minusSplits_of_isCycleSplit_or_isCutSplit (Or.inr ((isCutSplit_iff hN hBin hLevel s).2 hsT))
    -- it is on every tree of the grove, so compatible with all others (Lemma 26)
    have hall : ∀ T ∈ grove N, s ∈ splitsOf T := fun T hT => by
      obtain ⟨c, -, rfl⟩ := mem_image.1 hT
      have : Nonempty X := ⟨h₁.choose⟩
      exact mem_filter.2 ⟨mem_univ _, A, hAs, RootedNetwork.treeOfBlobs_subset_displayedSides hN c hA⟩
    exact ⟨s, ⟨hsN, ((lemma26 hN hBin hLevel hsN).out 1 3).1 hall⟩, hAs⟩
  · rintro ⟨s, ⟨hsN, hcomp⟩, hAs⟩
    -- a split compatible with all others is the split of a cut edge (Lemma 26)
    obtain ⟨c⟩ := nonempty_parentChoice hN
    have h2 : ∀ c : N.ParentChoice, IsCutEdgeOf N c s := ((lemma26 hN hBin hLevel hsN).out 3 2).1 hcomp
    have hcut : IsCutSplit N s := ⟨c, h2 c⟩
    obtain ⟨B, hBs, hB⟩ := (mem_filter.1 ((isCutSplit_iff hN hBin hLevel s).1 hcut)).2
    rcases (C31.mem_iff hBs).1 hAs with rfl | rfl
    · exact hB
    · exact (RootedNetwork.isUnrootedTree_treeOfBlobs hN).compl_mem hB

/-- **Corollary 31** (`lem:treeofblobs`): "The tree of blobs of a level-1 network `N⁻` is isomorphic to the tree of
blobs of a frontier-minimal splits graph for `𝒮(N⁻)`" (lines 1448-1450): they have the same splits. `𝒮(N⁻)` is circular
(Corollary 16, `corollary16`).

"Isomorphic" is read as "with the same splits": the trees of blobs are given by the sides of their splits
(`Nanuq/SplitsGraphs/PlaneSplitsGraph.lean`, "Representations"). The step from the same splits to an isomorphism, that
the tree of blobs of a splits graph is a phylogenetic `X`-tree and that an `X`-tree is determined by its splits
(Buneman's splits-equivalence theorem), is argued there in prose only. -/
theorem corollary31 {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X} (hN : N.IsPhylogenetic)
    (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {W : Type*} [Finite W] {G : SimpleGraph W} {σ : Sym2 W → Split X}
    {lab : X → W} {D : G.PlaneDrawing} (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D) :
    graphTreeOfBlobs G lab = treeOfBlobs N := by
  rw [graphTreeOfBlobs_eq_of_isFrontierMinimal (corollary16 hN hBin hLevel) hmin,
    treeOfBlobs_eq_compatibleSplits hN hBin hLevel]

end Nanuq
