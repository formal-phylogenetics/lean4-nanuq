module

public import Nanuq.SplitsGraphs.Theorem34.AssemblyDart
public import Nanuq.SplitsGraphs.Theorem34.AssemblyProfile

/-!
# Theorem 34: the data of the cycles, and the stars of cut splits

Facts for the assembly of the proof of Theorem 34 (lines 1577-1613), the map from `dartGraph` to a frontier-minimal
splits graph `G` for `𝒮(N⁻)` (`Nanuq/SplitsGraphs/Theorem34/AssemblyIso.lean`). "By Corollary 31, the tree of blobs of
`N⁻` and the tree of blobs of `G` are isomorphic, so we identify them". The formalization identifies them through the
cut splits, from the ingredients of Corollary 31 (see `Nanuq.theorem34`): a vertex of `N_c^u` off the cycles matches the
common end of the bridges of the cut splits of its edges, which form a star. "This establishes a one-to-one
correspondence between cycles in `N⁻` and blobs in `G`": the dart of a cycle `C` of size `m ≥ 4` matches the frontier
`Z_C` of the blob of `C`, "an `m`-dart" with its corners in the order of `C` (`Nanuq.T34.exists_isDartFrontier`).

* `Nanuq.T34.cycle_getVert_eq_iff`, `Nanuq.T34.mem_edges_getVert_succ`, `Nanuq.T34.eq_of_mem_edges`: the positions along
  a cycle before its end are distinct vertices, and the edges of the cycle join consecutive positions.
* `Nanuq.T34.subset_or_disjoint_of_isCutSplit`, `Nanuq.T34.exists_star`: **the far sides of the edges at a vertex of
  `N_c^u` off the cycles form a star of cut splits**: they are disjoint sides of cut splits, and every split of `𝒮(N⁻)`
  has a side inside one of them, being compatible with the cut splits.
* `Nanuq.T34.CycleDart`, `Nanuq.T34.CycleDart.Spec`, `Nanuq.T34.exists_cycleDart`: the data of a cycle of size at least
  `4`: its attachments in order around it, and the frontier of its blob with its corners.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.T34

/-! ### Cycles of a graph -/

section Walk

variable {W : Type*} {G : SimpleGraph W} {u : W} {c : G.Walk u u}

/-- The positions along a cycle before its end are distinct vertices. -/
theorem cycle_getVert_eq_iff (hc : c.IsCycle) {a a' : ℕ} (ha : a < c.length) (ha' : a' < c.length) :
    c.getVert a = c.getVert a' ↔ a = a' :=
  ⟨fun h => hc.getVert_injOn' ha ha' h, fun h => h ▸ rfl⟩

/-- The vertex at the end of a cycle is its first one. -/
theorem getVert_mod_length (a : ℕ) (ha : a ≤ c.length) :
    c.getVert (a % c.length) = c.getVert a := by
  rcases ha.lt_or_eq with h | rfl
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_self, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]

/-- **Consecutive positions along a cycle are joined by one of its edges.** -/
theorem mem_edges_getVert_succ {a : ℕ} (ha : a < c.length) :
    s(c.getVert a, c.getVert ((a + 1) % c.length)) ∈ c.edges := by
  rw [getVert_mod_length (a + 1) ha, SimpleGraph.Walk.mk_mem_edges_iff_exists]
  exact ⟨a, ha, rfl⟩

/-- **The edges of a cycle at a vertex go to the next and the previous positions.** -/
theorem eq_of_mem_edges (hc : c.IsCycle) {a : ℕ} (ha : a < c.length) {z : W} (hz : s(c.getVert a, z) ∈ c.edges) :
    z = c.getVert ((a + 1) % c.length) ∨ z = c.getVert ((a + c.length - 1) % c.length) := by
  have h3 := hc.three_le_length
  obtain ⟨i, hi, he⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists c).1 hz
  rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain rfl := (cycle_getVert_eq_iff hc hi ha).1 h₁
    left
    rw [getVert_mod_length _ ha, h₂]
  · right
    rcases (show i + 1 < c.length ∨ i + 1 = c.length by omega) with hlt | heq
    · obtain rfl := (cycle_getVert_eq_iff hc hlt ha).1 h₂
      rw [← h₁, show i + 1 + c.length - 1 = i + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rw [heq, SimpleGraph.Walk.getVert_length] at h₂
      have h₂' : c.getVert 0 = c.getVert a := (SimpleGraph.Walk.getVert_zero c).trans h₂
      obtain rfl := (cycle_getVert_eq_iff hc (by omega) ha).1 h₂'
      rw [← h₁, show 0 + c.length - 1 = i by omega, Nat.mod_eq_of_lt hi]

/-- A vertex of a cycle is on one of its edges. -/
theorem exists_mem_edges_of_mem_support' (hc : c.IsCycle) {z : W} (hz : z ∈ c.support) :
    ∃ e ∈ c.edges, z ∈ e :=
  SimpleGraph.PlaneDrawing.Blocks.exists_mem_edges_of_mem_support c hc.not_nil hz

end Walk

/-! ### The vertices of `N_c^u` off the cycles -/

section Star

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
  (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : 2 ≤ Fintype.card X)

omit [Fintype X] [DecidableEq X] in
/-- A side disjoint from two of three sets covering `X` is inside the third. -/
private theorem subset_of_disjoint {A₁ A₂ A₃ R : Finset X} (hcov : ∀ x, x ∈ A₁ ∨ x ∈ A₂ ∨ x ∈ A₃)
    (h₁ : Disjoint A₁ R) (h₂ : Disjoint A₂ R) : R ⊆ A₃ := fun x hx => by
  rcases hcov x with h | h | h
  · exact absurd hx (disjoint_left.1 h₁ h)
  · exact absurd hx (disjoint_left.1 h₂ h)
  · exact h

include hN hBin hLevel in
/-- **A split of `𝒮(N⁻)` has a side inside a side of a cut split, or disjoint from it**: cut splits are compatible
with all the splits (`Nanuq.T34.mem_compatibleSplits_iff`). -/
theorem subset_or_disjoint_of_isCutSplit {s : Split X} (hs : IsCutSplit N s) {A : Finset X} (hA : A ∈ s.val)
    {r : Split X} (hr : r ∈ (minusSplits N : Set (Split X))) :
    (∃ R ∈ r.val, R ⊆ A) ∨ ∃ R ∈ r.val, Disjoint A R := by
  obtain ⟨C, hC, R, hR, hCR⟩ := ((mem_compatibleSplits_iff hN hBin hLevel s).2 hs).2 r hr
  rcases (mem_val_iff hA).1 hC with rfl | rfl
  · exact Or.inr ⟨R, hR, hCR⟩
  · exact Or.inl ⟨R, hR, fun x hx => by
      by_contra hxA
      exact disjoint_left.1 hCR (mem_compl.2 hxA) hx⟩

include hN hBin hLevel in
/-- **The far sides of the edges at a vertex of `N_c^u` off the cycles form a star of cut splits**: each is a side of a
cut split (`Nanuq.T34.exists_isCutSplit_farSide`), they are disjoint (`Nanuq.T34.disjoint_farSide`), and every split of
`𝒮(N⁻)` has a side inside one of them. At a leaf `x`, the far side of its edge is `X ∖ {x}`; at a vertex of three
neighbours, the three far sides cover `X` (`Nanuq.T34.exists_mem_farSide`), and a split compatible with the three cut
splits has a side disjoint from two of them, so inside the third. -/
theorem exists_star {u : DG.CV N} (hu : ∀ w, ¬ (DG.CB N).Adj u w) :
    ∃ sA : {v // (DG.CG N).Adj u v} → Split X,
      (∀ v, farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v.1 ∈ (sA v).val ∧ IsCutSplit N (sA v)) ∧
      (∀ r ∈ (minusSplits N : Set (Split X)), ∃ v : {v // (DG.CG N).Adj u v}, ∃ R ∈ r.val,
        R ⊆ farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v.1) ∧
      (∀ v v' : {v // (DG.CG N).Adj u v}, v ≠ v' →
        Disjoint (farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v.1)
          (farSide (DG.CG N) (contractedUnderlying hN hX).leaf u v'.1)) ∧
      (∀ v v' : {v // (DG.CG N).Adj u v}, v ≠ v' → sA v ≠ sA v') ∧ Nonempty {v // (DG.CG N).Adj u v} := by
  set ℓ := (contractedUnderlying hN hX).leaf
  choose sA hcut hsA using fun v : {v // (DG.CG N).Adj u v} =>
    exists_isCutSplit_farSide hN hBin hLevel hX v.2 (hu v.1)
  have hdisj : ∀ v v' : {v // (DG.CG N).Adj u v}, v ≠ v' →
      Disjoint (farSide (DG.CG N) ℓ u v.1) (farSide (DG.CG N) ℓ u v'.1) := fun v v' hne =>
    disjoint_farSide hN hBin hLevel hX hu v.2 v'.2 fun h => hne (Subtype.ext h)
  have hne₀ : ∀ v : {v // (DG.CG N).Adj u v}, (farSide (DG.CG N) ℓ u v.1).Nonempty := fun v =>
    (nonempty_of_mem (hsA v)).1
  rcases ncard_neighborSet_CG hN hBin hLevel hX u with ⟨h3, hnl⟩ | ⟨h1, x, hx⟩
  · -- three neighbours
    obtain ⟨v₁, v₂, v₃, h12, h13, h23, hset⟩ := Set.ncard_eq_three.1 h3
    have hmem : ∀ v, (DG.CG N).Adj u v ↔ v = v₁ ∨ v = v₂ ∨ v = v₃ := fun v => by
      rw [← SimpleGraph.mem_neighborSet, hset]
      simp
    set w₁ : {v // (DG.CG N).Adj u v} := ⟨v₁, (hmem v₁).2 (Or.inl rfl)⟩
    set w₂ : {v // (DG.CG N).Adj u v} := ⟨v₂, (hmem v₂).2 (Or.inr (Or.inl rfl))⟩
    set w₃ : {v // (DG.CG N).Adj u v} := ⟨v₃, (hmem v₃).2 (Or.inr (Or.inr rfl))⟩
    have hcov : ∀ y, y ∈ farSide (DG.CG N) ℓ u w₁.1 ∨ y ∈ farSide (DG.CG N) ℓ u w₂.1 ∨
        y ∈ farSide (DG.CG N) ℓ u w₃.1 := fun y => by
      obtain ⟨v, hv, hy⟩ := exists_mem_farSide hN hBin hLevel hX (hnl y)
      rcases (hmem v).1 hv with rfl | rfl | rfl
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy)
    refine ⟨sA, fun v => ⟨hsA v, hcut v⟩, fun r hr => ?_, hdisj, fun v v' hvv he => ?_, ⟨w₁⟩⟩
    · -- a side of `r` inside one of the three far sides
      rcases subset_or_disjoint_of_isCutSplit hN hBin hLevel (hcut w₁) (hsA w₁) hr with h | ⟨R₁, hR₁, hd₁⟩
      · obtain ⟨R, hR, hRA⟩ := h
        exact ⟨w₁, R, hR, hRA⟩
      rcases subset_or_disjoint_of_isCutSplit hN hBin hLevel (hcut w₂) (hsA w₂) hr with h | ⟨R₂, hR₂, hd₂⟩
      · obtain ⟨R, hR, hRA⟩ := h
        exact ⟨w₂, R, hR, hRA⟩
      rcases subset_or_disjoint_of_isCutSplit hN hBin hLevel (hcut w₃) (hsA w₃) hr with h | ⟨R₃, hR₃, hd₃⟩
      · obtain ⟨R, hR, hRA⟩ := h
        exact ⟨w₃, R, hR, hRA⟩
      rcases (mem_val_iff hR₁).1 hR₂ with h₂ | h₂
      · rw [h₂] at hd₂
        exact ⟨w₃, R₁, hR₁, subset_of_disjoint hcov hd₁ hd₂⟩
      rcases (mem_val_iff hR₁).1 hR₃ with h₃ | h₃
      · rw [h₃] at hd₃
        exact ⟨w₂, R₁, hR₁, subset_of_disjoint (fun y => by rcases hcov y with h | h | h <;> tauto) hd₁ hd₃⟩
      · rw [h₃, ← h₂] at hd₃
        exact ⟨w₁, R₂, hR₂, subset_of_disjoint (fun y => by rcases hcov y with h | h | h <;> tauto) hd₂ hd₃⟩
    · -- distinct neighbours have distinct splits
      have hA' : farSide (DG.CG N) ℓ u v'.1 ∈ (sA v).val := he ▸ hsA v'
      rcases (mem_val_iff (hsA v)).1 hA' with h | h
      · obtain ⟨y, hy⟩ := hne₀ v'
        exact disjoint_left.1 (hdisj v v' hvv) (h ▸ hy) hy
      · -- a third neighbour
        obtain ⟨v'', hv'', hv''n⟩ : ∃ v'' ∈ (DG.CG N).neighborSet u, v'' ∉ ({v.1, v'.1} : Set (DG.CV N)) := by
          refine Set.exists_mem_notMem_of_ncard_lt_ncard ?_ (Set.toFinite _)
          rw [h3, Set.ncard_pair fun h => hvv (Subtype.ext h)]
          omega
        set w'' : {v // (DG.CG N).Adj u v} := ⟨v'', hv''⟩
        have hw₁ : w'' ≠ v := fun h => hv''n (Or.inl (congrArg Subtype.val h))
        have hw₂ : w'' ≠ v' := fun h => hv''n (Or.inr (congrArg Subtype.val h))
        obtain ⟨y, hy⟩ := hne₀ w''
        have hyv : y ∈ (farSide (DG.CG N) ℓ u v.1)ᶜ := mem_compl.2 fun h => disjoint_left.1 (hdisj w'' v hw₁) hy h
        rw [← h] at hyv
        exact disjoint_left.1 (hdisj w'' v' hw₂) hy hyv
  · -- a leaf
    obtain ⟨v₀, hv₀⟩ := Set.ncard_eq_one.1 h1
    have hmem : ∀ v, (DG.CG N).Adj u v ↔ v = v₀ := fun v => by
      rw [← SimpleGraph.mem_neighborSet, hv₀, Set.mem_singleton_iff]
    set w₀ : {v // (DG.CG N).Adj u v} := ⟨v₀, (hmem v₀).2 rfl⟩
    have hsub : ∀ v : {v // (DG.CG N).Adj u v}, v = w₀ := fun v => Subtype.ext ((hmem v.1).1 v.2)
    refine ⟨sA, fun v => ⟨hsA v, hcut v⟩, fun r hr => ?_, hdisj, fun v v' hvv _ => hvv ((hsub v).trans (hsub v').symm),
      ⟨w₀⟩⟩
    obtain ⟨R₀, -, -, hR₀⟩ := r.property
    have hR₀m : R₀ ∈ r.val := by rw [hR₀]; exact mem_insert_self _ _
    obtain ⟨R, hR, hxR⟩ : ∃ R ∈ r.val, x ∉ R := by
      by_cases h : x ∈ R₀
      · exact ⟨R₀ᶜ, compl_mem_val hR₀m, fun h' => mem_compl.1 h' h⟩
      · exact ⟨R₀, hR₀m, h⟩
    refine ⟨w₀, R, hR, fun y hy => ?_⟩
    have hyx : ℓ y ≠ u := fun h => hxR (by
      rw [← (isLevelOneNetwork_contractedUnderlying hN hBin hLevel hX).phylogenetic.leaf_injective (h.trans hx.symm)]
      exact hy)
    obtain ⟨v, hv, hyv⟩ := exists_mem_farSide hN hBin hLevel hX hyx
    rwa [(hmem v).1 hv] at hyv

end Star

/-! ### The data of a cycle -/

section CycleData

variable {X : Type*} [Fintype X] [DecidableEq X] {V E : Type*} [Fintype V] [Fintype E] {W : Type*}

/-- **The data of a cycle of `N⁻` of size at least `4`**: the attachments `b i` in their order around it, as vertices
`cv i` of `N_c^u`, and the frontier `c` of the blob of the cycle in a splits graph `G`, with its corners `κ i`. -/
structure CycleDart (N : RootedNetwork V E X) (G : SimpleGraph W) where
  /-- The size of the cycle. -/
  m : ℕ
  [ne : NeZero m]
  /-- The attachments in order. -/
  b : Fin m → V
  /-- The paths of the cycle between them. -/
  P : Fin m → List (E × V)
  /-- The last arcs of the paths. -/
  t : Fin m → E
  /-- The attachments as vertices of `N_c^u`. -/
  cv : Fin m → DG.CV N
  /-- The point of the dart. -/
  u : W
  /-- The frontier of the blob, from the point. -/
  c : G.Walk u u
  /-- The corners. -/
  κ : Fin m → W

attribute [instance] CycleDart.ne

variable {N : RootedNetwork V E X} {G : SimpleGraph W}

/-- The properties of the data of the cycle of `h`: the order of its attachments (`CycleOrder`), and the frontier of
its blob, an `m`-dart with its corners in that order (`Nanuq.T34.exists_isDartFrontier`). -/
structure CycleDart.Spec (cd : CycleDart N G) (σ : Sym2 W → Split X) (lab : X → W) (D : G.PlaneDrawing) (h : V) :
    Prop where
  size : minusCycleSize N h = cd.m
  four : 4 ≤ cd.m
  minus : IsMinusCycle N h
  order : CycleOrder N h cd.m cd.b cd.P cd.t
  cv_eq : ∀ i, (cd.cv i).1.1 = Quot.mk _ (cd.b i)
  dart : IsDartFrontier cd.c cd.m cd.κ
  edges : ∀ e, e ∈ cd.c.edges ↔ e ∈ D.frontierEdges ∧ IsCycleSplitAt N h (σ e)
  bridge : ∀ (i : Fin cd.m) (sc : Split X), cycleBlock N h (cd.b i) ∈ sc.val → ∃ p, G.Adj p (cd.κ i) ∧
    σ s(p, cd.κ i) = sc ∧ ∀ x ∈ cycleBlock N h (cd.b i), (G.deleteEdges {e | σ e = sc}).Reachable p (lab x)
  corner : ∀ z ∈ cd.c.support, ∀ v, G.Adj z v → ¬ IsCycleSplitAt N h (σ s(z, v)) →
    ∃ i, z = cd.κ i ∧ cycleBlock N h (cd.b i) ∈ (σ s(z, v)).val

variable [Finite W] (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {σ : Sym2 W → Split X}
  {lab : X → W} {D : G.PlaneDrawing} (hmin : IsFrontierMinimal (minusSplits N : Set (Split X)) G σ lab D)

include hN hBin hLevel hmin in
/-- **Each cycle of size at least `4` has its data**: an order of its attachments (`exists_cycleOrder`), and the
frontier of its blob, an `m`-dart (`Nanuq.T34.exists_isDartFrontier`). -/
theorem exists_cycleDart {h : V} (hh : h ∈ bigCycles N) : ∃ cd : CycleDart N G, cd.Spec σ lab D h := by
  obtain ⟨-, hC, h4⟩ := mem_filter.1 hh
  obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
  choose cv hcv using DG.exists_vertex hN hBin hLevel hC hm (hm ▸ h4) hO
  obtain ⟨u, c, κ, hd, he, -, hbr, hco⟩ := exists_isDartFrontier hN hBin hLevel hmin hC hm (hm ▸ h4) hO
  exact ⟨⟨m, b, P, t, cv, u, c, κ⟩, ⟨hm, hm ▸ h4, hC, hO, hcv, hd, he, hbr, hco⟩⟩

end CycleData

end Nanuq.T34
