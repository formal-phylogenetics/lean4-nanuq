module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Nanuq.External.Gambette2012.LevelOneOrder
public import Nanuq.External.Gambette2012.CycleNetwork
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Phylogenetics.Tree.Defs

/-!
# Gambette, Berry, Paul 2012: circular split systems and unrooted level-1 networks

P. Gambette, V. Berry, C. Paul, *Quartets and unrooted phylogenetic networks*, J. Bioinform. Comput. Biol. 10 (2012),
1250004. NANUQ cites its Theorem 2 as Theorem 15 (`thm:gambette`): "Let `S` be a split system on a set `X`. Then `S` is
circular if, and only if, there exists an undirected level-1 network `N` such that `S ⊆ 𝒮(N)`, the set of all splits of
all trees on `X` displayed on `N`."

The source's terms (its Section 2):

* "the graphs and directed graphs we consider do not have multiple edges or arcs": `SimpleGraph`.
* `IsSplit`, `Split`: "a split `S = A|Ā` is a bipartition of `X` into two nonempty and complementary sets", as the
  unordered pair `{A, Aᶜ}` of its sides.
* `UnrootedNetwork`, `IsPhylogenetic` (Definition 2): "a loopless graph whose vertices have either degree 3 (internal
  vertices), or degree 1 (the leaves), and such that its set `L(N)` of leaves is bijectively labeled by `X`".
* `SameBlob`: "the blobs of an undirected graph are its maximal bridgeless components"; `IsLevel` (Definition 2): "an
  unrooted tree connecting all vertices of `N` can be obtained by removing at most `k` edges per blob";
  `HasLargeBlobs`: "we consider that all rooted or unrooted level-`k` phylogenetic networks do not contain any block or
  blob with less than four vertices", for the blobs with an edge.
* `IsContained`: "An unrooted phylogenetic tree `T` on a set `X` of taxa is contained in an unrooted level-`k` network `N`
  if `T` can be obtained from `N` by a sequence of edge removals and edge contractions", read as a map of the vertices of
  `N` onto those of `T` whose fibers are connected (the edges contracted), sending the leaves to the leaves, under which
  each edge of `T` comes from an edge of `N` (the other edges removed).
* `IsSplitOfTree`: "A split `A|Ā` is consistent with an unrooted phylogenetic tree `T` if `T` contains an edge which
  disconnects `A` and `Ā`"; `networkSplits` (Definition 5): "consistent with an unrooted phylogenetic tree contained in
  `N`", and `𝒮(N)` the set of them.
* `IsCircularG`: "It is circular if there exists an order `σ` on `X` such that for any split `A|Ā` of `S`, `A` or `Ā` is
  an interval of `σ`", the intervals being the sets `orderInterval σ p q` of the `σ i` with `p ≤ i ≤ q`.

`theorem2` is the source's Theorem 2, on at least two taxa. On a single taxon there is no unrooted level-1 network, while
the empty split system is circular, so the statement needs `2 ≤ |X|` (`not_theorem2_of_card_eq_one`).

## The proofs

The forward direction (`exists_isLevelOneNetwork_of_isCircularG`) is the source's argument: the taxa attached to a cycle
in the circular order (`cycleNet` in `CycleNetwork.lean`). An interval `A` is the split of an edge of a caterpillar
contained in this network: the cycle without the edge that enters the run of `A`, with an edge contracted at each end of
the path left (`exists_cycleNetwork`), the tree that the source's Proposition 2 builds from the minimal cut of the two
edges at the ends of the run. On two or three taxa, every split has a single taxon on one side, and the network is an
edge or a star (`exists_isLevelOneNetwork_small`).

The converse (`isCircularG_of_isLevelOneNetwork`) is not the source's argument, which goes through an outerplanar
embedding of the network (its Definition 8 and Lemma 1). A split consistent with a tree contained in `N` is a
bipartition of the vertices of `N` into two connected sets (`exists_isConnSet_of_mem_networkSplits`, the direction
"Definition 5 gives Definition 7" of the source's Proposition 2). Such a bipartition cuts one edge of the spanning tree
left by the removal of one edge per blob, or two edges on the cycle of one removed edge, and the taxa on each side are
consecutive in the order of a traversal of this tree that goes around each cycle (`Frame.exists_order` in
`LevelOneOrder.lean`, on the rooted trees of `RootedTree.lean` and the lexicographic order of `Lex.lean`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.Gambette2012

variable {W X : Type*}

section Splits

variable [Fintype X] [DecidableEq X]

/-- A split `A|Ā` of `X`, the unordered pair of its sides: "a split `S = A|Ā` is a bipartition of `X` into two nonempty
and complementary sets" (Section 2). It is the root library's `Phylogenetics.IsSplit`. -/
abbrev IsSplit (s : Finset (Finset X)) : Prop :=
  Phylogenetics.IsSplit s

/-- The splits of `X`: the root library's `Phylogenetics.Split`. -/
abbrev Split (X : Type*) [Fintype X] [DecidableEq X] := Phylogenetics.Split X

/-- The interval `{σ p, …, σ q}` of an order `σ` of `X`, counted from `0`: the `σ i` with `p ≤ i ≤ q`. -/
def orderInterval (σ : Fin (Fintype.card X) ≃ X) (p q : ℕ) : Finset X :=
  univ.filter fun x => p ≤ (σ.symm x : ℕ) ∧ (σ.symm x : ℕ) ≤ q

end Splits

/-- A graph with taxa at some of its vertices. -/
structure UnrootedNetwork (W X : Type*) where
  graph : SimpleGraph W
  leaf : X → W

namespace UnrootedNetwork

variable (N : UnrootedNetwork W X)

/-- **Definition 2**, an unrooted phylogenetic network: finitely many vertices, of degree `3` or `1`, the vertices of
degree `1` being the leaves, labelled bijectively by `X`. -/
structure IsPhylogenetic [Fintype W] : Prop where
  degree : ∀ v, N.graph.degree v = 3 ∨ N.graph.degree v = 1
  leaf_injective : Function.Injective N.leaf
  leaves : ∀ v, N.graph.degree v = 1 ↔ ∃ x, N.leaf x = v

/-- Two vertices in the same blob: joined after the removal of every cut edge. -/
def SameBlob (u v : W) : Prop := (N.graph.deleteEdges {e | N.graph.IsBridge e}).Reachable u v

/-- **Definition 2**, level `k`: an unrooted tree on all the vertices is left by removing at most `k` edges per blob. -/
def IsLevel (k : ℕ) : Prop :=
  ∃ R : Set (Sym2 W), R ⊆ N.graph.edgeSet ∧ (N.graph.deleteEdges R).IsTree ∧
    ∀ v : W, {e ∈ R | ∀ w ∈ e, N.SameBlob v w}.ncard ≤ k

/-- The source's convention: no blob with an edge has fewer than four vertices. -/
def HasLargeBlobs : Prop :=
  ∀ u v : W, u ≠ v → N.SameBlob u v → 4 ≤ {w | N.SameBlob u w}.ncard

/-- An unrooted level-1 network, with the source's convention on blobs. -/
structure IsLevelOneNetwork [Fintype W] : Prop where
  phylogenetic : N.IsPhylogenetic
  level : N.IsLevel 1
  large : N.HasLargeBlobs

/-- An unrooted phylogenetic tree. -/
structure IsPhylogeneticTree [Fintype W] : Prop where
  phylogenetic : N.IsPhylogenetic
  tree : N.graph.IsTree

/-- `T` is contained in `N`: obtained from `N` by edge removals and edge contractions. -/
def IsContained {W' : Type*} (T : UnrootedNetwork W' X) : Prop :=
  ∃ φ : W → W', Function.Surjective φ ∧ (∀ t, (N.graph.induce {v | φ v = t}).Connected) ∧
    (∀ x, φ (N.leaf x) = T.leaf x) ∧
    ∀ t t', T.graph.Adj t t' → ∃ u v, N.graph.Adj u v ∧ φ u = t ∧ φ v = t'

/-- The side `A` of a split is consistent with the tree `T`: an edge of `T` disconnects `A` from `Ā`. -/
def IsSplitOfTree (T : UnrootedNetwork W X) (A : Finset X) : Prop :=
  ∃ u v, T.graph.Adj u v ∧ ∀ x, x ∈ A ↔ (T.graph.deleteEdges {s(u, v)}).Reachable u (T.leaf x)

variable [Fintype X] [DecidableEq X]

/-- **Definition 5**, `𝒮(N)`: the splits consistent with an unrooted phylogenetic tree contained in `N`. -/
def networkSplits : Set (Split X) :=
  {s | ∃ A ∈ s.val, ∃ (n : ℕ) (T : UnrootedNetwork (Fin n) X), T.IsPhylogeneticTree ∧ N.IsContained T ∧
    IsSplitOfTree T A}

end UnrootedNetwork

variable [Fintype X] [DecidableEq X]

/-- `omega` after reducing the values of explicit elements of `Fin`. -/
local macro "fin_omega" : tactic =>
  `(tactic| ((try simp only [Fin.val_mk, true_and, and_true, true_or, or_true]) <;> omega))

/-- The source's circular split systems: for an order `σ` of `X`, every split has a side that is an interval
`{σ p, …, σ q}`. -/
def IsCircularG (S : Set (Split X)) : Prop :=
  ∃ σ : Fin (Fintype.card X) ≃ X, ∀ s ∈ S, ∃ A ∈ s.val, ∃ p q : ℕ, p ≤ q ∧ q < Fintype.card X ∧
    A = orderInterval σ p q

/-- The two sides of a split are nonempty and complementary. -/
theorem compl_mem_split {s : Split X} {A : Finset X} (hA : A ∈ s.val) :
    Aᶜ ∈ s.val ∧ A.Nonempty ∧ Aᶜ.Nonempty := by
  obtain ⟨B, hB, hB', hs⟩ := s.property
  rw [hs] at hA ⊢
  rcases Finset.mem_insert.1 hA with rfl | h
  · exact ⟨by simp, hB, hB'⟩
  · rw [Finset.mem_singleton] at h
    subst h
    exact ⟨by simp, hB', by simpa using hB⟩

omit [DecidableEq X] in
/-- A nonempty set of taxa that holds every taxon between two of its taxa in the order `σ` is an interval of `σ`. -/
theorem exists_eq_orderInterval (σ : Fin (Fintype.card X) ≃ X) {A : Finset X} (hA : A.Nonempty)
    (hconv : ∀ x y z, x ∈ A → z ∈ A → σ.symm x < σ.symm y → σ.symm y < σ.symm z → y ∈ A) :
    ∃ p q : ℕ, p ≤ q ∧ q < Fintype.card X ∧ A = orderInterval σ p q := by
  obtain ⟨a, ha, hpa⟩ := A.exists_mem_eq_inf' hA (fun x => (σ.symm x : ℕ))
  obtain ⟨b, hb, hqb⟩ := A.exists_mem_eq_sup' hA (fun x => (σ.symm x : ℕ))
  refine ⟨σ.symm a, σ.symm b, ?_, (σ.symm b).isLt, ?_⟩
  · rw [← hpa, ← hqb]
    exact (A.inf'_le _ ha).trans (A.le_sup' (fun x => (σ.symm x : ℕ)) ha)
  ext y
  simp only [orderInterval, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hy
    exact ⟨hpa ▸ A.inf'_le _ hy, hqb ▸ A.le_sup' (fun x => (σ.symm x : ℕ)) hy⟩
  · rintro ⟨h₁, h₂⟩
    rcases h₁.lt_or_eq with h₁ | h₁
    · rcases h₂.lt_or_eq with h₂ | h₂
      · exact hconv a y b ha hb h₁ h₂
      · rw [σ.symm.injective (Fin.ext h₂)]
        exact hb
    · rw [← σ.symm.injective (Fin.ext h₁)]
      exact ha

/-- The preimage of a connected set of vertices of a contained tree is connected: its fibers are, and each edge of the
tree comes from an edge of the network. -/
theorem isConnSet_preimage {W W' : Type*} {G : SimpleGraph W} {T : SimpleGraph W'} (φ : W → W')
    (hfib : ∀ t, (G.induce {v | φ v = t}).Connected)
    (hlift : ∀ t t', T.Adj t t' → ∃ u v, G.Adj u v ∧ φ u = t ∧ φ v = t') {H : SimpleGraph W'} (hH : H ≤ T)
    (t₀ : W') : IsConnSet G {w | H.Reachable t₀ (φ w)} := by
  set P : Set W := {w | H.Reachable t₀ (φ w)}
  -- a fiber is connected
  have hfiber : ∀ a b, φ a = φ b → a ∈ P →
      Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∈ P ∧ y ∈ P) a b := by
    intro a b hab ha
    have hr := (hfib (φ a)).preconnected ⟨a, rfl⟩ ⟨b, hab.symm⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    exact Relation.ReflTransGen.lift (p := fun x y => G.Adj x y ∧ x ∈ P ∧ y ∈ P)
      (fun x : {v | φ v = φ a} => (x : W))
      (fun x y hxy => ⟨SimpleGraph.induce_adj.1 hxy, by
        show H.Reachable t₀ (φ x); rw [x.2]; exact ha, by
        show H.Reachable t₀ (φ y); rw [y.2]; exact ha⟩) _ _ hr
  intro a ha b hb
  have hab : H.Reachable (φ a) (φ b) := ha.symm.trans hb
  rw [SimpleGraph.reachable_iff_reflTransGen] at hab
  suffices h : ∀ t, Relation.ReflTransGen H.Adj (φ a) t → ∀ b, φ b = t →
      Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∈ P ∧ y ∈ P) a b from h _ hab b rfl
  intro t ht
  induction ht with
  | refl => exact fun b hb => hfiber a b hb.symm ha
  | @tail t t' ht htt' ih =>
    intro b hb
    obtain ⟨u, v, huv, hu, hv⟩ := hlift t t' (hH htt')
    have hreach : H.Reachable (φ a) t := (SimpleGraph.reachable_iff_reflTransGen _ _).2 ht
    have huP : u ∈ P := by
      show H.Reachable t₀ (φ u)
      rw [hu]
      exact ha.trans hreach
    have hvP : v ∈ P := by
      show H.Reachable t₀ (φ v)
      rw [hv]
      exact ha.trans (hreach.trans htt'.reachable)
    exact ((ih u hu).tail ⟨huv, huP, hvP⟩).trans (hfiber v b (hv.trans hb.symm) hvP)

/-- **Definition 5 gives Definition 7** (one direction of Proposition 2 of the source): for a split consistent with a
tree contained in `N`, the vertices of `N` sent to one side of the edge of the tree form a connected set, the others too,
and the taxa at the first are a side of the split. -/
theorem exists_isConnSet_of_mem_networkSplits {W : Type*} {N : UnrootedNetwork W X} {s : Split X}
    (hs : s ∈ N.networkSplits) :
    ∃ A ∈ s.val, ∃ P : Set W, IsConnSet N.graph P ∧ IsConnSet N.graph Pᶜ ∧ ∀ x, x ∈ A ↔ N.leaf x ∈ P := by
  obtain ⟨A, hA, m, T, hT, ⟨φ, -, hfib, hleaf, hlift⟩, u, v, huv, hsplit⟩ := hs
  set H := T.graph.deleteEdges {s(u, v)}
  have hHT : H ≤ T.graph := SimpleGraph.deleteEdges_le _
  have hcompl : {w | H.Reachable u (φ w)}ᶜ = {w | H.Reachable v (φ w)} := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact (SimpleGraph.Connected.reachable_or_reachable_deleteEdges hT.tree.connected u v (φ w)).resolve_left h
    · intro h h'
      exact Phylogenetics.SplitsEquivalence.not_reachable_deleteEdges hT.tree.isAcyclic huv (h'.trans h.symm)
  refine ⟨A, hA, {w | H.Reachable u (φ w)}, isConnSet_preimage φ hfib hlift hHT u, ?_, fun x => ?_⟩
  · rw [hcompl]
    exact isConnSet_preimage φ hfib hlift hHT v
  · rw [hsplit x]
    simp [hleaf x, H]

/-- **The converse of Theorem 2**: the splits consistent with an unrooted level-1 network form a circular split system,
on any finite set of vertices.

Departure from the source: its proof goes through an outerplanar embedding of `N` (the order of the leaves around its
outer face, Definition 8 and Lemma 1), which the repository does not have. Here a split consistent with a tree contained
in `N` is a bipartition of the vertices of `N` into two connected sets (`exists_isConnSet_of_mem_networkSplits`), and
the taxa are ordered by a traversal of the spanning tree left by the removal of one edge per blob, rooted at a leaf,
that goes around each cycle (`Frame.exists_order`): in this order the taxa on one side of each such bipartition are
consecutive. -/
theorem isCircularG_of_isLevelOneNetwork {W : Type*} [Fintype W] {N : UnrootedNetwork W X}
    (hN : N.IsLevelOneNetwork) (x₀ : X) {S : Set (Split X)} (hS : S ⊆ N.networkSplits) : IsCircularG S := by
  obtain ⟨R, hRsub, hTree, hblob⟩ := hN.level
  set F : Frame W := ⟨N.graph, R, RootedTree.ofIsTree hTree (N.leaf x₀), rfl⟩
  have hU : F.UniqueCrossing := Frame.uniqueCrossing_of_blob (F := F) hRsub hblob
  -- a taxon away from the root is at a vertex with no child
  have hleaf : ∀ x, N.leaf x ≠ F.tree.root → ∀ c, c ≠ F.tree.root → F.tree.parent c ≠ N.leaf x := by
    intro x hx c hc hpc
    have hdeg := (hN.phylogenetic.leaves (N.leaf x)).2 ⟨x, rfl⟩
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hdeg
    obtain ⟨w, -, hw⟩ := hdeg
    have h₁ := F.tree_le (F.tree.adj_parent c hc)
    have h₂ := F.tree_le (F.tree.adj_parent (N.leaf x) hx)
    rw [hpc] at h₁
    have e : c = F.tree.parent (N.leaf x) := (hw c h₁.symm).trans (hw _ h₂).symm
    have d₁ := F.tree.depth_parent c hc
    have d₂ := F.tree.depth_parent (N.leaf x) hx
    rw [hpc] at d₁
    rw [← e] at d₂
    omega
  obtain ⟨σ, hσ⟩ := F.exists_order hU N.leaf hN.phylogenetic.leaf_injective hleaf
  refine ⟨σ, fun s hs => ?_⟩
  obtain ⟨A, hA, P, hP, hP', hAP⟩ := exists_isConnSet_of_mem_networkSplits (hS hs)
  obtain ⟨hAc, hne, hne'⟩ := compl_mem_split hA
  rcases hσ P hP hP' with h | h
  · refine ⟨A, hA, exists_eq_orderInterval σ hne fun x y z hx hz hxy hyz => ?_⟩
    rw [hAP] at hx hz ⊢
    exact h x y z hx hz hxy hyz
  · refine ⟨Aᶜ, hAc, exists_eq_orderInterval σ hne' fun x y z hx hz hxy hyz => ?_⟩
    simp only [Finset.mem_compl, hAP] at hx hz ⊢
    exact h x y z hx hz hxy hyz

/-! ### The forward direction -/

omit [Fintype X] [DecidableEq X] in
/-- A phylogenetic tree is a level-1 network: no edge is removed, and every edge is a bridge. -/
theorem isLevelOneNetwork_of_isTree {m : ℕ} {N : UnrootedNetwork (Fin m) X} (hP : N.IsPhylogenetic)
    (hT : N.graph.IsTree) : N.IsLevelOneNetwork := by
  refine ⟨hP, ⟨∅, Set.empty_subset _, by rwa [SimpleGraph.deleteEdges_empty], fun v => by simp⟩, ?_⟩
  intro u v huv hb
  refine absurd (eq_of_reachable_of_isolated (fun y hy => ?_) hb).symm huv
  rw [SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq] at hy
  exact hy.2 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hy.1)

/-- A split with a single taxon on one side is consistent with a phylogenetic tree: the edge of its leaf. -/
theorem mem_networkSplits_of_singleton {m : ℕ} {N : UnrootedNetwork (Fin m) X} (hN : N.IsPhylogeneticTree)
    {s : Split X} {x : X} (hx : {x} ∈ s.val) : s ∈ N.networkSplits := by
  refine ⟨{x}, hx, m, N, hN, ⟨id, Function.surjective_id,
    fun t => connected_induce_of_star (c := t) rfl fun w hw => Or.inl hw, fun _ => rfl,
    fun t t' h => ⟨t, t', h, rfl, rfl⟩⟩, ?_⟩
  have hdeg := (hN.phylogenetic.leaves (N.leaf x)).2 ⟨x, rfl⟩
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hdeg
  obtain ⟨w, hw, huniq⟩ := hdeg
  refine ⟨N.leaf x, w, hw, fun y => ?_⟩
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    rfl
  · intro h
    have := eq_of_reachable_of_isolated (fun z hz => by
      rw [SimpleGraph.deleteEdges_adj] at hz
      exact hz.2 (by rw [huniq z hz.1]; rfl)) h
    exact hN.phylogenetic.leaf_injective this

/-- On at most three taxa, a split has a single taxon on one side. -/
theorem exists_singleton_mem (hX : Fintype.card X ≤ 3) (s : Split X) : ∃ x, {x} ∈ s.val := by
  obtain ⟨B, hB, hB', hs⟩ := s.property
  have hc := Finset.card_add_card_compl B
  have h₁ := hB.card_pos
  have h₂ := hB'.card_pos
  rw [hs]
  by_cases h : B.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    exact ⟨x, by simp⟩
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show Bᶜ.card = 1 by omega)
    exact ⟨x, by rw [← hx]; simp⟩

/-- On two or three taxa, every split is consistent with a level-1 network: an edge or a star. -/
theorem exists_isLevelOneNetwork_small (hX : 2 ≤ Fintype.card X) (hX' : Fintype.card X ≤ 3) :
    ∃ (m : ℕ) (N : UnrootedNetwork (Fin m) X), N.IsLevelOneNetwork ∧ ∀ s, s ∈ N.networkSplits := by
  set n := Fintype.card X
  set σ := (Fintype.equivFin X).symm
  have hσ : ∀ x, (σ.symm x : ℕ) < n := fun x => (σ.symm x).isLt
  have key : ∀ {m : ℕ} (N : UnrootedNetwork (Fin m) X), N.IsPhylogeneticTree →
      ∃ (m : ℕ) (N : UnrootedNetwork (Fin m) X), N.IsLevelOneNetwork ∧ ∀ s, s ∈ N.networkSplits :=
    fun N hN => ⟨_, N, isLevelOneNetwork_of_isTree hN.phylogenetic hN.tree, fun s =>
      mem_networkSplits_of_singleton hN (exists_singleton_mem hX' s).choose_spec⟩
  rcases (show n = 2 ∨ n = 3 by omega) with h2 | h3
  · -- an edge
    have hdeg : ∀ v : Fin 2, ∀ {_ : Fintype ((SimpleGraph.starGraph (⟨0, Nat.zero_lt_two⟩ : Fin 2)).neighborSet v)},
        (SimpleGraph.starGraph (⟨0, Nat.zero_lt_two⟩ : Fin 2)).degree v = 1 := by
      intro v _
      refine degree_eq_one_of (a := ⟨1 - v.val, by omega⟩) fun w => ?_
      simp only [SimpleGraph.starGraph_adj, Ne, Fin.ext_iff]
      have := v.isLt
      have := w.isLt
      omega
    refine key (m := 2) ⟨SimpleGraph.starGraph ⟨0, Nat.zero_lt_two⟩, fun x => ⟨σ.symm x, by have := hσ x; omega⟩⟩
      ⟨⟨fun v => Or.inr (hdeg v), fun x y h => ?_, fun v => ?_⟩, SimpleGraph.isTree_starGraph _⟩
    · have := congrArg Fin.val h
      simp only at this
      exact σ.symm.injective (Fin.ext this)
    · exact ⟨fun _ => ⟨σ ⟨v.val, by have := v.isLt; omega⟩, Fin.ext (by simp)⟩, fun _ => hdeg v⟩
  · -- a star with three leaves
    have hdeg : ∀ v : Fin 4, ∀ {_ : Fintype ((SimpleGraph.starGraph (⟨3, Nat.lt_succ_self 3⟩ : Fin 4)).neighborSet v)},
        (SimpleGraph.starGraph (⟨3, Nat.lt_succ_self 3⟩ : Fin 4)).degree v = if v.val = 3 then 3 else 1 := by
      intro v _
      have := v.isLt
      split_ifs with hv
      · refine degree_eq_three_of (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩)
          (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) (mk_ne_mk (by omega)) fun w => ?_
        simp only [SimpleGraph.starGraph_adj, Ne, Fin.ext_iff]
        have := w.isLt
        omega
      · refine degree_eq_one_of (a := ⟨3, by omega⟩) fun w => ?_
        simp only [SimpleGraph.starGraph_adj, Ne, Fin.ext_iff]
        have := w.isLt
        omega
    refine key (m := 4) ⟨SimpleGraph.starGraph ⟨3, Nat.lt_succ_self 3⟩, fun x => ⟨σ.symm x, by have := hσ x; omega⟩⟩
      ⟨⟨fun v => ?_, fun x y h => ?_, fun v => ?_⟩, SimpleGraph.isTree_starGraph _⟩
    · rw [hdeg]
      split_ifs <;> simp
    · have := congrArg Fin.val h
      simp only at this
      exact σ.symm.injective (Fin.ext this)
    · rw [hdeg]
      have := v.isLt
      constructor
      · intro h
        have hv : v.val < 3 := by
          split_ifs at h with h'
          · omega
          · omega
        exact ⟨σ ⟨v.val, by omega⟩, Fin.ext (by simp)⟩
      · rintro ⟨x, rfl⟩
        have := hσ x
        rw [ite_eq_right (by simp only; omega)]

/-- On four taxa or more, the cycle network on a circular order `σ` is a level-1 network with each interval of `σ` as a
split: the cycle without its last edge is a tree, its vertices form one blob of at least four vertices, and the hanging
edges are bridges. For the interval `σ p, …, σ q`, the caterpillar with the leaves in the order of `σ` rotated to start
at `p` is contained in the network (`catMap`), and its edge after the first `q - p + 1` leaves separates them from the
others (`caterpillar_split`). -/
theorem exists_cycleNetwork (hX : 4 ≤ Fintype.card X) (σ : Fin (Fintype.card X) ≃ X) :
    ∃ (m : ℕ) (N : UnrootedNetwork (Fin m) X), N.IsLevelOneNetwork ∧
      ∀ s : Split X, ∀ A ∈ s.val, ∀ p q : ℕ, p ≤ q → q < Fintype.card X →
        A = orderInterval σ p q → s ∈ N.networkSplits := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card X = n := ⟨_, rfl⟩
  have hσ : ∀ x, (σ.symm x : ℕ) < n := fun x => hn ▸ (σ.symm x).isLt
  set N : UnrootedNetwork (Fin (n + n)) X := ⟨cycleNet n, fun x => ⟨σ.symm x + n, by have := hσ x; omega⟩⟩
  have hleafN : ∀ x, (N.leaf x).val = σ.symm x + n := fun x => rfl
  have hphyl : N.IsPhylogenetic := by
    refine ⟨fun v => ?_, fun x y h => ?_, fun v => ?_⟩
    · by_cases hv : v.val < n
      · exact Or.inl (cycleNet_degree_lt (by omega) hv)
      · exact Or.inr (cycleNet_degree_ge (by omega))
    · have := congrArg Fin.val h
      rw [hleafN, hleafN] at this
      exact σ.symm.injective (Fin.ext (by omega))
    · constructor
      · intro h
        have hv : n ≤ v.val := by
          by_contra hv
          have := cycleNet_degree_lt (n := n) (by omega) (v := v) (by omega)
          change (cycleNet n).degree v = 1 at h
          omega
        refine ⟨σ ⟨v.val - n, by have := v.isLt; omega⟩, Fin.ext ?_⟩
        rw [hleafN, Equiv.symm_apply_apply]
        simp only
        omega
      · rintro ⟨x, rfl⟩
        exact cycleNet_degree_ge (by rw [hleafN]; omega)
  have hlevel : N.IsLevelOneNetwork := by
    refine ⟨hphyl, ⟨{lastEdge n (by omega)}, ?_, isTree_cycleNet_delete (by omega), fun v => ?_⟩, ?_⟩
    · rw [Set.singleton_subset_iff, lastEdge, SimpleGraph.mem_edgeSet, cycleNet_adj]
      fin_omega
    · calc _ ≤ ({lastEdge n (by omega)} : Set (Sym2 (Fin (n + n)))).ncard :=
            Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    · intro u v huv hb
      by_cases hu : n ≤ u.val
      · exact absurd (cycleNet_sameBlob_hang hu hb).symm huv
      · -- the blob of a vertex of the cycle holds the cycle
        have hsub : Set.range (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + n))) ⊆
            {w | N.SameBlob u w} := by
          rintro _ ⟨i, rfl⟩
          exact (cycleNet_sameBlob (by omega) (v := u) (by omega)).symm.trans
            (cycleNet_sameBlob (by omega) (by simp only; omega))
        have hinj : Function.Injective (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + n))) :=
          fun i j h => Fin.ext (by simpa using congrArg Fin.val h)
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at this
        omega
  refine ⟨_, N, hlevel, fun s A hA p q hpq hq hAeq => ?_⟩
  have hp : p < n := by omega
  -- the side `A` is not all of `X`
  obtain ⟨-, -, ⟨y, hy⟩⟩ := compl_mem_split hA
  have hm : q - p + 1 + 1 ≤ n := by
    rw [hAeq] at hy
    simp only [orderInterval, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and, not_le] at hy
    have := hσ y
    by_contra h
    have := hy (by omega)
    omega
  set T : UnrootedNetwork (Fin (n + (n - 2))) X :=
    ⟨caterpillar n, fun x => ⟨rot n p (σ.symm x), by have := rot_spec (hσ x) hp; omega⟩⟩
  have hleafT : ∀ x, (T.leaf x).val = rot n p (σ.symm x) := fun x => rfl
  have hT : T.IsPhylogeneticTree := by
    refine ⟨⟨fun v => ?_, fun x y h => ?_, fun v => ?_⟩, isTree_caterpillar (by omega)⟩
    · by_cases hv : v.val < n
      · exact Or.inr (caterpillar_degree_lt (by omega) hv)
      · exact Or.inl (caterpillar_degree_ge (by omega) (by omega))
    · have := congrArg Fin.val h
      rw [hleafT, hleafT] at this
      have h₁ := rot_spec (hσ x) hp
      have h₂ := rot_spec (hσ y) hp
      exact σ.symm.injective (Fin.ext (by omega))
    · constructor
      · intro h
        have hv : v.val < n := by
          by_contra hv
          have := caterpillar_degree_ge (n := n) (by omega) (v := v) (by omega)
          change (caterpillar n).degree v = 1 at h
          omega
        refine ⟨σ ⟨unrot n p v.val, hn ▸ (unrot_spec hv hp).1⟩, Fin.ext ?_⟩
        rw [hleafT, Equiv.symm_apply_apply]
        exact rot_unrot hv hp
      · rintro ⟨x, rfl⟩
        exact caterpillar_degree_lt (by omega) (by rw [hleafT]; exact (rot_spec (hσ x) hp).1)
  have hcont : N.IsContained T := by
    refine ⟨catMap n p (by omega) hp, fun t => ?_, fun t => ?_, fun x => ?_, fun t t' h => ?_⟩
    · obtain ⟨c, hc, -⟩ := catMap_fiber (by omega) hp t
      exact ⟨c, hc⟩
    · obtain ⟨c, hc, hw⟩ := catMap_fiber (by omega) hp t
      exact connected_induce_of_star (c := c) hc hw
    · rw [Fin.ext_iff, catMap_ge (by rw [hleafN]; omega), hleafN, hleafT]
      simp only [Nat.add_sub_cancel]
    · exact catMap_lift (by omega) hp h
  obtain ⟨u, v, huv, hreach⟩ := caterpillar_split (n := n) (m := q - p + 1) (by omega) (by omega) hm
  refine ⟨A, hA, _, T, hT, hcont, u, v, huv, fun x => ?_⟩
  rw [hreach, hleafT, hAeq]
  simp only [orderInterval, Finset.mem_filter, Finset.mem_univ, true_and]
  have := rot_spec (hσ x) hp
  omega

/-- **The forward direction of Theorem 2**: a circular split system is consistent with an unrooted level-1 network. On
four taxa or more, the source's proof: "We build the simple unrooted level-1 network `N` by attaching the leaves of `X` to
a cycle respecting the order `σ`" (`exists_cycleNetwork`).

Departure from the source: on two or three taxa the source's construction is the same, and its cycle is a double edge
or a blob of three vertices, which the source's own conventions exclude ("the graphs and directed graphs we consider do
not have multiple edges or arcs"; no "block or blob with less than four vertices"). There every split has a single taxon
on one side, and the network is an edge or a star (`exists_isLevelOneNetwork_small`). -/
theorem exists_isLevelOneNetwork_of_isCircularG (hX : 2 ≤ Fintype.card X) {S : Set (Split X)}
    (hS : IsCircularG S) :
    ∃ (n : ℕ) (N : UnrootedNetwork (Fin n) X), N.IsLevelOneNetwork ∧ S ⊆ N.networkSplits := by
  by_cases h4 : 4 ≤ Fintype.card X
  · obtain ⟨σ, hσ⟩ := hS
    obtain ⟨m, N, hN, hsplit⟩ := exists_cycleNetwork h4 σ
    refine ⟨m, N, hN, fun s hs => ?_⟩
    obtain ⟨A, hA, p, q, hpq, hq, hAeq⟩ := hσ s hs
    exact hsplit s A hA p q hpq hq hAeq
  · obtain ⟨m, N, hN, hsplit⟩ := exists_isLevelOneNetwork_small hX (by omega)
    exact ⟨m, N, hN, fun s _ => hsplit s⟩

/-- **Theorem 2** of Gambette et al. 2012, NANUQ's **Theorem 15** (`thm:gambette`, TeX lines 991-995): "Let `S` be a
split system on a set `X` of taxa. Then `S` is circular if and only if there exists an unrooted level-1 network `N` such
that `S ⊆ 𝒮(N)`", on at least two taxa. The forward direction is the source's on four taxa or more, the taxa attached to
a cycle in the circular order; on two or three taxa it departs from the source, with an edge or a star in place of a
cycle that the source's conventions exclude (`exists_isLevelOneNetwork_of_isCircularG`). The converse orders the taxa by
a traversal of a spanning tree of `N` that goes around its cycles, where the source uses an outerplanar embedding
(`isCircularG_of_isLevelOneNetwork`). -/
theorem theorem2 (hX : 2 ≤ Fintype.card X) (S : Set (Split X)) :
    IsCircularG S ↔
      ∃ (n : ℕ) (N : UnrootedNetwork (Fin n) X), N.IsLevelOneNetwork ∧ S ⊆ N.networkSplits := by
  refine ⟨exists_isLevelOneNetwork_of_isCircularG hX, fun ⟨n, N, hN, hS⟩ => ?_⟩
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  exact isCircularG_of_isLevelOneNetwork hN (Classical.arbitrary X) hS

/-- On one taxon the source's Theorem 2 fails: the empty split system is circular, and no unrooted level-1 network has a
single taxon. A leaf of the spanning tree left by the removal of one edge per blob is a leaf of the network: a vertex of
degree `3` with one edge in the tree has two removed edges, both in its blob. A tree with an edge has two leaves, and
the leaf of the network has an edge. -/
theorem not_theorem2_of_card_eq_one (hX : Fintype.card X = 1) :
    IsCircularG (∅ : Set (Split X)) ∧
      ¬ ∃ (n : ℕ) (N : UnrootedNetwork (Fin n) X), N.IsLevelOneNetwork := by
  refine ⟨⟨(Fintype.equivFin X).symm, fun s hs => absurd hs (Set.notMem_empty s)⟩, ?_⟩
  rintro ⟨n, N, hN⟩
  obtain ⟨R, hRsub, hTree, hblob⟩ := hN.level
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  set F : Frame (Fin n) := ⟨N.graph, R, RootedTree.ofIsTree hTree (N.leaf x₀), rfl⟩
  set T := N.graph.deleteEdges R
  -- the tree has an edge: the leaf has a neighbour
  have hdeg₀ := (hN.phylogenetic.leaves (N.leaf x₀)).2 ⟨x₀, rfl⟩
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hdeg₀
  obtain ⟨w₀, hw₀, -⟩ := hdeg₀
  have : Nontrivial (Fin n) := ⟨⟨_, _, hw₀.ne⟩⟩
  obtain ⟨u, v, huv, hu, hv⟩ := hTree.exists_ne_and_degree_eq_one
  -- a vertex of degree `1` in the tree has degree `1` in the network
  have hleaf : ∀ w, T.degree w = 1 → N.graph.degree w = 1 := by
    intro w hw
    rcases hN.phylogenetic.degree w with h3 | h1
    · exfalso
      rw [degree_eq_ncard] at hw h3
      have hsub : T.neighborSet w ⊆ N.graph.neighborSet w := fun y hy => F.tree_le hy
      have hcard : 1 < (N.graph.neighborSet w \ T.neighborSet w).ncard := by
        rw [Set.ncard_sdiff hsub (Set.toFinite _)]
        omega
      obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 hcard
      have hR : ∀ y, y ∈ N.graph.neighborSet w \ T.neighborSet w → s(w, y) ∈ R := by
        intro y ⟨hy, hy'⟩
        by_contra hr
        exact hy' (by rw [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj]; exact ⟨hy, hr⟩)
      have hsub' : ({s(w, a), s(w, b)} : Set (Sym2 (Fin n))) ⊆
          {e ∈ R | ∀ y ∈ e, N.SameBlob w y} := by
        intro e he
        rcases he with rfl | he
        · refine ⟨hR a ha, fun y hy => ?_⟩
          rcases Sym2.mem_iff.1 hy with h | h <;> rw [h]
          · exact SimpleGraph.Reachable.refl _
          · exact Frame.sameBlobG_removed (F := F) hRsub (hR a ha)
        · rw [Set.mem_singleton_iff] at he
          subst he
          refine ⟨hR b hb, fun y hy => ?_⟩
          rcases Sym2.mem_iff.1 hy with h | h <;> rw [h]
          · exact SimpleGraph.Reachable.refl _
          · exact Frame.sameBlobG_removed (F := F) hRsub (hR b hb)
      have hne : s(w, a) ≠ s(w, b) := fun h => by
        rcases Sym2.eq_iff.1 h with ⟨-, h'⟩ | ⟨h₁, h₂⟩
        · exact hab h'
        · exact hab (h₂.trans h₁)
      have := Set.ncard_le_ncard hsub' (Set.toFinite _)
      rw [Set.ncard_pair hne] at this
      exact absurd (hblob w) (by omega)
    · exact h1
  obtain ⟨x, hx⟩ := (hN.phylogenetic.leaves u).1 (hleaf u hu)
  obtain ⟨y, hy⟩ := (hN.phylogenetic.leaves v).1 (hleaf v hv)
  have hxy : x = y := Fintype.card_le_one_iff.1 hX.le x y
  exact huv (hx.symm.trans (hxy ▸ hy))

end External.Gambette2012
