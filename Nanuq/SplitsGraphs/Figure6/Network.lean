module

public import Allman2023.Figures.Check
public import Nanuq.SplitSystems.GroveStructure
public import Nanuq.Networks.QuartetNetwork

/-!
# The network of Figure 6

The network `N⁺` of Table 1 (`tab:newick`, lines 2148-2167), in extended Newick format, whose topology is drawn in
Figure 6 (`cl:fig-nanuq`, lines 1615-1628), left:

`(((((a,(((b,h1#)x1,(c)h1#)x2)h2#)x3,(h2#,d)x4)x5,h3#)x6,(((e,(f,((g,h)x7)h4#)x8)x9,(h4#,i)x10)x11)h3#)x12,`
`((((j,(k,((l,m)x13)h5#)x14)x15,((((n)h6#,h6#)x16,h5#)x17,(o,p)x18)x19)x20)h7#,h7#)x21)r;`

with its branch lengths and inheritance probabilities left out: Figure 6 is about the topology.

* `network`: the network, on the nodes `Fin 45`, the edges `Fin 51` and the taxa `Fin 16`.
* `isPhylogenetic`, `isBinary`, `isLevelOne`: it is a binary level-1 phylogenetic network, the hypotheses of
  Theorem 34.
* `isMinusCycle_iff`, `minusCycleSize_hyb1`, …, `bigCycles_eq`: its cycles are those of the hybrid nodes `h1, …, h7`, of
  sizes `3, 4, 3, 5, 6, 2, 2`: `h6` and `h7` have both parent edges from one node, and the cycles of size at least `4`
  are those of `h2`, `h4`, `h5`, of sizes `4`, `5`, `6`.
* `attachedAt`, `mem_cycleBlock_iff`: the blocks `X_i` of these three cycles, where the taxa attach to them.

## The numbering

The taxa `a, …, p` are `0, …, 15` in `Fin 16`. The nodes are numbered in the order in which a depth-first search from the root
finishes them, the children of a node taken in the order of the Newick string: a node comes after its children, so every
edge goes down in the numbering, and the nodes below a cut edge are the numbers from the lowest of them to its lower end.

| node | `a` | `b` | `c` | `h1` | `x1` | `x2` | `h2` | `x3` | `d` | `x4` | `x5` | `e` | `f` | `g` | `h` | `x7` | `h4` |
|------|-----|-----|-----|------|------|------|------|------|-----|------|------|-----|-----|-----|-----|------|------|
| number | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |

| node | `x8` | `x9` | `i` | `x10` | `x11` | `h3` | `x6` | `x12` | `j` | `k` | `l` | `m` | `x13` | `h5` | `x14` | `x15` |
|------|------|------|-----|-------|-------|------|------|-------|-----|-----|-----|-----|-------|------|-------|-------|
| number | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |

| node | `n` | `h6` | `x16` | `x17` | `o` | `p` | `x18` | `x19` | `x20` | `h7` | `x21` | `r` |
|------|-----|------|-------|-------|-----|-----|-------|-------|-------|------|-------|-----|
| number | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 |

## How the properties are checked

With the machinery of `Allman2023.Figures.Check`, by `decide` on certificates:

* The degrees, for `isBinaryNetwork_finNetwork`.
* **The blobs**, by a labelling `blobLabel` of each node with the top node of its cycle (itself off the cycles). An edge
  joining two labels is a cut edge: the nodes below it, an interval of the numbering, are left by no other edge
  (`DirectedMultigraph.isBridge_iff`). An edge within a label is on a cycle: the other edges of the cycles join its ends,
  and each node is joined to its label, by short walks found by `Allman2023.FigureCheck.stepSet`. So two nodes are in
  one blob exactly when they have the same label (`blobSetoid_iff`), and no blob holds two hybrid nodes: the network is
  level-1.
* **The cycles** (`Quartet.isQuartetCycle_iff`): each hybrid node has a taxon below it, and the taxon `a` below none,
  by the ancestors of the taxa (`Allman2023.FigureCheck.ancSet`).
* **Their sizes** (`Quartet.cycleSize_eq`): the size of a cycle is the number of its nodes at which a taxon attaches
  (`IsAttachment`); every node of a cycle has one, through a cut edge at it and a walk off the cycle from its other end
  to a taxon (`Quartet.isAttachment_of_bridge`).
* **The blocks**: each taxon attaches to a cycle at the node `attachedAt` gives, through a walk off the cycle, and at
  that node only (`Quartet.IsAttachment.eq_of_isAttachment`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.DirectedMultigraph Finset
open PhyloNetwork PhyloNetwork.Level1
open Allman2023.FigureCheck Allman2023.InPassing
open scoped Classical

namespace Nanuq.Figure6

/-! ### The network -/

/-- The upper ends of the edges of the network of Figure 6, in the numbering of the module docstring: the edges are,
in order, `h1 → c`, `x1 → b`, `x1 → h1`, `x2 → x1`, `x2 → h1`, `h2 → x2`, `x3 → a`, `x3 → h2`, `x4 → h2`, `x4 → d`,
`x5 → x3`, `x5 → x4`, `x7 → g`, `x7 → h`, `h4 → x7`, `x8 → f`, `x8 → h4`, `x9 → e`, `x9 → x8`, `x10 → h4`, `x10 → i`,
`x11 → x9`, `x11 → x10`, `h3 → x11`, `x6 → x5`, `x6 → h3`, `x12 → x6`, `x12 → h3`, `x13 → l`, `x13 → m`, `h5 → x13`,
`x14 → k`, `x14 → h5`, `x15 → j`, `x15 → x14`, `h6 → n`, `x16 → h6` (twice), `x17 → x16`, `x17 → h5`, `x18 → o`,
`x18 → p`, `x19 → x17`, `x19 → x18`, `x20 → x15`, `x20 → x19`, `h7 → x20`, `x21 → h7` (twice), `r → x12`, `r → x21`. -/
def src : Fin 51 → Fin 45 :=
  ![3, 4, 4, 5, 5, 6, 7, 7, 9, 9, 10, 10, 15, 15, 16, 17, 17, 18, 18, 20, 20, 21, 21, 22, 23, 23, 24, 24, 29, 29, 30, 31,
    31, 32, 32, 34, 35, 35, 36, 36, 39, 39, 40, 40, 41, 41, 42, 43, 43, 44, 44]

/-- The lower ends of the edges of the network of Figure 6 (see `src`). -/
def tgt : Fin 51 → Fin 45 :=
  ![2, 1, 3, 4, 3, 5, 0, 6, 6, 8, 7, 9, 13, 14, 15, 12, 16, 11, 17, 16, 19, 18, 20, 21, 10, 22, 23, 22, 27, 28, 29, 26,
    30, 25, 31, 33, 34, 34, 35, 30, 37, 38, 36, 39, 32, 40, 41, 42, 42, 24, 43]

/-- The leaves of the taxa `a, …, p`. -/
def leaf : Fin 16 → Fin 45 := ![0, 1, 2, 8, 11, 12, 13, 14, 19, 25, 26, 27, 28, 33, 37, 38]

/-- **The network of Figure 6** (Table 1, `tab:newick`), rooted at `r = 44`. -/
def network : RootedNetwork (Fin 45) (Fin 51) (Fin 16) := finNetwork src tgt 44 leaf

/-- The hybrid node `h1`, of a 3-cycle. -/
def hyb1 : Fin 45 := 3

/-- The hybrid node `h2`, of a 4-cycle. -/
def hyb2 : Fin 45 := 6

/-- The hybrid node `h3`, of a 3-cycle. -/
def hyb3 : Fin 45 := 22

/-- The hybrid node `h4`, of a 5-cycle. -/
def hyb4 : Fin 45 := 16

/-- The hybrid node `h5`, of a 6-cycle. -/
def hyb5 : Fin 45 := 30

/-- The hybrid node `h6`, of a 2-cycle. -/
def hyb6 : Fin 45 := 34

/-- The hybrid node `h7`, of a 2-cycle. -/
def hyb7 : Fin 45 := 42

/-- The hybrid nodes `h1, …, h7`. -/
def hybrids : Finset (Fin 45) := {hyb1, hyb2, hyb3, hyb4, hyb5, hyb6, hyb7}

/-! ### A binary network -/

/-- **The network of Figure 6 is a network of Definition 1** (Allman et al. 2023): every edge goes down in the
numbering, and the degrees are those of a binary network. -/
theorem isBinaryNetwork : Allman2023.IsBinaryNetwork network :=
  isBinaryNetwork_finNetwork (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The network of Figure 6 is phylogenetic. -/
theorem isPhylogenetic : network.IsPhylogenetic := isBinaryNetwork.isPhylogenetic

/-- The network of Figure 6 is binary. -/
theorem isBinary : network.IsBinary := isBinaryNetwork.isBinary

/-- The network of Figure 6 has at least two taxa. -/
theorem two_le_card : 2 ≤ Fintype.card (Fin 16) := by decide

/-! ### Walks, by computation -/

/-- What a bounded number of steps of `stepSet` reaches is joined by a walk: the first half of
`Allman2023.FigureCheck.walks_iff`, after `j` steps. -/
private theorem walks_of_mem_iterate {n m : ℕ} {src tgt : Fin m → Fin n} {F : Finset (Fin m)} {u : Fin n} :
    ∀ j, ∀ w ∈ (stepSet src tgt F)^[j] {u}, (graphOf src tgt).Walks (F : Set (Fin m)) u w := by
  intro j
  induction j with
  | zero =>
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact .refl
  | succ j ih =>
    intro w hw
    rw [Function.iterate_succ_apply'] at hw
    rcases Finset.mem_union.mp hw with hw | hw
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact ih w hw
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨he₁, he₂⟩ := Finset.mem_filter.mp he
        exact (ih _ he₂).tail ⟨e, he₁, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨he₁, he₂⟩ := Finset.mem_filter.mp he
      exact (ih _ he₂).tail ⟨e, he₁, Or.inr ⟨rfl, rfl⟩⟩

/-- **A cut edge, by an interval**: if the edge `e` goes down, and no other edge joins the interval of the numbering from
`l` to its lower end to the rest, then `e` is a cut edge. -/
private theorem isBridge_of_interval {n m : ℕ} {src tgt : Fin m → Fin n} {e : Fin m} (l : ℕ) (hlt : tgt e < src e)
    (hl : l ≤ (tgt e).1) (h : ∀ f, f ≠ e → ((l ≤ (src f).1 ∧ src f ≤ tgt e) ↔ (l ≤ (tgt f).1 ∧ tgt f ≤ tgt e))) :
    (graphOf src tgt).underlying.IsBridge e := by
  rw [DirectedMultigraph.isBridge_iff]
  refine ⟨{v | l ≤ v.1 ∧ v ≤ tgt e}, fun f => ?_⟩
  change ((src f ∈ {v : Fin n | l ≤ v.1 ∧ v ≤ tgt e} ∧ tgt f ∉ {v : Fin n | l ≤ v.1 ∧ v ≤ tgt e}) ∨
    (tgt f ∈ {v : Fin n | l ≤ v.1 ∧ v ≤ tgt e} ∧ src f ∉ {v : Fin n | l ≤ v.1 ∧ v ≤ tgt e})) ↔ f = e
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hc
    by_contra hne
    have := h f hne
    tauto
  · rintro rfl
    exact Or.inr ⟨⟨hl, le_rfl⟩, fun h' => absurd h'.2 (not_le.2 hlt)⟩

/-! ### The blobs -/

/-- The label of the blob of each node: the top node of its cycle, the node itself off the cycles. -/
private def blobLabel : Fin 45 → Fin 45 :=
  ![0, 1, 2, 5, 5, 5, 10, 10, 8, 10, 10, 11, 12, 13, 14, 15, 21, 21, 21, 19, 21, 21, 24, 24, 24, 25, 26, 27, 28, 29, 41,
    41, 41, 33, 35, 35, 41, 37, 38, 39, 41, 41, 43, 43, 44]

/-- For an edge joining two labels, a cut edge, the lowest of the nodes below it. -/
private def lowest : Fin 51 → ℕ :=
  ![2, 1, 0, 0, 0, 1, 0, 0, 0, 8, 0, 0, 13, 14, 13, 12, 0, 11, 0, 0, 19, 0, 0, 11, 0, 0, 0, 0, 27, 28, 27, 26, 0, 25, 0,
    33, 0, 0, 33, 0, 37, 38, 0, 37, 0, 0, 25, 0, 0, 0, 25]

/-- The edges of the cycles: those within a label. -/
private def cycleEdges : Finset (Fin 51) := univ.filter fun e => blobLabel (src e) = blobLabel (tgt e)

/-- The edges go down in the numbering. -/
private theorem tgt_lt_src : ∀ e, tgt e < src e := by decide

/-- The certificate of the cut edges: the nodes below an edge joining two labels form an interval left by no other
edge. -/
private theorem bridge_check : ∀ e, blobLabel (src e) ≠ blobLabel (tgt e) → lowest e ≤ (tgt e).1 ∧
    ∀ f, f ≠ e → ((lowest e ≤ (src f).1 ∧ src f ≤ tgt e) ↔ (lowest e ≤ (tgt f).1 ∧ tgt f ≤ tgt e)) := by
  decide +kernel

/-- The certificate of the cycle edges: the other cycle edges join the ends of each, in at most five steps. -/
private theorem cycle_check : ∀ f ∈ cycleEdges, tgt f ∈ (stepSet src tgt (cycleEdges.erase f))^[5] {src f} := by
  decide +kernel

/-- The certificate of the labels: the cycle edges join each node to its label, in at most three steps. -/
private theorem label_check : ∀ u, blobLabel u ∈ (stepSet src tgt cycleEdges)^[3] {u} := by
  decide +kernel

/-- An edge joining two labels is a cut edge. -/
private theorem isBridge_of_label {e : Fin 51} (he : blobLabel (src e) ≠ blobLabel (tgt e)) :
    network.graph.underlying.IsBridge e :=
  isBridge_of_interval (lowest e) (tgt_lt_src e) (bridge_check e he).1 (bridge_check e he).2

/-- An edge within a label is not a cut edge. -/
private theorem not_isBridge_of_label {e : Fin 51} (he : blobLabel (src e) = blobLabel (tgt e)) :
    ¬ network.graph.underlying.IsBridge e := by
  rw [DirectedMultigraph.isBridge_iff_not_walks_delete, not_not]
  have hw := walks_of_mem_iterate 5 _ (cycle_check e (mem_filter.2 ⟨mem_univ _, he⟩))
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hw
  obtain ⟨g, hg, hl⟩ := hab
  exact ⟨g, fun hge => (Finset.mem_erase.1 hg).1 hge, hl⟩

/-- **The blobs of the network of Figure 6 are the labels**: two nodes are in one blob exactly when they have the same
label. -/
private theorem blobSetoid_iff {u w : Fin 45} : network.graph.blobSetoid u w ↔ blobLabel u = blobLabel w := by
  constructor
  · intro h
    change network.graph.Walks {e | ¬ network.graph.underlying.IsBridge e} u w at h
    induction h with
    | refl => rfl
    | tail _ hab ih =>
      obtain ⟨e, he, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)⟩ := hab
      · rw [ih, ← h₁, ← h₂]
        by_contra hne
        exact he (isBridge_of_label hne)
      · rw [ih, ← h₁, ← h₂]
        by_contra hne
        exact he (isBridge_of_label fun h' => hne h'.symm)
  · intro h
    have hrep : ∀ v, network.graph.blobSetoid v (blobLabel v) := fun v => by
      have hw := walks_of_mem_iterate 3 _ (label_check v)
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hw
      obtain ⟨g, hg, hl⟩ := hab
      exact ⟨g, not_isBridge_of_label (mem_filter.1 hg).2, hl⟩
    have hw : network.graph.blobSetoid w (blobLabel u) := h ▸ hrep w
    exact sameBlob_trans (hrep u) (sameBlob_symm hw)

/-! ### Level-1 -/

/-- The indegree of a node of a network on a finite set of edges, as a number of edges. -/
private theorem indegree_eq_card {V E X : Type*} [Fintype E] (N : RootedNetwork V E X) (v : V) :
    N.graph.indegree v = (univ.filter fun e => N.graph.target e = v).card := by
  rw [DirectedMultigraph.indegree, Set.ncard_eq_toFinset_card']
  congr 1
  ext e
  simp

/-- **A network is level-1 if no blob holds two hybrid nodes**, and each hybrid node has two parent edges: the hybrid
edges within a blob are then those of its hybrid node, if it has one. -/
private theorem isLevelOne_of_hybrid {V E X : Type*} [Fintype V] [Fintype E] {N : RootedNetwork V E X}
    (hH : ∀ u w, 2 ≤ N.graph.indegree u → 2 ≤ N.graph.indegree w → N.graph.blobSetoid u w → u = w)
    (h2 : ∀ u, N.graph.indegree u ≤ 2) : N.IsLevelOne := by
  intro v
  suffices h : (univ.filter fun e => N.IsHybridArc e ∧ N.graph.blobSetoid v (N.graph.source e) ∧
      N.graph.blobSetoid v (N.graph.target e)).card ≤
      (univ.filter fun u => 2 ≤ N.graph.indegree u ∧ N.graph.blobSetoid v u).card + 1 by
    omega
  by_cases hB : ∃ u, 2 ≤ N.graph.indegree u ∧ N.graph.blobSetoid v u
  · obtain ⟨u, hu₂, hvu⟩ := hB
    have hsub : (univ.filter fun e => N.IsHybridArc e ∧ N.graph.blobSetoid v (N.graph.source e) ∧
        N.graph.blobSetoid v (N.graph.target e)) ⊆ univ.filter fun e => N.graph.target e = u := by
      intro e he
      obtain ⟨hy, -, ht⟩ := (mem_filter.1 he).2
      exact mem_filter.2 ⟨mem_univ _, hH _ _ hy hu₂ (sameBlob_trans (sameBlob_symm ht) hvu)⟩
    have hpos : 1 ≤ (univ.filter fun u => 2 ≤ N.graph.indegree u ∧ N.graph.blobSetoid v u).card :=
      card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu₂, hvu⟩⟩
    have hle := (card_le_card hsub).trans ((indegree_eq_card N u).symm.le.trans (h2 u))
    omega
  · push Not at hB
    have hA : (univ.filter fun e => N.IsHybridArc e ∧ N.graph.blobSetoid v (N.graph.source e) ∧
        N.graph.blobSetoid v (N.graph.target e)) = ∅ := by
      refine filter_eq_empty_iff.2 fun e _ he => ?_
      exact absurd he.2.2 (hB _ he.1)
    rw [hA, card_empty]
    exact Nat.zero_le _

/-- **The network of Figure 6 is level-1**: its blobs, the labels, hold one hybrid node each at most. -/
theorem isLevelOne : network.IsLevelOne := by
  refine isLevelOne_of_hybrid (fun u w hu hw huw => ?_) fun u => ?_
  · rw [blobSetoid_iff] at huw
    rw [network, indegree_finNetwork] at hu hw
    revert u w
    decide +kernel
  · rw [network, indegree_finNetwork]
    revert u
    decide

/-! ### The cycles -/

/-- The hybrid nodes are `h1, …, h7`. -/
private theorem two_le_indegree_iff {v : Fin 45} : 2 ≤ network.graph.indegree v ↔ v ∈ hybrids := by
  rw [network, indegree_finNetwork]
  revert v
  decide

/-- A node reaches a taxon exactly when it is among the ancestors that `Allman2023.FigureCheck.ancSet` computes. -/
private theorem reaches_iff {v : Fin 45} {x : Fin 16} :
    network.graph.Reaches v (network.leaf x) ↔ v ∈ ancSet src tgt leaf {x} := by
  have := mem_ancestralVertices_iff (src := src) (tgt := tgt) (r := 44) (ℓ := leaf) (singleton_nonempty x) (v := v)
  rw [← this]
  simp [RootedNetwork.ancestralVertices, network]

/-- A taxon below each hybrid node: `c`, `b`, `e`, `g`, `l`, `n`, `j` below `h1, …, h7`. -/
private def below : Fin 45 → Fin 16 := fun v =>
  if v = hyb1 then 2 else if v = hyb2 then 1 else if v = hyb3 then 4 else if v = hyb4 then 6 else
    if v = hyb5 then 11 else if v = hyb6 then 13 else 9

/-- The certificate of the cycles: the taxon `below h` is below each hybrid node `h`, and `a` below none. -/
private theorem below_check : ∀ h ∈ hybrids, h ∈ ancSet src tgt leaf {below h} ∧ h ∉ ancSet src tgt leaf {0} := by
  decide +kernel

/-- **The cycles of `N⁻` are those of `h1, …, h7`**: each hybrid node has a taxon below it, and the taxon `a` is below
none of them (`Quartet.isQuartetCycle_iff`). -/
theorem isMinusCycle_iff {h : Fin 45} : IsMinusCycle network h ↔ h ∈ hybrids := by
  constructor
  · intro hC
    exact two_le_indegree_iff.1 hC.1
  · intro hh
    refine (Quartet.isQuartetCycle_iff isPhylogenetic isBinary isLevelOne (two_le_indegree_iff.2 hh)).2
      ⟨⟨below h, mem_univ _, reaches_iff.2 (below_check h hh).1⟩, 0, mem_univ _, fun hr => ?_⟩
    exact (below_check h hh).2 (reaches_iff.1 hr)

/-! ### The sizes of the cycles -/

/-- The edges off the blob of the label `β`. -/
private def offBlob (β : Fin 45) : Finset (Fin 51) :=
  univ.filter fun e => blobLabel (src e) ≠ β ∧ blobLabel (tgt e) ≠ β

/-- The cut edge at each node of a cycle. -/
private def attEdge : Fin 45 → Fin 51 :=
  ![0, 0, 0, 0, 1, 5, 5, 6, 0, 9, 24, 0, 0, 0, 0, 0, 14, 15, 17, 0, 20, 23, 23, 24, 49, 0, 0, 0, 0, 0, 30, 31, 33, 0, 35,
    38, 38, 0, 0, 0, 43, 46, 46, 50, 0]

/-- A taxon attached to the cycle at each of its nodes. -/
private def attTaxon : Fin 45 → Fin 16 :=
  ![0, 0, 0, 2, 1, 0, 1, 0, 0, 3, 4, 0, 0, 0, 0, 0, 6, 5, 4, 0, 8, 0, 4, 0, 9, 0, 0, 0, 0, 0, 11, 10, 9, 0, 13, 11, 13,
    0, 0, 0, 14, 0, 9, 0, 0]

/-- The other end of the cut edge at a node of a cycle. -/
private def attFar (u : Fin 45) : Fin 45 := if src (attEdge u) = u then tgt (attEdge u) else src (attEdge u)

/-- The certificate of the attachments: at each node `u` of a cycle, `attEdge u` joins two labels, `u` is one of its
ends, and the taxon `attTaxon u` is reached from the other end off the blob of `u` in at most seven steps. -/
private theorem attach_check : ∀ h ∈ hybrids, ∀ u, blobLabel u = blobLabel h →
    blobLabel (src (attEdge u)) ≠ blobLabel (tgt (attEdge u)) ∧ (src (attEdge u) = u ∨ tgt (attEdge u) = u) ∧
      leaf (attTaxon u) ∈ (stepSet src tgt (offBlob (blobLabel h)))^[7] {attFar u} := by
  decide +kernel

/-- No leaf is in the blob of a hybrid node. -/
private theorem leaf_check : ∀ h ∈ hybrids, ∀ x, blobLabel (leaf x) ≠ blobLabel h := by
  decide

/-- **A taxon reached off the cycle from the cut edge at a node attaches there** (`Quartet.isAttachment_of_bridge`). -/
private theorem isAttachment_of_walk {h u : Fin 45} {x : Fin 16} (hh : h ∈ hybrids) (hu : blobLabel u = blobLabel h)
    {k : ℕ} (hreach : leaf x ∈ (stepSet src tgt (offBlob (blobLabel h)))^[k] {attFar u}) :
    IsAttachment network h x u := by
  obtain ⟨hbr, hend, -⟩ := attach_check h hh u hu
  refine Quartet.isAttachment_of_bridge isPhylogenetic (g := attEdge u) (w := attFar u) ?_ (isBridge_of_label hbr)
    (blobSetoid_iff.2 hu.symm) ?_ ?_
  · rw [blobSetoid_iff]
    exact fun h' => leaf_check h hh x h'.symm
  · by_cases hs : src (attEdge u) = u
    · exact Or.inl ⟨hs, by simp [attFar, hs]; rfl⟩
    · exact Or.inr ⟨hend.resolve_left hs, by simp [attFar, hs]; rfl⟩
  · refine blockWalk_symm ?_
    have hw := walks_of_mem_iterate k _ hreach
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hw
    obtain ⟨g, hg, hl⟩ := hab
    obtain ⟨hgs, hgt⟩ := (mem_filter.1 hg).2
    have hs' : ¬ network.graph.blobSetoid h (src g) := fun h' => hgs (blobSetoid_iff.1 h').symm
    have ht' : ¬ network.graph.blobSetoid h (tgt g) := fun h' => hgt (blobSetoid_iff.1 h').symm
    rcases hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁ ▸ hs', h₂ ▸ ht', g, Or.inl ⟨h₁, h₂⟩⟩
    · exact ⟨h₂ ▸ ht', h₁ ▸ hs', g, Or.inr ⟨h₁, h₂⟩⟩

/-- **A taxon attaches at every node of a cycle**: `attTaxon u` attaches at `u`. -/
private theorem isAttachment_of_label {h u : Fin 45} (hh : h ∈ hybrids) (hu : blobLabel u = blobLabel h) :
    IsAttachment network h (attTaxon u) u :=
  isAttachment_of_walk hh hu (attach_check h hh u hu).2.2

/-- **The size of a cycle is the number of nodes of its label**: a taxon attaches at each of them
(`Quartet.cycleSize_eq`). -/
private theorem minusCycleSize_eq {h : Fin 45} (hh : h ∈ hybrids) :
    minusCycleSize network h = (univ.filter fun u => blobLabel u = blobLabel h).card := by
  rw [minusCycleSize, Quartet.cycleSize_eq isPhylogenetic isBinary isLevelOne (isMinusCycle_iff.2 hh),
    ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [mem_univ, true_and, Set.mem_ofPred_eq, coe_filter]
  constructor
  · rintro ⟨x, hx⟩
    exact (blobSetoid_iff.1 hx.1).symm
  · intro hu
    exact ⟨attTaxon u, isAttachment_of_label hh hu⟩

/-- The cycle of `h1` is a 3-cycle. -/
theorem minusCycleSize_hyb1 : minusCycleSize network hyb1 = 3 := by
  rw [minusCycleSize_eq (by decide)]
  decide

/-- The cycle of `h2` is a 4-cycle. -/
theorem minusCycleSize_hyb2 : minusCycleSize network hyb2 = 4 := by
  rw [minusCycleSize_eq (by decide)]
  decide

/-- The cycle of `h3` is a 3-cycle. -/
theorem minusCycleSize_hyb3 : minusCycleSize network hyb3 = 3 := by
  rw [minusCycleSize_eq (by decide)]
  decide

/-- The cycle of `h4` is a 5-cycle. -/
theorem minusCycleSize_hyb4 : minusCycleSize network hyb4 = 5 := by
  rw [minusCycleSize_eq (by decide)]
  decide

/-- The cycle of `h5` is a 6-cycle. -/
theorem minusCycleSize_hyb5 : minusCycleSize network hyb5 = 6 := by
  rw [minusCycleSize_eq (by decide)]
  decide

/-- The cycle of `h6` is a 2-cycle: both parent edges of `h6` come from `x16`. -/
theorem minusCycleSize_hyb6 : minusCycleSize network hyb6 = 2 := by
  rw [minusCycleSize_eq (by decide)]
  decide

/-- The cycle of `h7` is a 2-cycle: both parent edges of `h7` come from `x21`. -/
theorem minusCycleSize_hyb7 : minusCycleSize network hyb7 = 2 := by
  rw [minusCycleSize_eq (by decide)]
  decide

/-- **The cycles of `N⁻` of size at least `4`** are those of `h2`, `h4` and `h5`. -/
theorem bigCycles_eq : bigCycles network = {hyb2, hyb4, hyb5} := by
  ext h
  simp only [bigCycles, mem_filter, mem_univ, true_and, isMinusCycle_iff]
  constructor
  · rintro ⟨hh, h4⟩
    rw [minusCycleSize_eq hh] at h4
    revert h
    decide
  · intro hh
    have hh' : h ∈ hybrids := by
      revert h
      decide
    refine ⟨hh', ?_⟩
    rw [minusCycleSize_eq hh']
    revert h
    decide

/-! ### The blocks of the cycles of size at least `4` -/

/-- **Where the taxa attach to the cycles of `h2`, `h4`, `h5`**: the node of the cycle of `h` at which each of the taxa
`a, …, p` attaches. Around `h2`: `a` at `x3`, `b, c` at `h2`, `d` at `x4`, the others at `x5`. Around `h4`: `e` at
`x9`, `f` at `x8`, `g, h` at `h4`, `i` at `x10`, the others at `x11`. Around `h5`: `j` at `x15`, `k` at `x14`, `l, m`
at `h5`, `n` at `x17`, `o, p` at `x19`, the others at `x20`. -/
def attachedAt (h : Fin 45) : Fin 16 → Fin 45 :=
  if h = hyb2 then ![7, 6, 6, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
  else if h = hyb4 then ![21, 21, 21, 21, 18, 17, 16, 16, 20, 21, 21, 21, 21, 21, 21, 21]
  else ![41, 41, 41, 41, 41, 41, 41, 41, 41, 32, 31, 30, 30, 36, 40, 40]

/-- The certificate of the blocks: `attachedAt h x` is on the cycle of `h`, and the taxa attached at a node `u` of the
cycle are reached from the other end of its cut edge off the cycle in at most twelve steps. -/
private theorem block_check : ∀ h ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45)),
    (∀ x, blobLabel (attachedAt h x) = blobLabel h) ∧ ∀ u, blobLabel u = blobLabel h →
      (univ.filter fun x => attachedAt h x = u).image leaf ⊆
        (stepSet src tgt (offBlob (blobLabel h)))^[12] {attFar u} := by
  decide +kernel

/-- **The blocks `X_i` of the cycles of `h2`, `h4`, `h5`** (`cycleBlock`): a taxon is in the block of the node `u` of
the cycle exactly when it attaches at `u`, `attachedAt h x = u`; a taxon has one attachment
(`Quartet.IsAttachment.eq_of_isAttachment`). -/
theorem mem_cycleBlock_iff {h : Fin 45} (hh : h ∈ ({hyb2, hyb4, hyb5} : Finset (Fin 45))) {x : Fin 16} {u : Fin 45} :
    x ∈ cycleBlock network h u ↔ attachedAt h x = u := by
  have hh' : h ∈ hybrids := by
    revert h
    decide
  have hx := isAttachment_of_walk hh' ((block_check h hh).1 x)
    ((block_check h hh).2 _ ((block_check h hh).1 x) (mem_image_of_mem leaf (mem_filter.2 ⟨mem_univ x, rfl⟩)))
  simp only [cycleBlock, mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    refine Quartet.IsAttachment.eq_of_isAttachment ?_ hx hu
    rw [blobSetoid_iff]
    exact fun h' => leaf_check h hh' x h'.symm
  · rintro rfl
    exact hx

end Nanuq.Figure6
