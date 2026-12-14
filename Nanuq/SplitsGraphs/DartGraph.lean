module

public import Nanuq.SplitsGraphs.Lemma33
public import Nanuq.SplitSystems.Circular
public import Nanuq.SplitsGraphs.DartGraph.Subdivide
public import Nanuq.SplitsGraphs.DartGraph.Cycles

/-!
# The graph of Theorem 34: darts in place of cycles

* `subdivide`: the subdivision of a graph, each edge `e` replaced by a path of `len e` edges.
* `ContractedVertex`, `DartGapAt`, `dartLength`, `dartGraph`: **the graph of Theorem 34**, obtained from `N⁻` by
  contracting its 2- and 3-cycles (and suppressing the vertices of degree two, as `N_c⁻` of Lemma 25), undirecting the
  hybrid edges of its 4-cycles, and replacing each `m`-cycle, `m ≥ 5`, by the frontier of an `m`-dart with the point at
  the hybrid node: `N_c^u` (`contractedUnderlying`) with the edge from the `i`-th to the next attachment of a cycle of
  size `m ≥ 4` subdivided into `dartGap m i` edges.
* `hybridMarks`, `ReducedIso`: the network "obtained from `N⁻` by suppressing 2- and 3-cycles and undirecting 4-cycles"
  (Corollary 35) up to isomorphism: `N_c^u` with the hybrid nodes of its cycles of size at least 5.
* `dartLength_eq`: the length of a subdivided edge does not depend on the order chosen around the cycle.
* `reverse_interp`: the remark `cl:reverse-interp` (lines 1639-1650), Theorem 34 "in reverse".

## Representations

* **The graph of Theorem 34 is built from `N_c^u`.** Step 1 of the theorem, "contract any 2- and 3-cycles", must
  suppress the vertices of degree two that the contraction of a 2-cycle leaves, as Lemma 25's `N_c⁻` does: the two edges
  at such a vertex have the same split, which a frontier-minimal splits graph colours on a single edge. The proof starts
  from this reading ("By Lemma 25, we may assume `N⁻` has no 2- or 3-cycles", line 1579). Step 2 is the undirected
  graph; the gaps of a 4-cycle are `1, 1, 1, 1`.
* **"Replace any `m`-cycle with the frontier of an `m`-dart"** is a subdivision: the corners of the dart are the
  attachments of the cycle, in their order around it, the point at the hybrid node, and the `m` cut edges at the cycle
  stay at the same attachments. The gaps are symmetric, `dartGap m i = dartGap m (m - 1 - i)`, so the direction around
  the cycle does not matter (`dartLength_eq`).

## The proofs

The paper proves neither statement; the arguments are the formalization's.

* `dartLength_eq`: an edge between consecutive attachments of a cycle lies on that cycle only, since a vertex of a cycle
  of size at least `4` is alone in its class of `N_c⁻` and in one blob of `N`; the two orders around the cycle from its
  hybrid node are equal or reverse to each other (`DG.cycleOrder_unique`), and `dartGap m (-(i + 1)) = dartGap m i`.
* `reverse_interp`: the vertices of `N_c^u` have one or three neighbours and the new vertices of the darts two, so an
  isomorphism of the graphs of Theorem 34 restricts to an isomorphism of `N_c^u` and `N'_c^u` that keeps the lengths
  (`DG.exists_iso_of_subdiv_iso`). The blobs of `N_c^u` are the cycles of `N⁻` of size `m ≥ 4`, with their attachments
  as vertices (`DG.reachable_iff`, `DG.exists_cycleOrder_of_chainAdj`). On a cycle of size `m ≥ 5` the hybrid node is
  the only vertex whose two edges in the blob have length `m - 3` (`dartGap_point_iff`), so the marks are read from the
  lengths (`DG.mem_hybridMarks_iff`); conversely the length of an edge is read from the marks, `1` on a 4-cycle and on a
  bridge, and otherwise `m - 3`, `1` or `2` as the edge is at the hybrid node, next to it, or elsewhere
  (`DG.dartLength_of_chainAdj`, `DG.dartLength_of_not_chainAdj`), so an isomorphism that keeps the marks lifts to the
  subdivisions (`DG.exists_subdiv_iso_of_iso`).

The helper modules are `Nanuq/SplitsGraphs/DartGraph/Subdivide.lean`, on subdivisions and their isomorphisms, and
`Nanuq/SplitsGraphs/DartGraph/Cycles.lean`, on the cycles of `N_c^u`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Subdivisions -/

/-- **The subdivision** of `G` in which each edge `e` becomes a path of `len e` edges, one when `len e ≤ 1`: the new
vertices on `e` are the pairs `(e, j)`, `0 < j < len e`, the vertex `(e, j)` at `j` edges from the end
`(Quot.out e).1` of `e`. -/
def subdivide {W : Type*} (G : SimpleGraph W) (len : Sym2 W → ℕ) :
    SimpleGraph (W ⊕ {p : Sym2 W × ℕ // p.1 ∈ G.edgeSet ∧ 0 < p.2 ∧ p.2 < len p.1}) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl u, .inl v => G.Adj u v ∧ len s(u, v) ≤ 1
    | .inl u, .inr p => (p.1.2 = 1 ∧ u = (Quot.out p.1.1).1) ∨ (p.1.2 + 1 = len p.1.1 ∧ u = (Quot.out p.1.1).2)
    | .inr p, .inr p' => p.1.1 = p'.1.1 ∧ p'.1.2 = p.1.2 + 1
    | .inr _, .inl _ => False

/-! ### The graph of Theorem 34 -/

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The vertices of `N_c^u` (`contractedUnderlying`): the classes of the vertices of `N⁻` under the contraction of its
2- and 3-cycles, but those of degree two. -/
abbrev ContractedVertex (N : RootedNetwork V E X) :=
  {w : Quartet.TildeV N univ // Allman2023.nodeDegree (Quartet.tildeGraph N univ) w ≠ 2}

/-- The edge `e` of `N_c^u` joins the attachments `b i` and `b (i + 1)` of a cycle of `N⁻` of size `m ≥ 4`, ordered
around it from its hybrid node `b 0` (`CycleOrder`), and `g = dartGap m i` is the number of edges of the `m`-dart
between the corners `X_i` and `X_{i+1}`. -/
def DartGapAt (N : RootedNetwork V E X) (e : Sym2 (ContractedVertex N)) (g : ℕ) : Prop :=
  ∃ h ∈ bigCycles N, ∃ (m : ℕ) (_ : NeZero m) (b : Fin m → V) (P : Fin m → List (E × V)) (t : Fin m → E),
    minusCycleSize N h = m ∧ CycleOrder N h m b P t ∧
      ∃ (i : Fin m) (u w : ContractedVertex N), u.1.1 = Quot.mk _ (b i) ∧ w.1.1 = Quot.mk _ (b (i + 1)) ∧
        e = s(u, w) ∧ g = dartGap m i

/-- The number of edges replacing the edge `e` of `N_c^u`: its dart gap on a cycle of size at least `4`
(`dartLength_eq`), and `1` off these cycles. -/
def dartLength (N : RootedNetwork V E X) (e : Sym2 (ContractedVertex N)) : ℕ := max 1 (sInf {g | DartGapAt N e g})

/-- The vertices of the graph of Theorem 34: those of `N_c^u`, and the new vertices of the darts. -/
abbrev DartVertex {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) :=
  ContractedVertex N ⊕
    {p : Sym2 (ContractedVertex N) × ℕ // p.1 ∈ (contractedUnderlying hN hX).graph.edgeSet ∧ 0 < p.2 ∧
      p.2 < dartLength N p.1}

/-- **The graph of Theorem 34** (`thm:splitsgraphinterp`, lines 1566-1574), "obtained from `N⁻` by the following steps:
1. Contract any 2- and 3-cycles, 2. Undirect the hybrid edges in any 4-cycles, 3. Replace any `m`-cycle, `m ≥ 5`, with
the frontier of an `m`-dart so that the point is at the hybrid node and with the `m` cut edges incident to the cycle
connected to the corners of the dart in the same circular ordering as in the cycle": `N_c^u` with each edge of a cycle
of size `m ≥ 4` subdivided into the gap of the dart between its ends. -/
def dartGraph {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) :
    SimpleGraph (DartVertex hN hX) :=
  subdivide (contractedUnderlying hN hX).graph (dartLength N)

/-- The vertex of the taxon `x` in the graph of Theorem 34: its leaf in `N_c^u`. -/
def dartLeaf {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) (x : X) :
    DartVertex hN hX :=
  Sum.inl ((contractedUnderlying hN hX).leaf x)

/-- The hybrid nodes of the cycles of `N⁻` of size at least `5`, as vertices of `N_c^u`. -/
def hybridMarks (N : RootedNetwork V E X) : Set (ContractedVertex N) :=
  {w | ∃ h, IsMinusCycle N h ∧ 5 ≤ minusCycleSize N h ∧ w.1.1 = Quot.mk _ h}

/-- **The networks obtained from `N⁻` and `N'⁻` "by suppressing 2- and 3-cycles and undirecting 4-cycles" are
isomorphic** (Corollary 35): an isomorphism of `N_c^u` and `N'_c^u` that keeps the taxa and sends the hybrid nodes of
the cycles of size at least `5` to those of `N'`. In `N⁻` the edges of a cycle at its hybrid node are its two hybrid
edges, directed to it, and the other edges are undirected, so the marks carry the directions that remain. -/
def ReducedIso {V' E' : Type*} [Fintype V'] [Fintype E'] {N : RootedNetwork V E X} {N' : RootedNetwork V' E' X}
    (hN : N.IsPhylogenetic) (hN' : N'.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) : Prop :=
  ∃ φ : (contractedUnderlying hN hX).graph ≃g (contractedUnderlying hN' hX).graph,
    (∀ x, φ ((contractedUnderlying hN hX).leaf x) = (contractedUnderlying hN' hX).leaf x) ∧
      ∀ w, φ w ∈ hybridMarks N' ↔ w ∈ hybridMarks N

/-! ### The order around a cycle, and Theorem 34 in reverse -/

variable {N : RootedNetwork V E X} (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)

omit [Fintype X] [DecidableEq X] in
/-- The gaps of an `m`-dart are symmetric: the gap after `-(i + 1) = m - 1 - i` is the gap after `i`. -/
theorem DG.dartGap_neg_succ {m : ℕ} [NeZero m] (i : Fin m) : dartGap m (-(i + 1) : Fin m) = dartGap m i := by
  have key : (-(i + 1) : Fin m).val = m - 1 - i.val := by
    have := i.isLt
    rw [Fin.val_neg_of_neZero, Fin.val_add_one_of_neZero]
    split_ifs <;> first | omega | contradiction
  rw [key]
  have := i.isLt
  unfold dartGap
  split_ifs <;> omega

omit [Fintype X] [DecidableEq X] in
/-- The gaps of an `m`-dart are positive, for `m ≥ 4`. -/
theorem DG.one_le_dartGap {m : ℕ} (h4 : 4 ≤ m) (i : ℕ) : 1 ≤ dartGap m i := by
  unfold dartGap
  split_ifs <;> omega

include hN hBin hLevel in
omit [DecidableEq X] in
/-- The edge of `N_c^u` between the attachments `b i` and `b (i + 1)` of a cycle of size `m ≥ 4` is replaced by
`dartGap m i` edges, whatever the order chosen around the cycle: the edge lies on this cycle only, the two orders from
the hybrid node are equal or reverse to each other (`DG.cycleOrder_unique`), and the gaps are symmetric
(`DG.dartGap_neg_succ`). -/
theorem dartLength_eq {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m)
    {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t) (i : Fin m)
    {u w : ContractedVertex N} (hu : u.1.1 = Quot.mk _ (b i)) (hw : w.1.1 = Quot.mk _ (b (i + 1))) :
    dartLength N s(u, w) = dartGap m i := by
  have h3 : 3 ≤ m := by omega
  have hset : {g | DartGapAt N s(u, w) g} = {dartGap m i} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h', hh', m', _, b', P', t', hm', hO', i', u', w', hu', hw', he, rfl⟩
      obtain ⟨-, hC', h4'⟩ := Finset.mem_filter.1 hh'
      -- the edge is on the cycle of `h`
      obtain ⟨j', hj'⟩ : ∃ j', u.1.1 = Quot.mk _ (b' j') := by
        rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨i', hu'⟩
        · exact ⟨i' + 1, hw'⟩
      have hbb : b' j' = b i := DG.eq_of_mk_eq hm h4 (DG.blob_b hO i)
        (DG.isKept_of_blob hN hBin hLevel hC (DG.blob_b hO i))
        (DG.isKept_of_blob hN hBin hLevel hC' (DG.blob_b hO' j')) (hj'.symm.trans hu)
      have hhh : h = h' := reticulation_unique hN hLevel (v := h) .refl hC.1
        (sameBlob_trans (DG.blob_b hO i) (sameBlob_symm (hbb ▸ DG.blob_b hO' j'))) hC'.1
      subst hhh
      have hmm : m' = m := hm'.symm.trans hm
      subst hmm
      -- the two orders are equal or reverse to each other
      rcases DG.cycleOrder_unique hN hBin hLevel hC hm h4 hO hO' with hb | hb
      · obtain rfl : b' = b := funext hb
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [DG.index_eq hN hBin hLevel hC hm h4 hO hu hu']
        · exfalso
          have e₁ := DG.index_eq hN hBin hLevel hC hm h4 hO hu hw'
          have e₂ := DG.index_eq hN hBin hLevel hC hm h4 hO hw hu'
          exact DG.fin_ne_of_three_le h3 (i := i') (Or.inr (Or.inl rfl)) (by rw [← e₁, e₂])
      · obtain rfl : b' = fun k => b (-k) := funext hb
        dsimp only at hu' hw'
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso
          have e₁ := DG.index_eq hN hBin hLevel hC hm h4 hO hu hu'
          have e₂ := DG.index_eq hN hBin hLevel hC hm h4 hO hw hw'
          exact DG.fin_ne_of_three_le h3 (i := i + 1) (j := i - 1) (Or.inr (Or.inr (Or.inr (by abel))))
            (by rw [e₂, e₁]; abel)
        · have e₂ := DG.index_eq hN hBin hLevel hC hm h4 hO hw hu'
          rw [show i' = -(i + 1) from (neg_eq_iff_eq_neg.1 e₂.symm), DG.dartGap_neg_succ]
    · rintro rfl
      exact ⟨h, Finset.mem_filter.2 ⟨mem_univ _, hC, hm ▸ h4⟩, m, inferInstance, b, P, t, hm, hO, i, u, w, hu, hw,
        rfl, rfl⟩
  rw [dartLength, hset, csInf_singleton]
  exact max_eq_right (DG.one_le_dartGap h4 i)

/-! ### The marks and the lengths read on `N_c^u` -/

/-- The length of an edge of a cycle of `N_c^u` with `n` vertices, read from the hybrid node: `1` when `n = 4`, else
`n - 3` at the hybrid node, `1` next to it, and `2` elsewhere. -/
def DG.gapRule (n : ℕ) (atMark nextToMark : Prop) : ℕ :=
  if n = 4 then 1 else if atMark then n - 3 else if nextToMark then 1 else 2

omit [Fintype X] [DecidableEq X] in
/-- **The gaps of an `m`-dart follow the rule**: `m - 3` at the point, `1` next to it, `2` elsewhere, and `1` everywhere
for `m = 4`. -/
theorem DG.dartGap_eq_gapRule {m : ℕ} [NeZero m] (h4 : 4 ≤ m) (i : Fin m) :
    dartGap m i = DG.gapRule m (5 ≤ m ∧ (i = 0 ∨ i + 1 = 0))
      (5 ≤ m ∧ (i = 1 ∨ i = -1 ∨ i + 1 = 1 ∨ i + 1 = -1)) := by
  have hi := i.isLt
  have e0 : i = 0 ↔ i.val = 0 := Fin.ext_iff
  have e1 : i + 1 = 0 ↔ i.val + 1 = m := by
    rw [Fin.ext_iff, Fin.val_add_one_of_neZero, Fin.val_zero]
    split_ifs <;> constructor <;> intro <;> first | omega | contradiction
  have e2 : i = 1 ↔ i.val = 1 := by rw [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)]
  have e3 : i = -1 ↔ i.val = m - 1 := by rw [Fin.ext_iff, Fin.val_neg_one_of_neZero]
  have e4 : i + 1 = 1 ↔ i.val = 0 := by
    rw [Fin.ext_iff, Fin.val_add_one_of_neZero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)]
    split_ifs <;> constructor <;> intro <;> first | omega | contradiction
  have e5 : i + 1 = -1 ↔ i.val + 2 = m := by
    rw [Fin.ext_iff, Fin.val_add_one_of_neZero, Fin.val_neg_one_of_neZero]
    split_ifs <;> constructor <;> intro <;> omega
  rw [e0, e1, e2, e3, e4, e5]
  unfold DG.gapRule dartGap
  split_ifs <;> omega

/-- An isomorphism keeps the bridges. -/
theorem DG.isBridge_iso_iff {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) (a b : V₁) :
    H₂.IsBridge s(φ a, φ b) ↔ H₁.IsBridge s(a, b) := by
  rw [SimpleGraph.isBridge_iff, SimpleGraph.isBridge_iff]
  have hs : ∀ x y : V₁, s(φ x, φ y) = s(φ a, φ b) ↔ s(x, y) = s(a, b) := fun x y => by
    show Sym2.map φ s(x, y) = Sym2.map φ s(a, b) ↔ _
    exact (Sym2.map.injective φ.injective).eq_iff
  let ψ : H₁.deleteEdges {s(a, b)} ≃g H₂.deleteEdges {s(φ a, φ b)} :=
    ⟨φ.toEquiv, fun {x y} => by
      show (H₂.deleteEdges _).Adj (φ x) (φ y) ↔ _
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj, φ.map_adj_iff, Set.mem_singleton_iff,
        Set.mem_singleton_iff, hs]⟩
  exact not_congr (SimpleGraph.Iso.reachable_iff (φ := ψ))

/-- An isomorphism of graphs is one of the graphs of their edges that are not bridges. -/
def DG.isoDeleteBridges {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) :
    H₁.deleteEdges {e | H₁.IsBridge e} ≃g H₂.deleteEdges {e | H₂.IsBridge e} :=
  ⟨φ.toEquiv, fun {x y} => by
    show (H₂.deleteEdges _).Adj (φ x) (φ y) ↔ _
    rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj, φ.map_adj_iff, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq, DG.isBridge_iso_iff]⟩

section Marks

variable {h : V} (hC : IsMinusCycle N h) {m : ℕ} [NeZero m] (hm : minusCycleSize N h = m) (h4 : 4 ≤ m)
  {b : Fin m → V} {P : Fin m → List (E × V)} {t : Fin m → E} (hO : CycleOrder N h m b P t)

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **An attachment of a cycle is marked when it is the hybrid node of the cycle, of size at least `5`.** -/
theorem DG.mem_hybridMarks_iff_index {x : ContractedVertex N} {k : Fin m} (hx : x.1.1 = Quot.mk _ (b k)) :
    x ∈ hybridMarks N ↔ 5 ≤ m ∧ k = 0 := by
  constructor
  · rintro ⟨h', hC', h5, hx'⟩
    obtain ⟨hk, rfl⟩ := DG.eq_zero_of_mk_eq hN hBin hLevel hC hm h4 hO hx hC' hx'
    exact ⟨hm ▸ h5, hk⟩
  · rintro ⟨h5, rfl⟩
    exact ⟨h, hC, by rw [hm]; exact h5, by rw [hx, hO.base]⟩

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **An attachment of a cycle is next to a mark off bridges when it is next to the hybrid node of the cycle, of size at
least `5`.** -/
theorem DG.exists_mark_adj_iff {x : ContractedVertex N} {k : Fin m} (hx : x.1.1 = Quot.mk _ (b k)) :
    (∃ z ∈ hybridMarks N, (DG.CB N).Adj z x) ↔ 5 ≤ m ∧ (k = 1 ∨ k = -1) := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    rcases (DG.chainAdj_iff hN hBin hLevel hC hm h4 hO k hx z).1 hzx.symm with h' | h'
    · obtain ⟨h5, hk⟩ := (DG.mem_hybridMarks_iff_index hN hBin hLevel hC hm h4 hO h').1 hz
      exact ⟨h5, Or.inr (eq_neg_of_add_eq_zero_left hk)⟩
    · obtain ⟨h5, hk⟩ := (DG.mem_hybridMarks_iff_index hN hBin hLevel hC hm h4 hO h').1 hz
      exact ⟨h5, Or.inl (sub_eq_zero.1 hk)⟩
  · rintro ⟨h5, hk⟩
    obtain ⟨z, hz⟩ := DG.exists_vertex hN hBin hLevel hC hm h4 hO 0
    refine ⟨z, (DG.mem_hybridMarks_iff_index hN hBin hLevel hC hm h4 hO hz).2 ⟨h5, rfl⟩,
      (DG.chainAdj_iff hN hBin hLevel hC hm h4 hO 0 hz x).2 ?_⟩
    rcases hk with rfl | rfl
    · exact Or.inl (by rw [hx, zero_add])
    · exact Or.inr (by rw [hx, zero_sub])

omit [DecidableEq X] in
include hN hBin hLevel hC hm h4 hO in
/-- **The gap between consecutive attachments is read from the marks** (`DG.gapRule`). -/
theorem DG.dartGap_eq_rule (i : Fin m) {x y : ContractedVertex N} (hx : x.1.1 = Quot.mk _ (b i))
    (hy : y.1.1 = Quot.mk _ (b (i + 1))) :
    dartGap m i = DG.gapRule m (x ∈ hybridMarks N ∨ y ∈ hybridMarks N)
      (∃ z ∈ hybridMarks N, (DG.CB N).Adj z x ∨ (DG.CB N).Adj z y) := by
  have hz : (∃ z ∈ hybridMarks N, (DG.CB N).Adj z x ∨ (DG.CB N).Adj z y) ↔
      (∃ z ∈ hybridMarks N, (DG.CB N).Adj z x) ∨ ∃ z ∈ hybridMarks N, (DG.CB N).Adj z y := by
    constructor
    · rintro ⟨z, hz, h' | h'⟩
      · exact Or.inl ⟨z, hz, h'⟩
      · exact Or.inr ⟨z, hz, h'⟩
    · rintro (⟨z, hz, h'⟩ | ⟨z, hz, h'⟩)
      · exact ⟨z, hz, Or.inl h'⟩
      · exact ⟨z, hz, Or.inr h'⟩
  rw [DG.dartGap_eq_gapRule h4 i, hz, DG.mem_hybridMarks_iff_index hN hBin hLevel hC hm h4 hO hx,
    DG.mem_hybridMarks_iff_index hN hBin hLevel hC hm h4 hO hy, DG.exists_mark_adj_iff hN hBin hLevel hC hm h4 hO hx,
    DG.exists_mark_adj_iff hN hBin hLevel hC hm h4 hO hy, ← and_or_left, ← and_or_left, or_assoc]

end Marks

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **An edge of `N_c^u` off bridges has the length that the marks give** (`DG.gapRule`), on a cycle of as many
vertices as its blob. -/
theorem DG.dartLength_of_chainAdj (hX : Nontrivial X) {u v : ContractedVertex N} (huv : (DG.CB N).Adj u v) :
    dartLength N s(u, v) = DG.gapRule {w | (DG.CB N).Reachable u w}.ncard (u ∈ hybridMarks N ∨ v ∈ hybridMarks N)
      (∃ z ∈ hybridMarks N, (DG.CB N).Adj z u ∨ (DG.CB N).Adj z v) := by
  obtain ⟨h, hC, h4', m, _, b, P, t, hm, hO, j, hj⟩ := DG.exists_cycleOrder_of_chainAdj hN hBin hLevel hX huv
  have h4 : 4 ≤ m := hm ▸ h4'
  rw [DG.ncard_reachable hN hBin hLevel hC hm h4 hO j hj]
  rcases (DG.chainAdj_iff hN hBin hLevel hC hm h4 hO j hj v).1 huv with hv | hv
  · rw [dartLength_eq hN hBin hLevel hC hm h4 hO j hj hv, DG.dartGap_eq_rule hN hBin hLevel hC hm h4 hO j hj hv]
  · have hj' : u.1.1 = Quot.mk _ (b (j - 1 + 1)) := by rw [sub_add_cancel]; exact hj
    rw [Sym2.eq_swap, dartLength_eq hN hBin hLevel hC hm h4 hO (j - 1) hv hj',
      DG.dartGap_eq_rule hN hBin hLevel hC hm h4 hO (j - 1) hv hj']
    congr 1
    · exact propext or_comm
    · exact propext (exists_congr fun z => and_congr_right fun _ => or_comm)

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **An edge of `N_c^u` that is a bridge has length `1`**: no cycle of size at least `4` has it between two
consecutive attachments (`DG.chainAdj_succ`). -/
theorem DG.dartLength_of_not_chainAdj {u v : ContractedVertex N} (huv : ¬ (DG.CB N).Adj u v) :
    dartLength N s(u, v) = 1 := by
  have hset : {g | DartGapAt N s(u, v) g} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, hh, m, _, b, P, t, hm, hO, i, u', w', hu', hw', he, -⟩
    obtain ⟨-, hC, h4⟩ := Finset.mem_filter.1 hh
    have hadj := DG.chainAdj_succ hN hBin hLevel hC hm (hm ▸ h4) hO i hu' hw'
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv hadj
    · exact huv hadj.symm
  rw [dartLength, hset, Nat.sInf_empty]
  rfl

omit [DecidableEq X] in
include hN hBin hLevel in
/-- **The marks of `N_c^u` are read from the lengths**: a vertex is the hybrid node of a cycle of size `m ≥ 5` exactly
when its blob has at least `5` vertices and its edges off bridges have length `m - 3`; on a cycle of size `m ≥ 5` the
point is the only corner at `m - 3` edges from its two neighbouring corners (`dartGap_point_iff`). -/
theorem DG.mem_hybridMarks_iff (hX : Nontrivial X) (u : ContractedVertex N) :
    u ∈ hybridMarks N ↔ 5 ≤ {w | (DG.CB N).Reachable u w}.ncard ∧
      ∀ v, (DG.CB N).Adj u v → dartLength N s(u, v) = {w | (DG.CB N).Reachable u w}.ncard - 3 := by
  constructor
  · rintro ⟨h, hC, h5, hu⟩
    obtain ⟨m, _, b, P, t, hm, hO⟩ := exists_cycleOrder hN hBin hLevel hC
    have h4 : 4 ≤ m := by omega
    have hu0 : u.1.1 = Quot.mk _ (b 0) := by rw [hu, hO.base]
    rw [DG.ncard_reachable hN hBin hLevel hC hm h4 hO 0 hu0]
    refine ⟨by omega, fun v hv => ?_⟩
    rcases (DG.chainAdj_iff hN hBin hLevel hC hm h4 hO 0 hu0 v).1 hv with hv' | hv'
    · rw [dartLength_eq hN hBin hLevel hC hm h4 hO 0 hu0 hv']
      simp [dartGap]
    · have hu' : u.1.1 = Quot.mk _ (b (0 - 1 + 1)) := by rw [sub_add_cancel]; exact hu0
      rw [Sym2.eq_swap, dartLength_eq hN hBin hLevel hC hm h4 hO (0 - 1) hv' hu', zero_sub]
      unfold dartGap
      rw [Fin.val_neg_one_of_neZero, ite_eq_left (Or.inr rfl)]
  · rintro ⟨h5, hlen⟩
    obtain ⟨v, huv⟩ : ∃ v, (DG.CB N).Adj u v := by
      by_contra hno
      push Not at hno
      have : {w | (DG.CB N).Reachable u w} = {u} := by
        ext w
        constructor
        · intro hw
          rw [Set.mem_ofPred_eq, SimpleGraph.reachable_iff_reflTransGen] at hw
          rcases Relation.ReflTransGen.cases_head hw with rfl | ⟨c, hc, -⟩
          · rfl
          · exact absurd hc (hno c)
        · rintro rfl
          exact SimpleGraph.Reachable.refl _
      rw [this, Set.ncard_singleton] at h5
      omega
    obtain ⟨h, hC, h4', m, _, b, P, t, hm, hO, j, hj⟩ := DG.exists_cycleOrder_of_chainAdj hN hBin hLevel hX huv
    have h4 : 4 ≤ m := hm ▸ h4'
    rw [DG.ncard_reachable hN hBin hLevel hC hm h4 hO j hj] at h5 hlen
    obtain ⟨v₁, hv₁⟩ := DG.exists_vertex hN hBin hLevel hC hm h4 hO (j + 1)
    obtain ⟨v₂, hv₂⟩ := DG.exists_vertex hN hBin hLevel hC hm h4 hO (j - 1)
    have e₁ := hlen v₁ ((DG.chainAdj_iff hN hBin hLevel hC hm h4 hO j hj v₁).2 (Or.inl hv₁))
    have e₂ := hlen v₂ ((DG.chainAdj_iff hN hBin hLevel hC hm h4 hO j hj v₂).2 (Or.inr hv₂))
    rw [dartLength_eq hN hBin hLevel hC hm h4 hO j hj hv₁] at e₁
    have hj' : u.1.1 = Quot.mk _ (b (j - 1 + 1)) := by rw [sub_add_cancel]; exact hj
    rw [Sym2.eq_swap, dartLength_eq hN hBin hLevel hC hm h4 hO (j - 1) hv₂ hj'] at e₂
    have hj0 : j = 0 := (dartGap_point_iff h5 j).1 ⟨e₂, e₁⟩
    exact ⟨h, hC, by rw [hm]; exact h5, by rw [hj, hj0, hO.base]⟩

omit [DecidableEq X] in
include hN hBin hLevel in
/-- No vertex of `N_c^u` has two neighbours: they have degree three, or one at the taxa. -/
theorem DG.ncard_neighborSet_ne_two (hX : 2 ≤ Fintype.card X) (u : ContractedVertex N) :
    ((contractedUnderlying hN hX).graph.neighborSet u).ncard ≠ 2 := by
  have hM := isLevelOneNetwork_contractedUnderlying hN hBin hLevel hX
  rcases hM.phylogenetic.degree u with h | h <;> rw [External.Gambette2012.degree_eq_ncard] at h <;> omega

omit [Fintype E] [DecidableEq X] in
/-- Lengths are at least `1`. -/
theorem DG.one_le_dartLength (N : RootedNetwork V E X) (e : Sym2 (ContractedVertex N)) : 1 ≤ dartLength N e :=
  le_max_left _ _

section Two

variable {V' E' : Type*} [Fintype V'] [Fintype E'] {N' : RootedNetwork V' E' X} (hN' : N'.IsPhylogenetic)
  (hBin' : N'.IsBinary) (hLevel' : N'.IsLevelOne)

omit [DecidableEq X] in
include hN hBin hLevel hN' hBin' hLevel' in
/-- An isomorphism of `N_c^u` and `N'_c^u` keeps the edges off bridges. -/
theorem DG.cb_adj_iff (hX : 2 ≤ Fintype.card X)
    (φ : (contractedUnderlying hN hX).graph ≃g (contractedUnderlying hN' hX).graph) (u v : ContractedVertex N) :
    (DG.CB N').Adj (φ u) (φ v) ↔ (DG.CB N).Adj u v := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rw [← DG.deleteBridges_eq hN' hBin' hLevel' hX', ← DG.deleteBridges_eq hN hBin hLevel hX']
  exact (DG.isoDeleteBridges φ).map_adj_iff

omit [DecidableEq X] in
include hN hBin hLevel hN' hBin' hLevel' in
/-- An isomorphism of `N_c^u` and `N'_c^u` keeps the blobs. -/
theorem DG.ncard_reachable_iso (hX : 2 ≤ Fintype.card X)
    (φ : (contractedUnderlying hN hX).graph ≃g (contractedUnderlying hN' hX).graph) (u : ContractedVertex N) :
    {w | (DG.CB N').Reachable (φ u) w}.ncard = {w | (DG.CB N).Reachable u w}.ncard := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hr : ∀ v, (DG.CB N').Reachable (φ u) (φ v) ↔ (DG.CB N).Reachable u v := by
    intro v
    rw [← DG.deleteBridges_eq hN' hBin' hLevel' hX', ← DG.deleteBridges_eq hN hBin hLevel hX']
    exact SimpleGraph.Iso.reachable_iff (φ := DG.isoDeleteBridges φ)
  have : {w | (DG.CB N').Reachable (φ u) w} = φ '' {w | (DG.CB N).Reachable u w} := by
    ext w
    constructor
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      rw [Set.mem_ofPred_eq, ← hr, φ.apply_symm_apply]
      exact hw
    · rintro ⟨v, hv, rfl⟩
      exact (hr v).2 hv
  rw [this, Set.ncard_image_of_injective _ φ.injective]

end Two

include hBin hLevel in
omit [DecidableEq X] in
/-- **Theorem 34 "in reverse"** (`cl:reverse-interp`): "although the correspondence between level-1 networks `N⁻` and
frontier-minimal splits graphs as described in Theorem 34 is not one-to-one, the only information lost from `N⁻` is that
of the existence of 2- and 3-cycles and the determination of the hybrid node in a 4-cycle. The specific geometry of the
frontier of an `m`-dart in `G` for `m ≥ 5` allows one to identify such `m`-cycles and hybrid nodes in `N⁻`" (lines
1639-1648): the graphs of Theorem 34 of two networks are isomorphic, keeping the taxa, exactly when the networks with
their 2- and 3-cycles contracted and their 4-cycles undirected are (`ReducedIso`).

The paper gives no proof; the argument is the formalization's. The vertices of degree two of `dartGraph` are the new
vertices of the darts, those of `N_c^u` having degree one or three, so an isomorphism of the graphs of Theorem 34 that
keeps the taxa restricts to an isomorphism of `N_c^u` and `N'_c^u` that keeps the taxa and the number of edges replacing
each edge (`DG.exists_iso_of_subdiv_iso`). The cycles of size `m ≥ 4` of `N⁻` are the blobs of `N_c^u`, with their
attachments as vertices, and on a cycle of size `m ≥ 5` the point is the unique corner at `m - 3` edges from both
neighbouring corners (`dartGap_point_iff`), so the marks correspond (`DG.mem_hybridMarks_iff`). Conversely the gaps on
each cycle are determined by the position of the hybrid node, all `1` on a 4-cycle (`DG.dartLength_of_chainAdj`), so a
`ReducedIso` keeps the lengths and lifts to the subdivisions (`DG.exists_subdiv_iso_of_iso`). -/
theorem reverse_interp (hX : 2 ≤ Fintype.card X) {V' E' : Type*} [Fintype V'] [Fintype E'] {N' : RootedNetwork V' E' X}
    (hN' : N'.IsPhylogenetic) (hBin' : N'.IsBinary) (hLevel' : N'.IsLevelOne) :
    (∃ ψ : dartGraph hN hX ≃g dartGraph hN' hX, ∀ x, ψ (dartLeaf hN hX x) = dartLeaf hN' hX x) ↔
      ReducedIso hN hN' hX := by
  have hX' : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hG := DG.ncard_neighborSet_ne_two hN hBin hLevel hX
  have hG' := DG.ncard_neighborSet_ne_two hN' hBin' hLevel' hX
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨φ, hφ, hlen⟩ := DG.exists_iso_of_subdiv_iso (G := (contractedUnderlying hN hX).graph)
      (len := dartLength N) (G' := (contractedUnderlying hN' hX).graph) (len' := dartLength N') hG hG' ψ
    -- the isomorphism keeps the lengths
    have hlen' : ∀ u v, (DG.CB N).Adj u v → dartLength N s(u, v) = dartLength N' s(φ u, φ v) := by
      intro u v huv
      rw [← DG.deleteBridges_eq hN hBin hLevel hX'] at huv
      have := hlen u v (SimpleGraph.deleteEdges_adj.1 huv).1
      have h₁ := DG.one_le_dartLength N s(u, v)
      have h₂ := DG.one_le_dartLength N' s(φ u, φ v)
      omega
    refine ⟨φ, fun x => Sum.inl.inj ((hφ _).symm.trans (hψ x)), fun w => ?_⟩
    -- the marks are read from the lengths
    rw [DG.mem_hybridMarks_iff hN' hBin' hLevel' hX', DG.mem_hybridMarks_iff hN hBin hLevel hX',
      DG.ncard_reachable_iso hN hBin hLevel hN' hBin' hLevel' hX φ]
    refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v' hv' => ?_⟩
    · rw [hlen' w v hv]
      exact h (φ v) ((DG.cb_adj_iff hN hBin hLevel hN' hBin' hLevel' hX φ w v).2 hv)
    · rw [← φ.apply_symm_apply v'] at hv' ⊢
      rw [← hlen' w _ ((DG.cb_adj_iff hN hBin hLevel hN' hBin' hLevel' hX φ w _).1 hv')]
      exact h _ ((DG.cb_adj_iff hN hBin hLevel hN' hBin' hLevel' hX φ w _).1 hv')
  · rintro ⟨φ, hleaf, hmark⟩
    -- the isomorphism keeps the lengths, read from the marks
    have hlen : ∀ u v, (contractedUnderlying hN hX).graph.Adj u v →
        max 1 (dartLength N s(u, v)) = max 1 (dartLength N' s(φ u, φ v)) := by
      rintro u v -
      congr 1
      by_cases huv : (DG.CB N).Adj u v
      · have huv' := (DG.cb_adj_iff hN hBin hLevel hN' hBin' hLevel' hX φ u v).2 huv
        rw [DG.dartLength_of_chainAdj hN hBin hLevel hX' huv, DG.dartLength_of_chainAdj hN' hBin' hLevel' hX' huv',
          DG.ncard_reachable_iso hN hBin hLevel hN' hBin' hLevel' hX φ, hmark u, hmark v]
        congr 1
        refine propext ⟨fun ⟨z, hz, hzu⟩ => ⟨φ z, (hmark z).2 hz, ?_⟩, fun ⟨z, hz, hzu⟩ => ⟨φ.symm z, ?_, ?_⟩⟩
        · rw [DG.cb_adj_iff hN hBin hLevel hN' hBin' hLevel' hX φ, DG.cb_adj_iff hN hBin hLevel hN' hBin' hLevel'
            hX φ]
          exact hzu
        · rw [← hmark, φ.apply_symm_apply]
          exact hz
        · rw [← DG.cb_adj_iff hN hBin hLevel hN' hBin' hLevel' hX φ, ← DG.cb_adj_iff hN hBin hLevel hN' hBin' hLevel'
            hX φ, φ.apply_symm_apply]
          exact hzu
      · have huv' : ¬ (DG.CB N').Adj (φ u) (φ v) := fun h =>
          huv ((DG.cb_adj_iff hN hBin hLevel hN' hBin' hLevel' hX φ u v).1 h)
        rw [DG.dartLength_of_not_chainAdj hN hBin hLevel huv, DG.dartLength_of_not_chainAdj hN' hBin' hLevel' huv']
    obtain ⟨ψ, hψ⟩ := DG.exists_subdiv_iso_of_iso (len := dartLength N) (len' := dartLength N') φ hlen
    exact ⟨ψ, fun x => (hψ _).trans (congrArg Sum.inl (hleaf x))⟩

end Nanuq
