module

public import Nanuq.SplitSystems.GroveBridge
public import Nanuq.SplitSystems.Circular.Kept
public import Nanuq.QuartetDistance.SplitWeights

/-!
# Contracting the 2- and 3-cycles: Lemma 25

"In the next lemma, we prove that the quartet weight function `ω_{N⁻}` on an unrooted network `N⁻` carries no information
about 2- or 3-cycles" (lines 1239-1250).

* `contractedMinus`: `N_c⁻`, as a semidirected network.
* `omegaOf_semidirected`: `ω_{N⁻}` read on `N⁺` is `ω` of the grove of `N⁻` as printed.
* `groveOf_contractedMinus`, `lemma25`: **Lemma 25**.

## The argument

The paper's proof: "If one or the other hybrid edge in a 2- or 3-cycle on `N⁻` is deleted, the resulting network has the
same topology as obtained by contracting the cycle. Thus `N⁻` and `N_c⁻` display the same topological trees." It is read
on the tree of each parent choice `c`, which deletes the edges `L25.delSetC c` of `N_c⁻`, those whose arcs it deletes.

* The hybrid edge of a 2- or 3-cycle that `c` deletes has its ends joined by the arcs of the cycle that `c` keeps
  (`L25.walks_cycle_of_mem_deletedArcs`): deleting it joins the vertices of the cycle, as contracting the cycle does. So
  the walks of `N_c⁻` on the edges kept by `c` are the walks of `N` on the arcs of `N⁻` kept by `c`
  (`L25.walks_tilde_iff`, from `L25.walks_of_tilde` and `L25.walks_tilde_of_walks`).
* The side of an edge of `N_c⁻` kept by `c` is then the cluster of its target under `c`, or its complement
  (`L25.side_target`, `L25.side_source`), and the edge is a bridge of the kept edges (`L25.not_walks`).
* The splits of the tree of `c` are the cut splits of `N⁻` and the splits of the arcs of its cycles of size at least `4`
  (`GS.mem_splitsOf_displayedSides_iff`), arcs that are edges of `N_c⁻`. So Definition 13 with the deletions of `c`
  reads the tree of `c` (`L25.minusTreeSides_delSetC`).
* Deletions as in Definition 13 contain those of a parent choice (`L25.exists_delSetC_subset`), and deleting more edges
  while the taxa stay joined leaves the same tree (`GB.minusTreeSides_eq_of_subset`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open scoped Classical

namespace Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {N : RootedNetwork V E X}

/-- `N_c⁻`: the network `N⁻` with its 2- and 3-cycles contracted (`Quartet.tildeGraph` at the set of all taxa), the hybrid
edges of its other cycles directed. Its taxa are vertices of the contracted graph when there are at least two of them
(`Quartet.isKept_leaf'`), hence the hypothesis `2 ≤ |X|`.

Departure from the paper: the vertices of degree two are kept, where the paper's `N_c⁻` suppresses them. The grove of a
semidirected network (`groveOf`, Definition 13 as printed) records each displayed tree by the sides of the splits of its
edges (`minusTreeSides`), with no suppression step; the formalization does not build the suppressed graph, and states
Lemma 25 for the unsuppressed one. -/
def contractedMinus (hN : N.IsPhylogenetic) (hX : 2 ≤ Fintype.card X) :
    SemidirectedNetwork (Quartet.TildeV N univ) (Quartet.TildeE N univ) X where
  graph := Quartet.tildeGraph N univ
  IsDirected e := N.IsHybridArc e.1
  leaf x := Quartet.toV (Quartet.isKept_leaf' hN (by rwa [card_univ]) (mem_univ x))

/-- `ω_{N⁻}` of Definition 18 is `ω` of the grove of `N⁻` as printed. -/
theorem omegaOf_semidirected (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : Nontrivial X) : omegaOf (N.semidirected hN hBin hX) = omegaMinus N := by
  unfold omegaOf omegaMinus
  rw [groveOf_semidirected hN hBin hLevel hX]

namespace L25

open Quartet PhyloNetwork PhyloNetwork.Level1

/-! ### Walks of `N_c⁻` and of `N` -/

section Walks

variable {q : Finset X}

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Vertices identified by the contraction are joined by contracted arcs. -/
theorem walks_of_eqvGen {a b : V} (h : Relation.EqvGen (contractRel N q) a b) :
    N.graph.Walks (contractedArcs N q) a b := by
  induction h with
  | rel x y hxy =>
    obtain ⟨f, hf, rfl, rfl⟩ := hxy
    exact .single ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩
  | refl => exact .refl
  | symm x y _ ih => exact N.graph.walks_symm ih
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Two vertices in one class of the contracted graph are joined by contracted arcs. -/
theorem walks_contracted_of_toV_eq {a b : V} {ha : IsKept N q a} {hb : IsKept N q b} (h : toV ha = toV hb) :
    N.graph.Walks (contractedArcs N q) a b :=
  walks_of_eqvGen (Quot.eqvGen_exact (congrArg Subtype.val h))

/-- The arcs of `N` that a set `A` of edges of the contracted graph allows: the arcs of its edges, and the contracted
arcs. -/
def tildeLift (A : Set (TildeE N q)) : Set E := {g | g ∈ contractedArcs N q ∨ ∃ f ∈ A, f.1 = g}

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **A walk of the contracted graph is a walk of `N`** on the arcs of its edges and the contracted arcs, between any
vertices of its end classes. -/
theorem walks_of_tilde {A : Set (TildeE N q)} {a : V} (ha : IsKept N q a) {w : TildeV N q}
    (h : (tildeGraph N q).Walks A (toV ha) w) :
    ∀ b (hb : IsKept N q b), toV hb = w → N.graph.Walks (tildeLift A) a b := by
  have hmono : ∀ {u v : V}, N.graph.Walks (contractedArcs N q) u v → N.graph.Walks (tildeLift A) u v :=
    fun h => DirectedMultigraph.walks_mono (fun g hg => Or.inl hg) h
  induction h with
  | refl =>
    intro b hb hbw
    exact hmono (walks_contracted_of_toV_eq hbw.symm)
  | @tail w₁ w₂ _ hstep ih =>
    intro b hb hbw
    obtain ⟨f, hf, hl⟩ := hstep
    have hfl : f.1 ∈ tildeLift A := Or.inr ⟨f, hf, rfl⟩
    rcases hl with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have h₁ := ih (N.graph.source f.1) (isKept_source f.2.1) hs
      have h₂ := hmono (walks_contracted_of_toV_eq (ha := isKept_target f.2.1) (hb := hb) (ht.trans hbw.symm))
      exact (h₁.tail ⟨f.1, hfl, Or.inl ⟨rfl, rfl⟩⟩).trans h₂
    · have h₁ := ih (N.graph.target f.1) (isKept_target f.2.1) ht
      have h₂ := hmono (walks_contracted_of_toV_eq (ha := isKept_source f.2.1) (hb := hb) (hs.trans hbw.symm))
      exact (h₁.tail ⟨f.1, hfl, Or.inr ⟨rfl, rfl⟩⟩).trans h₂

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- **A walk of `N` on kept arcs is a walk of the contracted graph**, on the edges of its arcs that are not
contracted. -/
theorem walks_tilde_of_walks {A : Set (TildeE N q)} {B : Set E} (hB : B ⊆ trekArcs N q)
    (hA : ∀ f : TildeE N q, f.1 ∈ B → f ∈ A) {a b : V} (h : N.graph.Walks B a b) (ha : IsKept N q a) :
    ∀ hb : IsKept N q b, (tildeGraph N q).Walks A (toV ha) (toV hb) := by
  induction h with
  | refl => exact fun _ => .refl
  | @tail u v _ huv ih =>
    intro hv
    obtain ⟨g, hg, hl⟩ := huv
    have hgK := hB hg
    have hu : IsKept N q u := by
      rcases hl with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact h₁ ▸ isKept_source hgK
      · exact h₂ ▸ isKept_target hgK
    refine (ih hu).trans ?_
    by_cases hc : g ∈ contractedArcs N q
    · have heq : toV hu = toV hv := by
        rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact toV_eq_of_mem_contractedArcs hc
        · exact (toV_eq_of_mem_contractedArcs hc).symm
      rw [heq]
    · refine .single ⟨⟨g, hgK, hc⟩, hA _ hg, ?_⟩
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A walk on arcs whose ends are each joined on `B` is a walk on `B`. -/
theorem walks_of_forall_walks {W F : Type*} {G : DirectedMultigraph W F} {A B : Set F}
    (hAB : ∀ g ∈ A, G.Walks B (G.source g) (G.target g)) {u v : W} (h : G.Walks A u v) : G.Walks B u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨g, hg, hl⟩ := hstep
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.trans (hAB g hg)
    · exact ih.trans (G.walks_symm (hAB g hg))

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A directed path on arcs of `F` is a walk on `F`. -/
theorem walks_of_isDirPath_of_mem {F : Set E} {a b : V} {p : List E} (hp : N.IsDirPath a p b)
    (hF : ∀ f ∈ p, f ∈ F) : N.graph.Walks F a b := by
  induction p generalizing a with
  | nil =>
    obtain rfl : a = b := hp
    exact .refl
  | cons e p ih =>
    obtain ⟨rfl, hp⟩ := hp
    exact Relation.ReflTransGen.head ⟨e, hF e (by simp), Or.inl ⟨rfl, rfl⟩⟩
      (ih hp fun f hf => hF f (by simp [hf]))

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A contracted arc is an arc of `N⁻`. -/
theorem mem_trekArcs_of_mem_contractedArcs {g : E} (hg : g ∈ contractedArcs N q) : g ∈ trekArcs N q := by
  obtain ⟨h, hQ, -, hb⟩ := hg
  exact hQ.2 g hb

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- An arc into a hybrid node at which a contracted arc ends is contracted: it is on the same cycle. -/
theorem mem_contractedArcs_of_hybrid (hN : N.IsPhylogenetic) {f k : E}
    (hf : 2 ≤ N.graph.indegree (N.graph.target f)) (hk : k ∈ contractedArcs N q)
    (hkf : N.graph.source k = N.graph.target f ∨ N.graph.target k = N.graph.target f) :
    f ∈ contractedArcs N q := by
  obtain ⟨h', hQ, h3, hkb⟩ := hk
  have hv : N.graph.blobSetoid h' (N.graph.target f) := by
    rcases hkf with h₁ | h₁
    · exact h₁ ▸ (mem_blobArcs_iff.1 hkb).1
    · exact h₁ ▸ (mem_blobArcs_iff.1 hkb).2
  refine ⟨h', hQ, h3, mem_blobArcs_iff.2 ⟨?_, hv⟩⟩
  exact sameBlob_trans hv (sameBlob_symm (sameBlob_of_not_isBridge (not_isBridge_of_two_le_indegree hN hf)))

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The class of the target of a hybrid edge of the contracted graph is that vertex alone. -/
theorem eq_of_toV_eq_of_hybrid (hN : N.IsPhylogenetic) {f : TildeE N q}
    (hf : 2 ≤ N.graph.indegree (N.graph.target f.1)) {b : V} {hb : IsKept N q b}
    (h : toV hb = toV (isKept_target f.2.1)) : b = N.graph.target f.1 := by
  have hS : ∀ k ∈ contractedArcs N q, ¬ N.graph.Crosses k {N.graph.target f.1} := by
    intro k hk hc
    refine f.2.2 (mem_contractedArcs_of_hybrid hN hf hk ?_)
    rcases hc with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact Or.inl h₁
    · exact Or.inr h₁
  exact (mem_iff_of_toV_eq hS h).2 rfl

end Walks

/-! ### The cycles that are contracted -/

section Cycle

omit [Fintype X] [DecidableEq X] in
/-- **The hybrid edge of a cycle that `c` deletes has its ends joined by the arcs of the cycle that `c` keeps**: from
its source up its side of the cycle to the top, down the other side, and by the other hybrid edge, which `c` keeps. -/
theorem walks_cycle_of_mem_deletedArcs (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) {h : V}
    (hh₂ : 2 ≤ N.graph.indegree h) (c : N.ParentChoice) {g : E} (hg : g ∈ N.graph.blobArcs h)
    (hgD : g ∈ N.deletedArcs c) :
    N.graph.Walks {k | k ∈ N.graph.blobArcs h ∧ k ∉ N.deletedArcs c} (N.graph.source g) (N.graph.target g) := by
  have hdel : ∀ {f : E}, f ∈ N.graph.blobArcs h → f ∈ N.deletedArcs c → N.graph.target f = h := fun hf hfD =>
    reticulation_unique hN hLevel (mem_blobArcs_iff.1 hf).2 ((isDeletion_deletedArcs hN c).hybrid _ hfD) .refl hh₂
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  -- the arcs of a side of the cycle are kept
  have hside : ∀ {k k' : E} {p p' : List E}, BlobCycle N h h T k k' p p' →
      ∀ f ∈ p, f ∈ N.graph.blobArcs h ∧ f ∉ N.deletedArcs c := by
    intro k k' p p' C' f hf
    have hfb := mem_blobArcs_iff.2 (C'.sameBlob_of_mem hN (List.mem_append_left _ hf))
    refine ⟨hfb, fun hfD => C'.reticulation_notMem_left hN ?_⟩
    rw [← hdel hfb hfD]
    exact List.mem_map_of_mem hf
  have key : ∀ {k k' : E} {p p' : List E}, BlobCycle N h h T k k' p p' → g = k →
      N.graph.Walks {k | k ∈ N.graph.blobArcs h ∧ k ∉ N.deletedArcs c} (N.graph.source g) (N.graph.target g) := by
    intro k k' p p' C' hgk
    subst hgk
    have hk' : k' ∉ N.deletedArcs c := by
      intro hk'
      have hr := (c ⟨h, reticulation_ne_root hN hh₂⟩).property
      rcases C'.arcs _ hr with h' | h'
      · exact notMem_deletedArcs_choice c _ (h' ▸ hgD)
      · exact notMem_deletedArcs_choice c _ (h' ▸ hk')
    have hk'b : k' ∈ N.graph.blobArcs h :=
      mem_blobArcs_iff.2 ⟨C'.swap.source₁_sameBlob hN, C'.target₂ ▸ C'.reticulation⟩
    have hw₁ := walks_of_isDirPath_of_mem (F := {k | k ∈ N.graph.blobArcs h ∧ k ∉ N.deletedArcs c}) C'.left
      (hside C')
    have hw₂ := walks_of_isDirPath_of_mem (F := {k | k ∈ N.graph.blobArcs h ∧ k ∉ N.deletedArcs c}) C'.right
      (hside C'.swap)
    exact ((N.graph.walks_symm hw₁).trans hw₂).tail
      ⟨k', ⟨hk'b, hk'⟩, Or.inl ⟨rfl, C'.target₂.trans C'.target₁.symm⟩⟩
  rcases C.arcs g (hdel hg hgD) with rfl | rfl
  · exact key C rfl
  · exact key C.swap rfl

end Cycle

/-! ### The tree of a parent choice in `N` -/

section Tree

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- No arc kept by `c` other than `e` crosses the vertices below the target of `e` along the kept arcs. -/
theorem not_crosses_below (hN : N.IsPhylogenetic) (c : N.ParentChoice) {e f : E} (he : e ∉ N.deletedArcs c)
    (hf : f ∉ N.deletedArcs c) (hfe : f ≠ e) :
    ¬ N.graph.Crosses f {v | N.ReachesOff (N.deletedArcs c) (N.graph.target e) v} := by
  rintro (⟨hs, ht⟩ | ⟨ht, hs⟩)
  · exact ht (ReachesOff.tail_arc hs hf)
  · exact hs (GB.reachesOff_source_of_target hN c hf he hfe ht)

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- A walk from the target of the kept arc `e` on kept arcs other than `e` stays below it. -/
theorem reachesOff_of_walks (hN : N.IsPhylogenetic) (c : N.ParentChoice) {e : E} (he : e ∉ N.deletedArcs c)
    {G : Set E} (hG : ∀ g ∈ G, g ∉ N.deletedArcs c ∧ g ≠ e) {v : V} (h : N.graph.Walks G (N.graph.target e) v) :
    N.ReachesOff (N.deletedArcs c) (N.graph.target e) v := by
  have := N.graph.mem_iff_mem_of_walks (S := {u | N.ReachesOff (N.deletedArcs c) (N.graph.target e) u})
    (fun g hg => not_crosses_below hN c he (hG g hg).1 (hG g hg).2) h
  exact this.1 Relation.ReflTransGen.refl

omit [DecidableEq X] in
/-- An arc below `LSA(X)` is an arc of `N⁻`. -/
theorem mem_trekArcs_of_reaches (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : Nontrivial X) {g : E}
    (hg : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source g)) : g ∈ trekArcs N univ := by
  have : Nonempty X := by
    obtain ⟨x, -⟩ := exists_pair_ne X
    exact ⟨x⟩
  exact CC.mem_trekArcs_univ hN hBin hLevel hg

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- The source of an arc of `N⁻` is below `LSA(X)`. -/
theorem reaches_source_of_mem_trekArcs (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hX : Nontrivial X) {g : E}
    (hg : g ∈ trekArcs N univ) :
    N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source g) :=
  (Quartet.mem_belowArcs_of_mem_trekArcs (Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩) hX hg).1

omit [DecidableEq X] in
/-- A kept path from the target of an arc `e` of `N⁻` is a walk on the arcs of `N⁻` kept by `c` other than `e`. -/
theorem walks_of_reachesOff (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : Nontrivial X) (c : N.ParentChoice) {e : E} (heK : e ∈ trekArcs N univ) {v : V}
    (h : N.ReachesOff (N.deletedArcs c) (N.graph.target e) v) :
    N.graph.Walks {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c ∧ g ≠ e} (N.graph.target e) v := by
  have hl := reaches_source_of_mem_trekArcs hN hBin hX heK
  refine DirectedMultigraph.walks_mono ?_ (GB.walks_of_reachesOff h)
  rintro g ⟨hgD, hgs⟩
  refine ⟨mem_trekArcs_of_reaches hN hBin hLevel hX ((hl.tail ⟨e, rfl, rfl⟩).trans hgs), hgD, ?_⟩
  rintro rfl
  exact not_reaches_target_source hN.acyclic _ hgs

omit [DecidableEq X] in
/-- The arcs of `N⁻` kept by `c` join `LSA(X)` to every vertex below it. -/
theorem walks_lsa (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : Nontrivial X)
    (c : N.ParentChoice) {w : V} (hw : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) w) :
    N.graph.Walks {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c} (lsa hN Set.univ Set.univ_nonempty) w := by
  refine DirectedMultigraph.walks_mono ?_ (GB.walks_of_reachesOff (GB.reachesOff_lsa hN hBin hX c hw))
  rintro g ⟨hgD, hgs⟩
  exact ⟨mem_trekArcs_of_reaches hN hBin hLevel hX hgs, hgD⟩

omit [DecidableEq X] in
/-- The arcs of `N⁻` kept by `c` join all the taxa. -/
theorem walks_leaf (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : Nontrivial X)
    (c : N.ParentChoice) (x y : X) :
    N.graph.Walks {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c} (N.leaf x) (N.leaf y) := by
  have hst := (lsa_spec hN Set.univ Set.univ_nonempty).1
  exact (N.graph.walks_symm (walks_lsa hN hBin hLevel hX c (hst.reaches_leaf hN (Set.mem_univ x)))).trans
    (walks_lsa hN hBin hLevel hX c (hst.reaches_leaf hN (Set.mem_univ y)))

omit [DecidableEq X] in
/-- **The taxa joined to the source of a kept arc `e` of `N⁻` by the other kept arcs of `N⁻` are those out of its
cluster.** -/
theorem walks_source_iff (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : Nontrivial X) (c : N.ParentChoice) {e : E} (heK : e ∈ trekArcs N univ) (he : e ∉ N.deletedArcs c) (x : X) :
    N.graph.Walks {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c ∧ g ≠ e} (N.graph.source e) (N.leaf x) ↔
      x ∉ N.displayedCluster c (N.graph.target e) := by
  rw [mem_displayedCluster]
  have hG : ∀ g ∈ {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c ∧ g ≠ e}, g ∉ N.deletedArcs c ∧ g ≠ e :=
    fun g hg => ⟨hg.2.1, hg.2.2⟩
  constructor
  · intro h hx
    have h₁ := walks_of_reachesOff hN hBin hLevel hX c heK hx
    have h₂ := reachesOff_of_walks hN c he hG (h₁.trans (N.graph.walks_symm h))
    exact not_reaches_target_source hN.acyclic e h₂.reaches
  · intro hx
    have hst := (lsa_spec hN Set.univ Set.univ_nonempty).1
    have hw := (N.graph.walks_symm (walks_lsa hN hBin hLevel hX c (hst.reaches_leaf hN (Set.mem_univ x)))).trans
      (walks_lsa hN hBin hLevel hX c (reaches_source_of_mem_trekArcs hN hBin hX heK))
    have hsub : {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c} \ {e} ⊆
        {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c ∧ g ≠ e} :=
      fun g ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩
    rcases GB.walks_diff_or e hw with h | h | h
    · exact N.graph.walks_symm (DirectedMultigraph.walks_mono hsub h)
    · exact N.graph.walks_symm (DirectedMultigraph.walks_mono hsub h)
    · exact absurd (reachesOff_of_walks hN c he hG (N.graph.walks_symm (DirectedMultigraph.walks_mono hsub h))) hx

end Tree

/-! ### The tree of a parent choice in `N_c⁻` -/

section Contracted

/-- The edges of `N_c⁻` whose arcs the parent choice `c` deletes. -/
def delSetC (c : N.ParentChoice) : Set (TildeE N univ) := {f | f.1 ∈ N.deletedArcs c}

omit [DecidableEq X] in
/-- **The walks of `N_c⁻` are walks of `N`**: for a set `B` of arcs of `N⁻` that contains the contracted arcs kept by
`c`, the walks of `N_c⁻` on the edges whose arcs are in `B` are the walks of `N` on `B`. A contracted arc that `c`
deletes has its ends joined by the arcs of its cycle that `c` keeps (`walks_cycle_of_mem_deletedArcs`), and the other
contracted arcs are in `B`. -/
theorem walks_tilde_iff (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (c : N.ParentChoice) {A : Set (TildeE N univ)} {B : Set E} (hB₁ : B ⊆ trekArcs N univ)
    (hB₂ : ∀ g ∈ contractedArcs N univ, g ∉ N.deletedArcs c → g ∈ B) (hA : ∀ f, f ∈ A ↔ f.1 ∈ B) {a b : V}
    (ha : IsKept N univ a) (hb : IsKept N univ b) :
    (tildeGraph N univ).Walks A (toV ha) (toV hb) ↔ N.graph.Walks B a b := by
  constructor
  · intro h
    refine walks_of_forall_walks (fun g hg => ?_) (walks_of_tilde ha h b hb rfl)
    rcases hg with hc | ⟨f, hf, rfl⟩
    · by_cases hgD : g ∈ N.deletedArcs c
      · obtain ⟨h', hQ, h3, hgb⟩ := id hc
        refine DirectedMultigraph.walks_mono ?_ (walks_cycle_of_mem_deletedArcs hN hBin hLevel hQ.1 c hgb hgD)
        rintro k ⟨hkb, hkD⟩
        exact hB₂ k ⟨h', hQ, h3, hkb⟩ hkD
      · exact .single ⟨g, hB₂ g hc hgD, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨f.1, (hA f).1 hf, Or.inl ⟨rfl, rfl⟩⟩
  · intro h
    exact walks_tilde_of_walks hB₁ (fun f hf => (hA f).2 hf) h ha hb

omit [DecidableEq X] in
/-- The walks of `N_c⁻` on the edges kept by `c` other than `f` are those of `N` on the arcs of `N⁻` kept by `c` other
than `f`. -/
theorem walks_tilde_iff_diff (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (c : N.ParentChoice) {f : TildeE N univ} {a b : V} (ha : IsKept N univ a) (hb : IsKept N univ b) :
    (tildeGraph N univ).Walks ((delSetC c)ᶜ \ {f}) (toV ha) (toV hb) ↔
      N.graph.Walks {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c ∧ g ≠ f.1} a b := by
  refine walks_tilde_iff hN hBin hLevel c (A := (delSetC c)ᶜ \ {f})
    (B := {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c ∧ g ≠ f.1}) (fun g hg => hg.1) (fun g hg hgD => ?_)
    (fun f' => ?_) ha hb
  · exact ⟨mem_trekArcs_of_mem_contractedArcs hg, hgD, fun h => f.2.2 (h ▸ hg)⟩
  · constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨f'.2.1, h₁, fun h => h₂ (Subtype.ext h)⟩
    · rintro ⟨-, h₁, h₂⟩
      exact ⟨h₁, fun h => h₂ (congrArg Subtype.val h)⟩

omit [DecidableEq X] in
/-- `X` has at least two taxa. -/
theorem nontrivial (hX : 2 ≤ Fintype.card X) : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)

omit [DecidableEq X] in
/-- **The edges kept by `c` join all the taxa of `N_c⁻`.** -/
theorem walks_leaf_contracted (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 2 ≤ Fintype.card X) (c : N.ParentChoice) (x y : X) :
    (contractedMinus hN hX).graph.Walks (delSetC c)ᶜ ((contractedMinus hN hX).leaf x)
      ((contractedMinus hN hX).leaf y) := by
  have hX' := nontrivial hX
  refine walks_tilde_of_walks (B := {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c}) (fun g hg => hg.1)
    (fun f hf => hf.2) (walks_leaf hN hBin hLevel hX' c x y) (isKept_leaf' hN (by rwa [card_univ]) (mem_univ x))
    (isKept_leaf' hN (by rwa [card_univ]) (mem_univ y))

omit [DecidableEq X] in
/-- **The taxa joined to the target of a kept edge `f` of `N_c⁻` without `f` are the cluster of its target under
`c`.** -/
theorem side_target (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 2 ≤ Fintype.card X) (c : N.ParentChoice) {f : TildeE N univ} (hf : f ∉ delSetC c) (x : X) :
    (contractedMinus hN hX).graph.Walks ((delSetC c)ᶜ \ {f}) ((contractedMinus hN hX).graph.target f)
      ((contractedMinus hN hX).leaf x) ↔ x ∈ N.displayedCluster c (N.graph.target f.1) := by
  have hX' := nontrivial hX
  rw [mem_displayedCluster]
  refine (walks_tilde_iff_diff hN hBin hLevel c (isKept_target f.2.1)
    (isKept_leaf' hN (by rwa [card_univ]) (mem_univ x))).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact reachesOff_of_walks hN c hf (G := {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c ∧ g ≠ f.1})
      (fun g hg => ⟨hg.2.1, hg.2.2⟩) h
  · exact walks_of_reachesOff hN hBin hLevel hX' c f.2.1 h

omit [DecidableEq X] in
/-- **The taxa joined to the source of a kept edge `f` of `N_c⁻` without `f` are the others.** -/
theorem side_source (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 2 ≤ Fintype.card X) (c : N.ParentChoice) {f : TildeE N univ} (hf : f ∉ delSetC c) (x : X) :
    (contractedMinus hN hX).graph.Walks ((delSetC c)ᶜ \ {f}) ((contractedMinus hN hX).graph.source f)
      ((contractedMinus hN hX).leaf x) ↔ x ∉ N.displayedCluster c (N.graph.target f.1) :=
  (walks_tilde_iff_diff hN hBin hLevel c (isKept_source f.2.1)
    (isKept_leaf' hN (by rwa [card_univ]) (mem_univ x))).trans
    (walks_source_iff hN hBin hLevel (nontrivial hX) c f.2.1 hf x)

omit [DecidableEq X] in
/-- **Every edge of `N_c⁻` kept by `c` is a bridge of the kept edges.** -/
theorem not_walks (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 2 ≤ Fintype.card X) (c : N.ParentChoice) {f : TildeE N univ} (hf : f ∉ delSetC c) :
    ¬ (contractedMinus hN hX).graph.Walks ((delSetC c)ᶜ \ {f}) ((contractedMinus hN hX).graph.source f)
      ((contractedMinus hN hX).graph.target f) := by
  intro h
  have h' := (walks_tilde_iff_diff hN hBin hLevel c (isKept_source f.2.1) (isKept_target f.2.1)).1 h
  have h'' := reachesOff_of_walks hN c hf (G := {g | g ∈ trekArcs N univ ∧ g ∉ N.deletedArcs c ∧ g ≠ f.1})
    (fun g hg => ⟨hg.2.1, hg.2.2⟩) (N.graph.walks_symm h')
  exact not_reaches_target_source hN.acyclic f.1 h''.reaches

omit [DecidableEq X] in
/-- **`c` deletes a hybrid edge of `N_c⁻` into each hybrid node of `N_c⁻`**: the arc into it that `c` deletes is below
`LSA(X)`, so an arc of `N⁻`, and on the same cycle as the hybrid edge, so not contracted. -/
theorem exists_mem_delSetC (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 2 ≤ Fintype.card X) (c : N.ParentChoice) (e : TildeE N univ) (he : (contractedMinus hN hX).IsDirected e) :
    ∃ f ∈ delSetC c, (contractedMinus hN hX).IsDirected f ∧
      (contractedMinus hN hX).graph.target f = (contractedMinus hN hX).graph.target e := by
  have hX' := nontrivial hX
  have he' : 2 ≤ N.graph.indegree (N.graph.target e.1) := he
  by_cases heD : e.1 ∈ N.deletedArcs c
  · exact ⟨e, heD, he, rfl⟩
  have := hN.finite_arcs
  obtain ⟨g, hgt, hge⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < N.graph.indegree (N.graph.target e.1) by omega) e.1
  have hgt' : N.graph.target g = N.graph.target e.1 := hgt
  have hgD : g ∈ N.deletedArcs c := by
    refine mem_deletedArcs_of_ne (v := ⟨N.graph.target e.1, target_ne_root_of_isPhylogenetic hN e.1⟩) hgt' ?_
    rw [eq_choice_of_notMem_deletedArcs hN heD]
    exact hge
  -- `g` is below `LSA(X)`
  have hgK : g ∈ trekArcs N univ := by
    have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
    have hl := reaches_source_of_mem_trekArcs hN hBin hX' e.2.1
    refine mem_trekArcs_of_reaches hN hBin hLevel hX'
      ((Allman2023.mem_belowArcs_univ_iff hNB hX' g).2 fun hr => ?_).1
    rw [hgt'] at hr
    exact not_reaches_target_source hN.acyclic e.1 (hr.trans hl)
  have hgc : g ∉ contractedArcs N univ := fun hc =>
    e.2.2 (mem_contractedArcs_of_hybrid hN he' hc (Or.inr hgt'))
  refine ⟨⟨g, hgK, hgc⟩, hgD, ?_, ?_⟩
  · show 2 ≤ N.graph.indegree (N.graph.target g)
    rwa [hgt']
  · show toV (isKept_target hgK) = toV (isKept_target e.2.1)
    exact Subtype.ext (congrArg (Quot.mk _) hgt')

/-- **A side of the tree of `c` is the cluster of an arc of `N⁻` that `c` keeps and that is not contracted, or its
complement.** A split of the tree of `c` is the split of the cluster of a bridge, or of an arc of a cycle of size at
least `4` (`GS.mem_splitsOf_displayedSides_iff`), and neither arc is on a 2- or 3-cycle. -/
theorem exists_arc_of_mem_displayedSides (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 2 ≤ Fintype.card X) (c : N.ParentChoice) {A : Finset X} (hA : A ∈ N.displayedSides c) :
    (A.Nonempty ∧ Aᶜ.Nonempty) ∧ ∃ e, e ∉ N.deletedArcs c ∧ e ∈ trekArcs N univ ∧ e ∉ contractedArcs N univ ∧
      (N.displayedCluster c (N.graph.target e) = A ∨ N.displayedCluster c (N.graph.target e) = Aᶜ) := by
  have hX' := nontrivial hX
  have hne : A.Nonempty ∧ Aᶜ.Nonempty := by
    rcases (mem_unroot (G := N.displayedClusters c)).1 hA with ⟨hAG, hAu⟩ | ⟨hAG, hAu⟩
    · refine ⟨ne_empty_iff_nonempty.1 (mem_displayedClusters.1 hAG).1, ?_⟩
      by_contra hc
      rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hc
      exact hAu hc
    · refine ⟨?_, ne_empty_iff_nonempty.1 (mem_displayedClusters.1 hAG).1⟩
      by_contra hc
      rw [not_nonempty_iff_eq_empty] at hc
      rw [hc] at hAu
      exact hAu (by simp)
  refine ⟨hne, ?_⟩
  let s : Split X := ⟨{A, Aᶜ}, A, hne.1, hne.2, rfl⟩
  have hs : s ∈ splitsOf (N.displayedSides c) := GS.mem_splitsOf_iff.2 ⟨A, by simp [s], hA⟩
  have hmem : ∀ {B : Finset X}, B ∈ s.val → B = A ∨ B = Aᶜ := fun hB => by simpa [s] using hB
  have htrek : ∀ {e : E}, Quartet.IsMinusArc N e → e ∈ trekArcs N univ := fun he =>
    mem_trekArcs_of_reaches hN hBin hLevel hX' (he _ (lsa_spec hN Set.univ Set.univ_nonempty))
  rcases (GS.mem_splitsOf_displayedSides_iff hN hBin hLevel c s).1 hs with hcut | ⟨h, hbig, e, heb, hce⟩
  · obtain ⟨e, heD, hem, hbr, hcl⟩ := (GS.mem_splitsOf_treeOfBlobs_iff hN c s).1 hcut
    exact ⟨e, heD, htrek hem, fun ⟨_, _, _, hb⟩ => hb.1 hbr, hmem hcl⟩
  · obtain ⟨heD, hem, -, -, hcl, -⟩ := hce
    refine ⟨e, heD, htrek hem, ?_, hmem hcl⟩
    rintro ⟨h', hQ', h3, heb'⟩
    have hhh : h = h' := reticulation_unique hN hLevel (v := h) .refl hbig.1.1
      (sameBlob_trans (mem_blobArcs_iff.1 heb).1 (sameBlob_symm (mem_blobArcs_iff.1 heb').1)) hQ'.1
    subst hhh
    have := hbig.2
    omega

/-- **The tree that Definition 13 reads on `N_c⁻` after deleting the edges that `c` deletes is the tree of `c`.** The
sides of the edges kept are the clusters of `c` and their complements (`side_target`, `side_source`); conversely a
side of the tree of `c` is the cluster of the target of an edge of `N_c⁻` kept by `c`, or its complement
(`exists_arc_of_mem_displayedSides`). -/
theorem minusTreeSides_delSetC (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 2 ≤ Fintype.card X) (c : N.ParentChoice) :
    minusTreeSides (contractedMinus hN hX) (delSetC c) = N.displayedSides c := by
  ext A
  simp only [minusTreeSides, mem_filter, mem_univ, true_and]
  have hiff : ∀ f : TildeE N univ, f ∉ delSetC c →
      (((∀ x, x ∈ A ↔ (contractedMinus hN hX).graph.Walks ((delSetC c)ᶜ \ {f})
        ((contractedMinus hN hX).graph.target f) ((contractedMinus hN hX).leaf x)) ∨
      ∀ x, x ∈ A ↔ (contractedMinus hN hX).graph.Walks ((delSetC c)ᶜ \ {f})
        ((contractedMinus hN hX).graph.source f) ((contractedMinus hN hX).leaf x)) ↔
      (A = N.displayedCluster c (N.graph.target f.1) ∨ A = (N.displayedCluster c (N.graph.target f.1))ᶜ)) := by
    intro f hf
    simp only [side_target hN hBin hLevel hX c hf, side_source hN hBin hLevel hX c hf, Finset.ext_iff, mem_compl]
  constructor
  · rintro ⟨hA, hAc, f, hf, hside⟩
    rw [displayedSides, mem_unroot]
    rcases (hiff f hf).1 hside with rfl | rfl
    · refine Or.inl ⟨mem_displayedClusters.2 ⟨hA.ne_empty, _, rfl⟩, fun h => ?_⟩
      rw [h, compl_univ] at hAc
      exact Finset.not_nonempty_empty hAc
    · refine Or.inr ⟨mem_displayedClusters.2 ⟨hAc.ne_empty, _, by rw [compl_compl]⟩, fun h => ?_⟩
      rw [compl_compl] at h
      rw [h, compl_univ] at hA
      exact Finset.not_nonempty_empty hA
  · intro hA
    obtain ⟨⟨hne, hcne⟩, e, heD, heK, hnc, hcl⟩ := exists_arc_of_mem_displayedSides hN hBin hLevel hX c hA
    refine ⟨hne, hcne, ⟨e, heK, hnc⟩, heD, (hiff ⟨e, heK, hnc⟩ heD).2 ?_⟩
    rcases hcl with h | h
    · exact Or.inl h.symm
    · refine Or.inr ?_
      show A = (N.displayedCluster c (N.graph.target e))ᶜ
      rw [h, compl_compl]

omit [Fintype V] [DecidableEq X] in
/-- **A set of edges of `N_c⁻` with a hybrid edge into each hybrid node contains the edges that some parent choice
deletes**: at a hybrid node of `N_c⁻`, a parent choice keeps the parent other than a hybrid edge in the set. -/
theorem exists_delSetC_subset (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hX : 2 ≤ Fintype.card X)
    {D : Set (TildeE N univ)}
    (hD : ∀ e, (contractedMinus hN hX).IsDirected e → ∃ f ∈ D, (contractedMinus hN hX).IsDirected f ∧
      (contractedMinus hN hX).graph.target f = (contractedMinus hN hX).graph.target e) :
    ∃ c : N.ParentChoice, delSetC c ⊆ D := by
  have := hN.finite_arcs
  have hloc : ∀ v : {v : V // v ≠ N.root}, ∃ g : E, N.graph.target g = v.val ∧
      ∀ f : TildeE N univ, N.graph.target f.1 = v.val → f.1 ≠ g → f ∈ D := by
    intro v
    by_cases hdir : ∃ f₀ : TildeE N univ, N.graph.target f₀.1 = v.val ∧ 2 ≤ N.graph.indegree (N.graph.target f₀.1)
    · obtain ⟨f₀, hf₀v, hf₀d⟩ := hdir
      obtain ⟨f₁, hf₁D, -, hf₁t⟩ := hD f₀ hf₀d
      have hf₁v : N.graph.target f₁.1 = v.val :=
        (eq_of_toV_eq_of_hybrid hN hf₀d (hb := isKept_target f₁.2.1) hf₁t).trans hf₀v
      have h2 : 2 ≤ N.graph.indegree v.val := hf₀v ▸ hf₀d
      have hin : N.graph.indegree v.val = 2 := by
        have hout : N.graph.outdegree v.val ≠ 0 := by
          intro h0
          obtain ⟨x, hx⟩ := (hN.leaves _).1 h0
          have := hN.leaf_indegree x
          rw [hx] at this
          omega
        have := hBin.2 v.val v.2 hout
        omega
      obtain ⟨k₁, k₂, -, hset⟩ := Set.ncard_eq_two.mp hin
      have hmem : ∀ a, N.graph.target a = v.val → a = k₁ ∨ a = k₂ := fun a ha => by
        have : a ∈ ({k₁, k₂} : Set E) := hset ▸ ha
        simpa using this
      obtain ⟨g, hgv, hgf₁⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < N.graph.indegree v.val by omega) f₁.1
      refine ⟨g, hgv, fun f hfv hfg => ?_⟩
      have hff : f.1 = f₁.1 := by
        rcases hmem _ hfv with h1 | h1 <;> rcases hmem _ hgv with h2 | h2 <;> rcases hmem _ hf₁v with h3 | h3 <;>
          first
          | exact h1.trans h3.symm
          | exact absurd (h1.trans h2.symm) hfg
          | exact absurd (h2.trans h3.symm) hgf₁
      rw [Subtype.ext hff]
      exact hf₁D
    · by_cases hex : ∃ f₀ : TildeE N univ, N.graph.target f₀.1 = v.val
      · obtain ⟨f₀, hf₀v⟩ := hex
        refine ⟨f₀.1, hf₀v, fun f hfv hff₀ => absurd ⟨f₀, hf₀v, ?_⟩ hdir⟩
        exact two_le_indegree_of_ne hN (Ne.symm hff₀) (hf₀v.trans hfv.symm)
      · obtain ⟨g, hg⟩ := (N.graph.one_le_indegree_iff v.val).mp (hN.nonroot_indegree v.val v.2)
        exact ⟨g, hg, fun f hfv _ => absurd ⟨f, hfv⟩ hex⟩
  choose g hg hgD using hloc
  refine ⟨fun v => ⟨g v, hg v⟩, fun f hf => ?_⟩
  have hne := hf (target_ne_root_of_isPhylogenetic hN f.1)
  exact hgD _ f rfl (Ne.symm hne)

end Contracted

end L25

/-- **Lemma 25** (`lem:23cycle`), its proof: "If one or the other hybrid edge in a 2- or 3-cycle on `N⁻` is deleted, the
resulting network has the same topology as obtained by contracting the cycle. Thus `N⁻` and `N_c⁻` display the same
topological trees" (lines 1247-1249). -/
theorem groveOf_contractedMinus (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 2 ≤ Fintype.card X) : groveOf (contractedMinus hN hX) = grove N := by
  ext T
  simp only [groveOf, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨D, hD, hconn, -, rfl⟩
    obtain ⟨c, hc⟩ := L25.exists_delSetC_subset hN hBin hX hD
    refine mem_image.2 ⟨c, mem_univ _, ?_⟩
    rw [GB.minusTreeSides_eq_of_subset _ hc hconn fun e he => L25.not_walks hN hBin hLevel hX c he,
      L25.minusTreeSides_delSetC hN hBin hLevel hX c]
  · intro hT
    obtain ⟨c, -, rfl⟩ := mem_image.1 hT
    exact ⟨L25.delSetC c, L25.exists_mem_delSetC hN hBin hLevel hX c, L25.walks_leaf_contracted hN hBin hLevel hX c,
      fun e he _ => L25.not_walks hN hBin hLevel hX c he, (L25.minusTreeSides_delSetC hN hBin hLevel hX c).symm⟩

/-- **Lemma 25** (`lem:23cycle`): "Let `N_c⁻` be the graph obtained from a level-1 binary network `N⁻` by contracting each
2- and 3-cycle to a vertex and then suppressing degree 2 nodes. Then `ω_{N_c⁻} = ω_{N⁻}`" (lines 1242-1246), with `N_c⁻`
the contracted graph before the suppression (`contractedMinus`, whose docstring gives the departure). The hypothesis
`2 ≤ |X|`, which the paper does not have, is that of the construction of `N_c⁻`; with one taxon `Split X` is empty. -/
theorem lemma25 (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne) (hX : 2 ≤ Fintype.card X) :
    omegaOf (contractedMinus hN hX) = omegaMinus N := by
  unfold omegaOf omegaMinus
  rw [groveOf_contractedMinus hN hBin hLevel hX]

end Nanuq
