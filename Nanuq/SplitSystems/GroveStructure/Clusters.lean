module

public import Nanuq.SplitSystems.Splits
public import Nanuq.Networks.Semidirected

/-!
# The clusters of a tree of the grove

A parent choice `c` keeps one parent arc at each vertex other than the root; the kept arcs form a spanning arborescence,
and the cluster of a vertex `v` in the tree `T_c` is `N.displayedCluster c v`, the taxa that `v` reaches along kept arcs.
This module computes these clusters on a binary level-1 network, for the sides of the splits of `T_c`.

* `displayedCluster_eq_of_crosses`: an arc kept by `c` that is the only kept arc crossing a set of vertices `S`, entering
  it, has as its cluster the taxa in `S`.
* `displayedCluster_target_of_isBridge`: the cluster of a bridge is the set of taxa below it, whatever the choice.
* `isMinusArc_of_mem_of_notMem`: an arc with a single parent whose cluster is a proper nonempty set of taxa is an arc
  of `N⁻`, below the least stable ancestor of the taxa.
* `mem_splitsOf_treeOfBlobs_iff`: the cut splits of `N⁻` are the splits of the clusters of its bridges.
* `IsVAtt`, `mem_displayedCluster_of_side`: on the cycle of a reticulation `h`, an arc of the cycle that is, with deleted
  arcs, the only arc between a set `Q` of vertices of the cycle and the others, has as its cluster the taxa attached
  to the cycle at `Q`.
* `exists_attachment_of_cluster`: the cluster of a vertex off the cycle, or of its top, or its complement, is inside a
  single block of the cycle.
* `eq_of_notMem_blobArcs`, `sameBlock_of_isAttachment`, `hasCutSplit_attachments`: on a binary network a vertex of a
  cycle has one arc off the cycle, so the taxa attached at it form one block, the side of a cut edge.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.GS

variable {V E X : Type*} {N : RootedNetwork V E X}

/-! ### Splits -/

section Splits

variable [Fintype X] [DecidableEq X]

/-- The complement of a side of a split is its other side. -/
theorem compl_mem_split {s : Split X} {A : Finset X} (hA : A ∈ s.val) : Aᶜ ∈ s.val := by
  obtain ⟨B, -, -, hs⟩ := s.property
  rw [hs] at hA ⊢
  simp only [mem_insert, mem_singleton] at hA ⊢
  rcases hA with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (compl_compl B)

/-- The sides of a split are its two parts. -/
theorem mem_split_iff {s : Split X} {A B : Finset X} (hA : A ∈ s.val) : B ∈ s.val ↔ B = A ∨ B = Aᶜ := by
  obtain ⟨C, -, -, hs⟩ := s.property
  rw [hs] at hA ⊢
  simp only [mem_insert, mem_singleton] at hA ⊢
  rcases hA with rfl | rfl
  · rfl
  · rw [compl_compl]
    tauto

/-- A side of a split is nonempty, and so is its complement. -/
theorem nonempty_of_mem_split {s : Split X} {A : Finset X} (hA : A ∈ s.val) : A.Nonempty ∧ Aᶜ.Nonempty := by
  obtain ⟨B, hB, hBc, hs⟩ := s.property
  rw [hs] at hA
  simp only [mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl
  · exact ⟨hB, hBc⟩
  · exact ⟨hBc, by rwa [compl_compl]⟩

/-- A split has a side holding a given taxon and missing another, when one of its sides separates them. -/
theorem exists_mem_notMem_of_mem_split {s : Split X} {A : Finset X} (hA : A ∈ s.val) :
    ∃ x y, x ∈ A ∧ y ∉ A := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_of_mem_split hA
  exact ⟨x, y, hx, mem_compl.1 hy⟩

/-- `s` is a split of `T` exactly when one of its sides is in `T`. -/
theorem mem_splitsOf_iff {T : Finset (Finset X)} {s : Split X} : s ∈ splitsOf T ↔ ∃ A ∈ s.val, A ∈ T := by
  simp [splitsOf]

end Splits

/-! ### Kept arcs -/

/-- A parent choice keeps every arc that is the only arc entering its target. -/
theorem notMem_deletedArcs_of_indegree (hN : N.IsPhylogenetic) (c : N.ParentChoice) {f : E}
    (hf : N.graph.indegree (N.graph.target f) ≤ 1) : f ∉ N.deletedArcs c := by
  intro hd
  have hv := PhyloNetwork.Level1.target_ne_root hN f
  exact hd hv (eq_of_indegree_le_one hN hf (c ⟨_, hv⟩).property)

/-- A bridge is the only arc entering its target. -/
theorem indegree_target_le_one_of_isBridge (hN : N.IsPhylogenetic) {f : E} (hf : N.graph.underlying.IsBridge f) :
    N.graph.indegree (N.graph.target f) ≤ 1 := by
  by_contra h
  exact not_isBridge_of_two_le_indegree hN (by omega) hf

/-- A kept path either avoids a vertex `w`, or passes through it. -/
theorem reachesOff_hasPathAvoiding_or {D : Set E} {u t w : V} (h : N.ReachesOff D u t) :
    N.HasPathAvoiding u t w ∨ (N.ReachesOff D u w ∧ N.ReachesOff D w t) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    by_cases htw : t = w
    · subst htw
      exact Or.inr ⟨.refl, .refl⟩
    · exact Or.inl ⟨htw, htw, .refl⟩
  | @head a b hab hbt ih =>
    obtain ⟨f, hf, rfl, rfl⟩ := hab
    by_cases ha : N.graph.source f = w
    · subst ha
      exact Or.inr ⟨.refl, Relation.ReflTransGen.head ⟨f, hf, rfl, rfl⟩ hbt⟩
    · rcases ih with ⟨hbw, htw, hp⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨ha, htw, hp.head ⟨⟨f, rfl, rfl⟩, ha, hbw⟩⟩
      · exact Or.inr ⟨Relation.ReflTransGen.head ⟨f, hf, rfl, rfl⟩ h₁, h₂⟩

/-! ### Clusters -/

section Clusters

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- **The cluster below a kept arc that is the only kept arc crossing a set of vertices.** If `e` enters `S` and every
other arc crossing `S` is deleted by `c`, the cluster of the target of `e` is the set of taxa in `S`: a kept path does
not leave `S`, and the kept path from the root to a taxon in `S` enters it through `e`. -/
theorem displayedCluster_eq_of_crosses (hN : N.IsPhylogenetic) (c : N.ParentChoice) {e : E}
    (he : e ∉ N.deletedArcs c) {S : Set V} (hS : ∀ f, N.graph.Crosses f S → f = e ∨ f ∈ N.deletedArcs c)
    (ht : N.graph.target e ∈ S) (hs : N.graph.source e ∉ S) :
    N.displayedCluster c (N.graph.target e) = univ.filter fun x => N.leaf x ∈ S := by
  have hD := isDeletion_deletedArcs hN c
  have hstay : ∀ {a b : V}, N.ReachesOff (N.deletedArcs c) a b → a ∈ S → b ∈ S := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | @tail y z _ hyz ih =>
      obtain ⟨f, hf, rfl, rfl⟩ := hyz
      by_contra hz
      rcases hS f (Or.inl ⟨ih, hz⟩) with rfl | hfD
      · exact hs ih
      · exact hf hfD
  have hroot : N.root ∉ S := fun hr => hs (hstay (hD.root_reachesOff hN _) hr)
  have henter : ∀ {z : V}, N.ReachesOff (N.deletedArcs c) N.root z → z ∈ S →
      N.ReachesOff (N.deletedArcs c) (N.graph.target e) z := by
    intro z hz
    induction hz with
    | refl => exact fun hr => absurd hr hroot
    | @tail y z _ hyz ih =>
      obtain ⟨f, hf, rfl, rfl⟩ := hyz
      intro hzS
      by_cases hy : N.graph.source f ∈ S
      · exact (ih hy).tail_arc hf
      · rcases hS f (Or.inr ⟨hzS, hy⟩) with rfl | hfD
        · exact .refl
        · exact absurd hfD hf
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_displayedCluster]
  exact ⟨fun hx => hstay hx ht, fun hx => henter (hD.root_reachesOff hN _) hx⟩

omit [DecidableEq X] in
/-- **The cluster of a bridge is the set of taxa below it**, under every parent choice. -/
theorem displayedCluster_target_of_isBridge (hN : N.IsPhylogenetic) (c : N.ParentChoice) {f : E}
    (hf : N.graph.underlying.IsBridge f) :
    N.displayedCluster c (N.graph.target f) =
      univ.filter fun x => N.graph.Reaches (N.graph.target f) (N.leaf x) := by
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hx
    exact (mem_displayedCluster.1 hx).reaches
  · intro hx
    exact mem_displayedCluster_of_dominates hN c (Nanuq.not_avoidingReach_of_isBridge hN hf hx)

omit [DecidableEq X] in
/-- **An arc with a proper nonempty cluster is an arc of `N⁻`.** For an arc `e` that is the only arc entering its
target, with a taxon `x` in its cluster under `c` and a taxon `y` out of it, every least stable ancestor `l` of the
taxa reaches the source of `e`. The kept path from the root to `x` through the target of `e` passes through `l`; not
after the target of `e`, since then all taxa would be in the cluster, so before it. -/
theorem isMinusArc_of_mem_of_notMem (hN : N.IsPhylogenetic) (c : N.ParentChoice) {e : E}
    (he : N.graph.indegree (N.graph.target e) ≤ 1) {x y : X} (hx : x ∈ N.displayedCluster c (N.graph.target e))
    (hy : y ∉ N.displayedCluster c (N.graph.target e)) : Quartet.IsMinusArc N e := by
  intro l hl
  have hD := isDeletion_deletedArcs hN c
  have hst := hl.1
  have hlall : ∀ z : X, N.ReachesOff (N.deletedArcs c) l (N.leaf z) := by
    intro z
    rcases reachesOff_hasPathAvoiding_or (w := l) (hD.root_reachesOff hN (N.leaf z)) with hp | ⟨-, h₂⟩
    · exact absurd hp (hst z (Set.mem_univ _))
    · exact h₂
  rcases reachesOff_hasPathAvoiding_or (w := l) (mem_displayedCluster.1 hx) with hp | ⟨h₁, -⟩
  · have hroot : ¬ N.HasPathAvoiding N.root (N.graph.target e) l := fun hq =>
      hst x (Set.mem_univ _) ⟨hq.1, hp.2.1, hq.2.2.trans hp.2.2⟩
    have hle := (reaches_of_not_hasPathAvoiding (hN.root_reaches _) hroot).2
    rcases Relation.ReflTransGen.cases_tail hle with heq | ⟨b, hb, g, hgs, hgt⟩
    · exact absurd heq hp.1
    · have := eq_of_indegree_le_one hN he hgt
      subst this
      rw [hgs]
      exact hb
  · exact absurd (mem_displayedCluster.2 (h₁.trans (hlall y))) hy

/-- **The cut splits of `N⁻` are the splits of the clusters of its bridges.** A cut edge of `N` with a taxon on each
side is a bridge of `N⁻`, kept by every parent choice, and its cluster is a side of its split. -/
theorem mem_splitsOf_treeOfBlobs_iff (hN : N.IsPhylogenetic) (c : N.ParentChoice) (s : Split X) :
    s ∈ splitsOf (treeOfBlobs N) ↔ ∃ e, e ∉ N.deletedArcs c ∧ Quartet.IsMinusArc N e ∧
      N.graph.underlying.IsBridge e ∧ N.displayedCluster c (N.graph.target e) ∈ s.val := by
  have hkept : ∀ {e : E}, N.graph.underlying.IsBridge e →
      N.displayedCluster c (N.graph.target e) ∈ s.val →
      e ∉ N.deletedArcs c ∧ Quartet.IsMinusArc N e := by
    intro e he hmem
    have hin := indegree_target_le_one_of_isBridge hN he
    obtain ⟨x, y, hx, hy⟩ := exists_mem_notMem_of_mem_split hmem
    exact ⟨notMem_deletedArcs_of_indegree hN c hin, isMinusArc_of_mem_of_notMem hN c hin hx hy⟩
  rw [mem_splitsOf_iff]
  constructor
  · rintro ⟨A, hAs, hA⟩
    obtain ⟨e, S, hS, hSA⟩ := (mem_filter.1 hA).2.2.2
    have he : N.graph.underlying.IsBridge e := (N.graph.isBridge_iff e).2 ⟨S, hS⟩
    -- the taxa below `e` are the taxa on its target's side
    have hside : ∀ {S' : Set V}, (∀ f, N.graph.Crosses f S' ↔ f = e) → N.graph.target e ∈ S' →
        N.graph.source e ∉ S' → ∀ x : X, N.leaf x ∈ S' ↔ N.graph.Reaches (N.graph.target e) (N.leaf x) := by
      intro S' hS' ht hs x
      exact ⟨fun hx => reaches_of_mem_cut hS' (root_notMem_of_cut hN hS' hs) hx (hN.root_reaches _),
        fun hx => mem_of_reaches_of_cut hS' hs ht hx⟩
    have hcl := displayedCluster_target_of_isBridge hN c (f := e) he
    have hmem : N.displayedCluster c (N.graph.target e) ∈ s.val := by
      rcases (hS e).2 rfl with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · -- the source is in `S`: the taxa below `e` are those of `Aᶜ`
        have hS' : ∀ f, N.graph.Crosses f Sᶜ ↔ f = e := fun f => (crosses_compl_iff f S).trans (hS f)
        have hh := hside hS' ht (not_not.2 hs)
        have : N.displayedCluster c (N.graph.target e) = Aᶜ := by
          rw [hcl]
          ext x
          have hx : N.leaf x ∈ S ↔ x ∈ A := by
            rw [← mem_coe, ← hSA]
            rfl
          simp only [mem_filter, mem_univ, true_and, mem_compl, ← hh x, Set.mem_compl_iff, hx]
        rw [this]
        exact compl_mem_split hAs
      · have hh := hside hS ht hs
        have : N.displayedCluster c (N.graph.target e) = A := by
          rw [hcl]
          ext x
          have hx : N.leaf x ∈ S ↔ x ∈ A := by
            rw [← mem_coe, ← hSA]
            rfl
          simp only [mem_filter, mem_univ, true_and, ← hh x, hx]
        rw [this]
        exact hAs
    exact ⟨e, (hkept he hmem).1, (hkept he hmem).2, he, hmem⟩
  · rintro ⟨e, -, -, he, hmem⟩
    refine ⟨_, hmem, ?_⟩
    obtain ⟨hne, hcne⟩ := nonempty_of_mem_split hmem
    simp only [treeOfBlobs, mem_filter, mem_univ, true_and]
    refine ⟨hne, hcne, e, {u | N.graph.Reaches (N.graph.target e) u}, isBridge_crosses_iff hN he, ?_⟩
    rw [displayedCluster_target_of_isBridge hN c he]
    ext x
    simp

end Clusters

/-! ### Attachments of vertices -/

section Attach

/-- The component of `z` off the blob of `h` is attached to the blob at `w`: `w` is the end in the blob of the cut edge
that is the only arc leaving the component. For a taxon this is `PhyloNetwork.Level1.IsAttachment`. -/
def IsVAtt (N : RootedNetwork V E X) (h z w : V) : Prop :=
  N.graph.blobSetoid h w ∧ ∃ k, N.graph.underlying.IsBridge k ∧
    (∀ f, N.graph.Crosses f {u | BlockWalk N h z u} ↔ f = k) ∧
    ((N.graph.source k = w ∧ BlockWalk N h z (N.graph.target k)) ∨
      (N.graph.target k = w ∧ BlockWalk N h z (N.graph.source k)))

variable {h : V}

/-- The attachment of a taxon is that of its leaf. -/
theorem isVAtt_leaf_iff {x : X} {w : V} : IsVAtt N h (N.leaf x) w ↔ IsAttachment N h x w := Iff.rfl

/-- A vertex off the blob has an attachment. -/
theorem exists_isVAtt (hN : N.IsPhylogenetic) {z : V} (hz : ¬ N.graph.blobSetoid h z) : ∃ w, IsVAtt N h z w := by
  obtain ⟨k, hkb, hS, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := exists_blockWalk_cut hN hz
  · exact ⟨_, h₁, k, hkb, hS, Or.inl ⟨rfl, h₂⟩⟩
  · exact ⟨_, h₁, k, hkb, hS, Or.inr ⟨rfl, h₂⟩⟩

/-- A vertex off the blob has at most one attachment. -/
theorem IsVAtt.eq {z w w' : V} (hz : ¬ N.graph.blobSetoid h z) (hw : IsVAtt N h z w) (hw' : IsVAtt N h z w') :
    w = w' := by
  obtain ⟨-, k, -, hS, hc⟩ := hw
  obtain ⟨hbb', k', -, hS', hc'⟩ := hw'
  have hkk : k = k' := (hS' k).1 ((hS k).2 rfl)
  subst hkk
  rcases hc with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ <;> rcases hc' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact h₃
  · exact absurd hbb' (h₃ ▸ not_sameBlob_of_blockWalk hz h₂)
  · exact absurd hbb' (h₃ ▸ not_sameBlob_of_blockWalk hz h₂)
  · exact h₃

/-- Vertices of one component off the blob have the same attachment. -/
theorem IsVAtt.of_blockWalk {z z' w : V} (hw : IsVAtt N h z w) (hzz : BlockWalk N h z z') : IsVAtt N h z' w := by
  obtain ⟨hbb, k, hk, hS, hc⟩ := hw
  have hset : {u | BlockWalk N h z' u} = {u | BlockWalk N h z u} := by
    ext u
    exact ⟨fun hu => blockWalk_trans hzz hu, fun hu => blockWalk_trans (blockWalk_symm hzz) hu⟩
  refine ⟨hbb, k, hk, by rw [hset]; exact hS, ?_⟩
  rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, blockWalk_trans (blockWalk_symm hzz) h₂⟩
  · exact Or.inr ⟨h₁, blockWalk_trans (blockWalk_symm hzz) h₂⟩

/-- An arc leaving the blob attaches its target at its source. -/
theorem isVAtt_target (hN : N.IsPhylogenetic) {f : E} (hs : N.graph.blobSetoid h (N.graph.source f))
    (ht : ¬ N.graph.blobSetoid h (N.graph.target f)) : IsVAtt N h (N.graph.target f) (N.graph.source f) := by
  obtain ⟨k, hkb, hS, hcase⟩ := exists_blockWalk_cut hN ht
  have hf : f = k := (hS f).1 (Or.inr ⟨.refl, fun hc => not_sameBlob_of_blockWalk ht hc hs⟩)
  subst hf
  refine ⟨hs, f, hkb, hS, ?_⟩
  rcases hcase with ⟨-, h₂⟩ | ⟨h₁, -⟩
  · exact Or.inl ⟨rfl, h₂⟩
  · exact absurd h₁ ht

/-- An arc entering the blob attaches its source at its target. -/
theorem isVAtt_source (hN : N.IsPhylogenetic) {f : E} (ht : N.graph.blobSetoid h (N.graph.target f))
    (hs : ¬ N.graph.blobSetoid h (N.graph.source f)) : IsVAtt N h (N.graph.source f) (N.graph.target f) := by
  obtain ⟨k, hkb, hS, hcase⟩ := exists_blockWalk_cut hN hs
  have hf : f = k := (hS f).1 (Or.inl ⟨.refl, fun hc => not_sameBlob_of_blockWalk hs hc ht⟩)
  subst hf
  refine ⟨ht, f, hkb, hS, ?_⟩
  rcases hcase with ⟨h₁, -⟩ | ⟨-, h₂⟩
  · exact absurd h₁ hs
  · exact Or.inr ⟨rfl, h₂⟩

end Attach

/-! ### The cluster of an arc of a cycle -/

section Side

variable [Fintype X] [DecidableEq X] {h : V}

omit [DecidableEq X] in
/-- **The cluster of an arc of the cycle of `h`, by the side of a cut of the cycle.** Let `Q` be a set of vertices such
that every arc of the cycle has both ends in `Q` or both out of `Q`, except `e` and arcs deleted by `c`, with `e`
entering `Q`. The vertices off the cycle are put on the side of their attachment; then `e` is the only kept arc crossing,
and the cluster of `e` is the set of taxa attached to the cycle at `Q` (`displayedCluster_eq_of_crosses`). -/
theorem mem_displayedCluster_of_side (hN : N.IsPhylogenetic) (hh₂ : 2 ≤ N.graph.indegree h) (c : N.ParentChoice)
    {e : E} (he : e ∉ N.deletedArcs c) (Q : V → Prop)
    (hQ : ∀ f ∈ N.graph.blobArcs h, (Q (N.graph.source f) ↔ Q (N.graph.target f)) ∨ f = e ∨ f ∈ N.deletedArcs c)
    (hes : N.graph.blobSetoid h (N.graph.source e)) (het : N.graph.blobSetoid h (N.graph.target e))
    (hQt : Q (N.graph.target e)) (hQs : ¬ Q (N.graph.source e)) (x : X) :
    x ∈ N.displayedCluster c (N.graph.target e) ↔ ∃ w, Q w ∧ IsAttachment N h x w := by
  set S : Set V := {z | (N.graph.blobSetoid h z ∧ Q z) ∨ (¬ N.graph.blobSetoid h z ∧ ∃ w, Q w ∧ IsVAtt N h z w)}
    with hSdef
  have hin : ∀ {z : V}, N.graph.blobSetoid h z → (z ∈ S ↔ Q z) := by
    intro z hz
    simp only [hSdef, Set.mem_ofPred_eq]
    tauto
  have hout : ∀ {z : V}, ¬ N.graph.blobSetoid h z → (z ∈ S ↔ ∃ w, Q w ∧ IsVAtt N h z w) := by
    intro z hz
    simp only [hSdef, Set.mem_ofPred_eq]
    tauto
  have hnc : ∀ f, (N.graph.source f ∈ S ↔ N.graph.target f ∈ S) → ¬ N.graph.Crosses f S := by
    intro f hf hc
    unfold DirectedMultigraph.Crosses at hc
    tauto
  have hS : ∀ f, N.graph.Crosses f S → f = e ∨ f ∈ N.deletedArcs c := by
    intro f hc
    by_cases hsb : N.graph.blobSetoid h (N.graph.source f) <;>
      by_cases htb : N.graph.blobSetoid h (N.graph.target f)
    · rcases hQ f (mem_blobArcs_iff.2 ⟨hsb, htb⟩) with hq | hq
      · exact absurd hc (hnc f (by rw [hin hsb, hin htb]; exact hq))
      · exact hq
    · have hv := isVAtt_target hN hsb htb
      refine absurd hc (hnc f ?_)
      rw [hin hsb, hout htb]
      exact ⟨fun hq => ⟨_, hq, hv⟩, fun ⟨w, hq, hw⟩ => (hv.eq htb hw) ▸ hq⟩
    · have hv := isVAtt_source hN htb hsb
      refine absurd hc (hnc f ?_)
      rw [hin htb, hout hsb]
      exact ⟨fun ⟨w, hq, hw⟩ => (hv.eq hsb hw) ▸ hq, fun hq => ⟨_, hq, hv⟩⟩
    · have hst : BlockWalk N h (N.graph.source f) (N.graph.target f) :=
        .single ⟨hsb, htb, f, Or.inl ⟨rfl, rfl⟩⟩
      refine absurd hc (hnc f ?_)
      rw [hout hsb, hout htb]
      exact ⟨fun ⟨w, hq, hw⟩ => ⟨w, hq, hw.of_blockWalk hst⟩,
        fun ⟨w, hq, hw⟩ => ⟨w, hq, hw.of_blockWalk (blockWalk_symm hst)⟩⟩
  rw [displayedCluster_eq_of_crosses hN c he hS ((hin het).2 hQt) (fun h' => hQs ((hin hes).1 h'))]
  simp only [mem_filter, mem_univ, true_and]
  rw [hout (leaf_not_sameBlob hN .refl hh₂ x)]
  rfl

end Side

/-! ### Clusters off a cycle -/

section Off

variable [Fintype X] [DecidableEq X] {h T : V}

omit [Fintype X] [DecidableEq X] in
/-- A taxon not below the top of the blob attaches at the top. -/
theorem isAttachment_top_of_not_reaches (hN : N.IsPhylogenetic) (hh₂ : 2 ≤ N.graph.indegree h)
    (hT : N.graph.blobSetoid h T) (hTall : ∀ u, N.graph.blobSetoid h u → N.graph.Reaches T u) {x : X}
    (hx : ¬ N.graph.Reaches T (N.leaf x)) : IsAttachment N h x T := by
  have hxb := leaf_not_sameBlob hN .refl hh₂ x
  obtain ⟨w, hw⟩ := exists_isAttachment hN hxb
  rcases hw.reaches_or_top hN hxb with hr | ⟨htop, -⟩
  · exact absurd ((hTall w hw.1).trans hr) hx
  · have := eq_of_reaches_of_reaches hN.acyclic (htop T hT) (hTall w hw.1)
    rwa [this] at hw

omit [Fintype X] [DecidableEq X] in
/-- An arc entering the top of a blob other than the root is a bridge. -/
theorem exists_isBridge_target_top (hN : N.IsPhylogenetic) (hT : N.graph.blobSetoid h T)
    (hTall : ∀ u, N.graph.blobSetoid h u → N.graph.Reaches T u) (hTr : T ≠ N.root) :
    ∃ g, N.graph.target g = T ∧ N.graph.underlying.IsBridge g := by
  have := hN.finite_arcs
  obtain ⟨g, hg⟩ := (N.graph.one_le_indegree_iff _).1 (hN.nonroot_indegree _ hTr)
  refine ⟨g, hg, ?_⟩
  by_contra hnb
  have hsb : N.graph.blobSetoid h (N.graph.source g) :=
    sameBlob_trans hT (hg ▸ sameBlob_symm (sameBlob_of_not_isBridge hnb))
  exact not_reaches_target_source hN.acyclic g (hg ▸ hTall _ hsb)

omit [DecidableEq X] in
/-- The top of a blob reaches, along kept arcs, every taxon below it. -/
theorem reachesOff_top (hN : N.IsPhylogenetic) (c : N.ParentChoice) (hT : N.graph.blobSetoid h T)
    (hTall : ∀ u, N.graph.blobSetoid h u → N.graph.Reaches T u) {x : X} (hx : N.graph.Reaches T (N.leaf x)) :
    N.ReachesOff (N.deletedArcs c) T (N.leaf x) := by
  by_cases hTr : T = N.root
  · subst hTr
    exact (isDeletion_deletedArcs hN c).root_reachesOff hN _
  · obtain ⟨g, rfl, hg⟩ := exists_isBridge_target_top hN hT hTall hTr
    have := (displayedCluster_target_of_isBridge hN c hg).symm ▸ (mem_filter.2 ⟨mem_univ x, hx⟩)
    exact mem_displayedCluster.1 this

omit [DecidableEq X] in
/-- **The cluster of a vertex off a cycle, or of its top, is inside one block, or its complement is.** A vertex that
reaches no vertex of the cycle has its cluster in its own component off the cycle. A vertex above the cycle has the
taxa below the top in its cluster, if it reaches the top along kept arcs, and none of them otherwise; the taxa not
below the top attach at the top. -/
theorem exists_attachment_of_cluster (hN : N.IsPhylogenetic) (hh₂ : 2 ≤ N.graph.indegree h)
    (hT : N.graph.blobSetoid h T) (hTall : ∀ u, N.graph.blobSetoid h u → N.graph.Reaches T u) (c : N.ParentChoice)
    {v : V} (hv : ¬ N.graph.blobSetoid h v ∨ v = T) :
    ∃ w, (∀ x ∈ N.displayedCluster c v, IsAttachment N h x w) ∨
      (∀ x ∉ N.displayedCluster c v, IsAttachment N h x w) := by
  have htop : ∀ {x : X}, ¬ N.graph.Reaches T (N.leaf x) → IsAttachment N h x T :=
    isAttachment_top_of_not_reaches hN hh₂ hT hTall
  -- the taxa not reached from `v` when `v` reaches the top along kept arcs
  have hcompl : N.ReachesOff (N.deletedArcs c) v T → ∀ x ∉ N.displayedCluster c v, IsAttachment N h x T := by
    intro hk x hx
    refine htop fun hr => hx (mem_displayedCluster.2 (hk.trans (reachesOff_top hN c hT hTall hr)))
  rcases hv with hv | rfl
  · by_cases hreach : ∃ u, N.graph.blobSetoid h u ∧ N.graph.Reaches v u
    · obtain ⟨u, hu, hvu⟩ := hreach
      obtain ⟨p, hp⟩ := exists_isDirPath hvu
      have hvT : N.graph.Reaches v T := (hp.reaches_of_mem_map (top_mem_of_outside hN hT hTall hv hu hp)).1
      by_cases hk : N.ReachesOff (N.deletedArcs c) v T
      · exact ⟨T, Or.inr (hcompl hk)⟩
      · refine ⟨T, Or.inl fun x hx => htop fun hr => hk ?_⟩
        have hvne : v ≠ T := fun he => hv (he ▸ hT)
        have hTr : T ≠ N.root := fun he => hvne (he ▸ eq_root_of_reaches_root hN (he ▸ hvT))
        obtain ⟨g, rfl, hg⟩ := exists_isBridge_target_top hN hT hTall hTr
        have hdom := Nanuq.not_avoidingReach_of_isBridge hN hg hr
        have hnot : ¬ N.graph.Reaches (N.graph.target g) v := fun h' =>
          hvne (eq_of_reaches_of_reaches hN.acyclic hvT h')
        have := Nanuq.CycleFrame.reachesOff_source_of_dominated hN hdom hnot (mem_displayedCluster.1 hx)
        exact this.tail_arc (notMem_deletedArcs_of_indegree hN c (indegree_target_le_one_of_isBridge hN hg))
    · push Not at hreach
      obtain ⟨w, hw⟩ := exists_isVAtt hN hv
      refine ⟨w, Or.inl fun x hx => ?_⟩
      have hr := (mem_displayedCluster.1 hx).reaches
      have hbw : BlockWalk N h v (N.leaf x) :=
        blockWalk_of_reaches hr fun u hvu _ hu => hreach u hu hvu
      exact hw.of_blockWalk hbw
  · exact ⟨_, Or.inr (hcompl .refl)⟩

end Off

/-! ### One block at each vertex of a cycle -/

section OneBlock

variable [Fintype V] [Fintype E] {h w : V}

/-- **A vertex of a cycle has a single arc off the cycle**, on a binary network: it has two arcs of the cycle, and
at most three arcs. -/
theorem eq_of_notMem_blobArcs (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (hh₂ : 2 ≤ N.graph.indegree h) (hw : N.graph.blobSetoid h w) {f g : E}
    (hf : N.graph.source f = w ∨ N.graph.target f = w) (hg : N.graph.source g = w ∨ N.graph.target g = w)
    (hfb : f ∉ N.graph.blobArcs h) (hgb : g ∉ N.graph.blobArcs h) : f = g := by
  have := hN.finite_arcs
  by_contra hfg
  obtain ⟨a₁, a₂, h12, ha₁, ha₂, hi₁, hi₂⟩ := Quartet.exists_two_blobArcs hN hBin hLevel hh₂ hw
  have hne : ∀ {a b : E}, a ∈ N.graph.blobArcs h → b ∉ N.graph.blobArcs h → a ≠ b := fun ha hb he => hb (he ▸ ha)
  set I : Set E := {e | N.graph.target e = w ∨ N.graph.source e = w}
  have hI : I = {e | N.graph.target e = w} ∪ {e | N.graph.source e = w} := by
    ext e
    simp [I]
  have hcard : I.ncard = N.graph.indegree w + N.graph.outdegree w := by
    rw [hI, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
    · rfl
    · refine Set.disjoint_left.2 fun e he he' => ?_
      exact target_ne_source hN e (he.trans he'.symm)
  have hle : N.graph.indegree w + N.graph.outdegree w ≤ 3 := by
    have hwl : N.graph.outdegree w ≠ 0 := fun h0 => by
      obtain ⟨x, rfl⟩ := (hN.leaves w).1 h0
      exact leaf_not_sameBlob hN .refl hh₂ x hw
    by_cases hwr : w = N.root
    · subst hwr
      rw [hN.root_indegree, hBin.1]
      omega
    · exact (hBin.2 w hwr hwl).le
  have hsub : ({a₁, a₂, f, g} : Set E) ⊆ I := by
    rintro e (rfl | rfl | rfl | rfl)
    · exact hi₁.symm
    · exact hi₂.symm
    · exact hf.symm
    · exact hg.symm
  have h4 : ({a₁, a₂, f, g} : Set E).ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card']
    simp [h12, hne ha₁ hfb, hne ha₁ hgb, hne ha₂ hfb, hne ha₂ hgb, hfg]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

variable [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- **Taxa attached at one vertex of a cycle are in one block**, on a binary network: their cut edges are the single
arc off the cycle at that vertex. -/
theorem sameBlock_of_isAttachment (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (hh₂ : 2 ≤ N.graph.indegree h) {x y : X} (hx : IsAttachment N h x w) (hy : IsAttachment N h y w) :
    SameBlock N h x y := by
  obtain ⟨hw, k, hk, -, hck⟩ := hx
  obtain ⟨-, k', hk', -, hck'⟩ := hy
  have hkb : ∀ {k : E}, N.graph.underlying.IsBridge k → k ∉ N.graph.blobArcs h := fun hk hm => hm.1 hk
  have hinc : ∀ {k : E}, ((N.graph.source k = w ∧ True) ∨ (N.graph.target k = w ∧ True)) →
      N.graph.source k = w ∨ N.graph.target k = w := by
    rintro k (⟨h₁, -⟩ | ⟨h₁, -⟩)
    · exact Or.inl h₁
    · exact Or.inr h₁
  have hkk : k = k' := eq_of_notMem_blobArcs hN hBin hLevel hh₂ hw
    (hinc (hck.imp (fun h => ⟨h.1, trivial⟩) (fun h => ⟨h.1, trivial⟩)))
    (hinc (hck'.imp (fun h => ⟨h.1, trivial⟩) (fun h => ⟨h.1, trivial⟩))) (hkb hk) (hkb hk')
  subst hkk
  have hst := fun h' : N.graph.source k = N.graph.target k => target_ne_source hN k h'.symm
  show BlockWalk N h (N.leaf x) (N.leaf y)
  rcases hck with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hck' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact blockWalk_trans h₂ (blockWalk_symm h₄)
  · exact absurd (h₁.trans h₃.symm) hst
  · exact absurd (h₃.trans h₁.symm) hst
  · exact blockWalk_trans h₂ (blockWalk_symm h₄)

omit [DecidableEq X] in
/-- **The taxa attached at one vertex of a cycle are a side of a cut edge**, on a binary network. -/
theorem hasCutSplit_attachments (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (hh₂ : 2 ≤ N.graph.indegree h) {x : X} (hx : IsAttachment N h x w) :
    N.HasCutSplit ((univ.filter fun y => IsAttachment N h y w : Finset X) : Set X) := by
  have heq : (univ.filter fun y => IsAttachment N h y w) = block N h x := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_block]
    exact ⟨fun hy => sameBlock_of_isAttachment hN hBin hLevel hh₂ hx hy, fun hy => Quartet.IsAttachment.of_blockWalk hx hy⟩
  rw [heq]
  exact hasCutSplit_block hN (leaf_not_sameBlob hN .refl hh₂ x)

end OneBlock

end Nanuq.GS
