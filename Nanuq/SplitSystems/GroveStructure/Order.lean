module

public import Nanuq.SplitSystems.GroveStructure.Clusters

/-!
# The vertices of a cycle in their order around it

`CycleOrder N h m b P t` lists the vertices `b 0 = h, b 1, …, b (m - 1)` of the cycle of the reticulation `h` at which
taxa attach, in their order around the cycle, with the paths `P i ++ [(t i, b (i + 1))]` of the cycle between them.
The structure is `Nanuq.CycleOrder`, and its facts are in its namespace.

* `exists_cycleOrder`: the cycle of `N⁻` of the reticulation `h` has its attachments in such an order, as many as its
  size. The cycle is walked from `h` against the arc `k₁`, up the side `pL` to the top and down the side `pR`, and back
  to `h` along `k₂`; the walk is cut at the attachments.
* `reaches_of_not_isAttachment`: a vertex of the cycle at which no taxon attaches is its top, on a binary network. So
  each path `P i` is empty or the top alone (`CycleOrder.segment`).
* `CycleOrder.displayedCluster_eq`: **the cluster of an arc of the cycle, under a parent choice, is a run of blocks
  around the cycle.** With `t (m - 1)` deleted it is `X_0 ∪ ⋯ ∪ X_i` or its complement, for the arc between `b i` and
  `b (i + 1)`; with the other arc into `h` deleted it is `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{i+1}` or its complement.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open scoped Classical

namespace Nanuq.GS

variable {V E X : Type*} {N : RootedNetwork V E X}

/-! ### The structure -/

/-- **The vertices of a cycle of `N⁻` in their order around it**: `b 0 = h`, `b 1`, …, `b (m - 1)` are the vertices of
the cycle at which taxa attach, and the cycle is the union of the `m` paths `P i ++ [(t i, b (i + 1))]` from `b i` to
`b (i + 1)` through its other vertices ("the ordering of these sets reflects the ordering around the cycle, so that
`X_0` is the descendants of the hybrid node, and `X_1, X_{m-1}` are its neighbors, etc.", lines 1484-1488). -/
structure _root_.Nanuq.CycleOrder (N : RootedNetwork V E X) (h : V) (m : ℕ) [NeZero m] (b : Fin m → V)
    (P : Fin m → List (E × V)) (t : Fin m → E) : Prop where
  base : b 0 = h
  walk : ∀ i, N.IsWalk (b i) (P i ++ [(t i, b (i + 1))]) (b (i + 1))
  cover : ∀ f ∈ N.graph.blobArcs h, ∃ i, f = t i ∨ f ∈ (P i).map Prod.fst
  arc_last : ∀ i, t i ∈ N.graph.blobArcs h
  arc_mem : ∀ i, ∀ f ∈ (P i).map Prod.fst, f ∈ N.graph.blobArcs h
  ne_of_mem : ∀ i j, ∀ c ∈ (P i).map Prod.snd, c ≠ b j
  eq_of_mem : ∀ i j, ∀ c ∈ (P i).map Prod.snd, c ∈ (P j).map Prod.snd → i = j
  inj : Function.Injective b
  attach : ∀ u, (∃ x, IsAttachment N h x u) ↔ ∃ i, b i = u

/-! ### Arithmetic of `Fin m` -/

/-- The successor of an element of `Fin m` is the next number, or `0` after `-1 = m - 1`. -/
theorem fin_add_one_cases {m : ℕ} [NeZero m] (l : Fin m) :
    (l.val + 1 < m ∧ (l + 1).val = l.val + 1) ∨ (l.val + 1 = m ∧ l = -1) := by
  rcases Nat.lt_or_ge (l.val + 1) m with h | h
  · left
    refine ⟨h, ?_⟩
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt h]
  · right
    have hl : l.val + 1 = m := by have := l.isLt; omega
    refine ⟨hl, ?_⟩
    rw [eq_neg_iff_add_eq_zero, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod, hl, Nat.mod_self]
    rfl

/-- `-1 = m - 1` in `Fin m`. -/
theorem fin_val_neg_one {m : ℕ} [NeZero m] : (-1 : Fin m).val = m - 1 := by
  rcases fin_add_one_cases (-1 : Fin m) with ⟨h, h'⟩ | ⟨h, -⟩
  · rw [neg_add_cancel] at h'
    simp at h'
  · omega

/-! ### Walks -/

/-- An arc joins its two ends only. -/
theorem joins_cases {f : E} {a b a' b' : V} (h : N.Joins f a b) (h' : N.Joins f a' b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact Or.inl ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩
  · exact Or.inl ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩

/-- A property shared by the two ends of an arc, read on its source and target. -/
theorem joins_iff_iff {f : E} {a b : V} (h : N.Joins f a b) (Q : V → Prop) :
    (Q (N.graph.source f) ↔ Q (N.graph.target f)) ↔ (Q a ↔ Q b) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Iff.comm

/-- A walk stops after each of its steps. -/
theorem isWalk_split {u v : V} {A R : List (E × V)} {s : E × V} (h : N.IsWalk u (A ++ s :: R) v) :
    N.IsWalk u (A ++ [s]) s.2 ∧ N.IsWalk s.2 R v := by
  induction A generalizing u with
  | nil => exact ⟨⟨h.1, rfl⟩, h.2⟩
  | cons a A ih =>
    obtain ⟨h₁, h₂⟩ := ih h.2
    exact ⟨⟨h.1, h₁⟩, h₂⟩

/-! ### Cutting a walk at the vertices of a kind -/

section Chunks

variable {α β : Type*}

/-- The steps of a chunk: its inner steps, then its last step. -/
abbrev chunkSteps (c : List (α × β) × (α × β)) : List (α × β) := c.1 ++ [c.2]

/-- **A list of steps ending at a vertex of a kind cuts into chunks**, each ending at the first vertex of that kind
after the previous one. -/
theorem exists_chunks (p : β → Prop) (last : α × β) (hlast : p last.2) (L : List (α × β)) :
    ∃ C : List (List (α × β) × (α × β)), L ++ [last] = (C.map chunkSteps).flatten ∧
      (∀ c ∈ C, p c.2.2 ∧ ∀ z ∈ c.1, ¬ p z.2) ∧ ∃ C' c, C = C' ++ [c] ∧ c.2 = last := by
  induction L with
  | nil => exact ⟨[([], last)], by simp, by simpa using hlast, [], _, rfl, rfl⟩
  | cons a L ih =>
    obtain ⟨C, hC, hp, C', cl, rfl, hcl⟩ := ih
    by_cases ha : p a.2
    · refine ⟨([], a) :: (C' ++ [cl]), by simp [hC], ?_, ([], a) :: C', cl, rfl, hcl⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨ha, by simp⟩
      · exact hp c hc
    · cases C' with
      | nil =>
        refine ⟨[(a :: cl.1, cl.2)], ?_, ?_, [], _, rfl, hcl⟩
        · simp only [List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, chunkSteps] at hC ⊢
          rw [List.cons_append, hC, List.cons_append]
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        obtain ⟨h₁, h₂⟩ := hp cl (by simp)
        refine ⟨h₁, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ha
        · exact h₂ z hz
      | cons c₀ C₀ =>
        refine ⟨(a :: c₀.1, c₀.2) :: (C₀ ++ [cl]), ?_, ?_, (a :: c₀.1, c₀.2) :: C₀, cl, rfl, hcl⟩
        · simp only [List.cons_append, List.map_cons, List.flatten_cons, chunkSteps] at hC ⊢
          rw [hC]
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · obtain ⟨h₁, h₂⟩ := hp c₀ (by simp)
          refine ⟨h₁, fun z hz => ?_⟩
          rcases List.mem_cons.1 hz with rfl | hz
          · exact ha
          · exact h₂ z hz
        · exact hp c (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hc)

/-- An element of the flattened chunks is in one of them. -/
theorem exists_mem_chunk {γ : Type*} (g : α × β → γ) {C : List (List (α × β) × (α × β))} {z : γ}
    (hz : z ∈ ((C.map chunkSteps).flatten).map g) : ∃ n, ∃ hn : n < C.length, z ∈ (chunkSteps C[n]).map g := by
  rw [List.map_flatten, List.mem_flatten] at hz
  obtain ⟨l, hl, hzl⟩ := hz
  rw [List.map_map, List.mem_map] at hl
  obtain ⟨c, hc, rfl⟩ := hl
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hc
  exact ⟨n, hn, hzl⟩

/-- An element of a chunk is in the flattened chunks. -/
theorem mem_of_mem_chunk {γ : Type*} (g : α × β → γ) {C : List (List (α × β) × (α × β))} {n : ℕ}
    (hn : n < C.length) {z : γ} (hz : z ∈ (chunkSteps C[n]).map g) : z ∈ ((C.map chunkSteps).flatten).map g := by
  rw [List.map_flatten, List.mem_flatten]
  exact ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.getElem_mem hn, rfl⟩, rfl⟩, hz⟩

/-- With no repeated vertex, a vertex is in one chunk only. -/
theorem eq_of_mem_chunk {C : List (List (α × β) × (α × β))} (hnd : (((C.map chunkSteps).flatten).map Prod.snd).Nodup)
    {n n' : ℕ} (hn : n < C.length) (hn' : n' < C.length) {z : β} (hz : z ∈ (chunkSteps C[n]).map Prod.snd)
    (hz' : z ∈ (chunkSteps C[n']).map Prod.snd) : n = n' := by
  rw [List.map_flatten, List.map_map, List.nodup_flatten, List.pairwise_iff_getElem] at hnd
  have key : ∀ {a a' : ℕ} (ha : a < C.length) (ha' : a' < C.length), a < a' →
      z ∈ (chunkSteps C[a]).map Prod.snd → z ∈ (chunkSteps C[a']).map Prod.snd → False := by
    intro a a' ha ha' hlt h₁ h₂
    have := hnd.2 a a' (by simpa using ha) (by simpa using ha') hlt
    simp only [List.getElem_map, Function.comp] at this
    exact this h₁ h₂
  rcases Nat.lt_trichotomy n n' with hlt | heq | hlt
  · exact (key hn hn' hlt hz hz').elim
  · exact heq
  · exact (key hn' hn hlt hz' hz).elim

/-- A walk along the flattened chunks walks along each chunk, from the end of the previous one. -/
theorem isWalk_chunk {u v : V} (C : List (List (E × V) × (E × V))) (hw : N.IsWalk u ((C.map chunkSteps).flatten) v)
    (n : ℕ) (hn : n < C.length) :
    N.IsWalk ((u :: C.map fun c => c.2.2)[n]'(by simp; omega)) (chunkSteps C[n]) C[n].2.2 := by
  induction C generalizing u n with
  | nil => simp at hn
  | cons c C ih =>
    simp only [List.map_cons, List.flatten_cons, chunkSteps, List.append_assoc, List.singleton_append] at hw
    obtain ⟨h₁, h₂⟩ := isWalk_split hw
    cases n with
    | zero => exact h₁
    | succ n =>
      simp only [List.map_cons, List.getElem_cons_succ]
      exact ih h₂ n (by simpa using hn)

end Chunks

/-! ### The vertices of a cycle with no taxon attached -/

section Top

variable [Fintype V] [Fintype E] {h : V}

/-- **A vertex of a cycle at which no taxon attaches is the top of the cycle**, on a binary network. Another vertex
has one arc in from the cycle and two arcs out, by the degrees; at most two arcs of the cycle meet there, so an arc out
leaves the cycle, a bridge with a taxon below it. -/
theorem reaches_of_not_isAttachment (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (hh₂ : 2 ≤ N.graph.indegree h) {w : V} (hw : N.graph.blobSetoid h w) (hna : ¬ ∃ x, IsAttachment N h x w) :
    ∀ u, N.graph.blobSetoid h u → N.graph.Reaches w u := by
  have := hN.finite_arcs
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu, hwu⟩ := hcon
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  have hwT : w ≠ T := by
    rintro rfl
    exact hwu (C.top_reaches u hu)
  have hwh : w ≠ h := by
    rintro rfl
    obtain ⟨x, hx⟩ := exists_leaf_below hN w
    exact hna ⟨x, Quartet.isAttachment_of_below hN hBin hLevel hh₂ hx⟩
  have hwr : w ≠ N.root := by
    rintro rfl
    exact hwu (hN.root_reaches u)
  have hin : N.graph.indegree w ≤ 1 := by
    by_contra hin
    exact hwh (reticulation_unique hN hLevel hw (by omega) .refl hh₂)
  have hout0 : N.graph.outdegree w ≠ 0 := fun h0 => by
    obtain ⟨x, rfl⟩ := (hN.leaves w).1 h0
    exact leaf_not_sameBlob hN .refl hh₂ x hw
  have hdeg := hBin.2 w hwr hout0
  have hin1 := hN.nonroot_indegree w hwr
  have hout2 : N.graph.outdegree w = 2 := by omega
  -- the arc in, from the cycle
  rcases Relation.ReflTransGen.cases_tail (C.top_reaches w hw) with heq | ⟨c, hc, f₀, hfs, hft⟩
  · exact hwT heq
  have hcb : N.graph.blobSetoid h c := sameBlob_of_reaches_of_reaches hN C.top hw hc (.single ⟨f₀, hfs, hft⟩)
  have hf₀ : f₀ ∈ N.graph.blobArcs h := mem_blobArcs_iff.2 ⟨hfs ▸ hcb, hft ▸ hw⟩
  -- the two arcs out
  obtain ⟨g₁, g₂, h12, hset⟩ := Set.ncard_eq_two.1 hout2
  have hg₁ : N.graph.source g₁ = w := by
    have : g₁ ∈ {e | N.graph.source e = w} := by rw [hset]; simp
    exact this
  have hg₂ : N.graph.source g₂ = w := by
    have : g₂ ∈ {e | N.graph.source e = w} := by rw [hset]; simp
    exact this
  have hne : ∀ {g : E}, N.graph.source g = w → f₀ ≠ g := fun hg he =>
    target_ne_source hN f₀ (hft.trans (he ▸ hg).symm)
  have hexit : ∀ {g : E}, N.graph.source g = w → g ∉ N.graph.blobArcs h → False := by
    intro g hg hgb
    have hgB : N.graph.underlying.IsBridge g := by
      by_contra hnb
      exact hgb ⟨hnb, hg ▸ hw⟩
    obtain ⟨x, hx⟩ := exists_leaf_below hN (N.graph.target g)
    refine hna ⟨x, Quartet.isAttachment_of_bridge hN (leaf_not_sameBlob hN .refl hh₂ x) hgB hw
      (Or.inl ⟨hg, rfl⟩) (blockWalk_symm ?_)⟩
    exact blockWalk_of_reaches hx fun v hv _ => not_sameBlob_of_reaches_exit hN hgB (hg ▸ hw) hv
  by_cases hb₁ : g₁ ∈ N.graph.blobArcs h
  · by_cases hb₂ : g₂ ∈ N.graph.blobArcs h
    · exact C.degLeTwo hN hLevel hh₂ w f₀ g₁ g₂ hf₀ hb₁ hb₂ (Or.inr hft) (Or.inl hg₁) (Or.inl hg₂) (hne hg₁)
        (hne hg₂) h12
    · exact hexit hg₂ hb₂
  · exact hexit hg₁ hb₁

/-- Two vertices of a cycle at which no taxon attaches are equal. -/
theorem eq_of_not_isAttachment (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (hh₂ : 2 ≤ N.graph.indegree h) {w w' : V} (hw : N.graph.blobSetoid h w) (hw' : N.graph.blobSetoid h w')
    (hna : ¬ ∃ x, IsAttachment N h x w) (hna' : ¬ ∃ x, IsAttachment N h x w') : w = w' :=
  eq_of_reaches_of_reaches hN.acyclic (reaches_of_not_isAttachment hN hBin hLevel hh₂ hw hna w' hw')
    (reaches_of_not_isAttachment hN hBin hLevel hh₂ hw' hna' w hw)

end Top

/-! ### The order exists -/

section Exists

variable [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {h : V}

omit [DecidableEq X] in
/-- **Every cycle of `N⁻` has its attachments in a cyclic order**, as many as its size. The cycle is walked from `h`
against `k₁`, up `pL` to the top `T`, down `pR`, and back to `h` along `k₂`; this walk has no repeated vertex and uses
every arc of the cycle, and it is cut at the vertices where taxa attach (`exists_chunks`). The size of the cycle is the
number of its attachments (`Quartet.cycleSize_eq`). -/
theorem exists_cycleOrder (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (hC : Quartet.IsQuartetCycle N univ h) :
    ∃ (m : ℕ) (_ : NeZero m) (b : Fin m → V) (P : Fin m → List (E × V)) (t : Fin m → E),
      Quartet.cycleSize N univ h = m ∧ CycleOrder N h m b P t := by
  have hA := hN.acyclic
  have hh₂ := hC.1
  obtain ⟨T, k₁, k₂, pL, pR, Cy⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  have hWP : N.IsWedgePath (N.graph.source k₁) (N.graph.source k₂) T pL pR :=
    IsWedgePath.of_disjoint hA Cy.left Cy.right Cy.disjoint
  set St := N.wedgeSteps T pL pR with hSt
  set St' : List (E × V) := (k₁, N.graph.source k₁) :: St with hSt'
  have hwalk : N.IsWalk h St' (N.graph.source k₂) := ⟨Or.inr ⟨rfl, Cy.target₁⟩, hWP.isPath.walk⟩
  have hwalkL : N.IsWalk h (St' ++ [(k₂, h)]) h := hwalk.append ⟨Or.inl ⟨rfl, Cy.target₂⟩, rfl⟩
  have hverts : St'.map Prod.snd = (pL.map N.graph.target).reverse ++ T :: pR.map N.graph.target := hWP.verts
  have hnotL : h ∉ T :: pL.map N.graph.target := by
    intro hm
    rcases List.mem_cons.1 hm with he | hm
    · exact Cy.top_ne hN he.symm
    · exact Cy.reticulation_notMem_left hN hm
  have hnotR : h ∉ pR.map N.graph.target := fun hm => Cy.swap.reticulation_notMem_left hN hm
  have hhSt : h ∉ St'.map Prod.snd := by
    rw [hverts]
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, not_or]
    exact ⟨fun hm => hnotL (List.mem_cons_of_mem _ hm), fun he => hnotL (he ▸ List.mem_cons_self), hnotR⟩
  have hndSt : (St'.map Prod.snd).Nodup := by
    rw [hverts]
    exact hWP.distinct
  have hndL : ((St' ++ [(k₂, h)]).map Prod.snd).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hndSt, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    rintro a ha b rfl rfl
    exact hhSt ha
  have hmemV : ∀ {u : V}, N.graph.blobSetoid h u → u ≠ h → u ∈ St'.map Prod.snd := by
    intro u hu huh
    rw [hverts]
    rcases Cy.mem_of_sameBlob hN hLevel hh₂ hu huh with hm | hm
    · rcases List.mem_cons.1 hm with he | hm
      · simp [he]
      · simp [hm]
    · rcases List.mem_cons.1 hm with he | hm
      · simp [he]
      · simp [hm]
  have hSfst : ∀ f, f ∈ (St' ++ [(k₂, h)]).map Prod.fst ↔ f = k₁ ∨ f ∈ pL ∨ f ∈ pR ∨ f = k₂ := by
    intro f
    simp only [hSt', List.map_append, List.map_cons, List.mem_append, List.mem_cons, hSt, map_fst_wedgeSteps,
      List.mem_reverse, List.map_nil, List.not_mem_nil, or_false]
    tauto
  have hblob : ∀ f ∈ (St' ++ [(k₂, h)]).map Prod.fst, f ∈ N.graph.blobArcs h := by
    intro f hf
    rcases (hSfst f).1 hf with rfl | hf | hf | rfl
    · exact mem_blobArcs_iff.2 (Cy.sameBlob_of_mem hN (by simp))
    · exact mem_blobArcs_iff.2 (Cy.sameBlob_of_mem hN (by simp [hf]))
    · exact mem_blobArcs_iff.2 (Cy.swap.sameBlob_of_mem hN (by simp [hf]))
    · exact mem_blobArcs_iff.2 (Cy.swap.sameBlob_of_mem hN (by simp))
  have hcov : ∀ f ∈ N.graph.blobArcs h, f ∈ (St' ++ [(k₂, h)]).map Prod.fst := by
    intro f hf
    obtain ⟨hs, ht⟩ := mem_blobArcs_iff.1 hf
    rw [hSfst]
    by_cases hth : N.graph.target f = h
    · rcases Cy.arcs f hth with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases Cy.mem_of_arc hN hLevel hh₂ hs ht hth with hf | hf
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr (Or.inl hf))
  -- the attachments
  set p : V → Prop := fun z => ∃ x, IsAttachment N h x z with hp
  have hph : p h := by
    obtain ⟨⟨a, -, ha⟩, -⟩ := (Quartet.isQuartetCycle_iff hN hBin hLevel hh₂).1 hC
    exact ⟨a, Quartet.isAttachment_of_below hN hBin hLevel hh₂ ha⟩
  obtain ⟨Ch, hCh, hpC, Ch', cl, hCh', hcl⟩ := exists_chunks p (k₂, h) hph St'
  set m := Ch.length with hmdef
  have hm : 0 < m := by rw [hmdef, hCh']; simp
  have : NeZero m := ⟨by omega⟩
  have hlast : Ch[m - 1]'(by omega) = cl := by
    simp only [hmdef, hCh', List.length_append, List.length_singleton, Nat.add_sub_cancel]
    simp
  set Es : List V := h :: Ch.map fun c => c.2.2 with hEs
  have hEslen : Es.length = m + 1 := by simp [hEs, hmdef]
  let b : Fin m → V := fun i => Es[i.val]'(by rw [hEslen]; omega)
  let P : Fin m → List (E × V) := fun i => (Ch[i.val]'i.isLt).1
  let t : Fin m → E := fun i => (Ch[i.val]'i.isLt).2.1
  have hb0 : b 0 = h := by simp [b, hEs]
  have hend : ∀ i : Fin m, (Ch[i.val]'i.isLt).2.2 = b (i + 1) := by
    intro i
    rcases fin_add_one_cases i with ⟨hi, hi'⟩ | ⟨hi, rfl⟩
    · simp only [b, hi', hEs, List.getElem_cons_succ, List.getElem_map]
    · rw [neg_add_cancel, hb0]
      have : (Ch[((-1 : Fin m)).val]'(Fin.isLt _)) = Ch[m - 1]'(by omega) := by
        congr 1
        rw [fin_val_neg_one]
      rw [this, hlast, hcl]
  have hstep : ∀ i : Fin m, (Ch[i.val]'i.isLt).2 = (t i, b (i + 1)) := fun i => Prod.ext rfl (hend i)
  have hndC : (((Ch.map chunkSteps).flatten).map Prod.snd).Nodup := by rw [← hCh]; exact hndL
  have hpb : ∀ j : Fin m, p (b j) := by
    intro j
    rw [← sub_add_cancel j 1, ← hend]
    exact (hpC _ (List.getElem_mem _)).1
  have hbmem : ∀ j : Fin m, b (j + 1) ∈ (chunkSteps (Ch[j.val]'j.isLt)).map Prod.snd := by
    intro j
    rw [← hend]
    simp
  have hinjb : Function.Injective b := by
    intro i j hij
    have h₁ := hbmem (i - 1)
    have h₂ := hbmem (j - 1)
    rw [sub_add_cancel] at h₁ h₂
    rw [hij] at h₁
    have := eq_of_mem_chunk hndC (Fin.isLt _) (Fin.isLt _) h₁ h₂
    have : i - 1 = j - 1 := Fin.ext this
    simpa using this
  refine ⟨m, inferInstance, b, P, t, ?_, ⟨hb0, fun i => ?_, fun f hf => ?_, fun i => ?_, fun i f hf => ?_,
    fun i j z hz => ?_, fun i j z hz hz' => ?_, hinjb, fun u => ?_⟩⟩
  · -- the size
    rw [Quartet.cycleSize_eq hN hBin hLevel hC]
    have hset : {u | ∃ x ∈ (univ : Finset X), IsAttachment N h x u} = Set.range b := by
      ext u
      simp only [mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro hu
        by_cases huh : u = h
        · exact ⟨0, hb0.trans huh.symm⟩
        · have hmL : u ∈ ((Ch.map chunkSteps).flatten).map Prod.snd := by
            rw [← hCh, List.map_append, List.mem_append]
            exact Or.inl (hmemV (Exists.elim hu fun x hx => hx.1) huh)
          obtain ⟨n, hn, hun⟩ := exists_mem_chunk Prod.snd hmL
          simp only [chunkSteps, List.map_append, List.mem_append, List.map_cons, List.map_nil,
            List.mem_singleton] at hun
          rcases hun with hun | hun
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hun
            exact absurd hu ((hpC _ (List.getElem_mem hn)).2 z hz)
          · exact ⟨(⟨n, hn⟩ : Fin m) + 1, (hend ⟨n, hn⟩).symm.trans hun.symm⟩
      · rintro ⟨i, rfl⟩
        exact hpb i
    rw [hset, Set.ncard_range_of_injective hinjb, Nat.card_eq_fintype_card, Fintype.card_fin]
  · -- the walk
    have hw := isWalk_chunk Ch (by rw [← hCh]; exact hwalkL) i.val i.isLt
    have e1 : chunkSteps (Ch[i.val]'i.isLt) = P i ++ [(t i, b (i + 1))] := by
      simp only [chunkSteps, hstep i]
      rfl
    rw [e1, hend i] at hw
    exact hw
  · obtain ⟨n, hn, hfn⟩ := exists_mem_chunk Prod.fst (hCh ▸ hcov f hf)
    simp only [chunkSteps, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hfn
    rcases hfn with hfn | hfn
    · exact ⟨⟨n, hn⟩, Or.inr hfn⟩
    · exact ⟨⟨n, hn⟩, Or.inl hfn⟩
  · refine hblob _ (hCh ▸ mem_of_mem_chunk Prod.fst i.isLt ?_)
    simp [t]
  · refine hblob _ (hCh ▸ mem_of_mem_chunk Prod.fst i.isLt ?_)
    simp only [chunkSteps, List.map_append, List.mem_append]
    exact Or.inl hf
  · intro he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
    exact (hpC _ (List.getElem_mem i.isLt)).2 s hs (he ▸ hpb j)
  · have h₁ : z ∈ (chunkSteps (Ch[i.val]'i.isLt)).map Prod.snd := by
      simp only [chunkSteps, List.map_append, List.mem_append]
      exact Or.inl hz
    have h₂ : z ∈ (chunkSteps (Ch[j.val]'j.isLt)).map Prod.snd := by
      simp only [chunkSteps, List.map_append, List.mem_append]
      exact Or.inl hz'
    exact Fin.ext (eq_of_mem_chunk hndC i.isLt j.isLt h₁ h₂)
  · constructor
    · intro hu
      by_cases huh : u = h
      · exact ⟨0, hb0.trans huh.symm⟩
      · have hmL : u ∈ ((Ch.map chunkSteps).flatten).map Prod.snd := by
          rw [← hCh, List.map_append, List.mem_append]
          exact Or.inl (hmemV (Exists.elim hu fun x hx => hx.1) huh)
        obtain ⟨n, hn, hun⟩ := exists_mem_chunk Prod.snd hmL
        simp only [chunkSteps, List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_singleton] at hun
        rcases hun with hun | hun
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hun
          exact absurd hu ((hpC _ (List.getElem_mem hn)).2 z hz)
        · exact ⟨(⟨n, hn⟩ : Fin m) + 1, (hend ⟨n, hn⟩).symm.trans hun.symm⟩
    · rintro ⟨i, rfl⟩
      exact hpb i

end Exists

/-! ### The segments of the order -/

/-- `X_0 ∪ X_1 ∪ ⋯ ∪ X_j`, the taxa attached at `b 0, …, b j`. -/
def lowerSide (N : RootedNetwork V E X) [Fintype X] (h : V) {m : ℕ} (b : Fin m → V) (j : ℕ) : Finset X :=
  univ.filter fun x => ∃ l : Fin m, l.val ≤ j ∧ IsAttachment N h x (b l)

/-- `X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{j+1}`, the taxa attached at `b 0` and at `b (j + 1), …, b (m - 1)`. -/
def upperSide (N : RootedNetwork V E X) [Fintype X] (h : V) {m : ℕ} (b : Fin m → V) (j : ℕ) : Finset X :=
  univ.filter fun x => ∃ l : Fin m, (l.val = 0 ∨ j < l.val) ∧ IsAttachment N h x (b l)

section Segments

variable [Fintype V] [Fintype E] {h : V} {m : ℕ} [NeZero m] {b : Fin m → V} {P : Fin m → List (E × V)}
  {t : Fin m → E}

omit [Fintype V] [Fintype E] in
/-- The ends of an arc of a blob are in the blob. -/
theorem sameBlob_of_joins {f : E} {a a' : V} (hf : f ∈ N.graph.blobArcs h) (hj : N.Joins f a a') :
    N.graph.blobSetoid h a ∧ N.graph.blobSetoid h a' := by
  obtain ⟨hs, ht⟩ := mem_blobArcs_iff.1 hf
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hs, ht⟩
  · exact ⟨ht, hs⟩

/-- An arc of the cycle at the reticulation enters it. -/
theorem target_eq_of_joins (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N)
    (hh₂ : 2 ≤ N.graph.indegree h) {f : E} (hf : f ∈ N.graph.blobArcs h) {a : V}
    (hj : N.Joins f a h ∨ N.Joins f h a) : N.graph.target f = h := by
  obtain ⟨eh, hehs, hehu, hehb⟩ := Nanuq.exists_child_arc hN hBin hLevel (v := h) .refl hh₂
  have hs : N.graph.source f ≠ h := fun he => hf.1 ((hehu f he) ▸ hehb)
  rcases hj with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact h₂
  · exact absurd h₁ hs
  · exact absurd h₁ hs
  · exact h₂


omit [Fintype V] [Fintype E] in
/-- The vertices of a path `P i` are vertices of the cycle at which no taxon attaches. -/
theorem _root_.Nanuq.CycleOrder.not_isAttachment_of_mem (hO : CycleOrder N h m b P t) {i : Fin m} {z : V}
    (hz : z ∈ (P i).map Prod.snd) : ¬ ∃ x, IsAttachment N h x z := by
  intro hx
  obtain ⟨j, rfl⟩ := (hO.attach z).1 hx
  exact hO.ne_of_mem i j _ hz rfl

/-- **Each path `P i` is empty, or the top alone**, on a binary network: its vertices are vertices of the cycle at
which no taxon attaches (`reaches_of_not_isAttachment`), and two of them in a row would be joined by an arc. -/
theorem _root_.Nanuq.CycleOrder.segment (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : IsLevelOne N) (hh₂ : 2 ≤ N.graph.indegree h) (i : Fin m) :
    (P i = [] ∧ N.Joins (t i) (b i) (b (i + 1))) ∨
      ∃ g z, P i = [(g, z)] ∧ N.Joins g (b i) z ∧ N.Joins (t i) z (b (i + 1)) := by
  have hw := hO.walk i
  rcases hP : P i with _ | ⟨⟨g, z⟩, rest⟩
  · rw [hP] at hw
    exact Or.inl ⟨rfl, hw.1⟩
  · rw [hP] at hw
    have hzP : z ∈ (P i).map Prod.snd := by rw [hP]; simp
    have hgP : g ∈ (P i).map Prod.fst := by rw [hP]; simp
    have hna := hO.not_isAttachment_of_mem hzP
    have hzb := (sameBlob_of_joins (hO.arc_mem i g hgP) hw.1).2
    cases rest with
    | nil => exact Or.inr ⟨g, z, rfl, hw.1, hw.2.1⟩
    | cons s rest =>
      exfalso
      have hsP : s.2 ∈ (P i).map Prod.snd := by rw [hP]; simp
      have hs1P : s.1 ∈ (P i).map Prod.fst := by rw [hP]; simp
      have hj : N.Joins s.1 z s.2 := hw.2.1
      have hsb := (sameBlob_of_joins (hO.arc_mem i s.1 hs1P) hj).2
      have heq := eq_of_not_isAttachment hN hBin hLevel hh₂ hzb hsb hna (hO.not_isAttachment_of_mem hsP)
      rw [← heq] at hj
      rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact target_ne_source hN s.1 (h₂.trans h₁.symm)
      · exact target_ne_source hN s.1 (h₂.trans h₁.symm)

/-- The last arc `t (-1)` enters `h`. -/
theorem _root_.Nanuq.CycleOrder.target_last (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic) (hBin : N.IsBinary)
    (hLevel : IsLevelOne N) (hh₂ : 2 ≤ N.graph.indegree h) : N.graph.target (t (-1)) = h := by
  have h0 : b (-1 + 1) = h := by rw [neg_add_cancel, hO.base]
  rcases hO.segment hN hBin hLevel hh₂ (-1) with ⟨-, hj⟩ | ⟨g, z, -, -, hj⟩
  · rw [h0] at hj
    exact target_eq_of_joins hN hBin hLevel hh₂ (hO.arc_last _) (Or.inl hj)
  · rw [h0] at hj
    exact target_eq_of_joins hN hBin hLevel hh₂ (hO.arc_last _) (Or.inl hj)

/-- An arc of the cycle into `h` is `t (-1)` or the first arc of the walk. -/
theorem _root_.Nanuq.CycleOrder.eq_of_target_eq (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hBin : N.IsBinary) (hLevel : IsLevelOne N) (hh₂ : 2 ≤ N.graph.indegree h) {f : E} (hf : f ∈ N.graph.blobArcs h)
    (hft : N.graph.target f = h) : f = t (-1) ∨ (P 0 = [] ∧ f = t 0) ∨ ∃ z, P 0 = [(f, z)] := by
  have hmem : ∀ {a a' : V}, N.Joins f a a' → h = a ∨ h = a' := by
    rintro a a' (⟨-, h₂⟩ | ⟨-, h₂⟩)
    · exact Or.inr (hft.symm.trans h₂)
    · exact Or.inl (hft.symm.trans h₂)
  have hb0 : ∀ {j : Fin m}, h = b j → j = 0 := fun hj => hO.inj (hj.symm.trans hO.base.symm)
  have hz : ∀ {l : Fin m} {g z : V} {g' : E}, P l = [(g', z)] → h ≠ z := by
    intro l _ z g' hP he
    exact hO.ne_of_mem l 0 z (by rw [hP]; simp) (he.symm.trans hO.base.symm)
  obtain ⟨l, hl⟩ := hO.cover f hf
  rcases hO.segment hN hBin hLevel hh₂ l with ⟨hP, hj⟩ | ⟨g, z, hP, hjg, hjt⟩
  · have hfl : f = t l := hl.resolve_right (by simp [hP])
    subst hfl
    rcases hmem hj with he | he
    · obtain rfl := hb0 he
      exact Or.inr (Or.inl ⟨hP, rfl⟩)
    · have := hb0 he
      rw [← eq_neg_iff_add_eq_zero.2 this]
      exact Or.inl rfl
  · rcases hl with rfl | hl
    · rcases hmem hjt with he | he
      · exact absurd he (hz (g := h) hP)
      · have := hb0 he
        rw [← eq_neg_iff_add_eq_zero.2 this]
        exact Or.inl rfl
    · have hfg : f = g := by simpa [hP] using hl
      subst hfg
      rcases hmem hjg with he | he
      · obtain rfl := hb0 he
        exact Or.inr (Or.inr ⟨z, hP⟩)
      · exact absurd he (hz (g := h) hP)

/-- **The first arc of the walk is deleted when `t (-1)` is kept**: the two arcs into `h` are `t (-1)` and the first
arc, and a parent choice keeps one of them. -/
theorem _root_.Nanuq.CycleOrder.first_mem_deletedArcs (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hBin : N.IsBinary) (hLevel : IsLevelOne N) (hh₂ : 2 ≤ N.graph.indegree h) (c : N.ParentChoice)
    (hd : t (-1) ∉ N.deletedArcs c) :
    (P 0 = [] → t 0 ∈ N.deletedArcs c) ∧ ∀ g z, P 0 = [(g, z)] → g ∈ N.deletedArcs c := by
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hh₂
  have hk₁ : k₁ ∈ N.graph.blobArcs h := mem_blobArcs_iff.2 (C.sameBlob_of_mem hN (by simp))
  have hk₂ : k₂ ∈ N.graph.blobArcs h := mem_blobArcs_iff.2 (C.swap.sameBlob_of_mem hN (by simp))
  have hlast := hO.target_last hN hBin hLevel hh₂
  -- the first arc `f` enters `h`, and differs from `t (-1)`
  have key : ∀ f, ((P 0 = [] ∧ f = t 0) ∨ ∃ z, P 0 = [(f, z)]) → N.graph.target f = h →
      f ∈ N.deletedArcs c := by
    intro f hfirst hft
    have huniq : ∀ k, k ∈ N.graph.blobArcs h → N.graph.target k = h → k = t (-1) ∨ k = f := by
      intro k hk hkt
      rcases hO.eq_of_target_eq hN hBin hLevel hh₂ hk hkt with h₁ | ⟨hP, h₁⟩ | ⟨z, hP⟩
      · exact Or.inl h₁
      · rcases hfirst with ⟨-, rfl⟩ | ⟨z', hP'⟩
        · exact Or.inr h₁
        · rw [hP] at hP'
          simp at hP'
      · rcases hfirst with ⟨hP', -⟩ | ⟨z', hP'⟩
        · rw [hP] at hP'
          simp at hP'
        · rw [hP] at hP'
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hP'
          exact Or.inr hP'.1
    have hne : f ≠ t (-1) := by
      rintro rfl
      have h₁ := huniq k₁ hk₁ C.target₁
      have h₂ := huniq k₂ hk₂ C.target₂
      simp only [or_self] at h₁ h₂
      exact C.ne (h₁.trans h₂.symm)
    by_contra hf
    exact hne (eq_of_notMem_deletedArcs hN hf hd (hft.trans hlast.symm))
  constructor
  · intro hP
    rcases hO.segment hN hBin hLevel hh₂ 0 with ⟨-, hj⟩ | ⟨g, z, hP', -, -⟩
    · rw [hO.base] at hj
      exact key _ (Or.inl ⟨hP, rfl⟩) (target_eq_of_joins hN hBin hLevel hh₂ (hO.arc_last 0) (Or.inr hj))
    · rw [hP] at hP'
      simp at hP'
  · intro g z hP
    have hw := hO.walk 0
    rw [hP, hO.base] at hw
    have hg : g ∈ N.graph.blobArcs h := hO.arc_mem 0 g (by rw [hP]; simp)
    exact key g (Or.inr ⟨z, hP⟩) (target_eq_of_joins hN hBin hLevel hh₂ hg (Or.inr hw.1))


end Segments

/-! ### The cluster of an arc of the cycle -/

section Cluster

variable [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] {h : V} {m : ℕ} [NeZero m] {b : Fin m → V}
  {P : Fin m → List (E × V)} {t : Fin m → E}

omit [Fintype V] [Fintype E] [DecidableEq X] in
/-- The cluster of an arc of the cycle that is, with deleted arcs, the only arc between a set `Q` of vertices of the
cycle and the others: the taxa attached at `Q`, or the others, as the arc enters `Q` or leaves it. -/
theorem displayedCluster_eq_of_joins (hN : N.IsPhylogenetic) (hh₂ : 2 ≤ N.graph.indegree h) (c : N.ParentChoice)
    {e : E} (he : e ∉ N.deletedArcs c) (heb : e ∈ N.graph.blobArcs h) (Q : V → Prop)
    (hQ : ∀ f ∈ N.graph.blobArcs h, (Q (N.graph.source f) ↔ Q (N.graph.target f)) ∨ f = e ∨ f ∈ N.deletedArcs c)
    {a a' : V} (hj : N.Joins e a a') (ha : ¬ Q a) (ha' : Q a') :
    (∀ x, x ∈ N.displayedCluster c (N.graph.target e) ↔ ∃ w, Q w ∧ IsAttachment N h x w) ∨
      ∀ x, x ∈ N.displayedCluster c (N.graph.target e) ↔ ∃ w, ¬ Q w ∧ IsAttachment N h x w := by
  obtain ⟨hes, het⟩ := mem_blobArcs_iff.1 heb
  rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (mem_displayedCluster_of_side hN hh₂ c he Q hQ hes het (h₂ ▸ ha') (h₁ ▸ ha))
  · refine Or.inr (mem_displayedCluster_of_side hN hh₂ c he (fun z => ¬ Q z) (fun f hf => ?_) hes het (h₂ ▸ ha)
      (fun h' => h' (h₁ ▸ ha')))
    rcases hQ f hf with hq | hq
    · exact Or.inl (not_congr hq)
    · exact Or.inr hq

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The taxa attached at a set of vertices of the cycle, by the indices of the attachments in it. -/
theorem exists_attachment_iff (hO : CycleOrder N h m b P t) (Q : V → Prop) (φ : Fin m → Prop)
    (hQ : ∀ l, Q (b l) ↔ φ l) (x : X) :
    (∃ w, Q w ∧ IsAttachment N h x w) ↔ ∃ l, φ l ∧ IsAttachment N h x (b l) := by
  constructor
  · rintro ⟨w, hq, hw⟩
    obtain ⟨l, rfl⟩ := (hO.attach w).1 ⟨x, hw⟩
    exact ⟨l, (hQ l).1 hq, hw⟩
  · rintro ⟨l, hl, hw⟩
    exact ⟨b l, (hQ l).2 hl, hw⟩

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- Each taxon attaches at exactly one `b l`. -/
theorem exists_attachment_not_iff (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hh₂ : 2 ≤ N.graph.indegree h) (φ : Fin m → Prop) (x : X) :
    (∃ l, ¬ φ l ∧ IsAttachment N h x (b l)) ↔ ¬ ∃ l, φ l ∧ IsAttachment N h x (b l) := by
  have hxb := leaf_not_sameBlob hN .refl hh₂ x
  simp only [not_exists, not_and]
  constructor
  · rintro ⟨l, hl, hw⟩ l' hl' hw'
    have := hO.inj (Quartet.IsAttachment.eq_of_isAttachment hxb hw hw')
    subst this
    exact hl hl'
  · intro hno
    obtain ⟨w, hw⟩ := exists_isAttachment hN hxb
    obtain ⟨l, rfl⟩ := (hO.attach w).1 ⟨x, hw⟩
    exact ⟨l, fun hl => hno l hl hw, hw⟩


omit [Fintype X] [DecidableEq X] in
/-- An arc of the cycle other than the arcs into `h` is not `t (-1)`. -/
theorem _root_.Nanuq.CycleOrder.ne_last_of_isTreeArc (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hBin : N.IsBinary) (hLevel : IsLevelOne N) (hh₂ : 2 ≤ N.graph.indegree h) {e : E}
    (het : N.IsTreeArc e) : e ≠ t (-1) := by
  rintro rfl
  have := hO.target_last hN hBin hLevel hh₂
  unfold RootedNetwork.IsTreeArc at het
  rw [this] at het
  omega

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- The two arcs of a segment through the top differ, when the segment does not end at `h`. -/
theorem _root_.Nanuq.CycleOrder.ne_of_segment (hO : CycleOrder N h m b P t) {i : Fin m} (hi : (i + 1).val = i.val + 1)
    {g : E} {z : V} (hP : P i = [(g, z)]) (hjg : N.Joins g (b i) z) (hjt : N.Joins (t i) z (b (i + 1))) : g ≠ t i := by
  rintro rfl
  rcases joins_cases hjg hjt with ⟨h₁, -⟩ | ⟨h₁, -⟩
  · exact hO.ne_of_mem i i z (by rw [hP]; simp) h₁.symm
  · have := hO.inj h₁
    rw [Fin.ext_iff, hi] at this
    omega

/-- **The cluster of an arc of the cycle when `t (-1)` is deleted.** The cycle with `t (-1)` deleted is a path from
`h`, and the arc `e` between `b i` and `b (i + 1)` cuts it into the part through `b 0, …, b i` and the part through
`b (i + 1), …, b (m - 1)`; the cluster of `e` is the set of taxa attached on one side, `X_0 ∪ ⋯ ∪ X_i` or its
complement. -/
theorem _root_.Nanuq.CycleOrder.displayedCluster_eq_lower (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hBin : N.IsBinary) (hLevel : IsLevelOne N) (hh₂ : 2 ≤ N.graph.indegree h) (c : N.ParentChoice) {e : E}
    (heb : e ∈ N.graph.blobArcs h) (het : N.IsTreeArc e) {i : Fin m} (hi : e = t i ∨ e ∈ (P i).map Prod.fst)
    (hd : t (-1) ∈ N.deletedArcs c) :
    N.displayedCluster c (N.graph.target e) = lowerSide N h b i.val ∨
      N.displayedCluster c (N.graph.target e) = (lowerSide N h b i.val)ᶜ := by
  have he : e ∉ N.deletedArcs c := notMem_deletedArcs_of_indegree hN c het.le
  have hne := hO.ne_last_of_isTreeArc hN hBin hLevel hh₂ het
  set Q : V → Prop := fun z => (∃ l, b l = z ∧ i.val < l.val) ∨
    ∃ l g, P l = [(g, z)] ∧ (i.val < l.val ∨ (l = i ∧ g = e)) with hQdef
  have Qb : ∀ j, Q (b j) ↔ i.val < j.val := by
    intro j
    simp only [hQdef]
    constructor
    · rintro (⟨l, hl, hil⟩ | ⟨l, g, hP, -⟩)
      · rwa [← hO.inj hl]
      · exact absurd rfl (hO.ne_of_mem l j (b j) (by rw [hP]; simp))
    · exact fun hj => Or.inl ⟨j, rfl, hj⟩
  have Qz : ∀ l g z, P l = [(g, z)] → (Q z ↔ i.val < l.val ∨ (l = i ∧ g = e)) := by
    intro l g z hP
    simp only [hQdef]
    constructor
    · rintro (⟨l', hl', -⟩ | ⟨l', g', hP', hl'⟩)
      · exact absurd hl' (hO.ne_of_mem l l' z (by rw [hP]; simp)).symm
      · have := hO.eq_of_mem l' l z (by rw [hP']; simp) (by rw [hP]; simp)
        subst this
        rw [hP] at hP'
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hP'
        rwa [hP']
    · exact fun hl => Or.inr ⟨l, g, hP, hl⟩
  have hQ : ∀ f ∈ N.graph.blobArcs h, (Q (N.graph.source f) ↔ Q (N.graph.target f)) ∨ f = e ∨
      f ∈ N.deletedArcs c := by
    intro f hf
    obtain ⟨l, hl⟩ := hO.cover f hf
    rcases hO.segment hN hBin hLevel hh₂ l with ⟨hP, hj⟩ | ⟨g, z, hP, hjg, hjt⟩
    · have hfl : f = t l := hl.resolve_right (by simp [hP])
      subst hfl
      rcases fin_add_one_cases l with ⟨-, hl1⟩ | ⟨-, rfl⟩
      · by_cases hli : l = i
        · subst hli
          exact Or.inr (Or.inl (hi.resolve_right (by simp [hP])).symm)
        · left
          rw [joins_iff_iff hj, Qb, Qb, hl1]
          have : l.val ≠ i.val := fun h' => hli (Fin.ext h')
          omega
      · exact Or.inr (Or.inr hd)
    · rcases hl with rfl | hl
      · rcases fin_add_one_cases l with ⟨-, hl1⟩ | ⟨-, rfl⟩
        · by_cases hcase : l = i ∧ g ≠ e
          · obtain ⟨rfl, hge⟩ := hcase
            refine Or.inr (Or.inl (hi.resolve_right ?_).symm)
            intro hm
            simp only [hP, List.map_cons, List.map_nil, List.mem_singleton] at hm
            exact hge hm.symm
          · left
            rw [joins_iff_iff hjt, Qz l g z hP, Qb, hl1]
            by_cases hli : l = i
            · subst hli
              have : g = e := by
                by_contra hge
                exact hcase ⟨rfl, hge⟩
              simp [this]
            · have : l.val ≠ i.val := fun h' => hli (Fin.ext h')
              simp only [hli, false_and, or_false]
              omega
        · exact Or.inr (Or.inr hd)
      · have hfg : f = g := by simpa [hP] using hl
        subst hfg
        by_cases hcase : l = i ∧ f = e
        · exact Or.inr (Or.inl hcase.2)
        · left
          rw [joins_iff_iff hjg, Qb, Qz l f z hP]
          tauto
  -- the ends of `e`
  have hsucc : e = t i → (i + 1).val = i.val + 1 := by
    intro hei
    rcases fin_add_one_cases i with ⟨-, hi1⟩ | ⟨-, rfl⟩
    · exact hi1
    · exact absurd hei hne
  have hends : ∃ a a', N.Joins e a a' ∧ ¬ Q a ∧ Q a' := by
    rcases hO.segment hN hBin hLevel hh₂ i with ⟨hP, hj⟩ | ⟨g, z, hP, hjg, hjt⟩
    · have hei : e = t i := hi.resolve_right (by simp [hP])
      have hi1 := hsucc hei
      subst hei
      exact ⟨b i, b (i + 1), hj, by rw [Qb]; omega, by rw [Qb, hi1]; omega⟩
    · rcases hi with rfl | hi
      · have hi1 := hsucc rfl
        have hgt := hO.ne_of_segment hi1 hP hjg hjt
        refine ⟨z, b (i + 1), hjt, ?_, by rw [Qb, hi1]; omega⟩
        rw [Qz i g z hP]
        simp only [lt_irrefl, true_and, false_or]
        exact hgt
      · have hge : e = g := by simpa [hP] using hi
        subst hge
        exact ⟨b i, z, hjg, by rw [Qb]; omega, (Qz i e z hP).2 (Or.inr ⟨rfl, rfl⟩)⟩
  obtain ⟨a, a', hj, ha, ha'⟩ := hends
  rcases displayedCluster_eq_of_joins hN hh₂ c he heb Q hQ hj ha ha' with hc | hc
  · right
    ext x
    simp only [lowerSide, mem_compl, mem_filter, mem_univ, true_and]
    rw [hc x, exists_attachment_iff hO Q (fun l => ¬ l.val ≤ i.val) (fun l => by rw [Qb]; omega),
      exists_attachment_not_iff hO hN hh₂]
  · left
    ext x
    simp only [lowerSide, mem_filter, mem_univ, true_and]
    rw [hc x, exists_attachment_iff hO (fun z => ¬ Q z) (fun l => l.val ≤ i.val) (fun l => by rw [Qb]; omega)]

/-- **The cluster of an arc of the cycle when `t (-1)` is kept.** The first arc of the walk is deleted
(`first_mem_deletedArcs`), the cycle is a path from `b 1` to `h`, and the arc `e` between `b i` and `b (i + 1)` cuts it
into the part through `b 1, …, b i` and the part through `b (i + 1), …, b (m - 1), b 0`; the cluster of `e` is
`X_0 ∪ X_{m-1} ∪ ⋯ ∪ X_{i+1}` or its complement. -/
theorem _root_.Nanuq.CycleOrder.displayedCluster_eq_upper (hO : CycleOrder N h m b P t) (hN : N.IsPhylogenetic)
    (hBin : N.IsBinary) (hLevel : IsLevelOne N) (hh₂ : 2 ≤ N.graph.indegree h) (c : N.ParentChoice) {e : E}
    (heb : e ∈ N.graph.blobArcs h) (het : N.IsTreeArc e) {i : Fin m} (hi : e = t i ∨ e ∈ (P i).map Prod.fst)
    (hd : t (-1) ∉ N.deletedArcs c) :
    N.displayedCluster c (N.graph.target e) = upperSide N h b i.val ∨
      N.displayedCluster c (N.graph.target e) = (upperSide N h b i.val)ᶜ := by
  have he : e ∉ N.deletedArcs c := notMem_deletedArcs_of_indegree hN c het.le
  have hne := hO.ne_last_of_isTreeArc hN hBin hLevel hh₂ het
  obtain ⟨hfa₁, hfa₂⟩ := hO.first_mem_deletedArcs hN hBin hLevel hh₂ c hd
  have hm1 := fin_val_neg_one (m := m)
  have him : i.val ≤ m - 1 := by have := i.isLt; omega
  have hneg : ∀ {l : Fin m}, l.val + 1 = m → l = -1 := fun {l} hl => by
    rcases fin_add_one_cases l with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · omega
    · exact h₂
  set Q : V → Prop := fun z => (∃ l, b l = z ∧ 1 ≤ l.val ∧ l.val ≤ i.val) ∨
    ∃ l g, P l = [(g, z)] ∧ (l.val < i.val ∨ (l = i ∧ e = t i)) with hQdef
  have Qb : ∀ j, Q (b j) ↔ 1 ≤ j.val ∧ j.val ≤ i.val := by
    intro j
    simp only [hQdef]
    constructor
    · rintro (⟨l, hl, hil⟩ | ⟨l, g, hP, -⟩)
      · rwa [← hO.inj hl]
      · exact absurd rfl (hO.ne_of_mem l j (b j) (by rw [hP]; simp))
    · exact fun hj => Or.inl ⟨j, rfl, hj⟩
  have Qz : ∀ l g z, P l = [(g, z)] → (Q z ↔ l.val < i.val ∨ (l = i ∧ e = t i)) := by
    intro l g z hP
    simp only [hQdef]
    constructor
    · rintro (⟨l', hl', -⟩ | ⟨l', g', hP', hl'⟩)
      · exact absurd hl' (hO.ne_of_mem l l' z (by rw [hP]; simp)).symm
      · have := hO.eq_of_mem l' l z (by rw [hP']; simp) (by rw [hP]; simp)
        subst this
        exact hl'
    · exact fun hl => Or.inr ⟨l, g, hP, hl⟩
  have hb0 : ∀ {l : Fin m}, l.val = 0 → l = 0 := fun hl => Fin.ext (by simpa using hl)
  -- `e` is not in the last segment unless it is the arc to the top
  have hilast : P (-1) = [] → i.val < m - 1 := by
    intro hP
    by_contra hcon
    have : i = -1 := Fin.ext (by rw [hm1]; omega)
    subst this
    exact hne (hi.resolve_right (by simp [hP]))
  have hQ : ∀ f ∈ N.graph.blobArcs h, (Q (N.graph.source f) ↔ Q (N.graph.target f)) ∨ f = e ∨
      f ∈ N.deletedArcs c := by
    intro f hf
    obtain ⟨l, hl⟩ := hO.cover f hf
    rcases hO.segment hN hBin hLevel hh₂ l with ⟨hP, hj⟩ | ⟨g, z, hP, hjg, hjt⟩
    · have hfl : f = t l := hl.resolve_right (by simp [hP])
      subst hfl
      rcases fin_add_one_cases l with ⟨-, hl1⟩ | ⟨hlm, rfl⟩
      · by_cases h0 : l.val = 0 ∧ 0 < i.val
        · obtain rfl := hb0 h0.1
          exact Or.inr (Or.inr (hfa₁ hP))
        · by_cases hli : l = i ∧ 1 ≤ l.val
          · obtain ⟨rfl, -⟩ := hli
            exact Or.inr (Or.inl (hi.resolve_right (by simp [hP])).symm)
          · left
            rw [joins_iff_iff hj, Qb, Qb, hl1]
            have : l = i → l.val = 0 := fun h' => by omega
            have : l.val ≠ i.val ∨ l.val = 0 := by
              by_cases h' : l.val = i.val
              · exact Or.inr (this (Fin.ext h'))
              · exact Or.inl h'
            omega
      · left
        have := hilast hP
        rw [joins_iff_iff hj, Qb, neg_add_cancel, Qb]
        simp only [Fin.val_zero]
        omega
    · rcases hl with rfl | hl
      · rcases fin_add_one_cases l with ⟨-, hl1⟩ | ⟨hlm, rfl⟩
        · by_cases hcase : l = i ∧ e = t i
          · obtain ⟨rfl, hei⟩ := hcase
            exact Or.inr (Or.inl hei.symm)
          · left
            rw [joins_iff_iff hjt, Qz l g z hP, Qb, hl1]
            simp only [hcase, or_false]
            omega
        · left
          rw [joins_iff_iff hjt, Qz (-1) g z hP, neg_add_cancel, Qb]
          simp only [Fin.val_zero]
          have : ¬ ((-1 : Fin m) = i ∧ e = t i) := by
            rintro ⟨rfl, h'⟩
            exact hne h'
          simp only [this, or_false]
          omega
      · have hfg : f = g := by simpa [hP] using hl
        subst hfg
        by_cases h0 : l.val = 0
        · obtain rfl := hb0 h0
          exact Or.inr (Or.inr (hfa₂ f z hP))
        · by_cases hcase : l = i ∧ e ≠ t i
          · obtain ⟨rfl, hei⟩ := hcase
            refine Or.inr (Or.inl ?_)
            rcases hi with hi | hi
            · exact absurd hi hei
            · have : e = f := by simpa [hP] using hi
              exact this.symm
          · left
            rw [joins_iff_iff hjg, Qb, Qz l f z hP]
            by_cases hli : l = i
            · subst hli
              have : e = t l := by
                by_contra h'
                exact hcase ⟨rfl, h'⟩
              simp only [this, and_self, or_true, iff_true]
              omega
            · have : l.val ≠ i.val := fun h' => hli (Fin.ext h')
              simp only [hli, false_and, or_false]
              omega
  have hsucc : e = t i → (i + 1).val = i.val + 1 := by
    intro hei
    rcases fin_add_one_cases i with ⟨-, hi1⟩ | ⟨-, rfl⟩
    · exact hi1
    · exact absurd hei hne
  have hends : ∃ a a', N.Joins e a a' ∧ ¬ Q a ∧ Q a' := by
    rcases hO.segment hN hBin hLevel hh₂ i with ⟨hP, hj⟩ | ⟨g, z, hP, hjg, hjt⟩
    · have hei : e = t i := hi.resolve_right (by simp [hP])
      have hi1 := hsucc hei
      subst hei
      have hi0 : i.val ≠ 0 := fun h0 => by
        obtain rfl := hb0 h0
        exact he (hfa₁ hP)
      exact ⟨b (i + 1), b i, hj.symm, by rw [Qb, hi1]; omega, by rw [Qb]; omega⟩
    · rcases hi with rfl | hi
      · have hi1 := hsucc rfl
        exact ⟨b (i + 1), z, hjt.symm, by rw [Qb, hi1]; omega, (Qz i g z hP).2 (Or.inr ⟨rfl, rfl⟩)⟩
      · have hge : e = g := by simpa [hP] using hi
        subst hge
        have hi0 : i.val ≠ 0 := fun h0 => by
          obtain rfl := hb0 h0
          exact he (hfa₂ e z hP)
        have het' : e ≠ t i := by
          rcases fin_add_one_cases i with ⟨-, hi1⟩ | ⟨-, rfl⟩
          · exact hO.ne_of_segment hi1 hP hjg hjt
          · exact hne
        refine ⟨z, b i, hjg.symm, ?_, by rw [Qb]; omega⟩
        rw [Qz i e z hP]
        simp only [lt_irrefl, true_and, false_or]
        exact het'
  obtain ⟨a, a', hj, ha, ha'⟩ := hends
  rcases displayedCluster_eq_of_joins hN hh₂ c he heb Q hQ hj ha ha' with hc | hc
  · right
    ext x
    simp only [upperSide, mem_compl, mem_filter, mem_univ, true_and]
    rw [hc x, exists_attachment_iff hO Q (fun l => ¬ (l.val = 0 ∨ i.val < l.val)) (fun l => by rw [Qb]; omega),
      exists_attachment_not_iff hO hN hh₂]
  · left
    ext x
    simp only [upperSide, mem_filter, mem_univ, true_and]
    rw [hc x, exists_attachment_iff hO (fun z => ¬ Q z) (fun l => l.val = 0 ∨ i.val < l.val)
      (fun l => by rw [Qb]; omega)]


end Cluster

end Nanuq.GS
