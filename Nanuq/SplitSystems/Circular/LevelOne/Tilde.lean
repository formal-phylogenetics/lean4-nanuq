module

public import Nanuq.SplitSystems.Circular.LevelOne.Suppressed
public import Nanuq.SplitSystems.Circular.Defs
public import Nanuq.SplitSystems.Circular.Kept
public import Nanuq.SplitSystems.Circular.Contracted

/-!
# The blobs of `N_c⁻`

`N_c⁻` (`Nanuq.Quartet.tildeGraph` at the set of all taxa) contracts the 2- and 3-cycles of `N⁻`. Its arcs that are
not bridges are those of the cycles of `N⁻` with at least four vertices of degree three (`isBridge_tilde_iff`,
`exists_isQuartetCycle`), whose vertices are alone in their classes (`eq_of_toV_eq`). So a vertex of `N_c⁻` has two
arcs off bridges, those of its cycle, or none (`nbAt_tilde`), and the vertices of degree three of its blob are those of
the cycle (`four_le_ncard_blob_tilde`).

Helper declarations of `Nanuq/SplitSystems/Circular/LevelOne.lean`, in the namespace `Nanuq.LO`.
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open PhyloNetwork PhyloNetwork.Level1
open Allman2023 (nodeDegree)
open Nanuq.Quartet
open scoped Classical

namespace Nanuq.LO

variable {V E X : Type*} {N : RootedNetwork V E X}

/-- A vertex of a 2- or 3-cycle of `N⁻`, contracted in `N_c⁻`. -/
def IsSmall (N : RootedNetwork V E X) [Fintype X] (v : V) : Prop :=
  ∃ h, IsQuartetCycle N univ h ∧ cycleSize N univ h ≤ 3 ∧ N.graph.blobSetoid h v

variable [Fintype X]

/-- **A vertex of no contracted cycle is alone in its class.** -/
theorem eq_of_toV_eq {v w : V} {hv : IsKept N univ v} {hw : IsKept N univ w} (hs : ¬ IsSmall N v)
    (h : toV hw = toV hv) : w = v := by
  have hS : ∀ f ∈ contractedArcs N univ, ¬ N.graph.Crosses f {v} := by
    rintro f ⟨h', hQ, h3, hf⟩ hc
    obtain ⟨h₁, h₂⟩ := mem_blobArcs_iff.1 hf
    rcases hc with ⟨hs', -⟩ | ⟨ht, -⟩
    · exact hs ⟨h', hQ, h3, Set.mem_singleton_iff.1 hs' ▸ h₁⟩
    · exact hs ⟨h', hQ, h3, Set.mem_singleton_iff.1 ht ▸ h₂⟩
  exact (mem_iff_of_toV_eq hS h).2 rfl

/-- **A class of a contracted cycle lies in the cycle.** -/
theorem blob_of_toV_eq {h v w : V} {hv : IsKept N univ v} {hw : IsKept N univ w} (hb : N.graph.blobSetoid h v)
    (heq : toV hw = toV hv) : N.graph.blobSetoid h w := by
  have hS : ∀ f ∈ contractedArcs N univ, ¬ N.graph.Crosses f {u | N.graph.blobSetoid h u} := by
    rintro f ⟨h', -, -, hf⟩ hc
    obtain ⟨h₁, h₂⟩ := mem_blobArcs_iff.1 hf
    rcases hc with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact ht (sameBlob_trans hs (sameBlob_trans (sameBlob_symm h₁) h₂))
    · exact hs (sameBlob_trans ht (sameBlob_trans (sameBlob_symm h₂) h₁))
  exact (mem_iff_of_toV_eq hS heq).2 hb

/-- `N_c⁻` has no loop. -/
theorem source_ne_target_tilde (hN : N.IsPhylogenetic) (e : TildeE N univ) :
    (tildeGraph N univ).source e ≠ (tildeGraph N univ).target e := by
  intro he
  rw [tildeGraph_source, tildeGraph_target] at he
  by_cases hs : IsSmall N (N.graph.source e.1)
  · obtain ⟨h, hQ, h3, hb⟩ := hs
    exact e.2.2 ⟨h, hQ, h3, mem_blobArcs_iff.2 ⟨hb, blob_of_toV_eq hb he.symm⟩⟩
  · exact target_ne_source hN e.1 (eq_of_toV_eq hs he.symm)

/-- A vertex of a cycle of at least four vertices of degree three is in no contracted cycle. -/
theorem not_isSmall_of_big {h : V} (h4 : 3 < cycleSize N univ h) {v : V} (hv : N.graph.blobSetoid h v) :
    ¬ IsSmall N v := by
  rintro ⟨h', -, h3, hv'⟩
  have hh : N.graph.blobSetoid h h' := sameBlob_trans hv (sameBlob_symm hv')
  have : cycleSize N univ h = cycleSize N univ h' := by
    unfold cycleSize
    congr 1
    ext u
    exact and_congr_left fun _ => ⟨fun hu => sameBlob_trans (sameBlob_symm hh) hu, fun hu => sameBlob_trans hh hu⟩
  omega

/-- An arc of a cycle of at least four vertices of degree three is not contracted. -/
theorem notMem_contractedArcs_of_big {h : V} (h4 : 3 < cycleSize N univ h) {f : E} (hf : f ∈ N.graph.blobArcs h) :
    f ∉ contractedArcs N univ := by
  rintro ⟨h', hQ, h3, hf'⟩
  exact not_isSmall_of_big h4 (mem_blobArcs_iff.1 hf).1 ⟨h', hQ, h3, (mem_blobArcs_iff.1 hf').1⟩

/-- The degree of the class of a vertex of no contracted cycle is its degree in the quartet network. -/
theorem nodeDegree_toV {v : V} (hv : IsKept N univ v) (hs : ¬ IsSmall N v) :
    nodeDegree (tildeGraph N univ) (toV hv) = keptDegree N univ v := by
  have hnc : ∀ {e : E}, (N.graph.source e = v ∨ N.graph.target e = v) → e ∉ contractedArcs N univ := by
    rintro e he ⟨h', hQ, h3, hf⟩
    obtain ⟨h₁, h₂⟩ := mem_blobArcs_iff.1 hf
    rcases he with he | he
    · exact hs ⟨h', hQ, h3, he ▸ h₁⟩
    · exact hs ⟨h', hQ, h3, he ▸ h₂⟩
  have h₁ : Subtype.val '' {f : TildeE N univ | (tildeGraph N univ).target f = toV hv} =
      {e | e ∈ trekArcs N univ ∧ N.graph.target e = v} := by
    ext e
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f.2.1, eq_of_toV_eq (hw := isKept_target f.2.1) hs hf⟩
    · rintro ⟨he, rfl⟩
      exact ⟨⟨e, he, hnc (Or.inr rfl)⟩, rfl, rfl⟩
  have h₂ : Subtype.val '' {f : TildeE N univ | (tildeGraph N univ).source f = toV hv} =
      {e | e ∈ trekArcs N univ ∧ N.graph.source e = v} := by
    ext e
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f.2.1, eq_of_toV_eq (hw := isKept_source f.2.1) hs hf⟩
    · rintro ⟨he, rfl⟩
      exact ⟨⟨e, he, hnc (Or.inl rfl)⟩, rfl, rfl⟩
  rw [nodeDegree, DirectedMultigraph.indegree, DirectedMultigraph.outdegree, keptDegree, ← h₁, ← h₂,
    Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_image_of_injective _ Subtype.val_injective]

section Network

variable [Fintype V] [Fintype E]
variable (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : IsLevelOne N) (hX : Nontrivial X)
include hN hBin hX

set_option linter.unusedSectionVars false in
/-- A kept vertex is below `LSA(X)`. -/
theorem reaches_of_isKept {v : V} (hv : IsKept N univ v) : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) v := by
  have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
  obtain ⟨e, he, hev⟩ := hv
  have hb := (mem_belowArcs_of_mem_trekArcs hNB hX he).1
  rcases hev with rfl | rfl
  · exact hb
  · exact hb.tail ⟨e, rfl, rfl⟩

include hLevel in
/-- **An arc of `N_c⁻` is a bridge exactly when it is one of `N`.** A cut of `N` gives a cut of `N_c⁻`; a cut of
`N_c⁻` avoiding `LSA(X)` gives one of `N`, since the arcs of `N` entering the vertices below `LSA(X)` enter
`LSA(X)`. -/
theorem isBridge_tilde_iff (e : TildeE N univ) :
    (tildeGraph N univ).underlying.IsBridge e ↔ N.graph.underlying.IsBridge e.1 := by
  have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
  set l := lsa hN Set.univ Set.univ_nonempty with hl
  constructor
  · intro hb
    obtain ⟨S₀, hS₀⟩ := ((tildeGraph N univ).isBridge_iff e).1 hb
    have hlk : IsKept N univ l := by
      refine ⟨(rootTreeArc hN hBin hX).1, CC.mem_trekArcs_univ hN hBin hLevel ?_, Or.inl ?_⟩
      · rw [source_rootTreeArc hNB hX]
        exact .refl
      · exact source_rootTreeArc hNB hX
    obtain ⟨S', hS', hlS'⟩ : ∃ S' : Set (TildeV N univ), (∀ f, (tildeGraph N univ).Crosses f S' ↔ f = e) ∧
        toV hlk ∉ S' := by
      by_cases h : toV hlk ∈ S₀
      · refine ⟨S₀ᶜ, fun f => ?_, fun h' => h' h⟩
        rw [← hS₀ f]
        unfold DirectedMultigraph.Crosses
        simp only [Set.mem_compl_iff]
        tauto
      · exact ⟨S₀, hS₀, h⟩
    refine (N.graph.isBridge_iff e.1).2 ⟨{v | ∃ hv : IsKept N univ v, toV hv ∈ S'}, fun f => ?_⟩
    have hmem : ∀ {v : V} (hv : IsKept N univ v), v ∈ {v | ∃ hv : IsKept N univ v, toV hv ∈ S'} ↔ toV hv ∈ S' :=
      fun hv => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv, h⟩⟩
    by_cases hf : f ∈ trekArcs N univ
    · unfold DirectedMultigraph.Crosses
      rw [hmem (isKept_source hf), hmem (isKept_target hf)]
      by_cases hc : f ∈ contractedArcs N univ
      · constructor
        · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
          · exact absurd (toV_eq_of_mem_contractedArcs hc ▸ h₁) h₂
          · exact absurd ((toV_eq_of_mem_contractedArcs hc).symm ▸ h₁) h₂
        · rintro rfl
          exact absurd hc e.2.2
      · have := hS' ⟨f, hf, hc⟩
        unfold DirectedMultigraph.Crosses at this
        rw [tildeGraph_source, tildeGraph_target] at this
        rw [this]
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · constructor
      · intro hcr
        exfalso
        have hsrc : ¬ N.graph.Reaches l (N.graph.source f) := fun h =>
          hf (CC.mem_trekArcs_univ hN hBin hLevel h)
        rcases hcr with ⟨⟨hv, -⟩, -⟩ | ⟨⟨hv, h₁⟩, -⟩
        · exact hsrc (reaches_of_isKept hN hBin hX hv)
        · have hr := reaches_of_isKept hN hBin hX hv
          have hfb : f ∉ N.belowArcs (Allman2023.lsaNode hNB hX) Set.univ := fun h => hsrc h.1
          rw [Allman2023.mem_belowArcs_univ_iff hNB hX, not_not] at hfb
          have heq : N.graph.target f = l := eq_of_reaches_of_reaches hN.acyclic hfb hr
          have : toV hv = toV hlk := Subtype.ext (congrArg (Quot.mk _) heq)
          exact hlS' (this ▸ h₁)
      · rintro rfl
        exact absurd e.2.1 hf
  · intro hb
    obtain ⟨S, hS⟩ := (N.graph.isBridge_iff e.1).1 hb
    have hc : ∀ f ∈ contractedArcs N univ, ¬ N.graph.Crosses f S := fun f hf hcr => e.2.2 ((hS f).1 hcr ▸ hf)
    refine ((tildeGraph N univ).isBridge_iff e).2 ⟨tildeSide N univ S, fun f => ?_⟩
    rw [crosses_tildeSide hc, hS]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

include hLevel in
/-- **An arc below `LSA(X)` that is not a bridge is on a cycle of `N⁻`**: a taxon is below the hybrid node and one is
not, since otherwise the arc below the hybrid node would make a stable ancestor of the taxa below `LSA(X)`. -/
theorem exists_isQuartetCycle {e : E} (hb : ¬ N.graph.underlying.IsBridge e)
    (he : N.graph.Reaches (lsa hN Set.univ Set.univ_nonempty) (N.graph.source e)) :
    ∃ h, IsQuartetCycle N univ h ∧ e ∈ N.graph.blobArcs h := by
  set l := lsa hN Set.univ Set.univ_nonempty
  obtain ⟨hst, hleast⟩ := lsa_spec hN Set.univ Set.univ_nonempty
  obtain ⟨h, hh₂, heh⟩ := exists_reticulation_of_not_isBridge hN hb
  obtain ⟨a, ha⟩ := exists_reaches_leaf hN h
  obtain ⟨c, hc⟩ : ∃ c, ¬ N.graph.Reaches h (N.leaf c) := by
    by_contra hall
    push Not at hall
    obtain ⟨g, hgs, hgu, hgb⟩ := exists_child_arc hN hBin hLevel (v := h) .refl hh₂
    have hleaf : ∀ x, N.leaf x ≠ h := by
      intro x hx
      have := hN.leaf_indegree x
      rw [hx] at this
      omega
    have hst' := CC.isStableAncestor_of_isBridge hN hgb fun x =>
      reaches_target_of_unique_out hgu (hall x) (hleaf x)
    have h₁ : N.graph.Reaches (N.graph.target g) l := hleast _ hst'
    obtain ⟨S, hS, ht, hs⟩ := DirectedMultigraph.exists_oriented_cut hgb
    have hsrc : N.graph.source e ∈ S := DirectedMultigraph.mem_of_reaches_of_cut hS hs (h₁.trans he) ht
    have hhS : h ∉ S := hgs ▸ hs
    exact hhS ((DirectedMultigraph.mem_iff_of_blobSetoid N.graph hS
      (Quotient.sound (sameBlob_symm (mem_blobArcs_iff.1 heh).1))).1 hsrc)
  refine ⟨h, ⟨hh₂, fun f hf => ?_⟩, heh⟩
  rw [trekArcs_eq_wedgeArcs hN]
  exact blobArcs_subset_wedgeArcs hN hBin hLevel hh₂ (Finset.mem_coe.2 (mem_univ a))
    (Finset.mem_coe.2 (mem_univ c)) ha hc f hf

include hLevel in
/-- **A vertex of `N_c⁻` with an arc off bridges is a vertex of a cycle of `N⁻` with at least four vertices of degree
three**, and its arcs off bridges are the arcs of the cycle there. -/
theorem exists_big_of_mem_nbAt {w : TildeV N univ} {g₀ : TildeE N univ} (hg₀ : g₀ ∈ nbAt (tildeGraph N univ) w) :
    ∃ h v, ∃ hv : IsKept N univ v, IsQuartetCycle N univ h ∧ 3 < cycleSize N univ h ∧ N.graph.blobSetoid h v ∧
      toV hv = w ∧ ∀ g : TildeE N univ, g ∈ nbAt (tildeGraph N univ) w ↔
        g.1 ∈ N.graph.blobArcs h ∧ (N.graph.source g.1 = v ∨ N.graph.target g.1 = v) := by
  have hNB : Allman2023.IsBinaryNetwork N := Allman2023.isBinaryNetwork_iff.2 ⟨hN, hBin⟩
  obtain ⟨hnb₀, hat₀⟩ := hg₀
  have hnbN : ¬ N.graph.underlying.IsBridge g₀.1 := fun h =>
    hnb₀ ((isBridge_tilde_iff hN hBin hLevel hX g₀).2 h)
  obtain ⟨h, hQ, hg₀h⟩ := exists_isQuartetCycle hN hBin hLevel hX hnbN (mem_belowArcs_of_mem_trekArcs hNB hX g₀.2.1).1
  have h4 : 3 < cycleSize N univ h := by
    by_contra h3
    exact g₀.2.2 ⟨h, hQ, by omega, hg₀h⟩
  obtain ⟨v, hv, hvb, rfl⟩ : ∃ v, ∃ hv : IsKept N univ v, N.graph.blobSetoid h v ∧ toV hv = w := by
    rcases hat₀ with h₁ | h₁
    · exact ⟨_, isKept_source g₀.2.1, (mem_blobArcs_iff.1 hg₀h).1, h₁⟩
    · exact ⟨_, isKept_target g₀.2.1, (mem_blobArcs_iff.1 hg₀h).2, h₁⟩
  have hvs := not_isSmall_of_big h4 hvb
  refine ⟨h, v, hv, hQ, h4, hvb, rfl, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨hnb, hat⟩
    have hnbg : ¬ N.graph.underlying.IsBridge g.1 := fun h' => hnb ((isBridge_tilde_iff hN hBin hLevel hX g).2 h')
    have hat' : N.graph.source g.1 = v ∨ N.graph.target g.1 = v := by
      rcases hat with h₁ | h₁
      · exact Or.inl (eq_of_toV_eq (hw := isKept_source g.2.1) hvs h₁)
      · exact Or.inr (eq_of_toV_eq (hw := isKept_target g.2.1) hvs h₁)
    refine ⟨?_, hat'⟩
    have hs := sameBlob_of_not_isBridge hnbg
    rcases hat' with h₁ | h₁
    · have hb : N.graph.blobSetoid h (N.graph.source g.1) := by rw [h₁]; exact hvb
      exact mem_blobArcs_iff.2 ⟨hb, sameBlob_trans hb hs⟩
    · have hb : N.graph.blobSetoid h (N.graph.target g.1) := by rw [h₁]; exact hvb
      exact mem_blobArcs_iff.2 ⟨sameBlob_trans hb (sameBlob_symm hs), hb⟩
  · rintro ⟨hgb, hat⟩
    refine ⟨fun h' => hgb.1 ((isBridge_tilde_iff hN hBin hLevel hX g).1 h'), ?_⟩
    rcases hat with h₁ | h₁
    · exact Or.inl (Subtype.ext (congrArg (Quot.mk _) h₁))
    · exact Or.inr (Subtype.ext (congrArg (Quot.mk _) h₁))

include hLevel in
/-- **A vertex of `N_c⁻` has two arcs off bridges, those of its cycle, or none.** -/
theorem nbAt_tilde (w : TildeV N univ) :
    (nbAt (tildeGraph N univ) w).ncard ≤ 2 ∧ (nbAt (tildeGraph N univ) w).ncard ≠ 1 := by
  rcases (nbAt (tildeGraph N univ) w).eq_empty_or_nonempty with he | ⟨g₀, hg₀⟩
  · rw [he, Set.ncard_empty]
    omega
  obtain ⟨h, v, hv, hQ, h4, hvb, rfl, hiff⟩ := exists_big_of_mem_nbAt hN hBin hLevel hX hg₀
  obtain ⟨f, f', hff, hf, hf', hfv, hf'v⟩ := exists_two_blobArcs hN hBin hLevel hQ.1 hvb
  obtain ⟨T, k₁, k₂, pL, pR, C⟩ := exists_blobCycle hN hBin hLevel (v := h) .refl hQ.1
  have hT : ∀ {k}, k ∈ N.graph.blobArcs h → k ∈ trekArcs N univ ∧ k ∉ contractedArcs N univ := fun hk =>
    ⟨hQ.2 _ hk, notMem_contractedArcs_of_big h4 hk⟩
  have hset : nbAt (tildeGraph N univ) (toV hv) = {⟨f, hT hf⟩, ⟨f', hT hf'⟩} := by
    ext g
    rw [hiff g]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hg, hgv⟩
      by_contra hc
      push Not at hc
      exact C.degLeTwo hN hLevel hQ.1 v g.1 f f' hg hf hf' hgv hfv hf'v (fun h' => hc.1 (Subtype.ext h'))
        (fun h' => hc.2 (Subtype.ext h')) hff
    · rintro (rfl | rfl)
      · exact ⟨hf, hfv⟩
      · exact ⟨hf', hf'v⟩
  rw [hset, Set.ncard_pair (fun h' => hff (congrArg Subtype.val h'))]
  omega

include hLevel in
/-- **The blob of a vertex of `N_c⁻` with an arc off bridges has at least four vertices of degree three**: those of
its cycle of `N⁻`. -/
theorem four_le_ncard_blob_tilde (w : TildeV N univ) (hne : (nbAt (tildeGraph N univ) w).Nonempty) :
    4 ≤ {w' | (tildeGraph N univ).blobSetoid w w' ∧ nodeDegree (tildeGraph N univ) w' ≠ 2}.ncard := by
  obtain ⟨g₀, hg₀⟩ := hne
  obtain ⟨h, v, hv, hQ, h4, hvb, rfl, -⟩ := exists_big_of_mem_nbAt hN hBin hLevel hX hg₀
  have hkept : ∀ {u}, N.graph.blobSetoid h u → IsKept N univ u := fun hu => by
    obtain ⟨f, -, -, hf, -, hfu, -⟩ := exists_two_blobArcs hN hBin hLevel hQ.1 hu
    exact ⟨f, hQ.2 f hf, hfu⟩
  have hwalk : ∀ u, N.graph.Walks {e | ¬ N.graph.underlying.IsBridge e} v u → ∃ hu : IsKept N univ u,
      (tildeGraph N univ).Walks {e | ¬ (tildeGraph N univ).underlying.IsBridge e} (toV hv) (toV hu) := by
    intro u hu
    induction hu with
    | refl => exact ⟨hv, .refl⟩
    | @tail a b hva hab ih =>
      obtain ⟨ha, hT⟩ := ih
      obtain ⟨f, hf, hl⟩ := hab
      have hab' : N.graph.blobSetoid h a := sameBlob_trans hvb hva
      have hfb : f ∈ N.graph.blobArcs h := by
        rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hf, hab'⟩
        · exact mem_blobArcs_iff.2 ⟨sameBlob_trans hab' (sameBlob_symm (sameBlob_of_not_isBridge hf)), hab'⟩
      have hft : f ∈ trekArcs N univ := hQ.2 f hfb
      have hfc := notMem_contractedArcs_of_big h4 hfb
      have hbT : ¬ (tildeGraph N univ).underlying.IsBridge ⟨f, hft, hfc⟩ := fun h' =>
        hf ((isBridge_tilde_iff hN hBin hLevel hX _).1 h')
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨isKept_target hft, hT.tail ⟨⟨f, hft, hfc⟩, hbT, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨isKept_source hft, hT.tail ⟨⟨f, hft, hfc⟩, hbT, Or.inr ⟨rfl, rfl⟩⟩⟩
  set φ : V → TildeV N univ := fun u => if hu : IsKept N univ u then toV hu else toV hv with hφ
  have hφu : ∀ {u} (hu : IsKept N univ u), φ u = toV hu := fun hu => by simp only [hφ, dite_eq_left hu]
  refine h4.trans_le (Set.ncard_le_ncard_of_injOn φ ?_ ?_ (Set.toFinite _))
  · rintro u ⟨hu, h2⟩
    have hk := hkept hu
    rw [Set.mem_ofPred_eq, hφu hk]
    obtain ⟨hk', hT⟩ := hwalk u (sameBlob_trans (sameBlob_symm hvb) hu)
    exact ⟨hT, by rw [nodeDegree_toV hk (not_isSmall_of_big h4 hu)]; exact h2⟩
  · rintro u ⟨hu, -⟩ u' ⟨hu', -⟩ he
    rw [hφu (hkept hu), hφu (hkept hu')] at he
    exact (eq_of_toV_eq (not_isSmall_of_big h4 hu') he)

omit hX in
include hLevel in
/-- **The vertices of `N_c⁻` of degree other than two have degree three, or one at the taxa.** -/
theorem nodeDegree_tilde_cases (w : TildeV N univ) (h2 : nodeDegree (tildeGraph N univ) w ≠ 2) :
    nodeDegree (tildeGraph N univ) w = 3 ∨ ((∃ x, ∃ hx : IsKept N univ (N.leaf x), toV hx = w) ∧
      nodeDegree (tildeGraph N univ) w = 1) := by
  have hle := CC.nodeDegree_tildeGraph_le hN hBin hLevel w
  by_cases hl : ∃ x ∈ (univ : Finset X), ∃ hx : IsKept N univ (N.leaf x), toV hx = w
  · obtain ⟨x, -, hx, rfl⟩ := hl
    exact Or.inr ⟨⟨x, hx, rfl⟩, nodeDegree_toV_leaf hN hx⟩
  · push Not at hl
    have := two_le_nodeDegree hN w hl
    omega

end Network

end Nanuq.LO
