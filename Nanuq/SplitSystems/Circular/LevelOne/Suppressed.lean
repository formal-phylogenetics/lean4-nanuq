module

public import Nanuq.SplitSystems.Circular.LevelOne.Chains

/-!
# Suppressing the vertices of degree two of a graph whose blobs are cycles

A finite multigraph with no loop, connected, whose vertices have degree one, two or three, and whose vertices have
two arcs off bridges or none, has its blobs cycles. If each cycle has at least four vertices of degree three, the graph
`Allman2023.suppressDegreeTwo` gives, with taxa at the vertices of degree one, is an unrooted level-1 network of
Gambette et al. (`isLevelOneNetwork_suppressDegreeTwo`).

* `isBridge_of_isBridge`, `not_isBridge_of_chainGraph`: an edge of the suppressed graph is a bridge exactly when the
  arcs of its chain are; `chainGraph` is the graph of the edges whose chains have no bridge, whose vertices have two
  edges or none, so that it has no bridge (`not_isBridge_of_even`).
* `reflTransGen_of_walks`: a walk of the multigraph between vertices of degree other than two passes through the ends
  of chains.
* The tree of the level-1 network deletes one edge of `chainGraph` in each of its components: a cycle left would hold
  the whole component, its vertices having two edges of `chainGraph`.

Helper declarations of `Nanuq/SplitSystems/Circular/LevelOne.lean`, in the namespace `Nanuq.LO`.
-/

@[expose] public noncomputable section

open Phylogenetics
open Allman2023 (nodeDegree suppressDegreeTwo ChainLink)
open External.Gambette2012
open scoped Classical

namespace Nanuq.LO

/-! ### Simple graphs -/

section Simple

variable {V : Type*}

/-- Reachability in a simple graph keeps the side of a set that no edge of the graph crosses. -/
theorem mem_iff_of_reachable {H : SimpleGraph V} {S : Set V} (hS : ∀ a b, H.Adj a b → (a ∈ S ↔ b ∈ S))
    {u v : V} (h : H.Reachable u v) : u ∈ S ↔ v ∈ S := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hab ih => exact ih.trans (hS _ _ hab)

/-- **A finite graph whose vertices have even degrees has no bridge**: the component of one end of a bridge, without
it, would have a single vertex of odd degree. -/
theorem not_isBridge_of_even [Finite V] {H : SimpleGraph V} (heven : ∀ v, Even (H.neighborSet v).ncard) {a b : V}
    (hab : H.Adj a b) : ¬ H.IsBridge s(a, b) := by
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.isBridge_iff]
  intro hr
  set K := H.deleteEdges {s(a, b)} with hKdef
  set C : Set V := {w | K.Reachable a w} with hCdef
  have hbC : b ∉ C := hr
  have hK : ∀ w, w ≠ a → w ≠ b → K.neighborSet w = H.neighborSet w := by
    intro w hwa hwb
    ext x
    simp only [SimpleGraph.mem_neighborSet, hKdef, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by tauto⟩
  have hKa : K.neighborSet a = H.neighborSet a \ {b} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, hKdef, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Set.mem_sdiff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, fun hx => h' (by rw [hx])⟩
    · rintro ⟨h, h'⟩
      refine ⟨h, fun he => h' ?_⟩
      rcases Sym2.eq_iff.1 he with ⟨-, hx⟩ | ⟨hab', -⟩
      · exact hx
      · exact absurd hab' hab.ne
  have hsub : ∀ w ∈ C, K.neighborSet w ⊆ C := fun w hw x hx => hw.trans hx.reachable
  set K' := K.induce C
  have hdeg : ∀ w : C, K'.degree w = (K.neighborSet w.1).ncard := by
    intro w
    rw [degree_eq_ncard]
    have : K'.neighborSet w = Subtype.val ⁻¹' K.neighborSet w.1 := by
      ext x
      simp [K', SimpleGraph.mem_neighborSet]
    rw [this, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
    intro x hx
    exact ⟨⟨x, hsub w.1 w.2 hx⟩, rfl⟩
  have haC : a ∈ C := SimpleGraph.Reachable.refl a
  have hodd : Odd (K'.degree ⟨a, haC⟩) := by
    rw [hdeg, hKa, Set.ncard_sdiff_singleton_of_mem hab]
    obtain ⟨k, hk⟩ := heven a
    have hpos : 0 < (H.neighborSet a).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨b, hab⟩
    exact ⟨k - 1, by omega⟩
  obtain ⟨w, hwa, hw⟩ := K'.exists_ne_odd_degree_of_exists_odd_degree ⟨a, haC⟩ hodd
  rw [hdeg, hK w.1 (fun h => hwa (Subtype.ext h)) (fun h => hbC (h ▸ w.2))] at hw
  exact (Nat.not_even_iff_odd.2 hw) (heven w.1)

end Simple

/-! ### The suppressed graph -/

section Suppressed

variable {W F : Type*} {G : DirectedMultigraph W F}

/-- **A walk between vertices of degree other than two passes from the end of a chain to the other**, along chains
whose first arc it uses. -/
theorem reflTransGen_of_walks [Finite F] {A : Set F} {u v : W} (hu : nodeDegree G u ≠ 2)
    (hv : nodeDegree G v ≠ 2) (h : G.Walks A u v) :
    Relation.ReflTransGen (fun a b => ∃ d, nodeDegree G (tl G d) ≠ 2 ∧ tl G d = a ∧ chainEnd G d = b ∧ d.1 ∈ A)
      u v := by
  set R := fun a b => ∃ d, nodeDegree G (tl G d) ≠ 2 ∧ tl G d = a ∧ chainEnd G d = b ∧ d.1 ∈ A with hR
  have inv : ∀ y, G.Walks A u y → (nodeDegree G y ≠ 2 → Relation.ReflTransGen R u y) ∧
      (nodeDegree G y = 2 → ∃ d, nodeDegree G (tl G d) ≠ 2 ∧ d.1 ∈ A ∧ Relation.ReflTransGen R u (tl G d) ∧
        ∃ i < len G d, y = hd G (it G d i)) := by
    intro y hy
    induction hy with
    | refl => exact ⟨fun _ => .refl, fun h => absurd h hu⟩
    | @tail y y' _ hyy' ih =>
      obtain ⟨d', hd'A, rfl, rfl⟩ := exists_dart hyy'
      by_cases hy2 : nodeDegree G (tl G d') = 2
      · obtain ⟨d, hd2, hdA, hdr, i, hi, hyi⟩ := ih.2 hy2
        rcases eq_of_tl_eq_hd_it hd2 hi hyi with rfl | rfl
        · rw [hd_rv]
          rcases tl_it_cases hd2 hi.le with h₁ | ⟨j, hj, h₁⟩
          · rw [h₁]
            exact ⟨fun _ => hdr, fun h => absurd h hd2⟩
          · rw [h₁]
            exact ⟨fun h => absurd (lt_len hd2 (by omega)) h, fun _ => ⟨d, hd2, hdA, hdr, j, by omega, rfl⟩⟩
        · constructor
          · intro h2
            have hL : len G d = i + 1 := le_antisymm (len_le hd2 h2) hi
            refine hdr.tail ⟨d, hd2, rfl, ?_, hdA⟩
            rw [chainEnd, hL]
          · intro h2
            refine ⟨d, hd2, hdA, hdr, i + 1, ?_, rfl⟩
            by_contra hc
            have hL : len G d = i + 1 := by omega
            exact len_spec hd2 (by rw [hL]; exact h2)
      · have hr := ih.1 hy2
        constructor
        · intro h2
          have hL : len G d' = 0 := Nat.le_zero.1 (len_le hy2 (m := 0) h2)
          refine hr.tail ⟨d', hy2, rfl, ?_, hd'A⟩
          rw [chainEnd, hL, it_zero]
        · intro h2
          refine ⟨d', hy2, hd'A, hr, 0, ?_, rfl⟩
          by_contra hc
          exact len_spec hy2 (by rw [show len G d' = 0 by omega, it_zero]; exact h2)
  exact (inv v h).1 hv

variable [Finite F] (hloop : ∀ e, G.source e ≠ G.target e)
  (hnb : ∀ w, (nbAt G w).ncard ≤ 2 ∧ (nbAt G w).ncard ≠ 1)
  (hbig : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
    3 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard)

include hloop hnb hbig in
/-- An edge of the suppressed graph is the chain of a dart. -/
theorem exists_dart_of_adj {a b : {w // nodeDegree G w ≠ 2}} (hab : (suppressDegreeTwo G).Adj a b) :
    ∃ d, tl G d = a.1 ∧ chainEnd G d = b.1 := by
  have : b ∈ (suppressDegreeTwo G).neighborSet a := hab
  rwa [neighborSet_suppressDegreeTwo hloop hnb hbig] at this

include hloop hnb hbig in
/-- The chain of a dart is an edge of the suppressed graph. -/
theorem adj_of_dart {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) :
    (suppressDegreeTwo G).Adj ⟨tl G d, h⟩ ⟨chainEnd G d, chainEnd_ne_two h⟩ := by
  have : (⟨chainEnd G d, chainEnd_ne_two h⟩ : {w // nodeDegree G w ≠ 2}) ∈
      (suppressDegreeTwo G).neighborSet ⟨tl G d, h⟩ := by
    rw [neighborSet_suppressDegreeTwo hloop hnb hbig]
    exact ⟨d, rfl, rfl⟩
  exact this

include hloop hnb hbig in
/-- **The chain of a bridge is a bridge of the suppressed graph**: no other edge crosses the side of the bridge. -/
theorem isBridge_of_isBridge {d : F × Bool} (h : nodeDegree G (tl G d) ≠ 2) (hb : G.underlying.IsBridge d.1) :
    (suppressDegreeTwo G).IsBridge s(⟨tl G d, h⟩, ⟨chainEnd G d, chainEnd_ne_two h⟩) := by
  obtain ⟨S, hS, hdS, htS⟩ := exists_side hb
  rw [SimpleGraph.isBridge_iff]
  intro hr
  have key : ∀ a b, ((suppressDegreeTwo G).deleteEdges
      {s(⟨tl G d, h⟩, ⟨chainEnd G d, chainEnd_ne_two h⟩)}).Adj a b →
      (a ∈ {w : {w // nodeDegree G w ≠ 2} | w.1 ∈ S} ↔ b ∈ {w : {w // nodeDegree G w ≠ 2} | w.1 ∈ S}) := by
    intro a b hab
    rw [SimpleGraph.deleteEdges_adj] at hab
    obtain ⟨hadj, hne⟩ := hab
    obtain ⟨d₀, h₁, h₂⟩ := exists_dart_of_adj hloop hnb hbig hadj
    by_contra hx
    have h₀ : nodeDegree G (tl G d₀) ≠ 2 := h₁ ▸ a.2
    apply hne
    rw [Set.mem_singleton_iff]
    rcases bridge_cases h h₀ hS (by rw [h₁, h₂]; exact hx) with rfl | ⟨h₃, h₄⟩
    · rw [show a = ⟨tl G d₀, h⟩ from Subtype.ext h₁.symm, show b = ⟨chainEnd G d₀, chainEnd_ne_two h⟩ from
        Subtype.ext h₂.symm]
    · rw [show a = ⟨chainEnd G d, chainEnd_ne_two h⟩ from Subtype.ext (h₁.symm.trans h₄.symm),
        show b = ⟨tl G d, h⟩ from Subtype.ext (h₂.symm.trans h₃), Sym2.eq_swap]
  exact htS ((mem_iff_of_reachable key hr).2 (hd_it_mem h hS hdS le_rfl))

variable (G) in
/-- The graph of the edges of the suppressed graph whose chains have no bridge. -/
def chainGraph : SimpleGraph {w // nodeDegree G w ≠ 2} :=
  SimpleGraph.fromRel fun a b => ∃ d, tl G d = a.1 ∧ chainEnd G d = b.1 ∧ ¬ G.underlying.IsBridge d.1

include hloop hnb hbig in
theorem chainGraph_adj_iff {a b : {w // nodeDegree G w ≠ 2}} :
    (chainGraph G).Adj a b ↔ ∃ d, tl G d = a.1 ∧ chainEnd G d = b.1 ∧ ¬ G.underlying.IsBridge d.1 := by
  have hbig2 : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      2 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard := fun w hw hn => (hbig w hw hn).trans' (by omega)
  rw [chainGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | ⟨d, h₁, h₂, h₃⟩⟩
    · exact h
    · have hd2 : nodeDegree G (tl G d) ≠ 2 := h₁ ▸ b.2
      exact ⟨rv (last G d), by rw [tl_rv_last, h₂], by rw [chainEnd_rv_last hd2, h₁],
        (not_isBridge_it_iff hnb hd2 le_rfl).2 h₃⟩
  · rintro ⟨d, h₁, h₂, h₃⟩
    have hd2 : nodeDegree G (tl G d) ≠ 2 := h₁ ▸ a.2
    refine ⟨fun hab => chainEnd_ne_tl hloop hnb hbig2 hd2 (by rw [h₂, h₁, hab]), Or.inl ⟨d, h₁, h₂, h₃⟩⟩

include hloop hnb hbig in
/-- **A vertex has as many edges of `chainGraph` as arcs off bridges**, two or none. -/
theorem ncard_neighborSet_chainGraph (a : {w // nodeDegree G w ≠ 2}) :
    ((chainGraph G).neighborSet a).ncard = (nbAt G a.1).ncard := by
  set φ : F × Bool → {w // nodeDegree G w ≠ 2} := fun d =>
    if h : nodeDegree G (chainEnd G d) ≠ 2 then ⟨chainEnd G d, h⟩ else a with hφ
  have hφv : ∀ d, tl G d = a.1 → (φ d).1 = chainEnd G d := fun d hd => by
    have : nodeDegree G (chainEnd G d) ≠ 2 := chainEnd_ne_two (hd ▸ a.2)
    simp only [hφ, dite_eq_left this]
  have himg : (chainGraph G).neighborSet a = φ '' {d | tl G d = a.1 ∧ ¬ G.underlying.IsBridge d.1} := by
    ext w
    rw [SimpleGraph.mem_neighborSet, chainGraph_adj_iff hloop hnb hbig]
    constructor
    · rintro ⟨d, hd, he, hb⟩
      exact ⟨d, ⟨hd, hb⟩, Subtype.ext ((hφv d hd).trans he)⟩
    · rintro ⟨d, ⟨hd, hb⟩, rfl⟩
      exact ⟨d, hd, (hφv d hd).symm, hb⟩
  have hinj : Set.InjOn φ {d | tl G d = a.1 ∧ ¬ G.underlying.IsBridge d.1} := by
    intro d hd d' hd' he
    have := congrArg Subtype.val he
    rw [hφv d hd.1, hφv d' hd'.1] at this
    exact (chainEnd_inj hloop hnb hbig (hd.1 ▸ a.2) (hd'.1.trans hd.1.symm) this.symm).symm
  have hfst : Prod.fst '' {d : F × Bool | tl G d = a.1 ∧ ¬ G.underlying.IsBridge d.1} = nbAt G a.1 := by
    ext e
    constructor
    · rintro ⟨d, ⟨hd, hb⟩, rfl⟩
      exact hd ▸ mem_nbAt_tl hb
    · rintro ⟨hb, he⟩
      obtain ⟨d, rfl, hd⟩ := exists_dart_of_at he
      exact ⟨d, ⟨hd, hb⟩, rfl⟩
  have hinj' : Set.InjOn Prod.fst {d : F × Bool | tl G d = a.1 ∧ ¬ G.underlying.IsBridge d.1} := by
    intro d hd d' hd' he
    rcases eq_or_eq_rv he.symm with h₁ | h₁
    · exact h₁.symm
    · exfalso
      rw [h₁] at hd'
      exact tl_ne_hd hloop d (hd.1.trans (hd'.1.symm.trans (tl_rv d)))
  rw [himg, hinj.ncard_image, ← hfst, hinj'.ncard_image]

include hloop hnb hbig in
theorem chainGraph_le : chainGraph G ≤ suppressDegreeTwo G := by
  intro a b hab
  obtain ⟨d, h₁, h₂, -⟩ := (chainGraph_adj_iff hloop hnb hbig).1 hab
  have hd2 : nodeDegree G (tl G d) ≠ 2 := h₁ ▸ a.2
  have := adj_of_dart hloop hnb hbig hd2
  rwa [show a = ⟨tl G d, hd2⟩ from Subtype.ext h₁.symm, show b = ⟨chainEnd G d, chainEnd_ne_two hd2⟩ from
    Subtype.ext h₂.symm]

include hloop hnb hbig in
/-- **An edge of `chainGraph` is not a bridge of the suppressed graph**: its vertices have two edges of it or none. -/
theorem not_isBridge_of_chainGraph [Finite {w // nodeDegree G w ≠ 2}] {a b : {w // nodeDegree G w ≠ 2}}
    (hab : (chainGraph G).Adj a b) : ¬ (suppressDegreeTwo G).IsBridge s(a, b) := by
  have heven : ∀ v, Even ((chainGraph G).neighborSet v).ncard := by
    intro v
    rw [ncard_neighborSet_chainGraph hloop hnb hbig]
    rcases Nat.lt_or_ge (nbAt G v.1).ncard 1 with h | h
    · exact ⟨0, by omega⟩
    · exact ⟨1, by have := hnb v.1; omega⟩
  have hnb' := not_isBridge_of_even heven hab
  rw [SimpleGraph.isBridge_iff, not_not] at hnb' ⊢
  refine hnb'.mono fun x y hxy => ?_
  rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
  exact ⟨chainGraph_le hloop hnb hbig hxy.1, hxy.2⟩

include hloop hnb hbig in
/-- **The edges of the suppressed graph that are not bridges are those of `chainGraph`.** -/
theorem deleteBridges_adj_iff [Finite {w // nodeDegree G w ≠ 2}] {a b : {w // nodeDegree G w ≠ 2}} :
    ((suppressDegreeTwo G).deleteEdges {e | (suppressDegreeTwo G).IsBridge e}).Adj a b ↔ (chainGraph G).Adj a b := by
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · rintro ⟨hadj, hnb'⟩
    obtain ⟨d, h₁, h₂⟩ := exists_dart_of_adj hloop hnb hbig hadj
    refine (chainGraph_adj_iff hloop hnb hbig).2 ⟨d, h₁, h₂, fun hb => hnb' ?_⟩
    have hd2 : nodeDegree G (tl G d) ≠ 2 := h₁ ▸ a.2
    have := isBridge_of_isBridge hloop hnb hbig hd2 hb
    rwa [show a = ⟨tl G d, hd2⟩ from Subtype.ext h₁.symm, show b = ⟨chainEnd G d, chainEnd_ne_two hd2⟩ from
      Subtype.ext h₂.symm]
  · intro hab
    exact ⟨chainGraph_le hloop hnb hbig hab, not_isBridge_of_chainGraph hloop hnb hbig hab⟩

end Suppressed

/-! ### The level-1 network -/

variable {W F X : Type*} {G : DirectedMultigraph W F}

/-- **Suppressing the vertices of degree two of a graph whose blobs are cycles with at least four vertices of degree
three gives an unrooted level-1 network of Gambette et al.** The graph is a finite connected multigraph with no loop,
whose vertices have degree one, two or three, the vertices of degree one being the taxa, and whose vertices have two
arcs off bridges or none.

The vertices keep their degrees (`ncard_neighborSet_suppressDegreeTwo'`). The blobs are the components of
`chainGraph` (`deleteBridges_adj_iff`), which hold the vertices of degree three of a blob of the multigraph
(`reflTransGen_of_walks`). Deleting one edge of each component of `chainGraph` leaves the graph connected, since
`chainGraph` has no bridge, and acyclic: a cycle left is a cycle of `chainGraph`, whose vertices have two edges of
`chainGraph`, so that it holds its whole component, with the edge deleted. -/
theorem isLevelOneNetwork_suppressDegreeTwo [Finite F] [Fintype {w // nodeDegree G w ≠ 2}] [Nonempty X]
    (ℓ : X → {w // nodeDegree G w ≠ 2}) (hloop : ∀ e, G.source e ≠ G.target e)
    (hnb : ∀ w, (nbAt G w).ncard ≤ 2 ∧ (nbAt G w).ncard ≠ 1) (hconn : G.IsConnected)
    (hdeg : ∀ w, nodeDegree G w ≠ 2 → nodeDegree G w = 3 ∨ nodeDegree G w = 1)
    (hleaf : ∀ w : {w // nodeDegree G w ≠ 2}, nodeDegree G w.1 = 1 ↔ ∃ x, ℓ x = w) (hinj : Function.Injective ℓ)
    (hbig : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      4 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard) :
    (⟨suppressDegreeTwo G, ℓ⟩ : UnrootedNetwork {w // nodeDegree G w ≠ 2} X).IsLevelOneNetwork := by
  have hbig3 : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      3 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard := fun w hw hn => (hbig w hw hn).trans' (by omega)
  have hbig2 : ∀ w, nodeDegree G w ≠ 2 → (nbAt G w).Nonempty →
      2 ≤ {w' | G.blobSetoid w w' ∧ nodeDegree G w' ≠ 2}.ncard := fun w hw hn => (hbig w hw hn).trans' (by omega)
  set G' := suppressDegreeTwo G with hG'
  set H := chainGraph G with hH
  have hdeg' : ∀ u, G'.degree u = nodeDegree G u.1 := fun u => by
    rw [degree_eq_ncard, ncard_neighborSet_suppressDegreeTwo' hloop hnb hbig3]
  -- the blobs of the suppressed graph are the components of `chainGraph`
  have hbl : (G'.deleteEdges {e | G'.IsBridge e}) = H := by
    ext a b
    exact deleteBridges_adj_iff hloop hnb hbig3
  have hsame : ∀ u v, (⟨G', ℓ⟩ : UnrootedNetwork {w // nodeDegree G w ≠ 2} X).SameBlob u v ↔ H.Reachable u v :=
    fun u v => by rw [UnrootedNetwork.SameBlob, hbl]
  -- the chains of `G` join the vertices of the suppressed graph
  have hstep : ∀ {A : Set F} {P : {w // nodeDegree G w ≠ 2} → {w // nodeDegree G w ≠ 2} → Prop},
      (∀ d (h : nodeDegree G (tl G d) ≠ 2), d.1 ∈ A → P ⟨tl G d, h⟩ ⟨chainEnd G d, chainEnd_ne_two h⟩) →
      ∀ (u v : {w // nodeDegree G w ≠ 2}), G.Walks A u.1 v.1 → Relation.ReflTransGen P u v := by
    intro A P hP u v huv
    have key : ∀ y, Relation.ReflTransGen
        (fun a b => ∃ d, nodeDegree G (tl G d) ≠ 2 ∧ tl G d = a ∧ chainEnd G d = b ∧ d.1 ∈ A) u.1 y →
        ∀ hy : nodeDegree G y ≠ 2, Relation.ReflTransGen P u ⟨y, hy⟩ := by
      intro y hy
      induction hy with
      | refl => exact fun _ => .refl
      | @tail x y _ hxy ih =>
        obtain ⟨d, hd2, rfl, rfl, hdA⟩ := hxy
        exact fun _ => (ih hd2).tail (hP d hd2 hdA)
    exact key _ (reflTransGen_of_walks u.2 v.2 huv) v.2
  have hHreach : ∀ u v : {w // nodeDegree G w ≠ 2}, G.blobSetoid u.1 v.1 → H.Reachable u v := by
    intro u v huv
    rw [SimpleGraph.reachable_iff_reflTransGen]
    refine hstep (A := {e | ¬ G.underlying.IsBridge e}) (fun d hd2 hdA => ?_) u v huv
    exact (chainGraph_adj_iff hloop hnb hbig3).2 ⟨d, rfl, rfl, hdA⟩
  have hconn' : G'.Connected := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have : Nonempty {w // nodeDegree G w ≠ 2} := ⟨ℓ x₀⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    rw [SimpleGraph.reachable_iff_reflTransGen]
    refine hstep (A := Set.univ) (fun d hd2 _ => ?_) u v (hconn u.1 v.1)
    exact adj_of_dart hloop hnb hbig3 hd2
  refine ⟨⟨fun v => ?_, hinj, fun v => ?_⟩, ?_, ?_⟩
  · rw [hdeg']
    exact hdeg v.1 v.2
  · rw [hdeg']
    exact hleaf v
  · -- one edge of `chainGraph` in each component
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have : Nonempty (Sym2 {w // nodeDegree G w ≠ 2}) := ⟨s(ℓ x₀, ℓ x₀)⟩
    set κ := H.connectedComponentMk with hκ
    set pick : H.ConnectedComponent → Sym2 {w // nodeDegree G w ≠ 2} := fun c =>
      Classical.epsilon fun e => e ∈ H.edgeSet ∧ ∀ w ∈ e, κ w = c with hpick
    have hpick_spec : ∀ c, (∃ e, e ∈ H.edgeSet ∧ ∀ w ∈ e, κ w = c) → pick c ∈ H.edgeSet ∧ ∀ w ∈ pick c, κ w = c :=
      fun c hc => Classical.epsilon_spec hc
    set R : Set (Sym2 {w // nodeDegree G w ≠ 2}) := {e | e ∈ H.edgeSet ∧ ∃ w ∈ e, pick (κ w) = e} with hR
    have hRH : ∀ e ∈ R, e ∈ H.edgeSet := fun e he => he.1
    -- an edge of `R` is the edge picked in the component of its ends
    have hRpick : ∀ e ∈ R, ∀ w ∈ e, pick (κ w) = e := by
      rintro e ⟨heH, w', hw', hpw'⟩ w hw
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : H.Adj x y := heH
        have hκxy : κ x = κ y := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy
        rcases Sym2.mem_iff.1 hw with rfl | rfl <;> rcases Sym2.mem_iff.1 hw' with rfl | rfl
        · exact hpw'
        · rw [hκxy]; exact hpw'
        · rw [← hκxy]; exact hpw'
        · exact hpw'
    refine ⟨R, fun e he => ?_, ⟨?_, ?_⟩, fun v => ?_⟩
    · induction e using Sym2.ind with
      | _ x y => exact chainGraph_le hloop hnb hbig3 (hRH _ he)
    · -- connected: an edge of `R` is not a bridge of `chainGraph`
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have : Nonempty {w // nodeDegree G w ≠ 2} := ⟨ℓ x₀⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hr := hconn'.preconnected u v
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr ⊢
      suffices step : ∀ a b, G'.Adj a b → Relation.ReflTransGen (G'.deleteEdges R).Adj a b by
        induction hr with
        | refl => exact .refl
        | tail _ hab ih => exact ih.trans (step _ _ hab)
      intro a b hab
      by_cases habR : s(a, b) ∈ R
      · -- around the cycle
        have hHab : H.Adj a b := hRH _ habR
        have heven : ∀ v, Even (H.neighborSet v).ncard := by
          intro v
          rw [ncard_neighborSet_chainGraph hloop hnb hbig3]
          rcases Nat.lt_or_ge (nbAt G v.1).ncard 1 with h | h
          · exact ⟨0, by omega⟩
          · exact ⟨1, by have := hnb v.1; omega⟩
        have hnbH := not_isBridge_of_even heven hHab
        rw [SimpleGraph.isBridge_iff, not_not, SimpleGraph.reachable_iff_reflTransGen] at hnbH
        have key : ∀ y, Relation.ReflTransGen (H.deleteEdges {s(a, b)}).Adj a y →
            Relation.ReflTransGen (G'.deleteEdges R).Adj a y := by
          intro y hy
          induction hy with
          | refl => exact .refl
          | @tail x y hax hxy ih =>
            refine ih.tail ?_
            rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
            refine ⟨chainGraph_le hloop hnb hbig3 hxy.1, fun hxyR => hxy.2 ?_⟩
            have hκx : κ x = κ a := by
              rw [hκ, SimpleGraph.ConnectedComponent.eq]
              rw [← SimpleGraph.reachable_iff_reflTransGen] at hax
              exact (hax.mono (SimpleGraph.deleteEdges_le _)).symm
            rw [Set.mem_singleton_iff, ← hRpick _ hxyR x (Sym2.mem_mk_left x y), hκx,
              hRpick _ habR a (Sym2.mem_mk_left a b)]
        exact key b hnbH
      · exact Relation.ReflTransGen.single (SimpleGraph.deleteEdges_adj.2 ⟨hab, habR⟩)
    · -- acyclic
      intro v c hc
      have hedge : ∀ e ∈ c.edges, e ∈ H.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hadjK : (G'.deleteEdges R).Adj x y := c.adj_of_mem_edges he
          have hnbK : ¬ (G'.deleteEdges R).IsBridge s(x, y) := fun hb => hb.notMem_edges_of_isCycle hc he
          have hnbG : ¬ G'.IsBridge s(x, y) := by
            intro hb
            apply hnbK
            rw [SimpleGraph.isBridge_iff] at hb ⊢
            intro hr
            refine hb (hr.mono fun a b hab => ?_)
            rw [SimpleGraph.deleteEdges_adj] at hab ⊢
            exact ⟨(SimpleGraph.deleteEdges_adj.1 hab.1).1, hab.2⟩
          have : (G'.deleteEdges {e | G'.IsBridge e}).Adj x y :=
            SimpleGraph.deleteEdges_adj.2 ⟨(SimpleGraph.deleteEdges_adj.1 hadjK).1, hnbG⟩
          rw [hbl] at this
          exact this
      set Z := c.transfer H hedge with hZdef
      have hZ : Z.IsCycle := hc.transfer hedge
      have hclosed : ∀ x ∈ Z.support, ∀ y, H.Adj x y → s(x, y) ∈ Z.edges := by
        intro x hx y hxy
        have h2 := hZ.ncard_neighborSet_toSubgraph_eq_two hx
        have hsub : Z.toSubgraph.neighborSet x ⊆ H.neighborSet x := Z.toSubgraph.neighborSet_subset x
        have hle : (H.neighborSet x).ncard ≤ 2 := by
          rw [ncard_neighborSet_chainGraph hloop hnb hbig3]
          exact (hnb x.1).1
        have heq : Z.toSubgraph.neighborSet x = H.neighborSet x :=
          Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
        have hy : y ∈ Z.toSubgraph.neighborSet x := heq ▸ hxy
        exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.1 hy
      have hcomp : ∀ y, H.Reachable v y → y ∈ Z.support := by
        intro y hy
        rw [SimpleGraph.reachable_iff_reflTransGen] at hy
        induction hy with
        | refl => exact Z.start_mem_support
        | tail _ hxy ih => exact Z.snd_mem_support_of_mem_edges (hclosed _ ih _ hxy)
      obtain ⟨w, hw⟩ : ∃ w, s(v, w) ∈ c.edges := by
        cases c with
        | nil => exact absurd SimpleGraph.Walk.Nil.nil hc.not_nil
        | @cons a b c h p => exact ⟨b, by simp⟩
      have hvw : H.Adj v w := hedge _ hw
      obtain ⟨hpH, hpκ⟩ := hpick_spec (κ v) ⟨s(v, w), hvw, fun u hu => by
        rcases Sym2.mem_iff.1 hu with rfl | rfl
        · rfl
        · exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hvw).symm⟩
      induction hpe : pick (κ v) using Sym2.ind with
      | _ x y =>
        rw [hpe] at hpH hpκ
        have hxv : H.Reachable v x := SimpleGraph.ConnectedComponent.eq.1 (hpκ x (Sym2.mem_mk_left x y)).symm
        have hxyZ : s(x, y) ∈ Z.edges := hclosed x (hcomp x hxv) y hpH
        rw [hZdef, SimpleGraph.Walk.edges_transfer] at hxyZ
        have hK := c.adj_of_mem_edges hxyZ
        rw [SimpleGraph.deleteEdges_adj] at hK
        refine hK.2 ⟨hpH, x, Sym2.mem_mk_left x y, ?_⟩
        rw [hpκ x (Sym2.mem_mk_left x y), hpe]
    · -- one edge of `R` in a blob
      have hsub : {e ∈ R | ∀ w ∈ e, (⟨G', ℓ⟩ : UnrootedNetwork {w // nodeDegree G w ≠ 2} X).SameBlob v w} ⊆
          {pick (κ v)} := by
        rintro e ⟨heR, hall⟩
        obtain ⟨w, hw, -⟩ := heR.2
        rw [Set.mem_singleton_iff, ← hRpick e heR w hw]
        congr 1
        rw [hκ, SimpleGraph.ConnectedComponent.eq]
        exact ((hsame v w).1 (hall w hw)).symm
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton _).le
  · -- the blobs have at least four vertices
    intro u v huv hb
    rw [hsame] at hb
    have hne : (nbAt G u.1).Nonempty := by
      have hpos : 0 < (H.neighborSet u).ncard := by
        rw [SimpleGraph.reachable_iff_reflTransGen] at hb
        rcases Relation.ReflTransGen.cases_head hb with h | ⟨w, huw, -⟩
        · exact absurd h huv
        · exact (Set.ncard_pos (Set.toFinite _)).2 ⟨w, huw⟩
      rw [ncard_neighborSet_chainGraph hloop hnb hbig3] at hpos
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    refine (hbig u.1 u.2 hne).trans ?_
    have hsub : {w' | G.blobSetoid u.1 w' ∧ nodeDegree G w' ≠ 2} ⊆
        Subtype.val '' {w | (⟨G', ℓ⟩ : UnrootedNetwork {w // nodeDegree G w ≠ 2} X).SameBlob u w} := by
      rintro w' ⟨hw', h2⟩
      exact ⟨⟨w', h2⟩, (hsame u _).2 (hHreach u ⟨w', h2⟩ hw'), rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_of_injective _ Subtype.val_injective).le

end Nanuq.LO
