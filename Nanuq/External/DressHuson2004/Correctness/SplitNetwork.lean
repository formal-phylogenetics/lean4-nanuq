module

public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork

/-!
# Split networks from the sides of their splits

A connected graph whose vertices carry sets `Φ v` of colours, adjacent vertices differing by exactly the colour of their
edge, and any two vertices joined by a walk with as many edges as colours separate them, is a split network
(`External.HusonRuppScornavacca2010.IsSplitNetwork`), when its colours are the splits `K`, each colouring an edge, and
the labels read the sides of the splits off `Φ`. Along any walk `Φ` changes by the colours of its edges, so a walk is
at least as long as the number of colours separating its ends: the given walks are the shortest, they use each of these
colours once, and so does every shortest walk. This gives the isometric colouring of the source's proof of Theorem 3
("Claim: `G_t` is a splits graph with isometric coloring") from the sides, in place of its "by induction, no shortest
path from `v` to `w` in `G_t` can use other colors" (the departure is described at `CNA.Sides`); deleting the edges of
a colour `c` leaves two components, `c ∈ Φ v` and `c ∉ Φ v`; the graph is bipartite by the parity of `|Φ v|`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split IsSplitNetwork walkColors)

variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W]

omit [Fintype W] in
/-- Along a walk, the sides change by the colours of its edges: the splits separating its ends are among its
colours. -/
private theorem symmDiff_subset_walkColors {G : SimpleGraph W} {col : Sym2 W → Split X} (Φ : W → Finset (Split X))
    (hadj : ∀ u v, G.Adj u v → symmDiff (Φ u) (Φ v) = {col s(u, v)}) {u v : W} (p : G.Walk u v) :
    symmDiff (Φ u) (Φ v) ⊆ (walkColors col p).toFinset := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    refine (symmDiff_triangle (Φ u) (Φ v) (Φ w)).trans ?_
    rw [hadj u v h]
    simp only [walkColors, SimpleGraph.Walk.edges_cons, List.map_cons, List.toFinset_cons] at ih ⊢
    exact union_subset_union subset_rfl ih

omit [Fintype W] in
/-- A walk no longer than the number of splits separating its ends uses each of them once, and no other colour. -/
private theorem walkColors_of_length_le {G : SimpleGraph W} {col : Sym2 W → Split X} (Φ : W → Finset (Split X))
    (hadj : ∀ u v, G.Adj u v → symmDiff (Φ u) (Φ v) = {col s(u, v)}) {u v : W} (p : G.Walk u v)
    (hp : p.length ≤ (symmDiff (Φ u) (Φ v)).card) :
    (walkColors col p).Nodup ∧ (walkColors col p).toFinset = symmDiff (Φ u) (Φ v) := by
  have hsub := symmDiff_subset_walkColors Φ hadj p
  have hlen : (walkColors col p).length = p.length := by simp [walkColors]
  have h1 := card_le_card hsub
  have h2 := (walkColors col p).toFinset_card_le
  refine ⟨Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 ?_),
    (eq_of_subset_of_card_le hsub (by omega)).symm⟩
  change (walkColors col p).toFinset.card = (walkColors col p).length
  omega

/-- **A graph with the sides of its splits is a split network.** -/
theorem isSplitNetwork_of_sides {G : SimpleGraph W} {col : Sym2 W → Split X} {lab : X → W} {K : Set (Split X)}
    (Φ : W → Finset (Split X)) [Nonempty W]
    (hadj : ∀ u v, G.Adj u v → symmDiff (Φ u) (Φ v) = {col s(u, v)})
    (hwalk : ∀ u v, ∃ p : G.Walk u v, p.length = (symmDiff (Φ u) (Φ v)).card)
    (hcol : ∀ e ∈ G.edgeSet, col e ∈ K) (honto : ∀ c ∈ K, ∃ e ∈ G.edgeSet, col e = c)
    (hlab : ∀ c ∈ K, ∃ A ∈ c.val, ∀ x, c ∈ Φ (lab x) ↔ x ∈ A) :
    IsSplitNetwork G col lab K := by
  -- a walk is at least as long as the number of splits separating its ends
  have hle : ∀ u v (p : G.Walk u v), (symmDiff (Φ u) (Φ v)).card ≤ p.length := fun u v p =>
    (card_le_card (symmDiff_subset_walkColors Φ hadj p)).trans
      ((List.toFinset_card_le _).trans (by simp [walkColors]))
  -- so the walks of `hwalk` are shortest
  have hdist : ∀ u v, G.dist u v = (symmDiff (Φ u) (Φ v)).card := fun u v => by
    obtain ⟨p, hp⟩ := hwalk u v
    obtain ⟨q, hq⟩ := (p.reachable).exists_walk_length_eq_dist
    exact le_antisymm (hp ▸ SimpleGraph.dist_le p) (hq ▸ hle u v q)
  refine ⟨⟨fun u v => (hwalk u v).elim fun p _ => p.reachable⟩, ?_, ?_, hcol, honto, ?_⟩
  · -- bipartite by the parity of the number of sides
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(Φ v).card % 2, Nat.mod_lt _ two_pos⟩) fun {u v} huv hc => ?_⟩
    have h := congrArg Finset.card (hadj u v huv)
    rw [card_singleton, symmDiff_eq_sup_sdiff_inf, card_sdiff_of_subset inf_le_sup] at h
    have h' := card_union_add_card_inter (Φ u) (Φ v)
    have h'' := card_le_card (inter_subset_union : Φ u ∩ Φ v ⊆ Φ u ∪ Φ v)
    simp only [Fin.mk.injEq] at hc
    omega
  · intro u v p q hp hq
    have hp' := walkColors_of_length_le Φ hadj p (by rw [hp, hdist])
    have hq' := walkColors_of_length_le Φ hadj q (by rw [hq, hdist])
    exact ⟨hp'.1, by convert hp'.2.trans hq'.2.symm⟩
  · intro c hc
    obtain ⟨A, hA, hlA⟩ := hlab c hc
    refine ⟨A, hA, fun x y => ⟨fun ⟨r⟩ => ?_, fun hxy => ?_⟩⟩
    · -- the sides of `c` are constant along a walk avoiding the colour `c`
      have key : ∀ a b, (G.deleteEdges {e | col e = c}).Walk a b → (c ∈ Φ a ↔ c ∈ Φ b) := by
        intro a b r
        induction r with
        | nil => rfl
        | @cons u v w h r ih =>
          rw [← ih]
          have hne : col s(u, v) ≠ c := (SimpleGraph.deleteEdges_adj.1 h).2
          have h2 := hadj u v (SimpleGraph.deleteEdges_adj.1 h).1
          have : c ∉ symmDiff (Φ u) (Φ v) := by rw [h2]; simpa using hne.symm
          rw [mem_symmDiff] at this
          tauto
      rw [← hlA, ← hlA]
      exact key _ _ r
    · obtain ⟨p, hp⟩ := hwalk (lab x) (lab y)
      have hcs : c ∉ symmDiff (Φ (lab x)) (Φ (lab y)) := by
        rw [mem_symmDiff, hlA, hlA]
        tauto
      refine ⟨p.toDeleteEdges _ fun e he hce => hcs ?_⟩
      rw [← (walkColors_of_length_le Φ hadj p hp.le).2, List.mem_toFinset]
      exact List.mem_map.2 ⟨e, he, hce⟩

end External.DressHuson2004.CNA
