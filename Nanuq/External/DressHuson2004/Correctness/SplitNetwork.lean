module

public import Nanuq.External.HusonRuppScornavacca2010.SplitNetwork

/-!
# Split networks from the sides of their splits

A connected graph whose vertices carry sets `Φ v` of colours, adjacent vertices differing by exactly the colour of their
edge, and any two vertices joined by a walk with as many edges as colours separate them, is a split network
(`External.HusonRuppScornavacca2010.IsSplitNetwork`), when its colours are the splits `K`, each colouring an edge, and
the labels read the sides of the splits off `Φ`. Along any walk `Φ` changes by the colours of its edges, so a walk is
at least as long as the number of colours separating its ends: the given walks are the shortest, they use each of these
colours once, and so does every shortest walk. This is the isometric colouring of the source's proof of Theorem 3 ("If
`v` and `w` lie in the same connected component of `G_t`, then clearly `d_{G_t}(v, w) = |C_t(v, w)|`"); deleting the
edges of a colour `c` leaves two components, `c ∈ Φ v` and `c ∉ Φ v`; the graph is bipartite by the parity of `|Φ v|`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split IsSplitNetwork)

variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W]

/-- **A graph with the sides of its splits is a split network.** -/
theorem isSplitNetwork_of_sides {G : SimpleGraph W} {col : Sym2 W → Split X} {lab : X → W} {K : Set (Split X)}
    (Φ : W → Finset (Split X)) [Nonempty W]
    (hadj : ∀ u v, G.Adj u v → symmDiff (Φ u) (Φ v) = {col s(u, v)})
    (hwalk : ∀ u v, ∃ p : G.Walk u v, p.length = (symmDiff (Φ u) (Φ v)).card)
    (hcol : ∀ e ∈ G.edgeSet, col e ∈ K) (honto : ∀ c ∈ K, ∃ e ∈ G.edgeSet, col e = c)
    (hlab : ∀ c ∈ K, ∃ A ∈ c.val, ∀ x, c ∈ Φ (lab x) ↔ x ∈ A) :
    IsSplitNetwork G col lab K := by
  sorry

end External.DressHuson2004.CNA
