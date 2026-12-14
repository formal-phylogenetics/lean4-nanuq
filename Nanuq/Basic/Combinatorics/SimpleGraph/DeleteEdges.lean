module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Deleting one edge of a connected graph

Without an edge `ab`, every vertex of a connected graph is still joined to `a` or to `b`: a walk to it from `a` either
avoids the edge or passes through `b` after its last use.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Without the edge `ab`, every vertex of a connected graph is joined to `a` or to `b`. -/
theorem Connected.reachable_or_reachable_deleteEdges (hG : G.Connected) (a b w : V) :
    (G.deleteEdges {s(a, b)}).Reachable a w ∨ (G.deleteEdges {s(a, b)}).Reachable b w := by
  obtain ⟨q⟩ := hG.preconnected a w
  suffices ∀ x (p : G.Walk x w), ((G.deleteEdges {s(a, b)}).Reachable a x ∨
      (G.deleteEdges {s(a, b)}).Reachable b x) →
      (G.deleteEdges {s(a, b)}).Reachable a w ∨ (G.deleteEdges {s(a, b)}).Reachable b w from
    this a q (Or.inl .rfl)
  intro x p
  clear q
  induction p with
  | nil => exact id
  | @cons x y z hxy p ih =>
    intro hx
    apply ih
    by_cases he : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have hadj : (G.deleteEdges {s(a, b)}).Adj x y := deleteEdges_adj.2 ⟨hxy, he⟩
      exact hx.imp (fun h => h.trans hadj.reachable) (fun h => h.trans hadj.reachable)

end SimpleGraph
