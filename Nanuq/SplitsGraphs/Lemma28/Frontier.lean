module

public import Nanuq.SplitsGraphs.PlaneSplitsGraph
public import Nanuq.External.DressHuson2004.Correctness

/-!
# Lemma 28: the frontier and the blobs of the output

Properties (1)-(3) of Lemma 28 for every drawing of the output of the Circular Network Algorithm, read off the
invariant of its induction (`External.DressHuson2004.CNA.inv_run`), which is the paper's argument (lines 1362-1375):
the star has the properties; a split incompatible with earlier ones "makes the frontier grow by 2 edges colored by `s`,
and ensures that any splits incompatible with `s` previously coloring only one frontier edge in `G_i`, now color two
frontier edges in `G_{i+1}`" (`External.DressHuson2004.CNA.outer_step`); "Then any two edges colored by the same split
lie in the same blob, as do frontier edges coloring incompatible splits" (`External.DressHuson2004.CNA.blob_step`,
`External.DressHuson2004.CNA.blob_pair_step`); a split compatible with all others is "a single new edge", a bridge,
"not in a blob".

The frontier edges are the edges with a dart on the outer face of the map
(`External.DressHuson2004.CNA.MapReading.frontierEdges_eq`); on it a split compatible with all others has the two
darts of one edge (`External.DressHuson2004.CNA.Inv.outer_compatible`), a bridge
(`External.DressHuson2004.CNA.MapReading.isBridge`), so on no cycle (`SimpleGraph.isBridge_iff_forall_cycle_notMem`);
any other split has two darts of two edges (`External.DressHuson2004.CNA.Inv.outer_incompatible`). Blobs of the map
are blobs of the graph (`External.DressHuson2004.CNA.MapReading.exists_isCycle`).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace Nanuq.L28

open External.HusonRuppScornavacca2010 (IsSplitNetwork)
open External.DressHuson2004 (IsTrivialSplit IsCircularFor IsProcessingOrder IsDrawing run)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Two edges in one blob of the map read as a graph are in one blob of the graph. -/
theorem inSameBlob_of_dartBlob {M : CombinatorialMap ℕ} {n : ℕ} {G : SimpleGraph (Fin n)} {R : G.RotationSystem}
    {f : G.Dart → ℕ} (h : External.DressHuson2004.CNA.MapReading M G R f) {d d' : G.Dart}
    (hb : External.DressHuson2004.CNA.DartBlob M (f d) (f d')) : InSameBlob G d.edge d'.edge := by
  sorry

/-- **Properties (1)-(3) of Lemma 28** for every drawing of the output of the Circular Network Algorithm on a circular
system `S` with the trivial splits. -/
theorem hasFrontierProperties {σ : Fin (Fintype.card X) ≃ X} {S : Set (Split X)}
    (hσ : IsCircularFor σ (splitToHRS '' S)) (hO : ∀ s, IsTrivialSplit (splitToHRS s) → s ∈ S)
    (h3 : 3 ≤ Fintype.card X) {L : List (Split X)}
    (hL : IsProcessingOrder σ (splitToHRS '' S) (L.map splitToHRS)) {n : ℕ} {G : SimpleGraph (Fin n)}
    {col : Sym2 (Fin n) → Split X} {lab : X → Fin n} {D : G.PlaneDrawing}
    (hD : IsDrawing (run σ (L.map splitToHRS)) G (splitToHRS ∘ col) lab D) : HasFrontierProperties S G col D := by
  sorry

end Nanuq.L28
