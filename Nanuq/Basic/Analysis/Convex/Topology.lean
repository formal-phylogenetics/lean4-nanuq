module

public import Mathlib.Analysis.Convex.Topology

/-!
# Compact segments

A segment of a topological vector space over a locally compact ordered field is compact: it is the convex hull of its
two ends (`convexHull_pair`), a finite set (`Set.Finite.isCompact_convexHull`). The plane-graph modules
(`Nanuq/Basic/Planar/`) use it for the sides of polygons and the segments of arcs.
-/

@[expose] public section

variable (𝕜 : Type*) {E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [OrderClosedTopology 𝕜] [CompactIccSpace 𝕜] [IsTopologicalRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- A segment is compact. -/
theorem isCompact_segment (x y : E) : IsCompact (segment 𝕜 x y) := by
  rw [← convexHull_pair]
  exact (Set.toFinite {x, y}).isCompact_convexHull 𝕜
