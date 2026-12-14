module

public import Nanuq.External.BandeltDress1992.Splits
public import Mathlib.Tactic.NormNum

/-!
# Bryant, Moulton 2004: the Neighbor-Net algorithm

D. Bryant, V. Moulton, *Neighbor-Net: an agglomerative method for the construction of phylogenetic networks*, Mol.
Biol. Evol. 21 (2004), 255-265, <https://doi.org/10.1093/molbev/msh018>. NANUQ cites it as [Bryant2004]: Step 4,
"Use the NeighborNet Algorithm [Bryant2004] to determine a weighted circular split system approximating the quartet
distance" (NANUQ, lines 1696-1698).

The source describes the method in words: the selection formulas (1)-(3) of Bryant, Moulton 2004, the reduction
formulas, and the split weights by least squares, (4)-(8) of Bryant, Moulton 2004. Its procedure is written out as
pseudo-code in Bryant, Moulton, Spillner 2007, Section 3 (Figure 2, formulas (1)-(4) of Bryant, Moulton, Spillner 2007), "a detailed description of the Neighbor-Net algorithm, as implemented in the current
version of SplitsTree", which this file follows where the source leaves the procedure informal:

* the clusters are ordered lists, `Θ_C = c₁, …, c_k`; a cluster with three elements or more is reduced from its first
  three (lines 6-15 of Figure 2 of Bryant, Moulton, Spillner 2007), and the ordering of `X` is read off by expanding
  each reduction back ((2) of Bryant, Moulton, Spillner 2007);
* the reduction formulas are (1) of Bryant, Moulton, Spillner 2007: the source's
  `d(u, a) = a d(x, a) + b d(y, a)`, `d(v, a) = b d(y, a) + c d(z, a)` have "a typographical error" (Bryant, Moulton,
  Spillner 2007, Section 3), and read `d(u, a) = (α + β) d(x, a) + γ d(y, a)`,
  `d(v, a) = α d(y, a) + (β + γ) d(z, a)`;
* the new nodes `u, v` replacing `x, y, z` are named `x` and `z`, as in Huson, Rupp, Scornavacca 2010, Section 10.4.1
  ("a configuration of three nodes `x`, `y` and `z` is replaced by a couple consisting of `x` and `z`"): no node is
  created, and expanding a reduction puts `y` back between `x` and `z`.

The choices the procedure leaves open (the pair of clusters and the pair of nodes when several minimize (2) and (3) of
Bryant, Moulton 2004, the orientation of the merged cluster, the ordering returned on at most three nodes, the cluster
reduced when several have three elements or more) are not fixed: `FindOrdering c 𝒞 d Θ` holds for every ordering `Θ`
that some resolution of them returns. The coefficients `α, β, γ` of the reduction (`ReductionCoeffs`) are a parameter,
positive with sum `1`. The weights `W` of the least squares (`IsLeastSquaresFit`) are a parameter that the definitions
put no condition on. The consistency theorem (`External.BryantMoultonSpillner2007.theorem4_1`) takes them positive off
the diagonal, a hypothesis of the formalization: Bryant, Moulton, Spillner 2007 have no `W` (their non-negative least
squares "finds the distance function [...] that is closest to `d`"), and with `W = 0` every weighting would be a
minimizer.

* `IsOrdering`, `Adjacent`, `IsCompatibleSplit`, `IsCircular`: orderings, neighbours, the splits whose side is a run of
  consecutive taxa, circular collections of splits.
* `clusterSet`, `IsClusterSet`, `IsCompatibleWithClusters`: the collections of ordered clusters.
* `clusterDist`, `qCriterion`, `qHat`: the selection formulas (1), (2), (3) of Bryant, Moulton 2004.
* `IsMergedCluster`, `ReductionCoeffs`, `reduceDist`, `IsExpansion`: agglomeration and reduction.
* `FindOrdering`: the ordering that Neighbor-Net computes.
* `lsResidual`, `IsLeastSquaresFit`, `IsNeighborNetRun`, `IsNeighborNetOutput`: the split weights, "optimal least
  squares estimates with a non-negativity constraint", a run of the method and its output.
* `isClusterSet_singletons`, `clusterSet_singletons`, `card_singletons`: the singletons, a collection of clusters with
  one cluster for each taxon.
* `FindOrdering.isOrdering`, `FindOrdering.exists`, `isCircular_of_isNeighborNetOutput`: the procedure returns an
  ordering of the taxa, and "The end-product of the Neighbor-Net process is a circular collection of splits".

The consistency of Neighbor-Net on circular distances, which the source states and refers to a technical report for its
proof, is in `Nanuq/External/BryantMoultonSpillner2007/Consistency.lean`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.BryantMoulton2004

open External.BandeltDress1992 (Split splitDist)

variable {X : Type*} [DecidableEq X]

/-! ### Orderings and circular collections of splits -/

section Orderings

/-- An ordering `x₁, …, xₙ` of the finite set `Y`: a list of its elements, each once. -/
def IsOrdering (Y : Finset X) (Θ : List X) : Prop := Θ.Nodup ∧ ∀ x, x ∈ Θ ↔ x ∈ Y

/-- `a` and `b` are neighbours in the list `l`: one follows the other in it. -/
def Adjacent (l : List X) (a b : X) : Prop := [a, b] <:+: l ∨ [b, a] <:+: l

section Circular

variable [Fintype X]

/-- The split `S` has the form `{x_i, x_{i+1}, …, x_j} | X - {x_i, …, x_j}` for the ordering `Θ = x₁, …, xₙ`: one of its
sides is the set of a nonempty run of consecutive taxa of `Θ`. The source takes `j < n`, which chooses the side not
holding `x_n`; the complement of a run holding `x_n` is a run without it. -/
def IsCompatibleSplit (Θ : List X) (S : Split X) : Prop :=
  ∃ l : List X, l <:+: Θ ∧ l ≠ [] ∧ l.toFinset ∈ S.val

/-- A circular collection of splits: "a collection of splits of `X` is circular if there is an ordering
`x₁, x₂, …, xₙ` of the taxa such that every split is of the form `{x_i, x_{i+1}, …, x_j} | X - {x_i, …, x_j}`". -/
def IsCircular (𝒮 : Set (Split X)) : Prop :=
  ∃ Θ : List X, IsOrdering univ Θ ∧ ∀ S ∈ 𝒮, IsCompatibleSplit Θ S

end Circular

end Orderings

/-! ### Clusters -/

/-- The nodes of the clusters `𝒞`. -/
def clusterSet (𝒞 : Finset (List X)) : Finset X := 𝒞.biUnion List.toFinset

/-- A collection of mutually disjoint ordered clusters (Bryant, Moulton, Spillner 2007, Section 3): each cluster is a
nonempty set `C` with an ordering `Θ_C = c₁, …, c_k`, a nonempty list without repetition, and two clusters share no
node. -/
def IsClusterSet (𝒞 : Finset (List X)) : Prop :=
  (∀ C ∈ 𝒞, C ≠ [] ∧ C.Nodup) ∧ ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ≠ D → ∀ x ∈ C, x ∉ D

/-- An ordering `Θ = y₁, …, yₙ` compatible with the clusters `𝒞` (Bryant, Moulton, Spillner 2007, Section 3): "for every
cluster `C ∈ 𝒞` there must exist `i, j ∈ {1, …, n}`, `i ≤ j`, with the property that `Θ_C = y_i, …, y_j` or
`Θ_C = y_j, …, y_i`". -/
def IsCompatibleWithClusters (𝒞 : Finset (List X)) (Θ : List X) : Prop :=
  ∀ C ∈ 𝒞, C <:+: Θ ∨ C.reverse <:+: Θ

/-! ### Selection -/

/-- **(1) of Bryant, Moulton 2004**: "The distance `d(C_i, C_j)` between two clusters is the average of the distances
between elements in each cluster", and `0` between a cluster and itself (Bryant, Moulton, Spillner 2007, before their
(3)). -/
def clusterDist (d : X → X → ℝ) (A B : Finset X) : ℝ :=
  if A = B then 0 else (∑ a ∈ A, ∑ b ∈ B, d a b) / ((A.card : ℝ) * B.card)

/-- **(2) of Bryant, Moulton 2004**, (3) of Bryant, Moulton, Spillner 2007, the selection criterion of two clusters,
"the standard NJ formula"
`Q(C_i, C_j) = (m - 2) d(C_i, C_j) - ∑_{k ≠ i} d(C_i, C_k) - ∑_{k ≠ j} d(C_j, C_k)`, with `m` the number of clusters. -/
def qCriterion (𝒞 : Finset (List X)) (d : X → X → ℝ) (C₁ C₂ : List X) : ℝ :=
  ((𝒞.card : ℝ) - 2) * clusterDist d C₁.toFinset C₂.toFinset
    - ∑ C ∈ 𝒞.erase C₁, clusterDist d C₁.toFinset C.toFinset
    - ∑ C ∈ 𝒞.erase C₂, clusterDist d C₂.toFinset C.toFinset

/-- **(3) of Bryant, Moulton 2004**, (4) of Bryant, Moulton, Spillner 2007, the selection criterion of the nodes `x₁ ∈ C₁`, `x₂ ∈ C₂` of the two selected clusters: "If these
clusters were separated into individual nodes we would end up with `m̂ = m + |C_i*| + |C_j*| - 2` clusters in total",
and `Q̂(x₁, x₂) = (m̂ - 2) d(x₁, x₂) - ∑_{k ≠ i} d(x₁, C_k) - ∑_{k ≠ j} d(x₂, C_k)` over these clusters. The sum for a
node `x` is `R(x)` of (4) of Bryant, Moulton, Spillner 2007: over the other clusters, and over the other nodes of
`C₁ ∪ C₂`. -/
def qHat (𝒞 : Finset (List X)) (d : X → X → ℝ) (C₁ C₂ : List X) (x₁ x₂ : X) : ℝ :=
  let R : X → ℝ := fun x => ∑ C ∈ (𝒞.erase C₁).erase C₂, clusterDist d {x} C.toFinset +
    ∑ y ∈ (C₁.toFinset ∪ C₂.toFinset).erase x, d x y
  ((𝒞.card : ℝ) + C₁.length + C₂.length - 4) * d x₁ x₂ - R x₁ - R x₂

/-- The cluster `C'` that replaces the selected clusters `C₁` and `C₂` and its ordering (Bryant, Moulton, Spillner
2007, Section 3): "We then choose an ordering `Θ_{C'}` in which `x₁` and `x₂` are neighbors and for which every two
elements that were neighbors in `C₁` or `C₂` remain neighbors." The source's wording: "we do not combine and replace
them immediately. Instead we wait until a node has been paired up a second time." -/
def IsMergedCluster (C₁ C₂ : List X) (x₁ x₂ : X) (C' : List X) : Prop :=
  C'.Nodup ∧ (∀ x, x ∈ C' ↔ x ∈ C₁ ∨ x ∈ C₂) ∧ Adjacent C' x₁ x₂ ∧
    (∀ a b, Adjacent C₁ a b → Adjacent C' a b) ∧ ∀ a b, Adjacent C₂ a b → Adjacent C' a b

/-! ### Reduction -/

/-- The coefficients of the reduction formulas: "`a, b, c` are non-negative real numbers with `a + b + c = 1`", which
Bryant, Moulton, Spillner 2007 (Section 3) take positive and call `α, β, γ`, as here. "By default we use
`a = b = c = 1/3`" (`ReductionCoeffs.third`). Positivity is needed for consistency: with `(α, β, γ) = (1, 0, 0)`, on
five taxa in the circular order `0, 1, 2, 3, 4` with the weight `1` on the splits `{0, 1} | {2, 3, 4}` and
`{1, 2} | {0, 3, 4}`, a resolution of the ties returns the ordering `1, 4, 3, 2, 0`, with which `{1, 2} | {0, 3, 4}`
is not compatible. -/
structure ReductionCoeffs where
  /-- `α`, the source's `a`. -/
  α : ℝ
  /-- `β`, the source's `b`. -/
  β : ℝ
  /-- `γ`, the source's `c`. -/
  γ : ℝ
  α_pos : 0 < α
  β_pos : 0 < β
  γ_pos : 0 < γ
  sum_eq_one : α + β + γ = 1

/-- The default coefficients, `α = β = γ = 1/3`. -/
def ReductionCoeffs.third : ReductionCoeffs where
  α := 1 / 3
  β := 1 / 3
  γ := 1 / 3
  α_pos := by norm_num
  β_pos := by norm_num
  γ_pos := by norm_num
  sum_eq_one := by norm_num

/-- **The reduction formulas**: "Suppose that node `y` has two neighbors, `x` and `z`. In the Neighbor-Net
agglomeration step, we replace `x, y, z` with two new nodes `u, v`", with the distances of (1) of Bryant, Moulton,
Spillner 2007, `d'(u, a) = (α + β) d(x, a) + γ d(y, a)`, `d'(v, a) = α d(y, a) + (β + γ) d(z, a)`,
`d'(u, v) = α d(x, y) + β d(x, z) + γ d(y, z)`, and `d'(a, b) = d(a, b)` for the other nodes. The new nodes `u` and `v`
are named `x` and `z`. -/
def reduceDist (c : ReductionCoeffs) (d : X → X → ℝ) (x y z : X) (a b : X) : ℝ :=
  let du : X → ℝ := fun w => (c.α + c.β) * d x w + c.γ * d y w
  let dv : X → ℝ := fun w => c.α * d y w + (c.β + c.γ) * d z w
  let duv : ℝ := c.α * d x y + c.β * d x z + c.γ * d y z
  if a = x then (if b = x then 0 else if b = z then duv else du b)
  else if a = z then (if b = x then duv else if b = z then 0 else dv b)
  else if b = x then du a
  else if b = z then dv a
  else d a b

/-- **Expanding a reduction**, (2) of Bryant, Moulton, Spillner 2007: the ordering `Θ'` of the reduced nodes, in
which the new nodes `u = x` and `v = z` are neighbours, gives the ordering `Θ` with `x, y, z` in their place, in the
order of `u, v`. -/
def IsExpansion (x y z : X) (Θ' Θ : List X) : Prop :=
  ∃ L R : List X, (Θ' = L ++ x :: z :: R ∧ Θ = L ++ x :: y :: z :: R) ∨
    (Θ' = L ++ z :: x :: R ∧ Θ = L ++ z :: y :: x :: R)

/-! ### The ordering -/

/-- **The ordering computed by Neighbor-Net**, the procedure FINDORDERING of Bryant, Moulton, Spillner 2007 (Figure 2):
`FindOrdering c 𝒞 d Θ` holds when `Θ` is an ordering that the procedure, with the reduction coefficients `c`, returns on
the clusters `𝒞` and the distance `d` for some resolution of its choices. "The procedure FINDORDERING calls itself
recursively":

* `base`: "if `n ≤ 3` return an ordering `Θ` of `Y` that is compatible with `𝒞`", `Y` the nodes of the clusters;
* `reduction`: "else if there exists `C ∈ 𝒞` with `k = |C| ≥ 3`", select `x = c₁, y = c₂, z = c₃` from `C`, replace
  `C` by the cluster `u, v, c₄, …, c_k`, the distance by the reduced one, and expand the ordering returned;
* `selection`: "else" select two clusters minimizing (3) of Bryant, Moulton, Spillner 2007 ((2) of Bryant, Moulton
  2004), nodes `x₁ ∈ C₁`, `x₂ ∈ C₂` minimizing (4) of Bryant, Moulton, Spillner 2007 ((3) of Bryant, Moulton 2004),
  and replace `C₁`, `C₂` by the merged cluster, the distance unchanged.

In the source's words: "At each iteration, a pair of nodes is selected and replaced by a new composite node. [...] When
we select a pair of nodes we do not combine and replace them immediately. Instead we wait until a node has been paired
up a second time. We replace the three linked nodes with two linked nodes and reduce the distance matrix. [...]
Reversing the amalgamation process gives the splits in the Neighbor-Net". -/
inductive FindOrdering (c : ReductionCoeffs) : Finset (List X) → (X → X → ℝ) → List X → Prop
  | base {𝒞 : Finset (List X)} {d : X → X → ℝ} {Θ : List X} :
      (clusterSet 𝒞).card ≤ 3 → IsOrdering (clusterSet 𝒞) Θ → IsCompatibleWithClusters 𝒞 Θ →
      FindOrdering c 𝒞 d Θ
  | reduction {𝒞 : Finset (List X)} {d : X → X → ℝ} {Θ Θ' : List X} {x y z : X} {rest : List X} :
      3 < (clusterSet 𝒞).card → x :: y :: z :: rest ∈ 𝒞 →
      FindOrdering c (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))) (reduceDist c d x y z) Θ' →
      IsExpansion x y z Θ' Θ → FindOrdering c 𝒞 d Θ
  | selection {𝒞 : Finset (List X)} {d : X → X → ℝ} {Θ : List X} {C₁ C₂ C' : List X} {x₁ x₂ : X} :
      3 < (clusterSet 𝒞).card → (∀ C ∈ 𝒞, C.length ≤ 2) → C₁ ∈ 𝒞 → C₂ ∈ 𝒞 → C₁ ≠ C₂ →
      (∀ D₁ ∈ 𝒞, ∀ D₂ ∈ 𝒞, D₁ ≠ D₂ → qCriterion 𝒞 d C₁ C₂ ≤ qCriterion 𝒞 d D₁ D₂) →
      x₁ ∈ C₁ → x₂ ∈ C₂ → (∀ y₁ ∈ C₁, ∀ y₂ ∈ C₂, qHat 𝒞 d C₁ C₂ x₁ x₂ ≤ qHat 𝒞 d C₁ C₂ y₁ y₂) →
      IsMergedCluster C₁ C₂ x₁ x₂ C' → FindOrdering c (insert C' ((𝒞.erase C₁).erase C₂)) d Θ →
      FindOrdering c 𝒞 d Θ

/-! ### The steps of FINDORDERING -/

section Steps

omit [DecidableEq X] in
/-- Neighbours in a run of a list are neighbours in the list. -/
theorem adjacent_of_infix {l₁ l₂ : List X} (h : l₁ <:+: l₂) {a b : X} (hab : Adjacent l₁ a b) :
    Adjacent l₂ a b :=
  hab.imp (fun h' => h'.trans h) (fun h' => h'.trans h)

omit [DecidableEq X] in
/-- Neighbours in a list are neighbours in its reverse. -/
theorem adjacent_reverse {l : List X} {a b : X} (hab : Adjacent l a b) : Adjacent l.reverse a b := by
  rcases hab with h | h
  · exact Or.inr (by simpa using List.reverse_infix.2 h)
  · exact Or.inl (by simpa using List.reverse_infix.2 h)

omit [DecidableEq X] in
/-- Neighbours in a cluster are neighbours in an ordering in which the cluster is a run, read in one direction or the
other. -/
theorem adjacent_of_infix_or_reverse {l Θ : List X} (h : l <:+: Θ ∨ l.reverse <:+: Θ) {a b : X}
    (hab : Adjacent l a b) : Adjacent Θ a b := by
  rcases h with h | h
  · exact adjacent_of_infix h hab
  · exact adjacent_of_infix h (adjacent_reverse hab)

omit [DecidableEq X] in
/-- In a list without repetition, `b` does not both follow `a` and precede it. -/
private theorem not_infix_pair_swap {l : List X} (hl : l.Nodup) {a b : X} (h₁ : [a, b] <:+: l)
    (h₂ : [b, a] <:+: l) : False := by
  induction l with
  | nil => simp at h₁
  | cons c l ih =>
    rw [List.nodup_cons] at hl
    rw [List.infix_cons_iff] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · simp only [List.cons_prefix_cons] at h₁ h₂
      obtain ⟨rfl, h₁⟩ := h₁
      obtain ⟨rfl, -⟩ := h₂
      exact hl.1 (h₁.subset (by simp))
    · simp only [List.cons_prefix_cons] at h₁
      obtain ⟨rfl, -⟩ := h₁
      exact hl.1 (h₂.subset (by simp))
    · simp only [List.cons_prefix_cons] at h₂
      obtain ⟨rfl, -⟩ := h₂
      exact hl.1 (h₁.subset (by simp))
    · exact ih hl.2 h₁ h₂

/-- Putting `y` right after `a`: expanding a reduction, as a substitution in the ordering. -/
private def insAfter (a y : X) (w : X) : List X := if w = a then [a, y] else [w]

/-- Putting `y` right after `a` leaves a list without `a` unchanged. -/
private theorem flatMap_insAfter_of_not_mem {a y : X} {l : List X} (h : a ∉ l) :
    l.flatMap (insAfter a y) = l := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [insAfter, Ne.symm h.1, ih h.2]

/-- Putting `y` right after `a` in a list without repetition `L, a, R` gives `L, a, y, R`. -/
private theorem flatMap_insAfter_expand {a y : X} {L R : List X} (h : (L ++ a :: R).Nodup) :
    (L ++ a :: R).flatMap (insAfter a y) = L ++ a :: y :: R := by
  have h' := List.nodup_middle.1 h
  rw [List.nodup_cons, List.mem_append, not_or] at h'
  simp [List.flatMap_append, flatMap_insAfter_of_not_mem h'.1.1, flatMap_insAfter_of_not_mem h'.1.2, insAfter]

/-- A run of an ordering without `a` stays a run when `y` is put right after `a`. -/
private theorem infix_expand {L R D : List X} {a y : X} (hnd : (L ++ a :: R).Nodup) (ha : a ∉ D)
    (h : D <:+: L ++ a :: R) : D <:+: L ++ a :: y :: R := by
  have := h.flatMap (insAfter a y)
  rwa [flatMap_insAfter_of_not_mem ha, flatMap_insAfter_expand hnd] at this

/-- Putting a new node `y` right after `a` in an ordering of `Y - {y}` gives an ordering of `Y`. -/
private theorem isOrdering_expand {Y : Finset X} {L R : List X} {a y : X} (h : IsOrdering (Y.erase y) (L ++ a :: R))
    (hy : y ∈ Y) : IsOrdering Y (L ++ a :: y :: R) := by
  obtain ⟨hnd, hmem⟩ := h
  have hy' : y ∉ L ++ a :: R := fun h => by simpa using (hmem y).1 h
  refine ⟨?_, fun w => ?_⟩
  · have : L ++ a :: y :: R = (L ++ [a]) ++ y :: R := by simp
    rw [this, List.nodup_middle, List.nodup_cons]
    exact ⟨by simpa using hy', by simpa using hnd⟩
  · by_cases hw : w = y
    · subst hw; simpa using hy
    · have := hmem w
      simp only [List.mem_append, List.mem_cons, Finset.mem_erase] at this ⊢
      tauto

/-- The nodes of the clusters. -/
theorem mem_clusterSet {𝒞 : Finset (List X)} {w : X} : w ∈ clusterSet 𝒞 ↔ ∃ C ∈ 𝒞, w ∈ C := by
  simp [clusterSet]

/-- Replacing the clusters of `𝒞` outside `𝒟` by one cluster `C'` of their nodes gives a collection of clusters. -/
private theorem isClusterSet_insert {𝒞 𝒟 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) (h𝒟 : 𝒟 ⊆ 𝒞)
    {C' : List X} (hne : C' ≠ []) (hnd : C'.Nodup) (hC' : ∀ w ∈ C', ∃ C ∈ 𝒞, C ∉ 𝒟 ∧ w ∈ C) :
    IsClusterSet (insert C' 𝒟) := by
  refine ⟨fun C hC => ?_, fun C hC D hD hCD w hw => ?_⟩
  · rcases Finset.mem_insert.1 hC with hC | hC
    · rw [hC]
      exact ⟨hne, hnd⟩
    · exact h𝒞.1 C (h𝒟 hC)
  · rcases Finset.mem_insert.1 hC with hC | hC <;> rcases Finset.mem_insert.1 hD with hD | hD
    · exact absurd (hC.trans hD.symm) hCD
    · rw [hC] at hw
      obtain ⟨E, hE, hE𝒟, hwE⟩ := hC' w hw
      exact h𝒞.2 E hE D (h𝒟 hD) (fun h => hE𝒟 (h ▸ hD)) w hwE
    · rw [hD]
      intro hwD
      obtain ⟨E, hE, hE𝒟, hwE⟩ := hC' w hwD
      exact h𝒞.2 C (h𝒟 hC) E hE (fun h => hE𝒟 (h ▸ hC)) w hw hwE
    · exact h𝒞.2 C (h𝒟 hC) D (h𝒟 hD) hCD w hw

/-- The clusters after a reduction form a collection of clusters. -/
theorem isClusterSet_reduce {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {x y z : X} {rest : List X}
    (hC : x :: y :: z :: rest ∈ 𝒞) : IsClusterSet (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))) := by
  refine isClusterSet_insert h𝒞 (Finset.erase_subset _ _) (List.cons_ne_nil _ _)
    ((h𝒞.1 _ hC).2.sublist (by simp)) fun w hw => ⟨_, hC, Finset.notMem_erase _ _, ?_⟩
  simp only [List.mem_cons] at hw ⊢
  tauto

/-- The nodes after a reduction: all but `y`. -/
theorem clusterSet_reduce {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {x y z : X} {rest : List X}
    (hC : x :: y :: z :: rest ∈ 𝒞) :
    clusterSet (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))) = (clusterSet 𝒞).erase y := by
  have hnd := (h𝒞.1 _ hC).2
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  ext w
  simp only [Finset.mem_erase, mem_clusterSet, Finset.mem_insert]
  constructor
  · rintro ⟨D, rfl | ⟨hDC, hD⟩, hwD⟩
    · refine ⟨?_, _, hC, ?_⟩
      · rintro rfl
        simp only [List.mem_cons] at hwD
        tauto
      · simp only [List.mem_cons] at hwD ⊢
        tauto
    · refine ⟨?_, D, hD, hwD⟩
      rintro rfl
      exact h𝒞.2 _ hC D hD (Ne.symm hDC) w (by simp) hwD
  · rintro ⟨hwy, D, hD, hwD⟩
    by_cases hDC : D = x :: y :: z :: rest
    · subst hDC
      refine ⟨_, Or.inl rfl, ?_⟩
      simp only [List.mem_cons] at hwD ⊢
      tauto
    · exact ⟨D, Or.inr ⟨hDC, hD⟩, hwD⟩

/-- **The step of a reduction**: expanding the reduction of the cluster `x, y, z, c₄, …` of `𝒞` to `x, z, c₄, …` in an
ordering of the reduced clusters compatible with them gives an ordering of the nodes compatible with `𝒞`. The nodes
`x` and `z` are neighbours in the ordering of the reduced clusters, as they begin the cluster `x, z, c₄, …`, and `y` is
put back between them; the other clusters hold none of `x, y, z`. -/
private theorem reduction_step {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {x y z : X} {rest : List X}
    (hC : x :: y :: z :: rest ∈ 𝒞) {Θ' Θ : List X}
    (hΘ' : IsOrdering (clusterSet (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest)))) Θ' ∧
      IsCompatibleWithClusters (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))) Θ')
    (hexp : IsExpansion x y z Θ' Θ) :
    IsOrdering (clusterSet 𝒞) Θ ∧ IsCompatibleWithClusters 𝒞 Θ := by
  have hnd := (h𝒞.1 _ hC).2
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hxy, hxz, hxr⟩, ⟨hyz, hyr⟩, hzr, -⟩ := hnd
  have hy : y ∈ clusterSet 𝒞 := mem_clusterSet.2 ⟨_, hC, by simp⟩
  rw [clusterSet_reduce h𝒞 hC] at hΘ'
  obtain ⟨hord, hcomp⟩ := hΘ'
  -- the clusters other than `x, y, z, c₄, …` hold neither `x` nor `z`
  have hother : ∀ D ∈ 𝒞, D ≠ x :: y :: z :: rest → x ∉ D ∧ z ∉ D := fun D hD hDC =>
    ⟨h𝒞.2 _ hC D hD (Ne.symm hDC) x (by simp), h𝒞.2 _ hC D hD (Ne.symm hDC) z (by simp)⟩
  have hred := hcomp _ (Finset.mem_insert_self _ _)
  have hizx : [z, x] <:+: (x :: z :: rest).reverse := by
    simpa using (List.suffix_append rest.reverse [z, x]).isInfix
  have hixz : [x, z] <:+: x :: z :: rest := (List.prefix_append [x, z] rest).isInfix
  obtain ⟨L, R, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hexp
  · -- `Θ' = L, x, z, R` and `Θ = L, x, y, z, R`
    refine ⟨isOrdering_expand hord hy, fun D hD => ?_⟩
    by_cases hDC : D = x :: y :: z :: rest
    · subst hDC
      rcases hred with h | h
      · left
        have := h.flatMap (insAfter x y)
        rw [flatMap_insAfter_expand hord.1, List.flatMap_cons,
          flatMap_insAfter_of_not_mem (show x ∉ z :: rest by simp [hxz, hxr])] at this
        simpa [insAfter] using this
      · exact (not_infix_pair_swap hord.1 ⟨L, R, by simp⟩ (hizx.trans h)).elim
    · have hD' := hcomp D (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hDC, hD⟩))
      have hx := (hother D hD hDC).1
      exact hD'.imp (infix_expand hord.1 hx) (infix_expand hord.1 (by simpa using hx))
  · -- `Θ' = L, z, x, R` and `Θ = L, z, y, x, R`
    refine ⟨isOrdering_expand hord hy, fun D hD => ?_⟩
    by_cases hDC : D = x :: y :: z :: rest
    · subst hDC
      rcases hred with h | h
      · exact (not_infix_pair_swap hord.1 (hixz.trans h) ⟨L, R, by simp⟩).elim
      · right
        have h' : rest.reverse ++ [z, x] <:+: L ++ z :: x :: R := by simpa using h
        have := h'.flatMap (insAfter z y)
        rw [flatMap_insAfter_expand hord.1, List.flatMap_append,
          flatMap_insAfter_of_not_mem (show z ∉ rest.reverse by simpa using hzr)] at this
        simpa [insAfter, hxz] using this
    · have hD' := hcomp D (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hDC, hD⟩))
      have hz := (hother D hD hDC).2
      exact hD'.imp (infix_expand hord.1 hz) (infix_expand hord.1 (by simpa using hz))

/-- The clusters after a selection form a collection of clusters. -/
theorem isClusterSet_select {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {C₁ C₂ C' : List X} {x₁ x₂ : X}
    (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hx₁ : x₁ ∈ C₁) (hM : IsMergedCluster C₁ C₂ x₁ x₂ C') :
    IsClusterSet (insert C' ((𝒞.erase C₁).erase C₂)) := by
  refine isClusterSet_insert h𝒞 ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    (List.ne_nil_of_mem ((hM.2.1 x₁).2 (Or.inl hx₁))) hM.1 fun w hw => ?_
  rcases (hM.2.1 w).1 hw with h | h
  · exact ⟨C₁, h₁, by simp, h⟩
  · exact ⟨C₂, h₂, by simp, h⟩

/-- A selection keeps the nodes. -/
theorem clusterSet_select {𝒞 : Finset (List X)} {C₁ C₂ C' : List X} {x₁ x₂ : X}
    (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hM : IsMergedCluster C₁ C₂ x₁ x₂ C') :
    clusterSet (insert C' ((𝒞.erase C₁).erase C₂)) = clusterSet 𝒞 := by
  ext w
  simp only [mem_clusterSet, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨D, rfl | ⟨-, -, hD⟩, hw⟩
    · rcases (hM.2.1 w).1 hw with h | h
      · exact ⟨C₁, h₁, h⟩
      · exact ⟨C₂, h₂, h⟩
    · exact ⟨D, hD, hw⟩
  · rintro ⟨D, hD, hw⟩
    by_cases hD₁ : D = C₁
    · exact ⟨C', Or.inl rfl, (hM.2.1 w).2 (Or.inl (hD₁ ▸ hw))⟩
    by_cases hD₂ : D = C₂
    · exact ⟨C', Or.inl rfl, (hM.2.1 w).2 (Or.inr (hD₂ ▸ hw))⟩
    exact ⟨D, Or.inr ⟨hD₂, hD₁, hD⟩, hw⟩

omit [DecidableEq X] in
/-- A cluster of at most two nodes whose neighbours are neighbours in an ordering is a run of it, in one direction or
the other. -/
private theorem infix_of_length_le_two {D Θ : List X} (hlen : D.length ≤ 2) (hmem : ∀ w ∈ D, w ∈ Θ)
    (hadj : ∀ a b, Adjacent D a b → Adjacent Θ a b) : D <:+: Θ ∨ D.reverse <:+: Θ := by
  match D, hlen with
  | [], _ => exact Or.inl List.nil_infix
  | [p], _ => exact Or.inl ((List.singleton_infix_iff _ _).2 (hmem p (by simp)))
  | [p, q], _ =>
    rcases hadj p q (Or.inl (List.infix_refl _)) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)

/-- **The step of a selection**: an ordering of the clusters after a selection, compatible with them, is an ordering
of the same nodes compatible with `𝒞`. The merged cluster keeps the neighbours of the clusters `C₁` and `C₂` it
replaces, which have at most two nodes. -/
private theorem selection_step {𝒞 : Finset (List X)} {C₁ C₂ C' : List X} {x₁ x₂ : X}
    (hle : ∀ C ∈ 𝒞, C.length ≤ 2) (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hM : IsMergedCluster C₁ C₂ x₁ x₂ C') {Θ : List X}
    (hΘ : IsOrdering (clusterSet (insert C' ((𝒞.erase C₁).erase C₂))) Θ ∧
      IsCompatibleWithClusters (insert C' ((𝒞.erase C₁).erase C₂)) Θ) :
    IsOrdering (clusterSet 𝒞) Θ ∧ IsCompatibleWithClusters 𝒞 Θ := by
  rw [clusterSet_select h₁ h₂ hM] at hΘ
  obtain ⟨hord, hcomp⟩ := hΘ
  have hC' := hcomp C' (Finset.mem_insert_self _ _)
  refine ⟨hord, fun D hD => ?_⟩
  by_cases hD₁ : D = C₁
  · subst hD₁
    exact infix_of_length_le_two (hle D hD) (fun w hw => (hord.2 w).2 (mem_clusterSet.2 ⟨D, hD, hw⟩))
      fun a b hab => adjacent_of_infix_or_reverse hC' (hM.2.2.2.1 a b hab)
  by_cases hD₂ : D = C₂
  · subst hD₂
    exact infix_of_length_le_two (hle D hD) (fun w hw => (hord.2 w).2 (mem_clusterSet.2 ⟨D, hD, hw⟩))
      fun a b hab => adjacent_of_infix_or_reverse hC' (hM.2.2.2.2 a b hab)
  exact hcomp D (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hD₂, Finset.mem_erase.2 ⟨hD₁, hD⟩⟩))

end Steps

/-- **FINDORDERING returns an ordering of the nodes compatible with the clusters**, by induction on the recursion, as
the source says of its output ("as can be proved using mathematical induction"); Bryant, Moulton, Spillner 2007 check
the reduction step in the proof of Proposition 4.4 ("it is straight-forward to check that `𝒞` is compatible with
`Θ`") and the selection step at the end of the proof of Theorem 4.2 ("Since `Θ` will order `C'` according to `Θ_{C'}`
(or its reverse), we have that `Θ` is compatible with `C₁` and `C₂`"). A reduction puts `y` back
between `x` and `z`, which are neighbours in the ordering of the reduced clusters since they begin the cluster
`x, z, c₄, …`; a merged cluster keeps the neighbours of the two clusters it replaces, which have at most two nodes. -/
theorem FindOrdering.isOrdering {c : ReductionCoeffs} {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞)
    {d : X → X → ℝ} {Θ : List X} (h : FindOrdering c 𝒞 d Θ) :
    IsOrdering (clusterSet 𝒞) Θ ∧ IsCompatibleWithClusters 𝒞 Θ := by
  induction h with
  | base _ hord hcomp => exact ⟨hord, hcomp⟩
  | reduction _ hC _ hexp ih => exact reduction_step h𝒞 hC (ih (isClusterSet_reduce h𝒞 hC)) hexp
  | selection _ hle h₁ h₂ _ _ hx₁ _ _ hM _ ih =>
    exact selection_step hle h₁ h₂ hM (ih (isClusterSet_select h𝒞 h₁ h₂ hx₁ hM))

/-- The concatenation of the clusters is an ordering of their nodes compatible with them. -/
theorem isOrdering_flatten {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) :
    IsOrdering (clusterSet 𝒞) 𝒞.toList.flatten ∧ IsCompatibleWithClusters 𝒞 𝒞.toList.flatten := by
  refine ⟨⟨?_, fun w => ?_⟩, fun C hC => Or.inl (List.infix_of_mem_flatten (Finset.mem_toList.2 hC))⟩
  · rw [List.nodup_flatten]
    refine ⟨fun C hC => (h𝒞.1 C (Finset.mem_toList.1 hC)).2,
      (Finset.nodup_toList 𝒞).pairwise_of_forall_ne fun C hC D hD hCD w hwC hwD => ?_⟩
    exact h𝒞.2 C (Finset.mem_toList.1 hC) D (Finset.mem_toList.1 hD) hCD w hwC hwD
  · simp [mem_clusterSet, List.mem_flatten]

omit [DecidableEq X] in
/-- A cluster of at most two nodes, read in one direction or the other, ends with any of its nodes. -/
private theorem exists_append_singleton {C : List X} (hl : C.length ≤ 2) {x : X} (hx : x ∈ C) :
    ∃ A₀, A₀ ++ [x] = C ∨ A₀ ++ [x] = C.reverse := by
  match C, hl with
  | [p], _ =>
    simp only [List.mem_singleton] at hx
    exact ⟨[], Or.inl (by simp [hx])⟩
  | [p, q], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨[q], Or.inr rfl⟩
    · exact ⟨[p], Or.inl rfl⟩

omit [DecidableEq X] in
/-- A cluster read in one direction or the other has the same nodes, and keeps its neighbours. -/
theorem orient {C A : List X} (h : A = C ∨ A = C.reverse) :
    (A.Nodup ↔ C.Nodup) ∧ (∀ w, w ∈ A ↔ w ∈ C) ∧ ∀ a b, Adjacent C a b → Adjacent A a b := by
  rcases h with rfl | rfl
  · exact ⟨Iff.rfl, fun _ => Iff.rfl, fun _ _ h => h⟩
  · exact ⟨List.nodup_reverse, fun _ => List.mem_reverse, fun _ _ h => adjacent_reverse h⟩

omit [DecidableEq X] in
/-- **The merged cluster exists** when the selected clusters have at most two nodes: the cluster `C₁` read so as to end
with `x₁`, followed by `C₂` read so as to begin with `x₂`. -/
private theorem exists_isMergedCluster {C₁ C₂ : List X} (hl₁ : C₁.length ≤ 2) (hl₂ : C₂.length ≤ 2)
    (hn₁ : C₁.Nodup) (hn₂ : C₂.Nodup) (hdisj : ∀ w ∈ C₁, w ∉ C₂) {x₁ x₂ : X} (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂) :
    ∃ C', IsMergedCluster C₁ C₂ x₁ x₂ C' := by
  obtain ⟨A₀, hA⟩ := exists_append_singleton hl₁ hx₁
  obtain ⟨B₀, hB⟩ := exists_append_singleton hl₂ hx₂
  -- `x₂ :: B₀.reverse` is `C₂` read in one direction or the other
  have hB' : x₂ :: B₀.reverse = C₂ ∨ x₂ :: B₀.reverse = C₂.reverse := by
    rcases hB with h | h
    · exact Or.inr (by simpa using congrArg List.reverse h)
    · exact Or.inl (by simpa using congrArg List.reverse h)
  obtain ⟨hAn, hAm, hAa⟩ := orient hA
  obtain ⟨hBn, hBm, hBa⟩ := orient hB'
  refine ⟨(A₀ ++ [x₁]) ++ (x₂ :: B₀.reverse), ?_, fun w => ?_, Or.inl ⟨A₀, B₀.reverse, by simp⟩,
    fun a b hab => adjacent_of_infix (List.prefix_append _ _).isInfix (hAa a b hab),
    fun a b hab => adjacent_of_infix (List.suffix_append _ _).isInfix (hBa a b hab)⟩
  · exact List.nodup_append.2 ⟨hAn.2 hn₁, hBn.2 hn₂, fun a ha b hb hab =>
      hdisj a ((hAm a).1 ha) (hab ▸ (hBm b).1 hb)⟩
  · rw [List.mem_append, hAm, hBm]

/-- **FINDORDERING terminates**: on every collection of clusters and every distance, some ordering is returned. A
reduction removes a node and a selection removes a cluster; the ordering of a reduced problem has the new nodes as
neighbours (`FindOrdering.isOrdering`), so it can be expanded. By strong induction on the number of nodes plus the
number of clusters: on at most three nodes, the concatenation of the clusters is an ordering compatible with them; on
more, a cluster of three nodes or more is reduced, and otherwise there are two clusters at least, the criteria (2) and
(3) of Bryant, Moulton 2004 have minimizers over the finitely many pairs, and the merged cluster joins the selected
clusters, of at most two nodes each, at the selected nodes. -/
theorem FindOrdering.exists (c : ReductionCoeffs) {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) (d : X → X → ℝ) :
    ∃ Θ, FindOrdering c 𝒞 d Θ := by
  suffices H : ∀ n, ∀ 𝒞 : Finset (List X), IsClusterSet 𝒞 → (clusterSet 𝒞).card + 𝒞.card = n →
      ∀ d : X → X → ℝ, ∃ Θ, FindOrdering c 𝒞 d Θ from H _ 𝒞 h𝒞 rfl d
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro 𝒞 h𝒞 hn d
  by_cases h3 : (clusterSet 𝒞).card ≤ 3
  · exact ⟨_, .base h3 (isOrdering_flatten h𝒞).1 (isOrdering_flatten h𝒞).2⟩
  rw [not_le] at h3
  by_cases hbig : ∃ C ∈ 𝒞, 3 ≤ C.length
  · -- a reduction
    obtain ⟨C, hC, hlen⟩ := hbig
    obtain ⟨x, y, z, rest, rfl⟩ : ∃ x y z rest, C = x :: y :: z :: rest := by
      match C, hlen with
      | x :: y :: z :: rest, _ => exact ⟨x, y, z, rest, rfl⟩
    have h𝒞' := isClusterSet_reduce h𝒞 hC
    have hy : y ∈ clusterSet 𝒞 := mem_clusterSet.2 ⟨_, hC, by simp⟩
    have hlt : (clusterSet (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest)))).card +
        (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))).card < n := by
      rw [clusterSet_reduce h𝒞 hC, Finset.card_erase_of_mem hy]
      have h1 := Finset.card_insert_le (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))
      rw [Finset.card_erase_of_mem hC] at h1
      have h2 : 0 < 𝒞.card := Finset.card_pos.2 ⟨_, hC⟩
      omega
    obtain ⟨Θ', hΘ'⟩ := ih _ hlt _ h𝒞' rfl (reduceDist c d x y z)
    have hadj : Adjacent Θ' x z := adjacent_of_infix_or_reverse
      ((hΘ'.isOrdering h𝒞').2 _ (Finset.mem_insert_self _ _)) (Or.inl (List.prefix_append [x, z] rest).isInfix)
    rcases hadj with ⟨L, R, hLR⟩ | ⟨L, R, hLR⟩
    · exact ⟨L ++ x :: y :: z :: R, .reduction h3 hC hΘ' ⟨L, R, Or.inl ⟨by simp [← hLR], rfl⟩⟩⟩
    · exact ⟨L ++ z :: y :: x :: R, .reduction h3 hC hΘ' ⟨L, R, Or.inr ⟨by simp [← hLR], rfl⟩⟩⟩
  · -- a selection
    have hle : ∀ C ∈ 𝒞, C.length ≤ 2 := fun C hC => by
      by_contra hc
      exact hbig ⟨C, hC, by omega⟩
    -- two clusters at least, as one cluster has at most two nodes
    have hcard : 1 < 𝒞.card := by
      by_contra hc
      rw [not_lt, Finset.card_le_one] at hc
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (clusterSet 𝒞).card)
      obtain ⟨C, hC, -⟩ := mem_clusterSet.1 hw
      have hsub : clusterSet 𝒞 ⊆ C.toFinset := fun v hv => by
        obtain ⟨D, hD, hvD⟩ := mem_clusterSet.1 hv
        rw [hc D hD C hC] at hvD
        exact List.mem_toFinset.2 hvD
      have := (Finset.card_le_card hsub).trans ((List.toFinset_card_le C).trans (hle C hC))
      omega
    obtain ⟨⟨C₁, C₂⟩, hP, hmin⟩ := Finset.exists_min_image ((𝒞 ×ˢ 𝒞).filter fun p => p.1 ≠ p.2)
      (fun p => qCriterion 𝒞 d p.1 p.2) (by
        obtain ⟨C₁, h₁, C₂, h₂, hne⟩ := Finset.one_lt_card.1 hcard
        exact ⟨(C₁, C₂), by simp [h₁, h₂, hne]⟩)
    simp only [Finset.mem_filter, Finset.mem_product] at hP
    obtain ⟨⟨h₁, h₂⟩, hne⟩ := hP
    obtain ⟨⟨x₁, x₂⟩, hQ, hmin'⟩ := Finset.exists_min_image (C₁.toFinset ×ˢ C₂.toFinset)
      (fun p => qHat 𝒞 d C₁ C₂ p.1 p.2) (by
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil C₁ (h𝒞.1 C₁ h₁).1
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil C₂ (h𝒞.1 C₂ h₂).1
        exact ⟨(a, b), by simp [ha, hb]⟩)
    simp only [Finset.mem_product, List.mem_toFinset] at hQ
    obtain ⟨hx₁, hx₂⟩ := hQ
    obtain ⟨C', hM⟩ := exists_isMergedCluster (hle C₁ h₁) (hle C₂ h₂) (h𝒞.1 C₁ h₁).2 (h𝒞.1 C₂ h₂).2
      (h𝒞.2 C₁ h₁ C₂ h₂ hne) hx₁ hx₂
    have h𝒞' := isClusterSet_select h𝒞 h₁ h₂ hx₁ hM
    have hlt : (clusterSet (insert C' ((𝒞.erase C₁).erase C₂))).card +
        (insert C' ((𝒞.erase C₁).erase C₂)).card < n := by
      rw [clusterSet_select h₁ h₂ hM]
      have h1 := Finset.card_insert_le C' ((𝒞.erase C₁).erase C₂)
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, h₂⟩), Finset.card_erase_of_mem h₁] at h1
      omega
    obtain ⟨Θ, hΘ⟩ := ih _ hlt _ h𝒞' rfl d
    exact ⟨Θ, .selection h3 hle h₁ h₂ hne
      (fun D₁ hD₁ D₂ hD₂ hD => hmin (D₁, D₂) (by simp [hD₁, hD₂, hD])) hx₁ hx₂
      (fun y₁ hy₁ y₂ hy₂ => hmin' (y₁, y₂) (by simp [hy₁, hy₂])) hM hΘ⟩

/-! ### The split weights and the output -/

section Output

variable [Fintype X]

/-- The clusters `{{x} | x ∈ X}` with which Neighbor-Net starts: "We start with one node for each taxon." -/
def singletons : Finset (List X) := univ.image fun x => [x]

/-- The least squares criterion `∑_{x, y} W(x, y) (d(x, y) - d_ω(x, y))²` of the split weights `ω`, with the weights
`W`: `1` for the ordinary least squares, (7) of Bryant, Moulton 2004, and `1/var(d_xy)` for the weighted ones, (8) of
Bryant, Moulton 2004. The sum runs over the ordered pairs; for a symmetric `W`, as the weights of (7) and (8) are, it
counts each pair of taxa twice and changes no minimizer. -/
def lsResidual (W d : X → X → ℝ) (ω : Split X → ℝ) : ℝ :=
  ∑ x, ∑ y, W x y * (d x y - splitDist ω x y) ^ 2

/-- **The split weights** of Neighbor-Net for the ordering `Θ`: "we always compute optimal least squares estimates with
a non-negativity constraint", over the splits of `Θ`. The weights `ω` are nonnegative, vanish off the splits
compatible with `Θ`, and minimize the least squares criterion among such weights. The weights `W` are a parameter of
the method, ordinary or weighted least squares, with no condition here. -/
def IsLeastSquaresFit (W d : X → X → ℝ) (Θ : List X) (ω : Split X → ℝ) : Prop :=
  (∀ S, 0 ≤ ω S) ∧ (∀ S, ω S ≠ 0 → IsCompatibleSplit Θ S) ∧
    ∀ ψ : Split X → ℝ, (∀ S, 0 ≤ ψ S) → (∀ S, ψ S ≠ 0 → IsCompatibleSplit Θ S) →
      lsResidual W d ω ≤ lsResidual W d ψ

/-- **A run of Neighbor-Net** on the distance `d`, with the reduction coefficients `c` and the least squares weights
`W`: an ordering `Θ` that FINDORDERING returns from the singletons, and the weighted splits `ω` fitted to it by least
squares (Bryant, Moulton, Spillner 2007, Figure 2: "`Θ` = FindOrdering(`𝒞`, `d`); `ω` = EstimateSplitWeights(`X`, `d`,
`Θ`); return `ω`"). The ordering and the weighted splits are what the circular network algorithm takes (Huson, Rupp,
Scornavacca 2010, Section 10.4.3). -/
def IsNeighborNetRun (c : ReductionCoeffs) (W d : X → X → ℝ) (Θ : List X) (ω : Split X → ℝ) : Prop :=
  FindOrdering c singletons d Θ ∧ IsLeastSquaresFit W d Θ ω

/-- **The output of Neighbor-Net** on the distance `d`: the weighted splits of a run. -/
def IsNeighborNetOutput (c : ReductionCoeffs) (W d : X → X → ℝ) (ω : Split X → ℝ) : Prop :=
  ∃ Θ, IsNeighborNetRun c W d Θ ω

/-- The singletons form a collection of clusters. -/
theorem isClusterSet_singletons : IsClusterSet (singletons : Finset (List X)) := by
  refine ⟨fun C hC => ?_, fun C hC D hD hCD w hwC hwD => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
    simp
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hD
    simp only [List.mem_singleton] at hwC hwD
    exact hCD (by rw [← hwC, ← hwD])

/-- The nodes of the singletons are the taxa. -/
theorem clusterSet_singletons : clusterSet (singletons : Finset (List X)) = univ := by
  ext w
  simp [mem_clusterSet, singletons]

/-- There is one singleton for each taxon. -/
theorem card_singletons : (singletons : Finset (List X)).card = Fintype.card X := by
  rw [singletons, Finset.card_image_of_injective _ fun a b h => by simpa using h, card_univ]

/-- **The output of Neighbor-Net is circular**: "The end-product of the Neighbor-Net process is a circular collection of
splits, as can be proved using mathematical induction." The ordering is one of the taxa (`FindOrdering.isOrdering`), and
the weights vanish off its splits. -/
theorem isCircular_of_isNeighborNetOutput {c : ReductionCoeffs} {W d : X → X → ℝ} {ω : Split X → ℝ}
    (h : IsNeighborNetOutput c W d ω) : IsCircular {S | ω S ≠ 0} := by
  obtain ⟨Θ, hF, hLS⟩ := h
  exact ⟨Θ, clusterSet_singletons (X := X) ▸ (hF.isOrdering isClusterSet_singletons).1, fun S hS' => hLS.2.1 S hS'⟩

end Output

end External.BryantMoulton2004
