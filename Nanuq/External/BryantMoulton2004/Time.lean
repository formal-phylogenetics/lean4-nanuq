module

public import Nanuq.External.BryantMoulton2004.NeighborNet
public import Cslib.Algorithms.Lean.TimeM

/-!
# Bryant, Moulton 2004: the running time of the ordering

"Neighbor-Net is fast. The basic algorithm takes `O(n³)` time on `n` sequences, the same order of complexity as NJ. The
major computational difficulty comes with edge weighting, which uses a least squares estimation under a non-negativity
constraint. At present we use a combination of iterative techniques and combinatorial algorithms, but there is
potential for substantial improvements in efficiency for this step" (source, Discussion). The basic algorithm is read
here as the agglomeration that computes the ordering, which the next sentence sets against the edge weighting: the
procedure FINDORDERING of Bryant, Moulton, Spillner 2007 (`FindOrdering`). The source states the `O(n³)` without a
proof, and gives no bound for the split weights.

Here FINDORDERING is a program in CSLib's time monad `TimeM ℕ` (`findOrderingM`), whose steps are counted in a unit-cost
model: an arithmetic operation on reals, a comparison, a read or a write of an entry of a table each count one. The
choices that the procedure leaves open are resolved by choice, and a value chosen as a least one is charged as a pass
over the candidates. The program computes an ordering that the procedure returns (`findOrdering_findOrderingM`), and its
count is at most `236 n³` on `n` taxa (`findOrderingM_time_le`). The count is the formalization's own, as the source
gives none: each level of the recursion either reduces a cluster or merges two clusters, so there are at most `2n`
levels, and each level takes `O(n²)` steps, the selection (2) of Bryant, Moulton 2004 being computed for all pairs of
clusters from the row sums `ρ(C)` (`qCriterion_eq_rowSum`), as in neighbor joining.

* `rowSum`, `qCriterion_eq_rowSum`: (2) of Bryant, Moulton 2004 from the row sums `ρ(C)` (not the sums `R(x)` of (4)
  of Bryant, Moulton, Spillner 2007, which enter (3)).
* `clusterPairs`, `selectClusters`, `mergeAt`, `selectionClusters`: the selection, its choices resolved.
* `insertBetween`: expanding a reduction, `y` put back between `x` and `z`.
* `selectionTime`, `findOrderingM`: FINDORDERING, counted.
* `findOrdering_findOrderingM`, `findOrderingM_time_le_of_isClusterSet`: the program computes an ordering of
  FINDORDERING, in at most `2n` levels of `O(n²)` steps each.
* `findOrdering_findOrderingM_singletons`, `findOrderingM_time_le`: from the singletons, **"The basic algorithm takes
  `O(n³)` time on `n` sequences"**.
-/

@[expose] public noncomputable section

open Finset Cslib.Algorithms.Lean
open scoped Classical

namespace External.BryantMoulton2004

variable {X : Type*} [DecidableEq X]

/-! ### The selection from the row sums -/

/-- The row sum `ρ(C) = ∑_{C' ≠ C} d(C, C')` of the cluster distances (1) of Bryant, Moulton 2004 from the cluster
`C`. -/
def rowSum (𝒞 : Finset (List X)) (d : X → X → ℝ) (C : List X) : ℝ :=
  ∑ C' ∈ 𝒞.erase C, clusterDist d C.toFinset C'.toFinset

/-- **(2) of Bryant, Moulton 2004 from the row sums**: `Q(C₁, C₂) = (m - 2) d(C₁, C₂) - ρ(C₁) - ρ(C₂)`, so that once
the row sums are known each `Q(C₁, C₂)` takes a bounded number of steps. -/
theorem qCriterion_eq_rowSum (𝒞 : Finset (List X)) (d : X → X → ℝ) (C₁ C₂ : List X) :
    qCriterion 𝒞 d C₁ C₂ =
      ((𝒞.card : ℝ) - 2) * clusterDist d C₁.toFinset C₂.toFinset - rowSum 𝒞 d C₁ - rowSum 𝒞 d C₂ :=
  rfl

/-- The ordered pairs of distinct clusters. -/
def clusterPairs (𝒞 : Finset (List X)) : Finset (List X × List X) :=
  (𝒞 ×ˢ 𝒞).filter fun p => p.1 ≠ p.2

/-- The two clusters selected: a pair of distinct clusters minimizing (2) of Bryant, Moulton 2004, computed from the
row sums. -/
def selectClusters (𝒞 : Finset (List X)) (d : X → X → ℝ) : List X × List X :=
  if h : (clusterPairs 𝒞).Nonempty then
    Classical.choose ((clusterPairs 𝒞).exists_min_image
      (fun p => ((𝒞.card : ℝ) - 2) * clusterDist d p.1.toFinset p.2.toFinset - rowSum 𝒞 d p.1 - rowSum 𝒞 d p.2) h)
  else ([], [])

/-- The merged cluster: `C₁` read so as to end with `x₁`, then `C₂` read so as to begin with `x₂`. For clusters of at
most two nodes this is a cluster of `IsMergedCluster`. -/
def mergeAt (C₁ C₂ : List X) (x₁ x₂ : X) : List X :=
  (if C₁.getLast? = some x₁ then C₁ else C₁.reverse) ++ (if C₂.head? = some x₂ then C₂ else C₂.reverse)

/-- The clusters after a selection: the two selected clusters replaced by their merged cluster, joined at two nodes
minimizing (3) of Bryant, Moulton 2004. -/
def selectionClusters (𝒞 : Finset (List X)) (d : X → X → ℝ) : Finset (List X) :=
  let p := selectClusters 𝒞 d
  if h : (p.1.toFinset ×ˢ p.2.toFinset).Nonempty then
    let q := Classical.choose ((p.1.toFinset ×ˢ p.2.toFinset).exists_min_image
      (fun q => qHat 𝒞 d p.1 p.2 q.1 q.2) h)
    insert (mergeAt p.1 p.2 q.1 q.2) ((𝒞.erase p.1).erase p.2)
  else 𝒞

/-- Expanding a reduction: `y` put back between the neighbours `x` and `z`, in the order in which they come, in a pass
over the ordering that compares each entry and the next with `x` and `z`. -/
def insertBetween (x y z : X) : List X → List X
  | a :: b :: l =>
    if (a = x ∧ b = z) ∨ (a = z ∧ b = x) then a :: y :: b :: l else a :: insertBetween x y z (b :: l)
  | l => l

/-! ### The steps, resolved -/

section Steps

/-- `insertBetween` passes over an entry other than `x` and `z`. -/
private theorem insertBetween_cons_of_ne {x y z a : X} (hx : a ≠ x) (hz : a ≠ z) (l : List X) :
    insertBetween x y z (a :: l) = a :: insertBetween x y z l := by
  cases l with
  | nil => rfl
  | cons b l => simp [insertBetween, hx, hz]

/-- In a list without repetition `L, a, b, R` in which `a, b` are `x, z` in one order or the other, `insertBetween` puts
`y` between `a` and `b`. -/
private theorem insertBetween_append {x y z a b : X} (hab : (a = x ∧ b = z) ∨ (a = z ∧ b = x)) (R : List X) :
    ∀ {L : List X}, (L ++ a :: b :: R).Nodup → insertBetween x y z (L ++ a :: b :: R) = L ++ a :: y :: b :: R
  | [], _ => by
    rw [List.nil_append, List.nil_append, insertBetween, ite_eq_left hab]
  | w :: L, hnd => by
    rw [List.cons_append, List.nodup_cons] at hnd
    have hw : w ≠ a ∧ w ≠ b := ⟨fun h => hnd.1 (by simp [h]), fun h => hnd.1 (by simp [h])⟩
    obtain ⟨hwx, hwz⟩ : w ≠ x ∧ w ≠ z := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw
      · exact hw.symm
    rw [List.cons_append, insertBetween_cons_of_ne hwx hwz, insertBetween_append hab R hnd.2, List.cons_append]

/-- **Expanding a reduction by `insertBetween`**: in a list without repetition in which `x` and `z` are neighbours,
`insertBetween` puts `y` back between them, (2) of Bryant, Moulton, Spillner 2007. -/
private theorem isExpansion_insertBetween {x y z : X} {Θ' : List X} (hnd : Θ'.Nodup) (hadj : Adjacent Θ' x z) :
    IsExpansion x y z Θ' (insertBetween x y z Θ') := by
  rcases hadj with ⟨L, R, rfl⟩ | ⟨L, R, rfl⟩
  · have e : L ++ [x, z] ++ R = L ++ x :: z :: R := by simp
    rw [e] at hnd ⊢
    exact ⟨L, R, Or.inl ⟨rfl, insertBetween_append (Or.inl ⟨rfl, rfl⟩) R hnd⟩⟩
  · have e : L ++ [z, x] ++ R = L ++ z :: x :: R := by simp
    rw [e] at hnd ⊢
    exact ⟨L, R, Or.inr ⟨rfl, insertBetween_append (Or.inr ⟨rfl, rfl⟩) R hnd⟩⟩

/-- `insertBetween` adds at most one entry. -/
private theorem length_insertBetween_le (x y z : X) : ∀ l : List X, (insertBetween x y z l).length ≤ l.length + 1
  | [] => by simp [insertBetween]
  | [a] => by simp [insertBetween]
  | a :: b :: l => by
    rw [insertBetween]
    split_ifs
    · simp
    · have := length_insertBetween_le x y z (b :: l)
      simp only [List.length_cons] at this ⊢
      omega

/-- A cluster of at most two nodes holding `x`, read as `mergeAt` reads its first cluster, ends with `x`. -/
private theorem exists_eq_append_singleton {C : List X} (hl : C.length ≤ 2) {x : X} (hx : x ∈ C) :
    ∃ A₀, (if C.getLast? = some x then C else C.reverse) = A₀ ++ [x] := by
  match C, hl with
  | [p], _ =>
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨[], by simp⟩
  | [p, q], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · split_ifs with h
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at h
        subst h
        exact ⟨[_], rfl⟩
      · exact ⟨[_], rfl⟩
    · exact ⟨[p], by simp⟩

/-- A cluster of at most two nodes holding `x`, read as `mergeAt` reads its second cluster, begins with `x`. -/
private theorem exists_eq_cons {C : List X} (hl : C.length ≤ 2) {x : X} (hx : x ∈ C) :
    ∃ B₀, (if C.head? = some x then C else C.reverse) = x :: B₀ := by
  match C, hl with
  | [p], _ =>
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨[], by simp⟩
  | [p, q], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨[q], by simp⟩
    · split_ifs with h
      · simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact ⟨[_], rfl⟩
      · exact ⟨[_], rfl⟩

omit [DecidableEq X] in
/-- The cluster `A ++ B`, with `A` the cluster `C₁` read in one direction or the other and ending with `x₁`, and `B`
the cluster `C₂` read in one direction or the other and beginning with `x₂`, is a merged cluster. -/
private theorem isMergedCluster_append {C₁ C₂ A B A₀ B₀ : List X} {x₁ x₂ : X} (hA : A = C₁ ∨ A = C₁.reverse)
    (hB : B = C₂ ∨ B = C₂.reverse) (hA₀ : A = A₀ ++ [x₁]) (hB₀ : B = x₂ :: B₀) (hn₁ : C₁.Nodup) (hn₂ : C₂.Nodup)
    (hdisj : ∀ w ∈ C₁, w ∉ C₂) : IsMergedCluster C₁ C₂ x₁ x₂ (A ++ B) := by
  obtain ⟨hAn, hAm, hAa⟩ := orient hA
  obtain ⟨hBn, hBm, hBa⟩ := orient hB
  refine ⟨?_, fun w => ?_, Or.inl ⟨A₀, B₀, by rw [hA₀, hB₀]; simp⟩,
    fun a b hab => adjacent_of_infix (List.prefix_append _ _).isInfix (hAa a b hab),
    fun a b hab => adjacent_of_infix (List.suffix_append _ _).isInfix (hBa a b hab)⟩
  · exact List.nodup_append.2 ⟨hAn.2 hn₁, hBn.2 hn₂, fun a ha b hb hab =>
      hdisj a ((hAm a).1 ha) (hab ▸ (hBm b).1 hb)⟩
  · rw [List.mem_append, hAm, hBm]

/-- **The merged cluster of the program**: for two disjoint clusters of at most two nodes, `mergeAt` gives a merged
cluster (`IsMergedCluster`). -/
private theorem isMergedCluster_mergeAt {C₁ C₂ : List X} (hl₁ : C₁.length ≤ 2) (hl₂ : C₂.length ≤ 2)
    (hn₁ : C₁.Nodup) (hn₂ : C₂.Nodup) (hdisj : ∀ w ∈ C₁, w ∉ C₂) {x₁ x₂ : X} (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂) :
    IsMergedCluster C₁ C₂ x₁ x₂ (mergeAt C₁ C₂ x₁ x₂) := by
  obtain ⟨A₀, hA₀⟩ := exists_eq_append_singleton hl₁ hx₁
  obtain ⟨B₀, hB₀⟩ := exists_eq_cons hl₂ hx₂
  exact isMergedCluster_append (by split_ifs <;> simp) (by split_ifs <;> simp) hA₀ hB₀ hn₁ hn₂ hdisj

/-- The pair `selectClusters` chooses is a pair of distinct clusters minimizing (2) of Bryant, Moulton 2004: the least
value of its row-sum form (`qCriterion_eq_rowSum`). -/
private theorem selectClusters_spec {𝒞 : Finset (List X)} (d : X → X → ℝ) (hP : (clusterPairs 𝒞).Nonempty) :
    selectClusters 𝒞 d ∈ clusterPairs 𝒞 ∧ ∀ p ∈ clusterPairs 𝒞,
      qCriterion 𝒞 d (selectClusters 𝒞 d).1 (selectClusters 𝒞 d).2 ≤ qCriterion 𝒞 d p.1 p.2 := by
  simp only [qCriterion_eq_rowSum]
  rw [selectClusters, dite_eq_left hP]
  generalize_proofs h
  exact Classical.choose_spec h

/-- After choosing the clusters `C₁` and `C₂`, `selectionClusters` chooses nodes `x₁ ∈ C₁`, `x₂ ∈ C₂` minimizing (3)
of Bryant, Moulton 2004 and puts their merged cluster in place of `C₁` and `C₂`. -/
private theorem selectionClusters_eq {𝒞 : Finset (List X)} {d : X → X → ℝ} {C₁ C₂ : List X}
    (hp : selectClusters 𝒞 d = (C₁, C₂)) (hQ : (C₁.toFinset ×ˢ C₂.toFinset).Nonempty) :
    ∃ q ∈ C₁.toFinset ×ˢ C₂.toFinset, (∀ q' ∈ C₁.toFinset ×ˢ C₂.toFinset,
      qHat 𝒞 d C₁ C₂ q.1 q.2 ≤ qHat 𝒞 d C₁ C₂ q'.1 q'.2) ∧
      selectionClusters 𝒞 d = insert (mergeAt C₁ C₂ q.1 q.2) ((𝒞.erase C₁).erase C₂) := by
  unfold selectionClusters
  simp only [hp]
  rw [dite_eq_left hQ]
  generalize_proofs h
  obtain ⟨hq, hmin⟩ := Classical.choose_spec h
  exact ⟨_, hq, hmin, rfl⟩

/-- Two clusters at least when there are more than two nodes and each cluster has at most two. -/
private theorem one_lt_card_of_length_le_two {𝒞 : Finset (List X)} (hle : ∀ C ∈ 𝒞, C.length ≤ 2)
    (h3 : 2 < (clusterSet 𝒞).card) : 1 < 𝒞.card := by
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

/-- **The selection of the program**: when each cluster has at most two nodes and there are two clusters at least,
`selectionClusters` makes a selection step of `FindOrdering`: two distinct clusters minimizing (2) of Bryant, Moulton
2004, a node of each minimizing (3) of Bryant, Moulton 2004, and their merged cluster in place of the two. -/
private theorem selectionClusters_spec {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) (hle : ∀ C ∈ 𝒞, C.length ≤ 2)
    (hcard : 1 < 𝒞.card) (d : X → X → ℝ) :
    ∃ C₁ C₂ : List X, ∃ x₁ x₂ : X, C₁ ∈ 𝒞 ∧ C₂ ∈ 𝒞 ∧ C₁ ≠ C₂ ∧
      (∀ D₁ ∈ 𝒞, ∀ D₂ ∈ 𝒞, D₁ ≠ D₂ → qCriterion 𝒞 d C₁ C₂ ≤ qCriterion 𝒞 d D₁ D₂) ∧
      x₁ ∈ C₁ ∧ x₂ ∈ C₂ ∧ (∀ y₁ ∈ C₁, ∀ y₂ ∈ C₂, qHat 𝒞 d C₁ C₂ x₁ x₂ ≤ qHat 𝒞 d C₁ C₂ y₁ y₂) ∧
      IsMergedCluster C₁ C₂ x₁ x₂ (mergeAt C₁ C₂ x₁ x₂) ∧
      selectionClusters 𝒞 d = insert (mergeAt C₁ C₂ x₁ x₂) ((𝒞.erase C₁).erase C₂) := by
  have hP : (clusterPairs 𝒞).Nonempty := by
    obtain ⟨C₁, h₁, C₂, h₂, hne⟩ := Finset.one_lt_card.1 hcard
    exact ⟨(C₁, C₂), by simp [clusterPairs, h₁, h₂, hne]⟩
  obtain ⟨hmem, hmin⟩ := selectClusters_spec d hP
  generalize hp : selectClusters 𝒞 d = p at hmem hmin
  obtain ⟨C₁, C₂⟩ := p
  simp only [clusterPairs, Finset.mem_filter, Finset.mem_product] at hmem
  obtain ⟨⟨h₁, h₂⟩, hne⟩ := hmem
  have hQ : (C₁.toFinset ×ˢ C₂.toFinset).Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil C₁ (h𝒞.1 C₁ h₁).1
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil C₂ (h𝒞.1 C₂ h₂).1
    exact ⟨(a, b), by simp [ha, hb]⟩
  obtain ⟨⟨x₁, x₂⟩, hq, hqmin, hsel⟩ := selectionClusters_eq hp hQ
  simp only [Finset.mem_product, List.mem_toFinset] at hq
  refine ⟨C₁, C₂, x₁, x₂, h₁, h₂, hne,
    fun D₁ hD₁ D₂ hD₂ hD => hmin (D₁, D₂) (by simp [clusterPairs, hD₁, hD₂, hD]), hq.1, hq.2,
    fun y₁ hy₁ y₂ hy₂ => hqmin (y₁, y₂) (by simp [hy₁, hy₂]),
    isMergedCluster_mergeAt (hle C₁ h₁) (hle C₂ h₂) (h𝒞.1 C₁ h₁).2 (h𝒞.1 C₂ h₂).2 (h𝒞.2 C₁ h₁ C₂ h₂ hne) hq.1
      hq.2, hsel⟩

/-- When no cluster has three nodes or more and there are more than two nodes, the clusters after `selectionClusters`
form a collection of clusters on the same nodes, with fewer clusters. -/
private theorem selectionClusters_isClusterSet {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞)
    (hbig : ¬∃ C ∈ 𝒞, 3 ≤ C.length) (h3 : 2 < (clusterSet 𝒞).card) (d : X → X → ℝ) :
    IsClusterSet (selectionClusters 𝒞 d) ∧ clusterSet (selectionClusters 𝒞 d) = clusterSet 𝒞 ∧
      (selectionClusters 𝒞 d).card < 𝒞.card := by
  have hle : ∀ C ∈ 𝒞, C.length ≤ 2 := fun C hC => by
    by_contra hc
    exact hbig ⟨C, hC, by omega⟩
  obtain ⟨C₁, C₂, x₁, x₂, h₁, h₂, hne, -, hx₁, -, -, hM, hsel⟩ :=
    selectionClusters_spec h𝒞 hle (one_lt_card_of_length_le_two hle h3) d
  rw [hsel]
  refine ⟨isClusterSet_select h𝒞 h₁ h₂ hx₁ hM, clusterSet_select h₁ h₂ hM, ?_⟩
  have h1 := Finset.card_insert_le (mergeAt C₁ C₂ x₁ x₂) ((𝒞.erase C₁).erase C₂)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, h₂⟩), Finset.card_erase_of_mem h₁] at h1
  have : 1 < 𝒞.card := one_lt_card_of_length_le_two hle h3
  omega

/-- A collection of clusters has at most as many clusters as nodes: the clusters are nonempty and disjoint. -/
private theorem card_le_card_clusterSet {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) :
    𝒞.card ≤ (clusterSet 𝒞).card := by
  rcases 𝒞.eq_empty_or_nonempty with rfl | ⟨C₀, hC₀⟩
  · simp
  obtain ⟨w₀, -⟩ := List.exists_mem_of_ne_nil C₀ (h𝒞.1 C₀ hC₀).1
  -- each cluster is sent to its first node
  have hhead : ∀ C ∈ 𝒞, C.head?.getD w₀ ∈ C := fun C hC => by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (h𝒞.1 C hC).1
    simp
  refine Finset.card_le_card_of_injOn (fun C => C.head?.getD w₀)
    (fun C hC => mem_clusterSet.2 ⟨C, hC, hhead C hC⟩) fun C hC D hD h => ?_
  by_contra hCD
  have h' : C.head?.getD w₀ = D.head?.getD w₀ := h
  exact h𝒞.2 C hC D hD hCD _ (hhead C hC) (h' ▸ hhead D hD)

/-- An ordering of `Y` has as many entries as `Y` has elements. -/
private theorem IsOrdering.length_eq {Y : Finset X} {Θ : List X} (h : IsOrdering Y Θ) :
    Θ.length = Y.card := by
  rw [← List.toFinset_card_of_nodup h.1]
  congr 1
  ext w
  rw [List.mem_toFinset, h.2]

end Steps

/-! ### FINDORDERING, counted -/

/-- The steps of a selection among `m` clusters of at most two nodes each, over the ordered pairs of clusters (the
distance need not be symmetric):

* `12 m²`: the cluster distances (1) of Bryant, Moulton 2004 of the pairs of clusters, each the average of at most four
  distances (four reads of distances, three additions, two reads of the sizes, a product, a division and a write);
* `2 m²`: the row sums `ρ(C)`, each of `m - 1` reads and additions and a write;
* `8 m²`: (2) of Bryant, Moulton 2004 for each pair, from the row sums (three reads, a product, two subtractions), a
  comparison with the least value so far, and a write when it is less;
* `24 m + 24`: the sums `R(x)` of (4) of Bryant, Moulton, Spillner 2007, which enter (3) of Bryant, Moulton 2004, for
  the at most four nodes of the two selected clusters, each over the `m - 2` other clusters (a cluster distance of at
  most two terms: two reads, an addition, a read of the size and a division; and an addition to the sum) and the at most
  three other nodes of the two clusters;
* `36`: (3) of Bryant, Moulton 2004 for the at most four pairs of nodes, and the least;
* `m + 8`: the merged cluster, of at most four nodes, put in place of the two selected clusters. -/
def selectionTime (m : ℕ) : ℕ := 22 * m ^ 2 + 25 * m + 68


/-- **FINDORDERING** (Bryant, Moulton, Spillner 2007, Figure 2), counted, with at most `fuel` levels of recursion. Each
level compares the number `N` of nodes, kept in a counter, with `3`. On at most three nodes the clusters are written
one after the other. Otherwise the level looks through the clusters for one of three nodes or more (a read of the
length and a comparison for each). A cluster
`x, y, z, …` found is reduced, in at most `14 N + 14` steps: the rows of `u = x` and `v = z` of the distance table
rewritten (for each other node `a`, `d'(u, a)` and `d'(v, a)`: two reads, two products, an addition, and the writes of
`d'(u, a)` and `d'(a, u)`, seven steps each), `d'(u, v)` (three reads, three products, two additions, two writes), the
sums `α + β` and `β + γ`, and the cluster `x, y, z, …` replaced by `x, z, …`. The procedure is called on the reduced
clusters, and `y` is put back between `x` and `z` (`insertBetween`: at most four comparisons and a write for each entry
of the ordering returned, and two more steps). Otherwise two clusters are selected and merged (`selectionTime`), and
the procedure is called on the new clusters. -/
def findOrderingM (c : ReductionCoeffs) : ℕ → Finset (List X) → (X → X → ℝ) → TimeM ℕ (List X)
  | 0, 𝒞, _ => pure 𝒞.toList.flatten
  | fuel + 1, 𝒞, d => do
    TimeM.tick 1
    if (clusterSet 𝒞).card ≤ 3 then do
      TimeM.tick ((clusterSet 𝒞).card + 𝒞.card)
      pure 𝒞.toList.flatten
    else do
      TimeM.tick (2 * 𝒞.card)
      if h : ∃ C ∈ 𝒞, 3 ≤ C.length then
        match Classical.choose h with
        | x :: y :: z :: rest => do
          TimeM.tick (14 * (clusterSet 𝒞).card + 14)
          let Θ' ← findOrderingM c fuel (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest)))
            (reduceDist c d x y z)
          TimeM.tick (5 * Θ'.length + 2)
          pure (insertBetween x y z Θ')
        | _ => pure []
      else do
        TimeM.tick (selectionTime 𝒞.card)
        findOrderingM c fuel (selectionClusters 𝒞 d) d

/-- The ordering the program returns on a collection of clusters has at most as many entries as there are nodes:
the concatenation of the clusters has one entry for each node, and expanding a reduction adds one entry to an ordering
of the nodes but one. -/
private theorem length_findOrderingM_le (c : ReductionCoeffs) (fuel : ℕ) {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞)
    (d : X → X → ℝ) : (findOrderingM c fuel 𝒞 d).ret.length ≤ (clusterSet 𝒞).card := by
  induction fuel generalizing 𝒞 d with
  | zero => exact ((isOrdering_flatten h𝒞).1.length_eq).le
  | succ fuel ih =>
    rw [findOrderingM]
    simp only [TimeM.ret_bind]
    split_ifs with h3 hbig
    · exact ((isOrdering_flatten h𝒞).1.length_eq).le
    · obtain ⟨hCmem, hClen⟩ := Classical.choose_spec hbig
      generalize Classical.choose hbig = C at hCmem hClen ⊢
      obtain ⟨x, y, z, rest, rfl⟩ : ∃ x y z rest, C = x :: y :: z :: rest := by
        match C, hClen with
        | x :: y :: z :: rest, _ => exact ⟨x, y, z, rest, rfl⟩
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hy : y ∈ clusterSet 𝒞 := mem_clusterSet.2 ⟨_, hCmem, by simp⟩
      have := ih (isClusterSet_reduce h𝒞 hCmem) (reduceDist c d x y z)
      rw [clusterSet_reduce h𝒞 hCmem, Finset.card_erase_of_mem hy] at this
      have hpos : 0 < (clusterSet 𝒞).card := Finset.card_pos.2 ⟨y, hy⟩
      exact (length_insertBetween_le x y z _).trans (by omega)
    · simp only [TimeM.ret_bind]
      obtain ⟨h𝒞', hcs, -⟩ := selectionClusters_isClusterSet h𝒞 hbig (by omega) d
      exact hcs ▸ ih h𝒞' d

/-- **The program computes an ordering of FINDORDERING**, on a collection of clusters, given at least as many levels as
there are nodes and clusters: each level reduces the number of nodes or the number of clusters by one. -/
theorem findOrdering_findOrderingM (c : ReductionCoeffs) {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞)
    (d : X → X → ℝ) {fuel : ℕ} (hfuel : (clusterSet 𝒞).card + 𝒞.card ≤ fuel) :
    FindOrdering c 𝒞 d (findOrderingM c fuel 𝒞 d).ret := by
  induction fuel generalizing 𝒞 d with
  | zero => exact .base (by omega) (isOrdering_flatten h𝒞).1 (isOrdering_flatten h𝒞).2
  | succ fuel ih =>
    rw [findOrderingM]
    simp only [TimeM.ret_bind]
    split_ifs with h3 hbig
    · exact .base h3 (isOrdering_flatten h𝒞).1 (isOrdering_flatten h𝒞).2
    · -- a reduction of the cluster `x, y, z, …` chosen
      rw [not_le] at h3
      obtain ⟨hCmem, hClen⟩ := Classical.choose_spec hbig
      generalize Classical.choose hbig = C at hCmem hClen ⊢
      obtain ⟨x, y, z, rest, rfl⟩ : ∃ x y z rest, C = x :: y :: z :: rest := by
        match C, hClen with
        | x :: y :: z :: rest, _ => exact ⟨x, y, z, rest, rfl⟩
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      have h𝒞' := isClusterSet_reduce h𝒞 hCmem
      have hy : y ∈ clusterSet 𝒞 := mem_clusterSet.2 ⟨_, hCmem, by simp⟩
      have hfuel' : (clusterSet (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest)))).card +
          (insert (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))).card ≤ fuel := by
        rw [clusterSet_reduce h𝒞 hCmem, Finset.card_erase_of_mem hy]
        have h1 := Finset.card_insert_le (x :: z :: rest) (𝒞.erase (x :: y :: z :: rest))
        rw [Finset.card_erase_of_mem hCmem] at h1
        have h2 : 0 < 𝒞.card := Finset.card_pos.2 ⟨_, hCmem⟩
        omega
      have hΘ' := ih h𝒞' (reduceDist c d x y z) hfuel'
      have hord := hΘ'.isOrdering h𝒞'
      -- `x` and `z` are neighbours in the ordering returned, as they begin the cluster `x, z, …`
      have hadj : Adjacent _ x z := adjacent_of_infix_or_reverse (hord.2 _ (Finset.mem_insert_self _ _))
        (Or.inl (List.prefix_append [x, z] rest).isInfix)
      exact .reduction h3 hCmem hΘ' (isExpansion_insertBetween hord.1.1 hadj)
    · -- a selection
      simp only [TimeM.ret_bind]
      rw [not_le] at h3
      have hle : ∀ C ∈ 𝒞, C.length ≤ 2 := fun C hC => by
        by_contra hc
        exact hbig ⟨C, hC, by omega⟩
      obtain ⟨C₁, C₂, x₁, x₂, h₁, h₂, hne, hmin, hx₁, hx₂, hmin', hM, hsel⟩ :=
        selectionClusters_spec h𝒞 hle (one_lt_card_of_length_le_two hle (by omega)) d
      obtain ⟨h𝒞', hcs, hcard⟩ := selectionClusters_isClusterSet h𝒞 hbig (by omega) d
      have hΘ := ih h𝒞' d (by rw [hcs]; omega)
      generalize (findOrderingM c fuel (selectionClusters 𝒞 d) d).ret = Θ at hΘ ⊢
      rw [hsel] at hΘ
      exact .selection h3 hle h₁ h₂ hne hmin hx₁ hx₂ hmin' hM hΘ

/-- **The count of FINDORDERING**: each level of the recursion takes at most `22 N² + 27 N + 69` steps on `N` nodes
(there are at most `N` clusters), the number of nodes never grows, and there are at most `fuel` levels. -/
theorem findOrderingM_time_le_of_isClusterSet (c : ReductionCoeffs) {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞)
    (d : X → X → ℝ) (fuel : ℕ) :
    (findOrderingM c fuel 𝒞 d).time ≤
      fuel * (22 * (clusterSet 𝒞).card ^ 2 + 27 * (clusterSet 𝒞).card + 69) := by
  induction fuel generalizing 𝒞 d with
  | zero => simp [findOrderingM]
  | succ fuel ih =>
    have hm := card_le_card_clusterSet h𝒞
    rw [findOrderingM, Nat.add_mul, Nat.one_mul]
    simp only [TimeM.time_bind, TimeM.time_tick]
    split_ifs with h3 hbig
    · -- the clusters written one after the other
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      omega
    · -- a reduction: the count of the level, at most `21 N + 12`, and the levels below on `N - 1` nodes
      obtain ⟨hCmem, hClen⟩ := Classical.choose_spec hbig
      generalize Classical.choose hbig = C at hCmem hClen ⊢
      obtain ⟨x, y, z, rest, rfl⟩ : ∃ x y z rest, C = x :: y :: z :: rest := by
        match C, hClen with
        | x :: y :: z :: rest, _ => exact ⟨x, y, z, rest, rfl⟩
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have h𝒞' := isClusterSet_reduce h𝒞 hCmem
      have hy : y ∈ clusterSet 𝒞 := mem_clusterSet.2 ⟨_, hCmem, by simp⟩
      have hrec := ih h𝒞' (reduceDist c d x y z)
      have hlen := length_findOrderingM_le c fuel h𝒞' (reduceDist c d x y z)
      rw [clusterSet_reduce h𝒞 hCmem, Finset.card_erase_of_mem hy] at hrec hlen
      have hK : fuel * (22 * ((clusterSet 𝒞).card - 1) ^ 2 + 27 * ((clusterSet 𝒞).card - 1) + 69) ≤
          fuel * (22 * (clusterSet 𝒞).card ^ 2 + 27 * (clusterSet 𝒞).card + 69) := by
        have := Nat.pow_le_pow_left (Nat.sub_le (clusterSet 𝒞).card 1) 2
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    · -- a selection: the count of the level, `22 m² + 27 m + 69` with `m ≤ N`, and the levels below on `N` nodes
      obtain ⟨h𝒞', hcs, -⟩ := selectionClusters_isClusterSet h𝒞 hbig (by omega) d
      have hrec := ih h𝒞' d
      rw [hcs] at hrec
      have := Nat.pow_le_pow_left hm 2
      simp only [TimeM.time_bind, TimeM.time_tick, selectionTime]
      omega

variable [Fintype X]

/-- The program from the singletons, with `2n` levels, computes an ordering of FINDORDERING: "We start with one node
for each taxon." -/
theorem findOrdering_findOrderingM_singletons (c : ReductionCoeffs) (d : X → X → ℝ) :
    FindOrdering c singletons d (findOrderingM c (2 * Fintype.card X) singletons d).ret :=
  findOrdering_findOrderingM c isClusterSet_singletons d
    (by rw [clusterSet_singletons, card_univ, card_singletons]; omega)

/-- **"The basic algorithm takes `O(n³)` time on `n` sequences"**, the basic algorithm read as the ordering:
FINDORDERING from the singletons on `n` taxa takes at most `236 n³` steps. The count is the formalization's, the source
stating the bound without a proof. -/
theorem findOrderingM_time_le (c : ReductionCoeffs) (d : X → X → ℝ) :
    (findOrderingM c (2 * Fintype.card X) singletons d).time ≤ 236 * Fintype.card X ^ 3 := by
  have h := findOrderingM_time_le_of_isClusterSet c isClusterSet_singletons d (2 * Fintype.card X)
  rw [clusterSet_singletons, card_univ] at h
  refine h.trans ?_
  -- `22 n² + 27 n + 69 ≤ 118 n²` for `n ≥ 1`, so `2n (22 n² + 27 n + 69) ≤ 236 n³`
  generalize Fintype.card X = n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have hq : 22 * n ^ 2 + 27 * n + 69 ≤ 118 * n ^ 2 := by omega
  calc 2 * n * (22 * n ^ 2 + 27 * n + 69) ≤ 2 * n * (118 * n ^ 2) := Nat.mul_le_mul_left _ hq
    _ = 236 * n ^ 3 := by
      rw [show (236 : ℕ) = 2 * 118 from rfl, Nat.pow_succ n 2]
      ac_rfl

end External.BryantMoulton2004
