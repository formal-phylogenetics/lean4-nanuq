module

public import Nanuq.External.BryantMoultonSpillner2007.Merge
public import Nanuq.External.BryantMoultonSpillner2007.Theorem48

/-!
# Bryant, Moulton, Spillner 2007: Proposition 4.6 and Corollary 4.9

The selection case of the proof of Theorem 4.2, before Proposition 4.10: the two clusters `C₁, C₂` selected by the
`Q`-criterion ((3) of the source, `External.BryantMoulton2004.qCriterion`) are neighbours in an ordering of the nodes
compatible with the clusters and with `d`.

* `BMS.exists_adjacent_clusters`: **Corollary 4.9 with Proposition 4.6**.
-/

@[expose] public noncomputable section

open Finset
open External.BryantMoulton2004

namespace BMS

variable {X : Type*} [DecidableEq X]

/-! ### Runs of lists -/

omit [DecidableEq X] in
/-- An element in neither `s` nor `L` cuts `s ++ a :: t = L ++ a :: R` at the same place: `s = L` and `t = R`. -/
private theorem append_cons_cancel {s t L R : List X} {a : X} (h : s ++ a :: t = L ++ a :: R) (hs : a ∉ s)
    (hL : a ∉ L) : s = L ∧ t = R := by
  induction s generalizing L with
  | nil =>
    cases L with
    | nil => simpa using h
    | cons c L =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by simp [h.1]) hL
  | cons c s ih =>
    cases L with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by simp [h.1]) hs
    | cons c' L =>
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.mem_cons, not_or] at hs hL
      obtain ⟨h₁, h₂⟩ := ih h.2 hs.2 hL.2
      exact ⟨by rw [h.1, h₁], h₂⟩

omit [DecidableEq X] in
/-- In a list `s ++ a :: t` without repetition, `a` is not in `s`. -/
private theorem not_mem_of_nodup_middle {s t : List X} {a : X} (h : (s ++ a :: t).Nodup) : a ∉ s := fun hs =>
  (List.nodup_cons.1 (List.nodup_middle.1 h)).1 (List.mem_append_left _ hs)

omit [DecidableEq X] in
/-- A run of `L ++ a :: R` without `a` is a run of `L` or of `R`. -/
private theorem infix_of_not_mem {l L R : List X} {a : X} (h : l <:+: L ++ a :: R) (ha : a ∉ l) :
    l <:+: L ∨ l <:+: R := by
  obtain ⟨s, u, hs⟩ := h
  rw [List.append_assoc, List.append_eq_append_iff] at hs
  rcases hs with ⟨x, hL, hx⟩ | ⟨c, hs, hc⟩
  · rw [List.append_eq_append_iff] at hx
    rcases hx with ⟨y, hx, -⟩ | ⟨c, hl, hc⟩
    · exact Or.inl ⟨s, y, by rw [hL, hx, List.append_assoc]⟩
    · cases c with
      | nil => exact Or.inl ⟨s, [], by simp [hL, hl]⟩
      | cons e c =>
        simp only [List.cons_append, List.cons.injEq] at hc
        exact absurd (by rw [hl, hc.1]; simp) ha
  · cases c with
    | nil =>
      cases l with
      | nil => exact Or.inl List.nil_infix
      | cons e l =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hc
        exact absurd (by rw [hc.1]; simp) ha
    | cons e c =>
      simp only [List.cons_append, List.cons.injEq] at hc
      exact Or.inr ⟨c, u, by rw [hc.2, List.append_assoc]⟩

omit [DecidableEq X] in
/-- A run of `L` or of `R` is a run of `L ++ τ ++ R`. -/
private theorem infix_of_infix_or {l L R : List X} (τ : List X) (h : l <:+: L ∨ l <:+: R) :
    l <:+: L ++ τ ++ R :=
  h.elim (fun h => h.trans ⟨[], τ ++ R, by simp⟩) (fun h => h.trans ⟨L ++ τ, [], by simp⟩)

/-- A run of `Θ` without `b` is a run of `Θ` with `b` erased. -/
private theorem infix_erase {l Θ : List X} {b : X} (h : l <:+: Θ) (hb : b ∉ l) : l <:+: Θ.erase b := by
  obtain ⟨s, u, rfl⟩ := h
  by_cases hs : b ∈ s
  · rw [List.append_assoc, List.erase_append_left _ hs]
    exact List.infix_append' _ _ _
  · rw [List.append_assoc, List.erase_append_right _ hs, List.erase_append_right _ hb]
    exact List.infix_append' _ _ _

/-! ### The `Q`-criterion of an image of the clusters -/

/-- The nodes of the clusters. -/
private theorem mem_clusterSet_iff {𝒞 : Finset (List X)} {w : X} : w ∈ clusterSet 𝒞 ↔ ∃ C ∈ 𝒞, w ∈ C := by
  simp [clusterSet]

/-- The `Q`-criterion of the image of `s` by a map `g` injective on `s`, through the cluster distances of the images. -/
private theorem qCriterion_image {ι : Type*} [DecidableEq ι] {s : Finset ι} {g : ι → List X} (hg : Set.InjOn g s)
    (d : X → X → ℝ) {u v : ι} (hu : u ∈ s) (hv : v ∈ s) :
    qCriterion (s.image g) d (g u) (g v) = ((s.card : ℝ) - 2) * clusterDist d (g u).toFinset (g v).toFinset
      - ∑ w ∈ s.erase u, clusterDist d (g u).toFinset (g w).toFinset
      - ∑ w ∈ s.erase v, clusterDist d (g v).toFinset (g w).toFinset := by
  have e : ∀ x ∈ s, (s.image g).erase (g x) = (s.erase x).image g := by
    intro x hx
    ext C
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, y, hy, rfl⟩
      exact ⟨y, ⟨fun e => hne (e ▸ rfl), hy⟩, rfl⟩
    · rintro ⟨y, ⟨hyx, hy⟩, rfl⟩
      exact ⟨fun e => hyx (hg hy hx e), y, hy, rfl⟩
  have hg' : ∀ x, Set.InjOn g (s.erase x) := fun x => hg.mono (Finset.coe_subset.2 (Finset.erase_subset x s))
  unfold qCriterion
  rw [Finset.card_image_of_injOn hg, e u hu, e v hv, Finset.sum_image (hg' u), Finset.sum_image (hg' v)]

/-- The cluster distance between two single nodes is their distance. -/
private theorem clusterDist_singleton (d : X → X → ℝ) {u v : X} (h : u ≠ v) :
    clusterDist d [u].toFinset [v].toFinset = d u v := by
  simp [clusterDist, h]

/-- The `Q`-criterion of two clusters of single nodes, when every cluster is a single node of `Θ₀`: the
`Q`-criterion of Theorem 4.8 on the nodes (`qList`). -/
private theorem qCriterion_singletons {Θ₀ : List X} (hΘ₀ : Θ₀.Nodup) {d : X → X → ℝ}
    (hz : ∀ w ∈ Θ₀, d w w = 0) {u v : X} (hu : u ∈ Θ₀) (hv : v ∈ Θ₀) (huv : u ≠ v) :
    qCriterion (Θ₀.toFinset.image fun w => [w]) d [u] [v] = qList Θ₀ d u v := by
  have hg : Set.InjOn (fun w : X => [w]) Θ₀.toFinset := fun x _ y _ e => by simpa using e
  rw [qCriterion_image hg d (List.mem_toFinset.2 hu) (List.mem_toFinset.2 hv), List.toFinset_card_of_nodup hΘ₀,
    clusterDist_singleton d huv,
    Finset.sum_congr rfl fun w hw => clusterDist_singleton d (Finset.ne_of_mem_erase hw).symm,
    Finset.sum_congr rfl fun w hw => clusterDist_singleton d (Finset.ne_of_mem_erase hw).symm,
    Finset.sum_erase _ (hz u hu), Finset.sum_erase _ (hz v hv)]
  rfl

/-! ### Merging a cluster of two nodes -/

/-- The cluster `[a, b]` merged into the node `a`; the other clusters are kept. -/
private def mergeCl (a b : X) (C : List X) : List X := if C = [a, b] then [a] else C

section Merging

variable {𝒞 : Finset (List X)} {a b : X}

/-- The cluster `[a, b]` merged is `[a]`. -/
private theorem mergeCl_self : mergeCl a b [a, b] = [a] := ite_eq_left rfl

/-- A cluster other than `[a, b]` is kept. -/
private theorem mergeCl_of_ne {C : List X} (h : C ≠ [a, b]) : mergeCl a b C = C := ite_eq_right h

/-- The nodes of a merged cluster are nodes of the cluster. -/
private theorem mem_of_mem_mergeCl {C : List X} {w : X} (h : w ∈ mergeCl a b C) : w ∈ C := by
  unfold mergeCl at h
  split_ifs at h with hC
  · subst hC
    simp only [List.mem_singleton] at h
    simp [h]
  · exact h

omit [DecidableEq X] in
/-- The two nodes of a cluster `[a, b]` are distinct. -/
private theorem ne_of_mem (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) : a ≠ b := by
  simpa using (h𝒞.1 _ hab).2

omit [DecidableEq X] in
/-- A cluster other than `[a, b]` holds neither `a` nor `b`. -/
private theorem not_mem_of_ne (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {C : List X} (hC : C ∈ 𝒞)
    (hne : C ≠ [a, b]) : a ∉ C ∧ b ∉ C :=
  ⟨h𝒞.2 _ hab _ hC (Ne.symm hne) a (by simp), h𝒞.2 _ hab _ hC (Ne.symm hne) b (by simp)⟩

/-- Merging `[a, b]` is injective on the clusters. -/
private theorem injOn_mergeCl (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) : Set.InjOn (mergeCl a b) 𝒞 := by
  have key : ∀ {C D}, D ∈ 𝒞 → C = [a, b] → D ≠ [a, b] → mergeCl a b C ≠ mergeCl a b D := by
    intro C D hD hC hDab e
    rw [hC, mergeCl_self, mergeCl_of_ne hDab] at e
    exact (not_mem_of_ne h𝒞 hab hD hDab).1 (e ▸ List.mem_singleton_self a)
  intro C hC D hD e
  by_contra hCD
  by_cases hCab : C = [a, b] <;> by_cases hDab : D = [a, b]
  · exact hCD (hCab.trans hDab.symm)
  · exact key hD hCab hDab e
  · exact key hC hDab hCab e.symm
  · rw [mergeCl_of_ne hCab, mergeCl_of_ne hDab] at e
    exact hCD e

/-- The merged clusters form a collection of clusters. -/
private theorem isClusterSet_merge (h𝒞 : IsClusterSet 𝒞) :
    IsClusterSet (𝒞.image (mergeCl a b)) := by
  refine ⟨fun C' hC' => ?_, fun C' hC' D' hD' hne w hw hw' => ?_⟩
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
    unfold mergeCl
    split_ifs
    · simp
    · exact h𝒞.1 C hC
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hD'
    exact h𝒞.2 C hC D hD (fun e => hne (e ▸ rfl)) w (mem_of_mem_mergeCl hw) (mem_of_mem_mergeCl hw')

/-- The merged clusters have at most two nodes. -/
private theorem length_merge_le (h2 : ∀ C ∈ 𝒞, C.length ≤ 2) : ∀ C ∈ 𝒞.image (mergeCl a b), C.length ≤ 2 := by
  intro C' hC'
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
  unfold mergeCl
  split_ifs
  · simp
  · exact h2 C hC

/-- Merging `[a, b]` leaves fewer clusters of two nodes. -/
private theorem card_filter_merge_lt (hab : [a, b] ∈ 𝒞) :
    ((𝒞.image (mergeCl a b)).filter fun C => C.length = 2).card < (𝒞.filter fun C => C.length = 2).card := by
  have hsub : ((𝒞.image (mergeCl a b)).filter fun C => C.length = 2) ⊆
      (𝒞.filter fun C => C.length = 2).erase [a, b] := by
    intro C' hC'
    rw [Finset.mem_filter, Finset.mem_image] at hC'
    obtain ⟨⟨C, hC, rfl⟩, hlen⟩ := hC'
    by_cases hCab : C = [a, b]
    · subst hCab
      rw [mergeCl_self] at hlen
      simp at hlen
    · rw [mergeCl_of_ne hCab] at hlen ⊢
      exact Finset.mem_erase.2 ⟨hCab, Finset.mem_filter.2 ⟨hC, hlen⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ < _ := Finset.card_erase_lt_of_mem (Finset.mem_filter.2 ⟨hab, by simp⟩)

/-- The nodes of the merged clusters: all but `b`. -/
private theorem mem_clusterSet_merge (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {w : X} :
    w ∈ clusterSet (𝒞.image (mergeCl a b)) ↔ w ≠ b ∧ w ∈ clusterSet 𝒞 := by
  have hne := ne_of_mem h𝒞 hab
  simp only [mem_clusterSet_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, hw⟩
    refine ⟨fun hwb => ?_, C, hC, mem_of_mem_mergeCl hw⟩
    rw [hwb] at hw
    by_cases hCab : C = [a, b]
    · rw [hCab, mergeCl_self, List.mem_singleton] at hw
      exact hne hw.symm
    · rw [mergeCl_of_ne hCab] at hw
      exact (not_mem_of_ne h𝒞 hab hC hCab).2 hw
  · rintro ⟨hwb, C, hC, hw⟩
    by_cases hCab : C = [a, b]
    · refine ⟨[a], ⟨C, hC, by rw [hCab, mergeCl_self]⟩, ?_⟩
      rw [hCab] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [List.mem_singleton]
      exact hw.resolve_right hwb
    · exact ⟨C, ⟨C, hC, mergeCl_of_ne hCab⟩, hw⟩

/-- The ordering without `b` is an ordering of the nodes of the merged clusters. -/
private theorem isOrdering_merge (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {Θ₀ : List X}
    (h₀ : IsOrdering (clusterSet 𝒞) Θ₀) : IsOrdering (clusterSet (𝒞.image (mergeCl a b))) (Θ₀.erase b) :=
  ⟨h₀.1.erase b, fun w => by rw [h₀.1.mem_erase_iff, h₀.2, mem_clusterSet_merge h𝒞 hab]⟩

/-- The ordering without `b` is compatible with the merged clusters: a cluster other than `[a, b]` does not hold
`b`, and stays a run. -/
private theorem compat_merge (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {Θ₀ : List X}
    (h₀ : IsOrdering (clusterSet 𝒞) Θ₀) (h₀c : IsCompatibleWithClusters 𝒞 Θ₀) :
    IsCompatibleWithClusters (𝒞.image (mergeCl a b)) (Θ₀.erase b) := by
  intro C' hC'
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
  by_cases hCab : C = [a, b]
  · rw [hCab, mergeCl_self]
    left
    rw [List.singleton_infix_iff, h₀.1.mem_erase_iff, h₀.2]
    exact ⟨ne_of_mem h𝒞 hab, mem_clusterSet_iff.2 ⟨[a, b], hab, by simp⟩⟩
  · rw [mergeCl_of_ne hCab]
    have hb := (not_mem_of_ne h𝒞 hab hC hCab).2
    exact (h₀c C hC).imp (fun h => infix_erase h hb) (fun h => infix_erase h (by simpa using hb))

/-- Distinct clusters have distinct sets of nodes. -/
private theorem toFinset_ne (h𝒞 : IsClusterSet 𝒞) {C D : List X} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞) (hCD : C ≠ D) :
    C.toFinset ≠ D.toFinset := by
  intro e
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil C (h𝒞.1 C hC).1
  have : w ∈ D.toFinset := e ▸ List.mem_toFinset.2 hw
  exact h𝒞.2 C hC D hD hCD w hw (List.mem_toFinset.1 this)

/-- **The cluster distances after merging `[a, b]`** with `λ = 1/2` are those before: the distance from the merged
node `a` to a node `v` of another cluster is `(d(a, v) + d(b, v)) / 2`, the average over `[a, b]`. -/
private theorem clusterDist_merge (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {d : X → X → ℝ}
    (hs : ∀ u ∈ clusterSet 𝒞, d u a = d a u ∧ d u b = d b u) {C D : List X} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞) :
    clusterDist (mergeDist (1 / 2) d a b) (mergeCl a b C).toFinset (mergeCl a b D).toFinset =
      clusterDist d C.toFinset D.toFinset := by
  by_cases hCD : C = D
  · subst hCD
    simp [clusterDist]
  have hne := ne_of_mem h𝒞 hab
  have hinj := injOn_mergeCl h𝒞 hab
  unfold clusterDist
  rw [ite_eq_right (toFinset_ne h𝒞 hC hD hCD), ite_eq_right (toFinset_ne (isClusterSet_merge h𝒞)
    (Finset.mem_image_of_mem _ hC) (Finset.mem_image_of_mem _ hD) (fun e => hCD (hinj hC hD e)))]
  by_cases hCab : C = [a, b]
  · subst hCab
    have hDab : D ≠ [a, b] := Ne.symm hCD
    have haD := (not_mem_of_ne h𝒞 hab hD hDab).1
    rw [mergeCl_self, mergeCl_of_ne hDab]
    have e : ∀ v ∈ D.toFinset, mergeDist (1 / 2) d a b a v = 1 / 2 * (d a v + d b v) := by
      intro v hv
      have hva : v ≠ a := fun h => haD (h ▸ List.mem_toFinset.1 hv)
      simp only [mergeDist, ite_true, hva, ite_false]
      ring
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
      Finset.card_singleton, Finset.sum_pair hne, Finset.card_pair hne]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib]
    push_cast
    ring
  by_cases hDab : D = [a, b]
  · subst hDab
    have haC := (not_mem_of_ne h𝒞 hab hC hCab).1
    rw [mergeCl_self, mergeCl_of_ne hCab]
    have e : ∀ u ∈ C.toFinset, mergeDist (1 / 2) d a b u a = 1 / 2 * (d u a + d u b) := by
      intro u hu
      have hua : u ≠ a := fun h => haC (h ▸ List.mem_toFinset.1 hu)
      have hu' : u ∈ clusterSet 𝒞 := mem_clusterSet_iff.2 ⟨C, hC, List.mem_toFinset.1 hu⟩
      simp only [mergeDist, hua, ite_false, ite_true]
      rw [(hs u hu').1, (hs u hu').2]
      ring
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
      Finset.card_singleton, Finset.sum_pair hne, Finset.card_pair hne]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib]
    push_cast
    ring
  have haC := (not_mem_of_ne h𝒞 hab hC hCab).1
  have haD := (not_mem_of_ne h𝒞 hab hD hDab).1
  rw [mergeCl_of_ne hCab, mergeCl_of_ne hDab]
  congr 1
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  have hua : u ≠ a := fun h => haC (h ▸ List.mem_toFinset.1 hu)
  have hva : v ≠ a := fun h => haD (h ▸ List.mem_toFinset.1 hv)
  simp [mergeDist, hua, hva]

/-- **The `Q`-criterion after merging `[a, b]`** with `λ = 1/2` is the `Q`-criterion before. -/
private theorem qCriterion_merge (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {d : X → X → ℝ}
    (hs : ∀ u ∈ clusterSet 𝒞, d u a = d a u ∧ d u b = d b u) {C D : List X} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞) :
    qCriterion (𝒞.image (mergeCl a b)) (mergeDist (1 / 2) d a b) (mergeCl a b C) (mergeCl a b D) =
      qCriterion 𝒞 d C D := by
  rw [qCriterion_image (injOn_mergeCl h𝒞 hab) _ hC hD, clusterDist_merge h𝒞 hab hs hC hD]
  unfold qCriterion
  rw [Finset.sum_congr rfl fun E hE => clusterDist_merge h𝒞 hab hs hC (Finset.mem_of_mem_erase hE),
    Finset.sum_congr rfl fun E hE => clusterDist_merge h𝒞 hab hs hD (Finset.mem_of_mem_erase hE)]

/-- **The ordering of the merged nodes, expanded**: with `a, b` or `b, a` in the place of `a`, an ordering of the
merged nodes compatible with the merged clusters is an ordering of the nodes compatible with the clusters. A cluster
other than `[a, b]` avoids `a`, so it is a run on one side of `a`. -/
private theorem lift (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {L R τ : List X}
    (hΘ' : IsOrdering (clusterSet (𝒞.image (mergeCl a b))) (L ++ a :: R))
    (hΘ'c : IsCompatibleWithClusters (𝒞.image (mergeCl a b)) (L ++ a :: R)) (hτ : τ = [a, b] ∨ τ = [b, a]) :
    IsOrdering (clusterSet 𝒞) (L ++ τ ++ R) ∧ IsCompatibleWithClusters 𝒞 (L ++ τ ++ R) := by
  have hperm : (L ++ τ ++ R).Perm (b :: (L ++ a :: R)) := by
    rcases hτ with rfl | rfl
    · have : L ++ [a, b] ++ R = (L ++ [a]) ++ b :: R := by simp
      rw [this]
      exact List.perm_middle.trans (by simp)
    · have : L ++ [b, a] ++ R = L ++ b :: a :: R := by simp
      rw [this]
      exact List.perm_middle
  have hb : b ∉ L ++ a :: R := fun h => ((mem_clusterSet_merge h𝒞 hab).1 ((hΘ'.2 b).1 h)).1 rfl
  have hbC : b ∈ clusterSet 𝒞 := mem_clusterSet_iff.2 ⟨[a, b], hab, by simp⟩
  refine ⟨⟨hperm.nodup_iff.2 (List.nodup_cons.2 ⟨hb, hΘ'.1⟩), fun w => ?_⟩, fun D hD => ?_⟩
  · rw [hperm.mem_iff, List.mem_cons, hΘ'.2, mem_clusterSet_merge h𝒞 hab]
    constructor
    · rintro (rfl | ⟨-, h⟩)
      · exact hbC
      · exact h
    · intro h
      by_cases hw : w = b
      · exact Or.inl hw
      · exact Or.inr ⟨hw, h⟩
  · by_cases hDab : D = [a, b]
    · subst hDab
      rcases hτ with rfl | rfl
      · exact Or.inl (List.infix_append _ _ _)
      · exact Or.inr (by simpa using List.infix_append L [b, a] R)
    · have haD := (not_mem_of_ne h𝒞 hab hD hDab).1
      have h := hΘ'c _ (Finset.mem_image_of_mem (mergeCl a b) hD)
      rw [mergeCl_of_ne hDab] at h
      exact h.imp (fun h => infix_of_infix_or τ (infix_of_not_mem h haD))
        (fun h => infix_of_infix_or τ (infix_of_not_mem h (by simpa using haD)))

/-- **The selected clusters stay neighbours** in the expanded ordering: if neither is `[a, b]`, their run avoids
`a`; if one of them is `[a, b]`, merged into `[a]`, the other is a run right after or right before `a`, and so right
after or right before `a, b` or `b, a`. -/
private theorem lift_adjacent (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {L R τ : List X}
    (hN : (L ++ a :: R).Nodup) (hτ : τ = [a, b] ∨ τ = [b, a]) {C₁ C₂ : List X} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞)
    (hne : C₁ ≠ C₂) {σ₁' σ₂' : List X} (hσ₁ : σ₁' = mergeCl a b C₁ ∨ σ₁' = (mergeCl a b C₁).reverse)
    (hσ₂ : σ₂' = mergeCl a b C₂ ∨ σ₂' = (mergeCl a b C₂).reverse) (hσ : σ₁' ++ σ₂' <:+: L ++ a :: R) :
    ∃ σ₁ σ₂ : List X, (σ₁ = C₁ ∨ σ₁ = C₁.reverse) ∧ (σ₂ = C₂ ∨ σ₂ = C₂.reverse) ∧ σ₁ ++ σ₂ <:+: L ++ τ ++ R := by
  have hτ' : τ = [a, b] ∨ τ = [a, b].reverse := by simpa using hτ
  have haL : a ∉ L := not_mem_of_nodup_middle hN
  have hnot : ∀ {C σ : List X}, C ∈ 𝒞 → C ≠ [a, b] → (σ = C ∨ σ = C.reverse) → a ∉ σ := by
    intro C σ hC hCab hσ
    have := (not_mem_of_ne h𝒞 hab hC hCab).1
    rcases hσ with rfl | rfl
    · exact this
    · simpa using this
  by_cases hC₁ : C₁ = [a, b]
  · have hC₂ : C₂ ≠ [a, b] := fun e => hne (hC₁.trans e.symm)
    rw [hC₁, mergeCl_self] at hσ₁
    rw [mergeCl_of_ne hC₂] at hσ₂
    obtain rfl : σ₁' = [a] := by rcases hσ₁ with h | h <;> simpa using h
    obtain ⟨s, u, hs⟩ := hσ
    have hs' : s ++ a :: (σ₂' ++ u) = L ++ a :: R := by simpa using hs
    obtain ⟨rfl, rfl⟩ := append_cons_cancel hs' (not_mem_of_nodup_middle (hs' ▸ hN)) haL
    exact ⟨τ, σ₂', hC₁ ▸ hτ', hσ₂, ⟨s, u, by simp⟩⟩
  by_cases hC₂ : C₂ = [a, b]
  · rw [hC₂, mergeCl_self] at hσ₂
    rw [mergeCl_of_ne hC₁] at hσ₁
    obtain rfl : σ₂' = [a] := by rcases hσ₂ with h | h <;> simpa using h
    obtain ⟨s, u, hs⟩ := hσ
    have hs' : (s ++ σ₁') ++ a :: u = L ++ a :: R := by simpa using hs
    obtain ⟨rfl, rfl⟩ := append_cons_cancel hs' (not_mem_of_nodup_middle (hs' ▸ hN)) haL
    exact ⟨σ₁', τ, hσ₁, hC₂ ▸ hτ', ⟨s, u, by simp⟩⟩
  rw [mergeCl_of_ne hC₁] at hσ₁
  rw [mergeCl_of_ne hC₂] at hσ₂
  have ha : a ∉ σ₁' ++ σ₂' := by
    rw [List.mem_append, not_or]
    exact ⟨hnot h₁ hC₁ hσ₁, hnot h₂ hC₂ hσ₂⟩
  exact ⟨σ₁', σ₂', hσ₁, hσ₂, infix_of_infix_or τ (infix_of_not_mem hσ ha)⟩

end Merging

/-- **The clusters of single nodes** (Corollary 4.9 from Theorem 4.8): the clusters are the nodes, their
`Q`-criterion is that of Theorem 4.8 (`qCriterion_singletons`), and Theorem 4.8 makes the nodes of `C₁` and `C₂`
neighbours, in one order or the other; the reversal puts that of `C₁` first. -/
private theorem exists_adjacent_singletons {𝒞 : Finset (List X)} (h1 : ∀ C ∈ 𝒞, C.length = 1) {d : X → X → ℝ}
    {Θ₀ : List X} (h₀ : IsOrdering (clusterSet 𝒞) Θ₀) (h₀d : LCompat Θ₀ d) {C₁ C₂ : List X} (h₁ : C₁ ∈ 𝒞)
    (h₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂)
    (hmin : ∀ D₁ ∈ 𝒞, ∀ D₂ ∈ 𝒞, D₁ ≠ D₂ → qCriterion 𝒞 d C₁ C₂ ≤ qCriterion 𝒞 d D₁ D₂) :
    ∃ Θ : List X, IsOrdering (clusterSet 𝒞) Θ ∧ IsCompatibleWithClusters 𝒞 Θ ∧ LCompat Θ d ∧
      ∃ σ₁ σ₂ : List X, (σ₁ = C₁ ∨ σ₁ = C₁.reverse) ∧ (σ₂ = C₂ ∨ σ₂ = C₂.reverse) ∧ σ₁ ++ σ₂ <:+: Θ := by
  have hsing : ∀ C ∈ 𝒞, ∃ w, C = [w] := fun C hC => List.length_eq_one_iff.1 (h1 C hC)
  have hmem : ∀ w, w ∈ Θ₀ ↔ [w] ∈ 𝒞 := by
    intro w
    rw [h₀.2, mem_clusterSet_iff]
    constructor
    · rintro ⟨C, hC, hw⟩
      obtain ⟨w', rfl⟩ := hsing C hC
      rw [List.mem_singleton] at hw
      rwa [hw]
    · exact fun h => ⟨[w], h, List.mem_singleton_self w⟩
  have he : 𝒞 = Θ₀.toFinset.image fun w => [w] := by
    ext C
    rw [Finset.mem_image]
    constructor
    · intro hC
      obtain ⟨w, rfl⟩ := hsing C hC
      exact ⟨w, List.mem_toFinset.2 ((hmem w).2 hC), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hmem w).1 (List.mem_toFinset.1 hw)
  obtain ⟨x, rfl⟩ := hsing C₁ h₁
  obtain ⟨y, rfl⟩ := hsing C₂ h₂
  have hx := (hmem x).2 h₁
  have hy := (hmem y).2 h₂
  have hxy : x ≠ y := fun e => hne (e ▸ rfl)
  have hz : ∀ w ∈ Θ₀, d w w = 0 := fun w hw => h₀d.zero hw
  have hmin' : ∀ u ∈ Θ₀, ∀ v ∈ Θ₀, u ≠ v → qList Θ₀ d x y ≤ qList Θ₀ d u v := by
    intro u hu v hv huv
    have h := hmin [u] ((hmem u).1 hu) [v] ((hmem v).1 hv) (fun e => huv (List.singleton_injective e))
    rwa [he, qCriterion_singletons h₀.1 hz hx hy hxy, qCriterion_singletons h₀.1 hz hu hv huv] at h
  obtain ⟨Θ, hΘ, hΘm, hΘd, hΘxy⟩ := theorem4_8_list h₀.1 h₀d hx hy hxy hmin'
  have hord : ∀ Θ' : List X, Θ'.Nodup → (∀ w, w ∈ Θ' ↔ w ∈ Θ₀) →
      IsOrdering (clusterSet 𝒞) Θ' ∧ IsCompatibleWithClusters 𝒞 Θ' := by
    intro Θ' hΘ' hm
    refine ⟨⟨hΘ', fun w => (hm w).trans (h₀.2 w)⟩, fun C hC => ?_⟩
    obtain ⟨w, rfl⟩ := hsing C hC
    exact Or.inl (List.singleton_infix_iff _ _ |>.2 ((hm w).2 ((hmem w).2 hC)))
  rcases hΘxy with h | h
  · exact ⟨Θ, (hord Θ hΘ hΘm).1, (hord Θ hΘ hΘm).2, hΘd, [x], [y], Or.inl rfl, Or.inl rfl, h⟩
  · have hm : ∀ w, w ∈ Θ.reverse ↔ w ∈ Θ₀ := fun w => List.mem_reverse.trans (hΘm w)
    have hr := hord Θ.reverse (List.nodup_reverse.2 hΘ) hm
    exact ⟨Θ.reverse, hr.1, hr.2, hΘd.reverse, [x], [y], Or.inl rfl, Or.inl rfl,
      by simpa using List.reverse_infix.2 h⟩

/-- **Corollary 4.9 with Proposition 4.6**: for clusters of at most two nodes, an ordering compatible with the clusters
and with `d`, and two clusters `C₁, C₂` minimizing the `Q`-criterion, there is an ordering of the nodes compatible with
the clusters and with `d` in which `C₁` (in one of its orientations) is followed by `C₂` (in one of its orientations).
The source's argument: the distance between the clusters is circular (Proposition 4.6, by Proposition 4.5 with
`λ = 1/2` once for each cluster of two nodes), `C₁` and `C₂` are neighbours in an ordering of the clusters compatible
with it (Corollary 4.9, by Theorem 4.8), and that ordering lifts to the nodes (Proposition 4.6).

It is organized as one strong induction on the number of clusters of two nodes. If every cluster is a single node,
the `Q`-criterion of the clusters is that of Theorem 4.8 on the nodes, and Theorem 4.8 (`theorem4_8_list`) makes
`C₁` and `C₂` neighbours (`exists_adjacent_singletons`). Otherwise a cluster `[a, b]` is merged into the node `a` at
the distances `(d(a, ·) + d(b, ·)) / 2`, one application of Proposition 4.5 with `λ = 1/2`: by (i) (`prop4_5_i`) the
ordering without `b` is compatible with the new distance, and it is compatible with the merged clusters; the
distances between the merged clusters are those between the clusters, and so is the `Q`-criterion
(`clusterDist_merge`, `qCriterion_merge`). The induction hypothesis gives an ordering of the merged nodes compatible
with the merged clusters and with the new distance, in which the merged `C₁` and `C₂` are neighbours; by (ii)
(`prop4_5_ii`), `a, b` or `b, a` in the place of `a` gives an ordering compatible with `d`, in which the clusters are
runs (`lift`) and `C₁`, `C₂` are neighbours (`lift_adjacent`). -/
theorem exists_adjacent_clusters {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) (h2 : ∀ C ∈ 𝒞, C.length ≤ 2)
    {d : X → X → ℝ} {Θ₀ : List X} (h₀ : IsOrdering (clusterSet 𝒞) Θ₀) (h₀c : IsCompatibleWithClusters 𝒞 Θ₀)
    (h₀d : LCompat Θ₀ d) {C₁ C₂ : List X} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂)
    (hmin : ∀ D₁ ∈ 𝒞, ∀ D₂ ∈ 𝒞, D₁ ≠ D₂ → qCriterion 𝒞 d C₁ C₂ ≤ qCriterion 𝒞 d D₁ D₂) :
    ∃ Θ : List X, IsOrdering (clusterSet 𝒞) Θ ∧ IsCompatibleWithClusters 𝒞 Θ ∧ LCompat Θ d ∧
      ∃ σ₁ σ₂ : List X, (σ₁ = C₁ ∨ σ₁ = C₁.reverse) ∧ (σ₂ = C₂ ∨ σ₂ = C₂.reverse) ∧ σ₁ ++ σ₂ <:+: Θ := by
  obtain ⟨n, hn⟩ : ∃ n, (𝒞.filter fun C => C.length = 2).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing 𝒞 d Θ₀ C₁ C₂ with
  | _ n ih =>
  by_cases hex : ∃ C ∈ 𝒞, C.length = 2
  swap
  · push Not at hex
    refine exists_adjacent_singletons (fun C hC => ?_) h₀ h₀d h₁ h₂ hne hmin
    have := h2 C hC
    have := hex C hC
    have := List.length_pos_of_ne_nil (h𝒞.1 C hC).1
    omega
  obtain ⟨C, hC, hlen⟩ := hex
  obtain ⟨a, b, rfl⟩ : ∃ a b : X, C = [a, b] := by
    match C, hlen with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have hab := hC
  have hs : ∀ u ∈ clusterSet 𝒞, d u a = d a u ∧ d u b = d b u := by
    have ha : a ∈ Θ₀ := (h₀.2 a).2 (mem_clusterSet_iff.2 ⟨[a, b], hab, by simp⟩)
    have hb : b ∈ Θ₀ := (h₀.2 b).2 (mem_clusterSet_iff.2 ⟨[a, b], hab, by simp⟩)
    intro u hu
    have hu' := (h₀.2 u).2 hu
    exact ⟨h₀d.symm hu' ha, h₀d.symm hu' hb⟩
  have hab₀ : [a, b] <:+: Θ₀ ∨ [b, a] <:+: Θ₀ := by simpa using h₀c _ hab
  have hinj := injOn_mergeCl h𝒞 hab
  -- Proposition 4.5 (i) with `λ = 1/2`: merge `[a, b]` into `a`; the `Q`-criterion is kept
  have hmin' : ∀ D₁ ∈ 𝒞.image (mergeCl a b), ∀ D₂ ∈ 𝒞.image (mergeCl a b), D₁ ≠ D₂ →
      qCriterion (𝒞.image (mergeCl a b)) (mergeDist (1 / 2) d a b) (mergeCl a b C₁) (mergeCl a b C₂) ≤
        qCriterion (𝒞.image (mergeCl a b)) (mergeDist (1 / 2) d a b) D₁ D₂ := by
    intro D₁' hD₁' D₂' hD₂' hD
    obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.1 hD₁'
    obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.1 hD₂'
    rw [qCriterion_merge h𝒞 hab hs h₁ h₂, qCriterion_merge h𝒞 hab hs hD₁ hD₂]
    exact hmin D₁ hD₁ D₂ hD₂ (fun e => hD (e ▸ rfl))
  -- the induction hypothesis
  obtain ⟨Θ', hΘ', hΘ'c, hΘ'd, σ₁', σ₂', hσ₁, hσ₂, hσ⟩ := ih _ (hn ▸ card_filter_merge_lt hab)
    (isClusterSet_merge h𝒞) (length_merge_le h2) (isOrdering_merge h𝒞 hab h₀) (compat_merge h𝒞 hab h₀ h₀c)
    (prop4_5_i h₀.1 hab₀ h₀d (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))
    (Finset.mem_image_of_mem _ h₁) (Finset.mem_image_of_mem _ h₂) (fun e => hne (hinj h₁ h₂ e)) hmin' rfl
  -- Proposition 4.5 (ii): `a, b` or `b, a` in the place of `a`
  have hmem : ∀ w, w ∈ Θ' ↔ w ∈ Θ₀ ∧ w ≠ b := fun w => by
    rw [hΘ'.2, mem_clusterSet_merge h𝒞 hab, h₀.2, and_comm]
  obtain ⟨L, R, rfl, hc⟩ := prop4_5_ii h₀.1 hab₀ h₀d (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hΘ'.1 hmem
    hΘ'd
  obtain ⟨τ, hτ, hτc⟩ : ∃ τ : List X, (τ = [a, b] ∨ τ = [b, a]) ∧ LCompat (L ++ τ ++ R) d := by
    rcases hc with hc | hc
    · exact ⟨[a, b], Or.inl rfl, by simpa using hc⟩
    · exact ⟨[b, a], Or.inr rfl, by simpa using hc⟩
  obtain ⟨hord, hcomp⟩ := lift h𝒞 hab hΘ' hΘ'c hτ
  exact ⟨_, hord, hcomp, hτc, lift_adjacent h𝒞 hab hΘ'.1 hτ h₁ h₂ hne hσ₁ hσ₂ hσ⟩

end BMS
