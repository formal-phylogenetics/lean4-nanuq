module

public import Nanuq.External.BryantMoultonSpillner2007.Merge
public import Nanuq.External.BryantMoultonSpillner2007.Theorem48

/-!
# Bryant, Moulton, Spillner 2007: Proposition 4.6 and Corollary 4.9

The selection case of the proof of Theorem 4.2, before Proposition 4.10, for clusters of at most two nodes and an
ordering of the nodes compatible with the clusters and with `d`.

* `BMS.dBar`: the distance `d̄` between the clusters, the average distance between their nodes (the source's `d̄(A, B)`
  of (3), `External.BryantMoulton2004.clusterDist`).
* `BMS.prop4_6`: **Proposition 4.6**, `d̄` is circular, and an ordering of the clusters compatible with `d̄`, each
  cluster read in one of its two orders, is an ordering of the nodes compatible with `d`.
* `BMS.corollary4_9`: **Corollary 4.9**, the two clusters `C₁, C₂` selected by the `Q`-criterion ((3) of the source,
  `External.BryantMoulton2004.qCriterion`) begin an ordering of the clusters compatible with `d̄`.
* `BMS.exists_adjacent_clusters`: the two together, as the proof of Proposition 4.10 uses them: an ordering of the nodes
  compatible with the clusters and with `d` in which `C₁` is followed by `C₂`.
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

/-- A run of `Θ` without `b` is a run of `Θ` with `b` erased. -/
private theorem infix_erase {l Θ : List X} {b : X} (h : l <:+: Θ) (hb : b ∉ l) : l <:+: Θ.erase b := by
  obtain ⟨s, u, rfl⟩ := h
  by_cases hs : b ∈ s
  · rw [List.append_assoc, List.erase_append_left _ hs]
    exact List.infix_append' _ _ _
  · rw [List.append_assoc, List.erase_append_right _ hs, List.erase_append_right _ hb]
    exact List.infix_append' _ _ _

/-! ### Clusters -/

/-- The nodes of the clusters. -/
private theorem mem_clusterSet_iff {𝒞 : Finset (List X)} {w : X} : w ∈ clusterSet 𝒞 ↔ ∃ C ∈ 𝒞, w ∈ C := by
  simp [clusterSet]

/-- The cluster distance between two single nodes is their distance. -/
private theorem clusterDist_singleton (d : X → X → ℝ) {u v : X} (h : u ≠ v) :
    clusterDist d [u].toFinset [v].toFinset = d u v := by
  simp [clusterDist, h]

/-! ### The distance between clusters, and orderings of the clusters -/

/-- **The distance `d̄` between clusters** (Section 4.2): "Note that `d̄` is a distance function defined on the set of
clusters `𝒞`", `d̄(A, B)` of (3) of the source, the average of the distances between the nodes of `A` and those of
`B`, and `0` from a cluster to itself (`External.BryantMoulton2004.clusterDist`). -/
def dBar (d : X → X → ℝ) (C D : List X) : ℝ := clusterDist d C.toFinset D.toFinset

omit [DecidableEq X] in
/-- The distances between the elements of a list mapped by `g`, read on the list. -/
private theorem lcompat_map_iff {Y : Type*} {Θ : List Y} {g : Y → X} {d : X → X → ℝ} :
    LCompat (Θ.map g) d ↔ LCompat Θ (fun u v => d (g u) (g v)) := by
  have e : dl (Θ.map g) d = dl Θ (fun u v => d (g u) (g v)) := by
    funext p q
    unfold dl
    simp only [List.length_map, List.getElem_map]
  unfold LCompat
  rw [List.length_map, e]

omit [DecidableEq X] in
/-- Compatibility with an ordering only reads the distance between its elements. -/
private theorem lcompat_congr {Θ : List X} {d d' : X → X → ℝ} (h : LCompat Θ d)
    (e : ∀ u ∈ Θ, ∀ v ∈ Θ, d' u v = d u v) : LCompat Θ d' := by
  rw [lcompat_iff_kal] at h ⊢
  refine kal_congr h fun p q hp hq => ?_
  rw [dl_eq hp hq, dl_eq hp hq]
  exact e _ (List.getElem_mem hp) _ (List.getElem_mem hq)

/-- A relation between two lists, element by element, relates each element of the first to one of the second. -/
private theorem exists_of_forall₂ {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ x ∈ l₁, ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- A relation between two lists, element by element, implies another one where it does on the second list. -/
private theorem forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (H : ∀ x y, y ∈ l₂ → R x y → S x y) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hr _ ih =>
    exact List.Forall₂.cons (H _ _ List.mem_cons_self hr)
      (ih fun x y hy hxy => H x y (List.mem_cons_of_mem _ hy) hxy)

omit [DecidableEq X] in
/-- The concatenation of the clusters `𝒟`, each in one of its two orders: its nodes are those of the clusters, each
once, and each cluster is a run of it. -/
private theorem flatten_aux {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {τ 𝒟 : List (List X)}
    (hτ : List.Forall₂ (fun t D => t = D ∨ t = D.reverse) τ 𝒟) (h𝒟 : 𝒟.Nodup) (hsub : ∀ D ∈ 𝒟, D ∈ 𝒞) :
    τ.flatten.Nodup ∧ (∀ w, w ∈ τ.flatten ↔ ∃ D ∈ 𝒟, w ∈ D) ∧
      ∀ D ∈ 𝒟, D <:+: τ.flatten ∨ D.reverse <:+: τ.flatten := by
  induction hτ with
  | nil => simp
  | @cons t D τ 𝒟 hr _ ih =>
    rw [List.nodup_cons] at h𝒟
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih h𝒟.2 fun D' hD' => hsub D' (List.mem_cons_of_mem _ hD')
    have hD := hsub D List.mem_cons_self
    have hmt : ∀ w, w ∈ t ↔ w ∈ D := fun w => by rcases hr with rfl | rfl <;> simp
    rw [List.flatten_cons]
    refine ⟨List.nodup_append.2 ⟨?_, ih₁, fun w hw w' hw' e => ?_⟩, fun w => ?_, fun D' hD' => ?_⟩
    · rcases hr with h | h <;> rw [h]
      · exact (h𝒞.1 D hD).2
      · exact List.nodup_reverse.2 (h𝒞.1 D hD).2
    · subst e
      obtain ⟨D', hD', hwD'⟩ := (ih₂ w).1 hw'
      exact h𝒞.2 D hD D' (hsub D' (List.mem_cons_of_mem _ hD')) (fun e => h𝒟.1 (e ▸ hD')) w ((hmt w).1 hw) hwD'
    · rw [List.mem_append, hmt, ih₂]
      simp
    · rcases List.mem_cons.1 hD' with rfl | hD'
      · rcases hr with h | h <;> rw [h]
        · exact Or.inl (List.prefix_append _ _).isInfix
        · exact Or.inr (List.prefix_append _ _).isInfix
      · exact (ih₃ D' hD').imp (fun h => h.trans (List.suffix_append _ _).isInfix)
          (fun h => h.trans (List.suffix_append _ _).isInfix)

/-- **An ordering of the clusters, each cluster in one of its two orders**, is an ordering of the nodes compatible with
the clusters: the ordering `Θ₁, …, Θ_k` of `Y` of Proposition 4.6. -/
private theorem flatten_ordering {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) {𝒟 τ : List (List X)}
    (h𝒟 : IsOrdering 𝒞 𝒟) (hτ : List.Forall₂ (fun t D => t = D ∨ t = D.reverse) τ 𝒟) :
    IsOrdering (clusterSet 𝒞) τ.flatten ∧ IsCompatibleWithClusters 𝒞 τ.flatten := by
  obtain ⟨h₁, h₂, h₃⟩ := flatten_aux h𝒞 hτ h𝒟.1 fun D hD => (h𝒟.2 D).1 hD
  refine ⟨⟨h₁, fun w => ?_⟩, fun C hC => h₃ C ((h𝒟.2 C).2 hC)⟩
  rw [h₂, mem_clusterSet_iff]
  exact ⟨fun ⟨D, hD, hw⟩ => ⟨D, (h𝒟.2 D).1 hD, hw⟩, fun ⟨D, hD, hw⟩ => ⟨D, (h𝒟.2 D).2 hD, hw⟩⟩

/-- Replacing the list `[a]` of `τ` by `ρ` replaces the node `a` by `ρ` in the concatenation, when `a` is in no other
list of `τ`. -/
private theorem flatten_replace {τ : List (List X)} {L R ρ : List X} {a : X} (h : τ.flatten = L ++ a :: R)
    (hN : (L ++ a :: R).Nodup) (hτ : ∀ t ∈ τ, t = [a] ∨ a ∉ t) :
    (τ.map fun t => if t = [a] then ρ else t).flatten = L ++ ρ ++ R := by
  obtain ⟨t, ht, hat⟩ := List.mem_flatten.1 (h ▸ List.mem_append_right L List.mem_cons_self)
  obtain rfl : t = [a] := (hτ t ht).resolve_right (not_not.2 hat)
  obtain ⟨τ₁, τ₂, rfl⟩ := List.append_of_mem ht
  have e : τ₁.flatten ++ a :: τ₂.flatten = L ++ a :: R := by simpa using h
  have hN' := e ▸ hN
  have hout := (List.nodup_cons.1 (List.nodup_middle.1 hN')).1
  obtain ⟨rfl, rfl⟩ := append_cons_cancel e (not_mem_of_nodup_middle hN') (not_mem_of_nodup_middle hN)
  have hid : ∀ τ' : List (List X), a ∉ τ'.flatten → (τ'.map fun t => if t = [a] then ρ else t) = τ' := by
    intro τ' hτ'
    refine (List.map_congr_left fun t ht => ?_).trans (List.map_id τ')
    exact ite_eq_right fun e => hτ' (List.mem_flatten.2 ⟨t, ht, by rw [e]; exact List.mem_singleton_self a⟩)
  rw [List.map_append, List.map_cons, ite_eq_left rfl, hid τ₁ fun h => hout (List.mem_append_left _ h),
    hid τ₂ fun h => hout (List.mem_append_right _ h)]
  simp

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

/-- An ordering of the clusters, merged, is an ordering of the merged clusters. -/
private theorem isOrdering_map_merge (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {𝒟 : List (List X)}
    (h𝒟 : IsOrdering 𝒞 𝒟) : IsOrdering (𝒞.image (mergeCl a b)) (𝒟.map (mergeCl a b)) := by
  refine ⟨h𝒟.1.map_on fun C hC D hD e => injOn_mergeCl h𝒞 hab ((h𝒟.2 C).1 hC) ((h𝒟.2 D).1 hD) e, fun C' => ?_⟩
  simp only [List.mem_map, Finset.mem_image, h𝒟.2]

/-- **The distance `d̄` after merging `[a, b]`** with `λ = 1/2`: an ordering of the clusters is compatible with `d̄`
exactly when the merged ordering is compatible with `d̄` of the merged distance (`clusterDist_merge`). -/
private theorem lcompat_map_merge_iff (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {d : X → X → ℝ}
    (hs : ∀ u ∈ clusterSet 𝒞, d u a = d a u ∧ d u b = d b u) {𝒟 : List (List X)} (h𝒟 : ∀ C ∈ 𝒟, C ∈ 𝒞) :
    LCompat (𝒟.map (mergeCl a b)) (dBar (mergeDist (1 / 2) d a b)) ↔ LCompat 𝒟 (dBar d) := by
  rw [lcompat_map_iff]
  have e : ∀ C ∈ 𝒟, ∀ D ∈ 𝒟, dBar (mergeDist (1 / 2) d a b) (mergeCl a b C) (mergeCl a b D) = dBar d C D :=
    fun C hC D hD => clusterDist_merge h𝒞 hab hs (h𝒟 C hC) (h𝒟 D hD)
  exact ⟨fun h => lcompat_congr h fun C hC D hD => (e C hC D hD).symm, fun h => lcompat_congr h e⟩

/-- The cluster `[a, b]` back from the node `a`; the other clusters are kept. -/
private def unmergeCl (a b : X) (C : List X) : List X := if C = [a] then [a, b] else C

/-- Merging `[a, b]` and back gives each cluster. -/
private theorem unmergeCl_mergeCl (h𝒞 : IsClusterSet 𝒞) (hab : [a, b] ∈ 𝒞) {C : List X} (hC : C ∈ 𝒞) :
    unmergeCl a b (mergeCl a b C) = C := by
  by_cases hCab : C = [a, b]
  · rw [hCab, mergeCl_self]
    exact ite_eq_left rfl
  · rw [mergeCl_of_ne hCab]
    exact ite_eq_right fun e => (not_mem_of_ne h𝒞 hab hC hCab).1 (by rw [e]; exact List.mem_singleton_self a)

end Merging

/-! ### Proposition 4.6 -/

/-- **Proposition 4.6 when every cluster is a single node**: `d̄` is `d` on the nodes. -/
private theorem prop4_6_singletons {𝒞 : Finset (List X)} (hsing : ∀ C ∈ 𝒞, ∃ w, C = [w]) {d : X → X → ℝ}
    {Θ₀ : List X} (h₀ : IsOrdering (clusterSet 𝒞) Θ₀) (h₀d : LCompat Θ₀ d) :
    (∃ 𝒟 : List (List X), IsOrdering 𝒞 𝒟 ∧ LCompat 𝒟 (dBar d)) ∧
      ∀ 𝒟 : List (List X), IsOrdering 𝒞 𝒟 → LCompat 𝒟 (dBar d) →
        ∃ τ : List (List X), List.Forall₂ (fun t D => t = D ∨ t = D.reverse) τ 𝒟 ∧ LCompat τ.flatten d := by
  have hmem : ∀ w, w ∈ Θ₀ ↔ [w] ∈ 𝒞 := by
    intro w
    rw [h₀.2, mem_clusterSet_iff]
    constructor
    · rintro ⟨C, hC, hw⟩
      obtain ⟨w', rfl⟩ := hsing C hC
      rw [List.mem_singleton] at hw
      rwa [hw]
    · exact fun h => ⟨[w], h, List.mem_singleton_self w⟩
  have hd1 : ∀ u ∈ Θ₀, ∀ v ∈ Θ₀, dBar d [u] [v] = d u v := by
    intro u hu v _
    by_cases huv : u = v
    · subst huv
      simp [dBar, clusterDist, h₀d.zero hu]
    · exact clusterDist_singleton d huv
  refine ⟨⟨Θ₀.map fun w => [w], ⟨h₀.1.map fun _ _ e => List.singleton_injective e, fun C => ?_⟩, ?_⟩,
    fun 𝒟 h𝒟 h𝒟d => ⟨𝒟, List.forall₂_same.2 fun _ _ => Or.inl rfl, ?_⟩⟩
  · simp only [List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hmem w).1 hw
    · intro hC
      obtain ⟨w, rfl⟩ := hsing C hC
      exact ⟨w, (hmem w).2 hC, rfl⟩
  · rw [lcompat_map_iff]
    exact lcompat_congr h₀d hd1
  · -- the clusters of `𝒟` are the single nodes of its concatenation
    have hF : ∀ 𝒟' : List (List X), (∀ C ∈ 𝒟', ∃ w, C = [w]) → 𝒟'.flatten.map (fun w => [w]) = 𝒟' := by
      intro 𝒟' h
      induction 𝒟' with
      | nil => rfl
      | cons C 𝒟' ih =>
        obtain ⟨w, rfl⟩ := h C List.mem_cons_self
        simp [ih fun C hC => h C (List.mem_cons_of_mem _ hC)]
    have hΘ : ∀ w ∈ 𝒟.flatten, w ∈ Θ₀ := fun w hw => by
      obtain ⟨C, hC, hwC⟩ := List.mem_flatten.1 hw
      exact (h₀.2 w).2 (mem_clusterSet_iff.2 ⟨C, (h𝒟.2 C).1 hC, hwC⟩)
    rw [← hF 𝒟 fun C hC => hsing C ((h𝒟.2 C).1 hC), lcompat_map_iff] at h𝒟d
    exact lcompat_congr h𝒟d fun u hu v hv => (hd1 u (hΘ u hu) v (hΘ v hv)).symm

/-- **Proposition 4.6**: "The distance function `d̄`, defined on the individual clusters in `𝒞`, is a circular
distance. Moreover, for every ordering `D₁, …, D_k` of `𝒞` that is compatible with `d̄` there exist orderings `Θ_i` of
`D_i`, `i ∈ {1, …, k}`, such that the ordering `Θ₁, …, Θ_k` of `Y` is compatible with distance function `d`", in the
selection case: clusters of at most two nodes, and an ordering `Θ₀` of the nodes compatible with the clusters and with
`d`. That `d̄` is circular reads as an ordering of the clusters compatible with it; the orderings `Θ_i` of a cluster
`D_i` of at most two nodes are `D_i` and its reversal; and `Θ₁, …, Θ_k` is their concatenation, an ordering of the
nodes compatible with the clusters (`flatten_ordering`).

The source's proof: "We use multiple applications of Proposition 4.5, once for each cluster in `𝒞` with two elements,
and with `λ = 1/2` in each case", here an induction on the number of clusters of two nodes. When every cluster is a
single node, `d̄` is `d` on the nodes (`prop4_6_singletons`). Otherwise a cluster `[a, b]` is merged into the node `a`
at the distances `(d(a, ·) + d(b, ·)) / 2`, Proposition 4.5 with `x₁, x₂ = a, b` and `λ = 1/2`: by (i) (`prop4_5_i`)
the ordering `Θ₀` without `b` is compatible with the new distance, and it is compatible with the merged clusters. The
distance `d̄` between the merged clusters is that between the clusters (`clusterDist_merge`), so the orderings of the
clusters compatible with `d̄` are those of the merged clusters (`lcompat_map_merge_iff`), and the induction hypothesis
gives both parts for the merged clusters. In the second part, the concatenation it gives is compatible with the new
distance, and by (ii) (`prop4_5_ii`) the cluster `[a, b]` read as `a, b` or as `b, a` in the place of `a` makes it
compatible with `d` (`flatten_replace`). -/
theorem prop4_6 {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) (h2 : ∀ C ∈ 𝒞, C.length ≤ 2) {d : X → X → ℝ}
    {Θ₀ : List X} (h₀ : IsOrdering (clusterSet 𝒞) Θ₀) (h₀c : IsCompatibleWithClusters 𝒞 Θ₀) (h₀d : LCompat Θ₀ d) :
    (∃ 𝒟 : List (List X), IsOrdering 𝒞 𝒟 ∧ LCompat 𝒟 (dBar d)) ∧
      ∀ 𝒟 : List (List X), IsOrdering 𝒞 𝒟 → LCompat 𝒟 (dBar d) →
        ∃ τ : List (List X), List.Forall₂ (fun t D => t = D ∨ t = D.reverse) τ 𝒟 ∧ LCompat τ.flatten d := by
  obtain ⟨n, hn⟩ : ∃ n, (𝒞.filter fun C => C.length = 2).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing 𝒞 d Θ₀ with
  | _ n ih =>
  by_cases hex : ∃ C ∈ 𝒞, C.length = 2
  swap
  · push Not at hex
    refine prop4_6_singletons (fun C hC => List.length_eq_one_iff.1 ?_) h₀ h₀d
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
  -- Proposition 4.5 (i) with `λ = 1/2`: the cluster `[a, b]` merged into the node `a`
  obtain ⟨ih₁, ih₂⟩ := ih _ (hn ▸ card_filter_merge_lt hab) (isClusterSet_merge h𝒞) (length_merge_le h2)
    (isOrdering_merge h𝒞 hab h₀) (compat_merge h𝒞 hab h₀ h₀c)
    (prop4_5_i h₀.1 hab₀ h₀d (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)) rfl
  have hback : ∀ C' ∈ 𝒞.image (mergeCl a b), mergeCl a b (unmergeCl a b C') = C' := by
    intro C' hC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
    rw [unmergeCl_mergeCl h𝒞 hab hC]
  refine ⟨?_, fun 𝒟 h𝒟 h𝒟d => ?_⟩
  · -- `d̄` is circular: an ordering of the merged clusters, with `[a, b]` back
    obtain ⟨𝒟', h𝒟', h𝒟'd⟩ := ih₁
    have hm' : ∀ C', C' ∈ 𝒟' ↔ C' ∈ 𝒞.image (mergeCl a b) := h𝒟'.2
    have hmap : (𝒟'.map (unmergeCl a b)).map (mergeCl a b) = 𝒟' := by
      rw [List.map_map]
      exact (List.map_congr_left fun C' hC' => hback C' ((hm' C').1 hC')).trans (List.map_id 𝒟')
    have hmem : ∀ C, C ∈ 𝒟'.map (unmergeCl a b) ↔ C ∈ 𝒞 := by
      intro C
      rw [List.mem_map]
      constructor
      · rintro ⟨C', hC', rfl⟩
        obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.1 ((hm' C').1 hC')
        rwa [unmergeCl_mergeCl h𝒞 hab hC₀]
      · intro hC
        exact ⟨mergeCl a b C, (hm' _).2 (Finset.mem_image_of_mem _ hC), unmergeCl_mergeCl h𝒞 hab hC⟩
    refine ⟨_, ⟨h𝒟'.1.map_on fun x hx y hy e => ?_, hmem⟩,
      (lcompat_map_merge_iff h𝒞 hab hs fun C hC => (hmem C).1 hC).1 (by rwa [hmap])⟩
    rw [← hback x ((hm' x).1 hx), ← hback y ((hm' y).1 hy), e]
  · -- an ordering of the clusters compatible with `d̄`, merged, and read back with `a, b` or `b, a` for `a`
    obtain ⟨τ', hτ', hτ'd⟩ := ih₂ _ (isOrdering_map_merge h𝒞 hab h𝒟)
      ((lcompat_map_merge_iff h𝒞 hab hs fun C hC => (h𝒟.2 C).1 hC).2 h𝒟d)
    obtain ⟨hord', -⟩ := flatten_ordering (isClusterSet_merge h𝒞) (isOrdering_map_merge h𝒞 hab h𝒟) hτ'
    have hmem : ∀ w, w ∈ τ'.flatten ↔ w ∈ Θ₀ ∧ w ≠ b := fun w => by
      rw [hord'.2, mem_clusterSet_merge h𝒞 hab, h₀.2, and_comm]
    -- Proposition 4.5 (ii): `a, b` or `b, a` in the place of `a`
    obtain ⟨L, R, hLR, hc⟩ := prop4_5_ii h₀.1 hab₀ h₀d (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hord'.1 hmem
      hτ'd
    obtain ⟨ρ, hρ, hρc⟩ : ∃ ρ : List X, (ρ = [a, b] ∨ ρ = [a, b].reverse) ∧ LCompat (L ++ ρ ++ R) d := by
      rcases hc with hc | hc
      · exact ⟨[a, b], Or.inl rfl, by simpa using hc⟩
      · exact ⟨[b, a], Or.inr rfl, by simpa using hc⟩
    have hτ'2 := List.forall₂_map_right_iff.1 hτ'
    have hshape : ∀ t ∈ τ', t = [a] ∨ a ∉ t := by
      intro t ht
      obtain ⟨D, hD, hr⟩ := exists_of_forall₂ hτ'2 t ht
      by_cases hDab : D = [a, b]
      · rw [hDab, mergeCl_self] at hr
        left
        rcases hr with rfl | rfl <;> rfl
      · rw [mergeCl_of_ne hDab] at hr
        have haD := (not_mem_of_ne h𝒞 hab ((h𝒟.2 D).1 hD) hDab).1
        right
        rcases hr with rfl | rfl
        · exact haD
        · simpa using haD
    refine ⟨τ'.map fun t => if t = [a] then ρ else t, List.forall₂_map_left_iff.2 (forall₂_imp_mem hτ'2
      fun t D hD hr => ?_), ?_⟩
    · by_cases hDab : D = [a, b]
      · rw [hDab, mergeCl_self] at hr
        obtain rfl : t = [a] := by rcases hr with rfl | rfl <;> rfl
        rw [ite_eq_left rfl, hDab]
        exact hρ
      · rw [mergeCl_of_ne hDab] at hr
        have haD := (not_mem_of_ne h𝒞 hab ((h𝒟.2 D).1 hD) hDab).1
        rw [ite_eq_right]
        · exact hr
        · rintro rfl
          rcases hr with h | h
          · exact haD (by rw [← h]; exact List.mem_singleton_self a)
          · exact haD (by rw [← List.mem_reverse, ← h]; exact List.mem_singleton_self a)
    · rw [flatten_replace hLR (hLR ▸ hord'.1) hshape]
      exact hρc

/-! ### Corollary 4.9 -/

/-- The `Q`-criterion of the clusters is that of Theorem 4.8 for `d̄` on an ordering of the clusters: the sums over the
other clusters are those over all the clusters, `d̄` vanishing from a cluster to itself. -/
private theorem qCriterion_eq_qList {𝒞 : Finset (List X)} {𝒟 : List (List X)} (h𝒟 : IsOrdering 𝒞 𝒟)
    (d : X → X → ℝ) (C D : List X) : qCriterion 𝒞 d C D = qList 𝒟 (dBar d) C D := by
  have ht : 𝒟.toFinset = 𝒞 := by
    ext E
    rw [List.mem_toFinset, h𝒟.2]
  have hl : (𝒟.length : ℝ) = 𝒞.card := by rw [← List.toFinset_card_of_nodup h𝒟.1, ht]
  have h0 : ∀ E F : List X, E = F → clusterDist d E.toFinset F.toFinset = 0 := by
    rintro E F rfl
    simp [clusterDist]
  unfold qCriterion qList dBar
  rw [ht, hl]
  congr 1
  · congr 1
    convert Finset.sum_erase (f := fun E => clusterDist d C.toFinset E.toFinset) 𝒞 (h0 C C rfl)
  · convert Finset.sum_erase (f := fun E => clusterDist d D.toFinset E.toFinset) 𝒞 (h0 D D rfl)

/-- **Corollary 4.9**: "Let `C₁` and `C₂` be the two clusters selected in line 17 of procedure FINDORDERING. Then there
exists an ordering `Θ* = D₁, …, D_k` of `𝒞` such that `D₁ = C₁`, `D₂ = C₂` and `d̄` is compatible with `Θ*`", in the
selection case: clusters of at most two nodes, and an ordering `Θ₀` of the nodes compatible with the clusters and with
`d`. The source draws it from Theorem 4.8 ("As a corollary it will follow that there exists an ordering of the
clusters in `𝒞` compatible with `d̄` where `C₁` and `C₂` are adjacent"): `d̄` is circular (Proposition 4.6), the
`Q`-criterion of the clusters is that of Theorem 4.8 for `d̄` on the clusters (`qCriterion_eq_qList`), so Theorem 4.8
(`theorem4_8_list`) makes `C₁` and `C₂` neighbours in an ordering of the clusters compatible with `d̄`; a rotation of
it, or of its reversal, begins with `C₁, C₂`. -/
theorem corollary4_9 {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) (h2 : ∀ C ∈ 𝒞, C.length ≤ 2) {d : X → X → ℝ}
    {Θ₀ : List X} (h₀ : IsOrdering (clusterSet 𝒞) Θ₀) (h₀c : IsCompatibleWithClusters 𝒞 Θ₀) (h₀d : LCompat Θ₀ d)
    {C₁ C₂ : List X} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂)
    (hmin : ∀ D₁ ∈ 𝒞, ∀ D₂ ∈ 𝒞, D₁ ≠ D₂ → qCriterion 𝒞 d C₁ C₂ ≤ qCriterion 𝒞 d D₁ D₂) :
    ∃ 𝒟 : List (List X), IsOrdering 𝒞 (C₁ :: C₂ :: 𝒟) ∧ LCompat (C₁ :: C₂ :: 𝒟) (dBar d) := by
  obtain ⟨𝒟₀, h𝒟₀, h𝒟₀d⟩ := (prop4_6 h𝒞 h2 h₀ h₀c h₀d).1
  have hm : ∀ C, C ∈ 𝒟₀ ↔ C ∈ 𝒞 := h𝒟₀.2
  obtain ⟨Θ, hΘ, hΘm, hΘd, hadj⟩ := theorem4_8_list h𝒟₀.1 h𝒟₀d ((hm C₁).2 h₁) ((hm C₂).2 h₂) hne
    fun D₁ hD₁ D₂ hD₂ hD => by
      rw [← qCriterion_eq_qList h𝒟₀, ← qCriterion_eq_qList h𝒟₀]
      exact hmin D₁ ((hm D₁).1 hD₁) D₂ ((hm D₂).1 hD₂) hD
  -- `C₁, C₂` in this order, in `Θ` or in its reversal
  obtain ⟨Θ', hΘ', hΘ'm, hΘ'd, s, u, rfl⟩ : ∃ Θ' : List (List X), Θ'.Nodup ∧ (∀ C, C ∈ Θ' ↔ C ∈ Θ) ∧
      LCompat Θ' (dBar d) ∧ [C₁, C₂] <:+: Θ' := by
    rcases hadj with h | h
    · exact ⟨Θ, hΘ, fun _ => Iff.rfl, hΘd, h⟩
    · exact ⟨Θ.reverse, List.nodup_reverse.2 hΘ, fun _ => List.mem_reverse, hΘd.reverse,
        by simpa using List.reverse_infix.2 h⟩
  -- the rotation that begins with `C₁, C₂`
  have hr : (s ++ [C₁, C₂] ++ u).rotate s.length = C₁ :: C₂ :: (u ++ s) := by
    rw [List.append_assoc, List.rotate_append_length_eq]
    simp
  refine ⟨u ++ s, ⟨hr ▸ List.nodup_rotate.2 hΘ', fun C => ?_⟩, hr ▸ hΘ'd.rotate _⟩
  rw [← hr, List.mem_rotate, hΘ'm, hΘm, hm]

/-- **Corollary 4.9 and Proposition 4.6 together**, as the proof of Proposition 4.10 uses them: "We already know by
Proposition 4.9 and Proposition 4.6 that there exists an ordering `Θ = y₁, …, yₙ` of `Y` that is compatible with `𝒞`
and `ω` and, in addition, also satisfies one of the following properties" (the source's "Proposition 4.9" being
Corollary 4.9), the properties being that `C₁` is followed by `C₂`. For clusters of at most two nodes, an ordering
compatible with the clusters and with `d`, and two clusters `C₁, C₂` minimizing the `Q`-criterion, there is an
ordering of the nodes compatible with the clusters and with `d` in which `C₁` (in one of its orientations) is
followed by `C₂` (in one of its orientations). Corollary 4.9 gives an ordering `C₁, C₂, D₃, …, D_k` of the clusters
compatible with `d̄`, and Proposition 4.6 orders the nodes of each cluster so that the ordering `Θ₁, Θ₂, …, Θ_k` of
the nodes is compatible with `d`; it is compatible with the clusters (`flatten_ordering`) and begins with `Θ₁, Θ₂`. -/
theorem exists_adjacent_clusters {𝒞 : Finset (List X)} (h𝒞 : IsClusterSet 𝒞) (h2 : ∀ C ∈ 𝒞, C.length ≤ 2)
    {d : X → X → ℝ} {Θ₀ : List X} (h₀ : IsOrdering (clusterSet 𝒞) Θ₀) (h₀c : IsCompatibleWithClusters 𝒞 Θ₀)
    (h₀d : LCompat Θ₀ d) {C₁ C₂ : List X} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂)
    (hmin : ∀ D₁ ∈ 𝒞, ∀ D₂ ∈ 𝒞, D₁ ≠ D₂ → qCriterion 𝒞 d C₁ C₂ ≤ qCriterion 𝒞 d D₁ D₂) :
    ∃ Θ : List X, IsOrdering (clusterSet 𝒞) Θ ∧ IsCompatibleWithClusters 𝒞 Θ ∧ LCompat Θ d ∧
      ∃ σ₁ σ₂ : List X, (σ₁ = C₁ ∨ σ₁ = C₁.reverse) ∧ (σ₂ = C₂ ∨ σ₂ = C₂.reverse) ∧ σ₁ ++ σ₂ <:+: Θ := by
  obtain ⟨𝒟, h𝒟, h𝒟d⟩ := corollary4_9 h𝒞 h2 h₀ h₀c h₀d h₁ h₂ hne hmin
  obtain ⟨τ, hτ, hτd⟩ := (prop4_6 h𝒞 h2 h₀ h₀c h₀d).2 _ h𝒟 h𝒟d
  obtain ⟨hord, hcomp⟩ := flatten_ordering h𝒞 h𝒟 hτ
  obtain ⟨σ₁, τ₁, hσ₁, hτ₁, rfl⟩ := List.forall₂_cons_right_iff.1 hτ
  obtain ⟨σ₂, τ₂, hσ₂, -, rfl⟩ := List.forall₂_cons_right_iff.1 hτ₁
  exact ⟨_, hord, hcomp, hτd, σ₁, σ₂, hσ₁, hσ₂, ⟨[], τ₂.flatten, by simp⟩⟩

end BMS
