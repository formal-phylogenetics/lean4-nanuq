module

public import Nanuq.External.DressHuson2004.Correctness.Ladder
public import Nanuq.External.DressHuson2004.Correctness.Walks

/-!
# Algorithm 2 and Lemma 1: the path along the outer face

Under the invariant (`Inv`) and the hypotheses of a step (`StepHyp`) for the split `s` with side
`S'(x₁) = {x_p, …, x_q}` (`firstPos`, `lastPos`), the path of Algorithm 2 (`pathDarts`):

* runs along the outer face from `λ(x_p)` to `λ(x_q)`, skipping the edges `f_x` of the taxa between them: it is the
  dart of `f_p`, the darts of the pieces of the outer face from position `p` to position `q` without their edges `f`,
  and the dart of `f_q` (`PathFacts.eq`); this is the source's "By construction, the path `P` runs anticlockwise along
  the frontier of `G`, skipping intermediate leaf edges" (proof of Lemma 1);
* **Lemma 1**: its edges have distinct colours, and its inner edges are coloured by exactly the splits of `T`
  incompatible with `s`, one edge each (`PathFacts.color_nodup`, `PathFacts.color_iff`, `PathFacts.color_mem`,
  `PathFacts.length`). The source's argument: a split `S` coloring two edges of `P` would have
  "`S'(x₁) ⊊ S'_t(x₁)`, contradicting the assumption that the splits in `Σ^I` are listed in increasing size of the split
  parts containing `x₁`". Here: the piece from position `i` to `i + 1` crosses the splits separating `σ i` from
  `σ (i + 1)` (`OuterFace.color_iff`), and a split `t` with interval `[a, b]` is crossed between positions `a - 1, a`
  and `b, b + 1`; both crossings lie between `p` and `q` only if `p < a` and `b < q`, impossible when
  `|S'_t(x₁)| ≥ |S'(x₁)|`; one does exactly when the intervals overlap without nesting, that is when `t` and `s` are
  incompatible;
* satisfies the hypotheses of Algorithm 3 (`PathFacts.ladder`): its inner vertices are distinct, since their sides
  differ by the colours between them (`Sides`);
* the darts strictly between `rev d_j` and `d_{j+1}` at `u_{j+1}` are the skipped edges `f_x` of the taxa strictly
  between `x_p` and `x_q`, each once (`PathFacts.skip`, `PathFacts.aleaf`);
* no other edge at an inner vertex leads to an inner vertex (`PathFacts.chord`): by the sides, it would join two
  consecutive inner vertices and be parallel to an edge of the path.

The walk of `walkDarts` leaves each dart `d` by `rot ^ k (rev d)` for the least `k > 0` outside the skipped darts; on
the outer face `rot (rev d) = face d`, and at a skipped dart `rev (leaf x)`, `rot (rev (leaf x)) = face (leaf x)`, so
the walk follows the outer face, jumping over the pairs `rev (leaf x), leaf x`. It has fewer darts than the counter
`next`, its fuel.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace External.DressHuson2004.CNA

open External.HusonRuppScornavacca2010 (Split)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The facts on the path of Algorithm 2 for the split `s` that the step of the induction uses. `P = [d₀, …, d_g]`,
`p = firstPos σ s`, `q = lastPos σ s`. -/
structure PathFacts (σ : Fin (Fintype.card X) ≃ X) (T : Set (Split X)) (st : State X) (s : Split X)
    (seg : ℕ → List ℕ) : Prop where
  /-- `1 ≤ p < q < n`. -/
  bounds : 1 ≤ firstPos σ s ∧ firstPos σ s < lastPos σ s ∧ lastPos σ s < Fintype.card X
  /-- `S'(x₁) = {x_p, …, x_q}`. -/
  away : ∀ x, x ∈ awaySide σ s ↔ firstPos σ s ≤ External.DressHuson2004.pos σ x ∧
    External.DressHuson2004.pos σ x ≤ lastPos σ s
  /-- The path runs along the outer face, without the edges `f` of the taxa strictly between `x_p` and `x_q`. -/
  eq : pathDarts σ st s = leafAt σ st (firstPos σ s) ::
    ((List.range' (firstPos σ s) (lastPos σ s - firstPos σ s)).flatMap seg ++
      [st.map.rev (leafAt σ st (lastPos σ s))])
  /-- `g = 1 + |{t ∈ T | t incompatible with s}|`. -/
  length : (pathDarts σ st s).length = 2 + {t | t ∈ T ∧ ¬ t.Compatible s}.ncard
  /-- The edges of the path have distinct colours. -/
  color_nodup : ((pathDarts σ st s).map st.color).Nodup
  /-- The inner edges of the path are coloured by splits of `T` incompatible with `s`. -/
  color_iff : ∀ j c, 0 < j → j + 1 < (pathDarts σ st s).length →
    st.color ((pathDarts σ st s).getD j 0) = some c → c ∈ T ∧ ¬ c.Compatible s
  /-- Each split of `T` incompatible with `s` colours an inner edge of the path. -/
  color_mem : ∀ c ∈ T, ¬ c.Compatible s → ∃ j, 0 < j ∧ j + 1 < (pathDarts σ st s).length ∧
    st.color ((pathDarts σ st s).getD j 0) = some c
  /-- The hypotheses of Algorithm 3. -/
  ladder : LadderHyp st.map (pathDarts σ st s) st.next
  /-- The darts strictly between `rev d_j` and `d_{j+1}` are the skipped edges `f_x`, `x_p < x < x_q`. -/
  skip : ∀ j, j + 1 < (pathDarts σ st s).length →
    ∀ k ∈ st.map.rot.between (st.map.rev ((pathDarts σ st s).getD j 0)) ((pathDarts σ st s).getD (j + 1) 0),
      ∃ i, firstPos σ s < i ∧ i < lastPos σ s ∧ k = st.map.rev (leafAt σ st i)
  /-- Each skipped edge `f_x`, `x_p < x < x_q`, is at an inner vertex, strictly between `rev d_j` and `d_{j+1}`. -/
  aleaf : ∀ i, firstPos σ s < i → i < lastPos σ s → ∃ j, j + 1 < (pathDarts σ st s).length ∧
    st.map.rev (leafAt σ st i) ∈
      st.map.rot.between (st.map.rev ((pathDarts σ st s).getD j 0)) ((pathDarts σ st s).getD (j + 1) 0)
  /-- The darts strictly between `d_{j+1}` and `rev d_j` lead to no inner vertex. -/
  chord : ∀ j, j + 1 < (pathDarts σ st s).length →
    ∀ k ∈ st.map.rot.between ((pathDarts σ st s).getD (j + 1) 0) (st.map.rev ((pathDarts σ st s).getD j 0)),
      ∀ i, 0 < i → i < (pathDarts σ st s).length → ¬ st.map.SameVertex (st.map.rev k) ((pathDarts σ st s).getD i 0)

variable {σ : Fin (Fintype.card X) ≃ X} {T : Set (Split X)} {st : State X} {s : Split X}

/-- `walkDarts` follows the steps it takes: if the steps from `d` reach `target` first after `m ≤ fuel` steps, the walk
lists the darts on the way. -/
theorem walkDarts_eq {M : CombinatorialMap ℕ} {skip : Set ℕ} {target : ℕ} (next : ℕ → ℕ)
    (hnext : ∀ d, next d = (M.rot ^ Equiv.Perm.returnTime M.rot skipᶜ (M.rev d)) (M.rev d)) {fuel m : ℕ} {d : ℕ}
    (hm : m ≤ fuel) (htarget : next^[m] d = target) (hfirst : ∀ i < m, next^[i] d ≠ target) :
    walkDarts M skip target fuel d = (List.range (m + 1)).map fun i => next^[i] d := by
  sorry

/-- **Algorithm 2 and Lemma 1** under the invariant: the facts on the path for the split `s`. -/
theorem pathFacts (h3 : 3 ≤ Fintype.card X) (hI : Inv σ T st) (hS : StepHyp σ T s) {seg : ℕ → List ℕ}
    (hseg : OuterFace σ T st seg) : PathFacts σ T st s seg := by
  sorry

end External.DressHuson2004.CNA
