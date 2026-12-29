import DPLean.Core.Sensitivity
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Clipping by the batch frequency of the entities: exact sensitivities and the harmonic rule

**The printed statements.** arXiv 2506.08347, version 3 (*Differentially Private Relational Learning with Entity-level Privacy
Guarantees*), Proposition 4.1 and Algorithm 1. A training tuple has one positive edge and `k` negative nodes. One person (a node of the
graph) can be in many tuples of a batch. The gradient of a tuple is clipped to a norm that depends on the largest frequency of its nodes
in the batch. The clip norm is `C / max freq` in Proposition 4.1 and `C / (2 max freq)` in Algorithm 1. For two batches that differ in the
node `u`, Proposition 4.1 says that the sum changes by at most `(1 + |B_-(u)|) C`. Here `|B_-(u)|` is the number of tuples with `u` only
as a negative node. The last comment of Algorithm 1 says "sensitivity C".

**The reading.** The frequencies are computed again in the neighbouring batch. Algorithm 1 reads the frequencies from its batch.

**The result for this reading.** The inequality as printed fails for these parameters: `k = 4` negative nodes, each cap `K ≥ 1` for the
positive degree, each `C > 0`, and arbitrary gradients of the tuples. The paper uses `K = 5` in its experiments, and `K = 5`, `k = 4` as the
default in its Section 5.1.

* `algorithmOne_sixTuples`, `not_algorithmOneSensitivity`: a batch with six tuples. For suitable gradients the output of Algorithm 1
  changes by exactly `3/2 C`.
* `freqClip_threeTuples`, `freqClip_sixTuples`, `not_propositionFourOne`: for the clip norm of Proposition 4.1, three tuples with one
  negative node give the change `3/2 C`, and the six tuples give `3 C`. In both batches `|B_-(u)| = 0`, so the printed bound is `C`.

*The reason.* The removal of a node makes the frequencies of its neighbours smaller. So tuples *without* the removed node can get a larger
clip norm. Then their contribution also changes. The printed proof (Appendix A, equation (4)) has no term for the tuples without `u`.

**What stays valid.** The printed bounds hold if both sums use the clip norms of the original batch (`fixedNorms_change_le`,
`fixedNorms_algorithmOne_le`). These two statements compare two sums. They are not a privacy statement for a mechanism that computes
the clip norms from private data.

**What is not decided here.** This file is only about the sensitivity of the clipped sum before the noise. Corollary 4.1 of the paper is a
Rényi privacy bound for the mechanism with random batches, and Section 5.1 converts it to `(ε, δ)`. This file proves nothing about these two
guarantees. A large change for one pair of batches does not decide them, because the batch is random. Numerical, not in Lean: for `K = 5`,
`k = 4` and arbitrary gradients, a valid batch with ten tuples gives the change `7/4 C` for Algorithm 1. This is also a statement about the
sensitivity only.

## The general setting

A batch `S` is a finite set of records. The record `e` has a finite set `own e` of entities, for example patients, clinicians or users.
`freq own S x` is the number of records of `S` with the entity `x`. A *rule* `w` gives each multiset of frequencies a real number. The
record `e` is clipped to the norm `C * w (freqs own S e)`, and `clippedSum` is the sum of the clipped vectors. The neighbour batch is
`removeEntity own S u`: *all* records of the entity `u` are removed, and the frequencies are computed again. `r` is the number of entities
of one record. `K` is the largest permitted frequency, for all positions of an entity together. The vectors are arbitrary elements of a real normed space.

`removalChanges E r K w C` is the set of all changes, over all batches with exactly `r` entities in each record and with frequencies at
most `K`. The upper bounds also hold for records with fewer than `r` entities.

Notation: `H_n = 1 + 1/2 + ... + 1/n` (`harm n`), `M` is the largest frequency in a record, `t` is the number of its entities with a
frequency of at least two.

## The results

All results of this section are for `r ≥ 2`, `K ≥ 1` and `C ≥ 0`. The exact values and the optimality need a space `E` with a nonzero
vector. The table gives the factors in front of `C`. The optimality compares the rules at `C = 1`.

| Rule | Clip norm, factor of `C` | Largest change, factor of `C` | Theorem |
|---|---|---|---|
| `maxRule` | `1 / M` | `1 + K (r - 1) / 2`, for `K ≥ 2` | `maxRule_isGreatest` |
| `halfMaxRule` | `1 / (2 M)` | half of this value; `27/4` for `r = 6`, `K = 5` (removal only, `K` bounds the total frequency) | `halfMaxRule_isGreatest`, `halfMaxRule_six_five` |
| `mixRule 0` (constant) | `1 / K` | `1` | `mixRule_zero`, `mixRule_isGreatest` |
| `harmonicRule` | `(1 + (H_(K-1) - H_(M-1) - max (t - 1) 0) / (r - 1)) / K` | `1` | `harmonicRule_isGreatest` |
| `mixRule λ` | `λ * harmonicRule + (1 - λ) / K` | `1`, for `0 ≤ λ ≤ 1` | `mixRule_isGreatest` |

* *Upper bounds* for all batches and all vectors, for the removal of all records of one entity: `harmonicRule_change_le`,
  `maxRule_change_le`, `mixRule_change_le`. The harmonic rule is not negative (`harmonicRule_nonneg`). It is `0` for some records, for
  example at the frequencies `(K, 2, ..., 2)` for `K ≥ 2`. `mixRule` with `0 ≤ λ < 1` avoids this: it is at least `(1 - λ) / K`.
* *Optimality.* `IsUnitRule E r K w` says that `w` is not negative and that its largest change is at most `1` for `C = 1`. All comparisons
  are at multisets of exactly `r` frequencies between `1` and `K`.
  - `IsUnitRule.le_harmonicRule_ones`: each such rule is at most the harmonic rule at the frequencies `(a, 1, ..., 1)`.
  - `IsUnitRule.le_harmonicRule`: if it agrees with the harmonic rule at `(1, ..., 1)`, it is at most the harmonic rule at *every* such
    multiset. So the comparison at every vector is only with rules that give isolated records the largest possible weight.
  - `IsUnitRule.le_pair_one`, `IsUnitRule.le_pair`: the same two statements for records with two entities.
  - `IsUnitRule.le_mixRule_ones`: each such rule that is at least `(1 - λ) / K` everywhere is at most `mixRule λ` at `(a, 1, ..., 1)`.
  - `not_exists_largest_unitRule`: for `K ≥ 2` no unit rule is the largest at all frequencies.
* *Removal of one record* in place of one entity: the largest change is `(1 + H_(K-1) / (r - 1)) / K * C` for the harmonic rule
  (`harmonicRule_record_isGreatest`), which is at most `C` (`harmonicRule_record_value_le`). For `maxRule` it is `(r + 1) / 2 * C`
  (`maxRule_record_isGreatest`, for `K ≥ 2`).

*Comparison at the same noise.* Divide each rule by its largest change. Then `maxRule` gives each record a smaller clip norm than the
constant rule, for `r ≥ 3` and `K ≥ 2` (`maxRule_calibrated_lt`). For `r = 6` and `K = 5`, a record with the frequencies `(1, ..., 1)` gets `17/60`
from the harmonic rule, `1/5` from the constant rule, and `2/27` from the calibrated `maxRule` (`isolated_six_five`).

## The proof

*From vectors to weights.* A change of the clip norm from `a` to `b` moves a clipped vector by at most `|a - b|`, with equality for long
vectors. So for a fixed batch the largest change is `C * weightChange w own S S'` (`norm_clippedSum_sub_le`, `exists_gradient_change_eq`).

*Upper bounds.* A record that stays pays for each of its entities `x`. The frequency `f'_x` after the removal is the number of the records
that stay and contain `x`. So `x` pays at most `f'_x` times the difference of one record. For the harmonic rule this is at most the number
`c_x` of the removed records with `x`, because `n (H_(n+c-1) - H_(n-1)) ≤ c` (`mul_harm_sub_le`). Then the sum over `x` is written as a
sum over the removed records (`sum_charge_le`). A removed record with entities of high frequency has a small weight, and this pays the
cost.

*Lower bounds and optimality.* One tree family is sufficient (`treeOwn`, `weightChange_tree`). The root entity is in `K` records. Its
neighbour number `j` in a record has the frequency `f j`. The other entities of the next records have the frequencies `b j`. For a rule
with largest change at most `1` this gives `IsUnitRule.tree_le`. The optimality statements are sums of these inequalities.

## Modelling choices for the printed statements

| Item | Printed | Here |
|---|---|---|
| Tuple | a positive edge and `k` negative edges | `EdgeTuple V k`: two nodes and `k` negative nodes |
| Batch | a set of tuples | a finite set `S` of indices and a map `T` to tuples |
| Frequency | number of tuples of the batch that contain the node | `freq` with the entities `EdgeTuple.nodes` |
| Neighbour | tuples with `u` in the positive edge are deleted; in the other tuples `u` is replaced by another node | `NodeNeighbour` |
| Constraints | positive degree at most `K` (so the frequency of a node is at most `K + 1`); negative nodes are drawn without replacement | `ValidBatch`, for both batches: also different positive edges, and `k + 2` different nodes in each tuple |
| Gradient | the gradient of the loss of one tuple | an arbitrary function of the tuple |
| Bounds | Proposition 4.1; the comment in Algorithm 1 | `PropositionFourOne`, `AlgorithmOneSensitivity` |

The constraints make the class of batches smaller. So they make the two negative statements stronger. In the examples the removed node is
not a negative node, so no tuple is replaced. `EdgeTuple` does not record which end of the positive edge a negative node is joined to. The
frequencies do not depend on this choice.

## Limits

* The gradients are arbitrary vectors. The file does not show that a given loss function gives the vectors of the examples.
* The bound `K` must hold in the batch. How to enforce it is a separate stability question.
* The file computes the exact value for the removal of all records of one entity, and for the removal of one record. The bounds `C` for
  `harmonicRule` and `mixRule` are for removal only. They do not hold for the relation of the paper: there a tuple with a replaced negative
  node stays in the batch, and both its old and its new gradient count. For `K = 5` and `k = 4`, the harmonic rule with the cap `K + 1 = 6`
  changes the sum by `1.243 C` in one valid batch, and Algorithm 1 changes by `29/4 C` in a valid batch with 31 tuples (numerical, not in
  Lean). So `C` is not a global sensitivity bound for the harmonic rule under that relation. The exact value for it is not in this file.
* The optimality is about symmetric rules: `w` is a function of the multiset of the frequencies.
* The file has no statement about sampling, noise or a privacy budget.

## Earlier work

* KNOWN: weights that depend on the degrees, for node privacy (arXiv 1905.10477) and for the privacy of one edge (wPINQ, arXiv 1203.3453;
  it uses the weight `1 / max degree` for triangles). Degree-dependent weights that are computed again for the neighbour data set, for
  another problem: arXiv 2502.08878. Records with several users, also with a public incidence structure: arXiv 2503.03622. Bounds on the
  contributions of records with several owners: arXiv 2507.23432. The constant rule `1 / K` is usual contribution bounding.
  The paper names more general functions of the frequency as future work (Appendix F).
* NOT FOUND: the exact values, the harmonic rule, its optimality for isolated records, and a public report of the gap in the printed bound. We searched arXiv
  and the web. We could not check the list of citing papers completely.
-/

open Finset

namespace DPLean
namespace FrequencyClipping

section Defs

variable {ι V : Type*} [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The frequency of the entity `x` in the batch `S`: the number of records of `S` that have `x`. -/
def freq (own : ι → Finset V) (S : Finset ι) (x : V) : ℕ := #{e ∈ S | x ∈ own e}

/-- The frequencies of the entities of the record `e` in the batch `S`. -/
def freqs (own : ι → Finset V) (S : Finset ι) (e : ι) : Multiset ℕ := (own e).val.map (freq own S)

/-- The neighbour batch: all records of the entity `u` are removed. -/
def removeEntity (own : ι → Finset V) (S : Finset ι) (u : V) : Finset ι := {e ∈ S | u ∉ own e}

/-- The sum of the clipped vectors. The clip norm of the record `e` is `C` times the value of the rule `w` at the frequencies of its
entities in the batch `S`. So the clip norms are computed again for each batch. -/
noncomputable def clippedSum (w : Multiset ℕ → ℝ) (C : ℝ) (own : ι → Finset V) (g : ι → E) (S : Finset ι) : E :=
  ∑ e ∈ S, clip (C * w (freqs own S e)) (g e)

/-- The change of the clip norms from the batch `S` to the smaller batch `S'`, for `C = 1`: the clip norms of the removed records, and the
differences for the records that stay. -/
noncomputable def weightChange [DecidableEq ι] (w : Multiset ℕ → ℝ) (own : ι → Finset V) (S S' : Finset ι) : ℝ :=
  ∑ e ∈ S \ S', w (freqs own S e) + ∑ e ∈ S', |w (freqs own S e) - w (freqs own S' e)|

end Defs

section Clip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two clip norms `a` and `b` move one vector by at most `|a - b|`. -/
theorem norm_clip_sub_clip_radius_le (a b : ℝ) (x : E) : ‖clip a x - clip b x‖ ≤ |a - b| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold clip
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have h : |min 1 (a / ‖x‖) - min 1 (b / ‖x‖)| ≤ |a / ‖x‖ - b / ‖x‖| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp
  calc _ ≤ |a / ‖x‖ - b / ‖x‖| * ‖x‖ := by gcongr
    _ = |a - b| := by
      rw [← sub_div, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

/-- A long multiple of a unit vector is clipped to the length `a`. -/
theorem clip_smul_of_le {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) {v : E} (hv : ‖v‖ = 1) :
    clip a (t • v) = a • v := by
  have ht : 0 ≤ t := ha.trans hat
  unfold clip
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht, smul_smul]
  rcases ht.eq_or_lt with h0 | h0
  · have : a = 0 := le_antisymm (h0 ▸ hat) ha
    simp [this, ← h0]
  · rw [min_eq_right ((div_le_one h0).2 hat), div_mul_cancel₀ _ h0.ne']

theorem clip_neg_eq (a : ℝ) (x : E) : clip a (-x) = -clip a x := by simp [clip]

end Clip

section Change

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The change of the clipped sum is at most `C` times the change of the clip norms, for all vectors. -/
theorem norm_clippedSum_sub_le {w : Multiset ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) {own : ι → Finset V} (g : ι → E)
    {S S' : Finset ι} (hS : S' ⊆ S) (hw : ∀ e ∈ S, 0 ≤ w (freqs own S e)) :
    ‖clippedSum w C own g S - clippedSum w C own g S'‖ ≤ C * weightChange w own S S' := by
  have h : clippedSum w C own g S - clippedSum w C own g S'
      = ∑ e ∈ S \ S', clip (C * w (freqs own S e)) (g e)
        + ∑ e ∈ S', (clip (C * w (freqs own S e)) (g e) - clip (C * w (freqs own S' e)) (g e)) := by
    rw [clippedSum, clippedSum, ← Finset.sum_sdiff hS, Finset.sum_sub_distrib]
    abel
  rw [h, weightChange, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
    exact norm_clip_le (mul_nonneg hC (hw e (Finset.mem_sdiff.1 he).1)) _
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    refine (norm_clip_sub_clip_radius_le _ _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hC]

/-- For each batch there are vectors that attain the bound `norm_clippedSum_sub_le`. -/
theorem exists_gradient_change_eq [Nontrivial E] {w : Multiset ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) {own : ι → Finset V}
    {S S' : Finset ι} (hS : S' ⊆ S) (hw : ∀ e ∈ S, 0 ≤ w (freqs own S e)) (hw' : ∀ e ∈ S', 0 ≤ w (freqs own S' e)) :
    ∃ g : ι → E, ‖clippedSum w C own g S - clippedSum w C own g S'‖ = C * weightChange w own S S' := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  set a : ι → ℝ := fun e => C * w (freqs own S e) with ha
  set b : ι → ℝ := fun e => C * w (freqs own S' e) with hb
  let g : ι → E := fun e => if e ∈ S' then (if b e ≤ a e then a e • v else -(b e • v)) else a e • v
  refine ⟨g, ?_⟩
  have h1 : ∀ e ∈ S \ S', clip (a e) (g e) = a e • v := fun e he => by
    have he := Finset.mem_sdiff.1 he
    simp only [g, he.2, ite_false]
    exact clip_smul_of_le (mul_nonneg hC (hw e he.1)) le_rfl hv
  have h2 : ∀ e ∈ S', clip (a e) (g e) - clip (b e) (g e) = |a e - b e| • v := fun e he => by
    have ha0 : 0 ≤ a e := mul_nonneg hC (hw e (hS he))
    have hb0 : 0 ≤ b e := mul_nonneg hC (hw' e he)
    simp only [g, he, ite_true]
    split_ifs with hab
    · rw [clip_smul_of_le ha0 le_rfl hv, clip_smul_of_le hb0 hab hv, ← sub_smul, abs_of_nonneg (sub_nonneg.2 hab)]
    · rw [not_le] at hab
      rw [clip_neg_eq, clip_neg_eq, clip_smul_of_le ha0 hab.le hv, clip_smul_of_le hb0 le_rfl hv, abs_of_neg (sub_neg.2 hab),
        ← neg_smul, ← neg_smul, ← sub_smul]
      congr 1
      ring
  have h : clippedSum w C own g S - clippedSum w C own g S' = (C * weightChange w own S S') • v := by
    have h0 : clippedSum w C own g S - clippedSum w C own g S'
        = ∑ e ∈ S \ S', clip (a e) (g e) + ∑ e ∈ S', (clip (a e) (g e) - clip (b e) (g e)) := by
      rw [clippedSum, clippedSum, ← Finset.sum_sdiff hS, Finset.sum_sub_distrib]
      abel
    rw [h0, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_smul, ← Finset.sum_smul, ← add_smul,
      weightChange, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ha, hb, ← mul_sub, abs_mul, abs_of_nonneg hC]
  rw [h, norm_smul, hv, mul_one, Real.norm_of_nonneg]
  refine mul_nonneg hC (add_nonneg (Finset.sum_nonneg fun e he => hw e (Finset.mem_sdiff.1 he).1)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

end Change

section Counting

variable {ι V : Type*} [DecidableEq V] {own : ι → Finset V}

theorem freq_mono {S S' : Finset ι} (hS : S' ⊆ S) (x : V) : freq own S' x ≤ freq own S x :=
  Finset.card_le_card (Finset.filter_subset_filter _ hS)

theorem freq_pos {S : Finset ι} {e : ι} (he : e ∈ S) {x : V} (hx : x ∈ own e) : 1 ≤ freq own S x :=
  Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hx⟩⟩

theorem freq_removeEntity_self (S : Finset ι) (u : V) : freq own (removeEntity own S u) u = 0 := by
  unfold freq removeEntity
  rw [Finset.card_eq_zero, Finset.filter_filter]
  exact Finset.filter_eq_empty_iff.2 fun e _ h => h.1 h.2

theorem removeEntity_subset (S : Finset ι) (u : V) : removeEntity own S u ⊆ S := Finset.filter_subset _ _

/-- Double counting: a sum over the pairs of a record of `A` and one of its entities. -/
theorem sum_sum_own (A : Finset ι) {X : Finset V} (hX : ∀ e ∈ A, own e ⊆ X) (φ : V → ℝ) :
    ∑ e ∈ A, ∑ x ∈ own e, φ x = ∑ x ∈ X, (freq own A x : ℝ) * φ x := by
  rw [Finset.sum_comm' (t' := X) (s' := fun x => {e ∈ A | x ∈ own e})]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, freq]
  · intro e x
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, hX e h.1 h.2⟩, fun h => h.1⟩

theorem sup_freqs (S : Finset ι) (e : ι) : (freqs own S e).sup = (own e).sup (freq own S) := rfl

theorem countP_freqs (S : Finset ι) (e : ι) :
    ((freqs own S e).countP (2 ≤ ·) : ℝ) = ∑ x ∈ own e, if 2 ≤ freq own S x then (1 : ℝ) else 0 := by
  rw [freqs, Multiset.countP_map, Finset.sum_boole]
  rfl

variable [DecidableEq ι]

theorem freq_sdiff_add {S S' : Finset ι} (hS : S' ⊆ S) (x : V) :
    freq own (S \ S') x + freq own S' x = freq own S x := by
  unfold freq
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.sdiff_disjoint : Disjoint (S \ S') S')),
    ← Finset.filter_union, Finset.sdiff_union_of_subset hS]

theorem mem_sdiff_removeEntity {S : Finset ι} {u : V} {e : ι} :
    e ∈ S \ removeEntity own S u ↔ e ∈ S ∧ u ∈ own e := by
  simp only [removeEntity, Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

theorem card_sdiff_removeEntity (S : Finset ι) (u : V) : #(S \ removeEntity own S u) = freq own S u := by
  unfold freq
  congr 1
  ext e
  rw [mem_sdiff_removeEntity, Finset.mem_filter]

/-- The charging lemma. If each entity `x` can pay `q x` for each record that stays with `p x` for each removed record, the same is true
for the sums. -/
theorem sum_charge_le {S S' : Finset ι} (hS : S' ⊆ S) {q p : V → ℝ}
    (h : ∀ x, (freq own S' x : ℝ) * q x ≤ freq own (S \ S') x * p x) :
    ∑ e ∈ S', ∑ x ∈ own e, q x ≤ ∑ e ∈ S \ S', ∑ x ∈ own e, p x := by
  have hX : ∀ e ∈ S, own e ⊆ S.biUnion own := fun e he => Finset.subset_biUnion_of_mem own he
  rw [sum_sum_own S' (fun e he => hX e (hS he)), sum_sum_own (S \ S') fun e he => hX e (Finset.mem_sdiff.1 he).1]
  exact Finset.sum_le_sum fun x _ => h x

end Counting

section Harmonic

/-- The harmonic number `H_n` as a real number. -/
noncomputable def harm (n : ℕ) : ℝ := ((harmonic n : ℚ) : ℝ)

@[simp] theorem harm_zero : harm 0 = 0 := by simp [harm]

theorem harm_succ (n : ℕ) : harm (n + 1) = harm n + 1 / ((n : ℝ) + 1) := by
  simp only [harm, harmonic_succ]
  push_cast
  rw [one_div]

theorem harm_mono : Monotone harm := monotone_nat_of_le_succ fun n => by
  rw [harm_succ]
  have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem harm_one : harm 1 = 1 := by simpa using harm_succ 0

/-- `n (H_(n+c-1) - H_(n-1)) ≤ c`: the sum has `c` terms, and each term is at most `1 / n`. -/
theorem mul_harm_sub_le (n c : ℕ) : (n : ℝ) * (harm (n + c - 1) - harm (n - 1)) ≤ c := by
  rcases n with _ | n
  · simp
  induction c with
  | zero => simp
  | succ c ih =>
    have e1 : n + 1 + (c + 1) - 1 = (n + c) + 1 := by omega
    have e2 : n + 1 + c - 1 = n + c := by omega
    rw [e1, harm_succ]
    rw [e2] at ih
    have h1 : ((n + 1 : ℕ) : ℝ) * (1 / (((n + c : ℕ) : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ c := c.cast_nonneg
      linarith
    push_cast at ih h1 ⊢
    nlinarith [ih, h1]

/-- `H_(n-1)` minus one for `n ≥ 2`, and zero for `n ≤ 1`. This is the part of the load that only the largest frequency pays. -/
noncomputable def maxLoad (n : ℕ) : ℝ := harm (n - 1) - if 2 ≤ n then 1 else 0

theorem maxLoad_mono : Monotone maxLoad := monotone_nat_of_le_succ fun n => by
  unfold maxLoad
  rcases n with _ | _ | n
  · simp
  · simp [harm_one]
  · have := harm_mono (show n + 1 ≤ n + 2 by omega)
    simp only [show 2 ≤ n + 1 + 1 by omega, show 2 ≤ n + 1 + 1 + 1 by omega, ite_true]
    simpa using this

theorem maxLoad_zero : maxLoad 0 = 0 := by simp [maxLoad]

theorem maxLoad_nonneg (n : ℕ) : 0 ≤ maxLoad n := maxLoad_zero ▸ maxLoad_mono (Nat.zero_le n)

theorem harm_eq_maxLoad_add (n : ℕ) : harm (n - 1) = maxLoad n + if 2 ≤ n then 1 else 0 := by simp [maxLoad]

end Harmonic

section Rules

/-- The rule of Proposition 4.1: one divided by the largest frequency. (It is `0` for a record without entities.) -/
noncomputable def maxRule (m : Multiset ℕ) : ℝ := 1 / (m.sup : ℝ)

/-- **The harmonic rule**: `(1 + (H_(K-1) - H_(M-1) - max (t - 1) 0) / (r - 1)) / K`, where `M` is the largest frequency and `t` is the
number of frequencies that are at least two. The subtraction `t - 1` is the one of the natural numbers. -/
noncomputable def harmonicRule (r K : ℕ) (m : Multiset ℕ) : ℝ :=
  (1 + (harm (K - 1) - harm (m.sup - 1) - ((m.countP (2 ≤ ·) - 1 : ℕ) : ℝ)) / ((r : ℝ) - 1)) / K

/-- The number that the harmonic rule subtracts: `harmonicRule_eq`. -/
noncomputable def load (m : Multiset ℕ) : ℝ := (m.countP (2 ≤ ·) : ℝ) + maxLoad m.sup

theorem load_eq (m : Multiset ℕ) : load m = harm (m.sup - 1) + ((m.countP (2 ≤ ·) - 1 : ℕ) : ℝ) := by
  unfold load maxLoad
  by_cases h : 2 ≤ m.sup
  · have h1 : 1 ≤ m.countP (2 ≤ ·) := by
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Multiset.countP_pos]
      by_contra hc
      push Not at hc
      have : m.sup ≤ 1 := Multiset.sup_le.2 fun a ha => Nat.lt_succ_iff.1 (hc a ha)
      omega
    rw [ite_eq_left h, Nat.cast_sub h1]
    push_cast
    ring
  · have h1 : m.countP (2 ≤ ·) = 0 := by
      rw [Multiset.countP_eq_zero]
      intro a ha h2
      exact h (h2.trans (Multiset.le_sup ha))
    simp [h, h1]

theorem harmonicRule_eq {r K : ℕ} (hr : 2 ≤ r) (m : Multiset ℕ) :
    harmonicRule r K m = ((r : ℝ) - 1 + harm (K - 1) - load m) / (K * ((r : ℝ) - 1)) := by
  have h : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [load_eq, harmonicRule, mul_comm (K : ℝ), ← div_div]
  congr 1
  field_simp
  ring

/-- The load is at most `r - 1 + H_(K-1)`. -/
theorem load_le {r K : ℕ} (hK : 1 ≤ K) {m : Multiset ℕ} (hm : Multiset.card m ≤ r) (hmK : ∀ a ∈ m, a ≤ K)
    (hr : 1 ≤ r) : load m ≤ (r : ℝ) - 1 + harm (K - 1) := by
  have hsup : m.sup ≤ K := Multiset.sup_le.2 hmK
  have hc : (m.countP (2 ≤ ·) : ℝ) ≤ r := by exact_mod_cast (Multiset.countP_le_card _ _).trans hm
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [load_eq]
  have h1 := harm_mono (show m.sup - 1 ≤ K - 1 by omega)
  have h2 : ((m.countP (2 ≤ ·) - 1 : ℕ) : ℝ) ≤ (r : ℝ) - 1 := by
    have : m.countP (2 ≤ ·) - 1 ≤ r - 1 := Nat.sub_le_sub_right ((Multiset.countP_le_card _ _).trans hm) 1
    calc ((m.countP (2 ≤ ·) - 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ = (r : ℝ) - 1 := by push_cast [Nat.cast_sub hr]; ring
  linarith

/-- The harmonic rule is not negative, for at most `r` frequencies that are at most `K`. -/
theorem harmonicRule_nonneg {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) {m : Multiset ℕ} (hm : Multiset.card m ≤ r)
    (hmK : ∀ a ∈ m, a ≤ K) : 0 ≤ harmonicRule r K m := by
  rw [harmonicRule_eq hr]
  have : (2 : ℝ) ≤ r := by exact_mod_cast hr
  refine div_nonneg (sub_nonneg.2 (load_le hK hm hmK (by omega))) (mul_nonneg K.cast_nonneg (by linarith))

theorem maxRule_nonneg (m : Multiset ℕ) : 0 ≤ maxRule m := by unfold maxRule; positivity

variable {ι V : Type*} [DecidableEq V] {own : ι → Finset V}

theorem load_freqs (S : Finset ι) (e : ι) :
    load (freqs own S e) = (∑ x ∈ own e, if 2 ≤ freq own S x then (1 : ℝ) else 0) + maxLoad ((own e).sup (freq own S)) := by
  rw [load, countP_freqs, sup_freqs]

/-- In a smaller batch the load of a record is not larger. -/
theorem load_mono {S S' : Finset ι} (hS : S' ⊆ S) (e : ι) : load (freqs own S' e) ≤ load (freqs own S e) := by
  rw [load_freqs, load_freqs]
  refine add_le_add (Finset.sum_le_sum fun x _ => ?_) (maxLoad_mono (Finset.sup_mono_fun fun x _ => freq_mono hS x))
  have := freq_mono (own := own) hS x
  split_ifs <;> first | omega | norm_num

/-- The load of a record goes down by at most the sum of the differences of the harmonic numbers. -/
theorem load_sub_le {S S' : Finset ι} (hS : S' ⊆ S) (e : ι) :
    load (freqs own S e) - load (freqs own S' e)
      ≤ ∑ x ∈ own e, (harm (freq own S x - 1) - harm (freq own S' x - 1)) := by
  have hex : maxLoad ((own e).sup (freq own S)) - maxLoad ((own e).sup (freq own S'))
      ≤ ∑ x ∈ own e, (maxLoad (freq own S x) - maxLoad (freq own S' x)) := by
    have h0 : ∀ x ∈ own e, 0 ≤ maxLoad (freq own S x) - maxLoad (freq own S' x) := fun x _ =>
      sub_nonneg.2 (maxLoad_mono (freq_mono hS x))
    rcases (own e).eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨x, hx, hxs⟩ := Finset.exists_mem_eq_sup _ h (freq own S)
      rw [hxs]
      refine le_trans ?_ (Finset.single_le_sum h0 hx)
      have := maxLoad_mono (Finset.le_sup (f := freq own S') hx)
      linarith
  rw [load_freqs, load_freqs]
  simp only [harm_eq_maxLoad_add, add_sub_add_comm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib (fun x => if 2 ≤ freq own S x then (1 : ℝ) else 0)]
  linarith

variable [DecidableEq ι]

/-- The records that stay in the batch pay at most one unit for each pair of a removed record and an entity with a frequency of at
least two. -/
theorem sum_load_sub_le {S S' : Finset ι} (hS : S' ⊆ S) :
    ∑ e ∈ S', (load (freqs own S e) - load (freqs own S' e))
      ≤ ∑ e ∈ S \ S', ∑ x ∈ own e, if 2 ≤ freq own S x ∧ freq own S' x ≠ 0 then (1 : ℝ) else 0 := by
  refine (Finset.sum_le_sum fun e _ => load_sub_le hS e).trans (sum_charge_le hS fun x => ?_)
  have h := freq_sdiff_add (own := own) hS x
  have h1 := mul_harm_sub_le (freq own S' x) (freq own (S \ S') x)
  rw [add_comm, h] at h1
  split_ifs with h2
  · simpa using h1
  · rw [mul_zero]
    by_cases h3 : freq own S' x = 0
    · simp [h3]
    · have : freq own (S \ S') x = 0 := by
        by_contra h4
        exact h2 ⟨by omega, h3⟩
      rw [this] at h1
      simpa using h1

/-- The change of the clip norms for the harmonic rule, in terms of the loads. -/
theorem weightChange_harmonicRule {r K : ℕ} (hr : 2 ≤ r) {S S' : Finset ι} (hS : S' ⊆ S) :
    weightChange (harmonicRule r K) own S S'
      = (∑ e ∈ S \ S', ((r : ℝ) - 1 + harm (K - 1) - load (freqs own S e))
        + ∑ e ∈ S', (load (freqs own S e) - load (freqs own S' e))) / (K * ((r : ℝ) - 1)) := by
  have h0 : (0 : ℝ) ≤ K * ((r : ℝ) - 1) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    exact mul_nonneg K.cast_nonneg (by linarith)
  rw [weightChange, add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun e _ => harmonicRule_eq hr _
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [harmonicRule_eq hr, harmonicRule_eq hr, ← sub_div, abs_div, abs_of_nonneg h0, abs_sub_comm, sub_sub_sub_cancel_left,
      abs_of_nonneg (sub_nonneg.2 (load_mono hS e))]

/-- **Upper bound for the harmonic rule**, as a statement about the weights. -/
theorem weightChange_harmonicRule_le {r K : ℕ} (hr : 2 ≤ r) {S : Finset ι} (hK : ∀ x, freq own S x ≤ K) (u : V) :
    weightChange (harmonicRule r K) own S (removeEntity own S u) ≤ 1 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rcases Nat.eq_zero_or_pos K with h0 | hKpos
  · rw [weightChange_harmonicRule hr (removeEntity_subset S u)]
    simp [h0]
  set k := freq own S u with hk
  have hkK : k ≤ K := hK u
  have hpos : (0 : ℝ) < K * ((r : ℝ) - 1) := mul_pos (by exact_mod_cast hKpos) (by linarith)
  rw [weightChange_harmonicRule hr (removeEntity_subset S u), div_le_one hpos]
  have h1 := sum_load_sub_le (own := own) (removeEntity_subset (own := own) S u)
  -- a removed record: its load contains the harmonic number of `k`
  have h2 : ∀ e ∈ S \ removeEntity own S u, ((r : ℝ) - 1 + harm (K - 1) - load (freqs own S e))
      + (∑ x ∈ own e, if 2 ≤ freq own S x ∧ freq own (removeEntity own S u) x ≠ 0 then (1 : ℝ) else 0)
      ≤ (r : ℝ) - 1 + harm (K - 1) - harm (k - 1) := by
    intro e he
    have hu := (mem_sdiff_removeEntity.1 he).2
    have h3 : (∑ x ∈ own e, if 2 ≤ freq own S x ∧ freq own (removeEntity own S u) x ≠ 0 then (1 : ℝ) else 0)
        ≤ (∑ x ∈ own e, if 2 ≤ freq own S x then (1 : ℝ) else 0) - if 2 ≤ k then 1 else 0 := by
      rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hu, freq_removeEntity_self]
      simp only [ne_eq, not_true_eq_false, and_false, ite_false, zero_add, ← hk]
      rw [add_sub_cancel_left]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; tauto)
    have h4 : maxLoad k ≤ maxLoad ((own e).sup (freq own S)) := maxLoad_mono (Finset.le_sup (f := freq own S) hu)
    rw [load_freqs, harm_eq_maxLoad_add k]
    linarith
  have h5 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, Finset.sum_const, card_sdiff_removeEntity, nsmul_eq_mul, ← hk] at h5
  have h6 := mul_harm_sub_le k (K - k)
  rw [Nat.add_sub_cancel' hkK, Nat.cast_sub hkK] at h6
  have h7 : (k : ℝ) ≤ K := by exact_mod_cast hkK
  nlinarith

/-- The max rule: the records that stay in the batch pay at most `1 / f_x` for each pair of a removed record and an entity `x` that stays
in the batch. -/
theorem sum_abs_maxRule_sub_le {S S' : Finset ι} (hS : S' ⊆ S) :
    ∑ e ∈ S', |maxRule (freqs own S e) - maxRule (freqs own S' e)|
      ≤ ∑ e ∈ S \ S', ∑ x ∈ own e, if freq own S' x = 0 then (0 : ℝ) else 1 / freq own S x := by
  refine (Finset.sum_le_sum fun e he => ?_).trans
    (sum_charge_le hS (q := fun x => 1 / (freq own S' x : ℝ) - 1 / freq own S x) fun x => ?_)
  · have h0 : ∀ x ∈ own e, 0 ≤ 1 / (freq own S' x : ℝ) - 1 / freq own S x := fun x hx =>
      sub_nonneg.2 (one_div_le_one_div_of_le (by exact_mod_cast freq_pos he hx) (by exact_mod_cast freq_mono hS x))
    rw [maxRule, maxRule, sup_freqs, sup_freqs]
    rcases (own e).eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨x, hx, hxs⟩ := Finset.exists_mem_eq_sup _ h (freq own S)
      have h3 : freq own S' x ≤ (own e).sup (freq own S') := Finset.le_sup (f := freq own S') hx
      have h4 : (own e).sup (freq own S') ≤ (own e).sup (freq own S) := Finset.sup_mono_fun fun x _ => freq_mono hS x
      have h5 : 1 ≤ freq own S' x := freq_pos he hx
      have h6 : 1 / (((own e).sup (freq own S) : ℕ) : ℝ) ≤ 1 / (((own e).sup (freq own S') : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast h5.trans h3) (by exact_mod_cast h4)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h6)]
      refine le_trans ?_ (Finset.single_le_sum h0 hx)
      rw [hxs]
      exact sub_le_sub_right (one_div_le_one_div_of_le (by exact_mod_cast h5) (by exact_mod_cast h3)) _
  · have h := freq_sdiff_add (own := own) hS x
    split_ifs with h3
    · rw [h3]; simp
    · have h5 : (0 : ℝ) < freq own S' x := by exact_mod_cast Nat.pos_of_ne_zero h3
      have h6 : (0 : ℝ) ≤ freq own (S \ S') x := Nat.cast_nonneg _
      rw [← h]
      push_cast
      refine le_of_eq ?_
      field_simp
      ring

/-- **Upper bound for the max rule**, as a statement about the weights. -/
theorem weightChange_maxRule_le {r K : ℕ} (hr : 1 ≤ r) {S : Finset ι} (ho : ∀ e ∈ S, #(own e) ≤ r)
    (hK : ∀ x, freq own S x ≤ K) (u : V) :
    weightChange maxRule own S (removeEntity own S u) ≤ 1 + K * ((r : ℝ) - 1) / 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set S' := removeEntity own S u with hS'
  have hS : S' ⊆ S := removeEntity_subset S u
  set k := freq own S u with hk
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hK u
  -- the removed records
  have h1 : ∑ e ∈ S \ S', maxRule (freqs own S e) ≤ 1 := by
    have h : ∀ e ∈ S \ S', maxRule (freqs own S e) ≤ 1 / k := fun e he => by
      have he := mem_sdiff_removeEntity.1 he
      have h2 : k ≤ (own e).sup (freq own S) := Finset.le_sup (f := freq own S) he.2
      have h3 : 1 ≤ k := freq_pos he.1 he.2
      rw [maxRule, sup_freqs]
      exact one_div_le_one_div_of_le (by exact_mod_cast h3) (by exact_mod_cast h2)
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_const, card_sdiff_removeEntity, nsmul_eq_mul, ← hk, mul_one_div]
    exact div_self_le_one _
  -- the records that stay: each pair of a removed record and an entity `x ≠ u` pays at most `1 / 2`
  have h2 : ∀ e ∈ S \ S', ∑ x ∈ own e, (if freq own S' x = 0 then (0 : ℝ) else 1 / freq own S x) ≤ ((r : ℝ) - 1) / 2 := by
    intro e he
    have he' := mem_sdiff_removeEntity.1 he
    rw [← Finset.add_sum_erase _ _ he'.2, ite_eq_left (freq_removeEntity_self S u), zero_add]
    have h3 : ∀ x ∈ (own e).erase u, (if freq own S' x = 0 then (0 : ℝ) else 1 / freq own S x) ≤ 1 / 2 := by
      intro x hx
      split_ifs with h4
      · norm_num
      · have h5 := freq_sdiff_add (own := own) hS x
        have h6 : 1 ≤ freq own (S \ S') x := freq_pos he (Finset.mem_of_mem_erase hx)
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ freq own S x))
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem he'.2, Nat.cast_sub (Finset.card_pos.2 ⟨u, he'.2⟩)]
    have : (#(own e) : ℝ) ≤ r := by exact_mod_cast ho e he'.1
    push_cast
    linarith
  have h3 := (sum_abs_maxRule_sub_le (own := own) hS).trans (Finset.sum_le_sum h2)
  rw [Finset.sum_const, card_sdiff_removeEntity, nsmul_eq_mul, ← hk] at h3
  have h4 : (k : ℝ) * (((r : ℝ) - 1) / 2) ≤ K * (((r : ℝ) - 1) / 2) := mul_le_mul_of_nonneg_right hkK (by linarith)
  rw [weightChange]
  linarith

end Rules

section Sets

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of all changes of the clipped sum for the removal of one entity: all finite batches with exactly `r` entities in each record
and with frequencies at most `K`, all entities `u`, and all vectors in `E`. -/
def removalChanges (r K : ℕ) (w : Multiset ℕ → ℝ) (C : ℝ) : Set ℝ :=
  {d | ∃ (ι V : Type) (_ : DecidableEq V) (own : ι → Finset V) (S : Finset ι) (u : V) (g : ι → E),
    (∀ e ∈ S, #(own e) = r) ∧ (∀ x, freq own S x ≤ K) ∧
      d = ‖clippedSum w C own g S - clippedSum w C own g (removeEntity own S u)‖}

/-- The multisets of frequencies that a record can have: `r` numbers between `1` and `K`. -/
def PossibleFreqs (r K : ℕ) (m : Multiset ℕ) : Prop := Multiset.card m = r ∧ ∀ a ∈ m, 1 ≤ a ∧ a ≤ K

variable {E}

theorem possibleFreqs_freqs {ι V : Type*} [DecidableEq V] {own : ι → Finset V} {S : Finset ι} {r K : ℕ}
    (ho : ∀ e ∈ S, #(own e) = r) (hK : ∀ x, freq own S x ≤ K) {e : ι} (he : e ∈ S) :
    PossibleFreqs r K (freqs own S e) := by
  refine ⟨by rw [freqs, Multiset.card_map]; exact ho e he, fun a ha => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  exact ⟨freq_pos he hx, hK x⟩

/-- Each batch gives a change, for suitable vectors. -/
theorem weightChange_mem_removalChanges [Nontrivial E] {r K : ℕ} {w : Multiset ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ m, PossibleFreqs r K m → 0 ≤ w m) {ι V : Type} [DecidableEq ι] [DecidableEq V] {own : ι → Finset V}
    {S : Finset ι} (ho : ∀ e ∈ S, #(own e) = r) (hK : ∀ x, freq own S x ≤ K) (u : V) :
    C * weightChange w own S (removeEntity own S u) ∈ removalChanges E r K w C := by
  have hS := removeEntity_subset (own := own) S u
  obtain ⟨g, hg⟩ := exists_gradient_change_eq (E := E) (w := w) hC hS (fun e he => hw _ (possibleFreqs_freqs ho hK he))
    (fun e he => hw _ (possibleFreqs_freqs (fun e he => ho e (hS he)) (fun x => (freq_mono hS x).trans (hK x)) he))
  exact ⟨ι, V, inferInstance, own, S, u, g, ho, hK, hg.symm⟩

end Sets

section Tree

variable {K s : ℕ} (f b : Fin s → ℕ)

/-- The records of the second level of the tree: `f j - 1` more records for the neighbour number `j` in each record of the root. -/
abbrev MidRec (K : ℕ) {s : ℕ} (f : Fin s → ℕ) : Type := Σ p : Fin K × Fin s, Fin (f p.2 - 1)

/-- The records of the third level of the tree. They only give the frequencies `b l` to the entities of the second level. -/
abbrev LowRec (K : ℕ) {s : ℕ} (f b : Fin s → ℕ) : Type := Σ q : MidRec K f × Fin s, Fin (b q.2 - 1)

/-- The entities of the tree: the root `none`, its neighbours, the other entities of the second level, and the ones of the third level. -/
abbrev TreeEntity (K : ℕ) {s : ℕ} (f b : Fin s → ℕ) : Type :=
  Option ((Fin K × Fin s) ⊕ (MidRec K f × Fin s) ⊕ (LowRec K f b × Fin s))

/-- The records of the tree: `K` records of the root, and two more levels. -/
abbrev TreeRecord (K : ℕ) {s : ℕ} (f b : Fin s → ℕ) : Type := Fin K ⊕ MidRec K f ⊕ LowRec K f b

/-- The entity of a record that is nearest to the root. -/
def treeTop : TreeRecord K f b → TreeEntity K f b
  | .inl _ => none
  | .inr (.inl a) => some (.inl a.1)
  | .inr (.inr d) => some (.inr (.inl d.1))

/-- The other `s` entities of a record. -/
def treeSub : TreeRecord K f b → Fin s → TreeEntity K f b
  | .inl i, j => some (.inl (i, j))
  | .inr (.inl a), j => some (.inr (.inl (a, j)))
  | .inr (.inr d), j => some (.inr (.inr (d, j)))

theorem treeSub_injective (e : TreeRecord K f b) : Function.Injective (treeSub f b e) := by
  rcases e with i | a | d <;> intro j j' h <;> simpa [treeSub] using h

theorem treeTop_ne (e : TreeRecord K f b) (j : Fin s) : treeSub f b e j ≠ treeTop f b e := by
  rcases e with i | a | d <;> simp [treeSub, treeTop]

/-- **The tree.** Each record has `s + 1` entities. -/
def treeOwn (e : TreeRecord K f b) : Finset (TreeEntity K f b) := insert (treeTop f b e) (univ.image (treeSub f b e))

theorem mem_treeOwn {e : TreeRecord K f b} {x : TreeEntity K f b} :
    x ∈ treeOwn f b e ↔ x = treeTop f b e ∨ ∃ j, treeSub f b e j = x := by
  simp [treeOwn]

theorem treeTop_notMem (e : TreeRecord K f b) : treeTop f b e ∉ univ.image (treeSub f b e) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact treeTop_ne f b e

theorem card_treeOwn (e : TreeRecord K f b) : #(treeOwn f b e) = s + 1 := by
  rw [treeOwn, Finset.card_insert_of_notMem (treeTop_notMem f b e), Finset.card_image_of_injective _ (treeSub_injective f b e),
    Finset.card_univ, Fintype.card_fin]

/-- The frequencies of a record of the tree. -/
theorem freqs_treeOwn (S : Finset (TreeRecord K f b)) (e : TreeRecord K f b) :
    freqs (treeOwn f b) S e
      = freq (treeOwn f b) S (treeTop f b e) ::ₘ univ.val.map fun j => freq (treeOwn f b) S (treeSub f b e j) := by
  rw [freqs, treeOwn, Finset.insert_val_of_notMem (treeTop_notMem f b e), Multiset.map_cons,
    Finset.image_val_of_injOn (treeSub_injective f b e).injOn, Multiset.map_map]
  rfl

theorem freq_univ_eq (x : TreeEntity K f b) :
    freq (treeOwn f b) univ x = (∑ i : Fin K, if x ∈ treeOwn f b (.inl i) then 1 else 0)
      + ((∑ a : MidRec K f, if x ∈ treeOwn f b (.inr (.inl a)) then 1 else 0)
        + ∑ d : LowRec K f b, if x ∈ treeOwn f b (.inr (.inr d)) then 1 else 0) := by
  rw [freq, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]

theorem freq_removeEntity_eq (x : TreeEntity K f b) :
    freq (treeOwn f b) (removeEntity (treeOwn f b) univ none) x
      = (∑ a : MidRec K f, if x ∈ treeOwn f b (.inr (.inl a)) then 1 else 0)
        + ∑ d : LowRec K f b, if x ∈ treeOwn f b (.inr (.inr d)) then 1 else 0 := by
  rw [freq, removeEntity, Finset.filter_filter, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin K, (none : TreeEntity K f b) ∈ treeOwn f b (.inl i) := fun i => by simp [mem_treeOwn, treeTop]
  have h2 : ∀ a : MidRec K f, (none : TreeEntity K f b) ∉ treeOwn f b (.inr (.inl a)) := fun i => by
    simp [mem_treeOwn, treeTop, treeSub]
  have h3 : ∀ d : LowRec K f b, (none : TreeEntity K f b) ∉ treeOwn f b (.inr (.inr d)) := fun i => by
    simp [mem_treeOwn, treeTop, treeSub]
  simp [h1, h2, h3]

theorem sum_sigma_fst {α : Type*} [Fintype α] [DecidableEq α] (n : α → ℕ) (p : α) :
    (∑ a : Σ q : α, Fin (n q), if p = a.1 then 1 else 0) = n p := by
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun q _ => show (∑ _y : Fin (n q), if p = q then 1 else 0)
    = if p = q then n q else 0 by split_ifs <;> simp]
  simp

theorem mid_count (p : Fin K × Fin s) :
    ((∑ a : MidRec K f, if (some (.inl p) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inl a)) then 1 else 0)
      + ∑ d : LowRec K f b, if (some (.inl p) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inr d)) then 1 else 0)
      = f p.2 - 1 := by
  have h1 : ∀ a : MidRec K f, (some (.inl p) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inl a)) ↔ p = a.1 := fun a => by
    simp [mem_treeOwn, treeTop, treeSub]
  have h2 : ∀ d : LowRec K f b, ¬ (some (.inl p) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inr d)) := fun d => by
    simp [mem_treeOwn, treeTop, treeSub]
  simp only [h1, h2, ite_false, Finset.sum_const_zero, add_zero]
  exact sum_sigma_fst (fun q : Fin K × Fin s => f q.2 - 1) p

theorem low_count (q : MidRec K f × Fin s) :
    ((∑ a : MidRec K f, if (some (.inr (.inl q)) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inl a)) then 1 else 0)
      + ∑ d : LowRec K f b, if (some (.inr (.inl q)) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inr d)) then 1 else 0)
      = 1 + (b q.2 - 1) := by
  have h1 : ∀ a : MidRec K f, (some (.inr (.inl q)) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inl a)) ↔ q.1 = a := fun a => by
    simp only [mem_treeOwn, treeTop, treeSub, Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ rfl, fun h => ⟨q.2, by rw [← h]⟩⟩
  have h2 : ∀ d : LowRec K f b, (some (.inr (.inl q)) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inr d)) ↔ q = d.1 := fun d => by
    simp [mem_treeOwn, treeTop, treeSub]
  simp only [h1, h2]
  congr 1
  · simp
  · exact sum_sigma_fst (fun q : MidRec K f × Fin s => b q.2 - 1) q

theorem leaf_count (t : LowRec K f b × Fin s) :
    ((∑ a : MidRec K f, if (some (.inr (.inr t)) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inl a)) then 1 else 0)
      + ∑ d : LowRec K f b, if (some (.inr (.inr t)) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inr d)) then 1 else 0)
      = 1 := by
  have h1 : ∀ a : MidRec K f, ¬ (some (.inr (.inr t)) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inl a)) := fun a => by
    simp [mem_treeOwn, treeTop, treeSub]
  have h2 : ∀ d : LowRec K f b, (some (.inr (.inr t)) : TreeEntity K f b) ∈ treeOwn f b (.inr (.inr d)) ↔ t.1 = d := fun d => by
    simp only [mem_treeOwn, treeTop, treeSub, Option.some.injEq, Sum.inr.injEq, reduceCtorEq, false_or]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ rfl, fun h => ⟨t.2, by rw [← h]⟩⟩
  simp only [h1, h2]
  simp

/-- The root has the frequency `K`. -/
theorem freq_tree_none : freq (treeOwn f b) univ (none : TreeEntity K f b) = K := by
  rw [freq_univ_eq]
  have h1 : ∀ i : Fin K, (none : TreeEntity K f b) ∈ treeOwn f b (.inl i) := fun i => by simp [mem_treeOwn, treeTop]
  have h2 : ∀ a : MidRec K f, (none : TreeEntity K f b) ∉ treeOwn f b (.inr (.inl a)) := fun i => by
    simp [mem_treeOwn, treeTop, treeSub]
  have h3 : ∀ d : LowRec K f b, (none : TreeEntity K f b) ∉ treeOwn f b (.inr (.inr d)) := fun i => by
    simp [mem_treeOwn, treeTop, treeSub]
  simp [h1, h2, h3]

/-- The neighbour number `j` of the root has the frequency `f j`. -/
theorem freq_tree_mid (hf : ∀ j, 1 ≤ f j) (p : Fin K × Fin s) :
    freq (treeOwn f b) univ (some (.inl p) : TreeEntity K f b) = f p.2 := by
  rw [freq_univ_eq, mid_count]
  have h1 : ∀ i : Fin K, (some (.inl p) : TreeEntity K f b) ∈ treeOwn f b (.inl i) ↔ p.1 = i := fun i => by
    simp only [mem_treeOwn, treeTop, treeSub, Option.some.injEq, Sum.inl.injEq, reduceCtorEq, false_or]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ rfl, fun h => ⟨p.2, by rw [← h]⟩⟩
  simp only [h1]
  have := hf p.2
  simp
  omega

/-- The removal of the root does not change the other frequencies. -/
theorem freq_tree_other (y) :
    freq (treeOwn f b) univ (some (.inr y) : TreeEntity K f b)
      = freq (treeOwn f b) (removeEntity (treeOwn f b) univ none) (some (.inr y) : TreeEntity K f b) := by
  rw [freq_univ_eq, freq_removeEntity_eq]
  have h1 : ∀ i : Fin K, ¬ (some (.inr y) : TreeEntity K f b) ∈ treeOwn f b (.inl i) := fun i => by
    simp [mem_treeOwn, treeTop, treeSub]
  simp [h1]

/-- The entity number `l` of a record of the second level has the frequency `b l`. -/
theorem freq_tree_low (hb : ∀ j, 1 ≤ b j) (q : MidRec K f × Fin s) :
    freq (treeOwn f b) (removeEntity (treeOwn f b) univ none) (some (.inr (.inl q)) : TreeEntity K f b) = b q.2 := by
  rw [freq_removeEntity_eq, low_count]
  have := hb q.2
  omega

/-- All frequencies of the tree are at most `K`. -/
theorem freq_tree_le (hK : 1 ≤ K) (hf : ∀ j, 1 ≤ f j ∧ f j ≤ K) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ K) (x : TreeEntity K f b) :
    freq (treeOwn f b) univ x ≤ K := by
  rcases x with _ | p | q | t
  · exact (freq_tree_none f b).le
  · rw [freq_tree_mid f b fun j => (hf j).1]
    exact (hf _).2
  · rw [freq_tree_other, freq_tree_low f b fun j => (hb j).1]
    exact (hb _).2
  · rw [freq_tree_other, freq_removeEntity_eq, leaf_count]
    exact hK

/-- **The change of the clip norms in the tree**, for the removal of the root. -/
theorem weightChange_tree (w : Multiset ℕ → ℝ) (hf : ∀ j, 1 ≤ f j) (hb : ∀ j, 1 ≤ b j) :
    weightChange w (treeOwn (K := K) f b) univ (removeEntity (treeOwn f b) univ none)
      = K * w (K ::ₘ univ.val.map f)
        + K * ∑ j, ((f j - 1 : ℕ) : ℝ) * |w (f j ::ₘ univ.val.map b) - w ((f j - 1) ::ₘ univ.val.map b)| := by
  have h1 : ∀ i : Fin K, (none : TreeEntity K f b) ∈ treeOwn f b (.inl i) := fun i => by simp [mem_treeOwn, treeTop]
  have h2 : ∀ a : MidRec K f, (none : TreeEntity K f b) ∉ treeOwn f b (.inr (.inl a)) := fun i => by
    simp [mem_treeOwn, treeTop, treeSub]
  have h3 : ∀ d : LowRec K f b, (none : TreeEntity K f b) ∉ treeOwn f b (.inr (.inr d)) := fun i => by
    simp [mem_treeOwn, treeTop, treeSub]
  have : DecidablePred fun e : TreeRecord K f b => (none : TreeEntity K f b) ∈ treeOwn f b e := fun e => inferInstance
  have e1 : univ \ removeEntity (treeOwn (K := K) f b) univ none
      = univ.filter fun e : TreeRecord K f b => (none : TreeEntity K f b) ∈ treeOwn f b e := by
    ext e
    rw [mem_sdiff_removeEntity]
    simp
  rw [weightChange, e1, removeEntity, Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [h1, h2, h3, ite_true, ite_false, not_true_eq_false, not_false_eq_true, Finset.sum_const_zero, add_zero, zero_add]
  rw [← removeEntity]
  congr 1
  · have : ∀ i : Fin K, freqs (treeOwn f b) univ (.inl i : TreeRecord K f b) = K ::ₘ univ.val.map f := fun i => by
      rw [freqs_treeOwn]
      simp only [treeTop, treeSub]
      rw [freq_tree_none]
      simp only [freq_tree_mid f b hf]
    simp [this]
  · have h4 : ∀ a : MidRec K f, freqs (treeOwn f b) univ (.inr (.inl a) : TreeRecord K f b) = f a.1.2 ::ₘ univ.val.map b :=
      fun a => by
        rw [freqs_treeOwn]
        simp only [treeTop, treeSub]
        rw [freq_tree_mid f b hf]
        simp only [freq_tree_other, freq_tree_low f b hb]
    have h5 : ∀ a : MidRec K f, freqs (treeOwn f b) (removeEntity (treeOwn f b) univ none) (.inr (.inl a) : TreeRecord K f b)
        = (f a.1.2 - 1) ::ₘ univ.val.map b := fun a => by
      rw [freqs_treeOwn]
      simp only [treeTop, treeSub]
      rw [freq_removeEntity_eq, mid_count]
      simp only [freq_tree_low f b hb]
    have h6 : ∀ d : LowRec K f b, freqs (treeOwn f b) univ (.inr (.inr d) : TreeRecord K f b)
        = freqs (treeOwn f b) (removeEntity (treeOwn f b) univ none) (.inr (.inr d) : TreeRecord K f b) := fun d => by
      rw [freqs_treeOwn, freqs_treeOwn]
      simp only [treeTop, treeSub, freq_tree_other]
    simp only [h4, h5, h6, sub_self, abs_zero, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    simp [Finset.mul_sum]

/-- The tree gives an element of `removalChanges`. -/
theorem tree_mem_removalChanges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {w : Multiset ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ m, PossibleFreqs (s + 1) K m → 0 ≤ w m) (hK : 1 ≤ K)
    (hf : ∀ j, 1 ≤ f j ∧ f j ≤ K) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ K) :
    C * (K * w (K ::ₘ univ.val.map f)
        + K * ∑ j, ((f j - 1 : ℕ) : ℝ) * |w (f j ::ₘ univ.val.map b) - w ((f j - 1) ::ₘ univ.val.map b)|)
      ∈ removalChanges E (s + 1) K w C := by
  rw [← weightChange_tree f b w (fun j => (hf j).1) fun j => (hb j).1]
  exact weightChange_mem_removalChanges hC hw (fun e _ => card_treeOwn f b e) (freq_tree_le f b hK hf hb) none

end Tree

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Upper bound for the harmonic rule.** The removal of all records of one entity changes the clipped sum by at most `C`. This holds in
each real normed space, for all vectors `g`, if each record has at most `r` entities and each frequency is at most `K`. -/
theorem harmonicRule_change_le {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) {C : ℝ} (hC : 0 ≤ C) {ι V : Type*} [DecidableEq V]
    (own : ι → Finset V) (g : ι → E) (S : Finset ι) (ho : ∀ e ∈ S, #(own e) ≤ r) (hf : ∀ x, freq own S x ≤ K) (u : V) :
    ‖clippedSum (harmonicRule r K) C own g S - clippedSum (harmonicRule r K) C own g (removeEntity own S u)‖ ≤ C := by
  classical
  refine (norm_clippedSum_sub_le hC g (removeEntity_subset S u) fun e he => harmonicRule_nonneg hr hK ?_ ?_).trans
    (mul_le_of_le_one_right hC (weightChange_harmonicRule_le hr hf u))
  · rw [freqs, Multiset.card_map]
    exact ho e he
  · intro a ha
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
    exact hf x

/-- **Upper bound for the rule `1 / max`.** The removal of all records of one entity changes the clipped sum by at most
`(1 + K (r - 1) / 2) C`. -/
theorem maxRule_change_le {r K : ℕ} (hr : 1 ≤ r) {C : ℝ} (hC : 0 ≤ C) {ι V : Type*} [DecidableEq V]
    (own : ι → Finset V) (g : ι → E) (S : Finset ι) (ho : ∀ e ∈ S, #(own e) ≤ r) (hf : ∀ x, freq own S x ≤ K) (u : V) :
    ‖clippedSum maxRule C own g S - clippedSum maxRule C own g (removeEntity own S u)‖ ≤ (1 + K * ((r : ℝ) - 1) / 2) * C := by
  classical
  refine (norm_clippedSum_sub_le hC g (removeEntity_subset S u) fun e _ => maxRule_nonneg _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (weightChange_maxRule_le hr ho hf u) hC

theorem sup_cons_of_le {a : ℕ} {B : Multiset ℕ} (h : ∀ x ∈ B, x ≤ a) : (a ::ₘ B).sup = a := by
  rw [Multiset.sup_cons]
  exact sup_eq_left.2 (Multiset.sup_le.2 h)

/-- The harmonic rule, if the frequency `a ≥ 2` is the largest one. -/
theorem harmonicRule_cons {s K a : ℕ} {B : Multiset ℕ} (ha : 2 ≤ a) (h : ∀ x ∈ B, x ≤ a) :
    harmonicRule (s + 1) K (a ::ₘ B) = (1 + (harm (K - 1) - harm (a - 1) - (B.countP (2 ≤ ·) : ℝ)) / s) / K := by
  rw [harmonicRule, sup_cons_of_le h, Multiset.countP_cons_of_pos _ ha]
  simp

/-- The harmonic rule at the frequencies `(a, 1, ..., 1)`. -/
theorem harmonicRule_cons_ones {s K a : ℕ} (ha : 1 ≤ a) {B : Multiset ℕ} (h : ∀ x ∈ B, x = 1) :
    harmonicRule (s + 1) K (a ::ₘ B) = (1 + (harm (K - 1) - harm (a - 1)) / s) / K := by
  have hB : B.countP (2 ≤ ·) = 0 := Multiset.countP_eq_zero.2 fun x hx => by rw [h x hx]; norm_num
  have hc : (a ::ₘ B).countP (2 ≤ ·) - 1 = 0 := by
    have := Multiset.countP_cons (2 ≤ ·) a B
    rw [hB] at this
    split_ifs at this <;> omega
  rw [harmonicRule, sup_cons_of_le fun x hx => (h x hx).trans_le ha, hc]
  simp

theorem mem_univ_map {s : ℕ} {f : Fin s → ℕ} {x : ℕ} (hx : x ∈ (univ : Finset (Fin s)).val.map f) : ∃ j, f j = x := by
  obtain ⟨j, -, h⟩ := Multiset.mem_map.1 hx
  exact ⟨j, h⟩

/-- **The exact value for the harmonic rule** is `C`. One entity in `K` records with fresh other entities attains it. -/
theorem harmonicRule_isGreatest [Nontrivial E] {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest (removalChanges E r K (harmonicRule r K) C) C := by
  constructor
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h := tree_mem_removalChanges (E := E) (K := K) (s := s) (fun _ => 1) (fun _ => 1) hC
      (fun m hm => harmonicRule_nonneg hr hK hm.1.le fun a ha => (hm.2 a ha).2) hK (fun _ => ⟨le_rfl, hK⟩) fun _ => ⟨le_rfl, hK⟩
    rw [harmonicRule_cons_ones hK fun x hx => (mem_univ_map hx).elim fun _ h => h.symm] at h
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    simpa [mul_div_cancel₀, hK'] using h
  · rintro d ⟨ι, V, _, own, S, u, g, ho, hf, rfl⟩
    exact harmonicRule_change_le hr hK hC own g S (fun e he => (ho e he).le) hf u

/-- **The exact value for the rule `1 / max`** is `(1 + K (r - 1) / 2) C`, for `K ≥ 2`. It is attained by an entity in `K` records with
fresh other entities, if each of these is in one more record. -/
theorem maxRule_isGreatest [Nontrivial E] {r K : ℕ} (hr : 1 ≤ r) (hK : 2 ≤ K) {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest (removalChanges E r K maxRule C) ((1 + K * ((r : ℝ) - 1) / 2) * C) := by
  constructor
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h := tree_mem_removalChanges (E := E) (K := K) (s := s) (w := maxRule) (fun _ => 2) (fun _ => 1) hC
      (fun m _ => maxRule_nonneg m) (by omega) (fun _ => ⟨by norm_num, hK⟩) fun _ => ⟨le_rfl, by omega⟩
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    have h1 : ∀ x ∈ (univ : Finset (Fin s)).val.map (fun _ => 1), x = 1 := fun x hx => (mem_univ_map hx).elim fun _ h => h.symm
    have e1 : maxRule (K ::ₘ (univ : Finset (Fin s)).val.map fun _ => 2) = 1 / K := by
      rw [maxRule, sup_cons_of_le fun x hx => (mem_univ_map hx).elim fun _ h => h ▸ hK]
    have e2 : maxRule (2 ::ₘ (univ : Finset (Fin s)).val.map fun _ => 1) = 1 / 2 := by
      rw [maxRule, sup_cons_of_le fun x hx => (h1 x hx).trans_le (by norm_num)]
      norm_num
    have e3 : maxRule ((2 - 1) ::ₘ (univ : Finset (Fin s)).val.map fun _ => 1) = 1 := by
      rw [maxRule, sup_cons_of_le fun x hx => (h1 x hx).le]
      norm_num
    rw [e1, e2, e3] at h
    convert h using 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hK',
      show |(1 : ℝ) / 2 - 1| = 1 / 2 by rw [abs_of_neg] <;> norm_num]
    push_cast
    norm_num
    ring
  · rintro d ⟨ι, V, _, own, S, u, g, ho, hf, rfl⟩
    exact maxRule_change_le hr hC own g S (fun e he => (ho e he).le) hf u

end Main

section Optimality

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rule `w` is not negative at the possible frequencies, and its largest change for the removal of one entity is at most `1` for
`C = 1`. -/
structure IsUnitRule (r K : ℕ) (w : Multiset ℕ → ℝ) : Prop where
  nonneg : ∀ m, PossibleFreqs r K m → 0 ≤ w m
  change_le : ∀ d ∈ removalChanges E r K w 1, d ≤ 1

/-- The harmonic rule is a unit rule. -/
theorem harmonicRule_isUnitRule {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) : IsUnitRule E r K (harmonicRule r K) := by
  refine ⟨fun m hm => harmonicRule_nonneg hr hK hm.1.le fun a ha => (hm.2 a ha).2, ?_⟩
  rintro d ⟨ι, V, _, own, S, u, g, ho, hf, rfl⟩
  exact harmonicRule_change_le hr hK zero_le_one own g S (fun e he => (ho e he).le) hf u

variable {E} [Nontrivial E] {s K : ℕ} {w : Multiset ℕ → ℝ}

theorem possibleFreqs_cons {a : ℕ} (ha : 1 ≤ a ∧ a ≤ K) {b : Fin s → ℕ} (hb : ∀ j, 1 ≤ b j ∧ b j ≤ K) :
    PossibleFreqs (s + 1) K (a ::ₘ univ.val.map b) := by
  refine ⟨by simp, fun x hx => ?_⟩
  rcases Multiset.mem_cons.1 hx with rfl | hx
  · exact ha
  · obtain ⟨j, rfl⟩ := mem_univ_map hx
    exact hb j

/-- **The tree inequality** for a unit rule. The root is in `K` records, its neighbours have the frequencies `f`, and the other entities
of the next records have the frequencies `b`. -/
theorem IsUnitRule.tree_le (h : IsUnitRule E (s + 1) K w) (hK : 1 ≤ K) {f b : Fin s → ℕ}
    (hf : ∀ j, 1 ≤ f j ∧ f j ≤ K) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ K) :
    K * w (K ::ₘ univ.val.map f)
      + K * ∑ j, ((f j - 1 : ℕ) : ℝ) * |w (f j ::ₘ univ.val.map b) - w ((f j - 1) ::ₘ univ.val.map b)| ≤ 1 := by
  have := h.change_le _ (tree_mem_removalChanges f b zero_le_one h.nonneg hK hf hb)
  rwa [one_mul] at this

/-- One step: if the largest frequency goes from `n + 1` to `n`, a unit rule `w ≥ c` goes up by at most `(1 - K c) / (n K s)`. -/
theorem IsUnitRule.step_le (h : IsUnitRule E (s + 1) K w) (hs : 1 ≤ s) {c : ℝ}
    (hc : ∀ m, PossibleFreqs (s + 1) K m → c ≤ w m) {b : Fin s → ℕ} (hb : ∀ j, 1 ≤ b j ∧ b j ≤ K) {n : ℕ} (hn : 1 ≤ n)
    (hnK : n + 1 ≤ K) :
    w (n ::ₘ univ.val.map b) ≤ w ((n + 1) ::ₘ univ.val.map b) + (1 - K * c) * (1 / n) / (K * s) := by
  have hK : 1 ≤ K := by omega
  have h1 := h.tree_le hK (f := fun _ => n + 1) (b := b) (fun _ => ⟨by omega, hnK⟩) hb
  have h2 := hc _ (possibleFreqs_cons (K := K) (a := K) ⟨hK, le_rfl⟩ (b := fun _ : Fin s => n + 1) fun _ => ⟨by omega, hnK⟩)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel] at h1
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 := neg_abs_le (w ((n + 1) ::ₘ univ.val.map b) - w (n ::ₘ univ.val.map b))
  set d := w (n ::ₘ univ.val.map b) - w ((n + 1) ::ₘ univ.val.map b) with hd
  have h4 : d ≤ |w ((n + 1) ::ₘ univ.val.map b) - w (n ::ₘ univ.val.map b)| := by linarith
  have h5 : (K * s * n : ℝ) * d ≤ 1 - K * c := by
    have h6 : (K * s * n : ℝ) * d ≤ K * s * n * |w ((n + 1) ::ₘ univ.val.map b) - w (n ::ₘ univ.val.map b)| := by gcongr
    have h7 : (K : ℝ) * c ≤ K * w (K ::ₘ univ.val.map fun _ : Fin s => n + 1) := by gcongr
    nlinarith
  have h8 : d ≤ (1 - K * c) * (1 / n) / (K * s) := by
    rw [mul_one_div, div_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- The sum of the steps from `a` to `n`. -/
theorem IsUnitRule.chain_le (h : IsUnitRule E (s + 1) K w) (hs : 1 ≤ s) {c : ℝ}
    (hc : ∀ m, PossibleFreqs (s + 1) K m → c ≤ w m) {b : Fin s → ℕ} (hb : ∀ j, 1 ≤ b j ∧ b j ≤ K) {a n : ℕ} (ha : 1 ≤ a)
    (han : a ≤ n) (hnK : n ≤ K) :
    w (a ::ₘ univ.val.map b)
      ≤ w (n ::ₘ univ.val.map b) + (1 - K * c) * (harm (n - 1) - harm (a - 1)) / (K * s) := by
  induction n, han using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    have h1 := ih (by omega)
    have h2 := h.step_le hs hc hb (ha.trans han) hnK
    have h3 : harm (n + 1 - 1) = harm (n - 1) + 1 / n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, harm_succ]
      push_cast
      rfl
    rw [h3]
    have h4 : (1 - K * c) * (harm (n - 1) + 1 / n - harm (a - 1)) / (K * s)
        = (1 - K * c) * (harm (n - 1) - harm (a - 1)) / (K * s) + (1 - K * c) * (1 / n) / (K * s) := by ring
    linarith

/-- The mixture of the harmonic rule and the constant rule `1 / K`. For `t ≥ 0`, `r ≥ 2`, `K ≥ 1` and possible frequencies it
is at least `(1 - t) / K` (`le_mixRule`). -/
noncomputable def mixRule (t : ℝ) (r K : ℕ) (m : Multiset ℕ) : ℝ := t * harmonicRule r K m + (1 - t) / K

/-- **The largest value at `(a, 1, ..., 1)` with a floor.** Each unit rule that is at least `(1 - t) / K` everywhere is at most `mixRule t`
at the frequencies `(a, 1, ..., 1)`. At other frequencies such a rule can be larger. -/
theorem IsUnitRule.le_mixRule_ones (h : IsUnitRule E (s + 1) K w) (hs : 1 ≤ s) {t : ℝ}
    (hc : ∀ m, PossibleFreqs (s + 1) K m → (1 - t) / K ≤ w m) {a : ℕ} (ha : 1 ≤ a) (haK : a ≤ K) :
    w (a ::ₘ Multiset.replicate s 1) ≤ mixRule t (s + 1) K (a ::ₘ Multiset.replicate s 1) := by
  have hK : 1 ≤ K := ha.trans haK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have e : Multiset.replicate s 1 = (univ : Finset (Fin s)).val.map fun _ => 1 := by simp
  have h1 : ∀ x ∈ Multiset.replicate s 1, x = 1 := fun x hx => Multiset.eq_of_mem_replicate hx
  rw [mixRule, harmonicRule_cons_ones ha h1, e]
  have h2 := h.tree_le hK (f := fun _ => 1) (b := fun _ => 1) (fun _ => ⟨le_rfl, hK⟩) fun _ => ⟨le_rfl, hK⟩
  have h3 := h.chain_le hs hc (b := fun _ => 1) (fun _ => ⟨le_rfl, hK⟩) ha haK le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at h2
  have h4 : w (K ::ₘ (univ : Finset (Fin s)).val.map fun _ => 1) ≤ 1 / K := by
    rw [le_div_iff₀ hK']; linarith
  refine h3.trans ((add_le_add_left h4 _).trans_eq ?_)
  field_simp
  ring

/-- **Optimality for a record whose other entities have the frequency one.** Each unit rule is at most the harmonic rule at
`(a, 1, ..., 1)`. Here `r = s + 1`. -/
theorem IsUnitRule.le_harmonicRule_ones (h : IsUnitRule E (s + 1) K w) (hs : 1 ≤ s) {a : ℕ} (ha : 1 ≤ a) (haK : a ≤ K) :
    w (a ::ₘ Multiset.replicate s 1) ≤ harmonicRule (s + 1) K (a ::ₘ Multiset.replicate s 1) := by
  have := h.le_mixRule_ones hs (t := 1) (fun m hm => by simpa using h.nonneg m hm) ha haK
  simpa [mixRule] using this

theorem exists_fin_map {B : Multiset ℕ} (hB : Multiset.card B = s) : ∃ b : Fin s → ℕ, univ.val.map b = B := by
  subst hB
  induction B using Quotient.inductionOn with
  | h l => exact ⟨l.get, (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))⟩

/-- **Optimality among the rules that give isolated records the largest weight.** A unit rule that agrees with the harmonic rule at `(1, ..., 1)` is at most the harmonic rule at all
possible frequencies. Here `r = s + 1`. -/
theorem IsUnitRule.le_harmonicRule (h : IsUnitRule E (s + 1) K w) (hs : 1 ≤ s)
    (h1 : w (Multiset.replicate (s + 1) 1) = harmonicRule (s + 1) K (Multiset.replicate (s + 1) 1)) {m : Multiset ℕ}
    (hm : PossibleFreqs (s + 1) K m) : w m ≤ harmonicRule (s + 1) K m := by
  have hnn : ∀ m, PossibleFreqs (s + 1) K m → 0 ≤ w m := h.nonneg
  -- the largest frequency
  obtain ⟨M, hM, hmax⟩ : ∃ M ∈ m, ∀ x ∈ m, x ≤ M := by
    have hne : m.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]
      rintro rfl
      simpa using hm.1
    obtain ⟨M, hM, hx⟩ := m.toFinset.exists_max_image id hne
    exact ⟨M, Multiset.mem_toFinset.1 hM, fun x hx' => hx x (Multiset.mem_toFinset.2 hx')⟩
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hM
  have hMK := hm.2 M hM
  have hK : 1 ≤ K := hMK.1.trans hMK.2
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨b, rfl⟩ := exists_fin_map (s := s) (B := B) (by simpa using hm.1)
  have hb : ∀ j, 1 ≤ b j ∧ b j ≤ K := fun j =>
    hm.2 _ (Multiset.mem_cons_of_mem (Multiset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩))
  have hbM : ∀ x ∈ univ.val.map b, x ≤ M := fun x hx => hmax x (Multiset.mem_cons_of_mem hx)
  rcases hMK.1.eq_or_lt with hM1 | hM2
  · -- all entities are isolated
    have e : M ::ₘ univ.val.map b = Multiset.replicate (s + 1) 1 := by
      refine Multiset.eq_replicate.2 ⟨hm.1, fun x hx => ?_⟩
      have := hmax x hx
      have := (hm.2 x hx).1
      omega
    rw [e, h1]
  -- the differences on the line `(n, 1, ..., 1)` are the ones of the harmonic rule
  have e1 : ∀ n : ℕ, n ::ₘ Multiset.replicate s 1 = n ::ₘ (univ : Finset (Fin s)).val.map fun _ => 1 := fun n => by simp
  have hones : ∀ j : Fin s, 1 ≤ (fun _ : Fin s => 1) j ∧ (fun _ : Fin s => 1) j ≤ K := fun _ => ⟨le_rfl, hK⟩
  have hdiff : ∀ n, 1 ≤ n → n + 1 ≤ K → 1 / (K * s * n : ℝ)
      ≤ w (n ::ₘ univ.val.map fun _ : Fin s => 1) - w ((n + 1) ::ₘ univ.val.map fun _ : Fin s => 1) := by
    intro n hn hnK
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have a1 := h.chain_le hs (c := 0) hnn hones le_rfl hn (by omega : n ≤ K)
    have a2 := h.le_harmonicRule_ones hs (by omega : 1 ≤ n + 1) hnK
    rw [Multiset.replicate_succ, harmonicRule_cons_ones le_rfl fun x hx => Multiset.eq_of_mem_replicate hx, e1] at h1
    rw [harmonicRule_cons_ones (by omega) fun x hx => Multiset.eq_of_mem_replicate hx, e1] at a2
    have a3 : harm (n + 1 - 1) = harm (n - 1) + 1 / n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, harm_succ]
      push_cast
      rfl
    rw [a3] at a2
    rw [h1] at a1
    have a4 : (1 + (harm (K - 1) - harm (1 - 1)) / s) / K - (1 - K * 0) * (harm (n - 1) - harm (1 - 1)) / (K * s)
        - (1 + (harm (K - 1) - (harm (n - 1) + 1 / n)) / s) / K = 1 / (K * s * n : ℝ) := by
      field_simp
      ring
    linarith
  -- a vector with the largest entry `K`
  have htop : K * w (K ::ₘ univ.val.map b) + ((univ.val.map b).countP (2 ≤ ·) : ℝ) / s ≤ 1 := by
    refine le_trans ?_ (h.tree_le hK hb hones)
    have a1 : ((univ.val.map b).countP (2 ≤ ·) : ℝ) = ∑ j, if 2 ≤ b j then (1 : ℝ) else 0 := by
      rw [Multiset.countP_map, Finset.sum_boole]
      rfl
    rw [a1, Finset.sum_div, Finset.mul_sum]
    gcongr with j _
    split_ifs with hj
    · obtain ⟨n, hn⟩ : ∃ n, b j = n + 1 := ⟨b j - 1, by omega⟩
      have hn1 : 1 ≤ n := by omega
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
      have a2 := hdiff n hn1 (hn ▸ (hb j).2)
      rw [hn, Nat.add_sub_cancel, abs_sub_comm]
      have a3 := a2.trans (le_abs_self _)
      calc (1 : ℝ) / s = K * (n * (1 / (K * s * n))) := by field_simp
        _ ≤ _ := by gcongr
    · rw [zero_div]
      positivity
  have hch := h.chain_le hs (c := 0) hnn hb hMK.1 hMK.2 le_rfl
  rw [harmonicRule_cons hM2 hbM]
  have a1 : w (K ::ₘ univ.val.map b) ≤ (1 - ((univ.val.map b).countP (2 ≤ ·) : ℝ) / s) / K := by
    rw [le_div_iff₀ hK']; linarith
  refine hch.trans ((add_le_add_left a1 _).trans_eq ?_)
  field_simp
  ring

end Optimality

section PaperModel

/-- A training tuple of the paper: the positive edge `(src, dst)` and `k` negative nodes. -/
structure EdgeTuple (V : Type*) (k : ℕ) where
  src : V
  dst : V
  neg : Fin k → V

namespace EdgeTuple

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- The nodes of the positive edge. -/
def pos (t : EdgeTuple V k) : Finset V := {t.src, t.dst}

/-- The negative nodes. -/
def negs (t : EdgeTuple V k) : Finset V := univ.image t.neg

/-- All nodes of the tuple. -/
def nodes (t : EdgeTuple V k) : Finset V := t.pos ∪ t.negs

/-- The tuple with the negative node `u` replaced by `v`. -/
def replaceNeg (t : EdgeTuple V k) (u v : V) : EdgeTuple V k :=
  { t with neg := fun i => if t.neg i = u then v else t.neg i }

theorem replaceNeg_of_notMem {t : EdgeTuple V k} {u : V} (h : u ∉ t.negs) (v : V) : t.replaceNeg u v = t := by
  have h1 : ∀ i, t.neg i ≠ u := fun i hi => h (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
  unfold replaceNeg
  simp [h1]

end EdgeTuple

variable {ι V : Type*} [DecidableEq V] {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The constraints for a batch of the paper: each tuple has `k + 2` different nodes, the positive edges are different, each node is in at
most `K` positive edges, and each node is a negative node of at most one tuple. -/
structure ValidBatch (K : ℕ) (S : Finset ι) (T : ι → EdgeTuple V k) : Prop where
  card_nodes : ∀ e ∈ S, #(T e).nodes = k + 2
  pos_injOn : Set.InjOn (fun e => (T e).pos) S
  pos_degree : ∀ x, freq (fun e => (T e).pos) S x ≤ K
  neg_degree : ∀ x, freq (fun e => (T e).negs) S x ≤ 1

theorem ValidBatch.mono {K K' : ℕ} (hK : K ≤ K') {S : Finset ι} {T : ι → EdgeTuple V k} (h : ValidBatch K S T) :
    ValidBatch K' S T := ⟨h.card_nodes, h.pos_injOn, fun x => (h.pos_degree x).trans hK, h.neg_degree⟩

/-- **The neighbour relation of the paper.** Tuples with `u` in the positive edge are deleted. In the other tuples a negative node `u` is
replaced by a node `v e`, which can depend on the tuple. -/
structure NodeNeighbour (u : V) (S S' : Finset ι) (T T' : ι → EdgeTuple V k) : Prop where
  batch_eq : S' = removeEntity (fun e => (T e).pos) S u
  tuple_eq : ∃ v : ι → V, (∀ e, v e ≠ u) ∧ ∀ e ∈ S', T' e = (T e).replaceNeg u (v e)

/-- `|B_-(u)|`: the number of tuples that contain `u` only as a negative node. -/
def negCount (u : V) (S : Finset ι) (T : ι → EdgeTuple V k) : ℕ := #{e ∈ S | u ∉ (T e).pos ∧ u ∈ (T e).negs}

/-- The rule of Algorithm 1: one divided by two times the largest frequency. -/
noncomputable def halfMaxRule (m : Multiset ℕ) : ℝ := 1 / (2 * (m.sup : ℝ))

/-- The sum of the clipped gradients with the clip norm `C / max freq` of Proposition 4.1. The gradient is a function of the tuple. -/
noncomputable def freqClip (C : ℝ) (grad : EdgeTuple V k → E) (S : Finset ι) (T : ι → EdgeTuple V k) : E :=
  clippedSum maxRule C (fun e => (T e).nodes) (fun e => grad (T e)) S

/-- The output of Algorithm 1: the clip norm is `C / (2 max freq)`. -/
noncomputable def algorithmOne (C : ℝ) (grad : EdgeTuple V k → E) (S : Finset ι) (T : ι → EdgeTuple V k) : E :=
  clippedSum halfMaxRule C (fun e => (T e).nodes) (fun e => grad (T e)) S

theorem halfMaxRule_eq (C : ℝ) (m : Multiset ℕ) : C * halfMaxRule m = C / 2 * maxRule m := by
  rw [halfMaxRule, maxRule, one_div, one_div, mul_inv]
  ring

theorem algorithmOne_eq (C : ℝ) (grad : EdgeTuple V k → E) (S : Finset ι) (T : ι → EdgeTuple V k) :
    algorithmOne C grad S T = freqClip (C / 2) grad S T := by
  simp only [algorithmOne, freqClip, clippedSum, halfMaxRule_eq]

/-- **The printed bound of Proposition 4.1**, for batches that satisfy `ValidBatch`: the change is at most `(1 + |B_-(u)|) C`. -/
def PropositionFourOne (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (K k : ℕ) (C : ℝ) : Prop :=
  ∀ (ι V : Type) [DecidableEq V] (S S' : Finset ι) (T T' : ι → EdgeTuple V k) (u : V) (grad : EdgeTuple V k → E),
    ValidBatch K S T → ValidBatch K S' T' → NodeNeighbour u S S' T T' →
      ‖freqClip C grad S T - freqClip C grad S' T'‖ ≤ (1 + negCount u S T) * C

/-- **The printed comment of Algorithm 1**, for batches that satisfy `ValidBatch`: the output has the sensitivity `C`. -/
def AlgorithmOneSensitivity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (K k : ℕ) (C : ℝ) : Prop :=
  ∀ (ι V : Type) [DecidableEq V] (S S' : Finset ι) (T T' : ι → EdgeTuple V k) (u : V) (grad : EdgeTuple V k → E),
    ValidBatch K S T → ValidBatch K S' T' → NodeNeighbour u S S' T T' →
      ‖algorithmOne C grad S T - algorithmOne C grad S' T'‖ ≤ C

/-- What the two examples have in common: the largest frequency in each tuple is two before the removal and one after it. -/
theorem exists_grad_change_eq [DecidableEq ι] [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) {S S' : Finset ι} (hS : S' ⊆ S)
    {T : ι → EdgeTuple V k} (hT : Function.Injective T)
    (h2 : ∀ e ∈ S, (T e).nodes.sup (freq (fun e => (T e).nodes) S) = 2)
    (h1 : ∀ e ∈ S', (T e).nodes.sup (freq (fun e => (T e).nodes) S') = 1) :
    ∃ grad : EdgeTuple V k → E,
      ‖freqClip C grad S T - freqClip C grad S' T‖ = ((#(S \ S') + #S' : ℕ) : ℝ) / 2 * C := by
  obtain ⟨g, hg⟩ := exists_gradient_change_eq (E := E) (w := maxRule) (own := fun e => (T e).nodes) hC hS
    (fun _ _ => maxRule_nonneg _) (fun _ _ => maxRule_nonneg _)
  refine ⟨Function.extend T g 0, ?_⟩
  simp only [freqClip, hT.extend_apply]
  rw [hg, weightChange]
  have e1 : ∀ e ∈ S \ S', maxRule (freqs (fun e => (T e).nodes) S e) = 1 / 2 := fun e he => by
    rw [maxRule, sup_freqs, h2 e (Finset.mem_sdiff.1 he).1]
    norm_num
  have e2 : ∀ e ∈ S', |maxRule (freqs (fun e => (T e).nodes) S e) - maxRule (freqs (fun e => (T e).nodes) S' e)| = 1 / 2 :=
    fun e he => by
      rw [maxRule, maxRule, sup_freqs, sup_freqs, h2 e (hS he), h1 e he]
      norm_num [abs_of_neg]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- Three tuples with one negative node: `(0,1 | 2)`, `(3,4 | 1)`, `(2,5 | 6)`. -/
def threeTuples : Fin 3 → EdgeTuple (Fin 7) 1 := ![⟨0, 1, ![2]⟩, ⟨3, 4, ![1]⟩, ⟨2, 5, ![6]⟩]

/-- Six tuples with four negative nodes: `(0,1 | 2,3,4,5)`, one tuple with the negative node `1`, and one positive edge for each of the
nodes `2, 3, 4, 5`. All other nodes are fresh. -/
def sixTuples : Fin 6 → EdgeTuple (Fin 31) 4 :=
  ![⟨0, 1, ![2, 3, 4, 5]⟩, ⟨6, 7, ![1, 8, 9, 10]⟩, ⟨2, 11, ![12, 13, 14, 15]⟩, ⟨3, 16, ![17, 18, 19, 20]⟩,
    ⟨4, 21, ![22, 23, 24, 25]⟩, ⟨5, 26, ![27, 28, 29, 30]⟩]

theorem validBatch_threeTuples : ValidBatch 1 univ threeTuples ∧ ValidBatch 1 (univ.erase 0) threeTuples :=
  ⟨⟨by decide +kernel, by intro a _ b _; revert a b; decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by intro a _ b _; revert a b; decide +kernel, by decide +kernel, by decide +kernel⟩⟩

theorem validBatch_sixTuples : ValidBatch 1 univ sixTuples ∧ ValidBatch 1 (univ.erase 0) sixTuples :=
  ⟨⟨by decide +kernel, by intro a _ b _; revert a b; decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by intro a _ b _; revert a b; decide +kernel, by decide +kernel, by decide +kernel⟩⟩

theorem nodeNeighbour_threeTuples : NodeNeighbour 0 univ (univ.erase 0) threeTuples threeTuples :=
  ⟨by decide +kernel, fun _ => 1, by decide, fun e _ =>
    (EdgeTuple.replaceNeg_of_notMem (by revert e; decide +kernel) _).symm⟩

theorem nodeNeighbour_sixTuples : NodeNeighbour 0 univ (univ.erase 0) sixTuples sixTuples :=
  ⟨by decide +kernel, fun _ => 1, by decide, fun e _ =>
    (EdgeTuple.replaceNeg_of_notMem (by revert e; decide +kernel) _).symm⟩

theorem negCount_threeTuples : negCount 0 univ threeTuples = 0 := by decide +kernel

theorem negCount_sixTuples : negCount 0 univ sixTuples = 0 := by decide +kernel

/-- **Proposition 4.1, three tuples.** For suitable gradients the removal of the node `0` changes the sum by exactly `3/2 C`. The printed
bound is `C`. -/
theorem freqClip_threeTuples [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) : ∃ grad : EdgeTuple (Fin 7) 1 → E,
    ‖freqClip C grad univ threeTuples - freqClip C grad (univ.erase 0) threeTuples‖ = 3 / 2 * C := by
  have hinj : Function.Injective threeTuples := fun a b h =>
    validBatch_threeTuples.1.pos_injOn (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b))
      (congrArg EdgeTuple.pos h)
  obtain ⟨grad, h⟩ := exists_grad_change_eq (E := E) hC (Finset.erase_subset 0 univ) hinj (by decide +kernel)
    (by decide +kernel)
  refine ⟨grad, h.trans ?_⟩
  rw [show #(univ \ univ.erase (0 : Fin 3)) + #(univ.erase (0 : Fin 3)) = 3 by decide]
  norm_num

/-- **Proposition 4.1, six tuples.** For suitable gradients the removal of the node `0` changes the sum by exactly `3 C`. The printed
bound is `C`. -/
theorem freqClip_sixTuples [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) : ∃ grad : EdgeTuple (Fin 31) 4 → E,
    ‖freqClip C grad univ sixTuples - freqClip C grad (univ.erase 0) sixTuples‖ = 3 * C := by
  have hinj : Function.Injective sixTuples := fun a b h =>
    validBatch_sixTuples.1.pos_injOn (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b))
      (congrArg EdgeTuple.pos h)
  obtain ⟨grad, h⟩ := exists_grad_change_eq (E := E) hC (Finset.erase_subset 0 univ) hinj (by decide +kernel)
    (by decide +kernel)
  refine ⟨grad, h.trans ?_⟩
  rw [show #(univ \ univ.erase (0 : Fin 6)) + #(univ.erase (0 : Fin 6)) = 6 by decide]
  norm_num

/-- **Algorithm 1, six tuples.** For suitable gradients the removal of the node `0` changes the output by exactly `3/2 C`. The printed
sensitivity is `C`. -/
theorem algorithmOne_sixTuples [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) : ∃ grad : EdgeTuple (Fin 31) 4 → E,
    ‖algorithmOne C grad univ sixTuples - algorithmOne C grad (univ.erase 0) sixTuples‖ = 3 / 2 * C := by
  obtain ⟨grad, h⟩ := freqClip_sixTuples (E := E) (C := C / 2) (by positivity)
  refine ⟨grad, ?_⟩
  rw [algorithmOne_eq, algorithmOne_eq, h]
  ring

/-- The comment of Algorithm 1 as printed fails for `k = 4` and each cap `K ≥ 1`. -/
theorem not_algorithmOneSensitivity [Nontrivial E] {K : ℕ} (hK : 1 ≤ K) {C : ℝ} (hC : 0 < C) :
    ¬ AlgorithmOneSensitivity E K 4 C := fun h => by
  obtain ⟨grad, hg⟩ := algorithmOne_sixTuples (E := E) hC.le
  have := h _ _ _ _ _ _ 0 grad (validBatch_sixTuples.1.mono hK) (validBatch_sixTuples.2.mono hK) nodeNeighbour_sixTuples
  rw [hg] at this
  linarith

/-- The inequality of Proposition 4.1 as printed fails for `k = 1` and for `k = 4`, for each cap `K ≥ 1`. -/
theorem not_propositionFourOne [Nontrivial E] {K : ℕ} (hK : 1 ≤ K) {C : ℝ} (hC : 0 < C) :
    ¬ PropositionFourOne E K 1 C ∧ ¬ PropositionFourOne E K 4 C := by
  constructor <;> intro h
  · obtain ⟨grad, hg⟩ := freqClip_threeTuples (E := E) hC.le
    have := h _ _ _ _ _ _ 0 grad (validBatch_threeTuples.1.mono hK) (validBatch_threeTuples.2.mono hK)
      nodeNeighbour_threeTuples
    rw [hg, negCount_threeTuples] at this
    push_cast at this
    linarith
  · obtain ⟨grad, hg⟩ := freqClip_sixTuples (E := E) hC.le
    have := h _ _ _ _ _ _ 0 grad (validBatch_sixTuples.1.mono hK) (validBatch_sixTuples.2.mono hK) nodeNeighbour_sixTuples
    rw [hg, negCount_sixTuples] at this
    push_cast at this
    linarith

/-- **What stays valid for Proposition 4.1.** If both batches use the clip norms that are computed from the batch `S`, the printed bound
holds. -/
theorem fixedNorms_change_le {C : ℝ} (hC : 0 ≤ C) {S S' : Finset ι} {T T' : ι → EdgeTuple V k} {u : V}
    (grad : EdgeTuple V k → E) (h : NodeNeighbour u S S' T T') :
    ‖∑ e ∈ S, clip (C * maxRule (freqs (fun e => (T e).nodes) S e)) (grad (T e))
        - ∑ e ∈ S', clip (C * maxRule (freqs (fun e => (T e).nodes) S e)) (grad (T' e))‖ ≤ (1 + negCount u S T) * C := by
  classical
  obtain ⟨rfl, v, -, hv⟩ := h
  set N : ι → ℝ := fun e => C * maxRule (freqs (fun e => (T e).nodes) S e) with hN
  set F := freq (fun e => (T e).nodes) S u with hF
  set A := S.filter fun e => u ∈ (T e).pos with hA
  set B := S.filter fun e => u ∉ (T e).pos ∧ u ∈ (T e).negs with hB
  have hN0 : ∀ e, 0 ≤ N e := fun e => mul_nonneg hC (maxRule_nonneg _)
  have hcard : F = #A + #B := by
    rw [hF, freq, hA, hB, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun e _ h1 h2 => h2.1 h1), ← Finset.filter_or]
    congr 1
    ext e
    simp only [Finset.mem_filter, EdgeTuple.nodes, Finset.mem_union]
    tauto
  have hNu : ∀ e ∈ S, u ∈ (T e).nodes → N e ≤ C / F := fun e he hu => by
    have h1 : F ≤ (T e).nodes.sup (freq (fun e => (T e).nodes) S) := Finset.le_sup (f := freq (fun e => (T e).nodes) S) hu
    have h2 : 1 ≤ F := freq_pos (own := fun e => (T e).nodes) he hu
    rw [hN, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [maxRule, sup_freqs]
    exact one_div_le_one_div_of_le (by exact_mod_cast h2) (by exact_mod_cast h1)
  have hsplit : ∑ e ∈ S, clip (N e) (grad (T e))
        - ∑ e ∈ removeEntity (fun e => (T e).pos) S u, clip (N e) (grad (T' e))
      = ∑ e ∈ A, clip (N e) (grad (T e)) + ∑ e ∈ B, (clip (N e) (grad (T e)) - clip (N e) (grad (T' e))) := by
    have h1 : ∑ e ∈ B, (clip (N e) (grad (T e)) - clip (N e) (grad (T' e)))
        = ∑ e ∈ removeEntity (fun e => (T e).pos) S u, (clip (N e) (grad (T e)) - clip (N e) (grad (T' e))) := by
      refine Finset.sum_subset (fun e he => ?_) fun e he hne => ?_
      · have := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨this.1, this.2.1⟩
      · have h2 := Finset.mem_filter.1 he
        have h3 : u ∉ (T e).negs := fun h3 => hne (Finset.mem_filter.2 ⟨h2.1, h2.2, h3⟩)
        rw [hv e he, EdgeTuple.replaceNeg_of_notMem h3, sub_self]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not S fun e => u ∈ (T e).pos]
    simp only [removeEntity, hA]
    abel
  rw [hsplit]
  have b1 : ‖∑ e ∈ A, clip (N e) (grad (T e))‖ ≤ #A * (C / F) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => (norm_clip_le (hN0 e) _).trans ?_)
    have := Finset.mem_filter.1 he
    exact hNu e this.1 (Finset.mem_union_left _ this.2)
  have b2 : ‖∑ e ∈ B, (clip (N e) (grad (T e)) - clip (N e) (grad (T' e)))‖ ≤ #B * (2 * (C / F)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => (norm_clip_sub_clip_le_two (hN0 e) _ _).trans ?_)
    have := Finset.mem_filter.1 he
    have := hNu e this.1 (Finset.mem_union_right _ this.2.2)
    linarith
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  rw [negCount, ← hB]
  rcases Nat.eq_zero_or_pos F with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, div_zero, mul_zero, add_zero]
    positivity
  · have hF' : (0 : ℝ) < F := by exact_mod_cast h0
    have e1 : (#A : ℝ) * (C / F) + #B * (2 * (C / F)) = (#A + 2 * #B) / F * C := by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ hC
    rw [div_le_iff₀ hF', hcard]
    have h3 : #A + 2 * #B ≤ (1 + #B) * (#A + #B) := by
      rcases Nat.eq_zero_or_pos #B with h4 | h4
      · rw [h4]; omega
      · nlinarith [Nat.zero_le (#A * #B)]
    exact_mod_cast h3

/-- **What stays valid for Algorithm 1.** If both batches use the clip norms that are computed from the batch `S`, the change is at most
`C`. -/
theorem fixedNorms_algorithmOne_le {C : ℝ} (hC : 0 ≤ C) {K : ℕ} {S S' : Finset ι} {T T' : ι → EdgeTuple V k} {u : V}
    (grad : EdgeTuple V k → E) (hS : ValidBatch K S T) (h : NodeNeighbour u S S' T T') :
    ‖∑ e ∈ S, clip (C * halfMaxRule (freqs (fun e => (T e).nodes) S e)) (grad (T e))
        - ∑ e ∈ S', clip (C * halfMaxRule (freqs (fun e => (T e).nodes) S e)) (grad (T' e))‖ ≤ C := by
  simp only [halfMaxRule_eq]
  refine (fixedNorms_change_le (by positivity) grad h).trans ?_
  have h1 : (negCount u S T : ℝ) ≤ 1 := by
    have : negCount u S T ≤ 1 :=
      (Finset.card_le_card fun e he => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2.2⟩).trans (hS.neg_degree u)
    exact_mod_cast this
  nlinarith

end PaperModel

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two entities, frequencies `(a, 1)`: the harmonic rule is `(1 + H_(K-1) - H_(a-1)) / K`. -/
theorem harmonicRule_pair_one {K a : ℕ} (ha : 1 ≤ a) : harmonicRule 2 K {a, 1} = (1 + harm (K - 1) - harm (a - 1)) / K := by
  have := harmonicRule_cons_ones (s := 1) (K := K) ha (B := {1}) (by simp)
  rw [Multiset.insert_eq_cons, this]
  simp [add_sub_assoc]

/-- Two entities, frequencies `a ≥ c ≥ 2`: the harmonic rule is `(H_(K-1) - H_(a-1)) / K`. -/
theorem harmonicRule_pair {K a c : ℕ} (hc : 2 ≤ c) (hca : c ≤ a) :
    harmonicRule 2 K {a, c} = (harm (K - 1) - harm (a - 1)) / K := by
  have := harmonicRule_cons (s := 1) (K := K) (hc.trans hca) (B := {c}) (by simpa using hca)
  rw [Multiset.insert_eq_cons, this, ← Multiset.cons_zero, Multiset.countP_cons_of_pos _ hc]
  simp

variable [Nontrivial E] {K : ℕ} {w : Multiset ℕ → ℝ}

/-- **Optimality for pairs, one frequency is one.** -/
theorem IsUnitRule.le_pair_one (h : IsUnitRule E 2 K w) {a : ℕ} (ha : 1 ≤ a) (haK : a ≤ K) :
    w {a, 1} ≤ (1 + harm (K - 1) - harm (a - 1)) / K := by
  rw [← harmonicRule_pair_one ha]
  exact h.le_harmonicRule_ones (s := 1) le_rfl ha haK

/-- **Optimality for pairs, all frequencies.** A unit rule with the largest possible value at `(1, 1)` is at most the harmonic rule at each pair of
frequencies. -/
theorem IsUnitRule.le_pair (h : IsUnitRule E 2 K w) (h1 : w {1, 1} = (1 + harm (K - 1)) / K) {a c : ℕ}
    (ha : 1 ≤ a ∧ a ≤ K) (hc : 1 ≤ c ∧ c ≤ K) : w {a, c} ≤ harmonicRule 2 K {a, c} := by
  refine h.le_harmonicRule (s := 1) le_rfl ?_ ⟨by simp, by simp [ha, hc]⟩
  have := harmonicRule_pair_one (K := K) (le_refl 1)
  simp only [Nat.sub_self, harm_zero, sub_zero] at this
  rw [show Multiset.replicate (1 + 1) 1 = ({1, 1} : Multiset ℕ) from rfl, h1, this]

end Pairs

section Mixture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mixture with the weight `0` is the constant rule `1 / K`. -/
theorem mixRule_zero (r K : ℕ) (m : Multiset ℕ) : mixRule 0 r K m = 1 / K := by simp [mixRule]

theorem weightChange_mixRule_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {r K : ℕ} (hr : 2 ≤ r) {ι V : Type*} [DecidableEq ι]
    [DecidableEq V] {own : ι → Finset V} {S : Finset ι} (hK : ∀ x, freq own S x ≤ K) (u : V) :
    weightChange (mixRule t r K) own S (removeEntity own S u) ≤ 1 := by
  have h1 := weightChange_harmonicRule_le hr hK u
  have h2 : weightChange (mixRule t r K) own S (removeEntity own S u)
      = t * weightChange (harmonicRule r K) own S (removeEntity own S u) + (1 - t) * (freq own S u / K) := by
    simp only [weightChange, mixRule, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg ht0]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_sdiff_removeEntity, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have h3 : (freq own S u : ℝ) / K ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK u) K.cast_nonneg
  rw [h2]
  nlinarith

theorem le_mixRule {t : ℝ} (ht0 : 0 ≤ t) {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) {m : Multiset ℕ}
    (hm : Multiset.card m ≤ r) (hmK : ∀ a ∈ m, a ≤ K) : (1 - t) / K ≤ mixRule t r K m := by
  have := mul_nonneg ht0 (harmonicRule_nonneg hr hK hm hmK)
  rw [mixRule]
  linarith

/-- **Upper bound for the mixture.** -/
theorem mixRule_change_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) {C : ℝ} (hC : 0 ≤ C)
    {ι V : Type*} [DecidableEq V] (own : ι → Finset V) (g : ι → E) (S : Finset ι) (ho : ∀ e ∈ S, #(own e) ≤ r)
    (hf : ∀ x, freq own S x ≤ K) (u : V) :
    ‖clippedSum (mixRule t r K) C own g S - clippedSum (mixRule t r K) C own g (removeEntity own S u)‖ ≤ C := by
  classical
  refine (norm_clippedSum_sub_le hC g (removeEntity_subset S u) fun e he => ?_).trans
    (mul_le_of_le_one_right hC (weightChange_mixRule_le ht0 ht1 hr hf u))
  refine le_trans (div_nonneg (sub_nonneg.2 ht1) K.cast_nonneg) (le_mixRule ht0 hr hK ?_ ?_)
  · rw [freqs, Multiset.card_map]
    exact ho e he
  · intro a ha
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
    exact hf x

theorem mixRule_isUnitRule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {r K : ℕ}
    (hr : 2 ≤ r) (hK : 1 ≤ K) : IsUnitRule E r K (mixRule t r K) := by
  refine ⟨fun m hm => le_trans (div_nonneg (sub_nonneg.2 ht1) K.cast_nonneg)
    (le_mixRule ht0 hr hK hm.1.le fun a ha => (hm.2 a ha).2), ?_⟩
  rintro d ⟨ι, V, _, own, S, u, g, ho, hf, rfl⟩
  exact mixRule_change_le ht0 ht1 hr hK zero_le_one own g S (fun e he => (ho e he).le) hf u

/-- **The exact value for the mixture** is `C`. For `t = 0` this is the constant rule. -/
theorem mixRule_isGreatest [Nontrivial E] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) {C : ℝ}
    (hC : 0 ≤ C) : IsGreatest (removalChanges E r K (mixRule t r K) C) C := by
  constructor
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h := tree_mem_removalChanges (E := E) (K := K) (s := s) (fun _ => 1) (fun _ => 1) hC
      (mixRule_isUnitRule E ht0 ht1 hr hK).nonneg hK (fun _ => ⟨le_rfl, hK⟩) fun _ => ⟨le_rfl, hK⟩
    rw [mixRule, harmonicRule_cons_ones hK fun x hx => (mem_univ_map hx).elim fun _ h => h.symm] at h
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    convert h using 1
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, sub_self, zero_div]
    field_simp
    ring
  · rintro d ⟨ι, V, _, own, S, u, g, ho, hf, rfl⟩
    exact mixRule_change_le ht0 ht1 hr hK hC own g S (fun e he => (ho e he).le) hf u

/-- **There is no largest unit rule** for `K ≥ 2`. The harmonic rule is the only candidate, and it is `0` at the frequencies
`(K, 2, ..., 2)`. The constant rule is `1 / K` there. -/
theorem not_exists_largest_unitRule [Nontrivial E] {r K : ℕ} (hr : 2 ≤ r) (hK : 2 ≤ K) :
    ¬ ∃ W, IsUnitRule E r K W ∧ ∀ w, IsUnitRule E r K w → ∀ m, PossibleFreqs r K m → w m ≤ W m := by
  rintro ⟨W, hW, hmax⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hs : 1 ≤ s := by omega
  have hK1 : 1 ≤ K := by omega
  have ha : ∀ a c, 1 ≤ a → a ≤ K → 1 ≤ c → c ≤ K → PossibleFreqs (s + 1) K (a ::ₘ Multiset.replicate s c) :=
    fun a c h1 h2 h3 h4 => ⟨by simp, fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact ⟨h1, h2⟩
      · rw [Multiset.eq_of_mem_replicate hx]; exact ⟨h3, h4⟩⟩
  have h1 : W (Multiset.replicate (s + 1) 1) = harmonicRule (s + 1) K (Multiset.replicate (s + 1) 1) := by
    rw [Multiset.replicate_succ]
    exact le_antisymm (hW.le_harmonicRule_ones hs le_rfl hK1)
      (hmax _ (harmonicRule_isUnitRule E hr hK1) _ (ha 1 1 le_rfl hK1 le_rfl hK1))
  have h2 := hW.le_harmonicRule hs h1 (ha K 2 hK1 le_rfl (by norm_num) hK)
  have h3 := hmax _ (mixRule_isUnitRule E le_rfl zero_le_one hr hK1) _ (ha K 2 hK1 le_rfl (by norm_num) hK)
  have h4 : (Multiset.replicate s 2).countP (2 ≤ ·) = s := by
    rw [Multiset.countP_eq_card.2 fun x hx => (Multiset.eq_of_mem_replicate hx).ge, Multiset.card_replicate]
  rw [harmonicRule_cons hK fun x hx => (Multiset.eq_of_mem_replicate hx).trans_le hK, h4] at h2
  rw [mixRule_zero] at h3
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have h5 : (1 + (harm (K - 1) - harm (K - 1) - (s : ℝ)) / s) / K = 0 := by
    rw [sub_self, zero_sub, neg_div, div_self hs']
    simp
  have h6 : (0 : ℝ) < 1 / K := by positivity
  linarith

/-- For three or more entities, the rule `1 / max` divided by `1 + K (r - 1) / 2` is below the constant rule at all possible frequencies.
The divisor is its exact value for `K ≥ 2`. -/
theorem maxRule_calibrated_lt {r K : ℕ} (hr : 3 ≤ r) (hK : 1 ≤ K) {m : Multiset ℕ} (hm : PossibleFreqs r K m) :
    maxRule m / (1 + K * ((r : ℝ) - 1) / 2) < 1 / K := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (1 : ℝ) ≤ m.sup := by
    obtain ⟨a, ha⟩ : ∃ a, a ∈ m := Multiset.card_pos_iff_exists_mem.1 (by rw [hm.1]; omega)
    exact_mod_cast (hm.2 a ha).1.trans (Multiset.le_sup ha)
  have h2 : maxRule m ≤ 1 := (div_le_one (by linarith)).2 h1
  have h3 : (K : ℝ) < 1 + K * ((r : ℝ) - 1) / 2 := by nlinarith
  have h4 : (0 : ℝ) ≤ 1 + K * ((r : ℝ) - 1) / 2 := by linarith
  calc _ ≤ 1 / (1 + K * ((r : ℝ) - 1) / 2) := div_le_div_of_nonneg_right h2 h4
    _ < 1 / K := one_div_lt_one_div_of_lt (by linarith) h3

/-- **The exact value for the rule of Algorithm 1**, for the removal of all records of one entity. -/
theorem halfMaxRule_isGreatest [Nontrivial E] {r K : ℕ} (hr : 1 ≤ r) (hK : 2 ≤ K) {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest (removalChanges E r K halfMaxRule C) ((1 + K * ((r : ℝ) - 1) / 2) / 2 * C) := by
  have h := maxRule_isGreatest (E := E) hr hK (C := C / 2) (by positivity)
  have e : removalChanges E r K halfMaxRule C = removalChanges E r K maxRule (C / 2) := by
    simp only [removalChanges, clippedSum, halfMaxRule_eq]
  rw [e]
  convert h using 1
  ring

/-- The value of `halfMaxRule_isGreatest` for six entities in each record and `K = 5`. This is not the sensitivity of Algorithm 1 for `K = 5`
and `k = 4`: in the paper `K` bounds only the positive degree, and a replaced negative node adds to the change. -/
theorem halfMaxRule_six_five [Nontrivial E] {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest (removalChanges E 6 5 halfMaxRule C) (27 / 4 * C) := by
  have h := halfMaxRule_isGreatest (E := E) (r := 6) (K := 5) (by norm_num) (by norm_num) hC
  norm_num at h
  exact h

/-- Six entities in each record, `K = 5`, all frequencies one: the harmonic rule, the constant rule, and the rule `1 / max` divided by its
exact value. -/
theorem isolated_six_five :
    harmonicRule 6 5 (Multiset.replicate 6 1) = 17 / 60 ∧ mixRule 0 6 5 (Multiset.replicate 6 1) = 1 / 5 ∧
      maxRule (Multiset.replicate 6 1) / (1 + (5 : ℕ) * (((6 : ℕ) : ℝ) - 1) / 2) = 2 / 27 := by
  refine ⟨?_, by rw [mixRule_zero]; norm_num, ?_⟩
  · rw [Multiset.replicate_succ, harmonicRule_cons_ones (s := 5) le_rfl fun x hx => Multiset.eq_of_mem_replicate hx]
    norm_num [harm_succ]
  · rw [Multiset.replicate_succ, maxRule, sup_cons_of_le fun x hx => (Multiset.eq_of_mem_replicate hx).le]
    norm_num

end Mixture

section OneRecord

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of all changes of the clipped sum for the removal of one record `e₀`. -/
def recordChanges (r K : ℕ) (w : Multiset ℕ → ℝ) (C : ℝ) : Set ℝ :=
  {d | ∃ (ι V : Type) (_ : DecidableEq ι) (_ : DecidableEq V) (own : ι → Finset V) (S : Finset ι) (e₀ : ι) (g : ι → E),
    e₀ ∈ S ∧ (∀ e ∈ S, #(own e) = r) ∧ (∀ x, freq own S x ≤ K) ∧
      d = ‖clippedSum w C own g S - clippedSum w C own g (S.erase e₀)‖}

variable {E}

theorem weightChange_mem_recordChanges [Nontrivial E] {r K : ℕ} {w : Multiset ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ m, PossibleFreqs r K m → 0 ≤ w m) {ι V : Type} [DecidableEq ι] [DecidableEq V] {own : ι → Finset V}
    {S : Finset ι} (ho : ∀ e ∈ S, #(own e) = r) (hK : ∀ x, freq own S x ≤ K) {e₀ : ι} (he : e₀ ∈ S) :
    C * weightChange w own S (S.erase e₀) ∈ recordChanges E r K w C := by
  have hS := Finset.erase_subset e₀ S
  obtain ⟨g, hg⟩ := exists_gradient_change_eq (E := E) (w := w) hC hS (fun e he => hw _ (possibleFreqs_freqs ho hK he))
    (fun e he => hw _ (possibleFreqs_freqs (fun e he => ho e (hS he)) (fun x => (freq_mono hS x).trans (hK x)) he))
  exact ⟨ι, V, inferInstance, inferInstance, own, S, e₀, g, he, ho, hK, hg.symm⟩

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V] {own : ι → Finset V}

theorem weightChange_harmonicRule_erase_le {r K : ℕ} (hr : 2 ≤ r) {S : Finset ι} {e₀ : ι} (he : e₀ ∈ S) :
    weightChange (harmonicRule r K) own S (S.erase e₀) ≤ (1 + harm (K - 1) / ((r : ℝ) - 1)) / K := by
  have hr' : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h1 := sum_load_sub_le (own := own) (Finset.erase_subset e₀ S)
  rw [weightChange_harmonicRule hr (Finset.erase_subset e₀ S)]
  rw [Finset.sdiff_erase_self he, Finset.sum_singleton] at h1 ⊢
  have h2 : (∑ x ∈ own e₀, if 2 ≤ freq own S x ∧ freq own (S.erase e₀) x ≠ 0 then (1 : ℝ) else 0)
      ≤ ∑ x ∈ own e₀, if 2 ≤ freq own S x then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; tauto)
  have h3 : (1 + harm (K - 1) / ((r : ℝ) - 1)) / K = ((r : ℝ) - 1 + harm (K - 1)) / (K * ((r : ℝ) - 1)) := by
    rw [mul_comm (K : ℝ), ← div_div]
    congr 1
    field_simp
  rw [h3]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg K.cast_nonneg hr'.le)
  have h4 := maxLoad_nonneg ((own e₀).sup (freq own S))
  rw [load_freqs]
  linarith

/-- **The harmonic rule for the removal of one record.** A record with fresh entities attains the value. -/
theorem harmonicRule_record_isGreatest [Nontrivial E] {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest (recordChanges E r K (harmonicRule r K) C) ((1 + harm (K - 1) / ((r : ℝ) - 1)) / K * C) := by
  constructor
  · -- one isolated record
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hfr : ∀ x : Fin (s + 1), freq (fun _ : Unit => univ) univ x = 1 := fun x => by simp [freq]
    have h := weightChange_mem_recordChanges (E := E) (r := s + 1) (K := K) (own := fun _ : Unit => (univ : Finset (Fin (s + 1))))
      (S := univ) hC (harmonicRule_isUnitRule E hr hK).nonneg (by simp) (fun x => (hfr x).trans_le hK) (Finset.mem_univ ())
    convert h using 1
    have e1 : (univ : Finset Unit).erase () = ∅ := rfl
    have e2 : freqs (fun _ : Unit => (univ : Finset (Fin (s + 1)))) univ () = 1 ::ₘ Multiset.replicate s 1 := by
      rw [← Multiset.replicate_succ, freqs]
      refine Multiset.eq_replicate.2 ⟨by simp, fun a ha => ?_⟩
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
      exact hfr x
    rw [weightChange, e1, Finset.sdiff_empty, Finset.sum_empty, add_zero, Fintype.sum_unique,
      show (default : Unit) = () from rfl, e2,
      harmonicRule_cons_ones le_rfl fun x hx => Multiset.eq_of_mem_replicate hx]
    simp
    ring
  · rintro d ⟨ι, V, _, _, own, S, e₀, g, he, ho, hf, rfl⟩
    refine (norm_clippedSum_sub_le hC g (Finset.erase_subset e₀ S) fun e he =>
      (harmonicRule_isUnitRule E hr hK).nonneg _ (possibleFreqs_freqs ho hf he)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (weightChange_harmonicRule_erase_le hr he) hC

theorem weightChange_maxRule_erase_le {r : ℕ} (hr : 1 ≤ r) {S : Finset ι} (ho : ∀ e ∈ S, #(own e) ≤ r)
    {e₀ : ι} (he : e₀ ∈ S) : weightChange maxRule own S (S.erase e₀) ≤ ((r : ℝ) + 1) / 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 := sum_abs_maxRule_sub_le (own := own) (Finset.erase_subset e₀ S)
  rw [weightChange]
  rw [Finset.sdiff_erase_self he, Finset.sum_singleton] at h1 ⊢
  have hf : ∀ x ∈ own e₀, freq own S x = 1 + freq own (S.erase e₀) x := fun x hx => by
    rw [← freq_sdiff_add (Finset.erase_subset e₀ S) x, Finset.sdiff_erase_self he]
    simp [freq, Finset.filter_singleton, hx]
  rw [maxRule, sup_freqs]
  by_cases h2 : 2 ≤ (own e₀).sup (freq own S)
  · have h3 : 1 / (((own e₀).sup (freq own S) : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h2)
    have h4 : ∀ x ∈ own e₀, (if freq own (S.erase e₀) x = 0 then (0 : ℝ) else 1 / freq own S x) ≤ 1 / 2 := by
      intro x hx
      have := hf x hx
      split_ifs with h5
      · norm_num
      · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ freq own S x))
    have h5 := h1.trans (Finset.sum_le_sum h4)
    rw [Finset.sum_const, nsmul_eq_mul] at h5
    have h6 : (#(own e₀) : ℝ) ≤ r := by exact_mod_cast ho e₀ he
    linarith
  · have h4 : ∀ x ∈ own e₀, (if freq own (S.erase e₀) x = 0 then (0 : ℝ) else 1 / freq own S x) = 0 := by
      intro x hx
      have := hf x hx
      have : freq own S x ≤ _ := Finset.le_sup (f := freq own S) hx
      exact ite_eq_left (by omega)
    rw [Finset.sum_congr rfl h4, Finset.sum_const_zero] at h1
    have h3 : 1 / (((own e₀).sup (freq own S) : ℕ) : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos ((own e₀).sup (freq own S)) with h5 | h5
      · rw [h5]; norm_num
      · exact (div_le_one (by exact_mod_cast h5)).2 (by exact_mod_cast h5)
    linarith

/-- The star: the record `none` has `s + 1` entities, and each of them has one more record with fresh other entities. -/
def starOwn (s : ℕ) : Option (Fin (s + 1)) → Finset (Fin (s + 1) ⊕ Fin (s + 1) × Fin s)
  | none => univ.image Sum.inl
  | some i => insert (Sum.inl i) (univ.image fun j => Sum.inr (i, j))

theorem card_starOwn (s : ℕ) (e : Option (Fin (s + 1))) : #(starOwn s e) = s + 1 := by
  rcases e with _ | i
  · rw [starOwn, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  · rw [starOwn, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_univ, Fintype.card_fin]

theorem freq_starOwn (s : ℕ) :
    (∀ i, freq (starOwn s) univ (Sum.inl i) = 2) ∧ (∀ p, freq (starOwn s) univ (Sum.inr p) = 1) ∧
      (∀ i, freq (starOwn s) (univ.erase none) (Sum.inl i) = 1) ∧
        ∀ p, freq (starOwn s) (univ.erase none) (Sum.inr p) = 1 := by
  have h1 : ∀ x, freq (starOwn s) (univ.erase none) x = ∑ i, if x ∈ starOwn s (some i) then 1 else 0 := fun x => by
    rw [freq, Finset.card_filter]
    exact Nat.add_left_cancel ((Finset.add_sum_erase univ (fun e => if x ∈ starOwn s e then 1 else 0)
      (Finset.mem_univ none)).trans (Fintype.sum_option _))
  have h2 : ∀ x, freq (starOwn s) univ x = (if x ∈ starOwn s none then 1 else 0) + freq (starOwn s) (univ.erase none) x :=
    fun x => by rw [h1, freq, Finset.card_filter, Fintype.sum_option]
  have h3 : ∀ i, freq (starOwn s) (univ.erase none) (Sum.inl i) = 1 := fun i => by
    rw [h1]
    simp [starOwn]
  have h4 : ∀ p, freq (starOwn s) (univ.erase none) (Sum.inr p) = 1 := fun p => by
    rw [h1]
    have : ∀ i, (Sum.inr p : Fin (s + 1) ⊕ Fin (s + 1) × Fin s) ∈ starOwn s (some i) ↔ p.1 = i := fun i => by
      simp only [starOwn, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq, false_or]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ rfl, fun h => ⟨p.2, by rw [← h]⟩⟩
    simp only [this]
    simp
  refine ⟨fun i => ?_, fun p => ?_, h3, h4⟩
  · rw [h2, h3, starOwn]
    simp
  · rw [h2, h4, starOwn]
    simp

/-- **The rule `1 / max` for the removal of one record**, for `K ≥ 2`. The star attains the value. -/
theorem maxRule_record_isGreatest [Nontrivial E] {r K : ℕ} (hr : 1 ≤ r) (hK : 2 ≤ K) {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest (recordChanges E r K maxRule C) (((r : ℝ) + 1) / 2 * C) := by
  constructor
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    obtain ⟨f1, f2, f3, f4⟩ := freq_starOwn s
    have h := weightChange_mem_recordChanges (E := E) (r := s + 1) (K := K) (own := starOwn s) (S := univ) (w := maxRule) hC
      (fun m _ => maxRule_nonneg m) (fun e _ => card_starOwn s e)
      (by rintro (i | p); exacts [(f1 i).trans_le hK, (f2 p).trans_le (by omega)]) (Finset.mem_univ none)
    have e1 : (starOwn s none).sup (freq (starOwn s) univ) = 2 := by
      refine le_antisymm (Finset.sup_le ?_) ?_
      · rintro (i | p) _
        exacts [(f1 i).le, (f2 p).le.trans (by norm_num)]
      · exact (f1 0).ge.trans (Finset.le_sup (f := freq (starOwn s) univ) (by simp [starOwn]))
    have e2 : ∀ i, (starOwn s (some i)).sup (freq (starOwn s) univ) = 2 := fun i => by
      refine le_antisymm (Finset.sup_le ?_) ?_
      · rintro (i | p) _
        exacts [(f1 i).le, (f2 p).le.trans (by norm_num)]
      · exact (f1 i).ge.trans (Finset.le_sup (f := freq (starOwn s) univ) (by simp [starOwn]))
    have e3 : ∀ i, (starOwn s (some i)).sup (freq (starOwn s) (univ.erase none)) = 1 := fun i => by
      refine le_antisymm (Finset.sup_le ?_) ?_
      · rintro (i | p) _
        exacts [(f3 i).le, (f4 p).le]
      · exact (f3 i).ge.trans (Finset.le_sup (f := freq (starOwn s) (univ.erase none)) (by simp [starOwn]))
    convert h using 1
    rw [weightChange, Finset.sdiff_erase_self (Finset.mem_univ _), Finset.sum_singleton,
      Finset.sum_erase_eq_sub (Finset.mem_univ _), Fintype.sum_option, add_sub_cancel_left]
    simp only [maxRule, sup_freqs, e1, e2, e3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [show |(1 : ℝ) / 2 - 1 / 1| = 1 / 2 by rw [abs_of_neg] <;> norm_num]
    ring
  · rintro d ⟨ι, V, _, _, own, S, e₀, g, he, ho, hf, rfl⟩
    refine (norm_clippedSum_sub_le hC g (Finset.erase_subset e₀ S) fun e _ => maxRule_nonneg _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (weightChange_maxRule_erase_le hr (fun e he => (ho e he).le) he) hC

/-- The value of `harmonicRule_record_isGreatest` is at most `C`. -/
theorem harmonicRule_record_value_le {r K : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) : (1 + harm (K - 1) / ((r : ℝ) - 1)) / K ≤ 1 := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := mul_harm_sub_le 1 (K - 1)
  rw [Nat.add_sub_cancel' hK, Nat.cast_sub hK] at h1
  simp only [Nat.cast_one, one_mul, Nat.sub_self, harm_zero, sub_zero] at h1
  have h0 : 0 ≤ harm (K - 1) := harm_zero ▸ harm_mono (Nat.zero_le _)
  have h2 := div_le_self h0 hr'
  rw [div_le_one hK']
  linarith

end OneRecord

end FrequencyClipping
end DPLean
