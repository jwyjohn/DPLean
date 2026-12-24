import DPLean.Core.GaussianProfile
import DPLean.Renyi.Basic
import DPLean.Selection.GaussianVote

/-!
# Release of the most frequent keywords when one patient owns several documents

**Prior-art verdict: FOLLOWS EASILY.** Private keyword selection by propose-test-release is known (arXiv 2305.01639). The stability
argument is standard. The point of this file is the dependence on the number `r` of documents of one patient.

## The setting

There are `N` documents (or `N` responses, one for each retrieved document). Each document votes for a set of keywords. The count of
a keyword is the number of documents that contain it. The mechanism wants to release the set of the `k` most frequent keywords
(`topKw`). A fixed public order of the keywords breaks ties. The gap `d_k` (`kwGap`) is the difference between the `k`-th and the
`(k+1)`-th largest count.

One patient owns `r` documents. Two data sets are neighbours if at most `r` documents are different (`ReplaceDocs r`). This is
replacement: some counts can go up and other counts can go down at the same time, each by at most `r`. The definitions contain no
patient identifiers and no retrieval step. The patient-level meaning needs a bound `r` on the number of affected responses.

## The results

*The deterministic test. Fix `1 ≤ k < V` and `1 ≤ r ≤ N`.*

* `topKw_eq_of_gap`, `keywords_stable`: if `d_k > 2 r`, then all neighbours have the same unordered top-`k` set.
* `isGreatest_unstable_gap`: the largest gap for which a neighbour can have a different set is `min N (2 r)`. The value is attained
  (`exists_unstable`).
* `stable_threshold_iff`: for `N ≥ 2 r`, the strict test `d_k > T` is safe for all data sets if and only if the natural number `T`
  satisfies `T ≥ 2 r`. For `N ≤ 2 r` no gap is above `2 r`, so the strict test `d_k > 2 r` cannot pass.
* `threshold_two_fails`, `threshold_two_fails_explicit`: the threshold `2` gives deterministic stability for one changed response. For
  each `r ≥ 2` and `N ≥ 2 r` there are neighbouring collections with a gap of more than `2` and different selected sets. For `r = 2`,
  `N = 4`, `k = 1` and two keywords, the count vectors `(0, 4)` and `(2, 2)` are an explicit example. These two theorems are about the
  selected set. They contain no noise and no privacy parameter.

*The randomised mechanism.*

* `kwPTR_dp`, `kwPTR_approxRenyi`: let `r ≥ 1`, `1 ≤ k < V`, `σ > 0` and `Φ(-z) = δ₁`. The propose-test-release mechanism with the
  threshold `2 r` and the noise `N(0, (2 r σ)²)` is `(ε, max δ₁ δ_G(ε; 1/σ))`-differentially private for each `ε ≥ 0`, where `δ_G` is
  the Gaussian privacy profile (`deltaGauss`). For each `α > 1` it is also `δ₁`-approximate `(α, α / (2 σ²))`-Rényi differentially
  private. These guarantees hold for each `N`.
* `kwPTR_two_leak`, `kwPTR_two_delta_ge`: let `N ≥ 2 r`, `r ≥ 1` and `σ > 0`. Apply the test for one response (threshold `2`, noise
  `N(0, (2 σ)²)`) to the patient-level relation. Then there is an event with the probability `Φ((r - 1) / σ - z)` for one input and
  zero for a neighbour. So each `(ε, δ)` guarantee of this mechanism for this relation has a `δ` of at least this number. The number
  is `δ₁` for `r = 1` and more than `δ₁` for `r ≥ 2`.

## What this means for a retrieval system over clinical notes

A patient-level analysis needs a bound `r` on all response sets that can change when the data of one patient changes. This includes the
replacements that the retrieval causes: if the notes of a patient are removed, other notes can take their places in the retrieved list.
A grouping of the records by patient gives the case `r = 1` when the complete procedure of retrieval and generation then changes at most
one response. For a bound of `r` affected responses, the threshold `2 r` and the noise `2 r σ` give the guarantees of this file. A
reuse of the calibration for one response can need a larger `δ`.

## The proof

A selected keyword has a count of at least `H_(k)`, and a keyword that is not selected has a count of at most `H_(k+1)`. Their
difference is at least `d_k`, and it changes by at most `2 r`. For the sharpness, `r` documents change their vote from the keyword
`x` to the keyword `y`, where `y` comes first in the public order. For the privacy there are two cases. If the two sets are equal,
the output is a post-processing of one Gaussian mechanism with sensitivity `2 r`. If the two sets are different, both gaps are at
most `2 r`, and the mechanism releases a set with probability exactly `δ₁` for both data sets.

## The published statement

Algorithm 2 of arXiv 2602.14374v1 (TopKWithPTR) prints the shift `Φ(1 - δ; 0, 2σ)`, without the symbol for the inverse. The proof of
Theorem A.10 gives the upper-tail probability `δ` to this shift. We therefore read it as the Gaussian quantile `2 σ z`, where `z` is the
`1 - δ₁` quantile of the standard normal law. This agrees with the explicit inverse in Theorem 7 of arXiv 2511.04332v1. With this
reading, `kwPTR 2 σ z k` models the test `max(2, d_k) + N(0, 4 σ²) - 2 σ z > 2` for a fixed public `k` and an unordered output set.
Theorem A.10 is about one changed response. Its approximate Rényi guarantee stays valid for orders above one: it is the case `r = 1` of
`kwPTR_approxRenyi`. The paper makes no claim about a patient with several documents. The patient-level results here are about the
additional neighbour relation of this file.

We use the definition of approximate Rényi differential privacy with conditioning events: Definition A.5 of arXiv 2602.14374v1, which
credits Bun and Steinke (2016) and Zhu and Wang (2022). The Lean statement is for each fixed order `α > 1` (`ApproxRenyiLE`). Its proof
uses the same conditioning events for all these orders. The order one is not covered.

Modelling choices: the number `N` of documents is public and fixed; neighbours replace documents; ties are broken by a public order;
`k` is public and fixed, with `1 ≤ k < V`.

## Limits

* These results are about an unordered set. A release of a ranked list also needs control of the changes in the relative order of the
  selected keywords. The gap at the boundary alone does not give that control.
* The private choice of `k` is not in this file.
* The file does not prove that `kwPTR_dp` gives the smallest possible `δ`.

## Earlier work

Private selection of the top-`k` keywords by propose-test-release is known: Algorithm 5 of arXiv 2305.01639v2, Theorem 7 of
arXiv 2511.04332v1 and Theorem A.10 of arXiv 2602.14374v1. The patient-level calibration follows easily: bound the change of each count
by `r` and the change of the boundary gap by `2 r`, and scale the Gaussian test. This file gives the exact largest unstable gap for
fixed `N` and an explicit patient-level event for the calibration for one response.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The top-`k` set and the gap of a count vector -/

/-- Keyword `i` comes before keyword `j`: a larger count, or the same count and an earlier place in the fixed public order. -/
def KwBeats (h : ι → ℕ) (i j : ι) : Prop := h j < h i ∨ (h i = h j ∧ i < j)

instance (h : ι → ℕ) (i j : ι) : Decidable (KwBeats h i j) := by unfold KwBeats; infer_instance

/-- The set of the `k` most frequent keywords: fewer than `k` keywords come before the keyword. It is an unordered set. -/
def topKw (h : ι → ℕ) (k : ℕ) : Finset ι := {i | #{j | KwBeats h j i} < k}

/-- The `m`-th largest count `H_(m)` (with repetitions): the largest `t` such that at least `m` keywords have a count of at
least `t`. -/
def kthCount (h : ι → ℕ) (m : ℕ) : ℕ := Nat.findGreatest (fun t => m ≤ #{i | t ≤ h i}) (univ.sup h)

/-- The gap `d_k = H_(k) - H_(k+1)`. The subtraction is not truncated, see `kthCount_succ_le`. -/
def kwGap (h : ι → ℕ) (k : ℕ) : ℕ := kthCount h k - kthCount h (k + 1)

omit [LinearOrder ι] in
/-- The defining property of the `m`-th largest count. -/
theorem le_kthCount_iff {h : ι → ℕ} {m : ℕ} (hm : 1 ≤ m) (hV : m ≤ Fintype.card ι) {t : ℕ} :
    t ≤ kthCount h m ↔ m ≤ #{i | t ≤ h i} := by
  constructor
  · intro ht
    have h0 : m ≤ #{i | kthCount h m ≤ h i} :=
      Nat.findGreatest_spec (P := fun t => m ≤ #{i | t ≤ h i}) (Nat.zero_le (univ.sup h)) (by simpa using hV)
    exact h0.trans (card_le_card fun i hi => by simp only [mem_filter_univ] at hi ⊢; omega)
  · intro ht
    refine Nat.le_findGreatest ?_ ht
    obtain ⟨i, hi⟩ := card_pos.1 (lt_of_lt_of_le hm ht)
    exact ((mem_filter_univ i).1 hi).trans (le_sup (mem_univ i))

omit [LinearOrder ι] in
theorem kthCount_succ_le {h : ι → ℕ} {k : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) :
    kthCount h (k + 1) ≤ kthCount h k :=
  (le_kthCount_iff hk hV.le).2 ((Nat.le_succ k).trans ((le_kthCount_iff (Nat.le_add_left 1 k) hV).1 le_rfl))

omit [Fintype ι] in
private theorem kwBeats_trans {h : ι → ℕ} {i j l : ι} (h1 : KwBeats h i j) (h2 : KwBeats h j l) : KwBeats h i l := by
  unfold KwBeats at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

omit [Fintype ι] in
private theorem kwBeats_irrefl (h : ι → ℕ) (i : ι) : ¬ KwBeats h i i := by simp [KwBeats]

omit [Fintype ι] in
private theorem kwBeats_total (h : ι → ℕ) {i j : ι} (hij : i ≠ j) : KwBeats h i j ∨ KwBeats h j i := by
  unfold KwBeats
  rcases lt_trichotomy (h i) (h j) with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases lt_or_gt_of_ne hij with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inl (Or.inl h1)

private theorem rank_lt {h : ι → ℕ} {i j : ι} (hij : KwBeats h i j) :
    #{l | KwBeats h l i} < #{l | KwBeats h l j} := by
  refine card_lt_card ((ssubset_iff_of_subset fun l hl => ?_).2 ⟨i, by simpa using hij, by simp [kwBeats_irrefl]⟩)
  simp only [mem_filter_univ] at hl ⊢
  exact kwBeats_trans hl hij

/-- The top-`k` set has exactly `k` keywords. -/
theorem card_topKw (h : ι → ℕ) {k : ℕ} (hV : k ≤ Fintype.card ι) : #(topKw h k) = k := by
  set f : ι → ℕ := fun i => #{l | KwBeats h l i} with hf
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    rcases kwBeats_total h hne with h1 | h1
    · exact (rank_lt h1).ne hij
    · exact (rank_lt h1).ne hij.symm
  have himg : univ.image f = range (Fintype.card ι) := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 ht
      refine mem_range.2 (card_lt_card ((ssubset_iff_of_subset (subset_univ _)).2 ⟨i, mem_univ i, ?_⟩))
      simp [kwBeats_irrefl]
    · rw [card_image_of_injective _ hinj, card_range, card_univ]
  have h2 : (topKw h k).image f = range k := by
    ext t
    simp only [mem_image, mem_range, topKw, mem_filter_univ]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro ht
      have : t ∈ univ.image f := by rw [himg]; exact mem_range.2 (ht.trans_le hV)
      obtain ⟨i, -, rfl⟩ := mem_image.1 this
      exact ⟨i, ht, rfl⟩
  rw [← card_image_of_injective _ hinj, h2, card_range]

/-- Each selected keyword has a count of at least `H_(k)`. -/
theorem kthCount_le_of_mem {h : ι → ℕ} {k : ℕ} (hk : 1 ≤ k) (hV : k ≤ Fintype.card ι) {i : ι} (hi : i ∈ topKw h k) :
    kthCount h k ≤ h i := by
  by_contra hlt
  have h1 := (le_kthCount_iff (h := h) hk hV).1 le_rfl
  have h2 : #{j | kthCount h k ≤ h j} ≤ #{j | KwBeats h j i} := card_le_card fun j hj => by
    simp only [mem_filter_univ] at hj ⊢
    left; omega
  have h3 : #{j | KwBeats h j i} < k := by simpa [topKw] using hi
  omega

/-- Each keyword that is not selected has a count of at most `H_(k+1)`. -/
theorem le_kthCount_of_notMem {h : ι → ℕ} {k : ℕ} (hV : k < Fintype.card ι) {j : ι} (hj : j ∉ topKw h k) :
    h j ≤ kthCount h (k + 1) := by
  rw [le_kthCount_iff (Nat.le_add_left 1 k) hV]
  have h1 : k ≤ #{l | KwBeats h l j} := by simpa [topKw] using hj
  have h2 : #{l | KwBeats h l j} < #{l | h j ≤ h l} := by
    refine card_lt_card ((ssubset_iff_of_subset fun l hl => ?_).2 ⟨j, by simp, by simp [kwBeats_irrefl]⟩)
    rw [mem_filter_univ] at hl ⊢
    rcases hl with hl | hl
    · exact hl.le
    · exact hl.1.ge
  omega

/-! ### Stability of the set -/

/-- **Stability for count vectors.** Each count can go up or down by at most `r`. If the gap is more than `2 r`, then the set
of the `k` most frequent keywords does not change. -/
theorem topKw_eq_of_gap {h h' : ι → ℕ} {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι)
    (hr : ∀ i, h i ≤ h' i + r ∧ h' i ≤ h i + r) (hgap : 2 * r < kwGap h k) : topKw h k = topKw h' k := by
  refine eq_of_subset_of_card_le (fun i hi => ?_) (by rw [card_topKw h hV.le, card_topKw h' hV.le])
  -- only the other selected keywords can come before `i` in the new counts
  have h1 : ({j | KwBeats h' j i} : Finset ι) ⊆ (topKw h k).erase i := fun j hj => by
    have hj' : KwBeats h' j i := by simpa using hj
    refine mem_erase.2 ⟨fun hji => kwBeats_irrefl h' i (hji ▸ hj'), ?_⟩
    by_contra hjk
    have a := kthCount_le_of_mem hk hV.le hi
    have b := le_kthCount_of_notMem hV hjk
    have c := hr i
    have d := hr j
    unfold kwGap at hgap
    unfold KwBeats at hj'
    omega
  have h2 := card_le_card h1
  rw [card_erase_of_mem hi, card_topKw h hV.le] at h2
  simp only [topKw, mem_filter_univ]
  omega

omit [LinearOrder ι] in
private theorem kthCount_le_add {h h' : ι → ℕ} {m r : ℕ} (hm : 1 ≤ m) (hV : m ≤ Fintype.card ι)
    (hr : ∀ i, h i ≤ h' i + r) : kthCount h m ≤ kthCount h' m + r := by
  have h1 := (le_kthCount_iff (h := h) hm hV).1 le_rfl
  have h2 : kthCount h m - r ≤ kthCount h' m := (le_kthCount_iff hm hV).2 (h1.trans (card_le_card fun i hi => by
    simp only [mem_filter_univ] at hi ⊢
    have := hr i
    omega))
  omega

omit [LinearOrder ι] in
/-- The gap changes by at most `2 r`. -/
theorem kwGap_le_add {h h' : ι → ℕ} {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι)
    (hr : ∀ i, h i ≤ h' i + r ∧ h' i ≤ h i + r) : kwGap h k ≤ kwGap h' k + 2 * r := by
  have a := kthCount_le_add hk hV.le fun i => (hr i).1
  have b := kthCount_le_add (Nat.le_add_left 1 k) hV fun i => (hr i).2
  unfold kwGap
  omega

/-! ### Data sets: `N` documents, each votes for a set of keywords -/

variable {N : ℕ}

/-- The number of documents that contain keyword `i`. -/
def kwCount (R : Fin N → Finset ι) (i : ι) : ℕ := #{n | i ∈ R n}

/-- Two data sets of `N` documents that differ in at most `r` documents (replacement: one patient owns these documents). -/
def ReplaceDocs (r : ℕ) (R R' : Fin N → Finset ι) : Prop := #{n | R n ≠ R' n} ≤ r

omit [Fintype ι] in
theorem ReplaceDocs.symm {r : ℕ} {R R' : Fin N → Finset ι} (h : ReplaceDocs r R R') : ReplaceDocs r R' R := by
  unfold ReplaceDocs at *
  simpa only [ne_comm] using h

omit [Fintype ι] in
private theorem kwCount_le_add {r : ℕ} {R R' : Fin N → Finset ι} (h : ReplaceDocs r R R') (i : ι) :
    kwCount R i ≤ kwCount R' i + r := by
  have h1 : ({n | i ∈ R n} : Finset (Fin N)) ⊆ ({n | i ∈ R' n} : Finset (Fin N)) ∪ ({n | R n ≠ R' n} : Finset (Fin N)) :=
      fun n hn => by
    simp only [mem_union, mem_filter_univ] at hn ⊢
    by_cases he : R n = R' n
    · exact Or.inl (he ▸ hn)
    · exact Or.inr he
  exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))

omit [Fintype ι] in
/-- A patient with `r` documents moves each count by at most `r`, up or down. -/
theorem ReplaceDocs.count {r : ℕ} {R R' : Fin N → Finset ι} (h : ReplaceDocs r R R') (i : ι) :
    kwCount R i ≤ kwCount R' i + r ∧ kwCount R' i ≤ kwCount R i + r :=
  ⟨kwCount_le_add h i, kwCount_le_add h.symm i⟩

/-- **Patient-level keyword stability.** If the gap is more than `2 r`, then no replacement of `r` documents changes the set of
the `k` most frequent keywords. -/
theorem keywords_stable {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) {R R' : Fin N → Finset ι}
    (hR : ReplaceDocs r R R') (hgap : 2 * r < kwGap (kwCount R) k) : topKw (kwCount R) k = topKw (kwCount R') k :=
  topKw_eq_of_gap hk hV hR.count hgap

/-! ### Sharpness -/

private theorem card_lt_place (e : Fin (Fintype.card ι) ≃o ι) (m : Fin (Fintype.card ι)) :
    #{i | i < e m} = (m : ℕ) := by
  have : ({i | i < e m} : Finset ι) = (Iio m).map e.toEquiv.toEmbedding := by
    ext i
    simp only [mem_filter_univ, mem_map_equiv, mem_Iio]
    exact (e.symm_apply_lt (x := m) (y := i)).symm
  rw [this, card_map, Fin.card_Iio]

private theorem card_val_lt {m : ℕ} (hm : m ≤ N) : #{n : Fin N | (n : ℕ) < m} = m := by
  rw [Fin.card_filter_val_lt, min_eq_right hm]

/-- **The witness.** For all `1 ≤ r ≤ N` and `1 ≤ k < V` there are two data sets that differ in `r` documents, have different
top-`k` sets, and the gap of the first data set is `min N (2 r)`. -/
theorem exists_unstable {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (hr : 1 ≤ r) (hrN : r ≤ N) :
    ∃ R R' : Fin N → Finset ι, ReplaceDocs r R R' ∧ topKw (kwCount R) k ≠ topKw (kwCount R') k ∧
      kwGap (kwCount R) k = min N (2 * r) := by
  -- `y` has the place `k` of the public order, `x` has the place `k + 1`, `A` has the places before `y`
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  set y : ι := e ⟨k - 1, by omega⟩ with hy
  set x : ι := e ⟨k, hV⟩ with hx
  have hyx : y < x := e.lt_iff_lt.2 (Fin.mk_lt_mk.2 (by omega))
  have cA : #{i | i < y} = k - 1 := card_lt_place e _
  set A : Finset ι := {i | i < y} with hA
  have memA : ∀ i, i ∈ A ↔ i < y := fun i => by simp [hA]
  have hxA : x ∉ A := fun h => lt_asymm hyx ((memA x).1 h)
  have hyA : y ∉ A := fun h => lt_irrefl _ ((memA y).1 h)
  set m := min N (2 * r) with hm
  have hmN : m ≤ N := min_le_left _ _
  have hrm : r ≤ m := le_min hrN (by omega)
  have hm2 : m ≤ 2 * r := min_le_right _ _
  let R : Fin N → Finset ι := fun n => A ∪ if (n : ℕ) < m then {x} else ∅
  let R' : Fin N → Finset ι := fun n => A ∪ if (n : ℕ) < r then {y} else if (n : ℕ) < m then {x} else ∅
  -- the counts
  have RA : ∀ i ∈ A, kwCount R i = N := fun i hi => by simp [kwCount, R, hi]
  have RA' : ∀ i ∈ A, kwCount R' i = N := fun i hi => by simp [kwCount, R', hi]
  have Rx : kwCount R x = m := by
    rw [← card_val_lt hmN]
    refine congrArg card (filter_congr fun n _ => ?_)
    simp only [R, mem_union, hxA, false_or]
    split_ifs with h1 <;> simp [h1]
  have R0 : ∀ i, i ∉ A → i ≠ x → kwCount R i = 0 := fun i hi hix => by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun n _ => ?_)
    simp only [R, mem_union, hi, false_or]
    split_ifs <;> simp [hix]
  have Ry' : kwCount R' y = r := by
    rw [← card_val_lt hrN]
    refine congrArg card (filter_congr fun n _ => ?_)
    simp only [R', mem_union, hyA, false_or]
    split_ifs with h1 h2 <;> simp [h1, hyx.ne]
  have Rx' : kwCount R' x ≤ m - r := by
    have h1 : ({n | x ∈ R' n} : Finset (Fin N)) ⊆ ({n | (n : ℕ) < m} : Finset (Fin N)) \
        ({n | (n : ℕ) < r} : Finset (Fin N)) :=
      fun n hn => by
        simp only [R', mem_filter_univ, mem_union, hxA, false_or] at hn
        simp only [mem_sdiff, mem_filter_univ]
        split_ifs at hn with h1 h2
        · exact absurd (mem_singleton.1 hn) hyx.ne'
        · exact ⟨h2, h1⟩
        · simp at hn
    refine (card_le_card h1).trans (le_of_eq ?_)
    rw [card_sdiff_of_subset (fun n hn => by simp only [mem_filter_univ] at hn ⊢; omega), card_val_lt hmN,
      card_val_lt hrN]
  refine ⟨R, R', ?_, ?_, ?_⟩
  · -- only the first `r` documents change
    refine (card_le_card fun n hn => ?_).trans (card_val_lt hrN).le
    simp only [mem_filter_univ] at hn ⊢
    by_contra h1
    exact hn (by simp [R, R', h1])
  · -- `x` is in the first set and not in the second set
    intro heq
    have h1 : x ∈ topKw (kwCount R) k := by
      simp only [topKw, mem_filter_univ]
      refine lt_of_le_of_lt (card_le_card (t := A) fun i hi => ?_) (by omega)
      by_contra hiA
      have hi' : KwBeats (kwCount R) i x := by simpa using hi
      have hix : i ≠ x := fun h => kwBeats_irrefl _ x (h ▸ hi')
      have := R0 i hiA hix
      unfold KwBeats at hi'
      omega
    rw [heq] at h1
    simp only [topKw, mem_filter_univ] at h1
    refine absurd h1 (not_lt.2 ?_)
    have h2 : insert y A ⊆ ({j | KwBeats (kwCount R') j x} : Finset ι) := fun i hi => by
      rw [mem_filter_univ]
      rcases mem_insert.1 hi with hi | hi
      · rw [hi]
        rcases Nat.lt_or_ge (kwCount R' x) (kwCount R' y) with h3 | h3
        · exact Or.inl h3
        · exact Or.inr ⟨by omega, hyx⟩
      · have := RA' i hi
        exact Or.inl (by omega)
    have h3 := card_le_card h2
    rw [card_insert_of_notMem hyA] at h3
    omega
  · -- the two order statistics
    have cx : #(insert x A) = k := by rw [card_insert_of_notMem hxA]; omega
    have h1 : m ≤ kthCount (kwCount R) k := by
      rw [le_kthCount_iff hk hV.le]
      refine cx.symm.le.trans (card_le_card fun i hi => ?_)
      simp only [mem_filter_univ]
      rcases mem_insert.1 hi with rfl | hi
      · exact Rx.ge
      · rw [RA i hi]; exact hmN
    have h2 : kthCount (kwCount R) k ≤ m := by
      by_contra hlt
      have h3 := (le_kthCount_iff (h := kwCount R) hk hV.le).1 (Nat.lt_of_not_le hlt)
      have h4 : #{i | m.succ ≤ kwCount R i} ≤ #A := card_le_card fun i hi => by
        simp only [mem_filter_univ] at hi
        by_contra hiA
        by_cases hix : i = x
        · subst hix; omega
        · have := R0 i hiA hix; omega
      omega
    have h3 : kthCount (kwCount R) (k + 1) = 0 := by
      by_contra hne
      have h3 := (le_kthCount_iff (h := kwCount R) (Nat.le_add_left 1 k) hV).1 (Nat.one_le_iff_ne_zero.2 hne)
      have h4 : #{i | 1 ≤ kwCount R i} ≤ #(insert x A) := card_le_card fun i hi => by
        simp only [mem_filter_univ] at hi
        by_contra hiA
        rw [mem_insert, not_or] at hiA
        have := R0 i hiA.2 hiA.1; omega
      omega
    unfold kwGap
    omega

omit [LinearOrder ι] in
private theorem kwGap_le_docs [DecidableEq ι] {k : ℕ} (R : Fin N → Finset ι) :
    kwGap (fun i => #{n | i ∈ R n}) k ≤ N := by
  refine (Nat.sub_le _ _).trans ((Nat.findGreatest_le _).trans (Finset.sup_le fun i _ => ?_))
  exact (card_le_univ _).trans (Fintype.card_fin N).le

/-- **The largest unstable gap is exactly `min N (2 r)`**, and it is attained. -/
theorem isGreatest_unstable_gap {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (hr : 1 ≤ r) (hrN : r ≤ N) :
    IsGreatest {g | ∃ R R' : Fin N → Finset ι, ReplaceDocs r R R' ∧ topKw (kwCount R) k ≠ topKw (kwCount R') k ∧
      kwGap (kwCount R) k = g} (min N (2 * r)) := by
  refine ⟨exists_unstable hk hV hr hrN, ?_⟩
  rintro g ⟨R, R', hR, hne, rfl⟩
  exact le_min (kwGap_le_docs R) (not_lt.1 fun hg => hne (keywords_stable hk hV hR hg))

/-- **The threshold `2 r` is sharp.** For `N ≥ 2 r` documents, the test "the gap is more than `T`" is safe for each patient with
`r` documents if and only if `T ≥ 2 r`. -/
theorem stable_threshold_iff {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (hr : 1 ≤ r) (hN : 2 * r ≤ N) (T : ℕ) :
    (∀ R R' : Fin N → Finset ι, ReplaceDocs r R R' → T < kwGap (kwCount R) k →
      topKw (kwCount R) k = topKw (kwCount R') k) ↔ 2 * r ≤ T := by
  constructor
  · intro h
    obtain ⟨R, R', hR, hne, hg⟩ := exists_unstable (N := N) hk hV hr (by omega)
    by_contra hT
    exact hne (h R R' hR (by omega))
  · intro hT R R' hR hg
    exact keywords_stable hk hV hR (by omega)

/-- **The threshold `2` does not give stability for `r ≥ 2` changed documents** (general form, `N ≥ 2 r`): the gap is `2 r > 2`, and the
set changes. This is a deterministic statement; `kwPTR_two_leak` is the statement about the randomised mechanism. -/
theorem threshold_two_fails {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (hr : 2 ≤ r) (hN : 2 * r ≤ N) :
    ∃ R R' : Fin N → Finset ι, ReplaceDocs r R R' ∧ 2 < kwGap (kwCount R) k ∧
      topKw (kwCount R) k ≠ topKw (kwCount R') k := by
  obtain ⟨R, R', hR, hne, hg⟩ := exists_unstable (N := N) hk hV (by omega : 1 ≤ r) (by omega)
  exact ⟨R, R', hR, by omega, hne⟩

/-- **An explicit pair of count vectors.** Two keywords, `r = 2`, `k = 1`: the counts `(0, 4)` and `(2, 2)`. Each count changes by
`2`, the gap is `4 > 2`, and the most frequent keyword changes. -/
theorem threshold_two_fails_explicit :
    (∀ i, (![0, 4] : Fin 2 → ℕ) i ≤ (![2, 2] : Fin 2 → ℕ) i + 2 ∧ (![2, 2] : Fin 2 → ℕ) i ≤ (![0, 4] : Fin 2 → ℕ) i + 2) ∧
      kwGap (![0, 4] : Fin 2 → ℕ) 1 = 4 ∧ topKw (![0, 4] : Fin 2 → ℕ) 1 = {1} ∧
      topKw (![2, 2] : Fin 2 → ℕ) 1 = {0} := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### The propose-test-release mechanism -/

/-- The output of the mechanism: a failure symbol, or a set of keywords. -/
inductive KwRelease (ι : Type*)
  /-- The test did not pass. -/
  | fail : KwRelease ι
  /-- The test passed and the set is released. -/
  | set (K : Finset ι) : KwRelease ι

instance : MeasurableSpace (KwRelease ι) := ⊤

instance : DiscreteMeasurableSpace (KwRelease ι) := ⟨fun _ => trivial⟩

/-- **Propose-test-release for the top-`k` keywords** with the threshold `u`, the noise multiplier `σ` and the quantile `z`:
draw `Z ∼ N(0, 1)` and release the set if `max u d_k + u σ Z - u σ z > u`. The standard deviation of the noise is `u σ`. The
threshold `u = 2` is the printed mechanism when its shift is read as a quantile, `u = 2 r` is the mechanism
for a patient with `r` documents. -/
noncomputable def kwPTR (u σ z : ℝ) (k : ℕ) (R : Fin N → Finset ι) : Measure (KwRelease ι) :=
  (gaussianReal 0 1).map fun w =>
    if u < max u (kwGap (kwCount R) k) + u * σ * w - u * σ * z then .set (topKw (kwCount R) k) else .fail

/-- The law of the output for the set `K` and the score `t`: the set `K` if `w + t > 0`, a failure otherwise. -/
private noncomputable def kwLaw (t : ℝ) (K : Finset ι) : Measure (KwRelease ι) :=
  (gaussianReal 0 1).map fun w => if 0 < w + t then .set K else .fail

omit [Fintype ι] [LinearOrder ι] in
private theorem measurable_kwStep (t : ℝ) (K : Finset ι) :
    Measurable fun w : ℝ => if 0 < w + t then KwRelease.set K else .fail :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_id.add_const t)) measurable_const measurable_const

/-- The score of a data set. -/
private noncomputable def kwScore (u σ z : ℝ) (k : ℕ) (R : Fin N → Finset ι) : ℝ :=
  (max u (kwGap (kwCount R) k) - u) / (u * σ) - z

private theorem kwPTR_eq {u σ : ℝ} (hu : 0 < u) (hσ : 0 < σ) (z : ℝ) (k : ℕ) (R : Fin N → Finset ι) :
    kwPTR u σ z k R = kwLaw (kwScore u σ z k R) (topKw (kwCount R) k) := by
  unfold kwPTR kwLaw kwScore
  congr 1
  funext w
  have hs := mul_pos hu hσ
  have h1 : max u (kwGap (kwCount R) k : ℝ) + u * σ * w - u * σ * z - u =
      u * σ * (w + ((max u (kwGap (kwCount R) k : ℝ) - u) / (u * σ) - z)) := by field_simp; ring
  refine if_congr ?_ rfl rfl
  rw [← sub_pos, h1, mul_pos_iff_of_pos_left hs]

omit [Fintype ι] [LinearOrder ι] in
/-- The law has two atoms. -/
private theorem kwLaw_eq (t : ℝ) (K : Finset ι) :
    kwLaw t K = Curve.stdNormalCDF t • Measure.dirac (.set K) + Curve.stdNormalCDF (-t) • Measure.dirac .fail := by
  have h1 : gaussianReal 0 1 {w | 0 < w + t} = Curve.stdNormalCDF t := by
    have e : {w : ℝ | 0 < w + t} = (Set.Iic (-t))ᶜ := by ext w; simp [neg_lt_iff_pos_add]
    rw [e, prob_compl_eq_one_sub measurableSet_Iic]
    have := Curve.stdNormalCDF_neg (-t)
    rw [neg_neg] at this
    exact this.symm
  have h2 : gaussianReal 0 1 {w | ¬ 0 < w + t} = Curve.stdNormalCDF (-t) := by
    have e : {w : ℝ | ¬ 0 < w + t} = Set.Iic (-t) := by ext w; simp [le_neg_iff_add_nonpos_right, not_lt]
    rw [e]; rfl
  ext S hS
  rw [kwLaw, Measure.map_apply (measurable_kwStep t K) hS]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  by_cases a : KwRelease.set K ∈ S <;> by_cases b : KwRelease.fail ∈ S
  · have e : (fun w : ℝ => if 0 < w + t then KwRelease.set K else .fail) ⁻¹' S = Set.univ := by
      ext w; by_cases hw : 0 < w + t <;> simp [hw, a, b]
    rw [e, measure_univ, ← h1, ← h2]
    have := measure_add_measure_compl (μ := gaussianReal 0 1)
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_id.add_const t))
    simpa [a, b, Set.compl_ofPred] using this.symm
  · have e : (fun w : ℝ => if 0 < w + t then KwRelease.set K else .fail) ⁻¹' S = {w | 0 < w + t} := by
      ext w; by_cases hw : 0 < w + t <;> simp [hw, a, b]
    rw [e, h1]; simp [a, b]
  · have e : (fun w : ℝ => if 0 < w + t then KwRelease.set K else .fail) ⁻¹' S = {w | ¬ 0 < w + t} := by
      ext w
      rw [Set.mem_preimage, Set.mem_ofPred_eq]
      by_cases hw : 0 < w + t
      · rw [ite_eq_left hw]; exact iff_of_false a (not_not.2 hw)
      · rw [ite_eq_right hw]; exact iff_of_true b hw
    rw [e, h2]; simp [a, b]
  · have e : (fun w : ℝ => if 0 < w + t then KwRelease.set K else .fail) ⁻¹' S = ∅ := by
      ext w; by_cases hw : 0 < w + t <;> simp [hw, a, b]
    rw [e]; simp [a, b]

private instance (t : ℝ) (K : Finset ι) : IsProbabilityMeasure (kwLaw t K) := by
  unfold kwLaw; infer_instance

/-- The mechanism gives a probability measure. -/
instance (u σ z : ℝ) (k : ℕ) (R : Fin N → Finset ι) : IsProbabilityMeasure (kwPTR u σ z k R) := by
  unfold kwPTR; infer_instance

/-- **The probability of a release** is `Φ((max u d_k - u) / (u σ) - z)`. -/
theorem kwPTR_release {u σ : ℝ} (hu : 0 < u) (hσ : 0 < σ) (z : ℝ) (k : ℕ) (R : Fin N → Finset ι) :
    kwPTR u σ z k R {.set (topKw (kwCount R) k)} =
      Curve.stdNormalCDF ((max u (kwGap (kwCount R) k) - u) / (u * σ) - z) := by
  rw [kwPTR_eq hu hσ, kwLaw_eq]
  simp [kwScore]

/-- A set that is not the top-`k` set is never released. -/
theorem kwPTR_other {u σ : ℝ} (hu : 0 < u) (hσ : 0 < σ) (z : ℝ) (k : ℕ) (R : Fin N → Finset ι) {K : Finset ι}
    (hK : topKw (kwCount R) k ≠ K) : kwPTR u σ z k R {.set K} = 0 := by
  rw [kwPTR_eq hu hσ, kwLaw_eq]
  simp [hK]

/-! ### Privacy of the mechanism with the threshold `2 r` -/

omit [Fintype ι] [LinearOrder ι] in
/-- The same set, two scores: post-processing of one Gaussian mechanism. -/
private theorem kwLaw_indist (t t' : ℝ) (K : Finset ι) : Indist (Curve.gdp |t' - t|) (kwLaw t K) (kwLaw t' K) := by
  have h := ((gaussianReal_isGDPNoise 1 one_ne_zero).shift (t' - t)).map (measurable_kwStep t K)
  rw [Measure.map_map (measurable_kwStep t K) (by fun_prop)] at h
  have e : (fun w : ℝ => if 0 < w + t then KwRelease.set K else .fail) ∘ (fun z => z + (t' - t)) =
      fun w : ℝ => if 0 < w + t' then KwRelease.set K else .fail := by
    funext w
    simp only [Function.comp, add_assoc, sub_add_cancel]
  rw [e] at h
  simpa [kwLaw] using h

private theorem kwScore_sub_le {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (hr : 1 ≤ r) {σ : ℝ} (hσ : 0 < σ) (z : ℝ)
    {R R' : Fin N → Finset ι} (hR : ReplaceDocs r R R') :
    |kwScore (2 * r) σ z k R' - kwScore (2 * r) σ z k R| ≤ 1 / σ := by
  have hr0 : (0 : ℝ) < 2 * r := by have : (1 : ℝ) ≤ r := by exact_mod_cast hr
                                   linarith
  have a : (kwGap (kwCount R) k : ℝ) ≤ kwGap (kwCount R') k + 2 * r := by exact_mod_cast kwGap_le_add hk hV hR.count
  have b : (kwGap (kwCount R') k : ℝ) ≤ kwGap (kwCount R) k + 2 * r := by
    exact_mod_cast kwGap_le_add hk hV hR.symm.count
  have e : kwScore (2 * r) σ z k R' - kwScore (2 * r) σ z k R =
      (max (2 * r : ℝ) (kwGap (kwCount R') k) - max (2 * r : ℝ) (kwGap (kwCount R) k)) / (2 * r * σ) := by
    unfold kwScore; ring
  have h1 : |max (2 * r : ℝ) (kwGap (kwCount R') k) - max (2 * r : ℝ) (kwGap (kwCount R) k)| ≤ 2 * r := by
    rw [max_comm (2 * r : ℝ), max_comm (2 * r : ℝ)]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [e, abs_div, abs_of_pos (mul_pos hr0 hσ), div_le_div_iff₀ (mul_pos hr0 hσ) hσ]
  nlinarith

/-- If the sets differ, then the gap is at most `2 r`, and the score is `-z`. -/
private theorem kwScore_of_ne {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (σ z : ℝ)
    {R R' : Fin N → Finset ι} (hR : ReplaceDocs r R R') (hne : topKw (kwCount R) k ≠ topKw (kwCount R') k) :
    kwScore (2 * r) σ z k R = -z := by
  have h1 : kwGap (kwCount R) k ≤ 2 * r := not_lt.1 fun hg => hne (keywords_stable hk hV hR hg)
  have h2 : (kwGap (kwCount R) k : ℝ) ≤ 2 * r := by exact_mod_cast h1
  rw [kwScore, max_eq_left h2, sub_self, zero_div, zero_sub]

/-- **Privacy of the repaired mechanism.** Let `Φ(-z) = δ₁` (so `z` is the `1 - δ₁` quantile). The mechanism with the threshold
`2 r` and the noise `N(0, (2 r σ)²)` is `(ε, max δ₁ δ(ε; 1/σ))`-differentially private for the replacement of `r` documents, for
each `ε ≥ 0`. Here `δ(ε; μ)` is the exact profile of the Gaussian mechanism. The two parts are not added: a pair of data sets
either has the same set (then only the Gaussian part counts) or has two gaps of at most `2 r` (then only `δ₁` counts). -/
theorem kwPTR_dp {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (hr : 1 ≤ r) {σ : ℝ} (hσ : 0 < σ) {z : ℝ} {δ₁ : ℝ≥0∞}
    (hz : Curve.stdNormalCDF (-z) = δ₁) {ε : ℝ} (hε : 0 ≤ ε) :
    DP (ReplaceDocs r) (Curve.approx ε (max δ₁ (deltaGauss ε (1 / σ))))
      (kwPTR (2 * r) σ z k : (Fin N → Finset ι) → Measure (KwRelease ι)) := by
  intro R R' hR
  have hr0 : (0 : ℝ) < 2 * r := by have : (1 : ℝ) ≤ r := by exact_mod_cast hr
                                   linarith
  change Indist _ _ _
  rw [kwPTR_eq hr0 hσ, kwPTR_eq hr0 hσ]
  by_cases hK : topKw (kwCount R) k = topKw (kwCount R') k
  · rw [hK]
    exact (((kwLaw_indist _ _ _).mono (Curve.gdp_mono (kwScore_sub_le hk hV hr hσ z hR))).approx_of_gdp
      (one_div_pos.2 hσ) hε).mono (Curve.approx_mono le_rfl (le_max_right _ _))
  · rw [kwScore_of_ne hk hV σ z hR hK, kwScore_of_ne hk hV σ z hR.symm (Ne.symm hK), kwLaw_eq, kwLaw_eq, hz]
    intro S hS
    have h1 := Curve.approx_inflationary hε (0 : ℝ≥0∞)
    simp only [Curve.approx_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    set F := Curve.stdNormalCDF (- -z) * Measure.dirac (KwRelease.fail : KwRelease ι) S
    have h2 : F ≤ ENNReal.ofReal (Real.exp ε) * F := by simpa using h1 F
    calc δ₁ * Measure.dirac (KwRelease.set (topKw (kwCount R') k)) S + F
        ≤ δ₁ * 1 + ENNReal.ofReal (Real.exp ε) * F := by gcongr; exact prob_le_one
      _ ≤ ENNReal.ofReal (Real.exp ε) * (δ₁ * Measure.dirac (KwRelease.set (topKw (kwCount R) k)) S + F) +
          max δ₁ (deltaGauss ε (1 / σ)) := by
        rw [mul_one, add_comm]
        gcongr
        · exact le_add_self
        · exact le_max_left _ _

/-- `δ`-approximate `(α, ε)`-Rényi differential privacy for a pair of measures: after conditioning on two events of probability
at least `1 - δ`, the Rényi bound `RenyiLE α ε` holds. This is for one fixed order `α`, so the events can depend on `α`. Definition A.5
of arXiv 2602.14374v1 chooses the events before the order. -/
def ApproxRenyiLE {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ≥0∞) (α ε : ℝ) (P Q : Measure Ω) : Prop :=
  ∃ E E' : Set Ω, MeasurableSet E ∧ MeasurableSet E' ∧ 1 - δ ≤ P E ∧ 1 - δ ≤ Q E' ∧ RenyiLE α ε (P[|E]) (Q[|E'])

private theorem renyiLE_self {Ω : Type*} [MeasurableSpace Ω] {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (P : Measure Ω)
    [IsProbabilityMeasure P] : RenyiLE α ε P P := by
  refine ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
  have h1 : ∫⁻ x, P.rnDeriv P x ^ α ∂P = 1 := by
    rw [lintegral_congr_ae (g := fun _ => 1) ((Measure.rnDeriv_self P).mono fun x hx => by simp [hx])]
    simp
  rw [h1, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg (by linarith) hε))

private theorem stdNormalCDF_eq_ofReal (t : ℝ) : Curve.stdNormalCDF t = ENNReal.ofReal (normCDF t) :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

private theorem normCDF_pos' (t : ℝ) : 0 < normCDF t := ENNReal.toReal_pos (Curve.stdNormalCDF_pos t).ne' (measure_ne_top _ _)

private theorem normCDF_neg' (t : ℝ) : normCDF (-t) = 1 - normCDF t := by
  have h := Curve.stdNormalCDF_neg t
  have h1 := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_sub_of_le (Curve.stdNormalCDF_le_one t) ENNReal.one_ne_top, ENNReal.toReal_one] at h1

omit [Fintype ι] [LinearOrder ι] in
/-- The Rényi bound for two scores and one set. -/
private theorem kwLaw_renyi {α μ : ℝ} (hα : 1 < α) (t t' : ℝ) (hμ : |t - t'| ≤ μ) (K : Finset ι) :
    RenyiLE α (α * μ ^ 2 / 2) (kwLaw t K) (kwLaw t' K) := by
  classical
  have hp := normCDF_pos' t
  have hq := normCDF_pos' t'
  have hp' := normCDF_pos' (-t)
  have hq' := normCDF_pos' (-t')
  let f : KwRelease ι → ℝ≥0∞ := fun x => match x with
    | .fail => ENNReal.ofReal (normCDF (-t) / normCDF (-t'))
    | .set _ => ENNReal.ofReal (normCDF t / normCDF t')
  have hf : Measurable f := Measurable.of_discrete
  have hint : ∀ g : KwRelease ι → ℝ≥0∞, ∫⁻ x, g x ∂(kwLaw t' K) =
      ENNReal.ofReal (normCDF t') * g (.set K) + ENNReal.ofReal (normCDF (-t')) * g .fail := fun g => by
    rw [kwLaw_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      stdNormalCDF_eq_ofReal, stdNormalCDF_eq_ofReal, smul_eq_mul, smul_eq_mul]
  have hden : kwLaw t K = (kwLaw t' K).withDensity f := by
    ext S hS
    rw [withDensity_apply _ hS, ← lintegral_indicator hS, hint, kwLaw_eq]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, stdNormalCDF_eq_ofReal]
    have e1 : ENNReal.ofReal (normCDF t') * ENNReal.ofReal (normCDF t / normCDF t') = ENNReal.ofReal (normCDF t) := by
      rw [← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne']
    have e2 : ENNReal.ofReal (normCDF (-t')) * ENNReal.ofReal (normCDF (-t) / normCDF (-t')) =
        ENNReal.ofReal (normCDF (-t)) := by
      rw [← ENNReal.ofReal_mul hq'.le, mul_div_cancel₀ _ hq'.ne']
    by_cases a : KwRelease.set K ∈ S <;> by_cases b : KwRelease.fail ∈ S <;> simp [a, b, f, e1, e2]
  refine ⟨hden ▸ withDensity_absolutelyContinuous _ _, ?_⟩
  have h1 : ∫⁻ x, (kwLaw t K).rnDeriv (kwLaw t' K) x ^ α ∂(kwLaw t' K) = ∫⁻ x, f x ^ α ∂(kwLaw t' K) := by
    refine lintegral_congr_ae ?_
    rw [hden]
    exact (Measure.rnDeriv_withDensity (kwLaw t' K) hf).mono fun x hx => by simp only [hx]
  -- one atom
  have h2 : ∀ {p q : ℝ}, 0 < p → 0 < q →
      ENNReal.ofReal q * ENNReal.ofReal (p / q) ^ α = ENNReal.ofReal (p ^ α * q ^ (1 - α)) := fun {p q} hp hq => by
    rw [ENNReal.ofReal_rpow_of_pos (div_pos hp hq), ← ENNReal.ofReal_mul hq.le, Real.div_rpow hp.le hq.le,
      Real.rpow_sub hq, Real.rpow_one]
    congr 1
    field_simp
  rw [h1, hint]
  simp only [f]
  rw [h2 hp hq, h2 hp' hq', ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := bitMoment_le_gaussian hα.le (t - t') t'
  rw [bitMoment, add_sub_cancel, ← normCDF_neg', ← normCDF_neg'] at h3
  refine h3.trans (Real.exp_le_exp.2 ?_)
  have h4 : (t - t') ^ 2 ≤ μ ^ 2 := sq_le_sq' (by linarith [neg_abs_le (t - t')]) ((le_abs_self _).trans hμ)
  have h5 : 0 ≤ α * (α - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h4 h5]

/-- **Privacy of the repaired mechanism in the Rényi form.** The mechanism with the threshold `2 r` is `δ₁`-approximate
`(α, α / (2 σ²))`-Rényi differentially private for the replacement of `r` documents, for each `α > 1`. -/
theorem kwPTR_approxRenyi {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (hr : 1 ≤ r) {σ : ℝ} (hσ : 0 < σ) {z : ℝ}
    {δ₁ : ℝ≥0∞} (hz : Curve.stdNormalCDF (-z) = δ₁) {α : ℝ} (hα : 1 < α) {R R' : Fin N → Finset ι}
    (hR : ReplaceDocs r R R') :
    ApproxRenyiLE δ₁ α (α / (2 * σ ^ 2)) (kwPTR (2 * r) σ z k R) (kwPTR (2 * r) σ z k R') := by
  have hr0 : (0 : ℝ) < 2 * r := by have : (1 : ℝ) ≤ r := by exact_mod_cast hr
                                   linarith
  rw [kwPTR_eq hr0 hσ, kwPTR_eq hr0 hσ]
  by_cases hK : topKw (kwCount R) k = topKw (kwCount R') k
  · -- the same set: no conditioning
    refine ⟨Set.univ, Set.univ, .univ, .univ, by simp, by simp, ?_⟩
    rw [cond_univ, cond_univ, hK]
    have h := kwLaw_renyi hα (kwScore (2 * r) σ z k R) (kwScore (2 * r) σ z k R') (μ := 1 / σ)
      (by rw [abs_sub_comm]; exact kwScore_sub_le hk hV hr hσ z hR) (topKw (kwCount R') k)
    have e : α * (1 / σ) ^ 2 / 2 = α / (2 * σ ^ 2) := by field_simp
    rwa [e] at h
  · -- different sets: condition on the failure
    rw [kwScore_of_ne hk hV σ z hR hK, kwScore_of_ne hk hV σ z hR.symm (Ne.symm hK)]
    have hF : ∀ K : Finset ι, kwLaw (-z) K {KwRelease.fail} = 1 - δ₁ := fun K => by
      rw [kwLaw_eq, Curve.stdNormalCDF_neg (-z), hz]; simp
    have h0 : (1 : ℝ≥0∞) - δ₁ ≠ 0 := by
      rw [← hz, ← Curve.stdNormalCDF_neg]; exact (Curve.stdNormalCDF_pos _).ne'
    have hc : ∀ K : Finset ι, (kwLaw (-z) K)[|{KwRelease.fail}] = Measure.dirac KwRelease.fail := fun K => by
      rw [ProbabilityTheory.cond, Measure.restrict_singleton, hF, smul_smul,
        ENNReal.inv_mul_cancel h0 (ENNReal.sub_ne_top ENNReal.one_ne_top), one_smul]
    refine ⟨{.fail}, {.fail}, .of_discrete, .of_discrete, (hF _).ge, (hF _).ge, ?_⟩
    rw [hc, hc]
    exact renyiLE_self hα (by positivity) _

/-! ### The threshold `2` for a patient with several documents -/

/-- **The test for one response, applied to a patient with `r` documents.** The threshold is `2` and the noise is `N(0, (2 σ)²)`. For `N ≥ 2 r`
there are two data sets that differ in `r` documents such that the first one releases its set with the probability
`Φ((r - 1) / σ - z)`, and the second one never releases this set. For `r = 1` this probability is `δ₁ = Φ(-z)`. -/
theorem kwPTR_two_leak {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (hr : 1 ≤ r) (hN : 2 * r ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (z : ℝ) : ∃ (R R' : Fin N → Finset ι) (K : Finset ι), ReplaceDocs r R R' ∧
      kwPTR 2 σ z k R {.set K} = Curve.stdNormalCDF ((r - 1) / σ - z) ∧ kwPTR 2 σ z k R' {.set K} = 0 := by
  obtain ⟨R, R', hR, hne, hg⟩ := exists_unstable (N := N) hk hV hr (by omega)
  refine ⟨R, R', topKw (kwCount R) k, hR, ?_, kwPTR_other two_pos hσ z k R' hne.symm⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [kwPTR_release two_pos hσ, hg, min_eq_right hN]
  push_cast
  rw [max_eq_right (by linarith)]
  congr 2
  field_simp

/-- So each `(ε, δ)` guarantee of the test with the threshold `2` for the replacement of `r` documents has `δ ≥ Φ((r - 1) / σ - z)`, for each
`ε`. -/
theorem kwPTR_two_delta_ge {k r : ℕ} (hk : 1 ≤ k) (hV : k < Fintype.card ι) (hr : 1 ≤ r) (hN : 2 * r ≤ N) {σ : ℝ}
    (hσ : 0 < σ) {z ε : ℝ} {δ : ℝ≥0∞}
    (h : DP (ReplaceDocs r) (Curve.approx ε δ) (kwPTR 2 σ z k : (Fin N → Finset ι) → Measure (KwRelease ι))) :
    Curve.stdNormalCDF ((r - 1) / σ - z) ≤ δ := by
  obtain ⟨R, R', K, hR, h1, h2⟩ := kwPTR_two_leak (ι := ι) hk hV hr hN hσ z
  have h3 := (dp_iff.1 h) R' R hR.symm (S := {.set K}) .of_discrete
  rw [Curve.approx_apply, h1, h2, mul_zero, zero_add] at h3
  exact h3

end DPLean
