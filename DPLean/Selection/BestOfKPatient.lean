import DPLean.Core.Discrete
import DPLean.Core.Grouping
import DPLean.Lattice.Criterion
import Mathlib.Analysis.Analytic.Binomial

/-!
# Private hyperparameter tuning at the patient level: the exact pure-DP parameter

## The setting

We study the selection procedure of Papernot and Steinke, arXiv 2110.03620v2, Sections 3.1 to 3.4, with at least one run. One
*run* is one training with one choice of the hyperparameters. The run includes this choice, the trained model and all private
information that determines its score. A run is `ε₀`-differentially private (pure DP) for the change of one record. The tuning
procedure draws a number `K ≥ 1` of runs that does not depend on the data, does `K` independent runs, and releases the output of
the run with the best score. `K` is not released. One patient has at most `n` records. The question is the exact pure-DP
parameter of the released output for a change of the records of one patient.

**Conditions.** We assume `n ≥ 1`, `0 < γ < 1` and `η > -1`. The results about exactness, strict inequalities and the limit
also need `ε₀ > 0`. The upper bounds need only `ε₀ ≥ 0`. For `ε₀ = 0` the numbers `T_n`, `T(n ε₀)` and `n T(ε₀)` below are all
`0` (`tuned_zero_budget`), so they are not strictly ordered.

* `tunedLaw w s P` is the law of the released output. `P` is the law of one run, `s` is the score (a function of the output of the
  run), and `w k` is the probability of `K = k + 1`. If several runs have the best score, `winner` takes the run with the smallest
  index. `uniformTieLaw_eq` proves that a uniform choice among the runs with the best score gives the same law of the released
  output. (The law of the index of the winner can be different. The index is not released.)
* `geoMass γ` is the geometric law of `K`, with `P(K = k + 1) = γ (1 - γ)^k`. `tnbMass γ η` is the truncated negative binomial law
  of arXiv 2110.03620v2, Definition 1, with `0 < γ < 1` and `η > -1`. `tnbMass_one`: `η = 1` is the geometric law.
* Records are the indices `i : ι` of a data set `D : ∀ i, α i`. A patient is a group of a `Grouping ι U`. The record positions and
  their groups are public and fixed. Groups can overlap. Record adjacency is `(Grouping.record ι).Adj`, and patient adjacency is
  `G.Adj`: any subset of the records of one group can change, and all other records stay the same.

With `A = e^ε₀` put `u_j = A^(-j) / (1 + A)` (`breakLow`), `v_j = 1 - A^(-(n-1-j)) / (1 + A)` (`breakHigh`), and

`R_n = max_{0 ≤ j < n} (γ + (1 - γ) v_j) / (γ + (1 - γ) u_j)` (`rankFactor`),  `T_n = n ε₀ + (1 + η) log R_n` (`tunedEps`).

For the geometric law `T_n = n ε₀ + 2 log R_n` (`tunedEps_geometric`).

## The results

*Upper bound, for `ε₀ ≥ 0`.*

* `tuned_symIndist`: if the laws `P 0, …, P n` of one run have pure-DP parameter `ε₀` at each step, in both directions, then the
  laws of the released output for `P 0` and `P n` have the pure-DP parameter `T_n`, in both directions. The output space is an
  arbitrary measurable space and the score is an arbitrary measurable real function.
* `tuned_patient_dp` (and `geometric_patient_dp`): the same for data sets. Each patient has at most `n` records, and the record
  relation is reflexive and symmetric (for example replacement or zero-out).

*The number `T_n` is exact for each `n ≥ 1` and each `ε₀ > 0`.* Let the records be Boolean with the replacement relation, let each
patient have at most `n` records, and let one patient have exactly `n` records.

* `isLeast_tunedEps` (and `geometric_isLeast`): `T_n` is the least number `ε` such that the released output is `ε`-DP at the
  patient level for all mechanisms that are `ε₀`-DP at the record level, all output spaces (in `Type`) and all measurable scores.
* `isLeast_tunedEps_fin_three`: the least number is the same if the mechanisms have only three outputs.

*Is `T_n` attained?* The question has two meanings, and the two answers are different. Both are for `ε₀ > 0`.

* *As the exact parameter of one mechanism: yes.* `noisyCount_tuned_iff` (and `geometric_noisyCount_iff`): the run releases the
  number of true records of the patient plus discrete Laplace noise, which is an integer. The score is `rankScore j`, for one
  index `j` that attains the maximum in `R_n`. This index does not depend on `ε`. The released output is `ε`-DP at the patient
  level if and only if `T_n ≤ ε`.
* *As the ratio of the probabilities of one event: no.* `tuned_event_lt`: for each mechanism and each measurable event of positive
  probability, the ratio is strictly less than `e^(T_n)`. For the integer-valued mechanism the ratios of single outputs come
  arbitrarily near to `e^(T_n)`.
* `finite_not_attained`: let the output space be finite with measurable singletons. For each fixed pair of laws at the two ends of
  a chain, the released outputs have a parameter strictly less than `T_n`.
* `finite_mechanism_not_attained`: if the set of data sets is also finite, one parameter strictly less than `T_n` is valid for all
  pairs of adjacent data sets. So `T_n` is a supremum over these mechanisms that none of them attains. The condition on the data
  sets is important: for infinitely many record positions, the audit report (Section 2.4) describes one mechanism with three
  outputs that has the exact parameter `T_n` (a written argument, not in Lean).

*Two simple orders of calculation.* Let `T(x) = x + (1 + η) log ((e^x + γ) / (1 + γ e^x))` (`tuneStep`). `tunedEps_one`:
`T_1 = T(ε₀)`.

* `tune_then_group`: tuning at the record level and then group privacy gives the valid parameter `n T(ε₀)`, for `ε₀ ≥ 0`.
* `group_then_tune`: group privacy for one run and then tuning gives the valid parameter `T(n ε₀)`, for `ε₀ ≥ 0`.
* `tunedEps_lt_tuneStep`, `tuneStep_mul_lt`: `T_n < T(n ε₀) < n T(ε₀)` for each `n ≥ 2` and each `ε₀ > 0`. So both calculations are
  strictly larger than the exact value.
* `tunedEps_lt_add_log`: `T_n < n ε₀ + (1 + η) log (1/γ)`, for `ε₀ ≥ 0`. So the additive cost of the tuning is bounded for all
  group sizes.
* `tendsto_tunedEps_sub`: for fixed `ε₀ > 0`, `T_n - n ε₀` converges to `(1 + η) log (1/γ)` for `n → ∞`. So this constant is
  optimal.

*The rational example* `γ = 1/4`, `e^ε₀ = 2`, `n = 2`, geometric law.

* `example_values`: the exact factor `e^(T_2)` is `16`. Group-then-tune gives `289/16`, and tune-then-group gives `81/4`.
* `example_bound`: `S₀(E) ≤ 16 S₂(E)` for each event, with strict inequality if `S₀(E) > 0`.
* `example_witness`: for `0 < b ≤ 1/3` the three laws `(1/6, b, 5/6 - b)`, `(1/3, b/2, 2/3 - b/2)`, `(2/3, b/4, 1/3 - b/4)` on
  three outputs satisfy the record-level condition, and the middle output has the ratio `16 (1 + b/4) / (1 + 2 b)`. The masses are
  in the order from the highest score to the lowest score.

Numerical values (not Lean theorems), geometric law with `γ = 0.01`, `ε₀ = 0.5`, `n = 10`: tune-then-group `14.794`,
group-then-tune `13.180`, exact value `12.653`. The audit report found the same values.

## The proof

*Selection identity.* For an output `y` let `z` be the probability of a strictly better score and `z'` the probability of a score
that is at least as good. `tunedLaw_eq` gives the density of the released output with respect to `P`. For the geometric law it is
`γ / ((γ + (1 - γ) z) (γ + (1 - γ) z'))` (`geometric_singleton`). For the general law it is an integral over the segment between
`z` and `z'` (`selDensity_tnb`), from the binomial series.

*Upper bound.* Let an event have the probability `x` for `P 0` and `y` for `P n`. For each `m ≤ n` use the bound for the event in
the first `m` steps and the bound for the complement in the other steps: `y ≤ 1 - (1 - A^m x) / A^(n-m)` (`chain_le_stepLine`).
These `n + 1` lines cross at the points `(u_j, v_j)`. A quotient of two affine functions has its maximum at an end of an interval,
so `γ + (1 - γ) y ≤ R_n (γ + (1 - γ) x)` (`exists_stepLine_le`, `chain_above_le`). Apply this to the events "better than `y`" and
"at least as good as `y`", and use `P 0 ≤ A^n P n`.

*Sharpness.* The noisy count puts the mass `u_j` above the integer `j` for the count `0` and the mass `v_j` for the count `n`. The
integers `x ≤ 0` have the endpoint ratio `A^n`. The score puts the integers above `j` at the top and then `x → -∞`. So the ratio
of the output `x` converges to `A^n R_n^(1+η)`. In Lean, `count_sharp` takes the limit of the inequalities for the outputs `x`. The
convergence of the ratios is not a separate theorem.

*No event attains the ratio.* Let `B` be the set of the outputs `y` for which the first step multiplies the probability of "at least
as good as `y`" by exactly `A`. On `B`, `P 0` is at most `A^(n-2) P n`, and not only at most `A^n P n`. For the outputs outside `B`,
the comparison of the selection densities is strict.

*Order of calculation.* With `a = A^j` and `b = A^(n-1-j)`, the difference of the cross products for `T_n` and `T(n ε₀)` has the
factor `a (A b - 1)(b - 1) + γ b (A a - 1)(a - 1)`. This is positive if `a > 1` or `b > 1`.

## Modelling choices

| Choice | In this file |
|---|---|
| Adjacency for one record | Replacement of one record, both directions. The upper bound permits each reflexive symmetric relation. |
| Protected unit | One group (patient, clinician or institution) with at most `n` records. Any subset of its records can change. |
| Structure | Record positions and their groups are public and fixed. Groups can overlap. |
| One run | A law `P` for each data set. The paper draws the hyperparameter uniformly; here this draw is a part of `P`. |
| Runs | Independent and identically distributed for a fixed data set. |
| Number of runs | Independent of the data and of the runs; geometric or truncated negative binomial; not released. |
| Score | A fixed measurable real function of the output of the run. A private validation result must be a part of the run. |
| Ties | The smallest index, or uniform among the best runs (`uniformTieLaw_eq`). A different order of tied outputs can change the law. |
| Observer | Sees the output of the winning run only. |
| Worst case | Over all mechanisms, output spaces and scores. One particular training algorithm can have a much smaller parameter. |

## Limits

The file treats pure DP only. It has no statement about `(ε, δ)`-DP, Rényi DP or a released `K`. The sharpness theorems use
Boolean records, the replacement relation and `ε₀ > 0`.

## Earlier work: PARTLY KNOWN

The comparison is from the referee report `reviews/codex_scan9_tuning_check.md`, Sections 1, 2 and 6.2, and from the audit report
`reviews/codex_scan10_lean_audit_d2.md`, Section 2.6.

* The exact patient-level parameter: PARTLY KNOWN. The items below say which part is known.
* The calculation of the upper bound, and the bounded additive cost: FOLLOWS EASILY from two results. Dong, Roth and Su, arXiv
  1905.02383v3, Theorem 2.14, give the group operation for trade-off functions. Xiang et al., arXiv 2402.13087v2, Theorem 3, give
  private selection from a trade-off function. The proof for measurable spaces with ties is additional technical detail.
* The identity with two denominators for the geometric law: KNOWN. It is in the proof of Theorem 3.2 of Liu and Talwar, arXiv
  1811.07971v1.
* Constructions with three outputs: PARTLY KNOWN. Papernot and Steinke, arXiv 2110.03620v2, Appendix D.3, use a small middle
  outcome. The audit report names a second source: Xiang et al., arXiv 2402.13087v3, Example 1, is an example with three outputs
  for the tightness of pure DP with a geometric number of runs.
* The group orbit and the geometric noisy count: PARTLY KNOWN. Che et al., arXiv 2608.27782, Lemma 4.4 and Appendix B.5, analyze
  them for the total variation in a group.
* NOT FOUND: a proof of the sharpness for each group size, the exact supremum over mechanisms with three outputs for each group
  size, and the difference between the two meanings of "attained". An internal note of this project conjectured that no single
  mechanism attains the value. `noisyCount_tuned_iff` shows that this conjecture is false.

Differences from the referee report. The report orders the outputs with an additional uniform variable. This file uses the
smallest index and an integral between `z` and `z'`. The report iterates the map `g(x) = min(A x, 1 - (1 - x)/A)`. This file uses the
`n + 1` lines directly; that their minimum is the iterate of `g` is not in Lean. The example with three outputs for general `n` is a
coarser version of the noisy count (`coarse`), so the middle mass for the count `0` takes only the values `A^(-m) / (1 + A)`. The
report clips a count to `{0, …, n}`; this file counts the records of one patient with exactly `n` records.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DPLean
namespace PatientTuning

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Definitions -/

/-- The index of the winning run: the smallest index `i` such that the score of the run `i` is maximal. -/
noncomputable def winner (s : Ω → ℝ) {k : ℕ} (ω : Fin (k + 1) → Ω) : Fin (k + 1) :=
  (Finset.univ.filter fun i => ∀ j, s (ω j) ≤ s (ω i)).min' (by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => s (ω i)
    exact ⟨i, by simpa using hi⟩)

/-- The law of the released output. With the probability `w k` there are `K = k + 1` independent runs with the law `P`, and the
output of the winning run is released. -/
noncomputable def tunedLaw (w : ℕ → ℝ) (s : Ω → ℝ) (P : Measure Ω) : Measure Ω :=
  Measure.sum fun k => ENNReal.ofReal (w k) •
    (Measure.pi fun _ : Fin (k + 1) => P).map fun ω => ω (winner s ω)

/-- The geometric law of the number `K` of runs: `geoMass γ k = P(K = k + 1) = γ (1 - γ)^k`. -/
noncomputable def geoMass (γ : ℝ) (k : ℕ) : ℝ := γ * (1 - γ) ^ k

/-- The truncated negative binomial law of the number `K` of runs (arXiv 2110.03620v2, Definition 1):
`tnbMass γ η k = P(K = k + 1)`. For `η ≠ 0` this is `(1 - γ)^(k+1) / (γ^(-η) - 1) ∏_{l ≤ k} (l + η) / (l + 1)`. For `η = 0` it is
`(1 - γ)^(k+1) / ((k + 1) log (1/γ))`. -/
noncomputable def tnbMass (γ η : ℝ) (k : ℕ) : ℝ :=
  if η = 0 then (1 - γ) ^ (k + 1) / ((k + 1) * Real.log (1 / γ))
  else (1 - γ) ^ (k + 1) / (γ ^ (-η) - 1) * ∏ l ∈ Finset.range (k + 1), (l + η) / (l + 1)

/-- The breakpoint `u_j = A^(-j) / (1 + A)`. -/
noncomputable def breakLow (A : ℝ) (j : ℕ) : ℝ := 1 / ((1 + A) * A ^ j)

/-- The value `v_j = 1 - A^(-(n-1-j)) / (1 + A)` that belongs to the breakpoint `u_j` after `n` record changes. -/
noncomputable def breakHigh (A : ℝ) (n j : ℕ) : ℝ := 1 - 1 / ((1 + A) * A ^ (n - 1 - j))

/-- The factor `R_n = max_{0 ≤ j < n} (γ + (1 - γ) v_j) / (γ + (1 - γ) u_j)`. For `n ≥ 1` the supremum is a maximum
(`exists_rankFactor`). -/
noncomputable def rankFactor (γ A : ℝ) (n : ℕ) : ℝ :=
  ⨆ j : Fin n, (γ + (1 - γ) * breakHigh A n j) / (γ + (1 - γ) * breakLow A j)

/-- The exact patient-level parameter `T_n = n ε₀ + (1 + η) log R_n`. -/
noncomputable def tunedEps (γ η : ℝ) (n : ℕ) (ε₀ : ℝ) : ℝ := n * ε₀ + (1 + η) * Real.log (rankFactor γ (Real.exp ε₀) n)

/-- The parameter `T(x) = x + (1 + η) log ((e^x + γ) / (1 + γ e^x))` of the released output for one step of size `x`. -/
noncomputable def tuneStep (γ η x : ℝ) : ℝ := x + (1 + η) * Real.log ((Real.exp x + γ) / (1 + γ * Real.exp x))

/-! ### The law of the winner -/

/-- The density factor of the released output. `L` is the probability of a strictly smaller score and `W` is the probability of a
score that is not larger. For `K = k + 1` runs the factor is `∑_{i ≤ k} L^i W^(k-i)`, because the winner `i` must beat the `i`
runs before it strictly and the `k - i` runs after it weakly. -/
noncomputable def selDensity (w : ℕ → ℝ) (L W : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (w k) * ∑ i ∈ Finset.range (k + 1), L ^ i * W ^ (k - i)

omit [MeasurableSpace Ω] in
/-- The run `i` wins if and only if it is strictly better than the earlier runs and at least as good as the later runs. -/
theorem winner_eq_iff (s : Ω → ℝ) {k : ℕ} (ω : Fin (k + 1) → Ω) (i : Fin (k + 1)) :
    winner s ω = i ↔ (∀ j, j < i → s (ω j) < s (ω i)) ∧ ∀ j, i < j → s (ω j) ≤ s (ω i) := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun i => ∀ j, s (ω j) ≤ s (ω i)) (by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => s (ω i)
    exact ⟨i, by simpa using hi⟩)
  have hle := fun a ha => Finset.min'_le (Finset.univ.filter fun i => ∀ j, s (ω j) ≤ s (ω i)) a ha
  change winner s ω ∈ _ at hmem
  change ∀ a, _ → winner s ω ≤ a at hle
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem hle
  constructor
  · rintro rfl
    refine ⟨fun j hj => ?_, fun j _ => hmem j⟩
    by_contra h
    exact absurd (hle j fun a => (hmem a).trans (not_lt.1 h)) (not_le.2 hj)
  · rintro ⟨h1, h2⟩
    have hi : ∀ j, s (ω j) ≤ s (ω i) := fun j => by
      rcases lt_trichotomy j i with h | h | h
      exacts [(h1 j h).le, h ▸ le_rfl, h2 j h]
    refine le_antisymm (hle i hi) (not_lt.1 fun h => ?_)
    exact absurd (h1 _ h) (not_lt.2 (hmem i))

/-- The two ranks of an output are measurable functions of the output. -/
theorem measurable_rank {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω) :
    (Measurable fun y => P {x | s x < s y}) ∧ Measurable fun y => P {x | s x ≤ s y} := by
  have h1 : Monotone fun t : ℝ => P {x | s x < t} := fun a b h =>
    measure_mono fun x (hx : s x < a) => lt_of_lt_of_le hx h
  have h2 : Monotone fun t : ℝ => P {x | s x ≤ t} := fun a b h =>
    measure_mono fun x (hx : s x ≤ a) => hx.trans h
  exact ⟨h1.measurable.comp hs, h2.measurable.comp hs⟩

private theorem measurableSet_win {s : Ω → ℝ} (hs : Measurable s) {k : ℕ} (i : Fin (k + 1)) :
    MeasurableSet {ω : Fin (k + 1) → Ω | winner s ω = i} := by
  have h (j : Fin (k + 1)) : Measurable fun ω : Fin (k + 1) → Ω => s (ω j) := hs.comp (measurable_pi_apply j)
  have : {ω : Fin (k + 1) → Ω | winner s ω = i} =
      (⋂ j, ⋂ _ : j < i, {ω | s (ω j) < s (ω i)}) ∩ ⋂ j, ⋂ _ : i < j, {ω | s (ω j) ≤ s (ω i)} := by
    ext ω; simp [winner_eq_iff]
  rw [this]
  exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (h j) (h i)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_le (h j) (h i))

/-- The output of the winning run is measurable. -/
theorem measurable_winner {s : Ω → ℝ} (hs : Measurable s) {k : ℕ} :
    Measurable fun ω : Fin (k + 1) → Ω => ω (winner s ω) := by
  have hw : Measurable fun ω : Fin (k + 1) → Ω => winner s ω := measurable_to_countable' fun i => measurableSet_win hs i
  exact measurable_from_prod_countable_right (f := fun q : Fin (k + 1) × (Fin (k + 1) → Ω) => q.2 q.1)
    (fun i => measurable_pi_apply i) |>.comp (hw.prodMk measurable_id)

private theorem prod_succAbove {k : ℕ} (i : Fin (k + 1)) (L W : ℝ≥0∞) :
    ∏ j : Fin k, (if i.succAbove j < i then L else W) = L ^ (i : ℕ) * W ^ (k - i) := by
  have h (j : Fin k) : i.succAbove j < i ↔ (j : ℕ) < i := by
    rw [Fin.succAbove_lt_iff_castSucc_lt]; rfl
  simp only [h]
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < (i : ℕ) then L else W) k]
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.1 i.2
  rw [← Finset.prod_range_mul_prod_Ico _ hi]
  congr 1
  · rw [Finset.prod_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)]; simp
  · rw [Finset.prod_congr rfl fun j hj => ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hj).1)]; simp

/-- The probability that the run `i` wins with an output in `E`. -/
private theorem pi_win {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ} (i : Fin (k + 1))
    {E : Set Ω} (hE : MeasurableSet E) :
    (Measure.pi fun _ : Fin (k + 1) => P) {ω | winner s ω = i ∧ ω i ∈ E} =
      ∫⁻ y in E, P {x | s x < s y} ^ (i : ℕ) * P {x | s x ≤ s y} ^ (k - i) ∂P := by
  have hm : MeasurableSet {ω : Fin (k + 1) → Ω | winner s ω = i ∧ ω i ∈ E} :=
    (measurableSet_win hs i).inter (measurable_pi_apply i hE)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => P) i).symm
  rw [← hmp.measure_preimage hm.nullMeasurableSet, Measure.prod_apply (hmp.measurable hm), ← lintegral_indicator hE]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    have : (Prod.mk y ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ => Ω) i).symm ⁻¹'
        {ω | winner s ω = i ∧ ω i ∈ E})) =
        univ.pi fun j : Fin k => if i.succAbove j < i then {x | s x < s y} else {x | s x ≤ s y} := by
      ext f
      simp only [mem_preimage, mem_ofPred_eq, winner_eq_iff, mem_pi, mem_univ, true_imp_iff, i.forall_iff_succAbove,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, lt_irrefl, false_imp_iff, true_and, hy, and_true, ← forall_and]
      refine forall_congr' fun j => ?_
      rcases lt_or_gt_of_ne (i.succAbove_ne j) with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_gt]
    rw [this, Measure.pi_pi, ← prod_succAbove]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  · rw [indicator_of_notMem hy]
    convert measure_empty (μ := Measure.pi fun _ : Fin k => P)
    ext f
    simp [hy]

/-- **The selection identity.** The released output has the density `selDensity w L W` with respect to the law of one run. Here
`L y` is the probability of a score less than `s y`, and `W y` is the probability of a score of at most `s y`. -/
theorem tunedLaw_eq {s : Ω → ℝ} (hs : Measurable s) (w : ℕ → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    tunedLaw w s P = P.withDensity fun y => selDensity w (P {x | s x < s y}) (P {x | s x ≤ s y}) := by
  obtain ⟨hL, hW⟩ := measurable_rank hs P
  ext E hE
  rw [withDensity_apply _ hE, tunedLaw, Measure.sum_apply _ hE]
  have hm (k : ℕ) (i : ℕ) : Measurable fun y => P {x | s x < s y} ^ i * P {x | s x ≤ s y} ^ (k - i) :=
    (hL.pow_const _).mul (hW.pow_const _)
  simp only [selDensity]
  rw [lintegral_tsum fun k => ((Finset.measurable_fun_sum _ fun i _ => hm k i).const_mul _).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_winner hs) hE,
    lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hm k i), lintegral_finsetSum _ fun i _ => hm k i]
  congr 1
  have hmi (i : Fin (k + 1)) : MeasurableSet {ω : Fin (k + 1) → Ω | winner s ω = i ∧ ω i ∈ E} :=
    (measurableSet_win hs i).inter (measurable_pi_apply i hE)
  have h : (fun ω : Fin (k + 1) → Ω => ω (winner s ω)) ⁻¹' E = ⋃ i, {ω | winner s ω = i ∧ ω i ∈ E} := by
    ext ω; simp
  rw [h, measure_iUnion (fun i j hij => Set.disjoint_left.2 fun ω h1 h2 => hij (h1.1.symm.trans h2.1)) hmi, tsum_fintype,
    ← Fin.sum_univ_eq_sum_range (fun i => ∫⁻ y in E, P {x | s x < s y} ^ i * P {x | s x ≤ s y} ^ (k - i) ∂P)]
  exact Finset.sum_congr rfl fun i _ => pi_win hs P i hE

/-! ### The truncated negative binomial law -/

/-- The constant `κ` such that `∑ k, (k + 1) P(K = k + 1) x^k = κ (1 - (1 - γ) x)^(-(1+η))`. -/
noncomputable def tnbScale (γ η : ℝ) : ℝ :=
  if η = 0 then (1 - γ) / Real.log (1 / γ) else η * (1 - γ) / (γ ^ (-η) - 1)

/-- The coefficients of the binomial series for the exponent `-(1 + η)`. -/
private noncomputable def rise (η : ℝ) (k : ℕ) : ℝ := ∏ l ∈ Finset.range k, (l + 1 + η) / (l + 1)

private theorem rise_nonneg {η : ℝ} (hη : -1 < η) (k : ℕ) : 0 ≤ rise η k :=
  Finset.prod_nonneg fun l _ => div_nonneg (by have : (0 : ℝ) ≤ l := l.cast_nonneg; linarith) (by positivity)

private theorem rise_eq (η : ℝ) (k : ℕ) : rise η k = Ring.choose (1 + η + k - 1) k := by
  rw [← Ring.multichoose_eq]
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 + η) k
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h1
  have h2 (k : ℕ) : (k.factorial : ℝ) * rise η k = Polynomial.eval (1 + η) (ascPochhammer ℝ k) := by
    induction k with
    | zero => simp [rise]
    | succ k ih =>
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [ascPochhammer_succ_eval, ← ih, rise, Finset.prod_range_succ, ← rise, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  exact mul_left_cancel₀ (by exact_mod_cast k.factorial_ne_zero) ((h2 k).trans h1.symm)

private theorem hasSum_rise (η : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    HasSum (fun k => rise η k * x ^ k) ((1 - x) ^ (-(1 + η))) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 + η)).hasSum (y := x)
    (by simpa [abs_of_nonneg hx0, enorm_eq_nnnorm, ← NNReal.coe_lt_coe] using hx)
  rw [zero_add, one_div, ← Real.rpow_neg (by linarith)] at h
  refine h.congr_fun fun k => ?_
  rw [rise_eq]
  simp [FormalMultilinearSeries.ofScalars, mul_comm]

private theorem tnbMass_eq (γ η : ℝ) (k : ℕ) :
    tnbMass γ η k = tnbScale γ η * (1 - γ) ^ k * rise η k / (k + 1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [tnbMass, tnbScale]
  split_ifs with h
  · subst h
    have : rise 0 k = 1 := Finset.prod_eq_one fun l _ => by
      have : (l : ℝ) + 1 ≠ 0 := by positivity
      rw [add_zero, div_self this]
    rw [this, div_mul_eq_div_div_swap]
    ring
  · have h2 : ∏ l ∈ Finset.range (k + 1), ((l : ℝ) + η) / (l + 1) = η / (k + 1) * rise η k := by
      induction k with
      | zero => simp [rise]
      | succ k ih =>
        have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
        rw [Finset.prod_range_succ, ih h1, rise, rise, Finset.prod_range_succ _ k]
        push_cast at hk ⊢
        field_simp
    rw [h2]
    ring

theorem tnbScale_pos {γ η : ℝ} (h0 : 0 < γ) (h1 : γ < 1) : 0 < tnbScale γ η := by
  rw [tnbScale]
  split_ifs with h
  · exact div_pos (by linarith) (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ h0).2 h1))
  · rcases lt_or_gt_of_ne h with h | h
    · refine div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h (by linarith)) ?_
      linarith [Real.rpow_lt_one h0.le h1 (neg_pos.2 h)]
    · refine div_pos (mul_pos h (by linarith)) ?_
      linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg h0 h1 (neg_lt_zero.2 h)]

theorem tnbMass_nonneg {γ η : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (k : ℕ) : 0 ≤ tnbMass γ η k := by
  rw [tnbMass_eq]
  have := tnbScale_pos (η := η) h0 h1
  have := rise_nonneg hη k
  have : 0 ≤ 1 - γ := by linarith
  positivity

private theorem geom_sum_eq_integral (L W : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), L ^ i * W ^ (k - i) = ∫ t in (0 : ℝ)..1, (k + 1) * (L + t * (W - L)) ^ k := by
  rcases eq_or_ne W L with rfl | h
  · have : ∀ i ∈ Finset.range (k + 1), W ^ i * W ^ (k - i) = W ^ k := fun i hi => by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    rw [Finset.sum_congr rfl this]
    simp
  · have h' : W - L ≠ 0 := sub_ne_zero.2 h
    have hd (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t => (L + t * (W - L)) ^ (k + 1) / (W - L)) ((k + 1) * (L + t * (W - L)) ^ k) t := by
      have := ((((hasDerivAt_id t).mul_const (W - L)).const_add L).pow (k + 1)).div_const (W - L)
      refine this.congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      simp only [id]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have := geom_sum₂_mul L W (k + 1)
    rw [Nat.add_sub_cancel] at this
    field_simp
    ring_nf at this ⊢
    linarith

/-- **The integral form of the density** for the truncated negative binomial law and `0 ≤ L ≤ W ≤ 1`. -/
theorem selDensity_tnb {γ η : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) {L W : ℝ} (hL : 0 ≤ L) (hLW : L ≤ W)
    (hW : W ≤ 1) :
    selDensity (tnbMass γ η) (ENNReal.ofReal L) (ENNReal.ofReal W) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (tnbScale γ η * (1 - (1 - γ) * (L + t * (W - L))) ^ (-(1 + η))) := by
  have hf {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ L + t * (W - L) ∧ L + t * (W - L) ≤ 1 := by
    obtain ⟨a, b⟩ := ht
    constructor <;> nlinarith
  have hw := tnbMass_nonneg h0 h1 hη
  have hκ := (tnbScale_pos (η := η) h0 h1).le
  have e (k : ℕ) : ENNReal.ofReal (tnbMass γ η k) * ∑ i ∈ Finset.range (k + 1), ENNReal.ofReal L ^ i * ENNReal.ofReal W ^ (k - i) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (tnbMass γ η k * ((k + 1) * (L + t * (W - L)) ^ k)) := by
    have h2 : ∑ i ∈ Finset.range (k + 1), ENNReal.ofReal L ^ i * ENNReal.ofReal W ^ (k - i) =
        ENNReal.ofReal (∑ i ∈ Finset.range (k + 1), L ^ i * W ^ (k - i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hL.trans hLW; positivity]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hL, ENNReal.ofReal_pow (hL.trans hLW)]
    rw [h2, geom_sum_eq_integral, ← ENNReal.ofReal_mul (hw k), ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
    · exact ((by fun_prop : Continuous fun t : ℝ => tnbMass γ η k * ((k + 1) * (L + t * (W - L)) ^ k)).integrableOn_Icc
        (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have := (hf ht).1
      have := hw k
      simp only [Pi.zero_apply]
      positivity
  simp only [selDensity, e]
  rw [← lintegral_tsum fun k => by fun_prop]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  obtain ⟨ha, hb⟩ := hf ht
  have h3 : 0 ≤ 1 - γ := by linarith
  have hs := (hasSum_rise η (mul_nonneg h3 ha) (by nlinarith : (1 - γ) * (L + t * (W - L)) < 1)).mul_left (tnbScale γ η)
  have hs' : HasSum (fun k : ℕ => tnbMass γ η k * ((k + 1) * (L + t * (W - L)) ^ k))
      (tnbScale γ η * (1 - (1 - γ) * (L + t * (W - L))) ^ (-(1 + η))) := by
    refine hs.congr_fun fun k => ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [tnbMass_eq, mul_pow]
    field_simp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := hw k; positivity) hs'.summable, hs'.tsum_eq]

/-- The masses of the truncated negative binomial law have the sum `1`. -/
theorem tsum_tnbMass {γ η : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) :
    ∑' k, ENNReal.ofReal (tnbMass γ η k) = 1 := by
  have h := selDensity_tnb h0 h1 hη le_rfl zero_le_one le_rfl
  have h2 : selDensity (tnbMass γ η) (ENNReal.ofReal 0) (ENNReal.ofReal 1) = ∑' k, ENNReal.ofReal (tnbMass γ η k) := by
    refine tsum_congr fun k => ?_
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - (1 - γ) * t := by nlinarith [ht.1, ht.2]
  have hc : ContinuousOn (fun t : ℝ => tnbScale γ η * (1 - (1 - γ) * t) ^ (-(1 + η))) (Icc 0 1) :=
    continuousOn_const.mul ((by fun_prop : Continuous fun t : ℝ => 1 - (1 - γ) * t).continuousOn.rpow_const
      fun t ht => Or.inl (hpos ht).ne')
  rw [← h2, h]
  simp only [sub_zero, mul_one, zero_add]
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => by
      have := hpos (Ioc_subset_Icc_self ht)
      have := tnbScale_pos (η := η) h0 h1
      simp only [Pi.zero_apply]
      positivity)), ← intervalIntegral.integral_of_le zero_le_one, ← ENNReal.ofReal_one]
  congr 1
  have hγ : 1 - γ ≠ 0 := by linarith
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t => 1 - (1 - γ) * t) (-(1 - γ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (1 - γ)).const_sub 1
  have hi : IntervalIntegrable (fun t : ℝ => tnbScale γ η * (1 - (1 - γ) * t) ^ (-(1 + η))) volume 0 1 :=
    (hc.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  by_cases hz : η = 0
  · subst hz
    have hl : Real.log (1 / γ) ≠ 0 :=
      (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ h0).2 h1)).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -Real.log (1 - (1 - γ) * t) / Real.log (1 / γ)) (fun t ht => ?_) hi]
    · simp only [mul_one, sub_sub_cancel, mul_zero, sub_zero, Real.log_one]
      rw [one_div, Real.log_inv] at hl ⊢
      rw [neg_zero, zero_div, sub_zero, div_self hl]
    · rw [uIcc_of_le zero_le_one] at ht
      have hp := hpos ht
      convert ((hd t ht).log hp.ne').neg.div_const (Real.log (1 / γ)) using 1
      rw [tnbScale, ite_eq_left rfl, add_zero, Real.rpow_neg_one]
      field_simp
  · have hg : γ ^ (-η) - 1 ≠ 0 := by
      intro h
      have := tnbScale_pos (η := η) h0 h1
      rw [tnbScale, ite_eq_right hz, h, div_zero] at this
      exact lt_irrefl _ this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (1 - (1 - γ) * t) ^ (-η) / (γ ^ (-η) - 1)) (fun t ht => ?_) hi]
    · simp only [mul_one, sub_sub_cancel, mul_zero, sub_zero, Real.one_rpow]
      field_simp
    · rw [uIcc_of_le zero_le_one] at ht
      have hp := hpos ht
      convert ((hd t ht).rpow_const (p := -η) (Or.inl hp.ne')).div_const (γ ^ (-η) - 1) using 1
      rw [tnbScale, ite_eq_right hz, show -(1 + η) = -η - 1 by ring]
      ring

/-! ### Bounds for the density -/

private theorem mix_mem {L W t : ℝ} (hLW : L ≤ W) (ht : t ∈ Ioc (0 : ℝ) 1) :
    L ≤ L + t * (W - L) ∧ L + t * (W - L) ≤ W := by
  obtain ⟨a, b⟩ := ht
  constructor <;> nlinarith

private theorem base_pos {γ x : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hx : x ≤ 1) : 0 < 1 - (1 - γ) * x := by nlinarith

/-- The density is between the values of the kernel at the two ranks. -/
theorem selDensity_tnb_bounds {γ η : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) {L W : ℝ} (hL : 0 ≤ L)
    (hLW : L ≤ W) (hW : W ≤ 1) :
    ENNReal.ofReal (tnbScale γ η * (1 - (1 - γ) * L) ^ (-(1 + η))) ≤
        selDensity (tnbMass γ η) (ENNReal.ofReal L) (ENNReal.ofReal W) ∧
      selDensity (tnbMass γ η) (ENNReal.ofReal L) (ENNReal.ofReal W) ≤
        ENNReal.ofReal (tnbScale γ η * (1 - (1 - γ) * W) ^ (-(1 + η))) := by
  have hκ := (tnbScale_pos (η := η) h0 h1).le
  have hv : volume (Ioc (0 : ℝ) 1) = 1 := by simp
  have hmono {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) :
      tnbScale γ η * (1 - (1 - γ) * x) ^ (-(1 + η)) ≤ tnbScale γ η * (1 - (1 - γ) * y) ^ (-(1 + η)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (base_pos h0 h1 hy) (by nlinarith) (by linarith)) hκ
  rw [selDensity_tnb h0 h1 hη hL hLW hW]
  constructor
  · calc _ = ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (tnbScale γ η * (1 - (1 - γ) * L) ^ (-(1 + η))) := by
          rw [setLIntegral_const, hv, mul_one]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t ht => by
          obtain ⟨a, b⟩ := mix_mem hLW ht
          exact ENNReal.ofReal_le_ofReal (hmono a (b.trans hW))
  · calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (tnbScale γ η * (1 - (1 - γ) * W) ^ (-(1 + η))) :=
          setLIntegral_mono' measurableSet_Ioc fun t ht => by
            obtain ⟨a, b⟩ := mix_mem hLW ht
            exact ENNReal.ofReal_le_ofReal (hmono b hW)
      _ = _ := by rw [setLIntegral_const, hv, mul_one]

private theorem kernel_le {γ η R a b : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (h : b ≤ R * a) : tnbScale γ η * a ^ (-(1 + η)) ≤ R ^ (1 + η) * (tnbScale γ η * b ^ (-(1 + η))) := by
  have hκ := (tnbScale_pos (η := η) h0 h1).le
  have h2 := Real.rpow_le_rpow_of_nonpos hb h (by linarith : -(1 + η) ≤ 0)
  rw [Real.mul_rpow hR.le ha.le, Real.rpow_neg hR.le] at h2
  have hRp : 0 < R ^ (1 + η) := Real.rpow_pos_of_pos hR _
  rw [inv_mul_le_iff₀ hRp] at h2
  calc _ ≤ tnbScale γ η * (R ^ (1 + η) * b ^ (-(1 + η))) := mul_le_mul_of_nonneg_left h2 hκ
    _ = _ := by ring

private theorem kernel_lt {γ η R a b : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (h : b < R * a) : tnbScale γ η * a ^ (-(1 + η)) < R ^ (1 + η) * (tnbScale γ η * b ^ (-(1 + η))) := by
  have hκ := tnbScale_pos (η := η) h0 h1
  have h2 := Real.rpow_lt_rpow_of_neg hb h (by linarith : -(1 + η) < 0)
  rw [Real.mul_rpow hR.le ha.le, Real.rpow_neg hR.le] at h2
  have hRp : 0 < R ^ (1 + η) := Real.rpow_pos_of_pos hR _
  rw [inv_mul_lt_iff₀ hRp] at h2
  calc _ < tnbScale γ η * (R ^ (1 + η) * b ^ (-(1 + η))) := mul_lt_mul_of_pos_left h2 hκ
    _ = _ := by ring

/-- If both ranks change by a factor of at most `R` (in the form `1 - (1 - γ) x`), the density changes by a factor of at most
`R^(1+η)`. -/
theorem selDensity_tnb_le {γ η R : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hR : 0 < R) {L W L' W' : ℝ} (hL : 0 ≤ L)
    (hLW : L ≤ W) (hW : W ≤ 1) (hL' : 0 ≤ L') (hLW' : L' ≤ W') (hW' : W' ≤ 1)
    (hl : 1 - (1 - γ) * L' ≤ R * (1 - (1 - γ) * L)) (hw : 1 - (1 - γ) * W' ≤ R * (1 - (1 - γ) * W)) :
    selDensity (tnbMass γ η) (ENNReal.ofReal L) (ENNReal.ofReal W) ≤
      ENNReal.ofReal (R ^ (1 + η)) * selDensity (tnbMass γ η) (ENNReal.ofReal L') (ENNReal.ofReal W') := by
  rw [selDensity_tnb h0 h1 hη hL hLW hW, selDensity_tnb h0 h1 hη hL' hLW' hW', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  have b1 := base_pos h0 h1 ((mix_mem hLW ht).2.trans hW)
  have b2 := base_pos h0 h1 ((mix_mem hLW' ht).2.trans hW')
  rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le]
  refine ENNReal.ofReal_le_ofReal (kernel_le h0 h1 hη hR b1 b2 ?_)
  nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hw ht.1.le]

/-- The same with a strict inequality for one of the two ranks. -/
theorem selDensity_tnb_lt {γ η R : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hR : 0 < R) {L W L' W' : ℝ} (hL : 0 ≤ L)
    (hLW : L ≤ W) (hW : W ≤ 1) (hL' : 0 ≤ L') (hLW' : L' ≤ W') (hW' : W' ≤ 1)
    (hl : 1 - (1 - γ) * L' < R * (1 - (1 - γ) * L)) (hw : 1 - (1 - γ) * W' ≤ R * (1 - (1 - γ) * W)) :
    selDensity (tnbMass γ η) (ENNReal.ofReal L) (ENNReal.ofReal W) <
      ENNReal.ofReal (R ^ (1 + η)) * selDensity (tnbMass γ η) (ENNReal.ofReal L') (ENNReal.ofReal W') := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (selDensity_tnb_bounds h0 h1 hη hL hLW hW).2
  rw [selDensity_tnb h0 h1 hη hL hLW hW] at hfin ⊢
  rw [selDensity_tnb h0 h1 hη hL' hLW' hW', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have key {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < 1 - (1 - γ) * (L + t * (W - L)) ∧ 0 < 1 - (1 - γ) * (L' + t * (W' - L')) :=
    ⟨base_pos h0 h1 ((mix_mem hLW ht).2.trans hW), base_pos h0 h1 ((mix_mem hLW' ht).2.trans hW')⟩
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (s := Ioo (0 : ℝ) 1) (by fun_prop) hfin ?_ ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    obtain ⟨b1, b2⟩ := key ht
    dsimp only
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le]
    refine ENNReal.ofReal_le_ofReal (kernel_le h0 h1 hη hR b1 b2 ?_)
    nlinarith [mul_le_mul_of_nonneg_left hl.le (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hw ht.1.le]
  · rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioc_self]
    simp
  · refine Filter.Eventually.of_forall fun t ht => ?_
    obtain ⟨b1, b2⟩ := key (Ioo_subset_Ioc_self ht)
    have hs := kernel_lt h0 h1 hη hR b1 b2 (by
      nlinarith [mul_lt_mul_of_pos_left hl (sub_pos.2 ht.2), mul_le_mul_of_nonneg_left hw ht.1.le])
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le]
    refine (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ?_ hs)).2 hs
    have := tnbScale_pos (η := η) h0 h1
    positivity

/-! ### The scalar problem -/

theorem breakLow_pos {A : ℝ} (hA : 0 < A) (j : ℕ) : 0 < breakLow A j := by rw [breakLow]; positivity

private theorem breakLow_le_half {A : ℝ} (hA : 1 ≤ A) (j : ℕ) : breakLow A j ≤ 1 / 2 := by
  have h := one_le_pow₀ hA (n := j)
  exact one_div_le_one_div_of_le two_pos (by nlinarith)

theorem breakHigh_eq (A : ℝ) (n j : ℕ) : breakHigh A n j = 1 - breakLow A (n - 1 - j) := rfl

theorem breakLow_le_breakHigh {A : ℝ} (hA : 1 ≤ A) (n j : ℕ) : breakLow A j ≤ breakHigh A n j := by
  rw [breakHigh_eq]
  linarith [breakLow_le_half hA j, breakLow_le_half hA (n - 1 - j)]

private theorem den_pos {γ A : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 0 < A) (j : ℕ) : 0 < γ + (1 - γ) * breakLow A j := by
  have := breakLow_pos hA j
  have : 0 < 1 - γ := by linarith
  positivity

/-- Each breakpoint satisfies the bound with the factor `R_n`. -/
theorem break_le_rankFactor {γ A : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 0 < A) {n j : ℕ} (hj : j < n) :
    γ + (1 - γ) * breakHigh A n j ≤ rankFactor γ A n * (γ + (1 - γ) * breakLow A j) := by
  rw [← div_le_iff₀ (den_pos h0 h1 hA j)]
  exact le_ciSup (f := fun j : Fin n => (γ + (1 - γ) * breakHigh A n j) / (γ + (1 - γ) * breakLow A j))
    (Finite.bddAbove_range _) ⟨j, hj⟩

/-- The supremum in `R_n` is a maximum. -/
theorem exists_rankFactor (γ A : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ j < n, rankFactor γ A n = (γ + (1 - γ) * breakHigh A n j) / (γ + (1 - γ) * breakLow A j) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite
    (f := fun j : Fin n => (γ + (1 - γ) * breakHigh A n j) / (γ + (1 - γ) * breakLow A j))
  exact ⟨j, j.2, hj.symm⟩

theorem one_le_rankFactor {γ A : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ rankFactor γ A n := by
  have h := break_le_rankFactor h0 h1 (by linarith) (j := 0) hn
  have h2 := breakLow_le_breakHigh hA n 0
  have h3 := den_pos h0 h1 (by linarith : 0 < A) 0
  by_contra hc
  nlinarith [mul_lt_mul_of_pos_right (not_le.1 hc) h3]

theorem one_lt_rankFactor {γ A : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) {n : ℕ} (hn : 1 ≤ n) :
    1 < rankFactor γ A n := by
  have h := break_le_rankFactor h0 h1 (by linarith) (j := 0) hn
  have h2 : breakLow A 0 < breakHigh A n 0 := by
    have h4 : breakLow A 0 < 1 / 2 := by
      rw [breakLow, pow_zero, mul_one]; exact one_div_lt_one_div_of_lt two_pos (by linarith)
    rw [breakHigh_eq]
    linarith [breakLow_le_half hA.le (n - 1 - 0)]
  have h3 := den_pos h0 h1 (by linarith : 0 < A) 0
  by_contra hc
  nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) h3.le]

/-- The line `x ↦ 1 - (1 - A^m x) / A^(n-m)`: `m` steps multiply the probability of an event by `A`, and then `n - m` steps divide
the probability of its complement by `A`. -/
noncomputable def stepLine (A : ℝ) (n m : ℕ) (x : ℝ) : ℝ := 1 - (1 - A ^ m * x) / A ^ (n - m)

private theorem stepLine_left {A : ℝ} (hA : 0 < A) {n j : ℕ} (hj : j < n) :
    stepLine A n j (breakLow A j) = breakHigh A n j := by
  have e : n - j = (n - 1 - j) + 1 := by omega
  rw [stepLine, breakLow, breakHigh, e, pow_succ]
  field_simp
  ring

private theorem stepLine_right {A : ℝ} (hA : 0 < A) {n j : ℕ} (hj : j < n) :
    stepLine A n (j + 1) (breakLow A j) = breakHigh A n j := by
  have e : n - (j + 1) = n - 1 - j := by omega
  rw [stepLine, breakLow, breakHigh, e, pow_succ]
  field_simp
  ring

private theorem affine_between {α β a b x : ℝ} (ha : 0 ≤ α + β * a) (hb : 0 ≤ α + β * b) (h1 : a ≤ x) (h2 : x ≤ b) :
    0 ≤ α + β * x := by
  rcases le_total 0 β with h | h <;> nlinarith

private theorem exists_interval {A x : ℝ} (hx : x ≤ breakLow A 0) (N : ℕ) :
    x ≤ breakLow A N ∨ ∃ j < N, breakLow A (j + 1) ≤ x ∧ x ≤ breakLow A j := by
  induction N with
  | zero => exact Or.inl hx
  | succ N ih =>
    rcases ih with h | ⟨j, hj, h⟩
    · rcases le_total x (breakLow A (N + 1)) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨N, N.lt_succ_self, h', h⟩
    · exact Or.inr ⟨j, hj.trans N.lt_succ_self, h⟩

/-- **The scalar problem.** For each `x` in `[0, 1]` one of the `n + 1` lines satisfies the bound with the factor `R_n`. If this
is the line `m = 0`, the bound is strict for `A > 1`. -/
theorem exists_stepLine_le {γ A : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    ∃ m ≤ n, γ + (1 - γ) * stepLine A n m x ≤ rankFactor γ A n * (γ + (1 - γ) * x) ∧
      (m = 0 → 1 < A → γ + (1 - γ) * stepLine A n m x < rankFactor γ A n * (γ + (1 - γ) * x)) := by
  have hA0 : 0 < A := by linarith
  set R := rankFactor γ A n with hR
  have hb {j : ℕ} (hj : j < n) := break_le_rankFactor h0 h1 hA0 hj
  have hR1 : 1 ≤ R := one_le_rankFactor h0 h1 hA hn
  -- the difference of the two sides is affine in `x`
  have hform (m : ℕ) (z : ℝ) : R * (γ + (1 - γ) * z) - (γ + (1 - γ) * stepLine A n m z) =
      (R * γ - γ - (1 - γ) * (1 - 1 / A ^ (n - m))) + (R * (1 - γ) - (1 - γ) * (A ^ m / A ^ (n - m))) * z := by
    rw [stepLine]; ring
  have hat {m j : ℕ} (hj : j < n) (h : stepLine A n m (breakLow A j) = breakHigh A n j) :
      0 ≤ (R * γ - γ - (1 - γ) * (1 - 1 / A ^ (n - m))) + (R * (1 - γ) - (1 - γ) * (A ^ m / A ^ (n - m))) * breakLow A j := by
    rw [← hform, h]; linarith [hb hj]
  rcases lt_or_ge (breakLow A 0) x with hx | hx
  · -- the last interval
    have e0 := hat hn (stepLine_left hA0 hn)
    have e1 : R * (γ + (1 - γ) * 1) - (γ + (1 - γ) * stepLine A n 0 1) = R - 1 := by rw [stepLine]; simp
    have e2 := hform 0 1
    rw [e1] at e2
    have hu : breakLow A 0 < 1 := lt_of_lt_of_le hx hx1
    refine ⟨0, Nat.zero_le _, sub_nonneg.1 ?_, fun _ hA' => sub_pos.1 ?_⟩
    · rw [hform]
      exact affine_between e0 (by rw [← e2]; linarith) hx.le hx1
    · rw [hform]
      have hR2 : 0 < R - 1 := by linarith [one_lt_rankFactor h0 h1 hA' hn]
      rw [e2] at hR2
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 hx) hR2, mul_nonneg (sub_nonneg.2 hx1) e0,
        mul_nonneg (sub_pos.2 hu).le (neg_nonneg.2 (not_lt.1 hc))]
  · rcases exists_interval hx (n - 1) with h | ⟨j, hj, h, h'⟩
    · -- the first interval
      refine ⟨n, le_rfl, sub_nonneg.1 ?_, fun h => by omega⟩
      have e : n = (n - 1) + 1 := by omega
      have e0 := hat (m := n) (j := n - 1) (by omega)
        (by have := stepLine_right hA0 (n := n) (j := n - 1) (by omega); rwa [← e] at this)
      rw [hform]
      refine affine_between (a := 0) ?_ e0 hx0 h
      rw [Nat.sub_self]
      simp only [pow_zero, div_one, sub_self, mul_zero, sub_zero, add_zero]
      nlinarith
    · refine ⟨j + 1, by omega, sub_nonneg.1 ?_, fun h => by omega⟩
      rw [hform]
      exact affine_between (hat (by omega) (stepLine_left hA0 (by omega))) (hat (by omega) (stepLine_right hA0 (by omega))) h h'

/-! ### Chains of record changes -/

section Chain

variable {ε₀ : ℝ} {n : ℕ} {P : ℕ → Measure Ω}

/-- Group privacy along the chain. -/
theorem chain_symIndist (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ n) : SymIndist (Curve.pureDP ((b - a : ℕ) * ε₀)) (P a) (P b) := by
  constructor
  · have := IndistSpace.close_pow_of_chain (Curve.pureDP ε₀) (fun k => P (a + k)) (b - a)
      fun k hk => (hP (a + k) (by omega)).1
    rwa [Curve.pureDP_pow, Nat.add_sub_cancel' hab] at this
  · have := IndistSpace.close_pow_of_chain (Curve.pureDP ε₀) (fun k => P (b - k)) (b - a)
      fun k hk => by
        have := (hP (b - (k + 1)) (by omega)).2
        rwa [show b - (k + 1) + 1 = b - k by omega] at this
    rwa [Curve.pureDP_pow, Nat.sub_sub_self hab] at this

variable [∀ i, IsProbabilityMeasure (P i)]

omit [∀ i, IsProbabilityMeasure (P i)] in
private theorem real_le_of_indist {ε : ℝ} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : Indist (Curve.pureDP ε) P Q) {S : Set Ω} (hS : MeasurableSet S) : Q.real S ≤ Real.exp ε * P.real S := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P S)) (indist_pureDP_iff.1 h S hS)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

/-- An event with the probability `x` for `P 0` has a probability below each of the `n + 1` lines for `P n`. -/
theorem chain_le_stepLine (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {m : ℕ} (hm : m ≤ n) {V : Set Ω}
    (hV : MeasurableSet V) : (P n).real V ≤ stepLine (Real.exp ε₀) n m ((P 0).real V) := by
  have h1 := real_le_of_indist (chain_symIndist hP m.zero_le hm).1 hV
  have h2 := real_le_of_indist (chain_symIndist hP hm le_rfl).2 hV.compl
  rw [Real.exp_nat_mul, Nat.sub_zero] at h1
  rw [Real.exp_nat_mul, probReal_compl_eq_one_sub hV, probReal_compl_eq_one_sub hV] at h2
  have hp : 0 < Real.exp ε₀ ^ (n - m) := by positivity
  rw [stepLine, le_sub_comm, div_le_iff₀ hp]
  linarith

/-- If the first step does not multiply the probability by the full factor, the bound is strict for each line with `m ≥ 1`. -/
theorem chain_lt_stepLine (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m ≤ n) {V : Set Ω} (hV : MeasurableSet V) (h : (P 1).real V < Real.exp ε₀ * (P 0).real V) :
    (P n).real V < stepLine (Real.exp ε₀) n m ((P 0).real V) := by
  have h1 := real_le_of_indist (chain_symIndist hP hm1 hm).1 hV
  have h2 := real_le_of_indist (chain_symIndist hP hm le_rfl).2 hV.compl
  rw [Real.exp_nat_mul] at h1
  rw [Real.exp_nat_mul, probReal_compl_eq_one_sub hV, probReal_compl_eq_one_sub hV] at h2
  have hp : 0 < Real.exp ε₀ ^ (n - m) := by positivity
  have h3 : Real.exp ε₀ ^ (m - 1) * (P 1).real V < Real.exp ε₀ ^ m * (P 0).real V := by
    have e : Real.exp ε₀ ^ m = Real.exp ε₀ ^ (m - 1) * Real.exp ε₀ := by rw [← pow_succ, Nat.sub_add_cancel hm1]
    rw [e, mul_assoc]
    exact mul_lt_mul_of_pos_left h (by positivity)
  rw [stepLine, lt_sub_comm, div_lt_iff₀ hp]
  linarith

variable {γ η : ℝ}

/-- **The rank bound.** For each event `V`, the number `γ + (1 - γ) P(V)` changes by a factor of at most `R_n` in `n` steps. -/
theorem chain_above_le (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε₀) (hn : 1 ≤ n)
    (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {V : Set Ω} (hV : MeasurableSet V) :
    γ + (1 - γ) * (P n).real V ≤ rankFactor γ (Real.exp ε₀) n * (γ + (1 - γ) * (P 0).real V) := by
  obtain ⟨m, hm, h, -⟩ := exists_stepLine_le h0 h1 (Real.one_le_exp hε) hn (measureReal_nonneg (μ := P 0) (s := V))
    measureReal_le_one
  have := chain_le_stepLine hP hm hV
  nlinarith

/-- The rank bound is strict if the first step does not multiply the probability of `V` by the full factor `e^ε₀`. -/
theorem chain_above_lt (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 < ε₀) (hn : 1 ≤ n)
    (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {V : Set Ω} (hV : MeasurableSet V)
    (h : (P 1).real V < Real.exp ε₀ * (P 0).real V) :
    γ + (1 - γ) * (P n).real V < rankFactor γ (Real.exp ε₀) n * (γ + (1 - γ) * (P 0).real V) := by
  obtain ⟨m, hm, h2, h3⟩ := exists_stepLine_le h0 h1 (Real.one_le_exp hε.le) hn (measureReal_nonneg (μ := P 0) (s := V))
    measureReal_le_one
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · have := chain_le_stepLine hP hm hV
    have := h3 rfl (Real.one_lt_exp_iff.2 hε)
    nlinarith
  · have := chain_lt_stepLine hP hm1 hm hV h
    nlinarith

theorem exp_tunedEps (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε₀) (hn : 1 ≤ n) :
    Real.exp (tunedEps γ η n ε₀) = Real.exp ε₀ ^ n * rankFactor γ (Real.exp ε₀) n ^ (1 + η) := by
  have := one_le_rankFactor h0 h1 (Real.one_le_exp hε) hn
  rw [tunedEps, Real.exp_add, Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith), mul_comm (1 + η)]

/-- The density of the released output with respect to one run. -/
noncomputable def tunedDensity (γ η : ℝ) (s : Ω → ℝ) (P : Measure Ω) (y : Ω) : ℝ≥0∞ :=
  selDensity (tnbMass γ η) (P {x | s x < s y}) (P {x | s x ≤ s y})

private theorem rank_facts {s : Ω → ℝ} (hs : Measurable s) (Q : Measure Ω) [IsProbabilityMeasure Q] (y : Ω) :
    0 ≤ Q.real {x | s x < s y} ∧ Q.real {x | s x < s y} ≤ Q.real {x | s x ≤ s y} ∧ Q.real {x | s x ≤ s y} ≤ 1 ∧
      1 - (1 - γ) * Q.real {x | s x < s y} = γ + (1 - γ) * Q.real {x | s y ≤ s x} ∧
      1 - (1 - γ) * Q.real {x | s x ≤ s y} = γ + (1 - γ) * Q.real {x | s y < s x} := by
  refine ⟨measureReal_nonneg, measureReal_mono fun x (hx : s x < s y) => hx.le, measureReal_le_one, ?_, ?_⟩
  · have : {x | s y ≤ s x} = {x | s x < s y}ᶜ := by ext x; simp
    rw [this, probReal_compl_eq_one_sub (measurableSet_lt hs measurable_const)]; ring
  · have : {x | s y < s x} = {x | s x ≤ s y}ᶜ := by ext x; simp
    rw [this, probReal_compl_eq_one_sub (measurableSet_le hs measurable_const)]; ring

theorem tunedDensity_eq (s : Ω → ℝ) (Q : Measure Ω) [IsProbabilityMeasure Q] (y : Ω) :
    tunedDensity γ η s Q y = selDensity (tnbMass γ η) (ENNReal.ofReal (Q.real {x | s x < s y}))
      (ENNReal.ofReal (Q.real {x | s x ≤ s y})) := by
  rw [tunedDensity, ofReal_measureReal, ofReal_measureReal]

theorem measurable_tunedDensity {s : Ω → ℝ} (hs : Measurable s) (Q : Measure Ω) : Measurable (tunedDensity γ η s Q) := by
  obtain ⟨hL, hW⟩ := measurable_rank hs Q
  exact Measurable.tsum fun k => (Finset.measurable_fun_sum _ fun i _ =>
    (hL.pow_const _).mul (hW.pow_const _)).const_mul _

/-- The density changes by a factor of at most `R_n^(1+η)`. -/
theorem tunedDensity_le (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 ≤ ε₀) (hn : 1 ≤ n)
    (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {s : Ω → ℝ} (hs : Measurable s) (y : Ω) :
    tunedDensity γ η s (P 0) y ≤
      ENNReal.ofReal (rankFactor γ (Real.exp ε₀) n ^ (1 + η)) * tunedDensity γ η s (P n) y := by
  have hR := one_le_rankFactor h0 h1 (Real.one_le_exp hε) hn
  obtain ⟨a1, a2, a3, a4, a5⟩ := rank_facts (γ := γ) hs (P 0) y
  obtain ⟨b1, b2, b3, b4, b5⟩ := rank_facts (γ := γ) hs (P n) y
  rw [tunedDensity_eq, tunedDensity_eq]
  refine selDensity_tnb_le h0 h1 hη (by linarith) a1 a2 a3 b1 b2 b3 ?_ ?_
  · rw [a4, b4]; exact chain_above_le h0 h1 hε hn hP (measurableSet_le measurable_const hs)
  · rw [a5, b5]; exact chain_above_le h0 h1 hε hn hP (measurableSet_lt measurable_const hs)

private theorem tuned_indist_aux (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 ≤ ε₀) (hn : 1 ≤ n)
    (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {s : Ω → ℝ} (hs : Measurable s) :
    Indist (Curve.pureDP (tunedEps γ η n ε₀)) (tunedLaw (tnbMass γ η) s (P n)) (tunedLaw (tnbMass γ η) s (P 0)) := by
  have hR := one_le_rankFactor h0 h1 (Real.one_le_exp hε) hn
  rw [indist_pureDP_iff]
  intro E hE
  rw [tunedLaw_eq hs, tunedLaw_eq hs, withDensity_apply _ hE, withDensity_apply _ hE, exp_tunedEps h0 h1 hε hn,
    ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hdom := indist_pureDP_iff_le.1 (chain_symIndist hP n.zero_le le_rfl).2
  rw [Nat.sub_zero, Real.exp_nat_mul] at hdom
  calc ∫⁻ y in E, tunedDensity γ η s (P 0) y ∂P 0
      ≤ ∫⁻ y in E, ENNReal.ofReal (rankFactor γ (Real.exp ε₀) n ^ (1 + η)) * tunedDensity γ η s (P n) y ∂P 0 :=
        lintegral_mono fun y => tunedDensity_le h0 h1 hη hε hn hP hs y
    _ ≤ ∫⁻ y in E, ENNReal.ofReal (rankFactor γ (Real.exp ε₀) n ^ (1 + η)) * tunedDensity γ η s (P n) y
          ∂(ENNReal.ofReal (Real.exp ε₀ ^ n) • P n) := lintegral_mono' (Measure.restrict_mono le_rfl hdom) le_rfl
    _ = _ := by
        rw [Measure.restrict_smul, lintegral_smul_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul]
        rfl

/-- **Upper bound for a chain of `n` record changes.** Each step has the pure-DP parameter `ε₀` in both directions. Then the
released outputs for the two ends of the chain have the pure-DP parameter `T_n` in both directions. -/
theorem tuned_symIndist (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 ≤ ε₀) (hn : 1 ≤ n)
    (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {s : Ω → ℝ} (hs : Measurable s) :
    SymIndist (Curve.pureDP (tunedEps γ η n ε₀)) (tunedLaw (tnbMass γ η) s (P 0)) (tunedLaw (tnbMass γ η) s (P n)) := by
  refine ⟨?_, tuned_indist_aux h0 h1 hη hε hn hP hs⟩
  have := tuned_indist_aux (P := fun i => P (n - i)) h0 h1 hη hε hn (fun i hi => by
    have := (hP (n - (i + 1)) (by omega)).symm
    rwa [show n - (i + 1) + 1 = n - i by omega] at this) hs
  simpa using this

end Chain

/-! ### Data sets, records and patients -/

section Patients

variable {ι U : Type*} {α : ι → Type*} {G : Grouping ι U} {n : ℕ}

/-- Two data sets that differ in one patient with at most `n` records are the ends of a chain of `n` steps. Each step changes at
most one record. -/
theorem exists_recordChain {r : RecRel α} (hr : r.IsRefl) (hG : ∀ u, (G.records u).encard ≤ n) {D D' : ∀ i, α i}
    (h : G.Adj r D D') :
    ∃ d : ℕ → ∀ i, α i, d 0 = D ∧ d n = D' ∧ ∀ k < n, (Grouping.record ι).Adj r (d k) (d (k + 1)) ∨ d k = d (k + 1) := by
  classical
  obtain ⟨u, h1, h2⟩ := h
  have hfin : (G.records u).Finite := finite_of_encard_le_coe (hG u)
  set l := hfin.toFinset.toList with hl
  have hlen : l.length ≤ n := by
    have := hG u
    rw [hfin.encard_eq_coe_toFinset_card] at this
    rw [hl, Finset.length_toList]
    exact_mod_cast this
  have hmem (i : ι) : i ∈ l ↔ G.mem i u := by simp [hl]
  refine ⟨fun k i => if i ∈ l.take k then D' i else D i, by simp, ?_, fun k _ => ?_⟩
  · funext i
    dsimp only
    rw [List.take_of_length_le hlen]
    split_ifs with hi
    · rfl
    · exact h2 i fun h => hi ((hmem i).2 h)
  · rcases lt_or_ge k l.length with hk | hk
    · have ht (i : ι) : i ∈ l.take (k + 1) ↔ i ∈ l.take k ∨ i = l[k] := by
        rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
      refine Or.inl ⟨l[k], fun i => ?_, fun i hi => ?_⟩
      · simp only [ht]
        by_cases a : i ∈ l.take k
        · simp only [a, true_or, ite_true]
          exact hr i _
        · by_cases b : i = l[k]
          · rw [ite_eq_right a, ite_eq_left (Or.inr b)]
            exact h1 i
          · simp only [a, b, or_false, ite_false]
            exact hr i _
      · have hi' : i ≠ l[k] := hi
        simp only [ht, hi', or_false]
    · right
      dsimp only
      rw [List.take_of_length_le hk, List.take_of_length_le (by omega)]

variable {γ η ε₀ : ℝ}

/-- The laws of one run along the chain of data sets. -/
private theorem exists_lawChain (hε : 0 ≤ ε₀) (hG : ∀ u, (G.records u).encard ≤ n) {r : RecRel α} (hr : r.IsRefl) (hrs : r.IsSymm)
    {M : (∀ i, α i) → Measure Ω} (hpr : ∀ D, IsProbabilityMeasure (M D))
    (hM : DP ((Grouping.record ι).Adj r) (Curve.pureDP ε₀) M) {D D' : ∀ i, α i} (h : G.Adj r D D') :
    ∃ P : ℕ → Measure Ω, (∀ k, IsProbabilityMeasure (P k)) ∧ P 0 = M D ∧ P n = M D' ∧
      ∀ k < n, SymIndist (Curve.pureDP ε₀) (P k) (P (k + 1)) := by
  obtain ⟨d, rfl, rfl, hd⟩ := exists_recordChain hr hG h
  refine ⟨fun k => M (d k), fun k => hpr _, rfl, rfl, fun k hk => ?_⟩
  rcases hd k hk with h | h
  · exact ⟨hM h, hM (h.symm hrs)⟩
  · change SymIndist _ (M (d k)) (M (d (k + 1)))
    rw [h]
    exact (SymIndist.refl _).mono (Curve.pureDP_zero ▸ Curve.approx_mono hε le_rfl)

/-- **Upper bound at the patient level.** Each patient has at most `n` records, one run is `ε₀`-DP for one record, and `K` has the
truncated negative binomial law. Then the released output is `T_n`-DP for one patient. -/
theorem tuned_patient_dp (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 ≤ ε₀) (hn : 1 ≤ n)
    (hG : ∀ u, (G.records u).encard ≤ n) {r : RecRel α} (hr : r.IsRefl) (hrs : r.IsSymm) {M : (∀ i, α i) → Measure Ω}
    (hpr : ∀ D, IsProbabilityMeasure (M D)) (hM : DP ((Grouping.record ι).Adj r) (Curve.pureDP ε₀) M) {s : Ω → ℝ}
    (hs : Measurable s) :
    DP (G.Adj r) (Curve.pureDP (tunedEps γ η n ε₀)) fun D => tunedLaw (tnbMass γ η) s (M D) := by
  intro D D' h
  obtain ⟨P, i0, e0, e1, hP⟩ := exists_lawChain hε hG hr hrs hpr hM h
  have := (tuned_symIndist h0 h1 hη hε hn hP hs).1
  rwa [e0, e1] at this

end Patients

/-! ### The noisy count -/

section Count

variable {ε₀ : ℝ}

private theorem dlapMass_eq (ε : ℝ) (k : ℤ) : dlapMass ε k = (Real.exp ε - 1) / (1 + Real.exp ε) / Real.exp ε ^ k.natAbs := by
  have h := Real.exp_pos ε
  have e : -ε * |(k : ℝ)| = -((k.natAbs : ℝ) * ε) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; ring
  rw [dlapMass, e, Real.exp_neg ε, Real.exp_neg, Real.exp_nat_mul]
  field_simp
  ring

private theorem hasSum_tail (hε : 0 < ε₀) (m : ℕ) :
    HasSum (fun i : ℕ => (Real.exp ε₀ - 1) / (1 + Real.exp ε₀) / Real.exp ε₀ ^ (m + 1 + i)) (breakLow (Real.exp ε₀) m) := by
  have hA := Real.one_lt_exp_iff.2 hε
  have h := (hasSum_geometric_of_lt_one (r := (Real.exp ε₀)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hA)).mul_left
    ((Real.exp ε₀ - 1) / (1 + Real.exp ε₀) / Real.exp ε₀ ^ (m + 1))
  have e : (Real.exp ε₀ - 1) / (1 + Real.exp ε₀) / Real.exp ε₀ ^ (m + 1) * (1 - (Real.exp ε₀)⁻¹)⁻¹ = breakLow (Real.exp ε₀) m := by
    have h1 : Real.exp ε₀ - 1 ≠ 0 := by linarith
    rw [breakLow, pow_succ]
    field_simp
  rw [e] at h
  refine h.congr_fun fun i => ?_
  rw [pow_add, inv_pow]
  field_simp

/-- The discrete Laplace law has the mass `u_m` above `m`. -/
theorem dlap_Ioi (hε : 0 < ε₀) (m : ℕ) : (latMeasure (dlapMass ε₀)).real (Ioi (m : ℤ)) = breakLow (Real.exp ε₀) m := by
  have hb := (breakLow_pos (Real.exp_pos ε₀) m).le
  have : HasSum ((Ioi (m : ℤ)).indicator (dlapMass ε₀)) (breakLow (Real.exp ε₀) m) := by
    refine (Function.Injective.hasSum_iff (g := fun i : ℕ => (m : ℤ) + 1 + i) (fun a b h => by simpa using h) ?_).1 ?_
    · intro x hx
      refine indicator_of_notMem (fun h => hx ⟨(x - (m + 1)).toNat, ?_⟩) _
      simp only [mem_Ioi] at h
      simp only
      omega
    · refine (hasSum_tail hε m).congr_fun fun i => ?_
      rw [Function.comp_apply, indicator_of_mem (by simp only [mem_Ioi]; omega), dlapMass_eq]
      congr 2
  rw [measureReal_def, latMeasure_apply (isSymmLatticeLaw_dlapMass hε), this.tsum_eq, ENNReal.toReal_ofReal hb]

/-- The discrete Laplace law has the mass `u_m` on the integers up to `-(m + 1)`. -/
theorem dlap_Iic (hε : 0 < ε₀) (m : ℕ) :
    (latMeasure (dlapMass ε₀)).real (Iic (-((m : ℤ) + 1))) = breakLow (Real.exp ε₀) m := by
  have hb := (breakLow_pos (Real.exp_pos ε₀) m).le
  have : HasSum ((Iic (-((m : ℤ) + 1))).indicator (dlapMass ε₀)) (breakLow (Real.exp ε₀) m) := by
    refine (Function.Injective.hasSum_iff (g := fun i : ℕ => -((m : ℤ) + 1 + i)) (fun a b h => by simpa using h) ?_).1 ?_
    · intro x hx
      refine indicator_of_notMem (fun h => hx ⟨(-x - (m + 1)).toNat, ?_⟩) _
      simp only [mem_Iic] at h
      simp only
      omega
    · refine (hasSum_tail hε m).congr_fun fun i => ?_
      rw [Function.comp_apply, indicator_of_mem (by simp only [mem_Iic]; omega), dlapMass_eq]
      congr 2
      omega
  rw [measureReal_def, latMeasure_apply (isSymmLatticeLaw_dlapMass hε), this.tsum_eq, ENNReal.toReal_ofReal hb]

private theorem latShift_real (p : ℤ → ℝ) (c : ℤ) (S : Set ℤ) :
    (latShift p c).real S = (latMeasure p).real ((fun x => x + c) ⁻¹' S) := by
  rw [measureReal_def, latShift, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete, ← measureReal_def]

/-- For the count `n` the noisy count has the mass `v_j` above `j < n`. -/
theorem latShift_Ioi_real (hε : 0 < ε₀) {n j : ℕ} (hj : j < n) :
    (latShift (dlapMass ε₀) n).real (Ioi (j : ℤ)) = breakHigh (Real.exp ε₀) n j := by
  have := isProbabilityMeasure_latMeasure (isSymmLatticeLaw_dlapMass hε)
  have h : (fun x : ℤ => x + n) ⁻¹' Ioi (j : ℤ) = (Iic (-(((n - 1 - j : ℕ) : ℤ) + 1)))ᶜ := by
    ext x; simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_Iic]; omega
  rw [latShift_real, h, probReal_compl_eq_one_sub measurableSet_Iic, dlap_Iic hε, breakHigh_eq]

private theorem latShift_zero (p : ℤ → ℝ) : latShift p 0 = latMeasure p := by simp [latShift]

/-- If the counts differ by at most one, the noisy counts are `ε₀`-close in both directions. -/
theorem latShift_symIndist (hε : 0 < ε₀) {c c' : ℤ} (h : |c - c'| ≤ 1) :
    SymIndist (Curve.pureDP ε₀) (latShift (dlapMass ε₀) c) (latShift (dlapMass ε₀) c') := by
  have hL := isSymmLatticeLaw_dlapMass hε
  have key {c c' : ℤ} (h : |c - c'| ≤ 1) : Indist (Curve.pureDP ε₀) (latShift (dlapMass ε₀) c) (latShift (dlapMass ε₀) c') := by
    refine indist_pureDP_of_singleton fun k => ?_
    have e (d : ℤ) : latShift (dlapMass ε₀) d {k} = ENNReal.ofReal (dlapMass ε₀ (k - d)) := by
      rw [latShift, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), ← latMeasure_singleton hL]
      congr 1; ext x; simp only [mem_preimage, mem_singleton_iff]; omega
    rw [e, e, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : |((k - c : ℤ) : ℝ)| ≤ |((k - c' : ℤ) : ℝ)| + 1 := by
      have : |k - c| ≤ |k - c'| + 1 := (abs_sub_le k c' c).trans (by rw [abs_sub_comm c' c]; omega)
      exact_mod_cast this
    rw [dlapMass, dlapMass, mul_left_comm, ← Real.exp_add]
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hε.le)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (div_nonneg (by linarith) (by positivity))
  exact ⟨key h, key (by rwa [abs_sub_comm])⟩

end Count

/-! ### Sharpness -/

section Sharp

variable {γ η ε₀ : ℝ}

/-- The law of the released output is a probability law. -/
theorem isProbabilityMeasure_tunedLaw (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) {s : Ω → ℝ} (hs : Measurable s)
    (P : Measure Ω) [IsProbabilityMeasure P] : IsProbabilityMeasure (tunedLaw (tnbMass γ η) s P) := by
  refine ⟨?_⟩
  rw [tunedLaw, Measure.sum_apply _ MeasurableSet.univ, ← tsum_tnbMass h0 h1 hη]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_winner hs) MeasurableSet.univ, preimage_univ, measure_univ,
    smul_eq_mul, mul_one]

theorem tunedLaw_singleton [MeasurableSingletonClass Ω] {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω)
    [IsProbabilityMeasure P] (y : Ω) : tunedLaw (tnbMass γ η) s P {y} = tunedDensity γ η s P y * P {y} := by
  rw [tunedLaw_eq hs, withDensity_apply _ (measurableSet_singleton y)]
  exact lintegral_singleton _ y

/-- **The lower bound that one output `y` gives.** Let `y` have the ratio `c` in one run, let `a` bound the mass of the outputs
that are at least as good as `y` under `P`, and let `v` be a lower bound for the mass of the better outputs under `Q`. -/
theorem outcome_lower [MeasurableSingletonClass Ω] (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) {s : Ω → ℝ} (hs : Measurable s)
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {y : Ω} {c a v ε : ℝ}
    (hq : 0 < Q.real {y}) (hpq : P.real {y} = c * Q.real {y}) (ha : P.real {x | s y ≤ s x} ≤ a)
    (hv0 : 0 ≤ v) (hv : v ≤ Q.real {x | s y < s x})
    (h : Indist (Curve.pureDP ε) (tunedLaw (tnbMass γ η) s Q) (tunedLaw (tnbMass γ η) s P)) :
    c * (γ + (1 - γ) * v) ^ (1 + η) ≤ Real.exp ε * (γ + (1 - γ) * a) ^ (1 + η) := by
  obtain ⟨a1, a2, a3, a4, -⟩ := rank_facts (γ := γ) hs P y
  obtain ⟨b1, b2, b3, -, b5⟩ := rank_facts (γ := γ) hs Q y
  have hκ := tnbScale_pos (η := η) h0 h1
  have hh : 0 < 1 - γ := by linarith
  have ha0 : 0 ≤ a := measureReal_nonneg.trans ha
  have pa : 0 < γ + (1 - γ) * a := by positivity
  have pv : 0 < γ + (1 - γ) * v := by positivity
  have h2 := h.pureDP_singleton y
  rw [tunedLaw_singleton hs, tunedLaw_singleton hs, tunedDensity_eq, tunedDensity_eq] at h2
  have lo := (selDensity_tnb_bounds h0 h1 hη a1 a2 a3).1
  have up := (selDensity_tnb_bounds h0 h1 hη b1 b2 b3).2
  rw [a4] at lo
  rw [b5] at up
  have lo' : ENNReal.ofReal (tnbScale γ η * (γ + (1 - γ) * a) ^ (-(1 + η))) ≤ _ :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by have := measureReal_nonneg (μ := P) (s := {x | s y ≤ s x}); positivity) (by gcongr) (by linarith)) hκ.le)).trans lo
  have up' := up.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      pv (by gcongr : γ + (1 - γ) * v ≤ γ + (1 - γ) * Q.real {x | s y < s x}) (by linarith : -(1 + η) ≤ 0)) hκ.le))
  have h3 := (mul_le_mul_left lo' (P {y})).trans (h2.trans (mul_le_mul_right (mul_le_mul_left up' (Q {y})) _))
  rw [← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := Q), hpq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.rpow_neg pa.le, Real.rpow_neg pv.le] at h3
  have ea : 0 < (γ + (1 - γ) * a) ^ (1 + η) := Real.rpow_pos_of_pos pa _
  have ev : 0 < (γ + (1 - γ) * v) ^ (1 + η) := Real.rpow_pos_of_pos pv _
  field_simp at h3
  linarith

private theorem tendsto_breakLow {A : ℝ} (hA : 1 < A) : Filter.Tendsto (fun m : ℕ => breakLow A m) Filter.atTop (nhds 0) := by
  have hA0 : 0 < A := by linarith
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := A⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hA)).const_mul (1 / (1 + A))
  rw [mul_zero] at this
  refine this.congr fun m => ?_
  rw [breakLow, inv_pow]; field_simp

/-- The step from the lower bounds to the exact parameter. -/
private theorem tunedEps_le_of_forall (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 < ε₀) {n j : ℕ} (hn : 1 ≤ n)
    (hj : rankFactor γ (Real.exp ε₀) n =
      (γ + (1 - γ) * breakHigh (Real.exp ε₀) n j) / (γ + (1 - γ) * breakLow (Real.exp ε₀) j)) {ε : ℝ}
    (h : ∀ m : ℕ, Real.exp ε₀ ^ n * (γ + (1 - γ) * breakHigh (Real.exp ε₀) n j) ^ (1 + η) ≤
      Real.exp ε * (γ + (1 - γ) * (breakLow (Real.exp ε₀) j + breakLow (Real.exp ε₀) m)) ^ (1 + η)) :
    tunedEps γ η n ε₀ ≤ ε := by
  have hA := Real.one_lt_exp_iff.2 hε
  have hu := den_pos h0 h1 (Real.exp_pos ε₀) j
  have hv : 0 < γ + (1 - γ) * breakHigh (Real.exp ε₀) n j := by
    have := breakLow_le_breakHigh hA.le n j
    nlinarith
  have hlim0 := tendsto_breakLow hA
  have hlim : Filter.Tendsto (fun m : ℕ => Real.exp ε *
      (γ + (1 - γ) * (breakLow (Real.exp ε₀) j + breakLow (Real.exp ε₀) m)) ^ (1 + η)) Filter.atTop
      (nhds (Real.exp ε * (γ + (1 - γ) * breakLow (Real.exp ε₀) j) ^ (1 + η))) := by
    refine Filter.Tendsto.const_mul _ (Filter.Tendsto.rpow_const ?_ (Or.inl hu.ne'))
    have := ((hlim0.const_add (breakLow (Real.exp ε₀) j)).const_mul (1 - γ)).const_add γ
    rwa [add_zero] at this
  have key := ge_of_tendsto' hlim h
  rw [← Real.exp_le_exp, exp_tunedEps h0 h1 hε.le hn, hj, Real.div_rpow hv.le hu.le, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos hu _)]
  exact key

/-- The score of the integer output `x`: the integers above `j` have the best score `1`. The integers `x ≤ 0` have the score
`-1 / (1 - x)`, which increases for `x → -∞`. The integers `1, …, j` have the worst score `-2`. -/
noncomputable def rankScore (j : ℕ) (x : ℤ) : ℝ := if (j : ℤ) < x then 1 else if x ≤ 0 then -(1 - (x : ℝ))⁻¹ else -2

private theorem rankScore_neg (j m : ℕ) : rankScore j (-((m : ℤ) + 1)) = -((m : ℝ) + 2)⁻¹ := by
  rw [rankScore, ite_eq_right (by omega), ite_eq_left (by omega)]
  push_cast; ring_nf

private theorem rankScore_gt {j m : ℕ} {x : ℤ} (hx : (j : ℤ) < x) : rankScore j (-((m : ℤ) + 1)) < rankScore j x := by
  rw [rankScore_neg, rankScore, ite_eq_left hx]
  have : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
  linarith

private theorem rankScore_ge {j m : ℕ} {x : ℤ} (h : rankScore j (-((m : ℤ) + 1)) ≤ rankScore j x) :
    (j : ℤ) < x ∨ x ≤ -((m : ℤ) + 1) := by
  by_contra hc
  rw [not_or, not_lt, not_le] at hc
  rw [rankScore_neg, rankScore, ite_eq_right (not_lt.2 hc.1)] at h
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  split_ifs at h with hx
  · have hx' : (-(m : ℝ) - 1) < x := by have := hc.2; push_cast [← @Int.cast_lt ℝ] at this; linarith
    have hx0 : (x : ℝ) ≤ 0 := by exact_mod_cast hx
    have := (inv_le_inv₀ (by linarith) hm).1 (neg_le_neg_iff.1 h)
    linarith
  · have : ((m : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [m.cast_nonneg (α := ℝ)])
    linarith

private theorem breakLow_add (A : ℝ) (hA : 0 < A) (m n : ℕ) : breakLow A m = A ^ n * breakLow A (m + n) := by
  rw [breakLow, breakLow, pow_add]; field_simp

private theorem low_union (hε : 0 < ε₀) (j m : ℕ) {S : Set ℤ} (hS : S ⊆ Ioi (j : ℤ) ∪ Iic (-((m : ℤ) + 1))) :
    (latShift (dlapMass ε₀) 0).real S ≤ breakLow (Real.exp ε₀) j + breakLow (Real.exp ε₀) m := by
  have := isProbabilityMeasure_latMeasure (isSymmLatticeLaw_dlapMass hε)
  rw [latShift_zero, ← dlap_Ioi hε, ← dlap_Iic hε]
  exact (measureReal_mono hS).trans (measureReal_union_le _ _)

/-- **Sharpness by the noisy count.** For an index `j` that attains the maximum in `R_n`, the released outputs for the counts `0`
and `n` have no parameter below `T_n`. -/
theorem count_sharp (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀) {n j : ℕ} (hjn : j < n)
    (hj : rankFactor γ (Real.exp ε₀) n =
      (γ + (1 - γ) * breakHigh (Real.exp ε₀) n j) / (γ + (1 - γ) * breakLow (Real.exp ε₀) j)) {ε : ℝ}
    (h : Indist (Curve.pureDP ε) (tunedLaw (tnbMass γ η) (rankScore j) (latShift (dlapMass ε₀) n))
      (tunedLaw (tnbMass γ η) (rankScore j) (latShift (dlapMass ε₀) 0))) : tunedEps γ η n ε₀ ≤ ε := by
  have hL := isSymmLatticeLaw_dlapMass hε
  have i0 := isProbabilityMeasure_latShift hL 0
  have i1 := isProbabilityMeasure_latShift hL n
  have hA := Real.one_lt_exp_iff.2 hε
  refine tunedEps_le_of_forall h0 h1 hε (by omega) hj fun m => ?_
  have hsing (c : ℤ) : (latShift (dlapMass ε₀) c).real {-((m : ℤ) + 1)} = dlapMass ε₀ (-((m : ℤ) + 1) - c) := by
    have e : (fun x : ℤ => x + c) ⁻¹' {-((m : ℤ) + 1)} = {-((m : ℤ) + 1) - c} := by
      ext x; simp only [mem_preimage, mem_singleton_iff]; omega
    rw [latShift_real, e, measureReal_def, latMeasure_singleton hL, ENNReal.toReal_ofReal (hL.pos _).le]
  refine outcome_lower (y := -((m : ℤ) + 1)) h0 h1 hη (measurable_of_countable _) ?_ ?_
    (low_union hε j m fun x hx => rankScore_ge hx) ?_ ?_ h
  · rw [hsing]; exact hL.pos _
  · rw [hsing, hsing, dlapMass_eq, dlapMass_eq, show (-((m : ℤ) + 1) - n).natAbs = (-((m : ℤ) + 1) - 0).natAbs + n by omega,
      pow_add]
    field_simp
  · exact (breakLow_pos (Real.exp_pos _) j).le.trans (breakLow_le_breakHigh hA.le n j)
  · rw [← latShift_Ioi_real hε hjn]
    exact measureReal_mono fun x hx => rankScore_gt hx

/-- The coarse output with three values: `2` for the integers above `j`, `1` for the integers up to `-(m + 1)`, and `0` for the
others. -/
def coarse (j m : ℕ) (x : ℤ) : Fin 3 := if (j : ℤ) < x then 2 else if x ≤ -((m : ℤ) + 1) then 1 else 0

/-- **Sharpness by three outputs.** A parameter that holds for the coarse noisy count for each `m` is at least `T_n`. -/
theorem coarse_sharp (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀) {n j : ℕ} (hjn : j < n)
    (hj : rankFactor γ (Real.exp ε₀) n =
      (γ + (1 - γ) * breakHigh (Real.exp ε₀) n j) / (γ + (1 - γ) * breakLow (Real.exp ε₀) j)) {ε : ℝ}
    (h : ∀ m, Indist (Curve.pureDP ε)
      (tunedLaw (tnbMass γ η) (fun x : Fin 3 => (x : ℝ)) ((latShift (dlapMass ε₀) n).map (coarse j m)))
      (tunedLaw (tnbMass γ η) (fun x : Fin 3 => (x : ℝ)) ((latShift (dlapMass ε₀) 0).map (coarse j m)))) :
    tunedEps γ η n ε₀ ≤ ε := by
  have hL := isSymmLatticeLaw_dlapMass hε
  have i0 := isProbabilityMeasure_latShift hL 0
  have i1 := isProbabilityMeasure_latShift hL n
  have hA := Real.one_lt_exp_iff.2 hε
  refine tunedEps_le_of_forall h0 h1 hε (by omega) hj fun m => ?_
  have hm : Measurable (coarse j m) := measurable_of_countable _
  have j0 : IsProbabilityMeasure ((latShift (dlapMass ε₀) 0).map (coarse j m)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 i0
  have j1 : IsProbabilityMeasure ((latShift (dlapMass ε₀) n).map (coarse j m)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 i1
  have hreal (c : ℤ) (S : Set (Fin 3)) : ((latShift (dlapMass ε₀) c).map (coarse j m)).real S =
      (latShift (dlapMass ε₀) c).real (coarse j m ⁻¹' S) := by
    rw [measureReal_def, Measure.map_apply hm MeasurableSet.of_discrete, ← measureReal_def]
  have hmid (c : ℕ) : ((latShift (dlapMass ε₀) c).map (coarse j m)).real {1} = breakLow (Real.exp ε₀) (m + c) := by
    have e : (fun x : ℤ => x + c) ⁻¹' (coarse j m ⁻¹' {1}) = Iic (-(((m + c : ℕ) : ℤ) + 1)) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_Iic, coarse]
      split_ifs with a b
      · simp; omega
      · simp; omega
      · simp; omega
    rw [hreal, latShift_real, e, dlap_Iic hε]
  have hmid0 := hmid 0
  rw [Nat.cast_zero, add_zero] at hmid0
  refine outcome_lower (y := (1 : Fin 3)) h0 h1 hη (measurable_of_countable _) ?_ ?_ ?_ ?_ ?_ (h m)
  · rw [hmid]; exact breakLow_pos (Real.exp_pos _) _
  · rw [hmid, hmid0, ← breakLow_add _ (Real.exp_pos _)]
  · rw [hreal]
    refine low_union hε j m fun x hx => ?_
    simp only [mem_preimage, mem_ofPred_eq, coarse] at hx
    split_ifs at hx with a b
    · exact Or.inl a
    · exact Or.inr b
    · norm_num at hx
  · exact (breakLow_pos (Real.exp_pos _) j).le.trans (breakLow_le_breakHigh hA.le n j)
  · rw [hreal, ← latShift_Ioi_real hε hjn]
    refine measureReal_mono fun x (hx : (j : ℤ) < x) => ?_
    simp only [mem_preimage, mem_ofPred_eq, coarse, ite_eq_left hx]
    norm_num

end Sharp

/-! ### No event reaches the full ratio -/

section Strict

/-- If each upper set `{x | s y ≤ s x}` with `y ∈ C` has the measure zero, then `C` has the measure zero. -/
private theorem null_of_upper (μ : Measure Ω) (s : Ω → ℝ) (C : Set Ω) (h : ∀ y ∈ C, μ {x | s y ≤ s x} = 0) : μ C = 0 := by
  obtain ⟨T, hT, hTc, hU⟩ := TopologicalSpace.isOpen_biUnion_countable C (fun y => Ioi (s y)) fun _ _ => isOpen_Ioi
  have h1 : μ (⋃ y ∈ T, {x | s y ≤ s x}) = 0 := (measure_biUnion_null_iff hTc).2 fun y hy => h y (hT hy)
  have h2 : μ {x | x ∈ C ∧ ∀ y ∈ C, s x ≤ s y} = 0 := by
    rcases {x | x ∈ C ∧ ∀ y ∈ C, s x ≤ s y}.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he, measure_empty]
    · exact measure_mono_null (fun z hz => hx.2 z hz.1) (h x hx.1)
  refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 h2)
  by_cases hc : ∀ y ∈ C, s x ≤ s y
  · exact Or.inr ⟨hx, hc⟩
  · push Not at hc
    obtain ⟨y, hy, hyx⟩ := hc
    have : s x ∈ ⋃ y ∈ C, Ioi (s y) := mem_iUnion₂.2 ⟨y, hy, hyx⟩
    rw [← hU] at this
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 this
    exact Or.inl (mem_iUnion₂.2 ⟨z, hz, (mem_Ioi.1 hzx).le⟩)

variable {ε₀ γ η : ℝ} {n : ℕ} {P : ℕ → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]

/-- If the first step multiplies the mass above each rank of `F` by `e^ε₀`, it multiplies the mass of `F` by `e^ε₀`. -/
private theorem first_step_eq (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) (hn : 1 ≤ n) {s : Ω → ℝ}
    {F : Set Ω} (hF : ∀ y ∈ F, (P 1).real {x | s y ≤ s x} = Real.exp ε₀ * (P 0).real {x | s y ≤ s x}) :
    P 1 F = ENNReal.ofReal (Real.exp ε₀) * P 0 F := by
  have hle := indist_pureDP_iff_le.1 (hP 0 hn).1
  have hsub := Measure.sub_add_cancel_of_le hle
  have h0 : (ENNReal.ofReal (Real.exp ε₀) • P 0 - P (0 + 1)) F = 0 := by
    refine null_of_upper _ s F fun y hy => ?_
    have h := congrArg (fun μ : Measure Ω => μ {x | s y ≤ s x}) hsub
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, zero_add] at h
    have h2 := congrArg ENNReal.ofReal (hF y hy)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_measureReal, ofReal_measureReal] at h2
    rw [← h2] at h
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 (h.trans (zero_add _).symm)
  have h := congrArg (fun μ : Measure Ω => μ F) hsub
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, h0, zero_add] at h
  exact h

/-- **No event attains the ratio.** Let `ε₀ > 0`. For each event `E` with a positive probability, the ratio of the two probabilities
of the released output is strictly less than `e^(T_n)`. This is about the ratio of one event. The exact parameter of one mechanism
can be `T_n` (`noisyCount_tuned_iff`). -/
theorem tuned_event_lt (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀) (hn : 1 ≤ n)
    (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {s : Ω → ℝ} (hs : Measurable s) {E : Set Ω}
    (hE : MeasurableSet E) (hpos : tunedLaw (tnbMass γ η) s (P 0) E ≠ 0) :
    tunedLaw (tnbMass γ η) s (P 0) E <
      ENNReal.ofReal (Real.exp (tunedEps γ η n ε₀)) * tunedLaw (tnbMass γ η) s (P n) E := by
  have hA := Real.one_lt_exp_iff.2 hε
  have hR := one_le_rankFactor h0 h1 hA.le hn
  have hRp : 0 < rankFactor γ (Real.exp ε₀) n ^ (1 + η) := Real.rpow_pos_of_pos (by linarith) _
  have i0 := isProbabilityMeasure_tunedLaw h0 h1 hη hs (P 0)
  have i1 := isProbabilityMeasure_tunedLaw h0 h1 hη hs (P n)
  have mD (Q : Measure Ω) := measurable_tunedDensity (γ := γ) (η := η) hs Q
  have hlaw (Q : Measure Ω) [IsProbabilityMeasure Q] {F : Set Ω} (hF : MeasurableSet F) :
      tunedLaw (tnbMass γ η) s Q F = ∫⁻ y in F, tunedDensity γ η s Q y ∂Q := by
    rw [tunedLaw_eq hs, withDensity_apply _ hF]; rfl
  -- the ranks at which the first step is extreme
  set B : Set Ω := {y | (P 1).real {x | s y ≤ s x} = Real.exp ε₀ * (P 0).real {x | s y ≤ s x}} with hB
  have mB : MeasurableSet B := by
    have hanti (Q : Measure Ω) [IsProbabilityMeasure Q] : Measurable fun y => Q.real {x | s y ≤ s x} := by
      have : Antitone fun t : ℝ => Q.real {x | t ≤ s x} := fun a b h =>
        measureReal_mono fun x (hx : b ≤ s x) => h.trans hx
      exact this.measurable.comp hs
    exact measurableSet_eq_fun (hanti (P 1)) ((hanti (P 0)).const_mul _)
  have hT := exp_tunedEps (η := η) h0 h1 hε.le hn
  have hall := (tuned_symIndist h0 h1 hη hε.le hn hP hs).2
  -- the part of the event inside `B`
  have hin : tunedLaw (tnbMass γ η) s (P 0) (E ∩ B) ≤ ENNReal.ofReal (Real.exp (tunedEps γ η n ε₀) / Real.exp ε₀ ^ 2) *
      tunedLaw (tnbMass γ η) s (P n) (E ∩ B) := by
    have hdom : (P 0).restrict (E ∩ B) ≤ ENNReal.ofReal (Real.exp ε₀ ^ n / Real.exp ε₀ ^ 2) • (P n).restrict (E ∩ B) := by
      refine Measure.le_iff.2 fun F hF => ?_
      rw [Measure.smul_apply, Measure.restrict_apply hF, Measure.restrict_apply hF, smul_eq_mul]
      have e1 := first_step_eq hP hn (s := s) (F := F ∩ (E ∩ B)) fun y hy => hy.2.2
      have e2 := indist_pureDP_iff.1 (chain_symIndist hP hn le_rfl).2 (F ∩ (E ∩ B)) (hF.inter (hE.inter mB))
      rw [e1, Real.exp_nat_mul] at e2
      have e3 := mul_le_mul_right e2 (ENNReal.ofReal (Real.exp ε₀)⁻¹)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (Real.exp_pos _).ne', ENNReal.ofReal_one, one_mul] at e3
      convert e3 using 3
      have : Real.exp ε₀ ^ n = Real.exp ε₀ ^ (n - 1) * Real.exp ε₀ := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [this]; field_simp
    rw [hlaw _ (hE.inter mB), hlaw _ (hE.inter mB)]
    calc ∫⁻ y in E ∩ B, tunedDensity γ η s (P 0) y ∂P 0
        ≤ ∫⁻ y in E ∩ B, ENNReal.ofReal (rankFactor γ (Real.exp ε₀) n ^ (1 + η)) * tunedDensity γ η s (P n) y ∂P 0 :=
          lintegral_mono fun y => tunedDensity_le h0 h1 hη hε.le hn hP hs y
      _ ≤ ∫⁻ y, ENNReal.ofReal (rankFactor γ (Real.exp ε₀) n ^ (1 + η)) * tunedDensity γ η s (P n) y
            ∂(ENNReal.ofReal (Real.exp ε₀ ^ n / Real.exp ε₀ ^ 2) • (P n).restrict (E ∩ B)) := lintegral_mono' hdom le_rfl
      _ = _ := by
        rw [lintegral_smul_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), hT]
        congr 2; ring
  -- the part of the event outside `B`
  have hout (hne : tunedLaw (tnbMass γ η) s (P 0) (E \ B) ≠ 0) : tunedLaw (tnbMass γ η) s (P 0) (E \ B) <
      ENNReal.ofReal (Real.exp (tunedEps γ η n ε₀)) * tunedLaw (tnbMass γ η) s (P n) (E \ B) := by
    have mEB := hE.diff mB
    have hP0 : P 0 (E \ B) ≠ 0 := fun h => hne (by
      rw [hlaw _ mEB, Measure.restrict_eq_zero.2 h, lintegral_zero_measure])
    have hdom := indist_pureDP_iff_le.1 (chain_symIndist hP n.zero_le le_rfl).2
    rw [Nat.sub_zero, Real.exp_nat_mul] at hdom
    have hfin : ∫⁻ y in E \ B, tunedDensity γ η s (P 0) y ∂P 0 ≠ ⊤ := by rw [← hlaw _ mEB]; exact measure_ne_top _ _
    rw [hlaw _ mEB, hlaw _ mEB]
    calc ∫⁻ y in E \ B, tunedDensity γ η s (P 0) y ∂P 0
        < ∫⁻ y in E \ B, ENNReal.ofReal (rankFactor γ (Real.exp ε₀) n ^ (1 + η)) * tunedDensity γ η s (P n) y ∂P 0 := by
          refine setLIntegral_strict_mono mEB hP0 ((mD _).const_mul _) hfin
            (Filter.Eventually.of_forall fun y hy => ?_)
          obtain ⟨a1, a2, a3, a4, a5⟩ := rank_facts (γ := γ) hs (P 0) y
          obtain ⟨b1, b2, b3, b4, b5⟩ := rank_facts (γ := γ) hs (P n) y
          rw [tunedDensity_eq, tunedDensity_eq]
          have mV : MeasurableSet {x | s y ≤ s x} := measurableSet_le measurable_const hs
          refine selDensity_tnb_lt h0 h1 hη (by linarith) a1 a2 a3 b1 b2 b3 ?_ ?_
          · rw [a4, b4]
            exact chain_above_lt h0 h1 hε hn hP mV (lt_of_le_of_ne (real_le_of_indist (hP 0 hn).1 mV) hy.2)
          · rw [a5, b5]; exact chain_above_le h0 h1 hε.le hn hP (measurableSet_lt measurable_const hs)
      _ ≤ ∫⁻ y in E \ B, ENNReal.ofReal (rankFactor γ (Real.exp ε₀) n ^ (1 + η)) * tunedDensity γ η s (P n) y
            ∂(ENNReal.ofReal (Real.exp ε₀ ^ n) • P n) := lintegral_mono' (Measure.restrict_mono le_rfl hdom) le_rfl
      _ = _ := by
        rw [Measure.restrict_smul, lintegral_smul_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hT]
  rw [← measure_inter_add_sdiff E mB, ← measure_inter_add_sdiff (μ := tunedLaw (tnbMass γ η) s (P n)) E mB, mul_add]
  by_cases hz : tunedLaw (tnbMass γ η) s (P 0) (E ∩ B) = 0
  · rw [hz, zero_add]
    rw [← measure_inter_add_sdiff E mB, hz, zero_add] at hpos
    exact (hout hpos).trans_le le_add_self
  · refine ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) ?_ (indist_pureDP_iff.1 hall _ (hE.diff mB))
    refine hin.trans_lt ?_
    have hn0 : tunedLaw (tnbMass γ η) s (P n) (E ∩ B) ≠ 0 := fun h => hz (by simpa [h] using hin)
    refine ENNReal.mul_lt_mul_left hn0 (measure_ne_top _ _) ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 ?_)
    exact div_lt_self (Real.exp_pos _) (one_lt_pow₀ hA two_ne_zero)

/-- **Two fixed laws on a finite output space do not attain `T_n`.** Let `ε₀ > 0`. For each chain on a finite output space with
measurable singletons, the released outputs for the two ends have a parameter strictly less than `T_n`, in both directions. -/
theorem finite_not_attained [Finite Ω] [MeasurableSingletonClass Ω] (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀)
    (hn : 1 ≤ n) (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {s : Ω → ℝ} (hs : Measurable s) :
    ∃ ε < tunedEps γ η n ε₀,
      SymIndist (Curve.pureDP ε) (tunedLaw (tnbMass γ η) s (P 0)) (tunedLaw (tnbMass γ η) s (P n)) := by
  have key {P : ℕ → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
      (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) :
      ∃ ε < tunedEps γ η n ε₀, Indist (Curve.pureDP ε) (tunedLaw (tnbMass γ η) s (P n)) (tunedLaw (tnbMass γ η) s (P 0)) := by
    have i0 := isProbabilityMeasure_tunedLaw h0 h1 hη hs (P 0)
    have i1 := isProbabilityMeasure_tunedLaw h0 h1 hη hs (P n)
    have h (y : Ω) : ∃ ε < tunedEps γ η n ε₀, tunedLaw (tnbMass γ η) s (P 0) {y} ≤
        ENNReal.ofReal (Real.exp ε) * tunedLaw (tnbMass γ η) s (P n) {y} := by
      by_cases hz : tunedLaw (tnbMass γ η) s (P 0) {y} = 0
      · exact ⟨tunedEps γ η n ε₀ - 1, by linarith, hz ▸ zero_le⟩
      · have hlt := tuned_event_lt h0 h1 hη hε hn hP hs (measurableSet_singleton y) hz
        have hn0 : tunedLaw (tnbMass γ η) s (P n) {y} ≠ 0 := fun h => by simp [h] at hlt
        have p0 := ENNReal.toReal_pos hz (measure_ne_top _ _)
        have p1 := ENNReal.toReal_pos hn0 (measure_ne_top _ _)
        have hlt' := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).2 hlt
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← div_lt_iff₀ p1] at hlt'
        refine ⟨Real.log ((tunedLaw (tnbMass γ η) s (P 0) {y}).toReal / (tunedLaw (tnbMass γ η) s (P n) {y}).toReal), ?_, ?_⟩
        · rwa [Real.log_lt_iff_lt_exp (div_pos p0 p1)]
        · rw [Real.exp_log (div_pos p0 p1), ENNReal.ofReal_div_of_pos p1, ENNReal.ofReal_toReal (measure_ne_top _ _),
            ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.div_mul_cancel hn0 (measure_ne_top _ _)]
    choose e he1 he2 using h
    have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure (P 0)
    obtain ⟨y, hy⟩ := Finite.exists_max e
    refine ⟨e y, he1 y, indist_pureDP_of_singleton fun x => (he2 x).trans ?_⟩
    gcongr
    exact hy x
  obtain ⟨a, ha, ha'⟩ := key hP
  obtain ⟨b, hb, hb'⟩ := key (P := fun i => P (n - i)) fun i hi => by
    have := (hP (n - (i + 1)) (by omega)).symm
    rwa [show n - (i + 1) + 1 = n - i by omega] at this
  simp only [Nat.sub_self, Nat.sub_zero] at hb'
  exact ⟨max a b, max_lt ha hb, hb'.mono (Curve.approx_mono (le_max_right _ _) le_rfl),
    ha'.mono (Curve.approx_mono (le_max_left _ _) le_rfl)⟩

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- **No mechanism with finitely many outputs and finitely many data sets attains `T_n`.** Let `ε₀ > 0`. The released output has a
patient-level parameter strictly less than `T_n`. The proof takes a maximum over the pairs of data sets, so it needs both
conditions of finiteness. -/
theorem finite_mechanism_not_attained {ι U : Type*} {α : ι → Type*} [Finite (∀ i, α i)] {G : Grouping ι U}
    [Finite Ω] [MeasurableSingletonClass Ω] (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀) (hn : 1 ≤ n)
    (hG : ∀ u, (G.records u).encard ≤ n) {r : RecRel α} (hr : r.IsRefl) (hrs : r.IsSymm) {M : (∀ i, α i) → Measure Ω}
    (hpr : ∀ D, IsProbabilityMeasure (M D)) (hM : DP ((Grouping.record ι).Adj r) (Curve.pureDP ε₀) M) {s : Ω → ℝ}
    (hs : Measurable s) :
    ∃ ε < tunedEps γ η n ε₀, DP (G.Adj r) (Curve.pureDP ε) fun D => tunedLaw (tnbMass γ η) s (M D) := by
  have h (p : (∀ i, α i) × (∀ i, α i)) : ∃ ε < tunedEps γ η n ε₀, G.Adj r p.1 p.2 →
      Indist (Curve.pureDP ε) (tunedLaw (tnbMass γ η) s (M p.1)) (tunedLaw (tnbMass γ η) s (M p.2)) := by
    by_cases hadj : G.Adj r p.1 p.2
    · obtain ⟨P, i0, e0, e1, hP⟩ := exists_lawChain hε.le hG hr hrs hpr hM hadj
      obtain ⟨ε, hlt, hle⟩ := finite_not_attained h0 h1 hη hε hn hP hs
      exact ⟨ε, hlt, fun _ => e0 ▸ e1 ▸ hle.1⟩
    · exact ⟨tunedEps γ η n ε₀ - 1, by linarith, fun h => absurd h hadj⟩
  choose e he1 he2 using h
  rcases isEmpty_or_nonempty (∀ i, α i) with hem | hne
  · exact ⟨tunedEps γ η n ε₀ - 1, by linarith, fun D => hem.elim D⟩
  · obtain ⟨p, hp⟩ := Finite.exists_max e
    exact ⟨e p, he1 p, fun D D' hadj => (he2 (D, D') hadj).mono (Curve.approx_mono (hp _) le_rfl)⟩

end Strict

/-! ### The exact parameter over all mechanisms -/

section Exact

variable {ι U : Type*} {G : Grouping ι U} {u : U} {n : ℕ} {γ η ε₀ : ℝ}

/-- The number of the records of the patient `u` with the value `true`. -/
noncomputable def recordCount (G : Grouping ι U) (u : U) (D : ι → Bool) : ℕ := {i | G.mem i u ∧ D i = true}.ncard

/-- One run of the extremal mechanism: the number of the true records of the patient `u`, plus discrete Laplace noise with the
masses proportional to `e^(-ε₀ |k|)`. -/
noncomputable def noisyCount (ε₀ : ℝ) (G : Grouping ι U) (u : U) (D : ι → Bool) : Measure ℤ :=
  latShift (dlapMass ε₀) (recordCount G u D)

theorem noisyCount_isProbabilityMeasure (hε : 0 < ε₀) (D : ι → Bool) : IsProbabilityMeasure (noisyCount ε₀ G u D) :=
  isProbabilityMeasure_latShift (isSymmLatticeLaw_dlapMass hε) _

private theorem recordCount_le (hu : (G.records u).Finite) {D D' : ι → Bool}
    (h : (Grouping.record ι).Adj RecRel.replace D D') : recordCount G u D ≤ recordCount G u D' + 1 := by
  obtain ⟨i, -, hi⟩ := h
  have hf : {i | G.mem i u ∧ D' i = true}.Finite := hu.subset fun x hx => hx.1
  refine (ncard_le_ncard (fun x hx => ?_) (hf.insert i)).trans (ncard_insert_le i _)
  by_cases hx' : x = i
  · exact Or.inl hx'
  · exact Or.inr ⟨hx.1, by rw [← hi x hx']; exact hx.2⟩

/-- The noisy count is `ε₀`-DP for the replacement of one record. -/
theorem noisyCount_dp (hε : 0 < ε₀) (hu : (G.records u).Finite) :
    DP ((Grouping.record ι).Adj RecRel.replace) (Curve.pureDP ε₀) (noisyCount ε₀ G u) := by
  intro D D' h
  have h1 := recordCount_le hu h
  have h2 := recordCount_le hu (h.symm RecRel.replace_isSymm)
  exact (latShift_symIndist hε (by rw [abs_le]; omega)).1

private theorem exists_pair (hu : (G.records u).encard = n) :
    ∃ D D' : ι → Bool, G.Adj RecRel.replace D D' ∧ recordCount G u D = n ∧ recordCount G u D' = 0 := by
  classical
  refine ⟨fun i => decide (G.mem i u), fun _ => false, ⟨u, fun _ => trivial, fun i hi => by simp [hi]⟩, ?_, by simp [recordCount]⟩
  have : {i | G.mem i u ∧ decide (G.mem i u) = true} = G.records u := by ext i; simp
  rw [recordCount, this, ncard, hu]; simp

/-- **Attainment as the exact parameter of one mechanism.** Let `ε₀ > 0`. One run is the noisy count of the true records of a patient
`u` with exactly `n` records, and no patient has more than `n` records. There is one index `j` that attains the maximum in `R_n`,
such that for each `ε` the released output with the score `rankScore j` is `ε`-DP for one patient if and only if `T_n ≤ ε`. The index
does not depend on `ε`. No single event attains the ratio `e^(T_n)` (`tuned_event_lt`). -/
theorem noisyCount_tuned_iff (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀) (hn : 1 ≤ n)
    (hG : ∀ v, (G.records v).encard ≤ n) (hu : (G.records u).encard = n) :
    ∃ j < n, rankFactor γ (Real.exp ε₀) n =
        (γ + (1 - γ) * breakHigh (Real.exp ε₀) n j) / (γ + (1 - γ) * breakLow (Real.exp ε₀) j) ∧
      ∀ ε : ℝ, DP (G.Adj RecRel.replace) (Curve.pureDP ε)
        (fun D => tunedLaw (tnbMass γ η) (rankScore j) (noisyCount ε₀ G u D)) ↔ tunedEps γ η n ε₀ ≤ ε := by
  obtain ⟨j, hjn, hj⟩ := exists_rankFactor γ (Real.exp ε₀) hn
  refine ⟨j, hjn, hj, fun ε => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨D, D', hadj, e1, e2⟩ := exists_pair hu
    have := h hadj
    simp only [noisyCount, e1, e2] at this
    exact count_sharp h0 h1 hη hε hjn hj this
  · exact (tuned_patient_dp h0 h1 hη hε.le hn hG RecRel.replace_isRefl RecRel.replace_isSymm
      (noisyCount_isProbabilityMeasure hε) (noisyCount_dp hε (finite_of_encard_le_coe hu.le))
      (measurable_of_countable _)).mono (Curve.approx_mono h le_rfl)

/-- **The exact parameter.** Let `ε₀ > 0`, and let the records be Boolean with the replacement relation. `T_n` is the least
patient-level parameter that holds for all record-level `ε₀`-DP mechanisms, all output spaces (in `Type`) and all measurable
scores. -/
theorem isLeast_tunedEps (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀) (hn : 1 ≤ n)
    (hG : ∀ v, (G.records v).encard ≤ n) (hu : (G.records u).encard = n) :
    IsLeast {ε : ℝ | ∀ (Ω : Type) [MeasurableSpace Ω] (M : (ι → Bool) → Measure Ω) (s : Ω → ℝ),
      (∀ D, IsProbabilityMeasure (M D)) → Measurable s →
      DP ((Grouping.record ι).Adj RecRel.replace) (Curve.pureDP ε₀) M →
      DP (G.Adj RecRel.replace) (Curve.pureDP ε) fun D => tunedLaw (tnbMass γ η) s (M D)} (tunedEps γ η n ε₀) := by
  constructor
  · intro Ω _ M s hM hs hdp
    exact tuned_patient_dp h0 h1 hη hε.le hn hG RecRel.replace_isRefl RecRel.replace_isSymm hM hdp hs
  · intro ε h
    obtain ⟨j, -, -, hj⟩ := noisyCount_tuned_iff h0 h1 hη hε hn hG hu
    exact (hj ε).1 (h ℤ (noisyCount ε₀ G u) (rankScore j) (noisyCount_isProbabilityMeasure hε)
      (measurable_of_countable _) (noisyCount_dp hε (finite_of_encard_le_coe hu.le)))

/-- **The same number for three outputs.** `T_n` is also the least parameter that holds for all record-level `ε₀`-DP mechanisms
with three outputs. For finitely many data sets no such mechanism attains it (`finite_mechanism_not_attained`). -/
theorem isLeast_tunedEps_fin_three (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀) (hn : 1 ≤ n)
    (hG : ∀ v, (G.records v).encard ≤ n) (hu : (G.records u).encard = n) :
    IsLeast {ε : ℝ | ∀ (M : (ι → Bool) → Measure (Fin 3)) (s : Fin 3 → ℝ), (∀ D, IsProbabilityMeasure (M D)) →
      DP ((Grouping.record ι).Adj RecRel.replace) (Curve.pureDP ε₀) M →
      DP (G.Adj RecRel.replace) (Curve.pureDP ε) fun D => tunedLaw (tnbMass γ η) s (M D)} (tunedEps γ η n ε₀) := by
  constructor
  · intro M s hM hdp
    exact tuned_patient_dp h0 h1 hη hε.le hn hG RecRel.replace_isRefl RecRel.replace_isSymm hM hdp (measurable_of_countable _)
  · intro ε h
    obtain ⟨j, hjn, hj⟩ := exists_rankFactor γ (Real.exp ε₀) hn
    obtain ⟨D, D', hadj, e1, e2⟩ := exists_pair hu
    refine coarse_sharp h0 h1 hη hε hjn hj fun m => ?_
    have hm : Measurable (coarse j m) := measurable_of_countable _
    have := h (fun D => (noisyCount ε₀ G u D).map (coarse j m)) (fun x => (x : ℝ))
      (fun D => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 (noisyCount_isProbabilityMeasure hε D))
      ((noisyCount_dp hε (finite_of_encard_le_coe hu.le)).postprocess hm) hadj
    simp only [noisyCount, e1, e2, Nat.cast_zero] at this
    exact this

end Exact

/-! ### Two simple orders of calculation -/

section Orders

variable {γ η ε₀ : ℝ} {n : ℕ}

/-- The factor for one record. -/
theorem rankFactor_one {A : ℝ} (h0 : 0 < γ) (hA : 0 < A) : rankFactor γ A 1 = (A + γ) / (1 + γ * A) := by
  rw [rankFactor, ciSup_unique, breakHigh, breakLow]
  simp only [Fin.default_eq_zero, Fin.val_zero, Nat.sub_self, pow_zero, mul_one]
  have h1 : 1 + γ * A ≠ 0 := by positivity
  have h2 : 1 + A ≠ 0 := by positivity
  have h3 : γ + (1 - γ) * (1 / (1 + A)) = (1 + γ * A) / (1 + A) := by field_simp; ring
  have h4 : γ + (1 - γ) * (1 - 1 / (1 + A)) = (A + γ) / (1 + A) := by field_simp; ring
  rw [h3, h4, div_div_div_cancel_right₀ h2]

/-- For one record the exact parameter is `T(ε₀)`. -/
theorem tunedEps_one (h0 : 0 < γ) (x : ℝ) : tunedEps γ η 1 x = tuneStep γ η x := by
  rw [tunedEps, rankFactor_one h0 (Real.exp_pos x), tuneStep, Nat.cast_one, one_mul]

/-- For `n ≥ 2` the factor `R_n` is strictly less than the factor of one step of size `n ε₀`. -/
theorem rankFactor_lt {A : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hn : 2 ≤ n) :
    rankFactor γ A n < (A ^ n + γ) / (1 + γ * A ^ n) := by
  obtain ⟨j, hj, e⟩ := exists_rankFactor γ A (n := n) (by omega)
  have hA0 : 0 < A := by linarith
  have hn' : A ^ n = A * A ^ j * A ^ (n - 1 - j) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [e, breakHigh, breakLow, hn', div_lt_div_iff₀ (by have := breakLow_pos hA0 j; rw [breakLow] at this; nlinarith) (by positivity)]
  have ha := one_le_pow₀ hA.le (n := j)
  have hb := one_le_pow₀ hA.le (n := n - 1 - j)
  have hab : 1 < A ^ j ∨ 1 < A ^ (n - 1 - j) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact Or.inr (one_lt_pow₀ hA (by omega))
    · exact Or.inl (one_lt_pow₀ hA (by omega))
  set a := A ^ j
  set b := A ^ (n - 1 - j)
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have hh : 0 < 1 - γ := by linarith
  -- the difference of the two sides factors
  have key : (A * a * b + γ) * (γ + (1 - γ) * (1 / ((1 + A) * a))) - (γ + (1 - γ) * (1 - 1 / ((1 + A) * b))) * (1 + γ * (A * a * b)) =
      (1 - γ) * (a * ((A * b - 1) * (b - 1)) + γ * b * ((A * a - 1) * (a - 1))) / ((1 + A) * a * b) := by
    field_simp; ring
  have p1 : 0 < A * b - 1 := by nlinarith
  have p2 : 0 < A * a - 1 := by nlinarith
  have hpos : 0 < a * ((A * b - 1) * (b - 1)) + γ * b * ((A * a - 1) * (a - 1)) := by
    rcases hab with h | h
    · have := sub_pos.2 h
      have := sub_nonneg.2 hb
      positivity
    · have := sub_pos.2 h
      have := sub_nonneg.2 ha
      positivity
  have : 0 < (1 - γ) * (a * ((A * b - 1) * (b - 1)) + γ * b * ((A * a - 1) * (a - 1))) / ((1 + A) * a * b) := by positivity
  linarith

/-- For `n ≥ 2` the factor of one step of size `n ε₀` is strictly less than the product of `n` factors of size `ε₀`. -/
theorem step_pow_lt {A : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hn : 2 ≤ n) :
    (A ^ n + γ) / (1 + γ * A ^ n) < ((A + γ) / (1 + γ * A)) ^ n := by
  have hA0 : 0 < A := by linarith
  -- one more step
  have hstep {x : ℝ} (hx : 1 < x) : (x * A + γ) / (1 + γ * (x * A)) < (x + γ) / (1 + γ * x) * ((A + γ) / (1 + γ * A)) := by
    have hx0 : 0 < x := by linarith
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < γ * (1 - γ) * ((x * A - 1) * ((x - 1) * (A - 1))) := by
      have := sub_pos.2 hx
      have := sub_pos.2 hA
      have : 0 < x * A - 1 := by nlinarith
      have := sub_pos.2 h1
      positivity
    nlinarith
  induction n, hn using Nat.le_induction with
  | base => rw [pow_two, pow_two]; exact hstep hA
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    refine (hstep (one_lt_pow₀ hA (by omega))).trans ?_
    exact mul_lt_mul_of_pos_right ih (by positivity)

/-- **Group-then-tune is not exact:** `T_n < T(n ε₀)` for `n ≥ 2` and `ε₀ > 0`. -/
theorem tunedEps_lt_tuneStep (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀) (hn : 2 ≤ n) :
    tunedEps γ η n ε₀ < tuneStep γ η (n * ε₀) := by
  have hA := Real.one_lt_exp_iff.2 hε
  have h := rankFactor_lt h0 h1 hA hn
  have hR := one_le_rankFactor h0 h1 hA.le (n := n) (by omega)
  rw [tunedEps, tuneStep, Real.exp_nat_mul]
  have := Real.log_lt_log (by linarith) h
  have : 0 < 1 + η := by linarith
  gcongr

/-- **Tune-then-group is worse:** `T(n ε₀) < n T(ε₀)` for `n ≥ 2` and `ε₀ > 0`. -/
theorem tuneStep_mul_lt (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 < ε₀) (hn : 2 ≤ n) :
    tuneStep γ η (n * ε₀) < n * tuneStep γ η ε₀ := by
  have hA := Real.one_lt_exp_iff.2 hε
  have h := Real.log_lt_log (by positivity) (step_pow_lt h0 h1 hA hn)
  rw [Real.log_pow] at h
  rw [tuneStep, tuneStep, Real.exp_nat_mul]
  have : 0 < 1 + η := by linarith
  nlinarith [mul_lt_mul_of_pos_left h this]

/-- `R_n < 1 / γ`. -/
theorem rankFactor_lt_inv {A : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 0 < A) (hn : 1 ≤ n) : rankFactor γ A n < 1 / γ := by
  obtain ⟨j, hj, e⟩ := exists_rankFactor γ A hn
  have hu := breakLow_pos hA j
  have hv := breakLow_pos hA (n - 1 - j)
  rw [e, breakHigh_eq, div_lt_div_iff₀ (den_pos h0 h1 hA j) h0]
  have : 0 < 1 - γ := by linarith
  nlinarith [mul_pos this hu, mul_pos (mul_pos this hv) h0]

/-- The additive cost of the tuning is less than `(1 + η) log (1/γ)` for each group size `n ≥ 1` and each `ε₀ ≥ 0`. -/
theorem tunedEps_lt_add_log (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 ≤ ε₀) (hn : 1 ≤ n) :
    tunedEps γ η n ε₀ < n * ε₀ + (1 + η) * Real.log (1 / γ) := by
  have hR := one_le_rankFactor h0 h1 (Real.one_le_exp hε) hn
  have := Real.log_lt_log (by linarith) (rankFactor_lt_inv h0 h1 (Real.exp_pos ε₀) hn)
  have : 0 < 1 + η := by linarith
  rw [tunedEps]
  gcongr

/-- For fixed `ε₀ > 0` the additive cost of the tuning converges to `(1 + η) log (1/γ)` for `n → ∞`. -/
theorem tendsto_tunedEps_sub (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 < ε₀) :
    Filter.Tendsto (fun n : ℕ => tunedEps γ η n ε₀ - n * ε₀) Filter.atTop (nhds ((1 + η) * Real.log (1 / γ))) := by
  have hA := Real.one_lt_exp_iff.2 hε
  have hh : 0 < 1 - γ := by linarith
  have hk : Filter.Tendsto (fun n : ℕ => (n - 1) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun b => Filter.eventually_atTop.2 ⟨2 * b + 1, fun n hn => by omega⟩
  have hu := (tendsto_breakLow hA).comp hk
  have hlow : Filter.Tendsto (fun n : ℕ => (γ + (1 - γ) * (1 - breakLow (Real.exp ε₀) ((n - 1) / 2))) /
      (γ + (1 - γ) * breakLow (Real.exp ε₀) ((n - 1) / 2))) Filter.atTop (nhds (1 / γ)) := by
    have := (((hu.const_sub 1).const_mul (1 - γ)).const_add γ).div ((hu.const_mul (1 - γ)).const_add γ)
      (by rw [mul_zero, add_zero]; exact h0.ne')
    rw [sub_zero, mul_one, mul_zero, add_zero, add_sub_cancel] at this
    exact this
  have hR : Filter.Tendsto (fun n : ℕ => rankFactor γ (Real.exp ε₀) n) Filter.atTop (nhds (1 / γ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      rw [div_le_iff₀ (den_pos h0 h1 (by linarith) _)]
      refine le_trans ?_ (break_le_rankFactor h0 h1 (by linarith) (by omega : (n - 1) / 2 < n))
      rw [breakHigh_eq]
      have : breakLow (Real.exp ε₀) (n - 1 - (n - 1) / 2) ≤ breakLow (Real.exp ε₀) ((n - 1) / 2) := by
        rw [breakLow, breakLow]
        gcongr
        · exact hA.le
        · omega
      gcongr
    · exact Filter.eventually_atTop.2 ⟨1, fun n hn => (rankFactor_lt_inv h0 h1 (by linarith) hn).le⟩
  have := (hR.log (by positivity)).const_mul (1 + η)
  refine this.congr fun n => ?_
  rw [tunedEps]; ring

variable {P : ℕ → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]

/-- **Tune-then-group** is a valid upper bound: the parameter `T(ε₀)` for one record and group privacy give `n T(ε₀)`. -/
theorem tune_then_group (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 ≤ ε₀)
    (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {s : Ω → ℝ} (hs : Measurable s) :
    SymIndist (Curve.pureDP (n * tuneStep γ η ε₀)) (tunedLaw (tnbMass γ η) s (P 0)) (tunedLaw (tnbMass γ η) s (P n)) := by
  have key (i : ℕ) (hi : i < n) : SymIndist (Curve.pureDP (tuneStep γ η ε₀)) (tunedLaw (tnbMass γ η) s (P i))
      (tunedLaw (tnbMass γ η) s (P (i + 1))) := by
    have := tuned_symIndist (P := fun k => P (i + k)) (n := 1) h0 h1 hη hε le_rfl
      (fun k hk => by obtain rfl : k = 0 := by omega
                      exact hP i hi) hs
    rwa [tunedEps_one h0] at this
  have h := chain_symIndist (P := fun i => tunedLaw (tnbMass γ η) s (P i)) key n.zero_le le_rfl
  rwa [Nat.sub_zero] at h

/-- **Group-then-tune** is a valid upper bound: group privacy gives `n ε₀` for one run, and the tuning gives `T(n ε₀)`. -/
theorem group_then_tune (h0 : 0 < γ) (h1 : γ < 1) (hη : -1 < η) (hε : 0 ≤ ε₀)
    (hP : ∀ i < n, SymIndist (Curve.pureDP ε₀) (P i) (P (i + 1))) {s : Ω → ℝ} (hs : Measurable s) :
    SymIndist (Curve.pureDP (tuneStep γ η (n * ε₀))) (tunedLaw (tnbMass γ η) s (P 0)) (tunedLaw (tnbMass γ η) s (P n)) := by
  have := tuned_symIndist (P := fun k => P (k * n)) (ε₀ := n * ε₀) (n := 1) h0 h1 hη (by positivity) le_rfl
    (fun k hk => by obtain rfl : k = 0 := by omega
                    simpa using chain_symIndist hP n.zero_le le_rfl) hs
  rw [tunedEps_one h0] at this
  simpa using this

end Orders

/-! ### The geometric law and the rational example -/

section Geometric

/-- The geometric law is the truncated negative binomial law with `η = 1`. -/
theorem tnbMass_one {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) : tnbMass γ 1 = geoMass γ := by
  funext k
  have h2 : ∏ l ∈ Finset.range (k + 1), ((l : ℝ) + 1) / (l + 1) = 1 :=
    Finset.prod_eq_one fun l _ => div_self (by positivity)
  rw [tnbMass, ite_eq_right one_ne_zero, h2, geoMass, Real.rpow_neg_one, pow_succ]
  have : 1 - γ ≠ 0 := by linarith
  have h3 : γ⁻¹ - 1 = (1 - γ) / γ := by field_simp
  rw [h3]
  field_simp

/-- The density for the geometric law: `γ / ((1 - (1 - γ) W) (1 - (1 - γ) L))`. -/
theorem selDensity_geo {γ L W : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hL : 0 ≤ L) (hL1 : L ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1) :
    selDensity (geoMass γ) (ENNReal.ofReal L) (ENNReal.ofReal W) =
      ENNReal.ofReal (γ / ((1 - (1 - γ) * W) * (1 - (1 - γ) * L))) := by
  have hh : 0 ≤ 1 - γ := by linarith
  have pow_sum {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : HasSum (fun i : ℕ => ((1 - γ) * x) ^ i) (1 - (1 - γ) * x)⁻¹ :=
    hasSum_geometric_of_lt_one (mul_nonneg hh hx) (by nlinarith)
  have nn {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : Summable fun i : ℕ => ‖((1 - γ) * x) ^ i‖ := by
    refine (pow_sum hx hx1).summable.congr fun i => ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (nn hL hL1) (nn hW hW1)
  have hsum := summable_norm_sum_mul_range_of_summable_norm (nn hL hL1) (nn hW hW1)
  rw [(pow_sum hL hL1).tsum_eq, (pow_sum hW hW1).tsum_eq] at hprod
  have hterm (k : ℕ) : ENNReal.ofReal (geoMass γ k) * ∑ i ∈ Finset.range (k + 1), ENNReal.ofReal L ^ i * ENNReal.ofReal W ^ (k - i) =
      ENNReal.ofReal (γ * ∑ i ∈ Finset.range (k + 1), ((1 - γ) * L) ^ i * ((1 - γ) * W) ^ (k - i)) := by
    have e : γ * ∑ i ∈ Finset.range (k + 1), ((1 - γ) * L) ^ i * ((1 - γ) * W) ^ (k - i) =
        geoMass γ k * ∑ i ∈ Finset.range (k + 1), L ^ i * W ^ (k - i) := by
      rw [geoMass, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : (1 - γ) ^ k = (1 - γ) ^ i * (1 - γ) ^ (k - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      rw [this, mul_pow, mul_pow]; ring
    rw [e, ENNReal.ofReal_mul (by rw [geoMass]; positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hL, ENNReal.ofReal_pow hW]
  rw [selDensity, tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (hsum.of_norm.mul_left γ), tsum_mul_left, ← hprod]
  congr 1
  rw [div_eq_mul_inv, mul_inv]; ring

/-- **The selection identity for the geometric law.** One output `y` is released with the probability
`γ P(y) / ((γ + (1 - γ) z) (γ + (1 - γ) z'))`. Here `z` is the probability of a better score, and `z'` is the probability of a
score that is at least as good. -/
theorem geometric_singleton [MeasurableSingletonClass Ω] {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {s : Ω → ℝ} (hs : Measurable s)
    (P : Measure Ω) [IsProbabilityMeasure P] (y : Ω) :
    (tunedLaw (geoMass γ) s P).real {y} = γ * P.real {y} /
      ((γ + (1 - γ) * P.real {x | s y < s x}) * (γ + (1 - γ) * P.real {x | s y ≤ s x})) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := rank_facts (γ := γ) hs P y
  have hh : 0 ≤ 1 - γ := by linarith
  have e : tunedLaw (geoMass γ) s P {y} =
      selDensity (geoMass γ) (ENNReal.ofReal (P.real {x | s x < s y})) (ENNReal.ofReal (P.real {x | s x ≤ s y})) * P {y} := by
    rw [tunedLaw_eq hs, withDensity_apply _ (measurableSet_singleton y), ofReal_measureReal, ofReal_measureReal]
    exact lintegral_singleton _ y
  rw [measureReal_def, e, selDensity_geo h0 h1 a1 (a2.trans a3) (a1.trans a2) a3, a4, a5, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  ring

/-- The exact parameter for the geometric law is `n ε₀ + 2 log R_n`. -/
theorem tunedEps_geometric (γ ε₀ : ℝ) (n : ℕ) :
    tunedEps γ 1 n ε₀ = n * ε₀ + 2 * Real.log (rankFactor γ (Real.exp ε₀) n) := by
  rw [tunedEps, one_add_one_eq_two]

section Patient

variable {ι U : Type*} {G : Grouping ι U} {n : ℕ} {γ ε₀ : ℝ}

/-- **Upper bound at the patient level, geometric law.** Each patient has at most `n` records, one run is `ε₀`-DP for one record,
and `K` is geometric. Then the released output is `T_n`-DP for one patient. -/
theorem geometric_patient_dp {α : ι → Type*} (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε₀) (hn : 1 ≤ n)
    (hG : ∀ u, (G.records u).encard ≤ n) {r : RecRel α} (hr : r.IsRefl) (hrs : r.IsSymm) {M : (∀ i, α i) → Measure Ω}
    (hpr : ∀ D, IsProbabilityMeasure (M D)) (hM : DP ((Grouping.record ι).Adj r) (Curve.pureDP ε₀) M) {s : Ω → ℝ}
    (hs : Measurable s) :
    DP (G.Adj r) (Curve.pureDP (tunedEps γ 1 n ε₀)) fun D => tunedLaw (geoMass γ) s (M D) := by
  rw [← tnbMass_one h0 h1]
  exact tuned_patient_dp h0 h1 (by norm_num) hε hn hG hr hrs hpr hM hs

/-- **Attainment as the exact parameter of one mechanism, geometric law**, for `ε₀ > 0`. -/
theorem geometric_noisyCount_iff {u : U} (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 < ε₀) (hn : 1 ≤ n)
    (hG : ∀ v, (G.records v).encard ≤ n) (hu : (G.records u).encard = n) :
    ∃ j < n, rankFactor γ (Real.exp ε₀) n =
        (γ + (1 - γ) * breakHigh (Real.exp ε₀) n j) / (γ + (1 - γ) * breakLow (Real.exp ε₀) j) ∧
      ∀ ε : ℝ, DP (G.Adj RecRel.replace) (Curve.pureDP ε)
        (fun D => tunedLaw (geoMass γ) (rankScore j) (noisyCount ε₀ G u D)) ↔ tunedEps γ 1 n ε₀ ≤ ε := by
  rw [← tnbMass_one h0 h1]
  exact noisyCount_tuned_iff h0 h1 (by norm_num) hε hn hG hu

/-- **The exact parameter, geometric law.** Let `ε₀ > 0`, and let the records be Boolean with the replacement relation. `T_n` is the
least patient-level parameter that holds for all record-level `ε₀`-DP mechanisms, all output spaces (in `Type`) and all measurable
scores. -/
theorem geometric_isLeast {u : U} (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 < ε₀) (hn : 1 ≤ n)
    (hG : ∀ v, (G.records v).encard ≤ n) (hu : (G.records u).encard = n) :
    IsLeast {ε : ℝ | ∀ (Ω : Type) [MeasurableSpace Ω] (M : (ι → Bool) → Measure Ω) (s : Ω → ℝ),
      (∀ D, IsProbabilityMeasure (M D)) → Measurable s →
      DP ((Grouping.record ι).Adj RecRel.replace) (Curve.pureDP ε₀) M →
      DP (G.Adj RecRel.replace) (Curve.pureDP ε) fun D => tunedLaw (geoMass γ) s (M D)} (tunedEps γ 1 n ε₀) := by
  rw [← tnbMass_one h0 h1]
  exact isLeast_tunedEps h0 h1 (by norm_num) hε hn hG hu

end Patient

/-- `R_2 = 2` for `γ = 1/4` and `e^ε₀ = 2`. -/
theorem rankFactor_example : rankFactor (1 / 4) 2 2 = 2 := by
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · fin_cases j <;> norm_num [breakHigh, breakLow]
  · have := break_le_rankFactor (γ := 1 / 4) (A := 2) (n := 2) (j := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [breakHigh, breakLow] at this
    linarith

/-- **The rational example** `γ = 1/4`, `e^ε₀ = 2`, `n = 2`, geometric law. The exact factor is `16`, group-then-tune gives
`289/16`, and tune-then-group gives `81/4`. -/
theorem example_values :
    tunedEps (1 / 4) 1 2 (Real.log 2) = Real.log 16 ∧ tuneStep (1 / 4) 1 (2 * Real.log 2) = Real.log (289 / 16) ∧
      2 * tuneStep (1 / 4) 1 (Real.log 2) = Real.log (81 / 4) := by
  have e : 2 * Real.log 2 = Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [tunedEps, Real.exp_log two_pos, rankFactor_example, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast; ring
  · rw [tuneStep, e, Real.exp_log (by norm_num), show (289 / 16 : ℝ) = 4 * ((4 + 1 / 4) / (1 + 1 / 4 * 4)) ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  · rw [tuneStep, Real.exp_log two_pos, show (81 / 4 : ℝ) = (2 * ((2 + 1 / 4) / (1 + 1 / 4 * 2)) ^ 2) ^ 2 by norm_num,
      Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring

/-- **The upper bound of the rational example.** Three laws of one run, with a factor of at most `2` for each step, and the
geometric law with `γ = 1/4`. The released output has a factor of at most `16`, and no event of positive probability has this
factor. -/
theorem example_bound {P : ℕ → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i < 2, ∀ S, MeasurableSet S → P i S ≤ 2 * P (i + 1) S ∧ P (i + 1) S ≤ 2 * P i S) {s : Ω → ℝ} (hs : Measurable s)
    {E : Set Ω} (hE : MeasurableSet E) :
    tunedLaw (geoMass (1 / 4)) s (P 0) E ≤ 16 * tunedLaw (geoMass (1 / 4)) s (P 2) E ∧
      (tunedLaw (geoMass (1 / 4)) s (P 0) E ≠ 0 →
        tunedLaw (geoMass (1 / 4)) s (P 0) E < 16 * tunedLaw (geoMass (1 / 4)) s (P 2) E) := by
  have h2 : ENNReal.ofReal (Real.exp (Real.log 2)) = 2 := by rw [Real.exp_log two_pos]; simp
  have hc : ∀ i < 2, SymIndist (Curve.pureDP (Real.log 2)) (P i) (P (i + 1)) := fun i hi =>
    ⟨indist_pureDP_iff.2 fun S hS => by rw [h2]; exact (hP i hi S hS).2,
      indist_pureDP_iff.2 fun S hS => by rw [h2]; exact (hP i hi S hS).1⟩
  have h16 : ENNReal.ofReal (Real.exp (tunedEps (1 / 4) 1 2 (Real.log 2))) = 16 := by
    rw [example_values.1, Real.exp_log (by norm_num)]; simp
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ub := indist_pureDP_iff.1 (tuned_symIndist (γ := 1 / 4) (η := 1) (by norm_num) (by norm_num) (by norm_num) hlog.le
    one_le_two hc hs).2 E hE
  have lt := tuned_event_lt (γ := 1 / 4) (η := 1) (by norm_num) (by norm_num) (by norm_num) hlog one_le_two hc hs hE
  rw [h16, tnbMass_one (by norm_num) (by norm_num)] at ub lt
  exact ⟨ub, lt⟩

/-- The law on three outcomes with the masses `p` (highest score), `q` (middle score) and `1 - p - q` (lowest score). -/
noncomputable def triLaw (p q : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal p • Measure.dirac 2 + ENNReal.ofReal q • Measure.dirac 1 + ENNReal.ofReal (1 - p - q) • Measure.dirac 0

private theorem triLaw_apply (p q : ℝ) (S : Set (Fin 3)) : triLaw p q S = ENNReal.ofReal p * S.indicator 1 2 +
    ENNReal.ofReal q * S.indicator 1 1 + ENNReal.ofReal (1 - p - q) * S.indicator 1 0 := by
  simp [triLaw]

private theorem triLaw_prob {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q ≤ 1) : IsProbabilityMeasure (triLaw p q) := by
  refine ⟨?_⟩
  rw [triLaw_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp hq, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  simp

private theorem triLaw_indist {p q p' q' : ℝ} (hp : p' ≤ 2 * p) (hq : q' ≤ 2 * q) (h : 1 - p' - q' ≤ 2 * (1 - p - q)) :
    Indist (Curve.pureDP (Real.log 2)) (triLaw p q) (triLaw p' q') := by
  have key {a a' : ℝ} (h : a' ≤ 2 * a) : ENNReal.ofReal a' ≤ 2 * ENNReal.ofReal a :=
    (ENNReal.ofReal_le_ofReal h).trans (by rw [ENNReal.ofReal_mul two_pos.le]; simp)
  refine indist_pureDP_of_singleton fun x => ?_
  rw [Real.exp_log two_pos, triLaw_apply, triLaw_apply]
  fin_cases x
  · simpa [indicator] using key h
  · simpa [indicator] using key hq
  · simpa [indicator] using key hp

private theorem triLaw_middle {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q ≤ 1) :
    (tunedLaw (geoMass (1 / 4)) (fun x : Fin 3 => (x : ℝ)) (triLaw p q)).real {1} =
      4 * q / ((1 + 3 * p) * (1 + 3 * (p + q))) := by
  have := triLaw_prob hp hq h
  rw [geometric_singleton (by norm_num) (by norm_num) (measurable_of_countable _)]
  have e1 : (triLaw p q).real {1} = q := by
    rw [measureReal_def, triLaw_apply]; simp [indicator, hq]
  have e2 : (triLaw p q).real {x : Fin 3 | (((1 : Fin 3) : ℕ) : ℝ) < ((x : ℕ) : ℝ)} = p := by
    rw [measureReal_def, triLaw_apply]; simp [indicator, hp]
  have e3 : (triLaw p q).real {x : Fin 3 | (((1 : Fin 3) : ℕ) : ℝ) ≤ ((x : ℕ) : ℝ)} = p + q := by
    rw [measureReal_def, triLaw_apply]
    simp [indicator, ← ENNReal.ofReal_add hp hq, add_nonneg hp hq]
  rw [e1, e2, e3]
  have : 1 + 3 * p ≠ 0 := by positivity
  have : 1 + 3 * (p + q) ≠ 0 := by positivity
  field_simp
  ring

/-- **The witness of the rational example.** The three laws satisfy the condition for each step. The middle output has the ratio
`16 (1 + b/4) / (1 + 2 b)`, which converges to `16` for `b → 0`. -/
theorem example_witness {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 3) :
    SymIndist (Curve.pureDP (Real.log 2)) (triLaw (1 / 6) b) (triLaw (1 / 3) (b / 2)) ∧
      SymIndist (Curve.pureDP (Real.log 2)) (triLaw (1 / 3) (b / 2)) (triLaw (2 / 3) (b / 4)) ∧
      (tunedLaw (geoMass (1 / 4)) (fun x : Fin 3 => (x : ℝ)) (triLaw (1 / 6) b)).real {1} =
        16 * ((1 + b / 4) / (1 + 2 * b)) *
          (tunedLaw (geoMass (1 / 4)) (fun x : Fin 3 => (x : ℝ)) (triLaw (2 / 3) (b / 4))).real {1} := by
  refine ⟨⟨triLaw_indist ?_ ?_ ?_, triLaw_indist ?_ ?_ ?_⟩, ⟨triLaw_indist ?_ ?_ ?_, triLaw_indist ?_ ?_ ?_⟩, ?_⟩
  all_goals try linarith
  rw [triLaw_middle (by norm_num) hb.le (by linarith), triLaw_middle (by norm_num) (by linarith) (by linarith)]
  have h1 : 1 + 2 * b ≠ 0 := by positivity
  have h2 : 1 + 3 * (1 / 6 + b) ≠ 0 := by positivity
  have h3 : 1 + 3 * (2 / 3 + b / 4) ≠ 0 := by positivity
  field_simp
  ring

end Geometric

/-! ### Uniform tie-breaking -/

section Ties

open scoped Classical in
/-- The probability that uniform tie-breaking takes the run `i`: one divided by the number of the best runs if `i` is a best run,
and `0` otherwise. -/
noncomputable def tieWeight (s : Ω → ℝ) {k : ℕ} (ω : Fin (k + 1) → Ω) (i : Fin (k + 1)) : ℝ≥0∞ :=
  if ∀ j, s (ω j) ≤ s (ω i) then ((Finset.univ.filter fun i => ∀ j, s (ω j) ≤ s (ω i)).card : ℝ≥0∞)⁻¹ else 0

/-- The law of the released output if one of the best runs is taken uniformly at random. -/
noncomputable def uniformTieLaw (w : ℕ → ℝ) (s : Ω → ℝ) (P : Measure Ω) : Measure Ω :=
  Measure.sum fun k => ENNReal.ofReal (w k) • ∑ i : Fin (k + 1),
    ((Measure.pi fun _ : Fin (k + 1) => P).withDensity fun ω => tieWeight s ω i).map fun ω => ω i

omit [MeasurableSpace Ω] in
private theorem winner_max (s : Ω → ℝ) {k : ℕ} (ω : Fin (k + 1) → Ω) (j : Fin (k + 1)) : s (ω j) ≤ s (ω (winner s ω)) := by
  obtain ⟨h1, h2⟩ := (winner_eq_iff s ω _).1 rfl
  rcases lt_trichotomy j (winner s ω) with h | h | h
  exacts [(h1 j h).le, h ▸ le_rfl, h2 j h]

omit [MeasurableSpace Ω] in
private theorem winner_congr {s : Ω → ℝ} {k : ℕ} {ω ω' : Fin (k + 1) → Ω} (h : ∀ i, s (ω i) = s (ω' i)) :
    winner s ω = winner s ω' := by
  rw [winner_eq_iff]
  simp only [h]
  exact (winner_eq_iff s ω' _).1 rfl

omit [MeasurableSpace Ω] in
open scoped Classical in
/-- Over all orders of the runs, each best run wins equally often. -/
private theorem sum_perm (s : Ω → ℝ) {k : ℕ} (ω : Fin (k + 1) → Ω) (f : Ω → ℝ≥0∞) :
    ∑ σ : Equiv.Perm (Fin (k + 1)), f (ω (σ (winner s (ω ∘ σ)))) =
      (k + 1).factorial * ∑ i, f (ω i) * tieWeight s ω i := by
  set c : Fin (k + 1) → ℕ := fun i => (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 1)) => σ (winner s (ω ∘ σ)) = i).card with hc
  set B := Finset.univ.filter fun i => ∀ j, s (ω j) ≤ s (ω i) with hB
  have hbest (σ : Equiv.Perm (Fin (k + 1))) (j : Fin (k + 1)) : s (ω j) ≤ s (ω (σ (winner s (ω ∘ σ)))) := by
    have := winner_max s (ω ∘ σ) (σ.symm j)
    simpa using this
  have hc0 (i : Fin (k + 1)) (hi : i ∉ B) : c i = 0 := by
    rw [hc]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun σ _ h => hi ?_)
    rw [hB, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun j => h ▸ hbest σ j⟩
  have hceq (i i' : Fin (k + 1)) (hi : i ∈ B) (hi' : i' ∈ B) : c i ≤ c i' := by
    rw [hB, Finset.mem_filter] at hi hi'
    refine Finset.card_le_card_of_injOn (fun σ => Equiv.swap i i' * σ) (fun σ hσ => ?_) fun a _ b _ h => mul_left_cancel h
    have hσ' : σ (winner s (ω ∘ σ)) = i := by simpa using hσ
    have hw : winner s (ω ∘ (Equiv.swap i i' * σ : Equiv.Perm (Fin (k + 1)))) = winner s (ω ∘ σ) := by
      refine winner_congr fun x => ?_
      have hii : s (ω i) = s (ω i') := le_antisymm (hi'.2 i) (hi.2 i')
      simp only [Function.comp_apply, Equiv.Perm.mul_apply]
      by_cases h1 : σ x = i
      · rw [h1, Equiv.swap_apply_left, hii]
      · by_cases h2 : σ x = i'
        · rw [h2, Equiv.swap_apply_right, hii]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    rw [hw, Equiv.Perm.mul_apply, hσ', Equiv.swap_apply_left]
  have hsum : ∑ i, c i = (k + 1).factorial := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin (k + 1)) => σ (winner s (ω ∘ σ)))
      (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
    exact this.symm
  have hcB (i : Fin (k + 1)) (hi : i ∈ B) : (c i : ℝ≥0∞) = (k + 1).factorial * (B.card : ℝ≥0∞)⁻¹ := by
    have h1 : B.card * c i = (k + 1).factorial := by
      rw [← hsum, ← Finset.sum_subset (Finset.subset_univ B) fun j _ hj => hc0 j hj, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun j hj => le_antisymm (hceq i j hi hj) (hceq j i hj hi)
    have h2 : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨i, hi⟩).ne'
    rw [← h1, Nat.cast_mul, mul_comm (B.card : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel h2 (ENNReal.natCast_ne_top _), mul_one]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun σ : Equiv.Perm (Fin (k + 1)) => σ (winner s (ω ∘ σ))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2], Finset.sum_const, nsmul_eq_mul]
  change (c i : ℝ≥0∞) * f (ω i) = _
  by_cases hi : i ∈ B
  · rw [hcB i hi, tieWeight, ite_eq_left (Finset.mem_filter.1 hi).2]
    ring
  · rw [hc0 i hi, tieWeight, ite_eq_right fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]
    simp

private theorem measurePreserving_perm (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    MeasurePreserving (fun ω : Fin (k + 1) → Ω => ω ∘ σ) (Measure.pi fun _ => P) (Measure.pi fun _ => P) := by
  have hm : Measurable fun ω : Fin (k + 1) → Ω => ω ∘ σ := measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  refine ⟨hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have : (fun ω : Fin (k + 1) → Ω => ω ∘ σ) ⁻¹' univ.pi S = univ.pi fun i => S (σ.symm i) := by
    ext ω
    simp only [mem_preimage, mem_pi, mem_univ, true_imp_iff, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => by simpa using h (σ i)⟩
  rw [this, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm fun i => P (S i)

private theorem measurable_tieWeight {s : Ω → ℝ} (hs : Measurable s) {k : ℕ} (i : Fin (k + 1)) :
    Measurable fun ω : Fin (k + 1) → Ω => tieWeight s ω i := by
  classical
  have h (i : Fin (k + 1)) : MeasurableSet {ω : Fin (k + 1) → Ω | ∀ j, s (ω j) ≤ s (ω i)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hs.comp (measurable_pi_apply j)) (hs.comp (measurable_pi_apply i))
  refine Measurable.ite (h i) (Measurable.inv ?_) measurable_const
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (h i) measurable_const measurable_const

/-- **The tie rule does not change the law of the released output.** The two rules are the smallest index and a uniform choice among
the best runs. The law of the index can be different. -/
theorem uniformTieLaw_eq {s : Ω → ℝ} (hs : Measurable s) (w : ℕ → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    uniformTieLaw w s P = tunedLaw w s P := by
  rw [uniformTieLaw, tunedLaw]
  congr 1
  funext k
  congr 1
  ext E hE
  have hf : Measurable (E.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hE
  have hfac : ((k + 1).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
  have hL : (∑ i : Fin (k + 1), ((Measure.pi fun _ : Fin (k + 1) => P).withDensity fun ω => tieWeight s ω i).map
      fun ω => ω i) E = ∫⁻ ω, ∑ i, E.indicator 1 (ω i) * tieWeight s ω i ∂(Measure.pi fun _ : Fin (k + 1) => P) := by
    have hmi (i : Fin (k + 1)) : Measurable fun ω : Fin (k + 1) → Ω => E.indicator 1 (ω i) * tieWeight s ω i :=
      (hf.comp (measurable_pi_apply i)).mul (measurable_tieWeight hs i)
    rw [lintegral_finsetSum _ fun i _ => hmi i, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hEi := measurable_pi_apply (X := fun _ : Fin (k + 1) => Ω) i hE
    rw [Measure.map_apply (measurable_pi_apply i) hE, withDensity_apply _ hEi, ← lintegral_indicator hEi]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω i ∈ E <;> simp [indicator, h]
  have hR (σ : Equiv.Perm (Fin (k + 1))) : ((Measure.pi fun _ : Fin (k + 1) => P).map fun ω => ω (winner s ω)) E =
      ∫⁻ ω, E.indicator 1 (ω (σ (winner s (ω ∘ σ)))) ∂(Measure.pi fun _ : Fin (k + 1) => P) := by
    rw [← lintegral_indicator_one hE, lintegral_map hf (measurable_winner hs)]
    exact ((measurePreserving_perm P σ).lintegral_comp (hf.comp (measurable_winner hs))).symm
  have h : ((k + 1).factorial : ℝ≥0∞) * ((Measure.pi fun _ : Fin (k + 1) => P).map fun ω => ω (winner s ω)) E =
      (k + 1).factorial * ∫⁻ ω, ∑ i, E.indicator 1 (ω i) * tieWeight s ω i ∂(Measure.pi fun _ : Fin (k + 1) => P) := by
    calc _ = ∑ _σ : Equiv.Perm (Fin (k + 1)), ((Measure.pi fun _ : Fin (k + 1) => P).map fun ω => ω (winner s ω)) E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin (k + 1)),
            ∫⁻ ω, E.indicator 1 (ω (σ (winner s (ω ∘ σ)))) ∂(Measure.pi fun _ : Fin (k + 1) => P) :=
          Finset.sum_congr rfl fun σ _ => hR σ
      _ = ∫⁻ ω, ∑ σ : Equiv.Perm (Fin (k + 1)),
            E.indicator 1 (ω (σ (winner s (ω ∘ σ)))) ∂(Measure.pi fun _ : Fin (k + 1) => P) := by
          rw [lintegral_finsetSum _ fun σ _ => ?_]
          exact (hf.comp (measurable_winner hs)).comp (measurePreserving_perm P σ).measurable
      _ = _ := by
          simp only [sum_perm]
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  rw [hL]
  exact ((ENNReal.mul_right_inj hfac (ENNReal.natCast_ne_top _)).1 h).symm

end Ties

/-! ### The boundary `ε₀ = 0` -/

/-- **The boundary `ε₀ = 0`.** The number `T_n` and the two simple calculations `T(n ε₀)` and `n T(ε₀)` are all `0`. So the
strict comparisons `T_n < T(n ε₀) < n T(ε₀)` need the condition `ε₀ > 0`. -/
theorem tuned_zero_budget {γ : ℝ} (h0 : 0 < γ) (η : ℝ) (n : ℕ) :
    tunedEps γ η n 0 = 0 ∧ tuneStep γ η (n * 0) = 0 ∧ n * tuneStep γ η 0 = 0 := by
  have hstep : tuneStep γ η 0 = 0 := by
    rw [tuneStep, Real.exp_zero, mul_one, div_self (by positivity), Real.log_one, mul_zero, add_zero]
  refine ⟨?_, by rw [mul_zero, hstep], by rw [hstep, mul_zero]⟩
  have hR : rankFactor γ 1 n = ⨆ _ : Fin n, (1 : ℝ) := by
    refine iSup_congr fun j => ?_
    have h : breakHigh 1 n j = breakLow 1 j := by norm_num [breakHigh, breakLow]
    have h' : γ + (1 - γ) * breakLow 1 j ≠ 0 := by
      have : γ + (1 - γ) * breakLow 1 j = (1 + γ) / 2 := by norm_num [breakLow]; ring
      rw [this]; positivity
    rw [h, div_self h']
  rw [tunedEps, Real.exp_zero, hR, mul_zero, zero_add]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have := Fin.pos_iff_nonempty.1 hn
    rw [ciSup_const, Real.log_one, mul_zero]

end PatientTuning
end DPLean
