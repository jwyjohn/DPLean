import DPLean.Correlated.ErrorFeedbackRelease
import DPLean.OneDirection.DPSGD
import DPLean.Sampling.TwoLevelMultiStep

/-!
# Sampling rates that a program computes from the data set

**Read this first.** The usual account of DP-SGD with Poisson sampling takes the sampling rate `q` as a public number. A program can
compute `q` from the data set. This file studies two such rules: the loader rule `q = 1 / ⌈N / B⌉` (one over the length of a data loader,
a rule that public code uses) and the ratio rule `q = B / N`. `N` is the number of records of the data set and `B` is the nominal batch
size. Neighbours differ by one record (add or remove). Then `N` changes by one, and the rates of ALL records can change.

* For the loader rule, the usual account does not cover the change at a jump of `⌈N / B⌉`. Take any function of (rate, noise, number of
  steps, `ε`) with a value below 1 at a rate `1/m`, for `m ≥ 1` and at least one step. For some batch size `B` and some pair of neighbours
  the divergence is larger than this value (`no_valid_account`).
* The usual account stays valid if the rate is a public number (`ruleRun_public`), and the number of steps, the noise `σ > 0` and each
  divisor are also public.

The file makes no statement about a named program or about published experiments.

## The setting

* One data set is a finite set `D` of records. Each step samples each record of `D` independently, adds the contributions of the sampled
  records and adds `N(0, σ² I)`. The observer sees all `T` noisy sums.
* Public, and equal in both runs: the number of steps `T`, the noise `σ`, and each divisor. (A public divisor is post-processing, so the
  file has no divisor.) The rule that maps the released sums and one record to a contribution is also the same in both runs.
* `ruleRun ρ` is the run whose rate is `ρ N`, a function of the number of records. `loaderRate B` is the loader rule.
* `rateRun r` is the more general run in which the record `u` has the rate `r t u` in step `t`. The rates are fixed before the run.

| Modelling choice | Here | Not modelled |
|---|---|---|
| Neighbours | one record is added or removed | groups of records of one patient |
| Number of steps `T` | public | a fixed number of epochs: then `T` changes with the length of the loader |
| Divisor | public | a divisor such as the expected batch size, computed from `N` |
| Noise `σ` | public | noise that a program computes from the rate |
| Observer | all `T` noisy sums | an observer who sees only the last model |
| Rounding in the rule | `⌈N / B⌉`, `N` is a multiple of `B` before the record is added | `⌊N / B⌋`, which jumps at another `N` |

The usual account applies if four quantities are public (fixed independently of the data set): rate, divisor, number of steps, noise; and if a
contribution depends only on its own record and on the released sums. These conditions are sufficient. The file does not show that each
private algorithm needs them.

## The results

The loader rule. `D'` has `m B + 1` records, `m, B ≥ 1`, and `D = D' \ {x}`. The rate is `1/m` for `D` and `1/(m+1)` for `D'`. The record `x`
has the contribution `0`, and each other record has the same contribution `e` with norm 1. The dimension is any number at least 1.

* `loader_jump_ge` (each `T`, each real `ε`, each `σ ≥ 0`): in both directions the hockey-stick divergence of the two runs is at least
  `1 - (1 + e^ε) / (1 + T B² / (4 (m+1)² (B + σ²)))` (`jumpBound`). If `T B² ≤ 4 e^ε (m+1)² (B + σ²)`, this number is
  at most 0 and says nothing.
* `exists_batch_forall_gt` (each `T ≥ 1`, so also one step): for fixed `m`, `σ`, `T`, `ε` and each `d < 1`, the divergence of `D` against `D'` is larger
  than `d`
  for all sufficiently large `B`.
* `no_valid_account` (each `m ≥ 1`, `T ≥ 1`, `σ ≥ 0`, dimension at least 1): let `acc` be any function of (rate, `σ`, `T`, `ε`) with
  `acc (1/m) σ T ε < 1`. Then some batch size and some pair of neighbours with contributions of norm at most 1 have a larger divergence
  than the value of `acc`.
* `loader_example`: rate `1/100`, `B = 10000`, `10⁶ + 1` records against `10⁶` records, `σ = 1`, `T = 1000`, `ε = 3`. The divergence is at
  least `0.91` in both directions. The usual account gives at most `0.015` (`removeCurve_example`).
* `loader_fullBatch_example`: `m = 1`, `B = 1000`, one step, `σ = 1`, `ε = 1`. The rate is `1` for `1000` records and `1/2` for `1001` records.
  The divergence is at least `0.94` in both directions.
* `removeCurve_le_order_two`: the usual account at order 2, for one public rate, `σ > 0`, the norm bound 1 and `T` steps.

A valid account when the rates of the others change. The record `x` has the rate `r' x` and a contribution of norm at most `C`; the other
records have the rates `r'` with `x` and `r` without `x`. There is no bound for the contributions of the others. `σ > 0`, any finite
dimension.

* `dominates_rateStep_remove`, `dominates_rateStep_add` (one step): the pair of the step is dominated, in both directions, by the pair
  `∏ Bern(r' u) × ((1 - r' x) N(0, σ²) + r' x N(C, σ²))` and `∏ Bern(r u) × N(0, σ²)`. The products are over the other records of `D`.
* `dominates_rateRun` (`T` adaptive steps) and `dominates_ruleRun` (a rate that is a function of `N`): the same with the `T`-fold products.
* `patternMoment_eq`: the order-2 moment of the sampling pattern is `∏ (1 + (q' - q)² / (q (1 - q)))`, for `0 < q < 1` and `0 ≤ q' ≤ 1`. This is
  the moment of the law with the rates `q'` against the law with the rates `q`. The other order has `q' (1 - q')` in the denominator and
  needs `0 < q' < 1`. If the first law has mass where the second law has none, the true order-2 moment is infinite.
* `ratio_rule_term`, `ratio_rule_epochs`, `patternMoment_ratio_rule`: for the ratio rule with `N` other records, `0 < B < N`, the size of this
  term is `B N / ((N+1)² (N - B))` for one step, and `E N / ((N+1)² (1 - q))` for `T` steps, with `E = T q` epochs.
  The order-2 moment of the pattern (larger data set against smaller) of `N` other records in `T` steps is exactly
  `(1 + B / ((N+1)² (N - B)))^(T N)`. It is at most the exponential of the `T`-step size. So the size is an upper bound for the order-2
  Rényi divergence of the pattern.
  These three statements are about the sampling pattern alone. The file has no closed `(ε, δ)` bound for the ratio rule; the valid account is
  the pair of `dominates_ruleRun`, which also contains the noisy value of `x`.

The repair.

* `dominates_rateStep_public`, `dominates_rateRun_public`: if the other records have equal rates in both runs, the pattern drops out. The
  usual pair (sampled Gaussian against Gaussian) dominates in both directions, for one step and for `T` adaptive steps.
* `ruleRun_public`: with a public rate `q` and `ε ≥ 0`, both directions are at most the usual curve `removeCurve`.

## The proof

The lower bound. Let `S` be the sum over the steps of the coordinate along `e`. The means of `S` are `T B` and `T B m / (m + 1)`, so they differ by
`T B / (m + 1)`. Both variances are at most `T (B + σ²)`. The event is "`S` is above the middle of the two means". The Cantelli inequality
bounds both error probabilities. The bound uses these conditions: the contributions of the others point in one direction, and the noise of
the steps and all bits are independent.

The upper bound. Give the sampling pattern of the others to the observer. For a known pattern and a known history the sum of the others is a
known vector, equal in both runs. So the step is an image of (pattern, noisy value of `x`), and an image does not increase the divergence.
The conditions are: the rates are fixed before the run, and a contribution depends only on the released sums and on its own record. The proof
does not cover a contribution that depends on `N`, on the batch (batch normalisation) or on a state that is not released.

## Practical relevance

* The same rule covers a program that branches on a number computed from the size of the data set. An example is a noise multiplier that an
  accountant computes from the size and that the program compares with a fixed threshold to choose a clipping rule. At two neighbouring
  sizes on opposite sides of the threshold, the two branches add noise of different scales, and the final output alone can separate
  them (hand argument of 29 December 2026, not in Lean). Fix the size publicly, or use replacement of one record.
* **Rule for the usual account: do not compute the rate from the cohort. Use a public rate.** If this cannot be avoided, the ratio rule changes the rates much less
  than the loader rule at a jump, if `B` is large and `B / N` is not near 1. It still needs its own account (`dominates_ruleRun`): the usual
  account does not cover it. (For `B = 1` the two rules are equal. Numerical, not in Lean: for `N = B = 200`, `T = 100`, `σ = 40` the usual
  account gives `ε ≈ 0.93` at `δ = 10⁻⁵`. If the `N` others have the contribution `+1` and `x` has the contribution `-1`, the ratio rule needs
  `ε > 1.98`.)
* The example needs a data set size at a jump of `⌈N / B⌉`, and contributions that point in one direction. Other contributions can give other
  privacy losses.
* Numerical, not in Lean: loader rule with `N = 50000`, `B = 500`, `T = 100`, `σ = 1`, at `ε = 0.718`, `D'` against `D`. Each contribution of
  the others has the component `0.003` along one direction. Look only at two coordinates: this direction and an orthogonal direction for `x`.
  With a Gaussian approximation for the others, `δ` is about `5.3 · 10⁻⁵` if `x` has an orthogonal contribution of norm 1, and
  about `2.5 · 10⁻⁸` if `x` has the contribution `0`. The other coordinates can leak more. Example: dimension 1001, all others have norm 1, and
  for each of 1000 further orthogonal directions, 25 records have the rest of their contribution along it and 25 records against it. Then
  `δ > 0.028`, also if `x` has the contribution `0`.
* Numerical, not in Lean: `N = 50000`, `B = 500`, `σ = 1`, 100 steps. The usual account gives `ε ≈ 0.71804` at `δ = 10⁻⁵`. The example of
  `loader_jump_ge` has `δ > 0.63` at `ε = 0.718` in both directions. This value uses the exact law of the count. `jumpBound` alone is
  negative here.
* Numerical (rounded), not in Lean: ratio rule at `δ = 10⁻⁵`. For `N = 500`, `B = 30`, `T = 420`, `σ = 4.717` the pair of `dominates_ruleRun` gives
  `ε = 1.35` (the larger of the two directions), and the usual account gives `1.00`. For `N = 20000`, `B = 500`, `T = 2000`, `σ = 1.5` the two values are `3.69` and `3.68`.

## Earlier work

PARTLY KNOWN. arXiv 2602.17454v1 (Section 4.3.7, Figure 8) shows a program with the loader rule. The caption says that this rate comes from the
size of the data set, which is private under add/remove. The text of the section treats the expected batch size (a divisor). It gives no size
of the effect and does not name the jump. arXiv 2405.20769v2 (Section 9) says in one remark that a rate computed from the batch size uses the
private size of the data set, and proposes a private estimate of the size; it gives no number for the effect. arXiv 2007.12674v2 (Sections 4.1
and 4.3) shows for another sampling design (a sample of fixed size) that a sample size computed from the private population size can increase
the privacy loss; one example rounds the sizes 14 and 15 to the sample sizes 1 and 2. arXiv 2605.15648v1 and public issue reports treat the DIVISOR for a fixed rate; `DPLean.Sampling.RealizedDivisor`
also treats a divisor. We did not find the lower bound at the jump of the loader rule, the statement `no_valid_account`, or the size for the
ratio rule. The domination and the order-2 identity FOLLOW EASILY from known results (dominating pairs of Zhu, Dong and
Wang; joint release of the pattern). The rule `1 / len(data_loader)` was read in public code on 25 December 2026; the code was not run.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean.PrivateRate

/-! ### Two laws with separated means -/

/-- **Two laws with separated means.** If the means of `X` differ by `2 h` and both variances are at most `v`, then the event
"`X` is above the middle" gives a lower bound for the divergence (Cantelli). -/
theorem hockeyStick_ge_of_means {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX : Measurable X)
    (hP : MemLp X 2 P) (hQ : MemLp X 2 Q) {h v : ℝ} (hh : 0 < h) (hv : 0 < v)
    (hm : ∫ ω, X ω ∂P = ∫ ω, X ω ∂Q + 2 * h) (hvP : Var[X; P] ≤ v) (hvQ : Var[X; Q] ≤ v) (ε : ℝ) :
    ENNReal.ofReal (1 - (1 + Real.exp ε) / (1 + h ^ 2 / v)) ≤ hockeyStick ε P Q := by
  have mono : ∀ u : ℝ, 0 ≤ u → u ≤ v → u / (u + h ^ 2) ≤ 1 / (1 + h ^ 2 / v) := by
    intro u hu huv
    have e : 1 / (1 + h ^ 2 / v) = v / (v + h ^ 2) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right huv (sq_nonneg h)]
  set c := ∫ ω, X ω ∂P - h with hc
  have hA : MeasurableSet {ω | c < X ω} := measurableSet_lt measurable_const hX
  have h1 : P.real {ω | c < X ω}ᶜ ≤ 1 / (1 + h ^ 2 / v) := by
    have e : {ω | c < X ω}ᶜ = {ω | X ω ≤ ∫ ω, X ω ∂P - h} := by ext ω; simp [hc]
    rw [e]
    exact (ErrorFeedback.cantelli_lower hP hh).trans (mono _ (variance_nonneg _ _) hvP)
  have h2 : Q.real {ω | c < X ω} ≤ 1 / (1 + h ^ 2 / v) := by
    have hs : {ω | c < X ω} ⊆ {ω | (-X) ω ≤ ∫ ω, (-X) ω ∂Q - h} := by
      intro ω hω
      have hω : c < X ω := hω
      change -X ω ≤ ∫ ω, -X ω ∂Q - h
      rw [integral_neg]
      linarith
    refine (measureReal_mono hs).trans ((ErrorFeedback.cantelli_lower hQ.neg hh).trans ?_)
    rw [variance_neg]
    exact mono _ (variance_nonneg _ _) hvQ
  rw [probReal_compl_eq_one_sub hA] at h1
  refine le_trans ?_ (le_iSup₂ (f := fun (S : Set Ω) (_ : MeasurableSet S) =>
    P S - ENNReal.ofReal (Real.exp ε) * Q S) _ hA)
  rw [← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := Q),
    ← ENNReal.ofReal_mul (Real.exp_pos ε).le, ← ENNReal.ofReal_sub _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le
  have e : (1 + Real.exp ε) / (1 + h ^ 2 / v)
      = 1 / (1 + h ^ 2 / v) + Real.exp ε * (1 / (1 + h ^ 2 / v)) := by ring
  rw [e]
  linarith

/-! ### Mean and variance of one bit, one step and `T` steps -/

/-- The law of one sampling bit. -/
noncomputable def rateBit (q : ℝ≥0∞) : Measure Bool := mix q (Measure.dirac false) (Measure.dirac true)

theorem isProbabilityMeasure_rateBit {q : ℝ≥0∞} (hq : q ≤ 1) : IsProbabilityMeasure (rateBit q) :=
  mix_isProbabilityMeasure q hq _ _

/-- The mean of a function of one bit. -/
theorem integral_rateBit {q : ℝ≥0∞} (hq : q ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(rateBit q) = (1 - q.toReal) * f false + q.toReal * f true := by
  have := isProbabilityMeasure_rateBit hq
  rw [integral_fintype .of_finite]
  simp [rateBit, measureReal_def, mix_apply, ENNReal.toReal_sub_of_le hq]
  ring

private lemma memLp_bit {q : ℝ≥0∞} (hq : q ≤ 1) (f : Bool → ℝ) : MemLp f 2 (rateBit q) := by
  have := isProbabilityMeasure_rateBit hq
  exact .of_discrete

private lemma variance_bit_le {q : ℝ≥0∞} (hq : q ≤ 1) :
    Var[fun b : Bool => if b then (1 : ℝ) else 0; rateBit q] ≤ q.toReal := by
  have := isProbabilityMeasure_rateBit hq
  refine (variance_le_expectation_sq .of_discrete).trans_eq ?_
  simp [integral_rateBit hq]

/-- The count of sampled units of `A` plus noise: the scalar release of one step. -/
noncomputable def countStat {U : Type*} (A : Finset U) (p : (U → Bool) × ℝ) : ℝ :=
  (∑ u ∈ A, if p.1 u then (1 : ℝ) else 0) + p.2

section Step
variable {U : Type*} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
private lemma mask_sum_memLp {q : ℝ≥0∞} (hq : q ≤ 1) (A : Finset U) :
    MemLp (fun b : U → Bool => ∑ u ∈ A, if b u then (1 : ℝ) else 0) 2 (bernoulliMask U q) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  exact .of_discrete

omit [DecidableEq U] in
private lemma mask_sum_mean {q : ℝ≥0∞} (hq : q ≤ 1) (A : Finset U) :
    ∫ b : U → Bool, (∑ u ∈ A, if b u then (1 : ℝ) else 0) ∂(bernoulliMask U q)
      = A.card * q.toReal := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have := isProbabilityMeasure_rateBit hq
  rw [integral_finsetSum _ fun _ _ => .of_finite, ← nsmul_eq_mul]
  refine Finset.sum_eq_card_nsmul fun u _ => ?_
  have h := (measurePreserving_eval (fun _ : U => rateBit q) u).map_eq
  have h2 := integral_map (μ := bernoulliMask U q) (φ := Function.eval u)
    (f := fun b : Bool => if b then (1 : ℝ) else 0) Measurable.of_discrete.aemeasurable .of_discrete
  refine h2.symm.trans ?_
  have h' : (bernoulliMask U q).map (Function.eval u) = rateBit q := h
  rw [h', integral_rateBit hq]
  simp

private lemma mask_sum_var {q : ℝ≥0∞} (hq : q ≤ 1) (A : Finset U) :
    Var[fun b : U → Bool => ∑ u ∈ A, if b u then (1 : ℝ) else 0; bernoulliMask U q]
      ≤ A.card * q.toReal := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have := isProbabilityMeasure_rateBit hq
  have h := variance_sum_pi (μ := fun _ : U => rateBit q)
    (X := fun u b => if u ∈ A then (if b then (1 : ℝ) else 0) else 0) fun u => memLp_bit hq _
  have e : (fun b : U → Bool => ∑ u ∈ A, if b u then (1 : ℝ) else 0)
      = ∑ u, fun b : U → Bool => if u ∈ A then (if b u then (1 : ℝ) else 0) else 0 := by
    funext b
    simp [Finset.sum_apply, Finset.sum_ite_mem]
  rw [e]
  refine (h.le).trans ?_
  calc _ ≤ ∑ u, if u ∈ A then q.toReal else 0 := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : u ∈ A
        · simpa only [ite_eq_left hu] using variance_bit_le hq
        · simp only [ite_eq_right hu]
          exact (variance_zero (rateBit q)).le
    _ = _ := by simp

omit [DecidableEq U] in
/-- One step with the gradient `e` for each unit of `A` and `0` for the other units: the coordinate
along `e` is the count plus noise. -/
theorem sampledStep_map_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0)
    {e : E} (he : ‖e‖ = 1) {D A : Finset U} (hA : A ⊆ D) {g : U → E} (hg : ∀ u ∈ A, g u = e)
    (hg0 : ∀ u ∈ D, u ∉ A → g u = 0) :
    (sampledStep q σ D g).map (fun x => inner ℝ e x)
      = ((bernoulliMask U q).prod (gaussianReal 0 (σ ^ 2))).map (countStat A) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have hin : Measurable fun x : E => inner ℝ e x := by fun_prop
  have hsum : ∀ b : U → Bool, inner ℝ e (∑ u ∈ D with b u = true, g u)
      = ∑ u ∈ A, if b u then (1 : ℝ) else 0 := by
    intro b
    rw [Finset.sum_filter, ← Finset.sum_subset hA, inner_sum]
    · refine Finset.sum_congr rfl fun u hu => ?_
      split_ifs <;> simp [hg u hu, he]
    · intro u hu hu'
      simp [hg0 u hu hu']
  have hms : Measurable (countStat A) := by
    unfold countStat
    exact ((Measurable.of_discrete (f := fun b : U → Bool =>
      ∑ u ∈ A, if b u then (1 : ℝ) else 0)).comp measurable_fst).add measurable_snd
  ext S hS
  rw [Measure.map_apply hin hS, sampledStep,
    Measure.bind_apply (hin hS) Measurable.of_discrete.aemeasurable, Measure.map_apply hms hS,
    Measure.prod_apply (hms hS)]
  refine lintegral_congr fun b => ?_
  rw [Measure.map_apply (measurable_const_add _) (hin hS), ← isoGaussian_map_inner σ he,
    Measure.map_apply hin (measurable_prodMk_left (hms hS))]
  congr 1
  ext x
  simp [countStat, inner_add_right, hsum]

omit [DecidableEq U] in
private lemma measurable_countStat (A : Finset U) : Measurable (countStat A) := by
  unfold countStat
  exact ((Measurable.of_discrete (f := fun b : U → Bool =>
    ∑ u ∈ A, if b u then (1 : ℝ) else 0)).comp measurable_fst).add measurable_snd

/-- The scalar law of one step: the number of sampled units of `A` plus `N(0, σ²)`. -/
noncomputable def countLaw (q : ℝ≥0∞) (σ : ℝ≥0) (A : Finset U) : Measure ℝ :=
  ((bernoulliMask U q).prod (gaussianReal 0 (σ ^ 2))).map (countStat A)

omit [DecidableEq U] in
theorem isProbabilityMeasure_countLaw {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) (A : Finset U) :
    IsProbabilityMeasure (countLaw q σ A) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_countStat A).aemeasurable).2 inferInstance

omit [DecidableEq U] in
private lemma memLp_countStat {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) (A : Finset U) :
    MemLp (countStat A) 2 ((bernoulliMask U q).prod (gaussianReal 0 (σ ^ 2))) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  exact ((mask_sum_memLp hq A).comp_fst _).add ((memLp_id_gaussianReal 2).comp_snd _)

omit [DecidableEq U] in
theorem memLp_countLaw {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) (A : Finset U) :
    MemLp (fun y : ℝ => y) 2 (countLaw q σ A) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (measurable_countStat A).aemeasurable).2
    (memLp_countStat hq σ A)

omit [DecidableEq U] in
/-- The mean of the scalar law of one step is `|A| q`. -/
theorem mean_countLaw {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) (A : Finset U) :
    ∫ y, y ∂(countLaw q σ A) = A.card * q.toReal := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  rw [countLaw, integral_map (f := fun y : ℝ => y) (measurable_countStat A).aemeasurable
    aestronglyMeasurable_id]
  have h1 := ((mask_sum_memLp hq A).comp_fst (gaussianReal 0 (σ ^ 2))).integrable (by norm_num)
  have h2 := ((memLp_id_gaussianReal (μ := 0) (v := σ ^ 2) 2).comp_snd
    (bernoulliMask U q)).integrable (by norm_num)
  refine (integral_add h1 h2).trans ?_
  have e1 := integral_fun_fst (μ := bernoulliMask U q) (ν := gaussianReal 0 (σ ^ 2))
    (fun b : U → Bool => ∑ u ∈ A, if b u then (1 : ℝ) else 0)
  have e2 := integral_fun_snd (μ := bernoulliMask U q) (ν := gaussianReal 0 (σ ^ 2))
    (fun y : ℝ => y)
  simp only [probReal_univ, one_smul] at e1 e2
  rw [mask_sum_mean hq A] at e1
  rw [integral_id_gaussianReal] at e2
  exact (congrArg₂ (· + ·) e1 e2).trans (add_zero _)

/-- The variance of the scalar law of one step is at most `|A| q + σ²`. -/
theorem variance_countLaw_le {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) (A : Finset U) :
    Var[fun y : ℝ => y; countLaw q σ A] ≤ A.card * q.toReal + (σ : ℝ) ^ 2 := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  rw [countLaw, variance_map (X := fun y : ℝ => y) aemeasurable_id (measurable_countStat A).aemeasurable]
  have h := variance_add_prod (mask_sum_memLp hq A) (memLp_id_gaussianReal (μ := 0) (v := σ ^ 2) 2)
  refine (le_of_eq h).trans ?_
  rw [variance_id_gaussianReal]
  have := mask_sum_var hq A
  push_cast
  linarith

/-! ### `T` steps with constant gradients -/

section Run
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The constant gradients of the example: `0` for the unit `x` and `e` for each other unit. -/
def jumpGrad (e : E) (x : U) (t : ℕ) (_ : Fin t → E) (u : U) : E := if u = x then 0 else e

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Fintype U] in
theorem measurable_jumpGrad (e : E) (x : U) (t : ℕ) (u : U) :
    Measurable fun h : Fin t → E => jumpGrad e x t h u := measurable_const

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype U] in
theorem norm_jumpGrad_le {e : E} (he : ‖e‖ = 1) (x : U) (t : ℕ) (h : Fin t → E) (u : U) :
    ‖jumpGrad e x t h u‖ ≤ 1 := by
  unfold jumpGrad
  split_ifs <;> simp [he]

/-- The sum over the steps of the coordinate along `e`. -/
noncomputable def alongSum (e : E) (T : ℕ) (y : Fin T → E) : ℝ := ∑ i, inner ℝ e (y i)

/-- The law of the coordinates along `e` of the `T` outputs: independent copies of `countLaw`. -/
theorem dpsgd_jumpGrad_map {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) {e : E} (he : ‖e‖ = 1) (x : U)
    {D A : Finset U} (hA : A ⊆ D) (hx : x ∉ A) (hD : ∀ u ∈ D, u ∉ A → u = x) (T : ℕ) :
    (dpsgd (fun _ => q) (fun _ => σ) (jumpGrad e x) (measurable_jumpGrad e x) T D).map
        (fun y i => inner ℝ e (y i)) = Measure.pi fun _ : Fin T => countLaw q σ A := by
  have := isMarkovKernel_sgdKernel (fun _ => hq) (fun _ => σ) (jumpGrad e x) D
    (measurable_jumpGrad e x)
  have := isProbabilityMeasure_countLaw hq σ A
  refine SGD.adaptiveRun_map_eq_pi _ (f := fun y : E => inner ℝ e y) (by fun_prop)
    (fun _ => countLaw q σ A) (fun t hist => ?_) T
  refine sampledStep_map_inner hq σ he hA (fun u hu => ?_) fun u hu hu' => ?_
  · exact ite_eq_right fun h : u = x => hx (h ▸ hu)
  · exact ite_eq_left (hD u hu hu')

/-- **Two rates for the other units.** The two runs have the same `n = |A|` units with the constant
gradient `e`, and possibly the unit `x` with the gradient `0`. The rates are `q₁` and `q₂`. -/
theorem hockeyStick_two_rates_ge {q₁ q₂ : ℝ≥0∞} (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) (σ : ℝ≥0) {e : E}
    (he : ‖e‖ = 1) (x : U) {D₁ D₂ A : Finset U} (hA₁ : A ⊆ D₁) (hA₂ : A ⊆ D₂) (hx : x ∉ A)
    (hD₁ : ∀ u ∈ D₁, u ∉ A → u = x) (hD₂ : ∀ u ∈ D₂, u ∉ A → u = x) (T : ℕ) {w : ℝ} (hw : 0 < w)
    (hw₁ : A.card * q₁.toReal + (σ : ℝ) ^ 2 ≤ w) (hw₂ : A.card * q₂.toReal + (σ : ℝ) ^ 2 ≤ w)
    (ε : ℝ) :
    ENNReal.ofReal (1 - (1 + Real.exp ε)
        / (1 + T * (A.card * (q₁.toReal - q₂.toReal)) ^ 2 / (4 * w)))
      ≤ hockeyStick ε
        (dpsgd (fun _ => q₁) (fun _ => σ) (jumpGrad e x) (measurable_jumpGrad e x) T D₁)
        (dpsgd (fun _ => q₂) (fun _ => σ) (jumpGrad e x) (measurable_jumpGrad e x) T D₂) := by
  rcases eq_or_ne ((T : ℝ) * (A.card * (q₁.toReal - q₂.toReal))) 0 with h0 | h0
  · have e0 : (T : ℝ) * (A.card * (q₁.toReal - q₂.toReal)) ^ 2 = 0 := by
      rw [sq, ← mul_assoc, h0, zero_mul]
    rw [e0, zero_div, add_zero, div_one, ENNReal.ofReal_of_nonpos (by linarith [Real.exp_pos ε])]
    exact zero_le
  have hT : (0 : ℝ) < T := by
    rcases Nat.eq_zero_or_pos T with rfl | h
    · simp at h0
    · exact_mod_cast h
  have hf : Measurable fun (y : Fin T → E) i => (inner ℝ e (y i) : ℝ) := by fun_prop
  refine le_trans ?_ (hockeyStick_map_le ε _ _ hf)
  rw [dpsgd_jumpGrad_map hq₁ σ he x hA₁ hx hD₁, dpsgd_jumpGrad_map hq₂ σ he x hA₂ hx hD₂]
  have := isProbabilityMeasure_countLaw hq₁ σ A
  have := isProbabilityMeasure_countLaw hq₂ σ A
  -- the statistic of the `T` steps
  have hS : Measurable fun y : Fin T → ℝ => ∑ i, y i := by fun_prop
  have hc : ∀ {q : ℝ≥0∞}, q ≤ 1 → ∀ i : Fin T, MemLp (fun y : Fin T → ℝ => y i) 2
      (Measure.pi fun _ : Fin T => countLaw q σ A) := fun {q} hq i => by
    have := isProbabilityMeasure_countLaw hq σ A
    exact (memLp_countLaw hq σ A).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin T => countLaw q σ A) i)
  have hL : ∀ {q : ℝ≥0∞}, q ≤ 1 → MemLp (fun y : Fin T → ℝ => ∑ i, y i) 2
      (Measure.pi fun _ : Fin T => countLaw q σ A) := fun {q} hq => by
    have := isProbabilityMeasure_countLaw hq σ A
    exact memLp_finsetSum _ fun i _ => hc hq i
  have hM : ∀ {q : ℝ≥0∞}, q ≤ 1 → ∫ y, ∑ i, y i ∂(Measure.pi fun _ : Fin T => countLaw q σ A)
      = T * (A.card * q.toReal) := fun {q} hq => by
    have := isProbabilityMeasure_countLaw hq σ A
    rw [integral_finsetSum _ fun i _ => (hc hq i).integrable (by norm_num)]
    have h1 : ∀ i : Fin T, ∫ y, y i ∂(Measure.pi fun _ : Fin T => countLaw q σ A)
        = A.card * q.toReal := fun i => by
      rw [← mean_countLaw hq σ A]
      have h := (measurePreserving_eval (fun _ : Fin T => countLaw q σ A) i).map_eq
      conv_rhs => rw [← h]
      exact (integral_map (μ := Measure.pi fun _ : Fin T => countLaw q σ A)
        (φ := fun y : Fin T → ℝ => y i) (f := fun y : ℝ => y)
        (measurable_pi_apply (X := fun _ : Fin T => ℝ) i).aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))).symm
    simp [h1]
  have hV : ∀ {q : ℝ≥0∞}, q ≤ 1 → A.card * q.toReal + (σ : ℝ) ^ 2 ≤ w →
      Var[fun y => ∑ i, y i; Measure.pi fun _ : Fin T => countLaw q σ A] ≤ T * w :=
    fun {q} hq hqw => by
    have := isProbabilityMeasure_countLaw hq σ A
    have h := variance_sum_pi (μ := fun _ : Fin T => countLaw q σ A) (X := fun _ y => y)
      fun _ => memLp_countLaw hq σ A
    have e1 : (fun y : Fin T → ℝ => ∑ i, y i) = ∑ i, fun y : Fin T → ℝ => y i := by
      funext y; simp
    rw [e1]
    refine h.le.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((variance_countLaw_le hq σ A).trans hqw) hT.le
  have hv : 0 < (T : ℝ) * w := by positivity
  have hsq : ∀ d : ℝ, (T * d / 2) ^ 2 / (T * w) = T * d ^ 2 / (4 * w) := fun d => by
    field_simp; ring
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · have h := hockeyStick_ge_of_means hS.neg (hL hq₁).neg (hL hq₂).neg
      (h := T * (A.card * (q₂.toReal - q₁.toReal)) / 2) (by linarith) hv ?_ ?_ ?_ ε
    · rw [hsq] at h
      rwa [show (A.card * (q₁.toReal - q₂.toReal)) ^ 2 = (A.card * (q₂.toReal - q₁.toReal)) ^ 2 by
        ring]
    · simp only [Pi.neg_apply, integral_neg, hM hq₁, hM hq₂]
      ring
    · rw [variance_neg]; exact hV hq₁ hw₁
    · rw [variance_neg]; exact hV hq₂ hw₂
  · have h := hockeyStick_ge_of_means hS (hL hq₁) (hL hq₂)
      (h := T * (A.card * (q₁.toReal - q₂.toReal)) / 2) (by linarith) hv
      (by rw [hM hq₁, hM hq₂]; ring) (hV hq₁ hw₁) (hV hq₂ hw₂) ε
    rwa [hsq] at h

/-! ### Rates that a program computes from the data set -/

/-- `T` steps of DP-SGD on `D`, where the rate is a function `ρ` of the number of units in `D`. The
noise `σ`, the number of steps `T` and the gradient rule `g` do not depend on `D`. -/
noncomputable def ruleRun (ρ : ℕ → ℝ≥0∞) (σ : ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) (D : Finset U) : Measure (Fin T → E) :=
  dpsgd (fun _ => ρ D.card) (fun _ => σ) g hg T D

/-- The loader rule: `1 / ⌈N / B⌉`. (For `N = 0` the value is `∞`. The privacy theorems for the loader rule
use data sets with at least one record.) -/
noncomputable def loaderRate (B N : ℕ) : ℝ≥0∞ := ((N ⌈/⌉ B : ℕ) : ℝ≥0∞)⁻¹

/-- With `m B` records the loader rule gives `1/m`. -/
theorem loaderRate_mul {m B : ℕ} (hB : 0 < B) : loaderRate B (m * B) = (m : ℝ≥0∞)⁻¹ := by
  have h : (m * B) ⌈/⌉ B = m := by
    rw [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_assoc hB, add_comm, Nat.add_mul_div_right _ _ hB,
      Nat.div_eq_of_lt (by omega), zero_add]
  rw [loaderRate, h]

/-- With `m B + 1` records the loader rule gives `1/(m+1)`. -/
theorem loaderRate_mul_add_one {m B : ℕ} (hB : 0 < B) :
    loaderRate B (m * B + 1) = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h : (m * B + 1) ⌈/⌉ B = m + 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div, show m * B + 1 + B - 1 = B * (m + 1) by
      rw [mul_add, mul_comm]; omega, Nat.mul_div_cancel_left _ hB]
  rw [loaderRate, h]

/-- The lower bound of the loader rule at a jump, as a real number. -/
noncomputable def jumpBound (m B : ℕ) (σ : ℝ≥0) (T : ℕ) (ε : ℝ) : ℝ :=
  1 - (1 + Real.exp ε) / (1 + T * (B : ℝ) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2 * (B + (σ : ℝ) ^ 2)))

/-- **The loader rule at a jump**, for each number of steps `T`, in both directions. `D'` has `m B + 1` records. The record `x` has the
contribution `0`, the other `m B` records have the contribution `e`. -/
theorem loader_jump_ge {m B : ℕ} (hm : 0 < m) (hB : 0 < B) (σ : ℝ≥0) (T : ℕ) {e : E}
    (he : ‖e‖ = 1) {D' : Finset U} {x : U} (hx : x ∈ D') (hcard : D'.card = m * B + 1) (ε : ℝ) :
    ENNReal.ofReal (jumpBound m B σ T ε)
        ≤ hockeyStick ε
          (ruleRun (loaderRate B) σ (jumpGrad e x) (measurable_jumpGrad e x) T (D'.erase x))
          (ruleRun (loaderRate B) σ (jumpGrad e x) (measurable_jumpGrad e x) T D') ∧
      ENNReal.ofReal (jumpBound m B σ T ε)
        ≤ hockeyStick ε
          (ruleRun (loaderRate B) σ (jumpGrad e x) (measurable_jumpGrad e x) T D')
          (ruleRun (loaderRate B) σ (jumpGrad e x) (measurable_jumpGrad e x) T (D'.erase x)) := by
  have hc : (D'.erase x).card = m * B := by rw [Finset.card_erase_of_mem hx, hcard]; rfl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hq₁ : (m : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast hm)
  have hq₂ : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast Nat.le_add_left 1 m)
  have r₁ : ((m : ℝ≥0∞)⁻¹).toReal = 1 / (m : ℝ) := by simp
  have r₂ : (((m + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / ((m : ℝ) + 1) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]; push_cast; ring
  have hw : (0 : ℝ) < B + (σ : ℝ) ^ 2 := by positivity
  have hw₁ : ((D'.erase x).card : ℝ) * ((m : ℝ≥0∞)⁻¹).toReal + (σ : ℝ) ^ 2 ≤ B + (σ : ℝ) ^ 2 := by
    rw [hc, r₁]; push_cast
    refine le_of_eq ?_
    field_simp
  have hw₂ : ((D'.erase x).card : ℝ) * (((m + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal + (σ : ℝ) ^ 2
      ≤ B + (σ : ℝ) ^ 2 := by
    rw [hc, r₂]; push_cast
    gcongr
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hxA : x ∉ D'.erase x := Finset.notMem_erase x D'
  have hD₁ : ∀ u ∈ D'.erase x, u ∉ D'.erase x → u = x := fun u h h' => absurd h h'
  have hD₂ : ∀ u ∈ D', u ∉ D'.erase x → u = x := fun u h h' => by
    by_contra hne
    exact h' (Finset.mem_erase.2 ⟨hne, h⟩)
  have hd : ((D'.erase x).card * (((m : ℝ≥0∞)⁻¹).toReal - (((m + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal)) ^ 2
      = ((B : ℝ) / (m + 1)) ^ 2 := by
    rw [hc, r₁, r₂]; push_cast
    congr 1
    field_simp
    ring
  have hd' : ((D'.erase x).card * ((((m + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal - ((m : ℝ≥0∞)⁻¹).toReal)) ^ 2
      = ((B : ℝ) / (m + 1)) ^ 2 := by
    rw [← hd]; ring
  have hb : jumpBound m B σ T ε = 1 - (1 + Real.exp ε)
      / (1 + T * ((B : ℝ) / (m + 1)) ^ 2 / (4 * (B + (σ : ℝ) ^ 2))) := by
    rw [jumpBound]
    congr 3
    field_simp
  unfold ruleRun
  rw [hc, hcard, loaderRate_mul hB, loaderRate_mul_add_one hB, hb]
  constructor
  · have h := hockeyStick_two_rates_ge hq₁ hq₂ σ he x (Finset.Subset.refl _)
      (Finset.erase_subset x D') hxA hD₁ hD₂ T hw hw₁ hw₂ ε
    rwa [hd] at h
  · have h := hockeyStick_two_rates_ge hq₂ hq₁ σ he x (Finset.erase_subset x D')
      (Finset.Subset.refl _) hxA hD₂ hD₁ T hw hw₂ hw₁ ε
    rwa [hd'] at h

/-- For a fixed `m`, `σ`, `T` and `ε` the bound goes to 1 when the batch size grows. -/
theorem tendsto_jumpBound (m : ℕ) (σ : ℝ≥0) {T : ℕ} (hT : 0 < T) (ε : ℝ) :
    Tendsto (fun B : ℕ => jumpBound m B σ T ε) atTop (𝓝 1) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set c : ℝ := T / (4 * ((m : ℝ) + 1) ^ 2 * (1 + (σ : ℝ) ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  have hlow : Tendsto (fun B : ℕ => 1 - (1 + Real.exp ε) / (1 + c * (B : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun B : ℕ => 1 + c * (B : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)
    simpa using (h1.const_div_atTop (1 + Real.exp ε)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with B hB
    have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
    unfold jumpBound
    gcongr
    rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (B : ℝ) + (σ : ℝ) ^ 2 ≤ B * (1 + (σ : ℝ) ^ 2) := by nlinarith [sq_nonneg (σ : ℝ)]
    calc (T : ℝ) * B * (4 * ((m : ℝ) + 1) ^ 2 * (B + (σ : ℝ) ^ 2))
        ≤ T * B * (4 * ((m : ℝ) + 1) ^ 2 * (B * (1 + (σ : ℝ) ^ 2))) := by gcongr
      _ = _ := by ring
  · filter_upwards with B
    unfold jumpBound
    have : 0 ≤ (1 + Real.exp ε)
        / (1 + T * (B : ℝ) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2 * (B + (σ : ℝ) ^ 2))) := by positivity
    linarith

end Run
end Step

/-- **The divergence goes to 1 when `B` grows**, for a fixed rate `1/m`, fixed noise and a fixed number of steps `T ≥ 1`. The bound `B₀` does
not depend on the data set or on the dimension. -/
theorem exists_batch_forall_gt {m : ℕ} (hm : 0 < m) (σ : ℝ≥0) {T : ℕ} (hT : 0 < T) (ε : ℝ)
    {d : ℝ≥0∞} (hd : d < 1) :
    ∃ B₀ : ℕ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ {U E : Type*} [Fintype U] [DecidableEq U] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
      (_ : ‖e‖ = 1) {D' : Finset U} {x : U} (_ : x ∈ D') (_ : D'.card = m * B + 1),
      d < hockeyStick ε
          (ruleRun (loaderRate B) σ (jumpGrad e x) (measurable_jumpGrad e x) T (D'.erase x))
          (ruleRun (loaderRate B) σ (jumpGrad e x) (measurable_jumpGrad e x) T D') := by
  have h := ENNReal.tendsto_ofReal (tendsto_jumpBound m σ hT ε)
  rw [ENNReal.ofReal_one] at h
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hd))
  refine ⟨B₀ + 1, Nat.succ_pos _, fun B hB => ?_⟩
  intro U E _ _ _ _ _ _ _ e he D' x hx hcard
  exact (hB₀ B (by omega)).trans_le
    (loader_jump_ge hm (by omega) σ T he hx hcard ε).1

/-- **No account below 1 from only the rate, the noise, the number of steps and `ε` is valid for all batch sizes** (loader rule, a rate `1/m`
with `m ≥ 1`, `T ≥ 1`). Let `acc` be any function of (rate, noise,
steps, `ε`) that has a value below 1 at `(1/m, σ, T, ε)`. Then there are a batch size, two neighbours and contributions of norm at most 1 such
that the rate of the smaller data set is `1/m` and the divergence is larger than the value of `acc`. -/
theorem no_valid_account {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (acc : ℝ≥0∞ → ℝ≥0 → ℕ → ℝ → ℝ≥0∞) {m : ℕ} (hm : 0 < m) (σ : ℝ≥0) {T : ℕ} (hT : 0 < T) (ε : ℝ)
    (hacc : acc (m : ℝ≥0∞)⁻¹ σ T ε < 1) :
    ∃ (B N : ℕ) (D' : Finset (Fin N)) (x : Fin N) (g : ∀ t : ℕ, (Fin t → E) → Fin N → E)
      (hg : ∀ t u, Measurable fun h => g t h u), 0 < B ∧ x ∈ D' ∧ (∀ t h u, ‖g t h u‖ ≤ 1) ∧
      loaderRate B (D'.erase x).card = (m : ℝ≥0∞)⁻¹ ∧
      acc (loaderRate B (D'.erase x).card) σ T ε
        < hockeyStick ε (ruleRun (loaderRate B) σ g hg T (D'.erase x))
          (ruleRun (loaderRate B) σ g hg T D') := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨B, hB, h⟩ := exists_batch_forall_gt hm σ hT ε hacc
  have hcard : (Finset.univ : Finset (Fin (m * B + 1))).card = m * B + 1 := by simp
  have hr : loaderRate B ((Finset.univ : Finset (Fin (m * B + 1))).erase 0).card
      = (m : ℝ≥0∞)⁻¹ := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard, Nat.add_sub_cancel, loaderRate_mul hB]
  refine ⟨B, m * B + 1, Finset.univ, 0, jumpGrad e 0, measurable_jumpGrad e 0, hB,
    Finset.mem_univ _, norm_jumpGrad_le he 0, hr, ?_⟩
  rw [hr]
  exact h B le_rfl he (Finset.mem_univ _) hcard

/-- The numbers of `loader_example`. -/
theorem jumpBound_example : (91 / 100 : ℝ) ≤ jumpBound 100 10000 1 1000 3 := by
  have h : Real.exp 3 ≤ 21 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 21 := by norm_num
  unfold jumpBound
  norm_num
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The numbers of `loader_fullBatch_example`. -/
theorem jumpBound_fullBatch : (94 / 100 : ℝ) ≤ jumpBound 1 1000 1 1 1 := by
  have h := Real.exp_one_lt_d9.le
  unfold jumpBound
  norm_num
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-! ### One step with a rate for each unit -/

/-- Independent sampling bits, with the rate `r j` for `j`. -/
noncomputable def rateMask {J : Type*} [Fintype J] (r : J → ℝ≥0∞) : Measure (J → Bool) :=
  Measure.pi fun j => rateBit (r j)

theorem isProbabilityMeasure_rateMask {J : Type*} [Fintype J] {r : J → ℝ≥0∞} (hr : ∀ j, r j ≤ 1) :
    IsProbabilityMeasure (rateMask r) := by
  have := fun j => isProbabilityMeasure_rateBit (hr j)
  unfold rateMask
  infer_instance

section Upper
variable {U : Type*} [Fintype U] [DecidableEq U]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One noisy step on `D`: sample the unit `u` with its own rate `r u`, add the contributions `g u` of
the sampled units of `D`, add `N(0, σ² I)`. -/
noncomputable def rateStep (r : U → ℝ≥0∞) (σ : ℝ) (D : Finset U) (g : U → E) : Measure E :=
  (rateMask r).bind fun b => (isoGaussian E σ).map fun x => (∑ u ∈ D with b u = true, g u) + x

omit [DecidableEq U] [BorelSpace E] in
/-- With one rate for all units, `rateStep` is the step `sampledStep` of the library. -/
theorem rateStep_const (q : ℝ≥0∞) (σ : ℝ) (D : Finset U) (g : U → E) :
    rateStep (fun _ => q) σ D g = sampledStep q σ D g := rfl

/-- The rates of the units of `A`. -/
def restrictRate (A : Finset U) (r : U → ℝ≥0∞) (u : {u // u ∈ A}) : ℝ≥0∞ := r u

/-- The map that the observer of the pattern can apply: add the known sum of the sampled units. -/
noncomputable def addPattern (A : Finset U) (g : U → E) (p : ({u // u ∈ A} → Bool) × E) : E :=
  (∑ u : {u // u ∈ A}, if p.1 u then g u else 0) + p.2

omit [Fintype U] [DecidableEq U] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_addPattern [SecondCountableTopology E] (A : Finset U) (g : U → E) :
    Measurable (addPattern A g) := by
  unfold addPattern
  exact ((Measurable.of_discrete (f := fun b : {u // u ∈ A} → Bool =>
    ∑ u : {u // u ∈ A}, if b u then g u else 0)).comp measurable_fst).add measurable_snd

omit [DecidableEq U] in
private lemma map_restrict_mask {r : U → ℝ≥0∞} (hr : ∀ u, r u ≤ 1) (A : Finset U) :
    (rateMask r).map (fun b (u : {u // u ∈ A}) => b u) = rateMask (restrictRate A r) := by
  have := fun u => isProbabilityMeasure_rateBit (hr u)
  have h1 := (iIndepFun_pi (μ := fun u : U => rateBit (r u)) (X := fun _ x => x)
    fun _ => aemeasurable_id).precomp (Subtype.val_injective (p := fun u => u ∈ A))
  rw [iIndepFun_iff_map_fun_eq_pi_map fun _ => Measurable.of_discrete.aemeasurable] at h1
  refine h1.trans ?_
  unfold rateMask
  congr 1
  funext u
  exact (measurePreserving_eval (fun u : U => rateBit (r u)) u.1).map_eq

private lemma map_split_mask {r : U → ℝ≥0∞} (hr : ∀ u, r u ≤ 1) (D : Finset U) (x : U) :
    (rateMask r).map (fun b => ((fun u : {u // u ∈ D.erase x} => b u), b x))
      = (rateMask (restrictRate (D.erase x) r)).prod (rateBit (r x)) := by
  have := fun u => isProbabilityMeasure_rateBit (hr u)
  have := isProbabilityMeasure_rateMask hr
  have h1 := (iIndepFun_pi (μ := fun u : U => rateBit (r u)) (X := fun _ x => x)
    fun _ => aemeasurable_id).indepFun_finset (D.erase x) {x} (by simp)
    fun _ => Measurable.of_discrete
  have h2 := h1.comp (φ := id) (ψ := fun c : ({x} : Finset U) → Bool =>
    c ⟨x, Finset.mem_singleton_self x⟩) measurable_id .of_discrete
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).1 h2
  refine h3.trans ?_
  congr 1
  · exact map_restrict_mask hr (D.erase x)
  · exact (measurePreserving_eval (fun u : U => rateBit (r u)) x).map_eq

omit [DecidableEq U] in
/-- The step without `x` is an image of (pattern of the others, noise). -/
theorem rateStep_erase_eq {r : U → ℝ≥0∞} (hr : ∀ u, r u ≤ 1) (σ : ℝ) (A : Finset U) (g : U → E) :
    rateStep r σ A g
      = ((rateMask (restrictRate A r)).prod (isoGaussian E σ)).map (addPattern A g) := by
  have := isProbabilityMeasure_rateMask (r := restrictRate A r) fun u => hr u
  ext S hS
  have hm := measurable_addPattern A g
  rw [rateStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
    Measure.map_apply hm hS, Measure.prod_apply (hm hS), ← map_restrict_mask hr A,
    lintegral_map .of_discrete .of_discrete]
  refine lintegral_congr fun b => ?_
  rw [Measure.map_apply (measurable_const_add _) hS]
  congr 1
  ext y
  have e : ∑ u ∈ A with b u = true, g u = ∑ u : {u // u ∈ A}, if b u then g u else 0 := by
    rw [Finset.sum_filter, ← Finset.sum_coe_sort A]
  simp only [addPattern, mem_preimage, e]

/-- The step with `x` is the same image of (pattern of the others, noisy value of `x`). -/
theorem rateStep_eq {r : U → ℝ≥0∞} (hr : ∀ u, r u ≤ 1) (σ : ℝ) {D : Finset U} (g : U → E) {x : U}
    (hx : x ∈ D) :
    rateStep r σ D g
      = ((rateMask (restrictRate (D.erase x) r)).prod
          (mix (r x) (isoGaussian E σ) ((isoGaussian E σ).map fun y => g x + y))).map
            (addPattern (D.erase x) g) := by
  have := isProbabilityMeasure_rateMask (r := restrictRate (D.erase x) r) fun u => hr u
  have := isProbabilityMeasure_rateBit (hr x)
  have := mix_isProbabilityMeasure (r x) (hr x) (isoGaussian E σ)
    ((isoGaussian E σ).map fun y => g x + y)
  have hm := measurable_addPattern (D.erase x) g
  ext S hS
  rw [rateStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
    Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  set F : ({u // u ∈ D.erase x} → Bool) × Bool → ℝ≥0∞ := fun p =>
    isoGaussian E σ {y | (∑ u : {u // u ∈ D.erase x}, if p.1 u then g u else 0)
      + ((if p.2 then g x else 0) + y) ∈ S} with hF
  have h1 : ∀ b : U → Bool, ((isoGaussian E σ).map fun y => (∑ u ∈ D with b u = true, g u) + y) S
      = F ((fun u => b u), b x) := by
    intro b
    rw [Measure.map_apply (measurable_const_add _) hS, hF]
    congr 1
    ext y
    have e : ∑ u ∈ D with b u = true, g u
        = (∑ u : {u // u ∈ D.erase x}, if b u then g u else 0) + if b x then g x else 0 := by
      rw [Finset.sum_filter, ← Finset.sum_erase_add _ _ hx, ← Finset.sum_coe_sort (D.erase x)]
    simp only [mem_preimage, mem_ofPred_eq, e, add_assoc]
  simp_rw [h1]
  rw [← lintegral_map (f := F) (g := fun b : U → Bool => ((fun u : {u // u ∈ D.erase x} => b u), b x))
    .of_discrete .of_discrete, map_split_mask hr, lintegral_prod _ Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun b => ?_
  have hS' := measurable_prodMk_left (x := b) (hm hS)
  rw [mix_apply, Measure.map_apply (measurable_const_add _) hS', rateBit, mix,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac]
  simp [hF, addPattern, preimage]

/-- **Domination of one step, `D` against `D \ {x}`.** The rates are `r'` with `x` and `r` without `x`. The pair has the sampling pattern of
the other records as its first factor. Only the contribution of `x` has a norm bound. -/
theorem dominates_rateStep_remove {r r' : U → ℝ≥0∞} (hr : ∀ u, r u ≤ 1) (hr' : ∀ u, r' u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} (D : Finset U) (g : U → E) {x : U} (hx : x ∈ D)
    (hg : ‖g x‖ ≤ C) :
    Dominates ((rateMask (restrictRate (D.erase x) r')).prod (pairP (r' x) C σ))
      ((rateMask (restrictRate (D.erase x) r)).prod (gaussianReal 0 (σ ^ 2)))
      (rateStep r' σ D g) (rateStep r σ (D.erase x) g) := by
  have := isProbabilityMeasure_rateMask (r := restrictRate (D.erase x) r) fun u => hr u
  have := isProbabilityMeasure_rateMask (r := restrictRate (D.erase x) r') fun u => hr' u
  have := mix_isProbabilityMeasure (r' x) (hr' x) (isoGaussian E σ)
    ((isoGaussian E σ).map fun y => g x + y)
  have := SGD.isProbabilityMeasure_pairP (hr' x) C σ
  intro ε
  rw [rateStep_eq hr' σ g hx, rateStep_erase_eq hr σ (D.erase x) g]
  refine (hockeyStick_map_le ε _ _ (measurable_addPattern _ g)).trans ?_
  have h := Dominates.compProd (A := rateMask (restrictRate (D.erase x) r'))
    (B := rateMask (restrictRate (D.erase x) r))
    (K := Kernel.const _ (mix (r' x) (isoGaussian E σ) ((isoGaussian E σ).map fun y => g x + y)))
    (L := Kernel.const _ (isoGaussian E σ)) (fun _ => le_rfl)
    (fun _ => by simpa using dominates_mix_shift_remove (r' x) hσ hg) ε
  simpa only [Measure.compProd_const] using h

/-- **Domination of one step, `D \ {x}` against `D`.** -/
theorem dominates_rateStep_add {r r' : U → ℝ≥0∞} (hr : ∀ u, r u ≤ 1) (hr' : ∀ u, r' u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} (D : Finset U) (g : U → E) {x : U} (hx : x ∈ D)
    (hg : ‖g x‖ ≤ C) :
    Dominates ((rateMask (restrictRate (D.erase x) r)).prod (gaussianReal 0 (σ ^ 2)))
      ((rateMask (restrictRate (D.erase x) r')).prod (pairP (r' x) C σ))
      (rateStep r σ (D.erase x) g) (rateStep r' σ D g) := by
  have := isProbabilityMeasure_rateMask (r := restrictRate (D.erase x) r) fun u => hr u
  have := isProbabilityMeasure_rateMask (r := restrictRate (D.erase x) r') fun u => hr' u
  have := mix_isProbabilityMeasure (r' x) (hr' x) (isoGaussian E σ)
    ((isoGaussian E σ).map fun y => g x + y)
  have := SGD.isProbabilityMeasure_pairP (hr' x) C σ
  intro ε
  rw [rateStep_eq hr' σ g hx, rateStep_erase_eq hr σ (D.erase x) g]
  refine (hockeyStick_map_le ε _ _ (measurable_addPattern _ g)).trans ?_
  have h := Dominates.compProd (A := rateMask (restrictRate (D.erase x) r))
    (B := rateMask (restrictRate (D.erase x) r'))
    (K := Kernel.const _ (isoGaussian E σ))
    (L := Kernel.const _ (mix (r' x) (isoGaussian E σ) ((isoGaussian E σ).map fun y => g x + y)))
    (fun _ => le_rfl)
    (fun _ => by simpa using dominates_mix_shift_add (r' x) hσ hg) ε
  simpa only [Measure.compProd_const] using h

/-- **The repair, one step.** If the other records have the same rates in both runs, the usual pair dominates in both directions. -/
theorem dominates_rateStep_public {r r' : U → ℝ≥0∞} (hr : ∀ u, r u ≤ 1) (hr' : ∀ u, r' u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} (D : Finset U) (g : U → E) {x : U} (hx : x ∈ D)
    (hg : ‖g x‖ ≤ C) (hpub : ∀ u ∈ D.erase x, r' u = r u) :
    Dominates (pairP (r' x) C σ) (gaussianReal 0 (σ ^ 2))
        (rateStep r' σ D g) (rateStep r σ (D.erase x) g) ∧
      Dominates (gaussianReal 0 (σ ^ 2)) (pairP (r' x) C σ)
        (rateStep r σ (D.erase x) g) (rateStep r' σ D g) := by
  have := isProbabilityMeasure_rateMask (r := restrictRate (D.erase x) r) fun u => hr u
  have := SGD.isProbabilityMeasure_pairP (hr' x) C σ
  have e : restrictRate (D.erase x) r' = restrictRate (D.erase x) r := funext fun u => hpub u u.2
  constructor <;> intro ε
  · refine (dominates_rateStep_remove hr hr' hσ D g hx hg ε).trans_eq ?_
    rw [e, hockeyStick_prod_comm, hockeyStick_prod_common]
  · refine (dominates_rateStep_add hr hr' hσ D g hx hg ε).trans_eq ?_
    rw [e, hockeyStick_prod_comm, hockeyStick_prod_common]

/-! ### `T` adaptive steps with a rate for each unit and each step -/

omit [DecidableEq U] in
private lemma rate_measurable {A : Type*} [MeasurableSpace A] (r : U → ℝ≥0∞) (σ : ℝ) (D : Finset U)
    {g : A → U → E} (hg : ∀ u, Measurable fun a => g a u) :
    Measurable fun a => rateStep r σ D (g a) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : ∀ a, rateStep r σ D (g a) S = ∑ b : U → Bool,
      ((isoGaussian E σ).map fun x => (∑ u ∈ D with b u = true, g a u) + x) S
        * rateMask r {b} := fun a => by
    rw [rateStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp_rw [e]
  refine Finset.measurable_fun_sum _ fun b _ => Measurable.mul_const ?_ _
  exact (Measure.measurable_coe hS).comp
    (SGD.measurable_map_add_left (Finset.measurable_fun_sum _ fun u _ => hg u) _)

/-- The step kernel with the rates `r t u`. -/
noncomputable def rateKernel (r : ℕ → U → ℝ≥0∞) (σ : ℕ → ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (D : Finset U) (hg : ∀ t u, Measurable fun h => g t h u) (t : ℕ) : Kernel (Fin t → E) E where
  toFun h := rateStep (r t) (σ t) D (g t h)
  measurable' := rate_measurable (r t) (σ t) D (hg t)

omit [DecidableEq U] in
theorem isMarkovKernel_rateKernel {r : ℕ → U → ℝ≥0∞} (hr : ∀ t u, r t u ≤ 1) (σ : ℕ → ℝ≥0)
    (g : ∀ t : ℕ, (Fin t → E) → U → E) (D : Finset U) (hg : ∀ t u, Measurable fun h => g t h u)
    (t : ℕ) : IsMarkovKernel (rateKernel r σ g D hg t) := by
  refine ⟨fun h => ?_⟩
  change IsProbabilityMeasure (rateStep (r t) (σ t) D (g t h))
  have := isProbabilityMeasure_rateMask (r := restrictRate D (r t)) fun u => hr t u
  rw [rateStep_erase_eq (hr t)]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_addPattern _ _).aemeasurable).2
    inferInstance

/-- `T` adaptive steps, all noisy sums released, with the rates `r t u`. -/
noncomputable def rateRun (r : ℕ → U → ℝ≥0∞) (σ : ℕ → ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) (D : Finset U) : Measure (Fin T → E) :=
  adaptiveRun (rateKernel r σ g D hg) T

omit [DecidableEq U] in
/-- With one rate for all units, `rateRun` is the run `dpsgd` of the library. -/
theorem rateRun_const (q : ℕ → ℝ≥0∞) (σ : ℕ → ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) (D : Finset U) :
    rateRun (fun t _ => q t) σ g hg T D = dpsgd q σ g hg T D := rfl

/-- The law of (pattern of the others, noisy value of `x`) in step `t` with `x`. -/
noncomputable def withPair (r : ℕ → U → ℝ≥0∞) (C : ℕ → ℝ) (σ : ℕ → ℝ≥0) (A : Finset U) (x : U)
    (t : ℕ) : Measure (({u // u ∈ A} → Bool) × ℝ) :=
  (rateMask (restrictRate A (r t))).prod (pairP (r t x) (C t) (σ t))

/-- The law of (pattern of the others, noise) in step `t` without `x`. -/
noncomputable def withoutPair (r : ℕ → U → ℝ≥0∞) (σ : ℕ → ℝ≥0) (A : Finset U)
    (t : ℕ) : Measure (({u // u ∈ A} → Bool) × ℝ) :=
  (rateMask (restrictRate A (r t))).prod (gaussianReal 0 (σ t ^ 2))

/-- **`T` adaptive steps, both directions**, when the rates of the other records change from `r` to `r'`. -/
theorem dominates_rateRun {r r' : ℕ → U → ℝ≥0∞} (hr : ∀ t u, r t u ≤ 1) (hr' : ∀ t u, r' t u ≤ 1)
    {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) (D : Finset U) {x : U} (hx : x ∈ D)
    (hC : ∀ t h, ‖g t h x‖ ≤ C t) :
    Dominates (Measure.pi fun t : Fin T => withPair r' C σ (D.erase x) x t)
        (Measure.pi fun t : Fin T => withoutPair r σ (D.erase x) t)
        (rateRun r' σ g hg T D) (rateRun r σ g hg T (D.erase x)) ∧
      Dominates (Measure.pi fun t : Fin T => withoutPair r σ (D.erase x) t)
        (Measure.pi fun t : Fin T => withPair r' C σ (D.erase x) x t)
        (rateRun r σ g hg T (D.erase x)) (rateRun r' σ g hg T D) := by
  have := isMarkovKernel_rateKernel hr' σ g D hg
  have := isMarkovKernel_rateKernel hr σ g (D.erase x) hg
  have h1 : ∀ t, IsProbabilityMeasure (withPair r' C σ (D.erase x) x t) := fun t => by
    have := isProbabilityMeasure_rateMask (r := restrictRate (D.erase x) (r' t)) fun u => hr' t u
    have := SGD.isProbabilityMeasure_pairP (hr' t x) (C t) (σ t)
    unfold withPair; infer_instance
  have h2 : ∀ t, IsProbabilityMeasure (withoutPair r σ (D.erase x) t) := fun t => by
    have := isProbabilityMeasure_rateMask (r := restrictRate (D.erase x) (r t)) fun u => hr t u
    unfold withoutPair; infer_instance
  have k1 : ∀ t hist, Dominates (withPair r' C σ (D.erase x) x t) (withoutPair r σ (D.erase x) t)
      (rateKernel r' σ g D hg t hist) (rateKernel r σ g (D.erase x) hg t hist) := fun t hist =>
    dominates_rateStep_remove (hr t) (hr' t) (hσ t) D (g t hist) hx (hC t hist)
  have k2 : ∀ t hist, Dominates (withoutPair r σ (D.erase x) t) (withPair r' C σ (D.erase x) x t)
      (rateKernel r σ g (D.erase x) hg t hist) (rateKernel r' σ g D hg t hist) := fun t hist =>
    dominates_rateStep_add (hr t) (hr' t) (hσ t) D (g t hist) hx (hC t hist)
  exact ⟨dominates_adaptiveRun k1 T, dominates_adaptiveRun k2 T⟩

/-- **The repair, `T` adaptive steps.** If the other records have the same rates in both runs, the usual product pair dominates in both
directions. -/
theorem dominates_rateRun_public {r r' : ℕ → U → ℝ≥0∞} (hr : ∀ t u, r t u ≤ 1)
    (hr' : ∀ t u, r' t u ≤ 1) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ}
    {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ)
    (D : Finset U) {x : U} (hx : x ∈ D) (hC : ∀ t h, ‖g t h x‖ ≤ C t)
    (hpub : ∀ t, ∀ u ∈ D.erase x, r' t u = r t u) :
    Dominates (Measure.pi fun t : Fin T => pairP (r' t x) (C t) (σ t))
        (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))
        (rateRun r' σ g hg T D) (rateRun r σ g hg T (D.erase x)) ∧
      Dominates (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))
        (Measure.pi fun t : Fin T => pairP (r' t x) (C t) (σ t))
        (rateRun r σ g hg T (D.erase x)) (rateRun r' σ g hg T D) := by
  have := isMarkovKernel_rateKernel hr' σ g D hg
  have := isMarkovKernel_rateKernel hr σ g (D.erase x) hg
  have := fun t => SGD.isProbabilityMeasure_pairP (hr' t x) (C t) (σ t)
  have h := fun t hist =>
    dominates_rateStep_public (hr t) (hr' t) (hσ t) D (g t hist) hx (hC t hist) (hpub t)
  have k1 : ∀ t hist, Dominates (pairP (r' t x) (C t) (σ t)) (gaussianReal 0 (σ t ^ 2))
      (rateKernel r' σ g D hg t hist) (rateKernel r σ g (D.erase x) hg t hist) :=
    fun t hist => (h t hist).1
  have k2 : ∀ t hist, Dominates (gaussianReal 0 (σ t ^ 2)) (pairP (r' t x) (C t) (σ t))
      (rateKernel r σ g (D.erase x) hg t hist) (rateKernel r' σ g D hg t hist) :=
    fun t hist => (h t hist).2
  exact ⟨dominates_adaptiveRun k1 T, dominates_adaptiveRun k2 T⟩

end Upper

/-! ### The order-2 moment of the pattern -/

/-- The order-2 identity for one bit. -/
theorem bit_order_two {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    r ^ 2 / q + (1 - r) ^ 2 / (1 - q) = 1 + (r - q) ^ 2 / (q * (1 - q)) := by
  have : 1 - q ≠ 0 := by linarith
  field_simp
  ring

/-- The order-2 moment `∑_b P(b)² / Q(b)` of two laws of the pattern, as a real number. It is the true moment if `P` has no mass where `Q` has
none. (In Lean `x / 0 = 0`, so the sum omits the patterns with `Q(b) = 0`.) -/
noncomputable def patternMoment {J : Type*} [Fintype J] [DecidableEq J] (P Q : Measure (J → Bool)) : ℝ :=
  ∑ b : J → Bool, P.real {b} ^ 2 / Q.real {b}

private lemma rateBit_real {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) :
    (rateBit (ENNReal.ofReal q)).real {b} = if b then q else 1 - q := by
  have h : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 h1
  cases b <;> simp [rateBit, measureReal_def, mix_apply, ENNReal.toReal_sub_of_le h, h0]

/-- **The order-2 moment of the pattern of the others.** -/
theorem patternMoment_eq {J : Type*} [Fintype J] [DecidableEq J] {q q' : J → ℝ} (hq0 : ∀ j, 0 < q j)
    (hq1 : ∀ j, q j < 1) (hq0' : ∀ j, 0 ≤ q' j) (hq1' : ∀ j, q' j ≤ 1) :
    patternMoment (rateMask fun j => ENNReal.ofReal (q' j)) (rateMask fun j => ENNReal.ofReal (q j))
      = ∏ j, (1 + (q' j - q j) ^ 2 / (q j * (1 - q j))) := by
  have e : ∀ {p : J → ℝ}, (∀ j, 0 ≤ p j) → (∀ j, p j ≤ 1) → ∀ b : J → Bool,
      (rateMask fun j => ENNReal.ofReal (p j)).real {b} = ∏ j, if b j then p j else 1 - p j := by
    intro p h0 h1 b
    have := fun j => isProbabilityMeasure_rateBit (q := ENNReal.ofReal (p j))
      (ENNReal.ofReal_le_one.2 (h1 j))
    rw [measureReal_def, rateMask, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ => rateBit_real (h0 j) (h1 j) (b j)
  unfold patternMoment
  simp_rw [e hq0' hq1', e (fun j => (hq0 j).le) (fun j => (hq1 j).le), ← Finset.prod_pow,
    ← Finset.prod_div_distrib]
  rw [← Fintype.prod_sum (fun (j : J) (c : Bool) =>
    (if c then q' j else 1 - q' j) ^ 2 / (if c then q j else 1 - q j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, ← bit_order_two (hq0 j) (hq1 j)]
  simp

/-- The rule `q = B / N`: the size of the order-2 term of `N` units in one step. -/
theorem ratio_rule_term {N B : ℝ} (hB : 0 < B) (hBN : B < N) :
    N * ((B / (N + 1) - B / N) ^ 2 / (B / N * (1 - B / N))) = B * N / ((N + 1) ^ 2 * (N - B)) := by
  have hN : 0 < N := hB.trans hBN
  have h1 : N - B ≠ 0 := by linarith
  have h2 : 1 - B / N = (N - B) / N := by field_simp
  rw [h2]
  field_simp
  ring

/-- The same size for `T` steps, with `T (B / N)` epochs. -/
theorem ratio_rule_epochs {N B : ℝ} (T : ℝ) (hB : 0 < B) (hBN : B < N) :
    T * (N * ((B / (N + 1) - B / N) ^ 2 / (B / N * (1 - B / N))))
      = T * (B / N) * N / ((N + 1) ^ 2 * (1 - B / N)) := by
  have hN : 0 < N := hB.trans hBN
  have h1 : N - B ≠ 0 := by linarith
  have h2 : 1 - B / N = (N - B) / N := by field_simp
  rw [ratio_rule_term hB hBN, h2]
  field_simp

/-- **The ratio rule `q = B / N`: the order-2 moment of the pattern of `N` other records in `T` steps.** The index `(t, j)` is the bit of
record `j` in step `t`. -/
theorem patternMoment_ratio_rule {N B : ℕ} (hB : 0 < B) (hBN : B < N) (T : ℕ) :
    patternMoment (rateMask fun _ : Fin T × Fin N => ENNReal.ofReal ((B : ℝ) / (N + 1)))
        (rateMask fun _ : Fin T × Fin N => ENNReal.ofReal ((B : ℝ) / N))
      = (1 + (B : ℝ) / (((N : ℝ) + 1) ^ 2 * (N - B))) ^ (T * N) ∧
    patternMoment (rateMask fun _ : Fin T × Fin N => ENNReal.ofReal ((B : ℝ) / (N + 1)))
        (rateMask fun _ : Fin T × Fin N => ENNReal.ofReal ((B : ℝ) / N))
      ≤ Real.exp (T * ((B : ℝ) * N / (((N : ℝ) + 1) ^ 2 * (N - B)))) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hBN' : (B : ℝ) < N := by exact_mod_cast hBN
  have hN : (0 : ℝ) < N := hB'.trans hBN'
  have hd : (0 : ℝ) < N - B := by linarith
  have h : patternMoment (rateMask fun _ : Fin T × Fin N => ENNReal.ofReal ((B : ℝ) / (N + 1)))
        (rateMask fun _ : Fin T × Fin N => ENNReal.ofReal ((B : ℝ) / N))
      = (1 + (B : ℝ) / (((N : ℝ) + 1) ^ 2 * (N - B))) ^ (T * N) := by
    rw [patternMoment_eq (q := fun _ : Fin T × Fin N => (B : ℝ) / N)
      (q' := fun _ : Fin T × Fin N => (B : ℝ) / (N + 1)) (fun _ => by positivity)
      (fun _ => (div_lt_one hN).2 hBN') (fun _ => by positivity)
      (fun _ => (div_le_one (by positivity)).2 (by linarith)), Finset.prod_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    congr 2
    have := ratio_rule_term hB' hBN'
    refine mul_left_cancel₀ hN.ne' (this.trans ?_)
    ring
  refine ⟨h, ?_⟩
  rw [h]
  calc (1 + (B : ℝ) / (((N : ℝ) + 1) ^ 2 * (N - B))) ^ (T * N)
      ≤ Real.exp ((B : ℝ) / (((N : ℝ) + 1) ^ 2 * (N - B))) ^ (T * N) := by
        gcongr
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

/-! ### The usual account at order 2 -/

/-- If `P` has the density `f` with respect to `Q`, then `H_ε(P ‖ Q) ≤ (e^(-ε) / 4) ∫ f² dQ`. -/
theorem hockeyStick_le_secondMoment {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {f : Ω → ℝ≥0∞}
    (hf : Measurable f) (ε : ℝ) :
    hockeyStick ε (Q.withDensity f) Q
      ≤ ENNReal.ofReal (Real.exp (-ε) / 4) * ∫⁻ x, f x ^ 2 ∂Q := by
  have hp : ∀ y : ℝ≥0∞, y ≤ ENNReal.ofReal (Real.exp ε) + ENNReal.ofReal (Real.exp (-ε) / 4) * y ^ 2 := by
    intro y
    induction y with
    | top =>
      have : ENNReal.ofReal (Real.exp (-ε) / 4) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
      simp [ENNReal.mul_top this]
    | coe y =>
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg y),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
      have h2 := mul_nonneg (Real.exp_pos (-ε)).le (sq_nonneg ((y : ℝ) - 2 * Real.exp ε))
      have h3 : Real.exp (-ε) * ((y : ℝ) - 2 * Real.exp ε) ^ 2
          = Real.exp (-ε) * (y : ℝ) ^ 2 - 4 * y * (Real.exp ε * Real.exp (-ε))
            + 4 * Real.exp ε * (Real.exp ε * Real.exp (-ε)) := by ring
      rw [h3, h1] at h2
      linarith
  refine iSup₂_le fun S hS => tsub_le_iff_left.2 ?_
  rw [withDensity_apply _ hS]
  calc ∫⁻ x in S, f x ∂Q
      ≤ ∫⁻ x in S, (ENNReal.ofReal (Real.exp ε)
          + ENNReal.ofReal (Real.exp (-ε) / 4) * f x ^ 2) ∂Q := lintegral_mono fun x => hp _
    _ = ENNReal.ofReal (Real.exp ε) * Q S
          + ENNReal.ofReal (Real.exp (-ε) / 4) * ∫⁻ x in S, f x ^ 2 ∂Q := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul _ (hf.pow_const 2)]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- The likelihood ratio of the scalar pair. -/
private noncomputable def stepLR (q : ℝ≥0∞) (σ : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  (1 - q) + q * ENNReal.ofReal (Real.exp (1 * x / (σ ^ 2 : ℝ≥0) - 1 ^ 2 / (2 * (σ ^ 2 : ℝ≥0))))

private lemma measurable_stepLR (q : ℝ≥0∞) (σ : ℝ≥0) : Measurable (stepLR q σ) := by
  unfold stepLR; fun_prop

/-- The density of `N(m, v)` with respect to `N(0, v)`. -/
private lemma gauss_density {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) :
    gaussianReal m v = (gaussianReal 0 v).withDensity
      fun y => ENNReal.ofReal (Real.exp (m * y / v - m ^ 2 / (2 * v))) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The integral of a product over a product law. -/
private lemma lintegral_pi_prod (Q : Measure ℝ) [IsProbabilityMeasure Q] {T : ℕ}
    {f : Fin T → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin T => Q) = ∏ i, ∫⁻ y, f i y ∂Q := by
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun _ : Fin T => Q)
    Finset.univ (fun i x => f i (x i)) (iIndepFun_pi fun i => (hf i).aemeasurable)
    fun i => (hf i).comp (measurable_pi_apply i)
  refine h.trans (Finset.prod_congr rfl fun i _ => ?_)
  have h2 := (measurePreserving_eval (fun _ : Fin T => Q) i).lintegral_comp (hf i)
  exact h2

private lemma pairP_density (q : ℝ≥0∞) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    pairP q 1 σ = (gaussianReal 0 (σ ^ 2)).withDensity (stepLR q σ) := by
  ext S hS
  rw [pairP, mix_apply, gauss_density (pow_ne_zero 2 hσ) 1, withDensity_apply _ hS,
    withDensity_apply _ hS]
  unfold stepLR
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop)]
  simp

private lemma lintegral_exp_gauss (v : ℝ≥0) (a b : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * x + b)) ∂(gaussianReal 0 v)
      = ENNReal.ofReal (Real.exp (v * a ^ 2 / 2 + b)) := by
  have hi : Integrable (fun x => Real.exp (a * x + b)) (gaussianReal 0 v) := by
    simp_rw [Real.exp_add]
    exact (integrable_exp_mul_gaussianReal a).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  have h := mgf_gaussianReal (p := gaussianReal 0 v) (X := id) (μ := 0) (v := v) HasLaw.id a
  simp only [mgf, id] at h
  simp_rw [Real.exp_add]
  rw [integral_mul_const, h]
  simp

private lemma lintegral_stepLR_sq {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∫⁻ x, stepLR (ENNReal.ofReal q) σ x ^ 2 ∂(gaussianReal 0 (σ ^ 2))
      = ENNReal.ofReal (1 + q ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1)) := by
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hq : (0 : ℝ) ≤ 1 - q := by linarith
  have e : ∀ x, stepLR (ENNReal.ofReal q) σ x ^ 2
      = ENNReal.ofReal ((1 - q) ^ 2)
        + (ENNReal.ofReal (2 * (1 - q) * q)
            * ENNReal.ofReal (Real.exp ((1 / (σ : ℝ) ^ 2) * x + -(1 / (2 * (σ : ℝ) ^ 2))))
          + ENNReal.ofReal (q ^ 2)
            * ENNReal.ofReal (Real.exp ((2 / (σ : ℝ) ^ 2) * x + -(1 / (σ : ℝ) ^ 2)))) := by
    intro x
    unfold stepLR
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0, ← ENNReal.ofReal_mul h0,
      ← ENNReal.ofReal_add hq (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have e1 : (1 * x / ((σ ^ 2 : ℝ≥0) : ℝ) - 1 ^ 2 / (2 * ((σ ^ 2 : ℝ≥0) : ℝ)))
        = (1 / (σ : ℝ) ^ 2) * x + -(1 / (2 * (σ : ℝ) ^ 2)) := by push_cast; ring
    have e2 : Real.exp ((2 / (σ : ℝ) ^ 2) * x + -(1 / (σ : ℝ) ^ 2))
        = Real.exp ((1 / (σ : ℝ) ^ 2) * x + -(1 / (2 * (σ : ℝ) ^ 2))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    rw [e1, e2]
    ring
  simp_rw [e]
  rw [lintegral_add_left measurable_const, lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_exp_gauss, lintegral_exp_gauss, lintegral_const, measure_univ, mul_one]
  have e3 : ((σ ^ 2 : ℝ≥0) : ℝ) * (1 / (σ : ℝ) ^ 2) ^ 2 / 2 + -(1 / (2 * (σ : ℝ) ^ 2)) = 0 := by
    push_cast; field_simp; ring
  have e4 : ((σ ^ 2 : ℝ≥0) : ℝ) * (2 / (σ : ℝ) ^ 2) ^ 2 / 2 + -(1 / (σ : ℝ) ^ 2)
      = 1 / (σ : ℝ) ^ 2 := by push_cast; field_simp; ring
  rw [e3, e4, Real.exp_zero, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The density of a product law. -/
private lemma pi_density (Q : Measure ℝ) [IsProbabilityMeasure Q] {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    [IsProbabilityMeasure (Q.withDensity f)] (T : ℕ) :
    (Measure.pi fun _ : Fin T => Q.withDensity f)
      = (Measure.pi fun _ : Fin T => Q).withDensity fun x => ∏ i, f (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : ∀ x : Fin T → ℝ, (univ.pi s).indicator (fun x => ∏ i, f (x i)) x
      = ∏ i, (s i).indicator f (x i) := by
    intro x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) f).symm
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f)).symm
  simp_rw [e]
  rw [lintegral_pi_prod Q (f := fun i => (s i).indicator f) fun i => hf.indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- **The usual account at order 2**, for one public rate `q`, the norm bound 1 and `T` steps. -/
theorem removeCurve_le_order_two {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℕ)
    (ε : ℝ) :
    removeCurve (fun _ => ENNReal.ofReal q) (fun _ => 1) (fun _ => σ) T ε
      ≤ ENNReal.ofReal (Real.exp (-ε) / 4
          * (1 + q ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1)) ^ T) := by
  have hP := SGD.isProbabilityMeasure_pairP (ENNReal.ofReal_le_one.2 h1) 1 σ
  have he : 0 ≤ Real.exp (1 / (σ : ℝ) ^ 2) - 1 := by
    have := Real.one_le_exp (x := 1 / (σ : ℝ) ^ 2) (by positivity)
    linarith
  rw [pairP_density _ hσ] at hP
  unfold removeCurve
  simp_rw [pairP_density _ hσ]
  rw [pi_density _ (measurable_stepLR _ σ) T]
  have hm := measurable_stepLR (ENNReal.ofReal q) σ
  refine (hockeyStick_le_secondMoment _ (by fun_prop) ε).trans_eq ?_
  simp_rw [← Finset.prod_pow]
  rw [lintegral_pi_prod _ (f := fun _ : Fin T => fun x => stepLR (ENNReal.ofReal q) σ x ^ 2)
    fun _ => hm.pow_const 2, lintegral_stepLR_sq h0 h1 hσ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]

/-- The same bound in exponential form. -/
theorem removeCurve_le_exp {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℕ)
    (ε : ℝ) :
    removeCurve (fun _ => ENNReal.ofReal q) (fun _ => 1) (fun _ => σ) T ε
      ≤ ENNReal.ofReal (Real.exp (T * (q ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1)) - ε) / 4) := by
  refine (removeCurve_le_order_two h0 h1 hσ T ε).trans (ENNReal.ofReal_le_ofReal ?_)
  have he : 0 ≤ Real.exp (1 / (σ : ℝ) ^ 2) - 1 := by
    have := Real.one_le_exp (x := 1 / (σ : ℝ) ^ 2) (by positivity)
    linarith
  have h2 : (1 + q ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1)) ^ T
      ≤ Real.exp (T * (q ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1))) := by
    rw [Real.exp_nat_mul]
    gcongr
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc _ ≤ Real.exp (-ε) / 4 * Real.exp (T * (q ^ 2 * (Real.exp (1 / (σ : ℝ) ^ 2) - 1))) := by
        gcongr
    _ = _ := by rw [Real.exp_sub, Real.exp_neg]; ring

private lemma account_number (x : ℝ) (hx : x ≤ 172 / 1000 - 3) : Real.exp x / 4 ≤ 15 / 1000 := by
  have h3 : (2.718 : ℝ) ^ 3 ≤ Real.exp 3 := by
    have h := Real.exp_one_gt_d9.le
    calc (2.718 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (914 / 1000 : ℝ) ^ 2 ≤ Real.exp (-(172 / 1000)) := by
    have h := Real.add_one_le_exp (-(86 / 1000) : ℝ)
    calc (914 / 1000 : ℝ) ^ 2 ≤ Real.exp (-(86 / 1000)) ^ 2 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : (100 / 6 : ℝ) ≤ Real.exp (-x) := by
    calc (100 / 6 : ℝ) ≤ 2.718 ^ 3 * (914 / 1000) ^ 2 := by norm_num
      _ ≤ Real.exp 3 * Real.exp (-(172 / 1000)) := by gcongr
      _ = Real.exp (3 + -(172 / 1000)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h6 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

/-- The usual account for the rate `1/100`, the noise `σ = 1` and 1000 steps, at `ε = 3`: at most
`0.015`. -/
theorem removeCurve_example :
    removeCurve (fun _ => ((100 : ℕ) : ℝ≥0∞)⁻¹) (fun _ => 1) (fun _ => 1) 1000 3
      ≤ ENNReal.ofReal (15 / 1000) := by
  have e : ((100 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 100) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [e]
  refine (removeCurve_le_exp (by norm_num) (by norm_num) one_ne_zero 1000 3).trans
    (ENNReal.ofReal_le_ofReal (account_number _ ?_))
  have h := Real.exp_one_lt_d9.le
  have e1 : (1 : ℝ) / ((1 : ℝ≥0) : ℝ) ^ 2 = 1 := by simp
  rw [e1]
  push_cast
  linarith

/-! ### The two rules: examples, the valid account and the repair -/

section Rules
variable {U : Type*} [Fintype U] [DecidableEq U]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **An example for the loader rule**: `B = 10000`, `10⁶ + 1` records against `10⁶` records, `σ = 1`, `1000` steps, `ε = 3`. The rate of
the smaller data set is `1/100`. The divergence is at least `0.91` in both directions. The usual account for this rate, this noise and this
number of steps is at most `0.015`. -/
theorem loader_example {e : E} (he : ‖e‖ = 1) {D' : Finset U} {x : U} (hx : x ∈ D')
    (hcard : D'.card = 1000001) :
    ENNReal.ofReal (91 / 100)
        ≤ hockeyStick 3
          (ruleRun (loaderRate 10000) 1 (jumpGrad e x) (measurable_jumpGrad e x) 1000 (D'.erase x))
          (ruleRun (loaderRate 10000) 1 (jumpGrad e x) (measurable_jumpGrad e x) 1000 D') ∧
      ENNReal.ofReal (91 / 100)
        ≤ hockeyStick 3
          (ruleRun (loaderRate 10000) 1 (jumpGrad e x) (measurable_jumpGrad e x) 1000 D')
          (ruleRun (loaderRate 10000) 1 (jumpGrad e x) (measurable_jumpGrad e x) 1000 (D'.erase x)) ∧
      removeCurve (fun _ => loaderRate 10000 (D'.erase x).card) (fun _ => 1) (fun _ => 1) 1000 3
        ≤ ENNReal.ofReal (15 / 1000) := by
  have h := loader_jump_ge (m := 100) (B := 10000) (by norm_num) (by norm_num) 1 1000 he hx
    (hcard.trans (by norm_num)) 3
  have hb := ENNReal.ofReal_le_ofReal jumpBound_example
  have hc : (D'.erase x).card = 100 * 10000 := by rw [Finset.card_erase_of_mem hx, hcard]
  refine ⟨hb.trans h.1, hb.trans h.2, ?_⟩
  rw [hc, loaderRate_mul (by norm_num)]
  exact removeCurve_example

/-- **An example with the full batch, one step**: `B = 1000`, `σ = 1`, `ε = 1`. For `1000` records the rate is `1`; for `1001` records it is
`1/2`. The divergence is at least `0.94` in both directions. -/
theorem loader_fullBatch_example {e : E} (he : ‖e‖ = 1) {D' : Finset U} {x : U} (hx : x ∈ D')
    (hcard : D'.card = 1001) :
    loaderRate 1000 (D'.erase x).card = 1 ∧ loaderRate 1000 D'.card = 2⁻¹ ∧
      ENNReal.ofReal (94 / 100)
        ≤ hockeyStick 1
          (ruleRun (loaderRate 1000) 1 (jumpGrad e x) (measurable_jumpGrad e x) 1 (D'.erase x))
          (ruleRun (loaderRate 1000) 1 (jumpGrad e x) (measurable_jumpGrad e x) 1 D') ∧
      ENNReal.ofReal (94 / 100)
        ≤ hockeyStick 1
          (ruleRun (loaderRate 1000) 1 (jumpGrad e x) (measurable_jumpGrad e x) 1 D')
          (ruleRun (loaderRate 1000) 1 (jumpGrad e x) (measurable_jumpGrad e x) 1 (D'.erase x)) := by
  have h := loader_jump_ge (m := 1) (B := 1000) one_pos (by norm_num) 1 1 he hx
    (hcard.trans (by norm_num)) 1
  have hb := ENNReal.ofReal_le_ofReal jumpBound_fullBatch
  have hc : (D'.erase x).card = 1 * 1000 := by rw [Finset.card_erase_of_mem hx, hcard]
  refine ⟨?_, ?_, hb.trans h.1, hb.trans h.2⟩
  · rw [hc, loaderRate_mul (by norm_num)]; simp
  · rw [hcard, show 1001 = 1 * 1000 + 1 by norm_num, loaderRate_mul_add_one (by norm_num)]
    norm_num

/-- **A valid account for a rate that is a function of the number of records**, for `T` adaptive steps, in both directions. The rate is
`ρ N'` with `x` and `ρ N` without `x`. The pair contains the sampling pattern of the other records. -/
theorem dominates_ruleRun {ρ : ℕ → ℝ≥0∞} {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ}
    {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ)
    (D : Finset U) {x : U} (hx : x ∈ D) (hρ' : ρ D.card ≤ 1) (hρ : ρ (D.erase x).card ≤ 1)
    (hC : ∀ t h, ‖g t h x‖ ≤ C) :
    Dominates
        (Measure.pi fun _ : Fin T => (rateMask fun _ : {u // u ∈ D.erase x} => ρ D.card).prod
          (pairP (ρ D.card) C σ))
        (Measure.pi fun _ : Fin T => (rateMask fun _ : {u // u ∈ D.erase x} => ρ (D.erase x).card).prod
          (gaussianReal 0 (σ ^ 2)))
        (ruleRun ρ σ g hg T D) (ruleRun ρ σ g hg T (D.erase x)) ∧
      Dominates
        (Measure.pi fun _ : Fin T => (rateMask fun _ : {u // u ∈ D.erase x} => ρ (D.erase x).card).prod
          (gaussianReal 0 (σ ^ 2)))
        (Measure.pi fun _ : Fin T => (rateMask fun _ : {u // u ∈ D.erase x} => ρ D.card).prod
          (pairP (ρ D.card) C σ))
        (ruleRun ρ σ g hg T (D.erase x)) (ruleRun ρ σ g hg T D) :=
  dominates_rateRun (r := fun _ _ => ρ (D.erase x).card) (r' := fun _ _ => ρ D.card)
    (fun _ _ => hρ) (fun _ _ => hρ') (σ := fun _ => σ) (fun _ => hσ) (C := fun _ => C) hg T D hx hC

/-- **The repair: a public rate.** If the rate does not depend on the data set, the usual curve bounds both directions, for `ε ≥ 0`. The number
of steps `T`, the noise `σ` and the rule `g` are the same in both runs by the type of `ruleRun`. A divisor is not in the model; a
public divisor is post-processing. -/
theorem ruleRun_public {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ}
    {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ)
    (D : Finset U) {x : U} (hx : x ∈ D) (hC : ∀ t h, ‖g t h x‖ ≤ C) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (ruleRun (fun _ => q) σ g hg T D) (ruleRun (fun _ => q) σ g hg T (D.erase x))
        ≤ removeCurve (fun _ => q) (fun _ => C) (fun _ => σ) T ε ∧
      hockeyStick ε (ruleRun (fun _ => q) σ g hg T (D.erase x)) (ruleRun (fun _ => q) σ g hg T D)
        ≤ removeCurve (fun _ => q) (fun _ => C) (fun _ => σ) T ε :=
  dpsgd_one_direction (fun _ => hq) (fun _ => hσ) hg T D hx hC hε

end Rules

end DPLean.PrivateRate
