import DPLean.Sampling.BinomialTVRatio
import DPLean.OneDirection.ImpliedGDP
import DPLean.OneDirection.RandomShift

/-!
# Two-level sampling: an inequality for one record fails for a choice of the other gradients

## The setting

Training uses two levels of sampling. A client (a hospital) takes part in a step with the probability `h`. If it takes part, each of
its `K` records (patients) is sampled with the probability `u`. The sum of the sampled gradients gets Gaussian noise with the standard
deviation `σ`. Each gradient has a norm of at most `1`. For the privacy of one record, the two outputs are

* `X = B (S + b v) + σ Z` (with the target record) and `Y = B S + σ Z` (without the target record),

where `B` is `Bernoulli(h)`, `b` is `Bernoulli(u)`, `S` is the sum of the sampled gradients of the other `K - 1` records, `v` is the
target gradient and `Z` is standard normal. In this file all gradients are real numbers, `v = 1`, and each other record of the client
(a co-record) has the same gradient `c`. The parameter `n` is `K - 1`. `B` and the sampling of the co-records have the same law in
both outputs.

Theorem 4.1 of arXiv 2205.01556 (version 1, May 2022) gives an upper bound `δ_paper(ε)` for this experiment. The paper writes `p` for
`h`, `q` for `u` and `C` for the clip norm. The step in question is Equation (27) in its Appendix A.1. It replaces the centres of the
conditional Gaussian laws by aligned centres of the largest permitted size. This replacement does not keep the upper bound.

## The results

* `clientFirstWith`, `clientFirstWithout`: the two output laws as mixtures of normal laws.
* `clientFirstWith_real_Ioi`, `clientFirstWithout_real_Ioi`: the probability of a half-line is the mean of values of `Phi`.
* `clientFirstPaperDelta`: the expression of Theorem 4.1, as the referee report of this project states it. The integrand is
  `clientFirstGap`.
* `hockeyStick_clientFirst_one`: this expression is the hockey-stick value of the pair with co-record gradients `c = 1`.
* `clientFirstPaperDelta_lt`: for `K = 30`, `h = u = 1/10`, `σ = 1`, `ε = 1/10` the expression is below `0.000279`.
* `clientFirst_gain_gt`: for the same parameters, co-record gradients `3/8` and the event `{x > 3}`,
  `P[X > 3] - e^ε P[Y > 3] > 0.00094`.
* `clientFirstPaperDelta_lt_hockeyStick`, `clientFirst_values`: **the inequality of Theorem 4.1 as printed fails for these
  parameters**: `p = q = 1/10`, `30` records in the client, `C = σ = 1`, `ε = 1/10`.
* `hockeyStick_clientFirst_one_lt`: for these parameters, co-record gradients `3/8` give a larger hockey-stick value (remove
  direction) than co-record gradients `1`. So in this example full aligned gradients do not give the largest value. The theorem
  compares these two choices only. It does not give the best size of the co-record gradients.
* `Phi_series_alternating`: for `x ≥ 0` the partial sums of the power series of `Phi` are lower and upper bounds in turn. Symmetry
  gives the bounds for negative arguments.

## The proof

The upper bound: drop the last negative term, use `e^{1/10} > 1.105`, and collect the terms with equal means. The positive part of a sum
is at most the sum of the positive parts, and each density has the integral `1`. A finite sum of rational numbers remains.

The lower bound: the gain of `{x > 3}` is `0.01 A - 0.1 (e^{1/10} - 0.9) B - 0.9 (e^{1/10} - 1) Phi (-3)`, where `A` and `B` are the
binomial means of `Phi (3 j / 8 - 2)` and `Phi (3 j / 8 - 3)`. Use `e^{1/10} < 1.1052`. For `j ≤ 10` the values of `Phi` have rational
bounds from the power series with `18` or `19` terms. For `j ≥ 11` the bounds `0` and `1` are sufficient.

## Limits

* The example is a choice of gradients inside the clipping bound. A scalar linear loss gives these gradients. It is one training step.
  This file does not treat the training algorithm; it starts from the two mixtures.
* The result is about the printed inequality at these parameters. It does not say how large the error is at other parameters, and it does
  not give a corrected bound. (`DPLean.Sampling.TwoLevelPatient` has a bound that is valid for all gradients: `h δ_u(ε)`, about
  `0.00185` for these parameters.)
* The definition of `clientFirstPaperDelta` follows the referee report. The report substitutes the parameters into the theorem, with
  `ε' = log (1 + 100 (e^ε - 1))` in Equation (5), and it also evaluated Equations (6) and (7): the value is about `0.000161`.
* According to the report, Theorem 5.2 of the paper (the upper bound with a released client) stays valid: direct conditioning on the
  indicator of the client and on the sampled other records gives it, without Equation (27). This file does not prove it.
* A later audit (`reviews/codex_scan7_lean_audit_b4.md`) compared this file with the paper (version 1 of 3 May 2022, the only
  version), symbol by symbol. Its result: the integral `clientFirstPaperDelta` is equal to the printed bound; each modelling choice
  agrees with the paper; no hypothesis of Theorem 4.1 excludes the example.

## Earlier work

arXiv 2205.01556, Theorem 4.1, Theorem 5.2 and Appendix A.1. The example is from the referee report `reviews/codex_scan6_sampling_check.md`,
Section A3. The report did not find an earlier note of this.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

/-! ### Part A: the two output laws -/

/-- The law of `X = B (S + b) + σ Z`, the output with the target record. Here `n = K - 1` is the number of the other records of the
client, `h` is the rate of the client, `u` is the rate of a record, each other record has the gradient `c`, and the target record has
the gradient `1`. The number of the sampled other records has the law `Binomial(n, u)`, so `S = c j` with the probability
`binomWeight n u j`. -/
noncomputable def clientFirstWith (n : ℕ) (h u : ℝ) (σ : ℝ≥0) (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - h) • gaussianReal 0 (σ ^ 2)
    + ∑ j : Fin (n + 1), (ENNReal.ofReal (h * (binomWeight n u j * (1 - u))) • gaussianReal (c * (j : ℕ)) (σ ^ 2)
      + ENNReal.ofReal (h * (binomWeight n u j * u)) • gaussianReal (c * (j : ℕ) + 1) (σ ^ 2))

/-- The law of `Y = B S + σ Z`, the output without the target record. The parameters are those of `clientFirstWith`. -/
noncomputable def clientFirstWithout (n : ℕ) (h u : ℝ) (σ : ℝ≥0) (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - h) • gaussianReal 0 (σ ^ 2)
    + ∑ j : Fin (n + 1), ENNReal.ofReal (h * binomWeight n u j) • gaussianReal (c * (j : ℕ)) (σ ^ 2)

section Model

variable {n : ℕ} {h u : ℝ} {σ : ℝ≥0}

private lemma weights_nonneg (hh0 : 0 ≤ h) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (j : Fin (n + 1)) :
    0 ≤ h * (binomWeight n u j * (1 - u)) ∧ 0 ≤ h * (binomWeight n u j * u) ∧ 0 ≤ h * binomWeight n u j := by
  have hw := binomWeight_nonneg_of_mem hu0 hu1 j
  have : 0 ≤ 1 - u := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> positivity

/-- The probability of an event under the law with the target record. -/
theorem clientFirstWith_real (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (c : ℝ) (A : Set ℝ) :
    (clientFirstWith n h u σ c).real A = (1 - h) * (gaussianReal 0 (σ ^ 2)).real A
      + h * ∑ j : Fin (n + 1), binomWeight n u j * ((1 - u) * (gaussianReal (c * (j : ℕ)) (σ ^ 2)).real A
        + u * (gaussianReal (c * (j : ℕ) + 1) (σ ^ 2)).real A) := by
  have hw := weights_nonneg (n := n) hh0 hu0 hu1
  simp only [clientFirstWith, measureReal_def, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (ENNReal.sum_ne_top.2 fun j _ => by finiteness),
    ENNReal.toReal_sum fun j _ => by finiteness, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw j).1,
    ENNReal.toReal_ofReal (hw j).2.1]
  ring

/-- The probability of an event under the law without the target record. -/
theorem clientFirstWithout_real (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (c : ℝ) (A : Set ℝ) :
    (clientFirstWithout n h u σ c).real A = (1 - h) * (gaussianReal 0 (σ ^ 2)).real A
      + h * ∑ j : Fin (n + 1), binomWeight n u j * (gaussianReal (c * (j : ℕ)) (σ ^ 2)).real A := by
  have hw := weights_nonneg (n := n) hh0 hu0 hu1
  simp only [clientFirstWithout, measureReal_def, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (ENNReal.sum_ne_top.2 fun j _ => by finiteness),
    ENNReal.toReal_sum fun j _ => by finiteness, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw j).2.2]
  ring

/-- The law with the target record is a probability measure. -/
theorem isProbabilityMeasure_clientFirstWith (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (c : ℝ) :
    IsProbabilityMeasure (clientFirstWith n h u σ c) := by
  have e := clientFirstWith_real (n := n) (σ := σ) hh0 hh1 hu0 hu1 c Set.univ
  simp only [probReal_univ, mul_one, sub_add_cancel, sum_binomWeight] at e
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 e⟩

/-- The law without the target record is a probability measure. -/
theorem isProbabilityMeasure_clientFirstWithout (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (c : ℝ) :
    IsProbabilityMeasure (clientFirstWithout n h u σ c) := by
  have e := clientFirstWithout_real (n := n) (σ := σ) hh0 hh1 hu0 hu1 c Set.univ
  simp only [probReal_univ, mul_one, sub_add_cancel, sum_binomWeight] at e
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 e⟩

/-- The probability of a half-line under `N(m, σ²)`. -/
private lemma gaussianReal_sq_real_Ioi (hσ : 0 < σ) (m τ : ℝ) :
    (gaussianReal m (σ ^ 2)).real (Set.Ioi τ) = Phi ((m - τ) / σ) := by
  have hσ' : (0 : ℝ) < σ := hσ
  have e : (gaussianReal (m / σ) 1).map (fun x => (σ : ℝ) * x) = gaussianReal m (σ ^ 2) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · field_simp
    · ext; simp
  have hS : (fun x : ℝ => (σ : ℝ) * x) ⁻¹' Set.Ioi τ = Set.Ioi (τ / σ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi]
    rw [div_lt_iff₀' hσ']
  rw [← e, map_measureReal_apply (by fun_prop) measurableSet_Ioi, hS, gaussianReal_real_Ioi, sub_div]

/-- **A half-line, with the target record.** `P[X > τ]` is the mean of values of `Phi`. -/
theorem clientFirstWith_real_Ioi (hσ : 0 < σ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (c τ : ℝ) :
    (clientFirstWith n h u σ c).real (Set.Ioi τ) = (1 - h) * Phi (-τ / σ)
      + h * ∑ j : Fin (n + 1), binomWeight n u j * ((1 - u) * Phi ((c * (j : ℕ) - τ) / σ)
        + u * Phi ((c * (j : ℕ) + 1 - τ) / σ)) := by
  rw [clientFirstWith_real hh0 hh1 hu0 hu1]
  simp only [gaussianReal_sq_real_Ioi hσ, zero_sub]

/-- **A half-line, without the target record.** `P[Y > τ]` is the mean of values of `Phi`. -/
theorem clientFirstWithout_real_Ioi (hσ : 0 < σ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (c τ : ℝ) :
    (clientFirstWithout n h u σ c).real (Set.Ioi τ) = (1 - h) * Phi (-τ / σ)
      + h * ∑ j : Fin (n + 1), binomWeight n u j * Phi ((c * (j : ℕ) - τ) / σ) := by
  rw [clientFirstWithout_real hh0 hh1 hu0 hu1]
  simp only [gaussianReal_sq_real_Ioi hσ, zero_sub]

end Model

/-! ### Part B: the expression of Theorem 4.1 -/

/-- The integrand of the expression of Theorem 4.1 before the positive part, with `t = e^ε`:
`h u ∑ w_j φ(x - j - 1) - h (t - (1 - u)) ∑ w_j φ(x - j) - (1 - h) (t - 1) φ(x)`, where `φ` is the density of `N(0, σ²)`. -/
noncomputable def clientFirstGap (n : ℕ) (h u : ℝ) (σ : ℝ≥0) (t x : ℝ) : ℝ :=
  h * u * ∑ j : Fin (n + 1), binomWeight n u j * gaussianPDFReal ((j : ℕ) + 1) (σ ^ 2) x
    - h * (t - (1 - u)) * ∑ j : Fin (n + 1), binomWeight n u j * gaussianPDFReal (j : ℕ) (σ ^ 2) x
    - (1 - h) * (t - 1) * gaussianPDFReal 0 (σ ^ 2) x

/-- The value `δ_paper(ε)` that Theorem 4.1 of arXiv 2205.01556 gives for the clip norm `1`, as the referee report states it: the
integral of the positive part of `clientFirstGap` at `t = e^ε`. -/
noncomputable def clientFirstPaperDelta (n : ℕ) (h u : ℝ) (σ : ℝ≥0) (ε : ℝ) : ℝ :=
  ∫ x, max (clientFirstGap n h u σ (Real.exp ε) x) 0

section Paper

variable {n : ℕ} {h u : ℝ} {σ : ℝ≥0}

private lemma integrable_clientFirstGap (t : ℝ) : Integrable (clientFirstGap n h u σ t) := by
  unfold clientFirstGap
  have hs : ∀ m : Fin (n + 1) → ℝ, Integrable fun x => ∑ j, binomWeight n u j * gaussianPDFReal (m j) (σ ^ 2) x := fun m =>
    integrable_finsetSum _ fun j _ => (integrable_gaussianPDFReal _ _).const_mul _
  exact (((hs _).const_mul _).sub ((hs _).const_mul _)).sub ((integrable_gaussianPDFReal _ _).const_mul _)

private lemma measurable_clientFirstGap (t : ℝ) : Measurable (clientFirstGap n h u σ t) := by
  unfold clientFirstGap
  have hs : ∀ m : Fin (n + 1) → ℝ, Measurable fun x => ∑ j, binomWeight n u j * gaussianPDFReal (m j) (σ ^ 2) x := fun m =>
    Finset.measurable_fun_sum _ fun j _ => (measurable_gaussianPDFReal _ _).const_mul _
  exact (((hs _).const_mul _).sub ((hs _).const_mul _)).sub ((measurable_gaussianPDFReal _ _).const_mul _)

private lemma gaussianReal_real_eq (hσ : 0 < σ) (m : ℝ) (A : Set ℝ) :
    (gaussianReal m (σ ^ 2)).real A = ∫ x in A, gaussianPDFReal m (σ ^ 2) x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ (pow_pos hσ 2).ne',
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]

/-- For co-record gradients of size `1` the integral of `clientFirstGap` over an event is the gain of the event. -/
private lemma setIntegral_clientFirstGap (hσ : 0 < σ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : ℝ)
    (A : Set ℝ) :
    ∫ x in A, clientFirstGap n h u σ t x
      = (clientFirstWith n h u σ 1).real A - t * (clientFirstWithout n h u σ 1).real A := by
  have hi : ∀ m, IntegrableOn (gaussianPDFReal m (σ ^ 2)) A := fun m => (integrable_gaussianPDFReal _ _).integrableOn
  have hs : ∀ m : Fin (n + 1) → ℝ, IntegrableOn (fun x => ∑ j, binomWeight n u j * gaussianPDFReal (m j) (σ ^ 2) x) A := fun m =>
    integrable_finsetSum _ fun j _ => (hi _).const_mul _
  have hS : ∀ m : Fin (n + 1) → ℝ, ∫ x in A, ∑ j, binomWeight n u j * gaussianPDFReal (m j) (σ ^ 2) x
      = ∑ j, binomWeight n u j * (gaussianReal (m j) (σ ^ 2)).real A := fun m => by
    rw [integral_finsetSum _ fun j _ => (hi _).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, gaussianReal_real_eq hσ]
  have i1 := (hs fun j => (j : ℕ) + 1).const_mul (h * u)
  have i2 := (hs fun j => (j : ℕ)).const_mul (h * (t - (1 - u)))
  have i12 : IntegrableOn (fun x => h * u * ∑ j : Fin (n + 1), binomWeight n u j * gaussianPDFReal ((j : ℕ) + 1) (σ ^ 2) x
      - h * (t - (1 - u)) * ∑ j : Fin (n + 1), binomWeight n u j * gaussianPDFReal (j : ℕ) (σ ^ 2) x) A := i1.sub i2
  unfold clientFirstGap
  rw [integral_sub i12 ((hi 0).const_mul _), integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, hS, hS,
    ← gaussianReal_real_eq hσ, clientFirstWith_real hh0 hh1 hu0 hu1, clientFirstWithout_real hh0 hh1 hu0 hu1]
  simp only [one_mul, mul_add, Finset.sum_add_distrib]
  have e : ∀ (a : ℝ) (f : Fin (n + 1) → ℝ), ∑ j, binomWeight n u j * (a * f j) = a * ∑ j, binomWeight n u j * f j := fun a f => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, e]
  ring

private lemma ofReal_gain_le_hockeyStick {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] (ε : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) : ENNReal.ofReal (P.real A - Real.exp ε * Q.real A) ≤ hockeyStick ε P Q := by
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (Real.exp_pos ε).le, ofReal_measureReal, ofReal_measureReal]
  exact le_iSup₂ (f := fun (S : Set ℝ) (_ : MeasurableSet S) => P S - ENNReal.ofReal (Real.exp ε) * Q S) A hA

/-- **The meaning of the expression.** It is the hockey-stick value of the pair in which each co-record gradient is `1`, that is, all
co-record gradients have the full size and the direction of the target gradient. -/
theorem hockeyStick_clientFirst_one (hσ : 0 < σ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ε : ℝ) :
    hockeyStick ε (clientFirstWith n h u σ 1) (clientFirstWithout n h u σ 1)
      = ENNReal.ofReal (clientFirstPaperDelta n h u σ ε) := by
  have := isProbabilityMeasure_clientFirstWith (n := n) (σ := σ) hh0 hh1 hu0 hu1 1
  have := isProbabilityMeasure_clientFirstWithout (n := n) (σ := σ) hh0 hh1 hu0 hu1 1
  have hint := integrable_clientFirstGap (n := n) (h := h) (u := u) (σ := σ) (Real.exp ε)
  have hm := measurable_clientFirstGap (n := n) (h := h) (u := u) (σ := σ) (Real.exp ε)
  refine le_antisymm (iSup₂_le fun A hA => ?_) ?_
  · rw [← ofReal_measureReal (μ := clientFirstWith n h u σ 1), ← ofReal_measureReal (μ := clientFirstWithout n h u σ 1),
      ← ENNReal.ofReal_mul (Real.exp_pos ε).le, ← ENNReal.ofReal_sub _ (by positivity),
      ← setIntegral_clientFirstGap hσ hh0 hh1 hu0 hu1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ x in A, clientFirstGap n h u σ (Real.exp ε) x
        ≤ ∫ x in A, max (clientFirstGap n h u σ (Real.exp ε) x) 0 :=
          integral_mono hint.integrableOn hint.pos_part.integrableOn fun x => le_max_left _ _
      _ ≤ _ := setIntegral_le_integral hint.pos_part (ae_of_all _ fun x => le_max_right _ _)
  · have hA : MeasurableSet {x | 0 < clientFirstGap n h u σ (Real.exp ε) x} := measurableSet_lt measurable_const hm
    refine le_trans (le_of_eq ?_) (ofReal_gain_le_hockeyStick ε hA)
    rw [← setIntegral_clientFirstGap hσ hh0 hh1 hu0 hu1, clientFirstPaperDelta, ← integral_indicator hA]
    congr 2
    funext x
    by_cases hx : 0 < clientFirstGap n h u σ (Real.exp ε) x
    · rw [Set.indicator_of_mem (by exact hx), max_eq_left hx.le]
    · rw [Set.indicator_of_notMem (by exact hx), max_eq_right (not_lt.1 hx)]

end Paper

/-- `t = e^{1/10}` is between `1.105` and `1.1052`. -/
private lemma exp_tenth : 1.105 < Real.exp (1 / 10) ∧ Real.exp (1 / 10) < 1.1052 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) 4
  have h3 := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num) (by norm_num : 0 < 4)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2 h3
  exact ⟨by linarith, by linarith⟩

/-- The weights for `29` co-records and the rate `1/10`, with an index in `ℕ`. -/
private noncomputable def wt (j : ℕ) : ℝ := (Nat.choose 29 j : ℝ) * (1 / 10) ^ j * (1 - 1 / 10) ^ (29 - j)

private lemma wt_nonneg (j : ℕ) : 0 ≤ wt j := by unfold wt; positivity

private lemma sum_wt (f : ℕ → ℝ) : ∑ j : Fin (29 + 1), binomWeight 29 (1 / 10) j * f j = ∑ j ∈ range 30, wt j * f j :=
  Fin.sum_univ_eq_sum_range (fun j => wt j * f j) 30

/-- The coefficient of the density of `N(j, 1)` after the last term is dropped and `t` is replaced by `1.105`. -/
private noncomputable def coef : ℕ → ℝ
  | 0 => -0.0205 * wt 0
  | j + 1 => 0.01 * wt j - 0.0205 * wt (j + 1)

/-- The rational sum of the referee report. -/
private lemma sum_coef : ∑ j ∈ range 31, max (coef j) 0 < 0.000279 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coef, wt]
  norm_num [Nat.choose, max_def]

private lemma gap_le (x : ℝ) : max (clientFirstGap 29 (1 / 10) (1 / 10) 1 (Real.exp (1 / 10)) x) 0
    ≤ ∑ j ∈ range 31, max (coef j) 0 * gaussianPDFReal (j : ℕ) 1 x := by
  have hφ : ∀ m, 0 ≤ gaussianPDFReal m 1 x := fun m => gaussianPDFReal_nonneg _ _ _
  refine max_le ?_ (Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) (hφ _))
  have ht := exp_tenth.1
  have hS : 0 ≤ ∑ j ∈ range 30, wt j * gaussianPDFReal (j : ℕ) 1 x := Finset.sum_nonneg fun j _ => mul_nonneg (wt_nonneg _) (hφ _)
  have e : ∑ j ∈ range 31, coef j * gaussianPDFReal (j : ℕ) 1 x
      = 0.01 * ∑ j ∈ range 30, wt j * gaussianPDFReal ((j : ℕ) + 1) 1 x
        - 0.0205 * ∑ j ∈ range 30, wt j * gaussianPDFReal (j : ℕ) 1 x := by
    have h30 : wt 30 = 0 := by simp [wt, Nat.choose]
    have h1 : ∑ j ∈ range 30, wt j * gaussianPDFReal (j : ℕ) 1 x = ∑ j ∈ range 31, wt j * gaussianPDFReal (j : ℕ) 1 x := by
      rw [Finset.sum_range_succ _ 30, h30, zero_mul, add_zero]
    rw [h1, Finset.sum_range_succ' _ 30, Finset.sum_range_succ' _ 30, mul_add, Finset.mul_sum, Finset.mul_sum, ← sub_sub,
      ← Finset.sum_sub_distrib]
    simp only [coef, Nat.cast_add, Nat.cast_one]
    rw [sub_eq_add_neg]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  calc clientFirstGap 29 (1 / 10) (1 / 10) 1 (Real.exp (1 / 10)) x ≤ ∑ j ∈ range 31, coef j * gaussianPDFReal (j : ℕ) 1 x := by
        rw [e, clientFirstGap, one_pow, sum_wt fun j => gaussianPDFReal ((j : ℕ) + 1) 1 x, sum_wt fun j => gaussianPDFReal (j : ℕ) 1 x]
        nlinarith [mul_nonneg (sub_nonneg.2 ht.le) hS, mul_nonneg (sub_nonneg.2 ht.le) (hφ 0), hφ 0]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hφ _)

/-- **The expression of Theorem 4.1 is below `0.000279`** for `30` records (`29` co-records), `h = u = 1/10`, `σ = 1`, `ε = 1/10`. -/
theorem clientFirstPaperDelta_lt : clientFirstPaperDelta 29 (1 / 10) (1 / 10) 1 (1 / 10) < 0.000279 := by
  have hi : ∀ j ∈ range 31, Integrable fun x => max (coef j) 0 * gaussianPDFReal (j : ℕ) 1 x := fun j _ =>
    (integrable_gaussianPDFReal _ _).const_mul _
  refine lt_of_le_of_lt ?_ sum_coef
  refine (integral_mono (integrable_clientFirstGap _).pos_part (integrable_finsetSum _ hi) gap_le).trans (le_of_eq ?_)
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]

/-! ### Part C: bounds for `Phi` at rational points -/

/-- The partial sums of the series of `e^{-y}` are alternately below and above `e^{-y}` for `y ≥ 0`. -/
private lemma exp_neg_alternating (n : ℕ) : ∀ y : ℝ, 0 ≤ y →
    0 ≤ (-1) ^ n * (Real.exp (-y) - ∑ i ∈ range n, (-1) ^ i * y ^ i / (i.factorial : ℝ)) := by
  induction n with
  | zero => intro y _; simpa using (Real.exp_pos (-y)).le
  | succ n ih =>
    intro y hy
    set F : ℝ → ℝ := fun y => (-1) ^ (n + 1) * (Real.exp (-y) - ∑ i ∈ range (n + 1), (-1) ^ i * y ^ i / (i.factorial : ℝ)) with hF
    have hd : ∀ y, HasDerivAt F ((-1) ^ n * (Real.exp (-y) - ∑ i ∈ range n, (-1) ^ i * y ^ i / (i.factorial : ℝ))) y := fun y => by
      have h1 : HasDerivAt (fun y : ℝ => ∑ i ∈ range (n + 1), (-1) ^ i * y ^ i / (i.factorial : ℝ))
          (∑ i ∈ range (n + 1), (-1) ^ i * (i * y ^ (i - 1)) / (i.factorial : ℝ)) y :=
        HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pow i y).const_mul _).div_const _
      have h2 := (((hasDerivAt_neg y).exp).sub h1).const_mul ((-1 : ℝ) ^ (n + 1))
      refine h2.congr_deriv ?_
      have e : ∑ i ∈ range (n + 1), (-1) ^ i * (i * y ^ (i - 1)) / (i.factorial : ℝ)
          = -∑ i ∈ range n, (-1) ^ i * y ^ i / (i.factorial : ℝ) := by
        rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.factorial_succ]
        push_cast
        have : (i.factorial : ℝ) ≠ 0 := by positivity
        have : (i : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [e]
      ring
    have hmono : MonotoneOn F (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [(hd y).deriv]
      rw [interior_Ici] at hy
      exact ih y (le_of_lt hy)
    have h0 : F 0 = 0 := by
      simp only [hF]
      rw [Finset.sum_range_succ']
      simp
    calc (0 : ℝ) = F 0 := h0.symm
      _ ≤ F y := hmono (by simp) hy hy

/-- The partial sum with `n` terms of the series of `∫ s in 0..x, e^{-s²/2}`. -/
noncomputable def gaussSeries (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (-1) ^ i * x ^ (2 * i + 1) / (2 ^ i * (i.factorial : ℝ) * (2 * i + 1))

/-- **The series of `Phi` with alternating bounds.** For `x ≥ 0` a partial sum with an even number of terms is a lower bound, and a
partial sum with an odd number of terms is an upper bound. -/
theorem Phi_series_alternating (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1) ^ n * (Phi x - 1 / 2 - (√(2 * Real.pi))⁻¹ * gaussSeries n x) := by
  set κ := (√(2 * Real.pi))⁻¹ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set F : ℝ → ℝ := fun x => (-1) ^ n * (Phi x - 1 / 2 - κ * gaussSeries n x) with hF
  have hd : ∀ y, HasDerivAt F (κ * ((-1) ^ n * (Real.exp (-(y ^ 2 / 2))
      - ∑ i ∈ range n, (-1) ^ i * (y ^ 2 / 2) ^ i / (i.factorial : ℝ)))) y := fun y => by
    have h1 : HasDerivAt (gaussSeries n) (∑ i ∈ range n, (-1) ^ i * (y ^ 2 / 2) ^ i / (i.factorial : ℝ)) y := by
      unfold gaussSeries
      refine HasDerivAt.fun_sum fun i _ => ?_
      refine (((hasDerivAt_pow (2 * i + 1) y).const_mul _).div_const _).congr_deriv ?_
      have : (i.factorial : ℝ) ≠ 0 := by positivity
      have : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, div_pow, ← pow_mul]
      push_cast
      field_simp
    refine ((((hasDerivAt_Phi y).sub_const (1 / 2)).sub (h1.const_mul κ)).const_mul ((-1 : ℝ) ^ n)).congr_deriv ?_
    rw [phi_eq, ← hκ, neg_div]
    ring
  have hmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(hd y).deriv]
    exact mul_nonneg hκ0 (exp_neg_alternating n _ (by positivity))
  have h0 : F 0 = 0 := by
    have hP : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith
    simp [hF, hP, gaussSeries]
  calc (0 : ℝ) = F 0 := h0.symm
    _ ≤ F x := hmono (by simp) hx hx

private lemma inv_sqrt_two_pi : 0.39894 ≤ (√(2 * Real.pi))⁻¹ ∧ (√(2 * Real.pi))⁻¹ ≤ 0.39895 := by
  have hs : 0 < √(2 * Real.pi) := by positivity
  constructor
  · rw [le_inv_comm₀ (by norm_num) hs]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d6
    norm_num at this ⊢
    linarith
  · rw [inv_le_comm₀ hs (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_d6
    norm_num at this ⊢
    linarith

/-- A lower bound for `Phi x` with `18` terms, for `x ≥ 0`. -/
private lemma le_Phi {x b : ℝ} (hx : 0 ≤ x) (hG : 0 ≤ gaussSeries 18 x) (hb : b ≤ 1 / 2 + 0.39894 * gaussSeries 18 x) :
    b ≤ Phi x := by
  have h := Phi_series_alternating 18 hx
  rw [show ((-1 : ℝ)) ^ 18 = 1 by norm_num, one_mul] at h
  linarith [mul_le_mul_of_nonneg_right inv_sqrt_two_pi.1 hG]

/-- An upper bound for `Phi x` with `19` terms, for `x ≥ 0`. -/
private lemma Phi_le {x b : ℝ} (hx : 0 ≤ x) (hG : 0 ≤ gaussSeries 19 x) (hb : 1 / 2 + 0.39895 * gaussSeries 19 x ≤ b) :
    Phi x ≤ b := by
  have h := Phi_series_alternating 19 hx
  rw [show ((-1 : ℝ)) ^ 19 = -1 by norm_num] at h
  linarith [mul_le_mul_of_nonneg_right inv_sqrt_two_pi.2 hG]

private lemma le_Phi_neg {x y b : ℝ} (hy : y = -x) (hx : 0 ≤ x) (hG : 0 ≤ gaussSeries 19 x)
    (hb : 1 / 2 + 0.39895 * gaussSeries 19 x ≤ 1 - b) : b ≤ Phi y := by
  rw [hy, Phi_neg]; linarith [Phi_le hx hG hb]

private lemma Phi_neg_le {x y b : ℝ} (hy : y = -x) (hx : 0 ≤ x) (hG : 0 ≤ gaussSeries 18 x)
    (hb : 1 - b ≤ 1 / 2 + 0.39894 * gaussSeries 18 x) : Phi y ≤ b := by
  rw [hy, Phi_neg]; linarith [le_Phi hx hG hb]

/-- Lower bounds for `Phi (3 j / 8 - 2)`. -/
private noncomputable def lowA : ℕ → ℝ
  | 0 => 1137 / 50000
  | 1 => 6509 / 125000
  | 2 => 52821 / 500000
  | 3 => 9539 / 50000
  | 4 => 308533 / 1000000
  | 5 => 22513 / 50000
  | 6 => 119741 / 200000
  | 7 => 734013 / 1000000
  | 8 => 420671 / 500000
  | 9 => 915431 / 1000000
  | 10 => 479969 / 500000
  | _ => 0

/-- Upper bounds for `Phi (3 j / 8 - 3)`. -/
private noncomputable def upB : ℕ → ℝ
  | 0 => 339 / 250000
  | 1 => 271 / 62500
  | 2 => 3057 / 250000
  | 3 => 19 / 625
  | 4 => 6681 / 100000
  | 5 => 130297 / 1000000
  | 6 => 226629 / 1000000
  | 7 => 44229 / 125000
  | 8 => 1 / 2
  | 9 => 646173 / 1000000
  | 10 => 386689 / 500000
  | _ => 1

private lemma lowA_le : ∀ j : ℕ, lowA j ≤ Phi (3 / 8 * (j : ℝ) - 2)
  | 0 => by
    rw [lowA]
    apply le_Phi_neg (x := 2) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 1 => by
    rw [lowA]
    apply le_Phi_neg (x := 13 / 8) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 2 => by
    rw [lowA]
    apply le_Phi_neg (x := 5 / 4) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 3 => by
    rw [lowA]
    apply le_Phi_neg (x := 7 / 8) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 4 => by
    rw [lowA]
    apply le_Phi_neg (x := 1 / 2) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 5 => by
    rw [lowA]
    apply le_Phi_neg (x := 1 / 8) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 6 => by
    rw [lowA]
    rw [show (3 / 8 * ((6 : ℕ) : ℝ) - 2) = 1 / 4 by norm_num]
    apply le_Phi <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 7 => by
    rw [lowA]
    rw [show (3 / 8 * ((7 : ℕ) : ℝ) - 2) = 5 / 8 by norm_num]
    apply le_Phi <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 8 => by
    rw [lowA]
    rw [show (3 / 8 * ((8 : ℕ) : ℝ) - 2) = 1 by norm_num]
    apply le_Phi <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 9 => by
    rw [lowA]
    rw [show (3 / 8 * ((9 : ℕ) : ℝ) - 2) = 11 / 8 by norm_num]
    apply le_Phi <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 10 => by
    rw [lowA]
    rw [show (3 / 8 * ((10 : ℕ) : ℝ) - 2) = 7 / 4 by norm_num]
    apply le_Phi <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | j + 11 => by
    rw [lowA]
    · exact (Phi_pos _).le
    all_goals omega

private lemma le_upB : ∀ j : ℕ, Phi (3 / 8 * (j : ℝ) - 3) ≤ upB j
  | 0 => by
    rw [upB]
    apply Phi_neg_le (x := 3) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 1 => by
    rw [upB]
    apply Phi_neg_le (x := 21 / 8) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 2 => by
    rw [upB]
    apply Phi_neg_le (x := 9 / 4) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 3 => by
    rw [upB]
    apply Phi_neg_le (x := 15 / 8) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 4 => by
    rw [upB]
    apply Phi_neg_le (x := 3 / 2) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 5 => by
    rw [upB]
    apply Phi_neg_le (x := 9 / 8) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 6 => by
    rw [upB]
    apply Phi_neg_le (x := 3 / 4) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 7 => by
    rw [upB]
    apply Phi_neg_le (x := 3 / 8) <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 8 => by
    rw [upB]
    rw [show (3 / 8 * ((8 : ℕ) : ℝ) - 3) = 0 by norm_num]
    apply Phi_le <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 9 => by
    rw [upB]
    rw [show (3 / 8 * ((9 : ℕ) : ℝ) - 3) = 3 / 8 by norm_num]
    apply Phi_le <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | 10 => by
    rw [upB]
    rw [show (3 / 8 * ((10 : ℕ) : ℝ) - 3) = 3 / 4 by norm_num]
    apply Phi_le <;> norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  | j + 11 => by
    rw [upB]
    · exact (Phi_lt_one _).le
    all_goals omega

/-- The certificate: a sum of rational numbers. -/
private lemma certificate : 0.00094 < 0.01 * ∑ j ∈ range 30, wt j * lowA j
    - 0.02052 * ∑ j ∈ range 30, wt j * upB j - 0.09468 * upB 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, lowA, upB, wt]
  norm_num [Nat.choose]

/-! ### Part D: the comparison -/

/-- **The gain of the event `{x > 3}`.** `30` records (`29` co-records), `h = u = 1/10`, `σ = 1`, `ε = 1/10`. Each co-record gradient is
`3/8` and the target gradient is `1`. The laws are those of Part A. -/
theorem clientFirst_gain_gt :
    0.00094 < (clientFirstWith 29 (1 / 10) (1 / 10) 1 (3 / 8)).real (Set.Ioi 3)
      - Real.exp (1 / 10) * (clientFirstWithout 29 (1 / 10) (1 / 10) 1 (3 / 8)).real (Set.Ioi 3) := by
  have h0 : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have h1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  rw [clientFirstWith_real_Ioi one_pos h0 h1 h0 h1, clientFirstWithout_real_Ioi one_pos h0 h1 h0 h1]
  have e1 : ∀ j : ℕ, (3 / 8 * (j : ℝ) + 1 - 3) / ((1 : ℝ≥0) : ℝ) = 3 / 8 * (j : ℝ) - 2 := fun j => by
    rw [NNReal.coe_one]; ring
  have e2 : ∀ j : ℕ, (3 / 8 * (j : ℝ) - 3) / ((1 : ℝ≥0) : ℝ) = 3 / 8 * (j : ℝ) - 3 := fun j => by
    rw [NNReal.coe_one, div_one]
  have e3 : (-3 : ℝ) / ((1 : ℝ≥0) : ℝ) = 3 / 8 * ((0 : ℕ) : ℝ) - 3 := by simp
  simp only [e1, e2, e3]
  rw [sum_wt fun j => (1 - 1 / 10) * Phi (3 / 8 * (j : ℝ) - 3) + 1 / 10 * Phi (3 / 8 * (j : ℝ) - 2),
    sum_wt fun j => Phi (3 / 8 * (j : ℝ) - 3)]
  have es : ∑ j ∈ range 30, wt j * ((1 - 1 / 10) * Phi (3 / 8 * (j : ℝ) - 3) + 1 / 10 * Phi (3 / 8 * (j : ℝ) - 2))
      = 9 / 10 * ∑ j ∈ range 30, wt j * Phi (3 / 8 * (j : ℝ) - 3)
        + 1 / 10 * ∑ j ∈ range 30, wt j * Phi (3 / 8 * (j : ℝ) - 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [es]
  have hA : ∑ j ∈ range 30, wt j * lowA j ≤ ∑ j ∈ range 30, wt j * Phi (3 / 8 * (j : ℝ) - 2) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (lowA_le j) (wt_nonneg j)
  have hB : ∑ j ∈ range 30, wt j * Phi (3 / 8 * (j : ℝ) - 3) ≤ ∑ j ∈ range 30, wt j * upB j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_upB j) (wt_nonneg j)
  have hB0 : 0 ≤ ∑ j ∈ range 30, wt j * Phi (3 / 8 * (j : ℝ) - 3) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (wt_nonneg j) (Phi_pos _).le
  have hC := le_upB 0
  have hC0 := (Phi_pos (3 / 8 * ((0 : ℕ) : ℝ) - 3)).le
  have ht := sub_nonneg.2 exp_tenth.2.le
  have hc := certificate
  have m1 := mul_nonneg ht hB0
  have m2 := mul_nonneg ht hC0
  norm_num only at hA hB hC hc m1 m2 ⊢
  linarith

/-- **The inequality of Theorem 4.1 of arXiv 2205.01556 as printed fails for these parameters.** `clientFirstWith` and
`clientFirstWithout` are the output laws of Part A with and without the target record: `30` records (`29` co-records), client rate
`1/10`, record rate `1/10`, noise `σ = 1`, clip norm `1`, `ε = 1/10`, each co-record gradient equal to `3/8`, target gradient `1`. Their
hockey-stick value is strictly larger than the expression `clientFirstPaperDelta` of the theorem, which is an upper bound in the
printed statement. -/
theorem clientFirstPaperDelta_lt_hockeyStick :
    ENNReal.ofReal (clientFirstPaperDelta 29 (1 / 10) (1 / 10) 1 (1 / 10))
      < hockeyStick (1 / 10) (clientFirstWith 29 (1 / 10) (1 / 10) 1 (3 / 8))
        (clientFirstWithout 29 (1 / 10) (1 / 10) 1 (3 / 8)) := by
  have h0 : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have h1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  have := isProbabilityMeasure_clientFirstWith (n := 29) (σ := 1) h0 h1 h0 h1 (3 / 8)
  have := isProbabilityMeasure_clientFirstWithout (n := 29) (σ := 1) h0 h1 h0 h1 (3 / 8)
  have hg := clientFirst_gain_gt
  have hp := clientFirstPaperDelta_lt
  refine lt_of_lt_of_le ?_ (ofReal_gain_le_hockeyStick (1 / 10) (measurableSet_Ioi (a := (3 : ℝ))))
  refine (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) hg)).2 (hp.trans (lt_trans (by norm_num) hg))

/-- The same comparison with explicit numbers: the hockey-stick value is above `0.00094`, and the expression of the theorem is below
`0.000279`. The ratio is larger than `3`. -/
theorem clientFirst_values :
    clientFirstPaperDelta 29 (1 / 10) (1 / 10) 1 (1 / 10) < 0.000279
      ∧ ENNReal.ofReal 0.00094 < hockeyStick (1 / 10) (clientFirstWith 29 (1 / 10) (1 / 10) 1 (3 / 8))
        (clientFirstWithout 29 (1 / 10) (1 / 10) 1 (3 / 8)) := by
  have h0 : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have h1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  have := isProbabilityMeasure_clientFirstWith (n := 29) (σ := 1) h0 h1 h0 h1 (3 / 8)
  have := isProbabilityMeasure_clientFirstWithout (n := 29) (σ := 1) h0 h1 h0 h1 (3 / 8)
  have hg := clientFirst_gain_gt
  exact ⟨clientFirstPaperDelta_lt, lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) hg)).2 hg)
    (ofReal_gain_le_hockeyStick (1 / 10) (measurableSet_Ioi (a := (3 : ℝ))))⟩

/-- **Full aligned co-record gradients are not the worst case.** For the same parameters, co-record gradients `3/8` give a strictly
larger hockey-stick value than co-record gradients `1`. -/
theorem hockeyStick_clientFirst_one_lt :
    hockeyStick (1 / 10) (clientFirstWith 29 (1 / 10) (1 / 10) 1 1) (clientFirstWithout 29 (1 / 10) (1 / 10) 1 1)
      < hockeyStick (1 / 10) (clientFirstWith 29 (1 / 10) (1 / 10) 1 (3 / 8))
        (clientFirstWithout 29 (1 / 10) (1 / 10) 1 (3 / 8)) := by
  rw [hockeyStick_clientFirst_one one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact clientFirstPaperDelta_lt_hockeyStick

end DPLean
