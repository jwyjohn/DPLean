import DPLean.Sampling.RandomRoundsBound
import DPLean.Sampling.SiloUserNaive
import DPLean.Core.Sensitivity

/-!
# The realized batch divisor in a printed server guarantee

**Read this first.**

This file studies the Type I inequality in arXiv 2401.16251v3, Section 5.1, equation (8), note (2), applied to the realized batch divisor
displayed in Algorithm 3, line 14.

* Section 5 of the paper analyzes a fixed-scale Gaussian query. Algorithm 3 adds Gaussian noise to the clipped sum and divides by the
  realized batch cardinality. Under record removal, that cardinality can change. So the two mechanisms have different output laws.
* We take one record per microbatch, full record sampling (`q = 1`), one local step and one communication round. The server observes the
  client selection and the uploaded update. The server selects each client independently with the probability `λ` (Poisson participation).
* **Under this reading, the inequality as printed fails for the explicit parameters below.** The theorems do not say that each parameter
  setting has a violation.
* The examples concern the analytic privacy calculation at given sampling rates. They establish no effect on the reported experimental
  results. We found no evidence that the reported experiments used the linear server expression. We did not independently verify the public
  implementation, and we did not compare the ACM CCS 2024 text.
* The examples test permitted parameters. The two-record examples are far from typical training settings; see "Practical relevance".
* The file `DPLean.Sampling.RandomRoundsBound` treats the fixed-scale Gaussian query of Section 5. That is a different experiment. This
  file imports the printed guarantee and the participation model from it.

## The setting

Source: arXiv 2401.16251v3 (29 June 2024), Section 5.1, equation (8), note (2), and Algorithm 3. The typeset text calls the result
Theorem 1; the HTML text calls it Theorem 3. The privacy unit is one record, and the neighbouring data set does not have the target
record. The server is honest but curious: it sees if the client takes part and it sees the update.

The printed guarantee. Equation (8), note (2), uses the Type I expression `λ T r_α + log(1/δ)/(α - 1)`, with the local bound `r_α`.
`printedServerEps` is its infimum over the integer orders `α ≥ 2`. At `q = 1`, `printedServerEpsReal` is the infimum of the corresponding
Gaussian expression over the real orders `α > 1`. The order `49` alone is sufficient for the examples below.

The release. We take each microbatch to contain one record and give every local record the sampling probability one. A batch is a list `l`
of real gradients. Let `X = (∑ clip_C(g) + σ C Z)/|l|` with `Z ∼ N(0, 1)`. `realizedMean` is the law of `X`. Line 14 of Algorithm 3 has a
factor `η`, and line 15 multiplies by `η` again. The two lines together give the update `w - η² X` when both displayed learning-rate
factors are retained. We use `η = 1` in the examples. A server that observes the uploaded difference can recover `X` for any known nonzero
effective coefficient. `realizedView` is the law of the server's view of one round, with the release `X`. `realizedStepView` has the view of
`w - c X` with one effective coefficient `c` (the variable `η` in Lean), and `realizedStepView_printedServerEps_fails` is for each `c ≠ 0`.
For the literal two lines take `c = η²`.

## The results

The variance of the release carries information about the number of records, even when the removal leaves the mean unchanged. (The two laws
overlap, so one observation does not determine the number.)

* `realizedMean_eq`: the release has the law `N(average of the clipped gradients, (σ C/|l|)²)`.
* `realizedMean_remove_record`: for `n ≥ 2` records with the same gradient `a`, `|a| ≤ C`, the laws are `N(a, (σ C/n)²)` with all records
  and `N(a, (σ C/(n - 1))²)` after the removal of one record. The means are equal. `realizedMean_remove_record_ne`: if
  `σ C ≠ 0`, the laws are different.

The example with two records (Theorem M2B of the referee report). Parameters: `λ = 1/100`, `T = τ = q = σ = C = η = 1`, `δ = 10^-5`; two
records with the constant gradient `1`; the neighbouring data set does not have the first record.

* `realizedMean_two_ones`: the laws for a selected client are `N(1, 1/4)` and `N(1, 1)`.
* `realizedDivisor_event_gt`: for the event `A` = "the client takes part and `|X - 1| ≤ 1/2`",
  `P(A) - e^(e₄₉) Q(A) > 1/18000 > δ`, with `e₄₉ = 49/200 + log(100000)/48`.
* `realizedDivisor_printedServerEps_fails`: **under the realized-divisor interpretation of Algorithm 3, the inequality as printed fails for
  these parameters.** The formal certificate covers the integer-order infimum and the full-rate real-order infimum. (Numerically, from a
  working script that is not in the repository, at `e₄₉` the event `A` has the discrepancy `P(A) - e^(e₄₉) Q(A)` of about `0.00060844`, and
  the removal hockey-stick divergence is about `0.00072008`.)
* `realizedView_pair_event_gt`: for `0 < λ ≤ 1`, `σ > 0`, `C > 0`, `|a| ≤ C` and `ε ≤ 1/2`, two records with the gradient `a`, the event "the
  client takes part and `|X - a| ≤ σ C / 2`" has a discrepancy greater than `λ/180`. (The Lean statement needs only `λ > 0`, but
  `realizedView` is a probability law only for `λ ≤ 1`.)

Full participation: `λ = 1` and `σ = 10`, with the other parameters unchanged.

* `realizedDivisor_full_participation_fails` (integer orders) and `realizedDivisor_full_participation_fails_real` (real orders): here the
  Type I expression reduces to the converted local Gaussian bound. For the realized-divisor release, the inequality as printed fails for
  these parameters, with a divergence above `1/180`. There is no random participation in this example, so it isolates the local
  normalization issue: the fixed-scale local numerical bound does not hold for this realized-divisor release. (By numbers from the audit
  report, the removal Rényi divergence of the order `49` is about `0.65553`; the printed local value is `49/200 = 0.245`.)

An example with a valid local bound at the order that gives the contradiction: `200` records, the target gradient is `1`, the other `199`
gradients are `2/5`, and the other parameters are those of the example with two records.

* `realizedMean_longBatch` proves the laws `N(403/1000, 1/200²)` and `N(2/5, 1/199²)`. The common affine transformation `Y = 200 (X - 2/5)`
  gives `N(3/5, 1)` and `N(0, (200/199)²)`; this step is elementary algebra and is not a separate theorem.
* `renyiLE_longBatch`: the printed local bound `r₄₉ = 49/2` holds for this pair at the order `49`, in both directions. This is not a local
  Rényi guarantee for the realized-divisor mechanism. (By numbers, the two divergences of
  order `49` are about `5.90574` and `17.08245`.)
* `realizedDivisor_longBatch_fails`: the inequality as printed fails for these parameters. The server hockey-stick divergence exceeds
  `1/3000 > 33 δ`, even though the two selected-client laws satisfy the printed local order-`49` bound in both directions.
* `lintegral_rnDeriv_gaussian_var`: the standard Gaussian Rényi moment formula for variances `v₁, v₂ > 0` with `α v₂ - (α - 1) v₁ > 0`.

## Practical relevance

These examples test the stated analytic inequality at permitted parameters. The two-record constructions are far from typical training
settings. The `200`-record example retains one communication round, one local step, full record sampling and the client participation
probability `0.01`. The reported experiments use different training schedules and participation rates: by the audit report, Table 1 in
Section 7 of v3 has participation probabilities `0.5` or `1`, `10` or `50` local steps, and `15` or `30` communication rounds. These
counterexamples establish no effect on the reported utility measurements.

## The proof

With `κ = 1/√(2π)`, the event of the two-record example has the conditional probabilities `P(|Z| ≤ 1)` and `P(|Z| ≤ 1/2)` for `Z ∼ N(0, 1)`.
The bounds `1 - x²/2 ≤ e^(-x²/2) ≤ 1` give at least `2κ · 5/6` and at most `2κ · 1/2`. With `e^(1/2) < 33/20` the difference is at least
`2κ (5/6 - 33/40) = κ/60`, and `κ > 1/3`. For `200` records the event is `Y > 3/5`. It has the conditional probabilities `1/2` and
`P(Z > 597/1000)`, and the same lower bound for the density is sufficient.

## Verdicts for each version (from the referee report, Section 1.1, and the audit report, Section 5.1)

| Version and example | Verdict |
|---|---|
| v1 (29 January 2024), Algorithm 3 with its realized batch divisor | Under the stated realized-divisor interpretation, the inequality as printed fails for the two-record parameters |
| v2 (30 January 2024), Algorithm 3 with its realized batch divisor | The same |
| v3 (29 June 2024), Algorithm 3 with its realized batch divisor | The same |
| v1, v2, v3: an exactly fixed participation count | NOT CONFIRMED: the linear composition bound is valid when the actual local release satisfies the required Rényi guarantee |
| ACM CCS 2024, all examples | NOT CONFIRMED (published text not read) |

## Modelling choices (from the referee report, Section 1.3, and the audit report, Section 5.11)

| Modelling choice | What the paper has and what this file takes |
|---|---|
| Adjacency | Equation (6) compares a data set with the target and the data set after the deletion of the target. We take the first record of the first client. |
| Replacement adjacency | Equal-size replacement is a different adjacency relation. With full record sampling, it removes the change in the noise variance caused by the divisor. The file does not treat it. |
| Client selection | Independent Bernoulli variables with the probability `λ`, as in the paper. |
| Repeated selection | The paper repeats the client sampling in each round. The one-round examples need no assumption across rounds. |
| Participation count | Under the stated sampling procedure, `λ T` is the expected count. An exactly fixed count is a separate sampling law. |
| Type I observer | The server selects the clients and receives their individual uploaded updates. The selection indicator and the update of the target client are a projection of its view. |
| Type II observer | Untrusted clients and third parties observe global models. The examples use the Type I observation. |
| Record sampling | Every record in the examples has the sampling probability one. Both neighbouring batches are nonempty. |
| Microbatch | We take one record per microbatch in Algorithm 3, lines 12 and 13. |
| Clipping and loss | A scalar model with constant gradients within the clipping bound. Such gradients can arise from linear losses. Lean takes the gradients as inputs. |
| Parameters | `T = τ = q = σ = L = 1` (`L` is `C` here), `λ = 1/100`, `δ = 10^-5`: permitted values. The example with full participation has `λ = 1`, `σ = 10`. |
| Section 5 normalization | A fixed public scaling of a noisy sum is data-independent post-processing of the fixed-scale Gaussian query. It is not a literal reading of Algorithm 3, and this file does not use it. |
| Algorithm 3 normalization | Line 14 divides the noisy sum by the realized batch cardinality and includes a learning-rate factor. This file uses this divisor. |
| Learning rate | Lines 14 and 15 contain two learning-rate factors. We set `η = 1`. Any known nonzero effective scaling preserves the observable information. |
| Order domain | The formal checks cover the integer orders `α ≥ 2` and, at full record sampling, the real orders `α > 1`. Both contain the order `49`. |
| Fitted sampling probabilities | Section 5 takes the sampling rates as given. The examples do not analyze the fitted inverse function or the budget monitoring of Section 6. |
| Order list of the experiments | Not independently verified. |
| Empty communication round | The test event requires the selection of the target client. It excludes an empty round. |
| Empty local batch | The convention for an empty sampled batch does not matter for these examples with full record sampling. |

## Scope of the counterexamples and validity of the remaining results

From the referee report, Sections 1.10 and 1.12, and the audit report, Section 5.13.

* These stay valid: the conversion from Rényi to `(ε, δ)`, adaptive Rényi composition, and post-processing by averaging (if the joint
  guarantee is valid).
* The local bound for the Poisson-sampled Gaussian query with fixed sensitivity and fixed noise scale is valid under its stated hypotheses.
* The conditional local analysis with different record probabilities is valid if the other records keep their sampling probabilities on
  both neighbouring data sets.
* The enhanced two-stage amplification lemma and the Type II composition bound are valid if an actual conditional local Rényi bound holds.
* An exactly fixed participation count permits ordinary sequential Rényi composition when the actual local release satisfies the required
  conditional Rényi bound. This includes full participation. The full-participation example here shows that the fixed-scale local numerical
  bound cannot in general be applied to the realized-divisor release.
* If the local bound holds for the actual release and for each history, the logarithmic expression
  `T/(α - 1) log (1 - λ + λ e^((α - 1) r_α))` is a valid server parameter (`renyiLE_serverRun` in the imported file). Without a valid local
  bound this expression gives no guarantee for the realized-divisor release.
* Applying the numerical fixed-scale Gaussian bound to the realized-divisor release requires a separate local analysis. The
  full-participation example gives a failure of that application.
* The reported utility results: no demonstrated effect from the Type I difference.

## Limits

* The file proves statements about its own definitions: one round, one local step, real gradients, `q = 1`. The gradients are inputs; the
  loss function is not formalized.
* The two-record example has two effects at the same time: the random participation and the change of the variance. The example with
  `λ = 1` has only the change of the variance. In the example with `200` records the local bound at the order `49` holds.
* `renyiLE_longBatch` is for the order `49` only. We make no statement about the other orders.

## Earlier work

The examples and the short proof are from the referee report `reviews/codex_scan8_multi_check.md`, Sections 1.1 to 1.14. The prior art is
also in the audit report `reviews/codex_scan9_lean_audit_c1.md`, Section 5.14.

* The general concern: KNOWN. Privacy leakage from normalization by an actual sampled batch size has been discussed previously. The audit
  report names the JAX Privacy documentation ("Common Pitfalls in DP Training", on division by the batch size), which warns about the
  actual random batch size under Poisson sampling.
* The particular examples: NOT FOUND. We did not find an earlier report of the particular equation (8) violation studied here, the
  equal-mean two-record certificate, or the `200`-record example with a valid local order-`49` bound. The referee also read passages in
  citing works (among them arXiv 2505.13655 and 2511.19015).
* This comparison concerns the indicated arXiv versions and the stated interpretation of Algorithm 3.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

/-! ### Part A: the release with the realized divisor -/

/-- **Algorithm 3, line 14, for one batch**, without its learning-rate factor and with one record per microbatch. The batch has the gradients `l` (one real number for each record). The release is
`(∑ clip_C(g) + σ C z) / |l|` with `z ∼ N(0, 1)`. The divisor is the realized number of records in the batch. For the empty batch the
division by zero of Lean gives `0`; no theorem about privacy in this file uses an empty batch. -/
noncomputable def realizedMean (σ C : ℝ) (l : List ℝ) : Measure ℝ :=
  (gaussianReal 0 1).map fun z => ((l.map (clip C)).sum + σ * C * z) / l.length

/-- An affine image of the unit normal law. -/
private lemma map_affine (m s : ℝ) :
    (gaussianReal 0 1).map (fun z => m + s * z) = gaussianReal m (Real.toNNReal (s ^ 2)) := by
  have h : (fun z : ℝ => m + s * z) = (fun x => m + x) ∘ fun z => s * z := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    simp [Real.coe_toNNReal _ (sq_nonneg s)]

/-- **The law of the release.** The mean is the average of the clipped gradients. The standard deviation is `σ C / |l|`, so it
depends on the number of records. -/
theorem realizedMean_eq (σ C : ℝ) (l : List ℝ) :
    realizedMean σ C l
      = gaussianReal ((l.map (clip C)).sum / l.length) (Real.toNNReal ((σ * C / l.length) ^ 2)) := by
  rw [realizedMean, ← map_affine]
  congr 1
  ext z
  ring

instance isProbabilityMeasure_realizedMean (σ C : ℝ) (l : List ℝ) : IsProbabilityMeasure (realizedMean σ C l) := by
  rw [realizedMean_eq]
  infer_instance

/-- **`n` records with equal gradients.** If `|a| ≤ C` and `n ≥ 1`, the release has the law `N(a, (σ C / n)²)`. -/
theorem realizedMean_replicate (σ : ℝ) {C a : ℝ} (ha : |a| ≤ C) {n : ℕ} (hn : n ≠ 0) :
    realizedMean σ C (List.replicate n a) = gaussianReal a (Real.toNNReal ((σ * C / n) ^ 2)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [realizedMean_eq, List.map_replicate, clip_of_norm_le (by simpa using ha), List.sum_replicate, List.length_replicate,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hn']

/-- **Removal of one record changes the noise.** A batch has `n ≥ 2` records with the same gradient `a`, `|a| ≤ C`. With all records
the release has the law `N(a, (σ C / n)²)`. After the removal of the first record it has the law `N(a, (σ C / (n - 1))²)`. The means
are equal. -/
theorem realizedMean_remove_record (σ : ℝ) {C a : ℝ} (ha : |a| ≤ C) {n : ℕ} (hn : 2 ≤ n) :
    realizedMean σ C (List.replicate n a) = gaussianReal a (Real.toNNReal ((σ * C / n) ^ 2)) ∧
      realizedMean σ C (List.replicate n a).tail = gaussianReal a (Real.toNNReal ((σ * C / ((n : ℝ) - 1)) ^ 2)) := by
  refine ⟨realizedMean_replicate σ ha (by omega), ?_⟩
  rw [List.tail_replicate, realizedMean_replicate σ ha (by omega), Nat.cast_sub (by omega), Nat.cast_one]

/-- If the noise is not zero, the two laws of `realizedMean_remove_record` are different: the variance of the release carries
information about the number of records, although the record that leaves does not change the mean. The two laws overlap, so one observation
does not determine the number of records. -/
theorem realizedMean_remove_record_ne {σ C a : ℝ} (hσ : σ ≠ 0) (hC : C ≠ 0) (ha : |a| ≤ C) {n : ℕ} (hn : 2 ≤ n) :
    realizedMean σ C (List.replicate n a) ≠ realizedMean σ C (List.replicate n a).tail := by
  obtain ⟨h1, h2⟩ := realizedMean_remove_record σ ha hn
  rw [h1, h2]
  intro h
  have hv := (gaussianReal_ext_iff.1 h).2
  rw [Real.toNNReal_eq_toNNReal_iff (sq_nonneg _) (sq_nonneg _), div_pow, div_pow] at hv
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (σ * C) ^ 2 ≠ 0 := by positivity
  have h3 : ((n : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have h4 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff h4 h3] at hv
  have h5 := mul_left_cancel₀ h0 hv
  nlinarith

/-! ### Part B: elementary normal estimates -/

/-- The constant `κ = 1/√(2π)`. -/
private noncomputable def kap : ℝ := (√(2 * Real.pi))⁻¹

private lemma kap_gt : 39 / 100 < kap := by
  have h : √(2 * Real.pi) < 100 / 39 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  rw [kap, show (39 / 100 : ℝ) = (100 / 39)⁻¹ by norm_num]
  exact inv_strictAnti₀ (by positivity) h

private lemma std_Ioc (a b : ℝ) (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Ioc a b) = ∫ x in a..b, kap * Real.exp (-x ^ 2 / 2) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _), intervalIntegral.integral_of_le hab]
  simp [gaussianPDFReal, kap]

/-- `e^(-x²/2) ≥ 1 - x²/2`, integrated. -/
private lemma std_Ioc_lower {a b : ℝ} (hab : a ≤ b) :
    kap * ((b - b ^ 3 / 6) - (a - a ^ 3 / 6)) ≤ (gaussianReal 0 1).real (Set.Ioc a b) := by
  have hk : 0 < kap := by linarith [kap_gt]
  have e : ∫ x in a..b, kap * (1 - x ^ 2 / 2) = kap * ((b - b ^ 3 / 6) - (a - a ^ 3 / 6)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_div, integral_pow,
      intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    ring
  rw [std_Ioc a b hab, ← e]
  refine intervalIntegral.integral_mono_on hab (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun x _ => ?_
  gcongr
  linarith [Real.add_one_le_exp (-x ^ 2 / 2)]

/-- `e^(-x²/2) ≤ 1`, integrated. -/
private lemma std_Ioc_upper {a b : ℝ} (hab : a ≤ b) : (gaussianReal 0 1).real (Set.Ioc a b) ≤ kap * (b - a) := by
  have hk : 0 < kap := by linarith [kap_gt]
  have e : ∫ _ in a..b, kap = kap * (b - a) := by simp [mul_comm]
  rw [std_Ioc a b hab, ← e]
  refine intervalIntegral.integral_mono_on hab (by apply Continuous.intervalIntegrable; fun_prop) (by simp) fun x _ => ?_
  exact mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x]))

private lemma exp_half_lt : Real.exp (1 / 2) < 33 / 20 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- The probability of a centered interval, in units of the standard deviation. -/
private lemma gauss_Icc (m : ℝ) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (gaussianReal m (Real.toNNReal (s ^ 2))).real (Set.Icc (m - c * s) (m + c * s))
      = (gaussianReal 0 1).real (Set.Ioc (-c) c) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have e : (fun z : ℝ => m + s * z) ⁻¹' Set.Icc (m - c * s) (m + c * s) = Set.Icc (-c) c := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
  rw [← map_affine, map_measureReal_apply (by fun_prop) measurableSet_Icc, e]
  exact measureReal_congr Ioc_ae_eq_Icc.symm

/-! ### Part C: the server's view and the two-record example -/

/-- **The server's view of one round with the realized divisor.** With the probability `1 - lam` the client is absent and the server
sees the null symbol `inl ()`. With the probability `lam` the client takes part, all records of the batch `l` are used (`q = 1`), and
the server sees `inr x`, where `x` has the law `realizedMean σ C l`. -/
noncomputable def realizedView (lam σ C : ℝ) (l : List ℝ) : Measure (Unit ⊕ ℝ) :=
  taggedMix lam (Measure.dirac ()) (realizedMean σ C l)

theorem isProbabilityMeasure_realizedView {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (σ C : ℝ) (l : List ℝ) :
    IsProbabilityMeasure (realizedView lam σ C l) := isProbabilityMeasure_taggedMix h0 h1 _ _

private lemma tagged_inr {lam : ℝ} (h0 : 0 ≤ lam) (P : Measure ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (taggedMix lam (Measure.dirac ()) P).real (Sum.inr '' S) = lam * P.real S := by
  have e1 : (Sum.inl ⁻¹' (Sum.inr '' S : Set (Unit ⊕ ℝ)) : Set Unit) = ∅ := by ext; simp
  have e2 : (Sum.inr ⁻¹' (Sum.inr '' S : Set (Unit ⊕ ℝ)) : Set ℝ) = S := Set.preimage_image_eq _ Sum.inr_injective
  rw [measureReal_def, taggedMix_apply _ _ _ hS.inr_image, e1, e2]
  simp [measureReal_def, ENNReal.toReal_ofReal h0]

/-- The test event: the client takes part and the release is at a distance of at most `r` from `a`. -/
def centeredEvent (a r : ℝ) : Set (Unit ⊕ ℝ) := Sum.inr '' Set.Icc (a - r) (a + r)

theorem measurableSet_centeredEvent (a r : ℝ) : MeasurableSet (centeredEvent a r) := measurableSet_Icc.inr_image

/-- **Two records with the same gradient; one leaves.** Let `|a| ≤ C`, `C > 0`, `σ > 0`, `lam > 0` and `ε ≤ 1/2`. For the event "the
client takes part and the release is at a distance of at most `σ C / 2` from `a`", `P(A) > e^ε Q(A) + lam / 180`. `P` is the view
with the two records, `Q` is the view with one record. The gap does not depend on `σ`. The views are probability laws only for
`lam ≤ 1`. -/
theorem realizedView_pair_event_gt {lam σ C a ε : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hC : 0 < C) (ha : |a| ≤ C)
    (hε : ε ≤ 1 / 2) :
    Real.exp ε * (realizedView lam σ C [a]).real (centeredEvent a (σ * C / 2)) + lam / 180
      < (realizedView lam σ C [a, a]).real (centeredEvent a (σ * C / 2)) := by
  have hs : 0 < σ * C := mul_pos hσ hC
  have h1 : realizedMean σ C [a] = gaussianReal a (Real.toNNReal ((σ * C) ^ 2)) := by
    simpa using realizedMean_replicate σ ha (n := 1) one_ne_zero
  have h2 : realizedMean σ C [a, a] = gaussianReal a (Real.toNNReal ((σ * C / 2) ^ 2)) := by
    simpa using realizedMean_replicate σ ha (n := 2) two_ne_zero
  have p2 := gauss_Icc a (half_pos hs) 1
  have p1 := gauss_Icc a hs (1 / 2)
  rw [one_mul] at p2
  rw [show 1 / 2 * (σ * C) = σ * C / 2 by ring] at p1
  rw [realizedView, realizedView, centeredEvent, tagged_inr hlam.le _ measurableSet_Icc,
    tagged_inr hlam.le _ measurableSet_Icc, h1, h2, p1, p2]
  have b1 := std_Ioc_upper (a := -(1 / 2)) (b := 1 / 2) (by norm_num)
  have b2 := std_Ioc_lower (a := -1) (b := 1) (by norm_num)
  have hq : 0 ≤ (gaussianReal 0 1).real (Set.Ioc (-(1 / 2)) (1 / 2)) := measureReal_nonneg
  set q := (gaussianReal 0 1).real (Set.Ioc (-(1 / 2)) (1 / 2))
  set p := (gaussianReal 0 1).real (Set.Ioc (-1) 1)
  have he : Real.exp ε ≤ 33 / 20 := (Real.exp_le_exp.2 hε).trans exp_half_lt.le
  have h3 : Real.exp ε * q ≤ 33 / 20 * q := by gcongr
  have h4 : Real.exp ε * q + 1 / 180 < p := by
    norm_num at b1 b2
    linarith [kap_gt]
  nlinarith

/-- From an event to the hockey-stick divergence. -/
private lemma hockeyStick_gt_of_event {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {ε d : ℝ} (hd : 0 ≤ d) {S : Set Ω} (hS : MeasurableSet S)
    (h : Real.exp ε * Q.real S + d < P.real S) : ENNReal.ofReal d < hockeyStick ε P Q := by
  by_contra hcon
  have h1 := (apply_le_hockeyStick ε P Q hS).trans (add_le_add_right (not_lt.1 hcon) _)
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal hd] at h2
  exact absurd h (not_lt.2 h2)

/-- The divergence for the two-record example is above `lam / 180` for each `ε ≤ 1/2` and each noise `σ > 0`. -/
theorem hockeyStick_realizedView_pair_gt {lam σ C a ε : ℝ} (hlam : 0 < lam) (h1 : lam ≤ 1) (hσ : 0 < σ) (hC : 0 < C)
    (ha : |a| ≤ C) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal (lam / 180) < hockeyStick ε (realizedView lam σ C [a, a]) (realizedView lam σ C [a]) := by
  have := isProbabilityMeasure_realizedView hlam.le h1 σ C
  exact hockeyStick_gt_of_event (by positivity) (measurableSet_centeredEvent _ _)
    (realizedView_pair_event_gt hlam hσ hC ha hε)

/-- The two output laws of the example `σ = C = 1`, gradients `1, 1`: `N(1, 1/4)` with both records and `N(1, 1)` after the removal of
the first record. -/
theorem realizedMean_two_ones :
    realizedMean 1 1 [1, 1] = gaussianReal 1 (1 / 4) ∧ realizedMean 1 1 [1, 1].tail = gaussianReal 1 1 := by
  obtain ⟨h1, h2⟩ := realizedMean_remove_record 1 (C := 1) (a := 1) (by simp) (le_refl 2)
  constructor
  · refine h1.trans ?_
    congr 1
    ext
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    norm_num
  · refine h2.trans ?_
    congr 1
    ext
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    norm_num

/-- **Theorem M2B, the event.** `λ = 1/100`, `T = τ = q = σ = C = η = 1`, `δ = 10^-5`. For the event `A` = "the client takes part and
`|X - 1| ≤ 1/2`": `P(A) - e^(e₄₉) Q(A) > 1/18000 > 1/100000`, where `e₄₉` is the printed guarantee at the order `49`. -/
theorem realizedDivisor_event_gt :
    1 / 18000 < (realizedView (1 / 100) 1 1 [1, 1]).real (centeredEvent 1 (1 / 2))
        - Real.exp orderFortyNine * (realizedView (1 / 100) 1 1 [1, 1].tail).real (centeredEvent 1 (1 / 2)) ∧
      (1 / 100000 : ℝ) < 1 / 18000 := by
  have h := realizedView_pair_event_gt (lam := 1 / 100) (σ := 1) (C := 1) (a := 1) (by norm_num) one_pos one_pos (by simp)
    orderFortyNine_lt.le
  rw [mul_one] at h
  rw [List.tail_cons]
  constructor
  · linarith
  · norm_num

/-- **Theorem M2B.** Under the realized-divisor interpretation of Algorithm 3, the inequality as printed fails for these parameters:
`λ = 1/100`, `T = τ = q = σ = C = η = 1`, `δ = 10^-5`, two records with the gradient `1`, removal of the first record. The divergence at
the printed `ε` is above `1/18000 > δ`. First part: the printed infimum over the integer orders. Second part: over all real orders. -/
theorem realizedDivisor_printedServerEps_fails :
    ENNReal.ofReal (1 / 18000) < hockeyStick (printedServerEps (1 / 100) 1 1 1 1 (1 / 100000))
        (realizedView (1 / 100) 1 1 [1, 1]) (realizedView (1 / 100) 1 1 [1, 1].tail) ∧
      ENNReal.ofReal (1 / 18000) < hockeyStick (printedServerEpsReal (1 / 100) 1 1 1 (1 / 100000))
        (realizedView (1 / 100) 1 1 [1, 1]) (realizedView (1 / 100) 1 1 [1, 1].tail) ∧
      (1 / 100000 : ℝ) < 1 / 18000 := by
  have h : ∀ ε ≤ (1 / 2 : ℝ), ENNReal.ofReal (1 / 18000) < hockeyStick ε
      (realizedView (1 / 100) 1 1 [1, 1]) (realizedView (1 / 100) 1 1 [1, 1].tail) := fun ε hε => by
    have h := hockeyStick_realizedView_pair_gt (lam := 1 / 100) (σ := 1) (C := 1) (a := 1) (by norm_num) (by norm_num)
      one_pos one_pos (by simp) hε
    rwa [show (1 / 100 / 180 : ℝ) = 1 / 18000 by norm_num] at h
  exact ⟨h _ (printedServerEps_le.trans orderFortyNine_lt.le), h _ (printedServerEpsReal_le.trans orderFortyNine_lt.le),
    by norm_num⟩

/-! ### Part D: the updated model, and full participation -/

/-- The server's view of the updated local model: a client that takes part starts from the public model `w` and sends
`w - η x`, where `x` has the law `realizedMean`. Here `η` is one effective coefficient. If both learning-rate factors of lines 14 and 15
are retained, it is the square of the learning rate. -/
noncomputable def realizedStepView (lam σ C η w : ℝ) (l : List ℝ) : Measure (Unit ⊕ ℝ) :=
  taggedMix lam (Measure.dirac ()) ((realizedMean σ C l).map fun x => w - η * x)

/-- The example does not depend on the sign or on the learning rate: for each public `w` and each effective coefficient `η ≠ 0` the view of the updated
model has the same gap. -/
theorem realizedStepView_printedServerEps_fails (w : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ENNReal.ofReal (1 / 18000) < hockeyStick (printedServerEps (1 / 100) 1 1 1 1 (1 / 100000))
        (realizedStepView (1 / 100) 1 1 η w [1, 1]) (realizedStepView (1 / 100) 1 1 η w [1, 1].tail) := by
  have hprob : ∀ l, IsProbabilityMeasure (realizedStepView (1 / 100) 1 1 η w l) := fun l =>
    isProbabilityMeasure_taggedMix (by norm_num) (by norm_num) _ _
  set S : Set ℝ := (fun y => (w - y) / η) ⁻¹' Set.Icc (1 - 1 / 2) (1 + 1 / 2) with hS
  have hSm : MeasurableSet S := (by fun_prop : Measurable fun y : ℝ => (w - y) / η) measurableSet_Icc
  have key : ∀ l, (realizedStepView (1 / 100) 1 1 η w l).real (Sum.inr '' S)
      = (realizedView (1 / 100) 1 1 l).real (centeredEvent 1 (1 / 2)) := fun l => by
    rw [realizedStepView, realizedView, centeredEvent, tagged_inr (by norm_num) _ hSm,
      tagged_inr (by norm_num) _ measurableSet_Icc, map_measureReal_apply (by fun_prop) hSm, hS, ← Set.preimage_comp]
    congr 3
    ext x
    simp [hη]
  refine hockeyStick_gt_of_event (by norm_num) hSm.inr_image ?_
  rw [key, key]
  have h := realizedView_pair_event_gt (lam := 1 / 100) (σ := 1) (C := 1) (a := 1) (by norm_num) one_pos one_pos (by simp)
    (printedServerEps_le.trans orderFortyNine_lt.le)
  rw [mul_one] at h
  rw [List.tail_cons]
  linarith

/-- For `λ = 1`, `T = τ = q = 1`, `σ = 10`, `δ = 10^-5` the printed guarantee is also at most `e₄₉`. -/
theorem printedServerEps_full_le : printedServerEps 1 1 1 1 10 (1 / 100000) ≤ orderFortyNine := by
  have hb : BddBelow (Set.range fun α : {α : ℕ // 2 ≤ α} =>
      printedServerRho 1 1 1 1 10 α + Real.log (1 / (1 / 100000)) / ((α : ℕ) - 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨α, hα⟩, rfl⟩
    have h2 : (2 : ℝ) ≤ α := by exact_mod_cast hα
    have h1 : 0 ≤ (α : ℝ) - 1 := by linarith
    have h3 : 0 ≤ Real.log (1 / (1 / 100000)) := Real.log_nonneg (by norm_num)
    simp only [printedServerRho, printedLocalRho_one _ _ hα]
    positivity
  refine (ciInf_le hb ⟨49, by norm_num⟩).trans (le_of_eq ?_)
  simp only [printedServerRho, printedLocalRho_one 1 10 (show 2 ≤ 49 by norm_num), orderFortyNine]
  norm_num

/-- **Full participation isolates the local normalization issue.** With `λ = 1`, `T = τ = q = C = 1`, `σ = 10`, `δ = 10^-5` the client
always takes part, and the Type I expression is the converted local Gaussian bound. For the realized-divisor release, the inequality as
printed fails for these parameters: the divergence is above `1/180`. So the fixed-scale local numerical bound does not hold for this
release. This theorem is for the integer orders; `realizedDivisor_full_participation_fails_real` is for the real orders. -/
theorem realizedDivisor_full_participation_fails :
    ENNReal.ofReal (1 / 180) < hockeyStick (printedServerEps 1 1 1 1 10 (1 / 100000))
        (realizedView 1 10 1 [1, 1]) (realizedView 1 10 1 [1, 1].tail) :=
  hockeyStick_realizedView_pair_gt one_pos le_rfl (by norm_num) one_pos (by simp)
    (printedServerEps_full_le.trans orderFortyNine_lt.le)

/-! ### Part E: an example with a valid local bound at the order `49` -/

/-- The gradients of the example with `200` records: the target record has the gradient `1`, the other `199` records have `2/5`. -/
noncomputable def longBatch : List ℝ := 1 :: List.replicate 199 (2 / 5)

/-- The two output laws for `σ = C = 1`: `N(403/1000, 1/200²)` with the target record and `N(2/5, 1/199²)` without it. In the
coordinate `Y = 200 (X - 2/5)` these are `N(3/5, 1)` and `N(0, (200/199)²)`. -/
theorem realizedMean_longBatch :
    realizedMean 1 1 longBatch = gaussianReal (403 / 1000) (Real.toNNReal ((1 / 200) ^ 2)) ∧
      realizedMean 1 1 longBatch.tail = gaussianReal (2 / 5) (Real.toNNReal ((1 / 199) ^ 2)) := by
  have c1 : clip 1 (1 : ℝ) = 1 := clip_of_norm_le (by simp)
  have c2 : clip 1 (2 / 5 : ℝ) = 2 / 5 := clip_of_norm_le (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)
  constructor
  · rw [realizedMean_eq, longBatch, List.map_cons, List.map_replicate, c1, c2, List.sum_cons, List.sum_replicate,
      List.length_cons, List.length_replicate]
    norm_num
  · rw [longBatch, List.tail_cons, realizedMean_replicate 1 (by rw [abs_of_pos] <;> norm_num) (by norm_num)]
    norm_num

/-- The test event of the second example: the client takes part and `X > 403/1000`, which is `Y > 3/5`. -/
def upperEvent : Set (Unit ⊕ ℝ) := Sum.inr '' Set.Ioi (403 / 1000)

private lemma std_Ioi_zero : (gaussianReal 0 1).real (Set.Ioi 0) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [measureReal_congr Ioi_ae_eq_Ici, measureReal_def, sun_half 0 one_ne_zero, ENNReal.toReal_ofReal (by norm_num)]

private lemma gauss_Ioi (m : ℝ) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (gaussianReal m (Real.toNNReal (s ^ 2))).real (Set.Ioi (m + s * c)) = (gaussianReal 0 1).real (Set.Ioi c) := by
  have e : (fun z : ℝ => m + s * z) ⁻¹' Set.Ioi (m + s * c) = Set.Ioi c := by
    ext z
    simp [hs]
  rw [← map_affine, map_measureReal_apply (by fun_prop) measurableSet_Ioi, e]

/-- For each `ε ≤ 1/2` the event has `P(A) > e^ε Q(A) + 1/3000` at `λ = 1/100`. -/
theorem realizedView_longBatch_event_gt {ε : ℝ} (hε : ε ≤ 1 / 2) :
    Real.exp ε * (realizedView (1 / 100) 1 1 longBatch.tail).real upperEvent + 1 / 3000
      < (realizedView (1 / 100) 1 1 longBatch).real upperEvent := by
  have p1 := gauss_Ioi (403 / 1000) (s := 1 / 200) (by norm_num) 0
  have p2 := gauss_Ioi (2 / 5) (s := 1 / 199) (by norm_num) (597 / 1000)
  rw [show (403 / 1000 : ℝ) + 1 / 200 * 0 = 403 / 1000 by norm_num, std_Ioi_zero] at p1
  rw [show (2 / 5 : ℝ) + 1 / 199 * (597 / 1000) = 403 / 1000 by norm_num] at p2
  rw [realizedView, realizedView, upperEvent, tagged_inr (by norm_num) _ measurableSet_Ioi,
    tagged_inr (by norm_num) _ measurableSet_Ioi, realizedMean_longBatch.1, realizedMean_longBatch.2, p1, p2]
  have b := std_Ioc_lower (a := 0) (b := 597 / 1000) (by norm_num)
  have hu : (gaussianReal 0 1).real (Set.Ioc 0 (597 / 1000)) + (gaussianReal 0 1).real (Set.Ioi (597 / 1000)) = 1 / 2 := by
    rw [← std_Ioi_zero, ← measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
  have hq : 0 ≤ (gaussianReal 0 1).real (Set.Ioi (597 / 1000)) := measureReal_nonneg
  set q := (gaussianReal 0 1).real (Set.Ioi (597 / 1000))
  have he : Real.exp ε ≤ 33 / 20 := (Real.exp_le_exp.2 hε).trans exp_half_lt.le
  have h3 : Real.exp ε * q ≤ 33 / 20 * q := by gcongr
  norm_num at b
  linarith [kap_gt]

/-- **The exact Rényi moment of two normal laws with different variances.** Let `v₁, v₂ > 0` and `w = α v₂ - (α - 1) v₁ > 0`. Then
the moment of order `α` of `N(m₁, v₁)` against `N(m₂, v₂)` is
`(√v₂ / √v₁)^α √(v₁ / w) e^(α (α - 1) (m₁ - m₂)² / (2 w))`. -/
theorem lintegral_rnDeriv_gaussian_var (α m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (h1 : 0 < v₁) (h2 : 0 < v₂)
    (hw : 0 < α * v₂ - (α - 1) * v₁) :
    gaussianReal m₁ v₁ ≪ gaussianReal m₂ v₂ ∧
      ∫⁻ x, (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) x ^ α ∂(gaussianReal m₂ v₂)
        = ENNReal.ofReal ((√v₂ / √v₁) ^ α * √(v₁ / (α * v₂ - (α - 1) * v₁))
            * Real.exp (α * (α - 1) * (m₁ - m₂) ^ 2 / (2 * (α * v₂ - (α - 1) * v₁)))) := by
  have h1' : (0 : ℝ) < v₁ := h1
  have h2' : (0 : ℝ) < v₂ := h2
  set w : ℝ := α * v₂ - (α - 1) * v₁ with hwdef
  set h : ℝ → ℝ := fun x => -(x - m₁) ^ 2 / (2 * v₁) + (x - m₂) ^ 2 / (2 * v₂) with hh
  have hr : 0 < √(v₂ : ℝ) / √(v₁ : ℝ) := by positivity
  have hfm : Measurable fun x => ENNReal.ofReal (√v₂ / √v₁ * Real.exp (h x)) := by fun_prop
  -- the density
  have hd : gaussianReal m₁ v₁
      = (gaussianReal m₂ v₂).withDensity fun x => ENNReal.ofReal (√v₂ / √v₁ * Real.exp (h x)) := by
    rw [gaussianReal_of_var_ne_zero _ h1.ne', gaussianReal_of_var_ne_zero _ h2.ne',
      ← withDensity_mul _ (measurable_gaussianPDF _ _) hfm]
    congr 1
    ext x
    rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    have e : Real.exp (-(x - m₁) ^ 2 / (2 * v₁)) = Real.exp (-(x - m₂) ^ 2 / (2 * v₂)) * Real.exp (h x) := by
      rw [← Real.exp_add]
      congr 1
      simp only [hh]
      ring
    rw [gaussianPDFReal, gaussianPDFReal, e, Real.sqrt_mul (by positivity) (v₁ : ℝ),
      Real.sqrt_mul (by positivity) (v₂ : ℝ)]
    field_simp
  -- the variance and the mean of the tilted law
  set v : ℝ≥0 := ⟨v₁ * v₂ / w, by positivity⟩ with hv
  have hvr : (v : ℝ) = v₁ * v₂ / w := rfl
  have hv0 : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hvr]
    positivity
  set m : ℝ := (α * v₂ * m₁ - (α - 1) * v₁ * m₂) / w with hm
  set K : ℝ := α * (α - 1) * (m₁ - m₂) ^ 2 / (2 * w) with hK
  have hpt : ∀ x, gaussianPDFReal m₂ v₂ x * (√v₂ / √v₁ * Real.exp (h x)) ^ α
      = (√v₂ / √v₁) ^ α * √(v₁ / w) * Real.exp K * gaussianPDFReal m v x := by
    intro x
    have e : Real.exp (-(x - m₂) ^ 2 / (2 * v₂)) * Real.exp (h x * α)
        = Real.exp K * Real.exp (-(x - m) ^ 2 / (2 * v)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hvr, hK, hm]
      simp only [hh]
      field_simp
      rw [hwdef]
      ring
    have e2 : √(2 * Real.pi * v) = √(2 * Real.pi) * (√v₂ * √(v₁ / w)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), hvr]
      congr 1
      ring
    have hs : 0 < √((v₁ : ℝ) / w) := by positivity
    rw [Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul, gaussianPDFReal, gaussianPDFReal, e2,
      Real.sqrt_mul (by positivity) (v₂ : ℝ)]
    calc _ = (√v₂ / √v₁) ^ α * (√(2 * Real.pi) * √v₂)⁻¹
          * (Real.exp (-(x - m₂) ^ 2 / (2 * v₂)) * Real.exp (h x * α)) := by ring
      _ = _ := by
        rw [e]
        field_simp
  refine ⟨by rw [hd]; exact withDensity_absolutelyContinuous _ _, ?_⟩
  have hae : ∀ᵐ x ∂(gaussianReal m₂ v₂), (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) x ^ α
      = ENNReal.ofReal ((√v₂ / √v₁ * Real.exp (h x)) ^ α) := by
    rw [hd]
    filter_upwards [Measure.rnDeriv_withDensity (gaussianReal m₂ v₂) hfm] with x hx
    rw [hx, ENNReal.ofReal_rpow_of_pos (by positivity)]
  rw [lintegral_congr_ae hae, gaussianReal_of_var_ne_zero _ h2.ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  have e3 : ∀ x, (gaussianPDF m₂ v₂ * fun x => ENNReal.ofReal ((√v₂ / √v₁ * Real.exp (h x)) ^ α)) x
      = ENNReal.ofReal ((√v₂ / √v₁) ^ α * √(v₁ / w) * Real.exp K) * gaussianPDF m v x := by
    intro x
    rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), hpt,
      ENNReal.ofReal_mul (by positivity)]
  simp only [e3]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hv0, mul_one]

/-- **The local bound holds at the order `49`** for the example with `200` records, in both directions: the release with the realized
divisor has the Rényi parameter `49/2`, which is the printed local parameter for `τ = q = σ = 1`. -/
theorem renyiLE_longBatch :
    RenyiLE 49 (printedLocalRho 1 1 1 49) (realizedMean 1 1 longBatch) (realizedMean 1 1 longBatch.tail) ∧
      RenyiLE 49 (printedLocalRho 1 1 1 49) (realizedMean 1 1 longBatch.tail) (realizedMean 1 1 longBatch) := by
  have hr : printedLocalRho 1 1 1 49 = 49 / 2 := by
    rw [printedLocalRho_one 1 1 (by norm_num)]
    norm_num
  have c1 : ((Real.toNNReal ((1 / 200) ^ 2) : ℝ≥0) : ℝ) = (1 / 200) ^ 2 := Real.coe_toNNReal _ (by positivity)
  have c2 : ((Real.toNNReal ((1 / 199) ^ 2) : ℝ≥0) : ℝ) = (1 / 199) ^ 2 := Real.coe_toNNReal _ (by positivity)
  have s1 : √(((1 : ℝ) / 200) ^ 2) = 1 / 200 := Real.sqrt_sq (by norm_num)
  have s2 : √(((1 : ℝ) / 199) ^ 2) = 1 / 199 := Real.sqrt_sq (by norm_num)
  have p1 : 0 < Real.toNNReal ((1 / 200) ^ 2) := Real.toNNReal_pos.2 (by norm_num)
  have p2 : 0 < Real.toNNReal ((1 / 199) ^ 2) := Real.toNNReal_pos.2 (by norm_num)
  -- both moments are at most `4 e^1000`
  have fin : ∀ {a b k : ℝ}, 0 ≤ b → a ≤ 2 → b ≤ 2 → k ≤ 1000 →
      a * b * Real.exp k ≤ Real.exp ((49 - 1) * (49 / 2)) := by
    intro a b k hb ha hb' hk
    have h4 : (4 : ℝ) ≤ Real.exp 176 := by linarith [Real.add_one_le_exp (176 : ℝ)]
    calc a * b * Real.exp k ≤ 4 * Real.exp 1000 := by
          gcongr
          nlinarith
      _ ≤ Real.exp 176 * Real.exp 1000 := by gcongr
      _ = _ := by rw [← Real.exp_add]; norm_num
  rw [hr, realizedMean_longBatch.1, realizedMean_longBatch.2]
  constructor
  · obtain ⟨ha, hm⟩ := lintegral_rnDeriv_gaussian_var 49 (403 / 1000) (2 / 5) p1 p2 (by rw [c1, c2]; norm_num)
    refine ⟨ha, hm.le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [c1, c2, s1, s2]
    refine fin (Real.sqrt_nonneg _) ?_ ?_ ?_
    · rw [show (49 : ℝ) = ((49 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    · rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    · norm_num
  · obtain ⟨ha, hm⟩ := lintegral_rnDeriv_gaussian_var 49 (2 / 5) (403 / 1000) p2 p1 (by rw [c1, c2]; norm_num)
    refine ⟨ha, hm.le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [c1, c2, s1, s2]
    refine fin (Real.sqrt_nonneg _) ?_ ?_ ?_
    · rw [show (49 : ℝ) = ((49 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    · rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    · norm_num

/-- **The inequality as printed fails for these parameters although the local bound holds for this pair at the order `49`**: `200` records, the
realized divisor, `λ = 1/100`, `T = τ = q = σ = C = 1`, `δ = 10^-5`. The divergence at the printed `ε` (integer orders, and real orders)
is above `1/3000 > 33 δ`. The local bound at this order is `renyiLE_longBatch`. -/
theorem realizedDivisor_longBatch_fails :
    ENNReal.ofReal (1 / 3000) < hockeyStick (printedServerEps (1 / 100) 1 1 1 1 (1 / 100000))
        (realizedView (1 / 100) 1 1 longBatch) (realizedView (1 / 100) 1 1 longBatch.tail) ∧
      ENNReal.ofReal (1 / 3000) < hockeyStick (printedServerEpsReal (1 / 100) 1 1 1 (1 / 100000))
        (realizedView (1 / 100) 1 1 longBatch) (realizedView (1 / 100) 1 1 longBatch.tail) ∧
      (33 : ℝ) * (1 / 100000) < 1 / 3000 := by
  have := isProbabilityMeasure_realizedView (lam := 1 / 100) (by norm_num) (by norm_num) 1 1
  have h : ∀ ε ≤ (1 / 2 : ℝ), ENNReal.ofReal (1 / 3000) < hockeyStick ε
      (realizedView (1 / 100) 1 1 longBatch) (realizedView (1 / 100) 1 1 longBatch.tail) := fun ε hε =>
    hockeyStick_gt_of_event (by norm_num) measurableSet_Ioi.inr_image (realizedView_longBatch_event_gt hε)
  exact ⟨h _ (printedServerEps_le.trans orderFortyNine_lt.le), h _ (printedServerEpsReal_le.trans orderFortyNine_lt.le),
    by norm_num⟩

/-! ### Part F: full participation, real orders -/

/-- **Full participation, real orders.** The same parameters as in `realizedDivisor_full_participation_fails`: `λ = 1`,
`T = τ = q = C = 1`, `σ = 10`, `δ = 10^-5`. The inequality as printed also fails for the infimum over all real orders `α > 1`. -/
theorem realizedDivisor_full_participation_fails_real :
    ENNReal.ofReal (1 / 180) < hockeyStick (printedServerEpsReal 1 1 1 10 (1 / 100000))
        (realizedView 1 10 1 [1, 1]) (realizedView 1 10 1 [1, 1].tail) := by
  have h : printedServerEpsReal 1 1 1 10 (1 / 100000) = printedServerEpsReal (1 / 100) 1 1 1 (1 / 100000) := by
    unfold printedServerEpsReal
    congr 1
    funext α
    ring
  rw [h]
  exact hockeyStick_realizedView_pair_gt one_pos le_rfl (by norm_num) one_pos (by simp)
    (printedServerEpsReal_le.trans orderFortyNine_lt.le)

end DPLean
