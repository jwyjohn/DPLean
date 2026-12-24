import DPLean.OneDirection.DPSGD
import DPLean.Extraction.Gaussian
import DPLean.Core.GDPTest
import DPLean.Sampling.ClientFirstBound

/-!
# Noisy cluster counts and noisy cluster centres, released together with the noise for one of them

We study Theorem 1 of SecPE (arXiv 2510.10990, version 1, 13 October 2025), repeated as Theorem 5 of its appendix. The theorem says: the
output of Algorithm 2 (all noisy cluster counts and all noisy cluster centres), with the weights, the sampling rates and the noise scale
of Algorithm 1 for one round, is `(p, r)`-secret-protected.

**The reading.**

* Protection means the reconstruction game with a random index: the target is the index of a candidate value of the secret. Appendix C.1
  of SecPE uses this game, and so does Definition 3.1 of Hush! (arXiv 2506.00201, version 1). The displayed Definition 3.1 of SecPE names a
  fixed secret as the target, so the game is an interpretation.
* The observer receives every noisy count and every noisy centre. All noises are independent and Gaussian.
* The public clusters are fixed and known. Each vector goes to a nearest public centre.
* The linear program of Algorithm 1 maximizes the total weight. This is an interpretation of the displayed objective.

**Under this reading, the guarantee as printed fails for these parameters:**

* `p = 1/4`, `r = Φ(Φ⁻¹(1/4) + 1)`, four public clusters of the size `100`, one private record, one protected secret with four candidate
  values. The success of an attack is more than `0.6324`, and `r < 0.63`. This example is far from the prior and the dataset sizes of the
  experiments of the paper. It is a mathematical counterexample to the general inequality.
* `p = 10⁻⁴`, `r = 10⁻³`, 800 public clusters of the size `100`, two private records and two secrets. The attacked secret has 10000
  candidate values with equal probabilities, and these have 799 different vectors. The success of an attack is more than `0.001068`.

The prior `p = 10⁻⁴`, the ratio `r / p = 10` and the number 800 of clusters occur in the experiments of the paper. The private dataset, the
public centres, the cluster sizes and the one round of the examples are constructed (the experiments have 5 or 10 rounds). So this file
gives no reconstruction result for the models or the datasets of the paper.

**What stays valid.** The bound for the counts alone (`counts_alone_gdp`) and the bound for the centres alone (`centers_alone_gdp`, for
public centres in the ball of the radius `R`) stay valid. The step from a common comparison experiment to secret protection also stays
valid: `measureSecretProtected_of_dominates` proves it for measurable randomized attacks and a dominating experiment that satisfies the
test budget.

**Repair.** For one round, both noise standard deviations multiplied by `√2` restore the guarantee, under the hypotheses of `OneRoundClaim`
and `0 < p < 1` for each secret. For `T` adaptive rounds the same factor is sufficient if the product of `T` independent scalar experiments
satisfies the test budget `(p, r)`. The public clusters can depend measurably on the earlier outputs. The sampling rates stay fixed.

## The setting

`PublicClusters` has the public size `n_k`, the public centre `c_k` and the assignment rule. A sample `S` of the private records is drawn
with the rates `ρ_i`. Each private vector is clipped to the radius `R`, and goes to its cluster. The mechanism computes the new counts and
the new centres (`newCount`, `newCenter`). It adds Gaussian noise with the standard deviation `σ` to each count, and with the standard
deviation `2 R σ / n_k` to each coordinate of the centre `k` (`jointRelease`, `sampledRelease`).

`secretBudget` and `printedRate` (`ρ_i = w_i / ((max w) (∑ w))`) are the displayed budget and sampling formulas. `OptimalWeights` maximizes
the total weight under nonnegativity and the budget constraints of the secrets. This is the objective of Hush! and of the explanation of
Equation (6) in SecPE. **`OptimalWeights` omits the printed upper bound `w_i ≤ 1` of Equation (6).** The omission has consequences: for
other parameters it accepts a weight that the printed program excludes (`optimalWeights_two`). If a record carries no secret, the program
without the bound has no optimal solution (this remark is not in Lean). `BoxedOptimalWeights` has the printed bound. The weights of the
two examples satisfy the bound, and under the constraints they maximize every single weight. So the claim with the printed bound fails for
the same two examples (`not_boxedOneRoundClaim_four`, `not_boxedOneRoundClaim_many`), and the repair also holds for it
(`boxedOneRoundClaim_sqrt_two`).

`IsPrintedScale` requires a least positive noise scale that satisfies every scalar budget. For finitely many secrets with individual
positive minima, this is the maximum that Algorithm 1 takes. **A least positive scale does not always exist**: for some parameters each
positive scale satisfies the budgets (`not_isPrintedScale_half`). In the two examples the least scale exists, and Lean proves it.

`OneRoundClaim lam` is the claim for one round with the noise multiplied by `lam`. Its hypotheses are: assignment to a nearest public
centre, positive public sizes, a positive radius, public centres in the ball of the radius `R`, optimal weights, sampling rates in
`[0, 1]`, and an attained least positive noise scale. The candidates differ only in the protected records.

| Modelling choice | Relation to the paper |
|---|---|
| The observer sees all counts and all centres | matches: this is the stated output of Algorithm 2 |
| Public centres and public sizes are known | matches: they come from public data |
| Every public cluster has a positive size | the displayed noise formula divides by the size |
| Independent noises | the usual implementation; the paper does not specify a correlation |
| Private vectors clipped to the radius `R` | matches |
| Public centres in the ball of the radius `R` | not displayed in the theorem; the printed proof uses it. The examples satisfy it |
| The objective of the linear program is the total weight | an interpretation, see above |
| The bound `w_i ≤ 1` | printed; only in `BoxedOptimalWeights`. The examples satisfy it |
| Rates, weights and noise scale of the examples | computed from the displayed formulas |
| The printed rates are probabilities | a hypothesis here; it can fail (`printedRate_eq_two`). The examples satisfy it |
| A least positive noise scale exists | a hypothesis here; it can fail (`not_isPrintedScale_half`). The examples satisfy it |
| Each record is in the sample independently | as in the analysis of the paper |
| The observer does not see which records are in the sample | as in Algorithm 2: only the noisy statistics are released |
| Assignment to a fixed nearest public centre | the wording of Theorems 1 and 5. Algorithm 2 uses the centre variable again for a running sum; this file has no processing order |
| Euclidean distance | the choice of the examples. The repair permits each fixed public assignment rule |
| Random index of the candidate, the other records are fixed | matches Appendix C.1 |
| Protected records, weights, rates and noise scale | equal for all candidate values |
| Different candidate values can have the same vector | permitted; the second example uses it |
| Comparison with the release without the protected records | matches the appendix; the public parameters and the rates stay the same |
| The centres after a change have a new denominator `n + m + 1` | exact here; the printed noise scale uses the bound `2 R / n` |
| The public clusters are given | the public clustering algorithm and the embedding model are not formalized |

## The results

* `jointRelease_gdp_iff`, `jointRelease_gdp_iff_remove`: the exact Gaussian parameter of the joint release if one sampled record is added
  or removed. Let `x` be its clipped vector, `n` the public size of its cluster, and `n + m` and `c` the size and the centre of this cluster
  in the background. The parameter is `√(1 + (n ‖x - c‖ / (2 R (n + m + 1))) ^ 2) / σ` (`jointParam`). It is more than `1 / σ` if `x ≠ c`
  (`one_div_lt_jointParam`). If the public centres are in the ball of the radius `R`, it is less than `√2 / σ` (`jointParam_lt`).
* `one_record_gdp_iff`, `one_record_not_gdp_one`: one public record at `-1` and one private record at `1`, with `R = σ = 1`: the exact
  parameter is `√5 / 2`. The scalar parameter `1 / σ` of the printed proof is `1`.
* `isLUB_jointParam`: for opposite vectors of the norm `R`, one cluster and an empty background, the least upper bound of the joint
  parameter over the positive cluster sizes is `√2 / σ`. It is not attained. `scalar_domination_iff`: in this family, `√2` is the smallest
  noise factor that gives the scalar parameter `1 / σ` for all cluster sizes.
* `four_printed_parameters`, `four_secrets_success`, `four_secrets_not_protected`, `not_oneRoundClaim_four`: the example with one secret
  and four candidate values. Algorithm 1 gives the weight `1`, the rate `1` and `σ = 1`. The success of the attack is exactly
  `winProb 3 (√(1 + (98/101)²))` (`four_winProb_gt`; `fourBudget_lt` is the bound for the budget).
* `many_printed_parameters`, `many_secrets_success`, `many_success_gt`, `many_secrets_not_protected`, `not_oneRoundClaim_many`: the example
  with 800 clusters. The rate is `q = 1 / (2 η)`, between `0.79` and `0.7953` (`manyRate_mem`).
* `not_boxedOneRoundClaim_four`, `not_boxedOneRoundClaim_many`, `boxedOneRoundClaim_sqrt_two`: the same with the printed bound `w_i ≤ 1`.
* `oneRoundClaim_sqrt_two`, `repaired_release_protected`: the repaired guarantee for one round. The second theorem does not use that the
  weights are optimal or that the scale is the least one. `repaired_run_protected`: the repaired guarantee for `T` adaptive rounds. Its
  hypothesis is the test budget for `T` independent copies of the scalar experiment. It does not prove that a least scale for `T` rounds
  exists.
* `MeasureSecretProtected.bind`: a public random function of the output keeps the protection.
* `counts_alone_gdp`, `centers_alone_gdp`: all counts alone, and all centres alone, satisfy the `1 / σ`-GDP upper bound. The bound for the
  centres uses public centres in the ball of the radius `R`.
* `testBound_of_scalarPower`, `scalarPower_le_of_testBound`: for one round, the calibration of Algorithm 1 is a condition on all tests.
* `measureSecretProtected_of_card_mul_lt`: the protection is an empty statement if the number of candidates times `p` is less than `1`. In
  the two examples this product is `1`, and the uniform prior is admissible.

## The proof

*Exact parameter.* Divide each coordinate of the output by its noise. The pair is then a Gaussian pair with the identity covariance in a
Hilbert space, and its exact parameter is the norm of the displacement. The count gives `1 / σ`, and the centre gives a second,
orthogonal coordinate. The printed proof bounds the two coordinates separately, and then uses the scalar parameter `1 / σ` for the pair.

*Attack.* The private vector `x_i` is nearest to the centre `c_i` and almost opposite to it. If it is sampled, only the cluster `i` moves,
by `√(1 + (98/101)²) / σ` in units of the noise. The attacker projects each cluster on the known direction of its displacement and takes the
largest score. In the second example several candidate values have the same vector. There the attacker guesses one fixed candidate for each
vector. The success is given by a one-dimensional integral (`winProb`). A finite sum with rational bounds for `Φ` gives the lower bounds.

*Repair.* Conditional on the background, `ℓ` sampled protected records move the whitened mean by at most `√2 ℓ / σ`. With both noise scales
multiplied by `√2`, the scalar mixture of Algorithm 1 dominates the pair of the release and the release without the protected records.
This second law is the same for all candidate values. Domination composes over adaptive rounds. Then an affine upper bound for the power
of the tests of the scalar experiment gives the bound `r` for each prior with the cap `p`.

## Limits

* The examples use the counts and the centres. An example in which the observer sees only the final synthetic texts is not in Lean.
* Numerical values (not in Lean; the audit report `reviews/codex_scan10_lean_audit_d4.md` computed them again). For four candidate values the
  success is approximately `0.671804`, and the budget is approximately `0.627603`. For 800 clusters the success is approximately
  `0.001158119`. The same attack with 400 clusters has a success of approximately `0.000957776`, less than the budget `0.001`. So this attack
  gives no counterexample with 400 clusters.
* `√2` is a sufficient factor for secret protection. This file does not say that it is the smallest one for secret protection.
* In `secpeRun` the clusters of a round are a fixed function of the earlier outputs. Public random choices between the rounds are not
  modelled there. The rates, the radius and the noise scale are the same in all rounds.
* The paper says that its experiments approximate the Gaussian mixture by one Gaussian. This file does not examine that approximation, the
  published conference text, or the actual text generators.

## Earlier work

The verdict of the audit report `reviews/codex_scan10_lean_audit_d4.md` (Section 2.11) is PARTLY KNOWN.

* The displacement of the Gaussian pair and the noise factor `√2`: FOLLOWS EASILY from known results. The audit report names Balle and Wang
  (arXiv 1805.06530, version 2), Theorem 8, for the exact Gaussian mechanism, and Dong, Roth and Su (arXiv 1905.02383), Theorem 3.2 and
  Corollary 3.3, for the composition of independent Gaussian contributions.
* The joint accounting for a noisy sum and a noisy count of a cluster: KNOWN. The audit report names FastLloyd (arXiv 2405.02437). Its
  accounting adds the squares of the two parameters. An equal division of the squared budget gives the factor `√2`.
* The sampled scalar comparison experiment and the game with a random index: KNOWN. The audit report names Hush! (arXiv 2506.00201,
  version 1), Section 4 and Definition 3.1.
* The two violations of the reconstruction bound for the joint release of counts and centres: NOT FOUND. We did not find an earlier report.
  Two later papers on private text synthesis were read (arXiv 2609.10104, version 2, and arXiv 2610.11285, version 1). They do not report
  the problem.
* The audit report also names work on the composition of maximal leakage by Issa and co-authors as background for the reconstruction game.
  It read only abstracts for one of these papers. These results do not give the joint Gaussian analysis of this file.

The referee report is `reviews/codex_scan9_synth_check.md`, Sections 3 and 7.2.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

namespace CountCenter

section Definitions

variable {κ ι E : Type*} [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The public clusters of Algorithm 2 of SecPE. The cluster `k` has `size k` public records and the public centre `center k`, and
`assign` is the assignment rule. The observer knows all three. The paper assigns a vector to the nearest centre (`IsNearest`). -/
structure PublicClusters (κ E : Type*) where
  size : κ → ℕ
  center : κ → E
  assign : E → κ

/-- The assignment rule of the paper with the Euclidean distance: a vector goes to a nearest public centre (any rule for ties). -/
def PublicClusters.IsNearest (G : PublicClusters κ E) : Prop :=
  ∀ y k, dist y (G.center (G.assign y)) ≤ dist y (G.center k)

variable (G : PublicClusters κ E) (R : ℝ) (x : ι → E) (S : Finset ι)

/-- The sampled private records that go to the cluster `k`. Each private vector is clipped to the radius `R` before. -/
noncomputable def members (k : κ) : Finset ι := S.filter fun i => G.assign (clip R (x i)) = k

/-- The size of the cluster `k` after the private records of the sample `S` are added. -/
noncomputable def newCount (k : κ) : ℝ := G.size k + #(members G R x S k)

/-- The centre (mean) of the cluster `k` after the clipped private vectors of the sample `S` are added. -/
noncomputable def newCenter (k : κ) : E :=
  (newCount G R x S k)⁻¹ • ((G.size k : ℝ) • G.center k + ∑ i ∈ members G R x S k, clip R (x i))

/-- The exact Gaussian parameter of the joint release for the record `i` and the background `S` (`jointRelease_gdp_iff`). Let the
cluster of the record have the public size `n`, and in the background the size `n + m` and the centre `c`. The value is `√(1 + (n /
(n + m + 1) * ‖x - c‖ / (2 R)) ^ 2) / σ`. The `1` comes from the count, and the square comes from the centre. -/
noncomputable def jointParam (σ : ℝ) (i : ι) : ℝ :=
  1 / σ * √(1 + (G.size (G.assign (clip R (x i))) / (newCount G R x S (G.assign (clip R (x i))) + 1) *
    (‖clip R (x i) - newCenter G R x S (G.assign (clip R (x i)))‖ / (2 * R))) ^ 2)

end Definitions

section Release

variable {κ ι E : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (κ E) in
/-- Independent standard Gaussian noise: one number and one vector for each cluster. (The paper does not specify a correlation.) -/
noncomputable def stdNoise : Measure (κ → ℝ × E) := Measure.pi fun _ => (gaussianReal 0 1).prod (stdGaussian E)

/-- All noisy counts and all noisy centres, released together: the count `N k` with the standard deviation `σ`, and the centre `C k`
with the standard deviation `s k` in each coordinate. -/
noncomputable def noisyRelease (σ : ℝ) (s : κ → ℝ) (N : κ → ℝ) (C : κ → E) : Measure (κ → ℝ × E) :=
  (stdNoise κ E).map fun z k => (N k + σ * (z k).1, C k + s k • (z k).2)

/-- **The joint release** of Algorithm 2 of SecPE for the sample `S`, with the printed noise scales: `σ` for each count, and `2 R σ
/ n_k` for each coordinate of the centre of the cluster `k`. The observer sees all counts and all centres. -/
noncomputable def jointRelease (G : PublicClusters κ E) (R σ : ℝ) (x : ι → E) (S : Finset ι) : Measure (κ → ℝ × E) :=
  noisyRelease σ (fun k => 2 * R * σ / G.size k) (newCount G R x S) (newCenter G R x S)

end Release

section Whitening

/-- The Hilbert space of the whitened output. -/
abbrev Whitened (κ E : Type*) : Type _ := PiLp 2 fun _ : κ => WithLp 2 (ℝ × E)

/-- The identity from the output space to `Whitened`. -/
def toWhitened {κ E : Type*} (z : κ → ℝ × E) : Whitened κ E := WithLp.toLp 2 fun k => WithLp.toLp 2 (z k)

/-- The identity from `Whitened` to the output space. -/
def ofWhitened {κ E : Type*} (z : Whitened κ E) : κ → ℝ × E := fun k => WithLp.ofLp (z k)

lemma measurable_toWhitened {κ E : Type*} [MeasurableSpace E] : Measurable (toWhitened : (κ → ℝ × E) → Whitened κ E) := by
  unfold toWhitened
  fun_prop

lemma measurable_ofWhitened {κ E : Type*} [MeasurableSpace E] : Measurable (ofWhitened : Whitened κ E → κ → ℝ × E) := by
  unfold ofWhitened
  fun_prop

variable {κ ι E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

instance : IsProbabilityMeasure (stdNoise κ E) := by unfold stdNoise; infer_instance

/-- The noise of the release is the standard Gaussian law of the Hilbert space `Whitened κ E`. -/
lemma stdNoise_map : (stdNoise κ E).map toWhitened = stdGaussian (Whitened κ E) := by
  have h1 : (stdNoise κ E).map toWhitened =
      (Measure.pi fun _ : κ => ((gaussianReal 0 1).prod (stdGaussian E)).map (WithLp.toLp 2)).map (WithLp.toLp 2) := by
    rw [← Measure.pi_map_pi (fun _ => by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have : IsProbabilityMeasure ((stdNoise κ E).map toWhitened) := inferInstance
  apply Measure.ext_of_charFun (E := Whitened κ E)
  ext t
  rw [h1, charFun_pi, charFun_stdGaussian]
  simp_rw [charFun_prod, charFun_stdGaussian, charFun_gaussianReal, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  rw [← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  simp_rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_zero, zero_mul, one_mul, zero_sub, WithLp.fst, WithLp.snd]
  ring

/-- The whitened displacement of two pairs of means. -/
noncomputable def whitenShift (σ : ℝ) (s : κ → ℝ) (N N' : κ → ℝ) (C C' : κ → E) : Whitened κ E :=
  WithLp.toLp 2 fun k => WithLp.toLp 2 ((N' k - N k) / σ, (s k)⁻¹ • (C' k - C k))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_sq_whitenShift (σ : ℝ) (s : κ → ℝ) (N N' : κ → ℝ) (C C' : κ → E) :
    ‖whitenShift σ s N N' C C'‖ ^ 2 = ∑ k, (((N' k - N k) / σ) ^ 2 + (‖C' k - C k‖ / s k) ^ 2) := by
  rw [whitenShift, PiLp.norm_sq_eq_of_L2]
  simp_rw [WithLp.prod_norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ‖(N' k - N k) / σ‖ ^ 2 + ‖(s k)⁻¹ • (C' k - C k)‖ ^ 2 = _
  rw [norm_smul, norm_inv, mul_pow, inv_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow ‖_‖]
  ring

variable {σ : ℝ} {s : κ → ℝ} {N N' : κ → ℝ} {C C' : κ → E}

/-- The affine map from the whitened noise to the release. -/
private noncomputable def dewhiten (σ : ℝ) (s : κ → ℝ) (N : κ → ℝ) (C : κ → E) (z : Whitened κ E) : κ → ℝ × E :=
  fun k => (N k + σ * (ofWhitened z k).1, C k + s k • (ofWhitened z k).2)

omit [Fintype κ] [FiniteDimensional ℝ E] in
private lemma measurable_dewhiten : Measurable (dewhiten σ s N C) := by
  have := measurable_ofWhitened (κ := κ) (E := E)
  unfold dewhiten
  fun_prop

/-- The inverse map. -/
private noncomputable def rewhiten (σ : ℝ) (s : κ → ℝ) (N : κ → ℝ) (C : κ → E) (y : κ → ℝ × E) : Whitened κ E :=
  toWhitened fun k => (((y k).1 - N k) / σ, (s k)⁻¹ • ((y k).2 - C k))

omit [Fintype κ] [FiniteDimensional ℝ E] in
private lemma measurable_rewhiten : Measurable (rewhiten σ s N C) := by
  have := measurable_toWhitened (κ := κ) (E := E)
  unfold rewhiten
  fun_prop

omit [Fintype κ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rewhiten_dewhiten (hσ : 0 < σ) (hs : ∀ k, 0 < s k) (z : Whitened κ E) :
    rewhiten σ s N C (dewhiten σ s N C z) = z := by
  refine PiLp.ext fun k => ?_
  simp only [rewhiten, dewhiten, toWhitened, ofWhitened]
  rw [add_sub_cancel_left, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hs k).ne', one_smul,
    mul_div_cancel_left₀ _ hσ.ne']

lemma noisyRelease_eq : noisyRelease σ s N C = (isoGaussian (Whitened κ E) 1).map (dewhiten σ s N C) := by
  have : isoGaussian (Whitened κ E) 1 = stdGaussian (Whitened κ E) := by
    simp [isoGaussian]
  rw [this, ← stdNoise_map, Measure.map_map measurable_dewhiten measurable_toWhitened]
  rfl

lemma noisyRelease_eq_shift (hσ : 0 < σ) (hs : ∀ k, 0 < s k) : noisyRelease σ s N' C' =
    ((isoGaussian (Whitened κ E) 1).map fun z => z + whitenShift σ s N N' C C').map (dewhiten σ s N C) := by
  rw [noisyRelease_eq, Measure.map_map measurable_dewhiten (by fun_prop)]
  congr 1
  funext z k
  simp only [dewhiten, whitenShift, ofWhitened, Function.comp_apply, PiLp.add_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
  refine Prod.ext ?_ ?_
  · dsimp only
    field_simp
    ring
  · dsimp only
    rw [smul_add, smul_smul, mul_inv_cancel₀ (hs k).ne', one_smul]
    abel

instance : IsProbabilityMeasure (noisyRelease σ s N C) := by
  unfold noisyRelease
  infer_instance

/-- A curve for two releases is a curve for the whitened Gaussian pair. -/
theorem indist_noisyRelease_iff (hσ : 0 < σ) (hs : ∀ k, 0 < s k) {c : Curve} :
    Indist c (noisyRelease σ s N C) (noisyRelease σ s N' C') ↔
      Indist c (isoGaussian (Whitened κ E) 1) ((isoGaussian (Whitened κ E) 1).map fun z => z + whitenShift σ s N N' C C') := by
  have hinv : ∀ P : Measure (Whitened κ E), (P.map (dewhiten σ s N C)).map (rewhiten σ s N C) = P := fun P => by
    rw [Measure.map_map measurable_rewhiten measurable_dewhiten]
    convert Measure.map_id using 2
    funext z
    exact rewhiten_dewhiten hσ hs z
  rw [noisyRelease_eq, noisyRelease_eq_shift (N := N) (C := C) hσ hs]
  constructor
  · intro h
    have := h.map (measurable_rewhiten (σ := σ) (s := s) (N := N) (C := C))
    rwa [hinv, hinv] at this
  · intro h
    exact h.map measurable_dewhiten

/-- **The exact Gaussian parameter of two releases with the same noise.** -/
theorem noisyRelease_gdp_iff (hσ : 0 < σ) (hs : ∀ k, 0 < s k) (hne : whitenShift σ s N N' C C' ≠ 0) {μ : ℝ} :
    Indist (Curve.gdp μ) (noisyRelease σ s N C) (noisyRelease σ s N' C') ↔ ‖whitenShift σ s N N' C C'‖ ≤ μ := by
  rw [indist_noisyRelease_iff hσ hs, isoGaussian_gdp_iff one_pos hne, div_one]

end Whitening

section Step

variable {κ ι E : Type*} [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : PublicClusters κ E} {R : ℝ} {x y : ι → E} {S : Finset ι}

lemma newCount_pos (hG : ∀ k, 0 < G.size k) (k : κ) : 0 < newCount G R x S k := by
  have : (0 : ℝ) < G.size k := by exact_mod_cast hG k
  unfold newCount
  positivity

lemma members_congr (h : ∀ i ∈ S, x i = y i) (k : κ) : members G R x S k = members G R y S k :=
  filter_congr fun i hi => by rw [h i hi]

lemma newCount_congr (h : ∀ i ∈ S, x i = y i) : newCount G R x S = newCount G R y S := by
  funext k
  rw [newCount, newCount, members_congr h]

lemma newCenter_congr (h : ∀ i ∈ S, x i = y i) : newCenter G R x S = newCenter G R y S := by
  funext k
  rw [newCenter, newCenter, newCount_congr h, members_congr h]
  congr 2
  exact sum_congr rfl fun i hi => by rw [h i (mem_of_mem_filter i hi)]

variable [DecidableEq ι]

lemma members_insert_self {i : ι} : members G R x (insert i S) (G.assign (clip R (x i))) =
    insert i (members G R x S (G.assign (clip R (x i)))) := by
  simp [members, filter_insert]

lemma members_insert_of_ne {i : ι} {k : κ} (hk : k ≠ G.assign (clip R (x i))) :
    members G R x (insert i S) k = members G R x S k := by
  simp [members, filter_insert, hk.symm]

lemma newCount_insert_self {i : ι} (hi : i ∉ S) : newCount G R x (insert i S) (G.assign (clip R (x i))) =
    newCount G R x S (G.assign (clip R (x i))) + 1 := by
  have hi' : i ∉ members G R x S (G.assign (clip R (x i))) := fun h => hi (mem_of_mem_filter i h)
  rw [newCount, newCount, members_insert_self, card_insert_of_notMem hi']
  push_cast
  ring

/-- **One more record.** The count of its cluster grows by `1`, and the centre `c` moves by `(x - c) / (n + m + 1)`. -/
theorem newCenter_insert_sub (hG : ∀ k, 0 < G.size k) {i : ι} (hi : i ∉ S) :
    newCenter G R x (insert i S) (G.assign (clip R (x i))) - newCenter G R x S (G.assign (clip R (x i))) =
      (newCount G R x S (G.assign (clip R (x i))) + 1)⁻¹ • (clip R (x i) - newCenter G R x S (G.assign (clip R (x i)))) := by
  have h0 := newCount_pos (R := R) (x := x) (S := S) hG (G.assign (clip R (x i)))
  have hi' : i ∉ members G R x S (G.assign (clip R (x i))) := fun h => hi (mem_of_mem_filter i h)
  have h1 : (newCount G R x S (G.assign (clip R (x i)))) • newCenter G R x S (G.assign (clip R (x i))) =
      (G.size (G.assign (clip R (x i))) : ℝ) • G.center (G.assign (clip R (x i))) +
        ∑ i ∈ members G R x S (G.assign (clip R (x i))), clip R (x i) := by
    rw [newCenter, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have h2 : newCenter G R x (insert i S) (G.assign (clip R (x i))) = (newCount G R x S (G.assign (clip R (x i))) + 1)⁻¹ •
      ((newCount G R x S (G.assign (clip R (x i)))) • newCenter G R x S (G.assign (clip R (x i))) + clip R (x i)) := by
    rw [h1, newCenter, newCount_insert_self hi, members_insert_self, sum_insert hi']
    congr 1
    abel
  rw [h2]
  generalize newCenter G R x S (G.assign (clip R (x i))) = c
  generalize newCount G R x S (G.assign (clip R (x i))) = N at h0
  have h3 : c = (N + 1)⁻¹ • ((N + 1) • c) := by
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  nth_rw 2 [h3]
  rw [← smul_sub]
  congr 1
  rw [add_smul, one_smul]
  abel

lemma newCenter_insert_of_ne {i : ι} {k : κ} (hk : k ≠ G.assign (clip R (x i))) :
    newCenter G R x (insert i S) k = newCenter G R x S k := by
  rw [newCenter, newCenter, newCount, newCount, members_insert_of_ne hk]

omit [DecidableEq ι] in
/-- The centre is a weighted mean, so its norm is at most `R`. -/
lemma norm_newCenter_le (hR : 0 ≤ R) (hG : ∀ k, 0 < G.size k) (hc : ∀ k, ‖G.center k‖ ≤ R) (k : κ) :
    ‖newCenter G R x S k‖ ≤ R := by
  have h0 := newCount_pos (R := R) (x := x) (S := S) hG k
  rw [newCenter, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(G.size k : ℝ) • G.center k‖ ≤ G.size k * R := by
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hc k) (Nat.cast_nonneg _)
  have h2 : ‖∑ i ∈ members G R x S k, clip R (x i)‖ ≤ #(members G R x S k) * R := by
    refine (norm_sum_le_of_le _ fun i _ => norm_clip_le hR _).trans ?_
    simp
  rw [newCount]
  linarith

omit [DecidableEq ι] in
lemma jointParam_nonneg {σ : ℝ} (hσ : 0 < σ) (i : ι) : 0 ≤ jointParam G R x S σ i := by
  unfold jointParam; positivity

omit [DecidableEq ι] in
/-- **The sensitivity of the joint release** is strictly less than `√2`, if the public centres are in the ball of the radius `R`: the
count gives `1`, and the centre gives less than `1`. -/
theorem jointParam_lt (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hc : ∀ k, ‖G.center k‖ ≤ R) {σ : ℝ} (hσ : 0 < σ) (i : ι) :
    jointParam G R x S σ i < √2 / σ := by
  rw [jointParam, div_mul_eq_mul_div, one_mul]
  refine div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity) ?_) hσ
  set k := G.assign (clip R (x i))
  have h0 := newCount_pos (R := R) (x := x) (S := S) hG k
  have h1 : (G.size k : ℝ) / (newCount G R x S k + 1) < 1 := by
    rw [div_lt_one (by linarith), newCount]
    have : (0 : ℝ) ≤ #(members G R x S k) := Nat.cast_nonneg _
    linarith
  have h2 : ‖clip R (x i) - newCenter G R x S k‖ / (2 * R) ≤ 1 := by
    rw [div_le_one (by positivity)]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_clip_le hR.le (x i), norm_newCenter_le (x := x) (S := S) hR.le hG hc k]
  have h3 : 0 ≤ (G.size k : ℝ) / (newCount G R x S k + 1) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have h4 : 0 ≤ ‖clip R (x i) - newCenter G R x S k‖ / (2 * R) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 h3
  nlinarith [mul_nonneg h3 h4]

omit [DecidableEq ι] in
/-- The joint parameter is strictly larger than the scalar parameter `1 / σ` of the count, if the record is not at the centre. -/
theorem one_div_lt_jointParam (hR : 0 < R) (hG : ∀ k, 0 < G.size k) {σ : ℝ} (hσ : 0 < σ) {i : ι}
    (hne : clip R (x i) ≠ newCenter G R x S (G.assign (clip R (x i)))) : 1 / σ < jointParam G R x S σ i := by
  rw [jointParam]
  refine lt_mul_of_one_lt_right (by positivity) ?_
  rw [Real.lt_sqrt zero_le_one, one_pow, lt_add_iff_pos_right]
  have h1 := newCount_pos (R := R) (x := x) (S := S) hG (G.assign (clip R (x i)))
  have h2 : (0 : ℝ) < G.size (G.assign (clip R (x i))) := by exact_mod_cast hG _
  have h3 := norm_sub_pos_iff.2 hne
  positivity

end Step

section Exact

variable {κ ι E : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : PublicClusters κ E} {R σ : ℝ} {x : ι → E} {S : Finset ι}

/-- The scale of the noise on the centre. -/
noncomputable def centerScale (G : PublicClusters κ E) (R σ : ℝ) (k : κ) : ℝ := 2 * R * σ / G.size k

omit [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma centerScale_pos (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hσ : 0 < σ) (k : κ) : 0 < centerScale G R σ k := by
  have : (0 : ℝ) < G.size k := by exact_mod_cast hG k
  unfold centerScale
  positivity

/-- The norm of the whitened displacement for one more record. -/
lemma norm_whitenShift_insert (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hσ : 0 < σ) {i : ι} (hi : i ∉ S) :
    ‖whitenShift σ (centerScale G R σ) (newCount G R x S) (newCount G R x (insert i S)) (newCenter G R x S)
      (newCenter G R x (insert i S))‖ = jointParam G R x S σ i := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_whitenShift, jointParam, ← Real.sqrt_sq (one_div_pos.2 hσ).le,
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [sum_eq_single (G.assign (clip R (x i))) (fun k _ hk => ?_) (fun h => absurd (mem_univ _) h)]
  · have h1 := newCount_pos (R := R) (x := x) (S := S) hG (G.assign (clip R (x i)))
    have h2 : (0 : ℝ) < G.size (G.assign (clip R (x i))) := by exact_mod_cast hG _
    rw [newCenter_insert_sub hG hi, newCount_insert_self hi, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_of_nonneg (by positivity), centerScale]
    field_simp
  · rw [newCenter_insert_of_ne hk, newCount, newCount, members_insert_of_ne hk]
    simp

/-- **The sensitivity for several records.** The records of `T` go to the background `B`, one after the other. -/
lemma norm_whitenShift_union_le (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hc : ∀ k, ‖G.center k‖ ≤ R) (hσ : 0 < σ)
    (B T : Finset ι) (hBT : Disjoint B T) :
    ‖whitenShift σ (centerScale G R σ) (newCount G R x B) (newCount G R x (B ∪ T)) (newCenter G R x B)
      (newCenter G R x (B ∪ T))‖ ≤ #T * (√2 / σ) := by
  induction T using Finset.induction_on with
  | empty => simp [whitenShift, show (fun _ : κ => WithLp.toLp 2 ((0 : ℝ), (0 : E))) = 0 from rfl]
  | insert i T hi ih =>
    rw [disjoint_insert_right] at hBT
    have hi' : i ∉ B ∪ T := by simp [hBT.1, hi]
    have hsplit : ∀ (N N' N'' : κ → ℝ) (C C' C'' : κ → E), whitenShift σ (centerScale G R σ) N N'' C C'' =
        whitenShift σ (centerScale G R σ) N N' C C' + whitenShift σ (centerScale G R σ) N' N'' C' C'' := by
      intro N N' N'' C C' C''
      refine PiLp.ext fun k => (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
      · simp only [whitenShift, PiLp.add_apply, WithLp.ofLp_add, Prod.fst_add]
        ring
      · simp only [whitenShift, PiLp.add_apply, WithLp.ofLp_add, Prod.snd_add]
        rw [← smul_add]
        congr 1
        abel
    rw [union_insert, hsplit _ (newCount G R x (B ∪ T)) _ _ (newCenter G R x (B ∪ T)) _, card_insert_of_notMem hi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_whitenShift_insert hR hG hσ hi']
    have := (jointParam_lt (x := x) (S := B ∪ T) hR hG hc hσ i).le
    push_cast
    linarith [ih hBT.2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [DecidableEq ι] in
instance : IsProbabilityMeasure (jointRelease G R σ x S) := by unfold jointRelease; infer_instance

/-- **The exact Gaussian parameter of the joint release.** The two samples differ in one record `i`, and the observer sees all noisy
counts and all noisy centres. The pair is `μ`-GDP exactly for `μ ≥ jointParam`. -/
theorem jointRelease_gdp_iff (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hσ : 0 < σ) {i : ι} (hi : i ∉ S) {μ : ℝ} :
    Indist (Curve.gdp μ) (jointRelease G R σ x S) (jointRelease G R σ x (insert i S)) ↔ jointParam G R x S σ i ≤ μ := by
  have h := norm_whitenShift_insert (x := x) hR hG hσ hi
  have hpos : 0 < jointParam G R x S σ i := by
    unfold jointParam
    have : 0 < √(1 + (G.size (G.assign (clip R (x i))) / (newCount G R x S (G.assign (clip R (x i))) + 1) *
      (‖clip R (x i) - newCenter G R x S (G.assign (clip R (x i)))‖ / (2 * R))) ^ 2) := by positivity
    positivity
  rw [← h]
  exact noisyRelease_gdp_iff hσ (centerScale_pos hR hG hσ) (norm_pos_iff.1 (h ▸ hpos))

/-- The same parameter for the removal of the record. -/
theorem jointRelease_gdp_iff_remove (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hσ : 0 < σ) {i : ι} (hi : i ∉ S) {μ : ℝ} :
    Indist (Curve.gdp μ) (jointRelease G R σ x (insert i S)) (jointRelease G R σ x S) ↔ jointParam G R x S σ i ≤ μ := by
  rw [← jointRelease_gdp_iff hR hG hσ hi]
  exact ⟨fun h => h.gdp_symm, fun h => h.gdp_symm⟩

end Exact

section Separate

variable {κ ι E : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : PublicClusters κ E} {R σ : ℝ} {x : ι → E} {S : Finset ι}

omit [DecidableEq κ] in
private lemma noisyRelease_gdp_of_sq_le (hσ : 0 < σ) {s : κ → ℝ} (hs : ∀ k, 0 < s k) {N N' : κ → ℝ} {C C' : κ → E} {μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∑ k, (((N' k - N k) / σ) ^ 2 + (‖C' k - C k‖ / s k) ^ 2) ≤ μ ^ 2) :
    Indist (Curve.gdp μ) (noisyRelease σ s N C) (noisyRelease σ s N' C') := by
  rw [indist_noisyRelease_iff hσ hs]
  refine ((isoGaussian_isGDPNoise one_pos).shift _).mono (Curve.gdp_mono ?_)
  rw [div_one]
  exact le_of_sq_le_sq (by rwa [norm_sq_whitenShift]) hμ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sum_count_shift [NormedSpace ℝ E] {i : ι} (hi : i ∉ S) :
    ∑ k, ((newCount G R x (insert i S) k - newCount G R x S k) / σ) ^ 2 = (1 / σ) ^ 2 := by
  rw [sum_eq_single (G.assign (clip R (x i))) (fun k _ hk => ?_) (fun h => absurd (mem_univ _) h)]
  · rw [newCount_insert_self hi, add_sub_cancel_left]
  · rw [newCount, newCount, members_insert_of_ne hk]
    simp

/-- **All noisy counts alone** satisfy the `1 / σ`-GDP upper bound. This step of the printed proof stays valid. -/
theorem counts_alone_gdp (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hσ : 0 < σ) {i : ι} (hi : i ∉ S) :
    Indist (Curve.gdp (1 / σ)) ((jointRelease G R σ x S).map fun y k => (y k).1)
      ((jointRelease G R σ x (insert i S)).map fun y k => (y k).1) := by
  have h1 : (jointRelease G R σ x (insert i S)).map (fun y k => (y k).1) =
      (noisyRelease σ (centerScale G R σ) (newCount G R x (insert i S)) (newCenter G R x S)).map fun y k => (y k).1 := by
    rw [jointRelease, noisyRelease, noisyRelease, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h1]
  refine (noisyRelease_gdp_of_sq_le hσ (centerScale_pos hR hG hσ) (by positivity) ?_).map (by fun_prop)
  simp [sum_count_shift hi]

/-- **All noisy centres alone** satisfy the `1 / σ`-GDP upper bound, if the public centres are in the ball of the radius `R`. This step of
the printed proof stays valid. The exact parameter can be smaller: a record at the centre does not move the centre. -/
theorem centers_alone_gdp (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hc : ∀ k, ‖G.center k‖ ≤ R) (hσ : 0 < σ) {i : ι} (hi : i ∉ S) :
    Indist (Curve.gdp (1 / σ)) ((jointRelease G R σ x S).map fun y k => (y k).2)
      ((jointRelease G R σ x (insert i S)).map fun y k => (y k).2) := by
  have h1 : (jointRelease G R σ x (insert i S)).map (fun y k => (y k).2) =
      (noisyRelease σ (centerScale G R σ) (newCount G R x S) (newCenter G R x (insert i S))).map fun y k => (y k).2 := by
    rw [jointRelease, noisyRelease, noisyRelease, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h1]
  refine (noisyRelease_gdp_of_sq_le hσ (centerScale_pos hR hG hσ) (by positivity) ?_).map (by fun_prop)
  have h2 := norm_sq_whitenShift σ (centerScale G R σ) (newCount G R x S) (newCount G R x (insert i S)) (newCenter G R x S)
    (newCenter G R x (insert i S))
  rw [norm_whitenShift_insert hR hG hσ hi, sum_add_distrib, sum_count_shift hi] at h2
  have h3 := pow_le_pow_left₀ (jointParam_nonneg hσ i) (jointParam_lt (x := x) (S := S) hR hG hc hσ i).le 2
  rw [div_pow, Real.sq_sqrt zero_le_two] at h3
  simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have h4 : (1 / σ) ^ 2 = 1 / σ ^ 2 := by rw [div_pow, one_pow]
  have h5 : 2 / σ ^ 2 = 1 / σ ^ 2 + 1 / σ ^ 2 := by ring
  linarith

end Separate

section Marginals

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- One noisy count alone has the law `N(N k, σ²)`. -/
theorem noisyRelease_count (σ : ℝ) (s N : κ → ℝ) (C : κ → E) (k : κ) :
    (noisyRelease σ s N C).map (fun y => (y k).1) = gaussianReal (N k) (Real.toNNReal (σ ^ 2)) := by
  have h1 : (fun y : κ → ℝ × E => (y k).1) ∘ (fun (z : κ → ℝ × E) k => (N k + σ * (z k).1, C k + s k • (z k).2)) =
      (fun a : ℝ => N k + σ * a) ∘ Prod.fst ∘ fun z : κ → ℝ × E => z k := rfl
  have h2 : (stdNoise κ E).map (fun z => z k) = (gaussianReal 0 1).prod (stdGaussian E) := (measurePreserving_eval _ k).map_eq
  rw [noisyRelease, Measure.map_map (by fun_prop) (by fun_prop), h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), h2, Measure.map_fst_prod, measure_univ, one_smul]
  have h3 : (fun a : ℝ => N k + σ * a) = (fun a => N k + a) ∘ fun a => σ * a := rfl
  rw [h3, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    rw [Real.coe_toNNReal _ (sq_nonneg _), mul_one]
    rfl

/-- One noisy centre alone is the centre plus Gaussian noise with the standard deviation `s k` in each coordinate. -/
theorem noisyRelease_center (σ : ℝ) (s N : κ → ℝ) (C : κ → E) (k : κ) :
    (noisyRelease σ s N C).map (fun y => (y k).2) = (isoGaussian E (s k)).map fun z => C k + z := by
  have h1 : (fun y : κ → ℝ × E => (y k).2) ∘ (fun (z : κ → ℝ × E) k => (N k + σ * (z k).1, C k + s k • (z k).2)) =
      (fun a : E => C k + s k • a) ∘ Prod.snd ∘ fun z : κ → ℝ × E => z k := rfl
  have h2 : (stdNoise κ E).map (fun z => z k) = (gaussianReal 0 1).prod (stdGaussian E) := (measurePreserving_eval _ k).map_eq
  rw [noisyRelease, Measure.map_map (by fun_prop) (by fun_prop), h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), h2, Measure.map_snd_prod, measure_univ, one_smul, isoGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end Marginals

section Sharp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One public cluster with `n` records and the centre `-R u`. The private record of the examples is `R u`. -/
def oppositeCluster (n : ℕ) (R : ℝ) (u : E) : PublicClusters Unit E := ⟨fun _ => n, fun _ => -(R • u), fun _ => ()⟩

/-- The joint parameter for opposite vectors and an empty background. -/
theorem jointParam_opposite {R σ : ℝ} (hR : 0 < R) {u : E} (hu : ‖u‖ = 1) {n : ℕ} (hn : 0 < n) :
    jointParam (oppositeCluster n R u) R (fun _ : Unit => R • u) ∅ σ () = 1 / σ * √(1 + ((n : ℝ) / (n + 1)) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hc : clip R (R • u) = R • u := clip_of_norm_le (by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hR.le])
  have h1 : ‖R • u - -(R • u)‖ = 2 * R := by
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_smul, hu, mul_one, Real.norm_of_nonneg hR.le]
    norm_num
  simp only [jointParam, newCount, newCenter, members, oppositeCluster, filter_empty, card_empty, sum_empty, Nat.cast_zero, add_zero, hc,
    smul_smul, inv_mul_cancel₀ hn', one_smul, h1, div_self (mul_pos two_pos hR).ne', mul_one]

/-- **`√2 / σ` is the least upper bound** of the joint parameter over the positive public cluster sizes, for one cluster, opposite vectors
of the norm `R` and an empty background. It is not attained (`jointParam_lt`). -/
theorem isLUB_jointParam {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) {u : E} (hu : ‖u‖ = 1) :
    IsLUB {m | ∃ n : ℕ, 0 < n ∧ m = jointParam (oppositeCluster n R u) R (fun _ : Unit => R • u) ∅ σ ()} (√2 / σ) := by
  constructor
  · rintro _ ⟨n, hn, rfl⟩
    exact (jointParam_lt hR (fun _ => hn) (fun _ => by simp [oppositeCluster, norm_smul, hu, abs_of_pos hR]) hσ ()).le
  · intro b hb
    have h1 : Filter.Tendsto (fun n : ℕ => 1 / σ * √(1 + ((n : ℝ) / (n + 1)) ^ 2)) Filter.atTop (nhds (1 / σ * √(1 + 1 ^ 2))) :=
      ((((tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2).const_add 1).sqrt).const_mul _
    have h2 : 1 / σ * √(1 + 1 ^ 2) = √2 / σ := by norm_num; ring
    rw [h2] at h1
    refine le_of_tendsto h1 (Filter.eventually_atTop.2 ⟨1, fun n hn => hb ⟨n, hn, (jointParam_opposite hR hu hn).symm⟩⟩)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The factor `√2` is the smallest one for the Gaussian domination.** For opposite vectors and an empty background, the joint release
with the noise `lam σ` is `1 / σ`-GDP for all positive public cluster sizes exactly if `lam ≥ √2`. (This says nothing about the smallest
factor for secret protection.) -/
theorem scalar_domination_iff {R σ lam : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hlam : 0 < lam) {u : E} (hu : ‖u‖ = 1) :
    (∀ n : ℕ, 0 < n → Indist (Curve.gdp (1 / σ)) (jointRelease (oppositeCluster n R u) R (lam * σ) (fun _ : Unit => R • u) ∅)
      (jointRelease (oppositeCluster n R u) R (lam * σ) (fun _ : Unit => R • u) {()})) ↔ √2 ≤ lam := by
  have h1 : ∀ n : ℕ, 0 < n → (Indist (Curve.gdp (1 / σ)) (jointRelease (oppositeCluster n R u) R (lam * σ) (fun _ : Unit => R • u) ∅)
      (jointRelease (oppositeCluster n R u) R (lam * σ) (fun _ : Unit => R • u) {()}) ↔
      jointParam (oppositeCluster n R u) R (fun _ : Unit => R • u) ∅ (lam * σ) () ≤ 1 / σ) := fun n hn =>
    jointRelease_gdp_iff (S := (∅ : Finset Unit)) hR (fun _ => hn) (mul_pos hlam hσ) (notMem_empty _)
  have h2 := isLUB_jointParam (E := E) hR (mul_pos hlam hσ) hu
  have h3 : √2 / (lam * σ) ≤ 1 / σ ↔ √2 ≤ lam := by
    rw [div_le_div_iff₀ (mul_pos hlam hσ) hσ, one_mul, mul_le_mul_iff_left₀ hσ]
  rw [← h3, isLUB_le_iff h2]
  constructor
  · rintro h _ ⟨n, hn, rfl⟩
    exact (h1 n hn).1 (h n hn)
  · exact fun h n hn => (h1 n hn).2 (h ⟨n, hn, rfl⟩)

/-- **One public record and one private record** in dimension one, with `R = 1`, `c = -1`, `x = 1` and `σ = 1`: the exact parameter
is `√5 / 2`. -/
theorem one_record_gdp_iff {μ : ℝ} :
    Indist (Curve.gdp μ) (jointRelease (oppositeCluster 1 1 (1 : ℝ)) 1 1 (fun _ : Unit => (1 : ℝ)) ∅)
      (jointRelease (oppositeCluster 1 1 (1 : ℝ)) 1 1 (fun _ : Unit => (1 : ℝ)) {()}) ↔ √5 / 2 ≤ μ := by
  have h1 := jointRelease_gdp_iff (G := oppositeCluster 1 1 (1 : ℝ)) (R := 1) (σ := 1) (x := fun _ : Unit => (1 : ℝ)) (S := ∅)
      (i := ()) (μ := μ)
    one_pos (fun _ => one_pos) one_pos (notMem_empty _)
  have h2 := jointParam_opposite (E := ℝ) (R := 1) (σ := 1) (u := 1) (n := 1) one_pos (by simp) one_pos
  rw [smul_eq_mul, mul_one] at h2
  rw [h2] at h1
  have h3 : 1 / 1 * √(1 + (((1 : ℕ) : ℝ) / ((1 : ℕ) + 1)) ^ 2) = √5 / 2 := by
    rw [div_one, one_mul, show (1 + (((1 : ℕ) : ℝ) / ((1 : ℕ) + 1)) ^ 2) = 5 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h3] at h1
  exact h1

/-- The printed proof of Theorem 1 uses the scalar parameter `1 / σ = 1` for this joint release. This step fails for these parameters. -/
theorem one_record_not_gdp_one :
    ¬ Indist (Curve.gdp 1) (jointRelease (oppositeCluster 1 1 (1 : ℝ)) 1 1 (fun _ : Unit => (1 : ℝ)) ∅)
      (jointRelease (oppositeCluster 1 1 (1 : ℝ)) 1 1 (fun _ : Unit => (1 : ℝ)) {()}) := by
  rw [one_record_gdp_iff, not_le, lt_div_iff₀ two_pos, Real.lt_sqrt (by norm_num)]
  norm_num

end Sharp

section Game

variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω]

/-- An admissible prior on the candidates: a law with `max_a π a ≤ p`. (The same as `AdmissiblePrior` in `DPLean.SecretProtection`.) -/
def AdmissiblePrior (p : ℝ) (π : X → ℝ) : Prop := IsLaw π ∧ ∀ a, π a ≤ p

/-- The reconstruction probability for general outputs. The candidate `a` has the prior `π`, the attacker sees one output `ω` with
the law `P a`, and gives a guess with the law `D ω`. The value is the probability that the guess is `a`. -/
noncomputable def measureRecon (π : X → ℝ) (P : X → Measure Ω) (D : Ω → X → ℝ) : ℝ := ∑ a, π a * ∫ ω, D ω a ∂(P a)

/-- **`(p, r)`-secret protection** by the reconstruction game with a random index (Appendix C.1 of SecPE), for general outputs: for
each prior with the cap `p` and each measurable random guess, the reconstruction probability is at most `r`. The file
`DPLean/Extraction/SecretComposition.lean` defines the same game as `SecretProtected` for finite output types, with sums in place of
integrals. `measureRecon_finite` shows that `measureRecon` is the same formula for a finite output type. -/
def MeasureSecretProtected (p r : ℝ) (P : X → Measure Ω) : Prop :=
  ∀ π : X → ℝ, AdmissiblePrior p π → ∀ D : Ω → X → ℝ, (∀ a, Measurable fun ω => D ω a) → (∀ ω, IsLaw (D ω)) →
    measureRecon π P D ≤ r

/-- For a finite output type and the channel `A`, the reconstruction probability is `∑ a, ∑ y, π a * A a y * D y a`. This is the
formula of the definition `recon` in `DPLean/Extraction/SecretComposition.lean`. -/
theorem measureRecon_finite {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : X → ℝ) {A : X → Y → ℝ}
    (hA : ∀ a y, 0 ≤ A a y) (D : Y → X → ℝ) :
    measureRecon π (fun a => ∑ y, ENNReal.ofReal (A a y) • Measure.dirac y) D = ∑ a, ∑ y, π a * A a y * D y a := by
  unfold measureRecon
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum_measure fun y _ => Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hA a y), smul_eq_mul, mul_assoc]

lemma IsLaw.le_one {D : X → ℝ} (hD : IsLaw D) (a : X) : D a ≤ 1 := by
  rw [← hD.2]
  exact single_le_sum (fun i _ => hD.1 i) (mem_univ a)

/-- **Post-processing.** A random function of the output (for example, a choice of public texts from the noisy counts and centres) keeps
the protection. -/
theorem MeasureSecretProtected.bind {Ω' : Type*} [MeasurableSpace Ω'] {p r : ℝ} {P : X → Measure Ω}
    [∀ a, IsProbabilityMeasure (P a)] (h : MeasureSecretProtected p r P)
    (η : Kernel Ω Ω') [IsMarkovKernel η] : MeasureSecretProtected p r fun a => (P a).bind η := by
  intro π hπ D hDm hD
  have hD1 : ∀ a ω, ‖D ω a‖ ≤ 1 := fun a ω => by
    rw [Real.norm_of_nonneg ((hD ω).1 a)]
    exact IsLaw.le_one (hD ω) a
  have hint : ∀ (ν : Measure Ω') [IsProbabilityMeasure ν] (a : X), Integrable (fun ω => D ω a) ν := fun ν _ a =>
    Integrable.of_bound (hDm a).aestronglyMeasurable 1 (ae_of_all _ (hD1 a))
  refine le_of_eq_of_le ?_ (h π hπ (fun ω a => ∫ ω', D ω' a ∂(η ω)) (fun a => ?_) fun ω => ⟨fun a => ?_, ?_⟩)
  · unfold measureRecon
    refine sum_congr rfl fun a _ => ?_
    have : IsProbabilityMeasure ((P a).bind η) := inferInstance
    dsimp only
    rw [show (P a).bind η = (η ∘ₖ Kernel.const Unit (P a)) () from by rw [Kernel.comp_apply, Kernel.const_apply]] at this ⊢
    rw [Kernel.integral_comp (hint _ a), Kernel.const_apply]
  · exact (StronglyMeasurable.integral_kernel (hDm a).stronglyMeasurable).measurable
  · exact integral_nonneg fun ω' => (hD ω').1 a
  · rw [← integral_finsetSum _ fun a _ => hint _ a]
    simp [(hD _).2]

/-- Disjoint events give an attack: the attacker guesses `a` on the event `A a`. -/
theorem MeasureSecretProtected.sum_events_le [Nonempty X] {p r : ℝ} {P : X → Measure Ω} [∀ a, IsProbabilityMeasure (P a)]
    (h : MeasureSecretProtected p r P)
    {π : X → ℝ} (hπ : AdmissiblePrior p π) {A : X → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    (hd : ∀ a b, a ≠ b → Disjoint (A a) (A b)) : ∑ a, π a * (P a).real (A a) ≤ r := by
  classical
  set I : X → Ω → ℝ := fun a => (A a).indicator fun _ => 1 with hI
  have hI0 : ∀ a ω, 0 ≤ I a ω := fun a ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hIm : ∀ a, Measurable (I a) := fun a => measurable_const.indicator (hA a)
  have hI1 : ∀ ω, ∑ a, I a ω ≤ 1 := by
    intro ω
    by_cases hω : ∃ a, ω ∈ A a
    · obtain ⟨a, ha⟩ := hω
      rw [sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (mem_univ _) h)]
      · simp [hI, ha]
      · exact Set.indicator_of_notMem (fun hb' => Set.disjoint_left.1 (hd a b hb.symm) ha hb') _
    · refine le_of_eq_of_le (sum_eq_zero fun a _ => ?_) zero_le_one
      exact Set.indicator_of_notMem (fun h => hω ⟨a, h⟩) _
  obtain ⟨a₀⟩ := ‹Nonempty X›
  have key := h π hπ (fun ω a => I a ω + if a = a₀ then 1 - ∑ b, I b ω else 0)
    (fun a => by
      refine (hIm a).add ?_
      split_ifs
      · exact measurable_const.sub (Finset.measurable_sum _ fun b _ => hIm b)
      · exact measurable_const)
    fun ω => ⟨fun a => add_nonneg (hI0 a ω) (by split_ifs; exacts [sub_nonneg.2 (hI1 ω), le_rfl]), by
      rw [sum_add_distrib, sum_ite_eq' univ a₀, ite_eq_left (mem_univ _)]; ring⟩
  refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hπ.1.1 a)) key
  rw [← integral_indicator_one (hA a)]
  have hbd : ∀ a ω, ‖I a ω‖ ≤ 1 := fun a ω => by
    rw [Real.norm_of_nonneg (hI0 a ω)]
    exact (single_le_sum (fun b _ => hI0 b ω) (mem_univ a)).trans (hI1 ω)
  have hint : ∀ a, Integrable (I a) (P a) := fun a => Integrable.of_bound (hIm a).aestronglyMeasurable 1 (ae_of_all _ (hbd a))
  refine integral_mono (hint a) ?_ fun ω => ?_
  · refine Integrable.of_bound (C := 2) ?_ (ae_of_all _ fun ω => ?_)
    · refine ((hIm a).add ?_).aestronglyMeasurable
      split_ifs
      · exact measurable_const.sub (Finset.measurable_sum _ fun b _ => hIm b)
      · exact measurable_const
    · refine (norm_add_le _ _).trans ?_
      have h1 := hbd a ω
      have h2 : ‖(if a = a₀ then 1 - ∑ b, I b ω else 0 : ℝ)‖ ≤ 1 := by
        split_ifs
        · rw [Real.norm_of_nonneg (sub_nonneg.2 (hI1 ω))]
          linarith [sum_nonneg fun b (_ : b ∈ (univ : Finset X)) => hI0 b ω]
        · simp
      linarith
  · change I a ω ≤ I a ω + _
    refine le_add_of_nonneg_right ?_
    split_ifs
    exacts [sub_nonneg.2 (hI1 ω), le_rfl]

end Game

section NeymanPearson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A level `k` for the likelihood ratio. -/
private lemma exists_level (Q : Measure Ω) [IsProbabilityMeasure Q] {f : Ω → ℝ≥0∞} (hf : Measurable f) {p : ℝ≥0∞}
    (hp1 : p ≤ 1) : ∃ k : ℝ≥0∞, Q {ω | k < f ω} ≤ p ∧ p ≤ Q {ω | k ≤ f ω} := by
  set A : Set ℝ≥0∞ := {k | Q {ω | k < f ω} ≤ p} with hA
  have hne : A.Nonempty := ⟨⊤, by simp [hA]⟩
  refine ⟨sInf A, ?_, ?_⟩
  · obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow A)
    have h1 : {ω | sInf A < f ω} = ⋃ n, {ω | u n < f ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h => ((hu1.eventually_lt_const h)).exists, fun ⟨n, h⟩ => (sInf_le (hu2 n)).trans_lt h⟩
    rw [h1]
    refine le_of_tendsto' (tendsto_measure_iUnion_atTop fun m n hmn ω (h : u m < f ω) => (hu hmn).trans_lt h) fun n => hu2 n
  · rcases eq_or_ne (sInf A) 0 with h0 | h0
    · rw [h0]; simpa using hp1
    obtain ⟨v, hv, hv1, hv2⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
    have h1 : {ω | sInf A ≤ f ω} = ⋂ n, {ω | v n < f ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => (hv1 n).2.trans_le h, fun h => le_of_tendsto' hv2 fun n => (h n).le⟩
    rw [h1]
    refine ge_of_tendsto' (tendsto_measure_iInter_atTop (fun n => (measurableSet_lt measurable_const hf).nullMeasurableSet)
      (fun m n hmn ω (h : v n < f ω) => (hv.monotone hmn).trans_lt h) ⟨0, measure_ne_top _ _⟩) fun n => ?_
    exact (not_le.1 fun h => notMem_of_lt_csInf (hv1 n).2 (OrderBot.bddBelow A) h).le

/-- Each test of `Q` against `P` with the level `p` has at most the power `r`. -/
def TestBound (P Q : Measure Ω) (p r : ℝ) : Prop :=
  ∀ g : Ω → ℝ≥0∞, Measurable g → (∀ ω, g ω ≤ 1) → ∫⁻ ω, g ω ∂Q ≤ ENNReal.ofReal p → ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal r

/-- If each test of the level `p` has at most the power `r < 1`, then one line `e^ε a + δ` is above the trade-off curve of the pair
and has at most the value `r` at `a = p`. The proof uses the best threshold test of the likelihood ratio. -/
theorem TestBound.exists_line {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {p r : ℝ}
    (hp : 0 < p) (h : TestBound P Q p r) : 1 ≤ r ∨ ∃ ε : ℝ, ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal p + hockeyStick ε P Q ≤
        ENNReal.ofReal r := by
  rcases le_or_gt 1 p with hp1 | hp1
  · left
    have := h (fun _ => 1) measurable_const (fun _ => le_rfl) (by simpa using hp1)
    simpa using this
  set f := P.rnDeriv Q with hfdef
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hPd : P = Q.withDensity f := (Measure.withDensity_rnDeriv_eq _ _ hPQ).symm
  obtain ⟨k, hk1, hk2⟩ := exists_level Q hf (p := ENNReal.ofReal p) (by simpa using hp1.le)
  -- the randomized test at the level `k`
  obtain ⟨γ, hγ, hγp⟩ : ∃ γ : ℝ≥0∞, γ ≤ 1 ∧ Q {ω | k < f ω} + γ * Q {ω | f ω = k} = ENNReal.ofReal p := by
    have hsplit : Q {ω | k ≤ f ω} = Q {ω | k < f ω} + Q {ω | f ω = k} := by
      have hdis : Disjoint {ω | k < f ω} {ω | f ω = k} := Set.disjoint_left.2 fun ω (h1 : k < f ω) (h2 : f ω = k) => h1.ne' h2
      rw [← measure_union hdis (measurableSet_eq_fun hf measurable_const)]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      rw [le_iff_lt_or_eq, eq_comm (a := k)]
    rcases eq_or_ne (Q {ω | f ω = k}) 0 with h0 | h0
    · exact ⟨0, zero_le_one, by rw [zero_mul, add_zero]; exact le_antisymm hk1 (by rwa [hsplit, h0, add_zero] at hk2)⟩
    · refine ⟨(ENNReal.ofReal p - Q {ω | k < f ω}) / Q {ω | f ω = k}, ?_, ?_⟩
      · refine ENNReal.div_le_of_le_mul ?_
        rw [one_mul, tsub_le_iff_left, ← hsplit]
        exact hk2
      · rw [ENNReal.div_mul_cancel h0 (measure_ne_top _ _), add_tsub_cancel_of_le hk1]
  have hm1 : MeasurableSet {ω | k < f ω} := measurableSet_lt measurable_const hf
  have hm2 : MeasurableSet {ω | f ω = k} := measurableSet_eq_fun hf measurable_const
  set g : Ω → ℝ≥0∞ := fun ω => ({ω | k < f ω}.indicator (fun _ => 1) ω + {ω | f ω = k}.indicator (fun _ => γ) ω) with hg
  have hgm : Measurable g := (measurable_const.indicator hm1).add (measurable_const.indicator hm2)
  have hgt : ∀ ω, k < f ω → g ω = 1 := fun ω h => by simp [hg, Set.indicator, h, h.ne']
  have hge : ∀ ω, f ω = k → g ω = γ := fun ω h => by simp [hg, Set.indicator, h]
  have hgl : ∀ ω, f ω < k → g ω = 0 := fun ω h => by simp [hg, Set.indicator, h.le, h.ne]
  have hg1 : ∀ ω, g ω ≤ 1 := fun ω => by
    rcases lt_trichotomy (f ω) k with h | h | h
    · rw [hgl ω h]; exact zero_le_one
    · rw [hge ω h]; exact hγ
    · rw [hgt ω h]
  have hgQ : ∫⁻ ω, g ω ∂Q = ENNReal.ofReal p := by
    rw [hg, lintegral_add_left (measurable_const.indicator hm1), lintegral_indicator hm1, lintegral_indicator hm2]
    simpa using hγp
  have hgP := h g hgm hg1 hgQ.le
  have hgP' : ∫⁻ ω, g ω ∂P = ∫⁻ ω, f ω * g ω ∂Q := by
    conv_lhs => rw [hPd]
    rw [lintegral_withDensity_eq_lintegral_mul _ hf hgm]
    rfl
  rcases eq_or_ne k 0 with hk0 | hk0
  · -- the level `0`: the test has the power `1`
    left
    have h1 : ∫⁻ ω, f ω * g ω ∂Q = 1 := by
      have : ∀ ω, f ω * g ω = f ω := fun ω => by
        rcases eq_or_ne (f ω) 0 with h | h
        · rw [h, zero_mul]
        · rw [hgt ω (hk0 ▸ pos_iff_ne_zero.2 h), mul_one]
      simp_rw [this]
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hPd, measure_univ]
    rw [hgP', h1] at hgP
    simpa using hgP
  have hktop : k ≠ ⊤ := by
    rintro rfl
    have h1 : Q {ω | ⊤ ≤ f ω} = 0 := by
      have := Measure.rnDeriv_lt_top P Q
      rw [Filter.Eventually, mem_ae_iff] at this
      refine measure_mono_null (fun ω (hω : ⊤ ≤ f ω) => ?_) this
      simpa [hfdef] using hω
    rw [h1] at hk2
    simp [hp.not_ge] at hk2
  right
  refine ⟨Real.log k.toReal, ?_⟩
  rw [Real.exp_log (ENNReal.toReal_pos hk0 hktop), ENNReal.ofReal_toReal hktop]
  have main : ∀ S, MeasurableSet S → P S + k * ENNReal.ofReal p ≤ k * Q S + ∫⁻ ω, g ω ∂P := by
    intro S hS
    have e1 : P S = ∫⁻ ω, S.indicator f ω ∂Q := by
      conv_lhs => rw [hPd]
      rw [withDensity_apply _ hS, lintegral_indicator hS]
    have e2 : k * Q S = ∫⁻ ω, S.indicator (fun _ => k) ω ∂Q := by
      rw [lintegral_indicator hS]; simp
    rw [e1, e2, ← hgQ, hgP', ← lintegral_const_mul _ hgm, ← lintegral_add_left (hf.indicator hS),
      ← lintegral_add_left (measurable_const.indicator hS)]
    refine lintegral_mono fun ω => ?_
    dsimp only
    rcases lt_trichotomy (f ω) k with h | h | h
    · rw [hgl ω h, mul_zero, mul_zero, add_zero, add_zero]
      by_cases hω : ω ∈ S <;> simp [hω, h.le]
    · rw [hge ω h, h]
      by_cases hω : ω ∈ S <;> simp [hω, h]
    · rw [hgt ω h, mul_one, mul_one]
      by_cases hω : ω ∈ S
      · simp [hω, add_comm]
      · simpa [hω] using h.le
  have h0 := main ∅ MeasurableSet.empty
  simp only [measure_empty, zero_add, mul_zero] at h0
  have hfin : k * ENNReal.ofReal p ≠ ⊤ := ENNReal.mul_ne_top hktop ENNReal.ofReal_ne_top
  have hH : hockeyStick (Real.log k.toReal) P Q ≤ ∫⁻ ω, g ω ∂P - k * ENNReal.ofReal p := by
    rw [hockeyStick_le_iff, indist_approx_iff]
    intro S hS
    rw [Real.exp_log (ENNReal.toReal_pos hk0 hktop), ENNReal.ofReal_toReal hktop]
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    rw [add_assoc, tsub_add_cancel_of_le h0]
    exact main S hS
  calc k * ENNReal.ofReal p + hockeyStick (Real.log k.toReal) P Q
      ≤ k * ENNReal.ofReal p + (∫⁻ ω, g ω ∂P - k * ENNReal.ofReal p) := by gcongr
    _ = ∫⁻ ω, g ω ∂P := add_tsub_cancel_of_le h0
    _ ≤ _ := hgP

end NeymanPearson

section Conversion

variable {X Ω Ω' : Type*} [Fintype X] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **From a common comparison experiment to secret protection.** Each release `M a` is compared with one law `Q₀` that does not
depend on the candidate `a`. If `(P, Q)` dominates all pairs `(M a, Q₀)`, and each test of the level `p` for `(P, Q)` has at most
the power `r`, then the release is `(p, r)`-protected. This is the valid form of the implication of Lemma 3.2 of SecPE. -/
theorem measureSecretProtected_of_dominates {P Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {p r : ℝ} (hcal : TestBound P Q p r) {M : X → Measure Ω} [∀ a, IsProbabilityMeasure (M a)] {Q₀ : Measure Ω}
    [IsProbabilityMeasure Q₀] (hdom : ∀ a, Dominates P Q (M a) Q₀) : MeasureSecretProtected p r M := by
  intro π hπ D hDm hD
  have hD1 : ∀ a ω, D ω a ≤ 1 := fun a ω => IsLaw.le_one (hD ω) a
  have hint : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (a : X), Integrable (fun ω => D ω a) ν := fun ν _ a =>
    Integrable.of_bound (hDm a).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg ((hD ω).1 a)]; exact hD1 a ω)
  -- the cap is positive
  have hp : 0 < p := by
    by_contra hp
    have : ∑ a, π a ≤ 0 := sum_nonpos fun a _ => (hπ.2 a).trans (not_lt.1 hp)
    rw [hπ.1.2] at this
    linarith
  have hreal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (a : X), ∫ ω, D ω a ∂ν = (∫⁻ ω, ENNReal.ofReal (D ω a) ∂ν).toReal :=
    fun ν _ a => integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (hD ω).1 a) (hDm a).aestronglyMeasurable
  have hI1 : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (a : X), ∫⁻ ω, ENNReal.ofReal (D ω a) ∂ν ≤ 1 := fun ν _ a => by
    refine (lintegral_mono (g := fun _ => 1) fun ω => ?_).trans (by simp)
    exact ENNReal.ofReal_le_one.2 (hD1 a ω)
  rcases hcal.exists_line hPQ hp with hr | ⟨ε, hε⟩
  · refine le_trans ?_ hr
    rw [← hπ.1.2]
    refine sum_le_sum fun a _ => mul_le_of_le_one_right (hπ.1.1 a) ?_
    rw [hreal]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hI1 (M a) a)
  set H := hockeyStick ε P Q with hH
  have hHfin : H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hε)
  have h1 : ∀ a, ∫ ω, D ω a ∂(M a) ≤ Real.exp ε * ∫ ω, D ω a ∂Q₀ + H.toReal := by
    intro a
    have h2 := Indist.approx_lintegral_le (hockeyStick_le_iff.1 (hdom a ε)) (g := fun ω => ENNReal.ofReal (D ω a))
      (hDm a).ennreal_ofReal fun ω => ENNReal.ofReal_le_one.2 (hD1 a ω)
    rw [hreal, hreal]
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hI1 Q₀ a)), hHfin⟩) h2
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hI1 Q₀ a))) hHfin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
  have h4 : ∑ a, π a * ∫ ω, D ω a ∂Q₀ ≤ p := by
    calc ∑ a, π a * ∫ ω, D ω a ∂Q₀ ≤ ∑ a, p * ∫ ω, D ω a ∂Q₀ :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hπ.2 a) (integral_nonneg fun ω => (hD ω).1 a)
      _ = p * ∫ ω, ∑ a, D ω a ∂Q₀ := by rw [← mul_sum, integral_finsetSum _ fun a _ => hint Q₀ a]
      _ = p := by simp [(hD _).2]
  have h5 : Real.exp ε * p + H.toReal ≤ r := by
    have h6 : 0 ≤ Real.exp ε * p := by positivity
    have h7 : ENNReal.ofReal (Real.exp ε * p + H.toReal) ≤ ENNReal.ofReal r := by
      rw [ENNReal.ofReal_add h6 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hHfin, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact hε
    exact (ENNReal.ofReal_le_ofReal_iff'.1 h7).resolve_right fun h => by
      have := mul_pos (Real.exp_pos ε) hp
      linarith [h, (ENNReal.toReal_nonneg : 0 ≤ H.toReal)]
  calc ∑ a, π a * ∫ ω, D ω a ∂(M a) ≤ ∑ a, π a * (Real.exp ε * ∫ ω, D ω a ∂Q₀ + H.toReal) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (hπ.1.1 a)
    _ = Real.exp ε * ∑ a, π a * ∫ ω, D ω a ∂Q₀ + (∑ a, π a) * H.toReal := by
        rw [mul_sum, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
    _ ≤ Real.exp ε * p + H.toReal := by
        rw [hπ.1.2, one_mul]
        gcongr
    _ ≤ r := h5

end Conversion

section Sampling

/-- The value of a finite mixture on a set. -/
lemma mixture_apply {α Ω : Type*} [Fintype α] [MeasurableSpace Ω] (w : α → ℝ≥0∞) (M : α → Measure Ω) (A : Set Ω) :
    (∑ S, w S • M S) A = ∑ S, w S * M S A := by
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of the sample `S`, if each record `i` is in the sample independently with the probability `ρ i`. -/
noncomputable def subsetProb (ρ : ι → ℝ) (S : Finset ι) : ℝ := (∏ i ∈ S, ρ i) * ∏ i ∈ Sᶜ, (1 - ρ i)

/-- **The scalar experiment of Algorithm 1 of SecPE.** `J` is the set of the records that carry the protected secret. The law is a
mixture of `N(ℓ / σ, 1)`, where `ℓ` is the number of sampled records in `J`. The other law of the experiment is `N(0, 1)`. -/
noncomputable def scalarMixture (ρ : ι → ℝ) (J : Finset ι) (σ : ℝ) : Measure ℝ :=
  ∑ S : Finset ι, ENNReal.ofReal (subsetProb ρ S) • gaussianReal (#(S ∩ J) / σ) 1

/-- The largest power of a test of the level `p` in the scalar experiment (`testBound_of_scalarPower`,
`scalarPower_le_of_testBound`). -/
noncomputable def scalarPower (ρ : ι → ℝ) (J : Finset ι) (σ p : ℝ) : ℝ :=
  ∑ S : Finset ι, subsetProb ρ S * Phi (probit p + #(S ∩ J) / σ)

variable {ρ : ι → ℝ}

/-- The probabilities of the samples are nonnegative if the rates are probabilities. -/
theorem subsetProb_nonneg (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (S : Finset ι) : 0 ≤ subsetProb ρ S :=
  mul_nonneg (prod_nonneg fun i _ => (hρ i).1) (prod_nonneg fun i _ => sub_nonneg.2 (hρ i).2)

/-- The probabilities of the samples have the sum `1`. -/
theorem sum_subsetProb (ρ : ι → ℝ) : ∑ S, subsetProb ρ S = 1 := by
  have h := Finset.prod_add ρ (fun i => 1 - ρ i) univ
  simp only [add_sub_cancel, prod_const_one, powerset_univ] at h
  exact h.symm

lemma sum_ofReal_subsetProb (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) : ∑ S, ENNReal.ofReal (subsetProb ρ S) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => subsetProb_nonneg hρ S, sum_subsetProb, ENNReal.ofReal_one]

/-- A mixture over the sampled sets is a probability measure. -/
lemma isProbabilityMeasure_mixture {Ω : Type*} [MeasurableSpace Ω] (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (M : Finset ι → Measure Ω)
    [∀ S, IsProbabilityMeasure (M S)] : IsProbabilityMeasure (∑ S : Finset ι, ENNReal.ofReal (subsetProb ρ S) • M S) := by
  constructor
  simp only [mixture_apply, measure_univ, mul_one]
  exact sum_ofReal_subsetProb hρ

lemma subsetProb_eq_prod (ρ : ι → ℝ) (S : Finset ι) : subsetProb ρ S = ∏ i, if i ∈ S then ρ i else 1 - ρ i := by
  rw [prod_ite, subsetProb]
  congr 1
  · exact prod_congr (by simp) fun _ _ => rfl
  · exact prod_congr (by ext; simp) fun _ _ => rfl

/-- The part of the sample in `J` and the part outside `J` are independent. -/
lemma sum_decouple (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (J : Finset ι) (F : Finset ι → Finset ι → ℝ≥0∞) :
    ∑ S, ENNReal.ofReal (subsetProb ρ S) * F (S \ J) (S ∩ J) =
      ∑ S, ENNReal.ofReal (subsetProb ρ S) * ∑ S', ENNReal.ofReal (subsetProb ρ S') * F (S \ J) (S' ∩ J) := by
  set e : Finset ι × Finset ι → Finset ι × Finset ι := fun q => ((q.1 \ J) ∪ (q.2 ∩ J), (q.2 \ J) ∪ (q.1 ∩ J)) with he
  have hinv : Function.Involutive e := fun q => by
    refine Prod.ext ?_ ?_ <;> ext i <;> simp only [he, mem_union, mem_sdiff, mem_inter] <;> tauto
  have hw : ∀ q : Finset ι × Finset ι, subsetProb ρ (e q).1 * subsetProb ρ (e q).2 = subsetProb ρ q.1 * subsetProb ρ q.2 := fun q => by
    simp only [subsetProb_eq_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hJ : i ∈ J <;> simp [he, hJ, mul_comm]
  have hwE : ∀ q : Finset ι × Finset ι, ENNReal.ofReal (subsetProb ρ (e q).1) * ENNReal.ofReal (subsetProb ρ (e q).2) =
      ENNReal.ofReal (subsetProb ρ q.1) * ENNReal.ofReal (subsetProb ρ q.2) := fun q => by
    rw [← ENNReal.ofReal_mul (subsetProb_nonneg hρ _), hw, ENNReal.ofReal_mul (subsetProb_nonneg hρ _)]
  symm
  calc ∑ S, ENNReal.ofReal (subsetProb ρ S) * ∑ S', ENNReal.ofReal (subsetProb ρ S') * F (S \ J) (S' ∩ J)
      = ∑ q : Finset ι × Finset ι, ENNReal.ofReal (subsetProb ρ q.1) * ENNReal.ofReal (subsetProb ρ q.2) * F (q.1 \ J) (q.2 ∩ J) := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun S _ => by rw [mul_sum]; exact sum_congr rfl fun S' _ => by rw [mul_assoc]
    _ = ∑ q : Finset ι × Finset ι, ENNReal.ofReal (subsetProb ρ (e q).1) * ENNReal.ofReal (subsetProb ρ (e q).2) *
          F ((e q).1 \ J) ((e q).1 ∩ J) := by
        refine sum_congr rfl fun q _ => ?_
        rw [hwE]
        congr 2 <;> ext i <;> simp only [he, mem_union, mem_sdiff, mem_inter] <;> tauto
    _ = ∑ q : Finset ι × Finset ι, ENNReal.ofReal (subsetProb ρ q.1) * ENNReal.ofReal (subsetProb ρ q.2) * F (q.1 \ J) (q.1 ∩ J) :=
        Equiv.sum_comp hinv.toPerm fun q : Finset ι × Finset ι => ENNReal.ofReal (subsetProb ρ q.1) * ENNReal.ofReal
            (subsetProb ρ q.2) * F (q.1 \ J) (q.1 ∩ J)
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun S _ => ?_
        dsimp only
        rw [← sum_mul, ← mul_sum, sum_ofReal_subsetProb hρ, mul_one]

end Sampling

section Scalar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ι → ℝ} {J : Finset ι} {σ p r : ℝ}

/-- One half line for all shifts: its level is `q`, and its power is on the Gaussian curve. -/
lemma exists_common_event {q : ℝ≥0∞} (hq : q ≤ 1) : ∃ T : Set ℝ, MeasurableSet T ∧ ∀ m, gaussianReal m 1 T = Curve.gdp m q := by
  rcases eq_or_ne q 0 with rfl | h0
  · exact ⟨∅, MeasurableSet.empty, fun m => by rw [measure_empty, Curve.gdp_apply_zero]⟩
  rcases eq_or_ne q 1 with rfl | h1
  · exact ⟨Set.univ, MeasurableSet.univ, fun m => by rw [measure_univ, Curve.gdp_apply_one]⟩
  obtain ⟨t, rfl⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0) (lt_of_le_of_ne hq h1)
  refine ⟨Set.Ici (-(((1 : ℝ≥0) : ℝ) * t)), measurableSet_Ici, fun m => ?_⟩
  have := gaussianReal_Ici_eq_stdNormalCDF one_ne_zero m t
  rw [one_pow] at this
  rw [this, Curve.gdp_stdNormalCDF]
  simp

lemma scalarMixture_isProbabilityMeasure (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (J : Finset ι) (σ : ℝ) :
    IsProbabilityMeasure (scalarMixture ρ J σ) := isProbabilityMeasure_mixture hρ _

lemma scalarMixture_ac (ρ : ι → ℝ) (J : Finset ι) (σ : ℝ) : scalarMixture ρ J σ ≪ gaussianReal 0 1 := by
  refine Measure.AbsolutelyContinuous.mk fun S _ hS => ?_
  rw [scalarMixture, mixture_apply]
  refine sum_eq_zero fun T _ => ?_
  rw [((gaussianReal_absolutelyContinuous _ one_ne_zero).trans (gaussianReal_absolutelyContinuous' 0 one_ne_zero)) hS, mul_zero]

/-- **The scalar calibration for one round.** The best test of the level `p` between the scalar mixture and `N(0, 1)` has the power
`scalarPower`. -/
theorem testBound_of_scalarPower (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (hσ : 0 < σ) (hp : 0 < p) (hp1 : p < 1)
    (h : scalarPower ρ J σ p ≤ r) : TestBound (scalarMixture ρ J σ) (gaussianReal 0 1) p r := by
  intro g hg hg1 hgp
  have h1 : ∀ m : ℝ, 0 ≤ m → ∫⁻ z, g z ∂(gaussianReal m 1) ≤ ENNReal.ofReal (Phi (probit p + m)) := by
    intro m hm
    have h2 : Indist (Curve.gdp m) (gaussianReal 0 1) (gaussianReal m 1) := by
      rw [gaussianReal_gdp_iff one_ne_zero]
      simp [abs_of_nonneg hm]
    have h3 := (indist_gdp_iff_test_level hm).1 h2 (ENNReal.ofReal p) (by simpa using hp1.le) g hg hg1 hgp
    rwa [← Phi_probit hp hp1, ofReal_Phi, Curve.gdp_stdNormalCDF, ← ofReal_Phi] at h3
  rw [scalarMixture, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  calc ∑ S : Finset ι, ENNReal.ofReal (subsetProb ρ S) * ∫⁻ z, g z ∂(gaussianReal (#(S ∩ J) / σ) 1)
      ≤ ∑ S : Finset ι, ENNReal.ofReal (subsetProb ρ S) * ENNReal.ofReal (Phi (probit p + #(S ∩ J) / σ)) := by
        refine sum_le_sum fun S _ => ?_
        gcongr
        exact h1 _ (by positivity)
    _ = ENNReal.ofReal (scalarPower ρ J σ p) := by
        rw [scalarPower, ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (subsetProb_nonneg hρ S) (Phi_pos _).le]
        exact sum_congr rfl fun S _ => (ENNReal.ofReal_mul (subsetProb_nonneg hρ S)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

/-- The converse: the bound for all tests gives the bound for `scalarPower`. -/
theorem scalarPower_le_of_testBound (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r)
    (h : TestBound (scalarMixture ρ J σ) (gaussianReal 0 1) p r) : scalarPower ρ J σ p ≤ r := by
  obtain ⟨T, hT, hTm⟩ := exists_common_event (q := ENNReal.ofReal p) (by simpa using hp1.le)
  have h1 := h (T.indicator fun _ => 1) (measurable_const.indicator hT) (fun z => Set.indicator_le_self' (fun _ _ => zero_le) z)
    (by rw [lintegral_indicator hT]; simp [hTm, Curve.gdp_zero])
  have h2 : ∫⁻ z, T.indicator (fun _ => 1) z ∂(scalarMixture ρ J σ) = ENNReal.ofReal (scalarPower ρ J σ p) := by
    rw [lintegral_indicator hT, lintegral_one, Measure.restrict_apply_univ, scalarPower,
      ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (subsetProb_nonneg hρ S) (Phi_pos _).le]
    simp only [scalarMixture, mixture_apply, hTm]
    refine sum_congr rfl fun S _ => ?_
    rw [ENNReal.ofReal_mul (subsetProb_nonneg hρ S), ofReal_Phi, ← Curve.gdp_stdNormalCDF, ← ofReal_Phi, Phi_probit hp hp1]
  rw [h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hr).1 h1

end Scalar

section Repair

variable {κ ι E : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **One round of the mechanism.** The sample is drawn with the independent rates `ρ`, and all noisy counts and all noisy centres are
released. The observer does not see the sample. -/
noncomputable def sampledRelease (G : PublicClusters κ E) (R σ : ℝ) (ρ : ι → ℝ) (x : ι → E) : Measure (κ → ℝ × E) :=
  ∑ S : Finset ι, ENNReal.ofReal (subsetProb ρ S) • jointRelease G R σ x S

/-- The common reference law: the same mechanism without the protected records `J`. -/
noncomputable def referenceRelease (G : PublicClusters κ E) (R σ : ℝ) (ρ : ι → ℝ) (J : Finset ι) (x : ι → E) : Measure (κ → ℝ × E) :=
  ∑ S : Finset ι, ENNReal.ofReal (subsetProb ρ S) • jointRelease G R σ x (S \ J)

variable {G : PublicClusters κ E} {R σ : ℝ} {ρ : ι → ℝ} {J : Finset ι} {x y : ι → E}

omit [Fintype ι] [DecidableEq ι] [BorelSpace E] in
lemma jointRelease_congr {S : Finset ι} (h : ∀ i ∈ S, x i = y i) : jointRelease G R σ x S = jointRelease G R σ y S := by
  rw [jointRelease, jointRelease, newCount_congr h, newCenter_congr h]

omit [BorelSpace E] in
/-- The reference does not depend on the protected records. -/
theorem referenceRelease_congr (h : ∀ i ∉ J, x i = y i) : referenceRelease G R σ ρ J x = referenceRelease G R σ ρ J y := by
  unfold referenceRelease
  refine sum_congr rfl fun S _ => ?_
  rw [jointRelease_congr fun i hi => h i (mem_sdiff.1 hi).2]

/-- **One round is dominated by the scalar experiment**, if the noise is larger by the factor `√2`. -/
theorem dominates_sampledRelease (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hc : ∀ k, ‖G.center k‖ ≤ R) (hσ : 0 < σ)
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (J : Finset ι) (x : ι → E) :
    Dominates (scalarMixture ρ J σ) (gaussianReal 0 1) (sampledRelease G R (√2 * σ) ρ x)
      (referenceRelease G R (√2 * σ) ρ J x) := by
  intro ε
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro A hA
  have hσ' : 0 < √2 * σ := by positivity
  set q : Finset ι → ℝ≥0∞ := fun B => jointRelease G R (√2 * σ) x B A with hq
  choose T hT hTm using fun B => exists_common_event (q := q B) prob_le_one
  -- a fixed sample
  have h1 : ∀ S, jointRelease G R (√2 * σ) x S A ≤ gaussianReal (#(S ∩ J) / σ) 1 (T (S \ J)) := by
    intro S
    have h2 := norm_whitenShift_union_le (x := x) hR hG hc hσ' (S \ J) (S ∩ J) (disjoint_sdiff_inter S J)
    rw [sdiff_union_inter] at h2
    have h3 : Indist (Curve.gdp (#(S ∩ J) / σ)) (jointRelease G R (√2 * σ) x (S \ J)) (jointRelease G R (√2 * σ) x S) := by
      refine (indist_noisyRelease_iff hσ' (centerScale_pos hR hG hσ')).2 ?_
      refine ((isoGaussian_isGDPNoise one_pos).shift _).mono (Curve.gdp_mono ?_)
      rw [div_one]
      refine h2.trans_eq ?_
      field_simp
    rw [hTm]
    exact h3 hA
  calc sampledRelease G R (√2 * σ) ρ x A
      = ∑ S, ENNReal.ofReal (subsetProb ρ S) * jointRelease G R (√2 * σ) x S A := by
        rw [sampledRelease, mixture_apply]
    _ ≤ ∑ S, ENNReal.ofReal (subsetProb ρ S) * gaussianReal (#(S ∩ J) / σ) 1 (T (S \ J)) :=
        sum_le_sum fun S _ => by gcongr; exact h1 S
    _ = ∑ S, ENNReal.ofReal (subsetProb ρ S) * scalarMixture ρ J σ (T (S \ J)) := by
        rw [sum_decouple hρ J fun B T' => gaussianReal (#T' / σ) 1 (T B)]
        simp only [scalarMixture, mixture_apply]
    _ ≤ ∑ S, ENNReal.ofReal (subsetProb ρ S) * (ENNReal.ofReal (Real.exp ε) * q (S \ J) +
          hockeyStick ε (scalarMixture ρ J σ) (gaussianReal 0 1)) := by
        refine sum_le_sum fun S _ => ?_
        gcongr
        refine (apply_le_hockeyStick ε _ (gaussianReal 0 1) (hT _)).trans_eq ?_
        rw [hTm, Curve.gdp_zero, Curve.one_apply]
    _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, sum_ofReal_subsetProb hρ, one_mul]
        congr 1
        simp only [referenceRelease, mixture_apply, mul_sum, hq]
        exact sum_congr rfl fun S _ => by rw [mul_left_comm]

omit [BorelSpace E] in
lemma sampledRelease_isProbabilityMeasure (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (G : PublicClusters κ E) (R σ : ℝ) (x : ι → E) :
    IsProbabilityMeasure (sampledRelease G R σ ρ x) := isProbabilityMeasure_mixture hρ _

omit [BorelSpace E] in
lemma referenceRelease_isProbabilityMeasure (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (G : PublicClusters κ E) (R σ : ℝ) (J : Finset ι) (x : ι → E) :
    IsProbabilityMeasure (referenceRelease G R σ ρ J x) := isProbabilityMeasure_mixture hρ _

/-- **The repair for one round.** `σ` is a feasible scale for the scalar calibration of Algorithm 1, and `0 < p < 1`. With the noise
multiplied by `√2`, one round is `(p, r)`-protected. The candidates `data a` differ only in the records of `J`. The assignment rule can
be arbitrary, but it is public. The theorem does not use that the rates come from optimal weights or that `σ` is the least scale. -/
theorem repaired_release_protected {X : Type*} [Fintype X] (hR : 0 < R) (hG : ∀ k, 0 < G.size k) (hc : ∀ k, ‖G.center k‖ ≤ R)
    (hσ : 0 < σ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hcal : scalarPower ρ J σ p ≤ r)
    {data : X → ι → E} (hdata : ∀ a b, ∀ i ∉ J, data a i = data b i) :
    MeasureSecretProtected p r fun a => sampledRelease G R (√2 * σ) ρ (data a) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a₀⟩⟩
  · intro π hπ
    simpa using hπ.1.2
  have := scalarMixture_isProbabilityMeasure hρ J σ
  have := fun a => sampledRelease_isProbabilityMeasure hρ G R (√2 * σ) (data a)
  have := referenceRelease_isProbabilityMeasure hρ G R (√2 * σ) J (data a₀)
  refine measureSecretProtected_of_dominates (scalarMixture_ac ρ J σ) (testBound_of_scalarPower hρ hσ hp hp1 hcal)
    (Q₀ := referenceRelease G R (√2 * σ) ρ J (data a₀)) fun a => ?_
  rw [referenceRelease_congr (hdata a₀ a)]
  exact dominates_sampledRelease hR hG hc hσ hρ J (data a)

end Repair

section Rounds

variable {κ ι E A : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A]

/-- The public clusters of a round can depend measurably on the history `a : A`. -/
structure MeasurableClusters (G : A → PublicClusters κ E) : Prop where
  size : ∀ k, Measurable fun a => (G a).size k
  center : ∀ k, Measurable fun a => (G a).center k
  assign : ∀ y k, MeasurableSet {a | (G a).assign y = k}

variable {G : A → PublicClusters κ E} {R σ : ℝ} {ρ : ι → ℝ} {J : Finset ι} {x : ι → E}

omit [Fintype κ] [Fintype ι] [DecidableEq ι] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma measurable_newCount [NormedSpace ℝ E] (hG : MeasurableClusters G) (S : Finset ι) (k : κ) :
    Measurable fun a => newCount (G a) R x S k := by
  simp only [newCount, members, card_filter]
  push_cast
  exact ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (hG.size k)).add
    (Finset.measurable_sum _ fun i _ => Measurable.ite (hG.assign _ k) measurable_const measurable_const)

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
private lemma measurable_newCenter (hG : MeasurableClusters G) (S : Finset ι) (k : κ) :
    Measurable fun a => newCenter (G a) R x S k := by
  have h1 := measurable_newCount (R := R) (x := x) hG S k
  simp only [newCenter]
  refine h1.inv.smul (Measurable.add ?_ ?_)
  · exact ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (hG.size k)).smul (hG.center k)
  · simp only [members, sum_filter]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite (hG.assign _ k) measurable_const measurable_const

omit [Fintype ι] [DecidableEq ι] in
private lemma measurable_jointRelease (hG : MeasurableClusters G) (S : Finset ι) :
    Measurable fun a => jointRelease (G a) R σ x S := by
  have h1 := fun k => measurable_newCount (R := R) (x := x) hG S k
  have h2 := fun k => measurable_newCenter (R := R) (x := x) hG S k
  have h3 : ∀ k, Measurable fun a => 2 * R * σ / ((G a).size k : ℝ) := fun k =>
    measurable_const.div ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (hG.size k))
  set f : A × (κ → ℝ × E) → κ → ℝ × E := fun q k =>
    (newCount (G q.1) R x S k + σ * (q.2 k).1, newCenter (G q.1) R x S k + (2 * R * σ / ((G q.1).size k : ℝ)) • (q.2 k).2) with hf
  have hfm : Measurable f := by
    refine measurable_pi_iff.2 fun k => Measurable.prodMk ?_ ?_
    · exact ((h1 k).comp measurable_fst).add (((measurable_pi_apply k).comp measurable_snd).fst.const_mul σ)
    · exact ((h2 k).comp measurable_fst).add (((h3 k).comp measurable_fst).smul ((measurable_pi_apply k).comp measurable_snd).snd)
  refine Measure.measurable_of_measurable_coe _ fun U hU => ?_
  have e : ∀ a, jointRelease (G a) R σ x S U = stdNoise κ E (Prod.mk a ⁻¹' (f ⁻¹' U)) := fun a => by
    rw [jointRelease, noisyRelease, Measure.map_apply (by fun_prop) hU]
    rfl
  simp_rw [e]
  exact measurable_measure_prodMk_left (hfm hU)

omit [Fintype ι] [DecidableEq ι] in
private lemma measurable_mixture {α Ω : Type*} [Fintype α] [MeasurableSpace Ω] (w : α → ℝ≥0∞) {M : A → α → Measure Ω}
    (hM : ∀ S, Measurable fun a => M a S) : Measurable fun a => ∑ S, w S • M a S := by
  refine Measure.measurable_of_measurable_coe _ fun U hU => ?_
  simp only [mixture_apply]
  exact Finset.measurable_sum _ fun S _ => ((Measure.measurable_coe hU).comp (hM S)).const_mul _

/-- One round of the mechanism as a kernel from the histories to the outputs. -/
noncomputable def roundKernel (R σ : ℝ) (ρ : ι → ℝ) (x : ι → E) (G : A → PublicClusters κ E) (hG : MeasurableClusters G) :
    Kernel A (κ → ℝ × E) :=
  ⟨fun a => sampledRelease (G a) R σ ρ x, measurable_mixture _ fun S => measurable_jointRelease hG S⟩

/-- One round of the reference as a kernel. -/
private noncomputable def refKernel (R σ : ℝ) (ρ : ι → ℝ) (J : Finset ι) (x : ι → E) (G : A → PublicClusters κ E)
    (hG : MeasurableClusters G) :
    Kernel A (κ → ℝ × E) :=
  ⟨fun a => referenceRelease (G a) R σ ρ J x, measurable_mixture _ fun S => measurable_jointRelease hG (S \ J)⟩

/-- **`T` adaptive rounds.** Each round draws a new sample with the same rates. The public clusters of the round `t` depend on all
noisy counts and centres of the earlier rounds, by a fixed rule `G t`. The observer sees the noisy counts and centres of all rounds.
-/
noncomputable def secpeRun (R σ : ℝ) (ρ : ι → ℝ) (G : ∀ t : ℕ, (Fin t → κ → ℝ × E) → PublicClusters κ E)
    (hG : ∀ t, MeasurableClusters (G t)) (T : ℕ) (x : ι → E) : Measure (Fin T → κ → ℝ × E) :=
  adaptiveRun (fun t => roundKernel R σ ρ x (G t) (hG t)) T

private lemma pi_ac {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P ≪ Q) (T : ℕ) :
    (Measure.pi fun _ : Fin T => P) ≪ Measure.pi fun _ : Fin T => Q := by
  induction T with
  | zero => rw [Measure.pi_of_empty _ Fin.elim0, Measure.pi_of_empty _ Fin.elim0]
  | succ T ih =>
    have h1 := h.prod ih
    rw [← pi_map_piFinSuccAbove_last (fun _ => P) T, ← pi_map_piFinSuccAbove_last (fun _ => Q) T] at h1
    have h2 := h1.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => ℝ) (Fin.last T)).symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h2

/-- **The repair for `T` adaptive rounds.** The hypothesis `hcal` is the test budget `(p, r)` for the product of `T` independent scalar
experiments. With the noise multiplied by `√2`, the complete list of noisy counts and centres is then `(p, r)`-protected. The public
clusters can depend measurably on the earlier outputs. The sampling rates stay fixed. The theorem does not say that a least scale with
`hcal` exists. -/
theorem repaired_run_protected {X : Type*} [Fintype X] {G : ∀ t : ℕ, (Fin t → κ → ℝ × E) → PublicClusters κ E}
    (hGm : ∀ t, MeasurableClusters (G t)) (hR : 0 < R) (hG : ∀ t h k, 0 < (G t h).size k) (hc : ∀ t h k, ‖(G t h).center k‖ ≤ R)
    (hσ : 0 < σ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) {p r : ℝ} (T : ℕ)
    (hcal : TestBound (Measure.pi fun _ : Fin T => scalarMixture ρ J σ) (Measure.pi fun _ : Fin T => gaussianReal 0 1) p r)
    {data : X → ι → E} (hdata : ∀ a b, ∀ i ∉ J, data a i = data b i) :
    MeasureSecretProtected p r fun a => secpeRun R (√2 * σ) ρ G hGm T (data a) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a₀⟩⟩
  · intro π hπ
    simpa using hπ.1.2
  have := scalarMixture_isProbabilityMeasure hρ J σ
  have h1 : ∀ a t, IsMarkovKernel (roundKernel R (√2 * σ) ρ (data a) (G t) (hGm t)) := fun a t =>
    ⟨fun h => sampledRelease_isProbabilityMeasure hρ (G t h) R (√2 * σ) (data a)⟩
  have h2 : ∀ t, IsMarkovKernel (refKernel R (√2 * σ) ρ J (data a₀) (G t) (hGm t)) := fun t =>
    ⟨fun h => referenceRelease_isProbabilityMeasure hρ (G t h) R (√2 * σ) J (data a₀)⟩
  have h3 : ∀ a, IsProbabilityMeasure (secpeRun R (√2 * σ) ρ G hGm T (data a)) := fun a => by
    unfold secpeRun; infer_instance
  refine measureSecretProtected_of_dominates (pi_ac (scalarMixture_ac ρ J σ) T) hcal
    (Q₀ := adaptiveRun (fun t => refKernel R (√2 * σ) ρ J (data a₀) (G t) (hGm t)) T) fun a => ?_
  refine dominates_adaptiveRun (P := fun _ => scalarMixture ρ J σ) (Q := fun _ => gaussianReal 0 1) (fun t h => ?_) T
  change Dominates _ _ (sampledRelease (G t h) R (√2 * σ) ρ (data a)) (referenceRelease (G t h) R (√2 * σ) ρ J (data a₀))
  rw [referenceRelease_congr (hdata a₀ a)]
  exact dominates_sampledRelease hR (hG t h) (hc t h) hσ hρ J (data a)

end Rounds

section WinProb

/-- The probability that a score with the law `N(v, 1)` is larger than `n` independent scores with the law `N(0, 1)`. This is the
success of the attack with `K = n + 1` clusters. -/
noncomputable def winProb (n : ℕ) (v : ℝ) : ℝ := ∫ z, Phi (z + v) ^ n ∂(gaussianReal 0 1)

lemma integrable_Phi_pow (n : ℕ) (v : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun z => Phi (z + v) ^ n) μ := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun z => ?_)
  · exact ((continuous_Phi.comp (continuous_add_const v)).pow n).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (pow_nonneg (Phi_pos _).le _)]
    exact pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le

/-- The success probability is nonnegative. -/
theorem winProb_nonneg (n : ℕ) (v : ℝ) : 0 ≤ winProb n v := integral_nonneg fun _ => pow_nonneg (Phi_pos _).le _

/-- The success probability grows with the shift. -/
theorem winProb_mono (n : ℕ) : Monotone (winProb n) := fun v w h =>
  integral_mono (integrable_Phi_pow n v _) (integrable_Phi_pow n w _) fun z =>
    pow_le_pow_left₀ (Phi_pos _).le (Phi_strictMono.monotone (by linarith)) n

/-- Without a shift, each of the `n + 1` scores wins with the same probability. -/
theorem winProb_zero (n : ℕ) : winProb n 0 = 1 / (n + 1) := by
  have h1 : winProb n 0 = ∫ z, Phi z ^ n * phi z := by
    rw [winProb, integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [phi, mul_comm]
  have h2 : ∀ z, HasDerivAt (fun z => Phi z ^ (n + 1) / (n + 1)) (Phi z ^ n * phi z) z := fun z => by
    refine (((hasDerivAt_Phi z).pow (n + 1)).div_const ((n : ℝ) + 1)).congr_deriv ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have h3 : Integrable fun z => Phi z ^ n * phi z := by
    refine Integrable.bdd_mul (c := 1) (integrable_gaussianPDFReal 0 1) (continuous_Phi.pow n).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (Phi_pos _).le _)]
    exact pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le
  rw [h1, integral_of_hasDerivAt_of_tendsto h2 h3 ((tendsto_Phi_atBot.pow (n + 1)).div_const _)
      ((tendsto_Phi_atTop.pow (n + 1)).div_const _)]
  simp

/-- The largest of `n + 1` independent normal scores with one shifted mean. -/
theorem win_event (n : ℕ) (v : ℝ) (i : Fin (n + 1)) :
    (Measure.pi fun l : Fin (n + 1) => gaussianReal (if l = i then v else 0) 1) {s | ∀ l, l ≠ i → s l < s i} =
      ENNReal.ofReal (winProb n v) := by
  have hm := measurePreserving_piFinSuccAbove (fun l : Fin (n + 1) => gaussianReal (if l = i then v else 0) 1) i
  have hU : MeasurableSet {q : ℝ × (Fin n → ℝ) | ∀ l, q.2 l < q.1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_lt ((measurable_pi_apply l).comp measurable_snd) measurable_fst
  have h1 : {s : Fin (n + 1) → ℝ | ∀ l, l ≠ i → s l < s i} =
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i ⁻¹' {q : ℝ × (Fin n → ℝ) | ∀ l, q.2 l < q.1} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · exact fun h l => h _ (Fin.succAbove_ne i l)
    · intro h l hl
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hl
      exact h m
  rw [h1, hm.measure_preimage hU.nullMeasurableSet, Measure.prod_apply hU]
  have h2 : ∀ z : ℝ, (Measure.pi fun l : Fin n => gaussianReal (if i.succAbove l = i then v else 0) 1)
      (Prod.mk z ⁻¹' {q : ℝ × (Fin n → ℝ) | ∀ l, q.2 l < q.1}) = ENNReal.ofReal (Phi z ^ n) := by
    intro z
    have : Prod.mk z ⁻¹' {q : ℝ × (Fin n → ℝ) | ∀ l, q.2 l < q.1} = Set.pi Set.univ fun _ => Set.Iio z := by
      ext q; simp
    rw [this, Measure.pi_pi]
    have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    simp only [Fin.succAbove_ne, ite_false, prod_const, card_univ, Fintype.card_fin]
    rw [measure_congr (Iio_ae_eq_Iic (a := z)), ENNReal.ofReal_pow (Phi_pos _).le, ofReal_Phi]
    rfl
  simp_rw [h2]
  have h3 : gaussianReal v 1 = (gaussianReal 0 1).map fun z => z + v := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [ite_eq_left trivial, h3, lintegral_map (f := fun z => ENNReal.ofReal (Phi z ^ n))
      ((continuous_Phi.pow n).measurable.ennreal_ofReal) (measurable_add_const v), winProb,
    ofReal_integral_eq_lintegral_ofReal (integrable_Phi_pow n v _) (ae_of_all _ fun z => pow_nonneg (Phi_pos _).le _)]

end WinProb

section Geometry

variable {n : ℕ}

/-- The Euclidean space of the examples, with the orthonormal basis `e₀` (`none`) and `e_i` (`some i`). -/
abbrev CexSpace (n : ℕ) : Type := EuclideanSpace ℝ (Option (Fin (n + 1)))

/-- The unit vector `e₀`. -/
noncomputable def cexBase (n : ℕ) : CexSpace n := EuclideanSpace.single none 1

/-- The unit vector `e_i`. -/
noncomputable def cexDir (i : Fin (n + 1)) : CexSpace n := EuclideanSpace.single (some i) 1

/-- The public centre `c_i = -(49/50) e₀ + b e_i` with `b = √(1 - (49/50)²)`. -/
noncomputable def cexCenter (i : Fin (n + 1)) : CexSpace n := -(49 / 50 : ℝ) • cexBase n + √(1 - (49 / 50) ^ 2) • cexDir i

/-- The private vector `x_i = (49/50) e₀ + b e_i`. -/
noncomputable def cexVec (i : Fin (n + 1)) : CexSpace n := (49 / 50 : ℝ) • cexBase n + √(1 - (49 / 50) ^ 2) • cexDir i

lemma cex_inner (a b c d : ℝ) (i j : Fin (n + 1)) :
    ⟪a • cexBase n + b • cexDir i, c • cexBase n + d • cexDir j⟫ = a * c + if i = j then b * d else 0 := by
  simp only [cexBase, cexDir, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left,
    PiLp.single_apply]
  by_cases h : i = j <;> simp [h] <;> ring

lemma cex_norm_sq (a b : ℝ) (i : Fin (n + 1)) : ‖a • cexBase n + b • cexDir i‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, cex_inner]
  simp [sq]

lemma cex_b_sq : √(1 - (49 / 50 : ℝ) ^ 2) ^ 2 = 1 - (49 / 50) ^ 2 := Real.sq_sqrt (by norm_num)

/-- The public centres have the norm `1`. -/
theorem norm_cexCenter (i : Fin (n + 1)) : ‖cexCenter i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, cexCenter, cex_norm_sq, cex_b_sq]; norm_num

/-- The private vectors have the norm `1`. -/
theorem norm_cexVec (i : Fin (n + 1)) : ‖cexVec i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, cexVec, cex_norm_sq, cex_b_sq]; norm_num

lemma cexVec_sub_center (i : Fin (n + 1)) : cexVec i - cexCenter i = (49 / 25 : ℝ) • cexBase n := by
  rw [cexVec, cexCenter, add_sub_add_right_eq_sub, ← sub_smul]
  norm_num

/-- The vector `e₀` has the norm `1`. -/
theorem norm_cexBase : ‖cexBase n‖ = 1 := by simp [cexBase]

/-- The distance from `x_i` to its own centre. -/
theorem dist_cexVec_self (i : Fin (n + 1)) : dist (cexVec i) (cexCenter i) = 49 / 25 := by
  rw [dist_eq_norm, cexVec_sub_center, norm_smul, norm_cexBase, mul_one, Real.norm_of_nonneg (by norm_num)]

/-- The true centre is strictly nearest. -/
theorem lt_dist_cexVec {i j : Fin (n + 1)} (h : i ≠ j) : 49 / 25 < dist (cexVec i) (cexCenter j) := by
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have h1 : ‖cexVec i - cexCenter j‖ ^ 2 = 2 - 2 * (-(49 / 50) ^ 2) := by
    rw [norm_sub_sq_real, norm_cexVec, norm_cexCenter, cexVec, cexCenter, cex_inner]
    simp only [h, ite_false]
    ring
  rw [h1]
  norm_num

/-- The centre `-e₀` is farther from `x_i` than the centre `c_i`. -/
theorem lt_dist_cexVec_base (i : Fin (n + 1)) : 49 / 25 < dist (cexVec i) (-cexBase n) := by
  rw [dist_eq_norm, sub_neg_eq_add]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have h1 : cexVec i + cexBase n = (99 / 50 : ℝ) • cexBase n + √(1 - (49 / 50) ^ 2) • cexDir i := by
    rw [cexVec, add_right_comm]
    congr 1
    nth_rw 2 [← one_smul ℝ (cexBase n)]
    rw [← add_smul]
    norm_num
  rw [h1, cex_norm_sq, cex_b_sq]
  norm_num

/-- The centre `-e₀` is not one of the centres `c_i`. -/
theorem neg_base_ne_center (i : Fin (n + 1)) : -cexBase n ≠ cexCenter i := by
  intro h
  have h1 : ⟪-cexBase n, cexBase n⟫ = ⟪cexCenter i, cexBase n⟫ := by rw [h]
  have h2 := cex_inner (-(49 / 50)) (√(1 - (49 / 50) ^ 2)) 1 0 i i
  simp only [one_smul, zero_smul, add_zero, mul_zero, ite_self] at h2
  rw [cexCenter, h2, inner_neg_left, real_inner_self_eq_norm_sq, norm_cexBase] at h1
  norm_num at h1

end Geometry

section Attack

variable {n : ℕ} {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The score of the cluster `emb i`: the whitened displacement of the noisy pair from the public pair, projected on the direction
of the displacement by the record `x_i`. The public size is `100`, the radius is `1`, and the noise on the centre has the scale `σ /
50`. -/
noncomputable def cexScore (σ : ℝ) (emb : Fin (n + 1) → κ) (y : κ → ℝ × CexSpace n) (i : Fin (n + 1)) : ℝ :=
  ((y (emb i)).1 - 100 + 98 / 101 * (50 * ⟪cexBase n, (y (emb i)).2 - cexCenter i⟫)) / (σ * √(1 + (98 / 101) ^ 2))

/-- The event that the score of the cluster `emb i` is the largest one. -/
def cexWin (σ : ℝ) (emb : Fin (n + 1) → κ) (i : Fin (n + 1)) : Set (κ → ℝ × CexSpace n) :=
  {y | ∀ l, l ≠ i → cexScore σ emb y l < cexScore σ emb y i}

omit [Fintype κ] [DecidableEq κ] in
lemma measurable_cexScore (σ : ℝ) (emb : Fin (n + 1) → κ) : Measurable (cexScore σ emb) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold cexScore
  fun_prop

lemma measurableSet_win_scores (i : Fin (n + 1)) : MeasurableSet {s : Fin (n + 1) → ℝ | ∀ l, l ≠ i → s l < s i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply l) (measurable_pi_apply i)

omit [Fintype κ] [DecidableEq κ] in
lemma measurableSet_cexWin (σ : ℝ) (emb : Fin (n + 1) → κ) (i : Fin (n + 1)) : MeasurableSet (cexWin σ emb i) :=
  measurable_cexScore σ emb (measurableSet_win_scores i)

omit [Fintype κ] [DecidableEq κ] in
lemma disjoint_cexWin (σ : ℝ) (emb : Fin (n + 1) → κ) {i j : Fin (n + 1)} (h : i ≠ j) :
    Disjoint (cexWin σ emb i) (cexWin σ emb j) :=
  Set.disjoint_left.2 fun _ h1 h2 => lt_asymm (h1 j h.symm) (h2 i h)

/-- One noisy pair gives one normal number. -/
private lemma block_law {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {e : E} (he : ‖e‖ = 1) (h m : ℝ) :
    ((gaussianReal 0 1).prod (stdGaussian E)).map (fun w => m + (w.1 + h * ⟪e, w.2⟫) / √(1 + h ^ 2)) = gaussianReal m 1 := by
  have h1 : (stdGaussian E).map (fun x => ⟪e, x⟫) = gaussianReal 0 1 := by
    have := isoGaussian_map_inner (E := E) 1 he
    simpa [isoGaussian] using this
  have hv : 0 < √(1 + h ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : (fun w : ℝ × E => m + (w.1 + h * ⟪e, w.2⟫) / √(1 + h ^ 2)) =
      (fun s : ℝ × ℝ => s.1 + s.2) ∘ Prod.map (fun a : ℝ => 1 / √(1 + h ^ 2) * a + m)
          ((fun a : ℝ => h / √(1 + h ^ 2) * a) ∘ fun x : E => ⟪e, x⟫) := by
    funext w
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
    ring
  rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), h1]
  have h3 : (gaussianReal 0 1).map (fun a : ℝ => 1 / √(1 + h ^ 2) * a + m) = gaussianReal m (Real.toNNReal ((1 / √(1 + h ^ 2)) ^ 2)) := by
    have : (fun a : ℝ => 1 / √(1 + h ^ 2) * a + m) = (fun a => a + m) ∘ fun a => 1 / √(1 + h ^ 2) * a := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · simp
    · ext
      rw [Real.coe_toNNReal _ (sq_nonneg _), mul_one]
      rfl
  have h4 : (gaussianReal 0 1).map (fun a : ℝ => h / √(1 + h ^ 2) * a) = gaussianReal 0 (Real.toNNReal ((h / √(1 + h ^ 2)) ^ 2)) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      rw [Real.coe_toNNReal _ (sq_nonneg _), mul_one]
      rfl
  rw [h3, h4]
  change (gaussianReal _ _).conv (gaussianReal _ _) = _
  rw [gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  ext
  rw [NNReal.coe_add, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _), div_pow, div_pow, Real.sq_sqrt (by positivity),
    NNReal.coe_one]
  field_simp

omit [DecidableEq κ] in
/-- **The law of the scores.** -/
lemma score_law {σ : ℝ} (hσ : 0 < σ) {emb : Fin (n + 1) → κ} (hemb : Function.Injective emb) {s : κ → ℝ} (hs : ∀ i, s (emb i) = σ / 50)
    (N : κ → ℝ) (C : κ → CexSpace n) :
    (noisyRelease σ s N C).map (cexScore σ emb) = Measure.pi fun i => gaussianReal
      ((N (emb i) - 100 + 98 / 101 * (50 * ⟪cexBase n, C (emb i) - cexCenter i⟫)) / (σ * √(1 + (98 / 101) ^ 2))) 1 := by
  set m : Fin (n + 1) → ℝ := fun i =>
    (N (emb i) - 100 + 98 / 101 * (50 * ⟪cexBase n, C (emb i) - cexCenter i⟫)) / (σ * √(1 + (98 / 101) ^ 2)) with hm
  set f : Fin (n + 1) → ℝ × CexSpace n → ℝ := fun i w => m i + (w.1 + 98 / 101 * ⟪cexBase n, w.2⟫) / √(1 + (98 / 101) ^ 2) with hf
  have hv : 0 < √(1 + (98 / 101 : ℝ) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : (noisyRelease σ s N C).map (cexScore σ emb) = (stdNoise κ (CexSpace n)).map fun z i => f i (z (emb i)) := by
    rw [noisyRelease, Measure.map_map (measurable_cexScore σ emb) (by fun_prop)]
    congr 1
    funext z i
    simp only [Function.comp_apply, cexScore, hf, hm, hs]
    rw [add_sub_right_comm (C (emb i)), inner_add_right, real_inner_smul_right]
    field_simp
    ring
  have hfm : ∀ i, Measurable (f i) := fun i => by simp only [hf]; fun_prop
  have h2 : iIndepFun (fun (i : Fin (n + 1)) (z : κ → ℝ × CexSpace n) => f i (z (emb i))) (stdNoise κ (CexSpace n)) := by
    have h3 : iIndepFun (fun (k : κ) (z : κ → ℝ × CexSpace n) => z k) (stdNoise κ (CexSpace n)) :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    exact (h3.precomp hemb).comp f hfm
  rw [h1]
  refine ((iIndepFun_iff_map_fun_eq_pi_map fun i => ((hfm i).comp (measurable_pi_apply (emb i))).aemeasurable).1 h2).trans ?_
  congr 1
  funext i
  have h4 : (stdNoise κ (CexSpace n)).map (fun z => z (emb i)) = (gaussianReal 0 1).prod (stdGaussian (CexSpace n)) :=
    (measurePreserving_eval _ (emb i)).map_eq
  rw [← Measure.map_map (hfm i) (measurable_pi_apply _), h4]
  exact block_law norm_cexBase (98 / 101) (m i)

end Attack

section Success

variable {n : ℕ} {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The record `i₀` is in the sample with the probability `ρ i₀`. -/
lemma sum_subsetProb_ite (ρ : ι → ℝ) (i₀ : ι) (A B : ℝ) :
    ∑ S, subsetProb ρ S * (if i₀ ∈ S then A else B) = (1 - ρ i₀) * B + ρ i₀ * A := by
  have h1 : ∑ S, subsetProb ρ S * (if i₀ ∈ S then 1 else 0) = ρ i₀ := by
    have h := Finset.prod_add ρ (fun i => if i = i₀ then 0 else 1 - ρ i) univ
    rw [powerset_univ] at h
    have h2 : ∏ i, (ρ i + if i = i₀ then 0 else 1 - ρ i) = ρ i₀ := by
      rw [prod_eq_single i₀ (fun i _ hi => by simp [hi]) (fun h => absurd (mem_univ _) h)]
      simp
    rw [← h2, h]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : i₀ ∈ S
    · rw [ite_eq_left hS, mul_one, subsetProb, compl_eq_univ_sdiff]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [ite_eq_right fun h : i = i₀ => (mem_sdiff.1 hi).2 (h ▸ hS)]
    · rw [ite_eq_right hS, mul_zero, eq_comm, mul_eq_zero]
      right
      exact prod_eq_zero (i := i₀) (by simp [hS]) (by simp)
  have h3 : ∀ S : Finset ι, subsetProb ρ S * (if i₀ ∈ S then A else B) =
      subsetProb ρ S * B + (A - B) * (subsetProb ρ S * if i₀ ∈ S then 1 else 0) := fun S => by
    split_ifs <;> ring
  simp_rw [h3, sum_add_distrib, ← mul_sum, ← sum_mul, h1, sum_subsetProb]
  ring

/-- The setting of the attack. The clusters `emb j` have the public size `100` and the centres `c_j`. The variable record `i₀` is
`x_i`, and it goes to the cluster `emb i`. No other record goes to one of the clusters `emb j`. -/
structure CexSetting (G : PublicClusters κ (CexSpace n)) (emb : Fin (n + 1) → κ) (x : ι → CexSpace n) (i₀ : ι) (i : Fin (n + 1)) :
    Prop where
  inj : Function.Injective emb
  size : ∀ j, G.size (emb j) = 100
  center : ∀ j, G.center (emb j) = cexCenter j
  record : x i₀ = cexVec i
  assign : G.assign (cexVec i) = emb i
  other : ∀ l, l ≠ i₀ → ∀ j, G.assign (clip 1 (x l)) ≠ emb j

variable {G : PublicClusters κ (CexSpace n)} {emb : Fin (n + 1) → κ} {x : ι → CexSpace n} {i₀ : ι} {i : Fin (n + 1)}

omit [Fintype κ] [Fintype ι] in
lemma CexSetting.members_eq (h : CexSetting G emb x i₀ i) (S : Finset ι) (j : Fin (n + 1)) :
    members G 1 x S (emb j) = if i₀ ∈ S ∧ j = i then {i₀} else ∅ := by
  have hc : clip 1 (x i₀) = cexVec i := by rw [h.record, clip_of_norm_le (norm_cexVec i).le]
  ext l
  simp only [members, mem_filter]
  by_cases hl : l = i₀
  · subst hl
    rw [hc, h.assign, h.inj.eq_iff, eq_comm (a := i)]
    split_ifs with h1 <;> simp [h1]
  · split_ifs <;> simp [hl, h.other l hl j]

omit [Fintype ι] in
/-- **The law of the winner for one sample.** -/
lemma CexSetting.jointRelease_win (h : CexSetting G emb x i₀ i) {σ : ℝ} (hσ : 0 < σ) (S : Finset ι) :
    jointRelease G 1 σ x S (cexWin σ emb i) = ENNReal.ofReal (winProb n (if i₀ ∈ S then √(1 + (98 / 101) ^ 2) / σ else 0)) := by
  have h1 : jointRelease G 1 σ x S (cexWin σ emb i) = (jointRelease G 1 σ x S).map (cexScore σ emb) {s | ∀ l, l ≠ i → s l < s i} := by
    rw [Measure.map_apply (measurable_cexScore σ emb) (measurableSet_win_scores i)]
    rfl
  rw [h1, jointRelease, score_law hσ h.inj (fun j => by rw [h.size]; push_cast; ring), ← win_event n _ i]
  congr 2
  funext j
  congr 1
  have hc : clip 1 (x i₀) = cexVec i := by rw [h.record, clip_of_norm_le (norm_cexVec i).le]
  have hv : (0 : ℝ) < 1 + (98 / 101) ^ 2 := by positivity
  rw [newCenter, newCount, h.members_eq, h.size, h.center]
  by_cases hS : i₀ ∈ S ∧ j = i
  · obtain ⟨hS, rfl⟩ := hS
    simp only [hS, true_and, ite_true, card_singleton, sum_singleton, hc]
    have h2 : ((100 : ℕ) + (1 : ℕ) : ℝ)⁻¹ • (((100 : ℕ) : ℝ) • cexCenter j + cexVec j) - cexCenter j = (49 / 2525 : ℝ) • cexBase n := by
      have h3 : cexVec j = cexCenter j + (49 / 25 : ℝ) • cexBase n := by rw [← cexVec_sub_center]; abel
      rw [h3, ← add_assoc, smul_add, smul_smul, sub_eq_iff_eq_add, add_comm]
      congr 1
      · norm_num
      · nth_rw 2 [← one_smul ℝ (cexCenter j)]
        rw [← add_smul, smul_smul]
        norm_num
    rw [h2, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_cexBase]
    rw [div_eq_div_iff (by positivity) hσ.ne']
    have h4 := Real.mul_self_sqrt hv.le
    push_cast
    linear_combination (-σ) * h4
  · have h2 : (if j = i then (if i₀ ∈ S then √(1 + (98 / 101) ^ 2) / σ else 0) else 0 : ℝ) = 0 := by
      by_cases hj : j = i
      · rw [ite_eq_left hj, ite_eq_right fun h => hS ⟨h, hj⟩]
      · rw [ite_eq_right hj]
    rw [h2, ite_eq_right hS, card_empty, sum_empty]
    simp

/-- **The law of the winner for the sampled release.** -/
theorem CexSetting.sampledRelease_win (h : CexSetting G emb x i₀ i) {σ : ℝ} (hσ : 0 < σ) {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    (sampledRelease G 1 σ ρ x).real (cexWin σ emb i) =
      (1 - ρ i₀) / (n + 1) + ρ i₀ * winProb n (√(1 + (98 / 101) ^ 2) / σ) := by
  rw [Measure.real, sampledRelease, mixture_apply]
  simp_rw [h.jointRelease_win hσ, ← ENNReal.ofReal_mul (subsetProb_nonneg hρ _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (subsetProb_nonneg hρ S) (winProb_nonneg _ _),
    ENNReal.toReal_ofReal (sum_nonneg fun S _ => mul_nonneg (subsetProb_nonneg hρ S) (winProb_nonneg _ _))]
  have h1 : ∀ S : Finset ι, winProb n (if i₀ ∈ S then √(1 + (98 / 101) ^ 2) / σ else 0) =
      if i₀ ∈ S then winProb n (√(1 + (98 / 101) ^ 2) / σ) else winProb n 0 := fun S => by split_ifs <;> rfl
  simp_rw [h1]
  rw [sum_subsetProb_ite, winProb_zero]
  ring

/-- **The success of the attack.** The candidates `X` have a uniform prior, and `f` maps them to the clusters. The attacker takes one
candidate `g i` for each cluster `i`, and guesses the candidate of the cluster with the largest score. -/
theorem attack_success {X : Type*} [Fintype X] [Nonempty X] {f : X → Fin (n + 1)} {g : Fin (n + 1) → X} (hg : ∀ i, f (g i) = i)
    {data : X → ι → CexSpace n} (h : ∀ a, CexSetting G emb (data a) i₀ (f a)) {σ : ℝ} (hσ : 0 < σ) {ρ : ι → ℝ}
        (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    ∑ a, 1 / (Fintype.card X : ℝ) * (sampledRelease G 1 σ ρ (data a)).real {y | g (f a) = a ∧ y ∈ cexWin σ emb (f a)} =
      1 / (Fintype.card X : ℝ) * (1 - ρ i₀ + ρ i₀ * ((n + 1) * winProb n (√(1 + (98 / 101) ^ 2) / σ))) := by
  have hinj : Function.Injective g := fun i j hij => by rw [← hg i, hij, hg]
  rw [← mul_sum]
  congr 1
  rw [← Fintype.sum_of_injective g hinj (fun i => (sampledRelease G 1 σ ρ (data (g i))).real (cexWin σ emb i)) _
      (fun a ha => ?_) fun i => ?_]
  · have h1 : ∀ i, (sampledRelease G 1 σ ρ (data (g i))).real (cexWin σ emb i) =
        (1 - ρ i₀) / (n + 1) + ρ i₀ * winProb n (√(1 + (98 / 101) ^ 2) / σ) := fun i => by
      have h2 := h (g i)
      rw [hg] at h2
      exact h2.sampledRelease_win hσ hρ
    simp_rw [h1]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · have : g (f a) ≠ a := fun h => ha ⟨f a, h⟩
    simp [this]
  · simp only [hg, true_and, Set.ofPred_mem_eq]

/-- A protected release limits the success of the attack. -/
theorem attack_le_of_protected {X : Type*} [Fintype X] [Nonempty X] {f : X → Fin (n + 1)} {g : Fin (n + 1) → X} (hg : ∀ i, f (g i) = i)
    {data : X → ι → CexSpace n} (h : ∀ a, CexSetting G emb (data a) i₀ (f a)) {σ : ℝ} (hσ : 0 < σ) {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    {p r : ℝ} (hp : 1 / (Fintype.card X : ℝ) ≤ p) (hprot : MeasureSecretProtected p r fun a => sampledRelease G 1 σ ρ (data a)) :
    1 / (Fintype.card X : ℝ) * (1 - ρ i₀ + ρ i₀ * ((n + 1) * winProb n (√(1 + (98 / 101) ^ 2) / σ))) ≤ r := by
  rw [← attack_success hg h hσ hρ]
  have := fun a => sampledRelease_isProbabilityMeasure hρ G 1 σ (data a)
  refine hprot.sum_events_le (π := fun _ => 1 / (Fintype.card X : ℝ)) ⟨⟨fun _ => by positivity, by simp⟩, fun _ => hp⟩ (fun a => ?_)
    fun a b hab => Set.disjoint_left.2 fun y hy1 hy2 => ?_
  · exact (MeasurableSet.const _).inter (measurableSet_cexWin σ emb (f a))
  · have h1 : f a ≠ f b := fun h => hab (by rw [← hy1.1, ← hy2.1, h])
    exact Set.disjoint_left.1 (disjoint_cexWin σ emb h1) hy1.2 hy2.2

end Success

section Numbers

/-- The partial sum of the series of `Phi`, as a rational number. -/
private def seriesQ (n : ℕ) (x : ℚ) : ℚ := ∑ i ∈ range n, (-1) ^ i * x ^ (2 * i + 1) / (2 ^ i * (i.factorial : ℚ) * (2 * i + 1))

private lemma cast_seriesQ (n : ℕ) (x : ℚ) : ((seriesQ n x : ℚ) : ℝ) = gaussSeries n x := by
  simp only [seriesQ, gaussSeries]
  push_cast
  rfl

/-- Rational bounds for `1 / √(2 π)`. -/
private def kLo : ℚ := 3989422804014326 / 10000000000000000
private def kHi : ℚ := 3989422804014328 / 10000000000000000

private lemma kappa_mem : ((kLo : ℚ) : ℝ) ≤ (√(2 * Real.pi))⁻¹ ∧ (√(2 * Real.pi))⁻¹ ≤ ((kHi : ℚ) : ℝ) := by
  have hs : 0 < √(2 * Real.pi) := by positivity
  constructor
  · rw [le_inv_comm₀ (by norm_num [kLo]) hs]
    refine Real.sqrt_le_iff.2 ⟨by norm_num [kLo], ?_⟩
    have := Real.pi_lt_d20
    norm_num [kLo] at this ⊢
    linarith
  · rw [inv_le_comm₀ hs (by norm_num [kHi])]
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_d20
    norm_num [kHi] at this ⊢
    linarith

/-- Rational bounds for `Phi x`, `x ≥ 0`, from 40 and 41 terms of the series. -/
private def posLo (x : ℚ) : ℚ := 1 / 2 + min (kLo * seriesQ 40 x) (kHi * seriesQ 40 x)
private def posHi (x : ℚ) : ℚ := 1 / 2 + max (kLo * seriesQ 41 x) (kHi * seriesQ 41 x)

private lemma mul_between {a b k s : ℝ} (h1 : a ≤ k) (h2 : k ≤ b) : min (a * s) (b * s) ≤ k * s ∧ k * s ≤ max (a * s) (b * s) := by
  rcases le_total 0 s with hs | hs
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hs), (mul_le_mul_of_nonneg_right h2 hs).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hs), (mul_le_mul_of_nonpos_right h1 hs).trans (le_max_left _ _)⟩

private lemma pos_mem {x : ℚ} (hx : 0 ≤ x) : ((posLo x : ℚ) : ℝ) ≤ Phi x ∧ Phi x ≤ ((posHi x : ℚ) : ℝ) := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have e1 := Phi_series_alternating 40 hx'
  have e2 := Phi_series_alternating 41 hx'
  rw [show ((-1 : ℝ)) ^ 40 = 1 by norm_num, one_mul] at e1
  rw [show ((-1 : ℝ)) ^ 41 = -1 by norm_num] at e2
  have h1 := (mul_between (s := gaussSeries 40 x) kappa_mem.1 kappa_mem.2).1
  have h2 := (mul_between (s := gaussSeries 41 x) kappa_mem.1 kappa_mem.2).2
  constructor
  · rw [posLo]
    push_cast
    rw [cast_seriesQ]
    linarith
  · rw [posHi]
    push_cast
    rw [cast_seriesQ]
    linarith

/-- Rational bounds for `Phi x`. -/
private def phiLo (x : ℚ) : ℚ := if 0 ≤ x then posLo x else 1 - posHi (-x)
private def phiHi (x : ℚ) : ℚ := if 0 ≤ x then posHi x else 1 - posLo (-x)

private lemma phi_mem (x : ℚ) : ((phiLo x : ℚ) : ℝ) ≤ Phi x ∧ Phi x ≤ ((phiHi x : ℚ) : ℝ) := by
  unfold phiLo phiHi
  split_ifs with h
  · exact pos_mem h
  · have h1 := pos_mem (x := -x) (by linarith)
    push_cast at h1 ⊢
    rw [Phi_neg] at h1
    constructor <;> linarith [h1.1, h1.2]

private lemma le_Phi_of {x b : ℚ} (h : b ≤ phiLo x) : (b : ℝ) ≤ Phi x := le_trans (by exact_mod_cast h) (phi_mem x).1
private lemma Phi_le_of {x b : ℚ} (h : phiHi x ≤ b) : Phi x ≤ (b : ℝ) := (phi_mem x).2.trans (by exact_mod_cast h)

/-- Round down to a multiple of `10⁻¹⁵`. -/
private def down (q : ℚ) : ℚ := (⌊q * 10 ^ 15⌋ : ℤ) / 10 ^ 15

private lemma down_le (q : ℚ) : down q ≤ q := by
  rw [down, div_le_iff₀ (by positivity)]
  exact Int.floor_le _

/-- A rational lower bound for `winProb n v` from `N` cells of the width `d`, which start at `a`. On each cell the monotone function
`Phi (z + v) ^ n` is at least its value at the left end. -/
private def cellSum (a d v : ℚ) (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | N + 1 => cellSum a d v n N + down (max 0 (down (phiLo (a + (N + 1) * d)) - phiHi (a + N * d))) * down
      (max 0 (down (phiLo (a + N * d + v))) ^ n)

private lemma cellSum_le {a d v : ℚ} (hd : 0 ≤ d) (n N : ℕ) :
    ((cellSum a d v n N : ℚ) : ℝ) ≤ ∫ z in Set.Ioc (a : ℝ) (a + N * d), Phi (z + v) ^ n ∂(gaussianReal 0 1) := by
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
  induction N with
  | zero => simp [cellSum]
  | succ N ih =>
    have hint : ∀ s : Set ℝ, IntegrableOn (fun z => Phi (z + v) ^ n) s (gaussianReal 0 1) := fun s =>
      (integrable_Phi_pow n v _).integrableOn
    have hN : (0 : ℝ) ≤ N * d := by positivity
    have hsplit : Set.Ioc (a : ℝ) (a + ((N + 1 : ℕ) : ℝ) * d) = Set.Ioc (a : ℝ) (a + N * d) ∪ Set.Ioc (a + N * d : ℝ)
        (a + (N + 1) * d) := by
      rw [Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by nlinarith)]
      push_cast
      rfl
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint _) (hint _), cellSum]
    push_cast
    refine add_le_add ih ?_
    -- one cell
    have h1 : ((down (max 0 (down (phiLo (a + (N + 1) * d)) - phiHi (a + N * d))) : ℚ) : ℝ) ≤
        (gaussianReal 0 1).real (Set.Ioc (a + N * d : ℝ) (a + (N + 1) * d)) := by
      have h2 : (gaussianReal 0 1).real (Set.Ioc (a + N * d : ℝ) (a + (N + 1) * d)) = Phi (a + (N + 1) * d) - Phi (a + N * d) := by
        rw [Phi, Phi, ← Set.Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.2 (by nlinarith)) measurableSet_Iic]
      have h3 : (down (max 0 (down (phiLo (a + (N + 1) * d)) - phiHi (a + N * d))) : ℚ) ≤ max 0
          (phiLo (a + (N + 1) * d) - phiHi (a + N * d)) :=
        (down_le _).trans (max_le_max le_rfl (sub_le_sub_right (down_le _) _))
      have h4 : ((down (max 0 (down (phiLo (a + (N + 1) * d)) - phiHi (a + N * d))) : ℚ) : ℝ) ≤
          max 0 (((phiLo (a + (N + 1) * d) : ℚ) : ℝ) - ((phiHi (a + N * d) : ℚ) : ℝ)) := by exact_mod_cast h3
      refine h4.trans (max_le measureReal_nonneg ?_)
      rw [h2]
      have h5 := (phi_mem (a + (N + 1) * d)).1
      have h6 := (phi_mem (a + N * d)).2
      push_cast at h5 h6
      linarith
    have h7 : ((down (max 0 (down (phiLo (a + N * d + v))) ^ n) : ℚ) : ℝ) ≤ Phi (a + N * d + v) ^ n := by
      have h8 : (down (max 0 (down (phiLo (a + N * d + v))) ^ n) : ℚ) ≤ max 0 (phiLo (a + N * d + v)) ^ n :=
        (down_le _).trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (down_le _)) n)
      have h9 : ((down (max 0 (down (phiLo (a + N * d + v))) ^ n) : ℚ) : ℝ) ≤ max 0 ((phiLo (a + N * d + v) : ℚ) : ℝ) ^ n :=
          by exact_mod_cast h8
      refine h9.trans (pow_le_pow_left₀ (le_max_left _ _) (max_le (Phi_pos _).le ?_) n)
      have h10 := (phi_mem (a + N * d + v)).1
      push_cast at h10
      exact h10
    calc _ ≤ (gaussianReal 0 1).real (Set.Ioc (a + N * d : ℝ) (a + (N + 1) * d)) * Phi (a + N * d + v) ^ n := by
          refine (mul_le_mul_of_nonneg_left h7 ?_).trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (Phi_pos _).le _))
          have : (0 : ℚ) ≤ down (max 0 (down (phiLo (a + (N + 1) * d)) - phiHi (a + N * d))) := by
            rw [down]
            exact div_nonneg (Int.cast_nonneg (Int.floor_nonneg.2 (mul_nonneg (le_max_left _ _) (by positivity)))) (by positivity)
          exact_mod_cast this
      _ = ∫ _z in Set.Ioc (a + N * d : ℝ) (a + (N + 1) * d), Phi (a + N * d + v) ^ n ∂(gaussianReal 0 1) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := setIntegral_mono_on (integrable_const _).integrableOn (hint _) measurableSet_Ioc fun z hz =>
          pow_le_pow_left₀ (Phi_pos _).le (Phi_strictMono.monotone (by linarith [hz.1])) n

private lemma winProb_ge {a d v b : ℚ} {n N : ℕ} (hd : 0 ≤ d) (h : b ≤ cellSum a d v n N) : (b : ℝ) ≤ winProb n v := by
  refine le_trans (by exact_mod_cast h) ((cellSum_le hd n N).trans ?_)
  exact setIntegral_le_integral (integrable_Phi_pow n v _) (ae_of_all _ fun z => pow_nonneg (Phi_pos _).le _)

/-- The certified bound for four clusters: 24 cells of the width `1/4` from `-3`. -/
theorem winProb_three_gt : 6324 / 10000 < winProb 3 (139 / 100) := by
  have h : ((63241 / 100000 : ℚ) : ℝ) ≤ winProb 3 ((139 / 100 : ℚ) : ℝ) :=
    winProb_ge (a := -3) (d := 1 / 4) (N := 24) (by norm_num) (by decide +kernel)
  push_cast at h
  linarith

/-- The certified bound for 799 clusters: 60 cells of the width `1/20` from `1`. -/
theorem winProb_798_gt : 166 / 10000 < winProb 798 (959 / 1000) := by
  have h : ((1661 / 100000 : ℚ) : ℝ) ≤ winProb 798 ((959 / 1000 : ℚ) : ℝ) :=
    winProb_ge (a := 1) (d := 1 / 20) (N := 60) (by norm_num) (by decide +kernel)
  push_cast at h
  linarith

end Numbers

section Printed

variable {ι Sec : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight budget `η = Φ⁻¹(1 - p) - Φ⁻¹(1 - r)` of one secret, as printed in Algorithm 1 of SecPE. -/
noncomputable def secretBudget (p r : ℝ) : ℝ := probit (1 - p) - probit (1 - r)

omit [DecidableEq ι] in
/-- `w` is an optimal solution of the linear program of Algorithm 1, with the total weight as the objective: the weights are nonnegative,
the total weight of the records `J s` that carry the secret `s` is at most the budget `η s`, and the total weight is maximal. This is an
interpretation of the displayed objective. The predicate does not contain the printed upper bound `w_i ≤ 1` of Equation (6) of SecPE;
`BoxedOptimalWeights` contains it. The weights of the two examples also satisfy the upper bound. -/
structure OptimalWeights (J : Sec → Finset ι) (η : Sec → ℝ) (w : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  budget : ∀ s, ∑ i ∈ J s, w i ≤ η s
  optimal : ∀ w' : ι → ℝ, (∀ i, 0 ≤ w' i) → (∀ s, ∑ i ∈ J s, w' i ≤ η s) → ∑ i, w' i ≤ ∑ i, w i

/-- The printed sampling rate `ρ_i = w_i / ((max_j w_j) * ∑_j w_j)` of Algorithm 1. -/
noncomputable def printedRate (w : ι → ℝ) (i : ι) : ℝ := w i / ((⨆ j, w j) * ∑ j, w j)

/-- The printed noise scale of Algorithm 1 for one round: the least positive `σ` such that, for each secret `s`, the scalar experiment
satisfies the condition of the budget `(p s, r s)`. For finitely many secrets with individual positive minima, this is the maximum of
these minima, as Algorithm 1 prescribes. A least positive scale does not always exist (`not_isPrintedScale_half`). -/
def IsPrintedScale (ρ : ι → ℝ) (J : Sec → Finset ι) (p r : Sec → ℝ) (σ : ℝ) : Prop :=
  IsLeast {τ : ℝ | 0 < τ ∧ ∀ s, scalarPower ρ (J s) τ (p s) ≤ r s} σ

/-- **The claim of Theorem 1 of SecPE for one round, with a noise factor `lam`.** The printed guarantee is `lam = 1`, under the
interpretation of the weights in `OptimalWeights` and the game with a random index. The factor `lam` multiplies both noise scales. The
claim says: for each secret `s`, the joint release of all noisy counts and all noisy centres is `(p s, r s)`-protected. The candidates of
the game differ only in the records `J s`. The claim assumes positive public sizes, a positive radius and an attained least positive
noise scale. Two more hypotheses are not displayed in the paper: the public centres are in the ball of the radius `R` (the printed proof
uses this), and the printed rates are probabilities (see `printedRate_eq_two`). `BoxedOneRoundClaim` is the claim with the printed bound
`w_i ≤ 1`. -/
def OneRoundClaim (lam : ℝ) (κ ι : Type*) {Sec : Type*} (X E : Type*) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p r : Sec → ℝ) : Prop :=
  ∀ (G : PublicClusters κ E) (R σ : ℝ) (J : Sec → Finset ι) (w : ι → ℝ) (s : Sec) (data : X → ι → E),
    G.IsNearest → (∀ k, 0 < G.size k) → 0 < R → (∀ k, ‖G.center k‖ ≤ R) →
    OptimalWeights J (fun s => secretBudget (p s) (r s)) w → (∀ i, 0 ≤ printedRate w i ∧ printedRate w i ≤ 1) →
    IsPrintedScale (printedRate w) J p r σ → (∀ a b, ∀ i ∉ J s, data a i = data b i) →
    MeasureSecretProtected (p s) (r s) fun a => sampledRelease G R (lam * σ) (printedRate w) (data a)

omit [DecidableEq ι] [Fintype ι] in
/-- The printed rate is not always a probability: one record with the weight `1 / 2` has the printed rate `2`. -/
theorem printedRate_eq_two : printedRate (fun _ : Fin 1 => (1 / 2 : ℝ)) 0 = 2 := by
  simp [printedRate]

/-- **The repaired claim.** With the factor `√2` on both noises, the claim of Theorem 1 holds for one round, if `0 < p s < 1` for each
secret `s`. This last hypothesis is not a part of `OneRoundClaim`. -/
theorem oneRoundClaim_sqrt_two (κ ι : Type*) {Sec : Type*} (X E : Type*) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p r : Sec → ℝ}
    (hp : ∀ s, 0 < p s ∧ p s < 1) : OneRoundClaim (√2) κ ι X E p r :=
  fun _ _ _ _ _ s _ _ hG hR hc _ hρ hσ hdata =>
    repaired_release_protected hR hG hc hσ.1.1 hρ (hp s).1 (hp s).2 (hσ.1.2 s) hdata

/-- The scalar power if exactly one record carries the secret. -/
theorem scalarPower_singleton (ρ : ι → ℝ) (i : ι) (σ p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    scalarPower ρ {i} σ p = (1 - ρ i) * p + ρ i * Phi (probit p + 1 / σ) := by
  rw [← sum_subsetProb_ite ρ i (Phi (probit p + 1 / σ)) p, scalarPower]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : i ∈ S
  · rw [ite_eq_left h, inter_singleton_of_mem h, card_singleton, Nat.cast_one]
  · rw [ite_eq_right h, inter_singleton_of_notMem h, card_empty, Nat.cast_zero, zero_div, add_zero, Phi_probit hp hp1]

/-- The printed scale if each secret is in exactly one record, with the same rate `q` and the same budget for all secrets. -/
theorem isPrintedScale_singleton [Nonempty Sec] {ρ : ι → ℝ} {c : Sec → ι} {q p r : ℝ} (hρ : ∀ s, ρ (c s) = q) (hq : 0 < q)
    (hp : 0 < p) (hpr : p < r) (hr : r - (1 - q) * p < q) :
    0 < probit ((r - (1 - q) * p) / q) - probit p ∧
    IsPrintedScale ρ (fun s => {c s}) (fun _ : Sec => p) (fun _ => r) (1 / (probit ((r - (1 - q) * p) / q) - probit p)) := by
  set y := (r - (1 - q) * p) / q with hy
  have hy1 : y < 1 := (div_lt_one hq).2 hr
  have hpy : p < y := by rw [hy, lt_div_iff₀ hq]; linarith
  have hp1 : p < 1 := hpy.trans hy1
  have hPy := Phi_probit (hp.trans hpy) hy1
  have hPp := Phi_probit hp hp1
  have hpos : 0 < probit y - probit p := by
    rw [sub_pos, ← Phi_strictMono.lt_iff_lt, hPy, hPp]
    exact hpy
  have hqy : q * y = r - (1 - q) * p := by rw [hy]; field_simp
  refine ⟨hpos, ⟨one_div_pos.2 hpos, fun s => ?_⟩, fun τ hτ => ?_⟩
  · dsimp only
    rw [scalarPower_singleton _ _ _ _ hp hp1, hρ, one_div_one_div, add_sub_cancel, hPy, hqy]
    linarith
  · obtain ⟨hτ0, hτ1⟩ := hτ
    have h1 := hτ1 (Classical.arbitrary Sec)
    dsimp only at h1
    rw [scalarPower_singleton _ _ _ _ hp hp1, hρ] at h1
    have h2 : Phi (probit p + 1 / τ) ≤ Phi (probit y) := by
      rw [hPy]
      refine le_of_mul_le_mul_left ?_ hq
      rw [hqy]
      linarith
    have h3 := Phi_strictMono.le_iff_le.1 h2
    rw [one_div_le hpos hτ0]
    linarith

/-- The symmetry of the normal quantile. -/
theorem probit_one_sub {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : probit (1 - p) = -probit p := by
  apply Phi_strictMono.injective
  rw [Phi_neg, Phi_probit (by linarith) (by linarith), Phi_probit hp hp1]

/-- An assignment to a nearest centre exists. -/
theorem exists_isNearest {κ E : Type*} [Finite κ] [Nonempty κ] [NormedAddCommGroup E] (size : κ → ℕ) (center : κ → E) :
    ∃ assign : E → κ, (⟨size, center, assign⟩ : PublicClusters κ E).IsNearest := by
  choose f hf using fun y : E => Finite.exists_min fun k => dist y (center k)
  exact ⟨f, hf⟩

end Printed

section FourSecrets

/-- The four public clusters of the first example: size `100` and centres `c_0, …, c_3`. -/
noncomputable def fourClusters (assign : CexSpace 3 → Fin 4) : PublicClusters (Fin 4) (CexSpace 3) := ⟨fun _ => 100, cexCenter, assign⟩

/-- The budget `r = Φ(Φ⁻¹(1/4) + 1)` of the first example. -/
noncomputable def fourBudget : ℝ := Phi (probit (1 / 4) + 1)

private lemma probit_quarter_lt : probit (1 / 4) < -(67 / 100) := by
  rw [← Phi_strictMono.lt_iff_lt, Phi_probit (by norm_num) (by norm_num)]
  have h : ((2501 / 10000 : ℚ) : ℝ) ≤ Phi ((-(67 / 100) : ℚ) : ℝ) := le_Phi_of (by decide +kernel)
  push_cast at h
  linarith

/-- The budget of the first example is less than `0.63`. -/
theorem fourBudget_lt : fourBudget < 63 / 100 := by
  have h : Phi ((33 / 100 : ℚ) : ℝ) ≤ ((63 / 100 : ℚ) : ℝ) := Phi_le_of (by decide +kernel)
  push_cast at h
  refine lt_of_lt_of_le (Phi_strictMono ?_) h
  linarith [probit_quarter_lt]

private lemma sqrt_shift_gt : 139336 / 100000 < √(1 + (98 / 101 : ℝ) ^ 2) := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- The success of the attack for one secret with four candidate values is more than `0.6324`. -/
theorem four_winProb_gt : 6324 / 10000 < winProb 3 (√(1 + (98 / 101) ^ 2)) :=
  winProb_three_gt.trans_le (winProb_mono 3 (by linarith [sqrt_shift_gt]))

/-- Algorithm 1 gives the weight `1`, the rate `1` and the noise scale `σ = 1` for the first example. -/
theorem four_printed_parameters :
    OptimalWeights (fun _ : Fin 1 => {0}) (fun _ => secretBudget (1 / 4) fourBudget) (fun _ : Fin 1 => 1) ∧
    printedRate (fun _ : Fin 1 => 1) = (fun _ => 1) ∧
    IsPrintedScale (fun _ : Fin 1 => 1) (fun _ : Fin 1 => {0}) (fun _ => 1 / 4) (fun _ => fourBudget) 1 := by
  have hη : secretBudget (1 / 4) fourBudget = 1 := by
    rw [secretBudget, probit_one_sub (by norm_num) (by norm_num), fourBudget, probit_one_sub (Phi_pos _) (Phi_lt_one _), probit_Phi]
    ring
  refine ⟨⟨fun _ => zero_le_one, fun _ => by rw [hη, sum_singleton], fun w' _ h => ?_⟩, ?_, ?_⟩
  · have h1 := h 0
    rw [hη, sum_singleton] at h1
    simpa using h1
  · funext i
    simp [printedRate]
  · have h := isPrintedScale_singleton (Sec := Fin 1) (ρ := fun _ : Fin 1 => (1 : ℝ)) (c := fun _ => 0) (q := 1) (p := 1 / 4)
      (r := fourBudget)
      (fun _ => rfl) one_pos (by norm_num) (by
        rw [fourBudget]
        conv_lhs => rw [← Phi_probit (p := 1 / 4) (by norm_num) (by norm_num)]
        exact Phi_strictMono (by linarith)) (by linarith [fourBudget_lt])
    have e : probit ((fourBudget - (1 - 1) * (1 / 4)) / 1) - probit (1 / 4) = 1 := by
      rw [sub_self, zero_mul, sub_zero, div_one, fourBudget, probit_Phi]
      ring
    rw [e, div_one] at h
    exact h.2

private lemma four_setting {assign : CexSpace 3 → Fin 4} (h : (fourClusters assign).IsNearest) (a : Fin 4) :
    CexSetting (fourClusters assign) id (fun _ : Fin 1 => cexVec a) 0 a where
  inj := Function.injective_id
  size _ := rfl
  center _ := rfl
  record := rfl
  assign := by
    by_contra hne
    have h1 := h (cexVec a) a
    have h2 := lt_dist_cexVec (n := 3) (Ne.symm hne)
    change dist (cexVec a) (cexCenter (assign (cexVec a))) ≤ dist (cexVec a) (cexCenter a) at h1
    rw [dist_cexVec_self] at h1
    exact absurd h1 (not_le.2 h2)
  other l hl := absurd (Subsingleton.elim l 0) hl

/-- **The success of the attack for one secret with four candidate values**, with a uniform prior on the four candidates. -/
theorem four_secrets_success {assign : CexSpace 3 → Fin 4} (h : (fourClusters assign).IsNearest) :
    ∑ a : Fin 4, 1 / 4 * (sampledRelease (fourClusters assign) 1 1 (fun _ : Fin 1 => 1) fun _ => cexVec a).real (cexWin 1 id a) =
      winProb 3 (√(1 + (98 / 101) ^ 2)) := by
  have h1 := attack_success (X := Fin 4) (f := id) (g := id) (fun _ => rfl) (fun a => four_setting h a) one_pos (ρ := fun _ => 1)
      (by norm_num)
  simp only [id, true_and, Set.ofPred_mem_eq, Fintype.card_fin, div_one] at h1
  push_cast at h1
  rw [h1]
  ring

/-- **One secret with four candidate values.** The joint release with the printed parameters is not `(1/4, r)`-protected. One private record `x_a` is sampled
with the probability `1`, and the observer sees four noisy counts and four noisy centres. -/
theorem four_secrets_not_protected {assign : CexSpace 3 → Fin 4} (h : (fourClusters assign).IsNearest) :
    ¬ MeasureSecretProtected (1 / 4) fourBudget fun a : Fin 4 =>
      sampledRelease (fourClusters assign) 1 1 (fun _ : Fin 1 => 1) fun _ => cexVec a := by
  intro hprot
  have h1 := attack_le_of_protected (X := Fin 4) (f := id) (g := id) (fun _ => rfl) (fun a => four_setting h a) one_pos (ρ := fun _ => 1)
    (by norm_num) (p := 1 / 4) (by norm_num) hprot
  rw [div_one, Fintype.card_fin] at h1
  push_cast at h1
  linarith [four_winProb_gt, fourBudget_lt]

/-- **The guarantee as printed fails** for four clusters, one private record, one secret, four candidates, `p = 1/4` and `r =
Φ(Φ⁻¹(1/4) + 1)`, under the reading of `OneRoundClaim`. `not_boxedOneRoundClaim_four` is the version with the bound `w_i ≤ 1`. -/
theorem not_oneRoundClaim_four : ¬ OneRoundClaim 1 (Fin 4) (Fin 1) (Fin 4) (CexSpace 3) (fun _ : Fin 1 => 1 / 4) (fun _ => fourBudget) := by
  intro hclaim
  obtain ⟨assign, h⟩ := exists_isNearest (fun _ : Fin 4 => 100) (cexCenter (n := 3))
  obtain ⟨h1, h2, h3⟩ := four_printed_parameters
  have h4 := hclaim (fourClusters assign) 1 1 (fun _ => {0}) (fun _ => 1) 0 (fun a _ => cexVec a) h
      (fun _ => by simp [fourClusters]) one_pos
    (fun k => (norm_cexCenter k).le) h1 (by rw [h2]; norm_num) (by rw [h2]; exact h3)
        (fun a b i hi => absurd (by simp [Subsingleton.elim i 0]) hi)
  rw [h2, one_mul] at h4
  exact four_secrets_not_protected h h4

end FourSecrets

section EightHundred

/-- The 800 public clusters of the second example, each of the size `100`: the centres `c_0, …, c_798` and the centre `-e₀`. -/
noncomputable def manyClusters (assign : CexSpace 798 → Option (Fin 799)) : PublicClusters (Option (Fin 799)) (CexSpace 798) :=
  ⟨fun _ => 100, fun k => k.elim (-cexBase 798) cexCenter, assign⟩

/-- The two private records of the second example. The first record carries the variable secret: the candidate `a` of 10000 has the
vector `x_(a mod 799)`. The second record is `-e₀` for all candidates, and it carries its own secret. -/
noncomputable def manyData (a : Fin 10000) (l : Fin 2) : CexSpace 798 := if l = 0 then cexVec (Fin.ofNat 799 a) else -cexBase 798

/-- The weight `η` of each record in the second example, for `p = 10⁻⁴` and `r = 10⁻³`. -/
noncomputable def manyWeight : ℝ := secretBudget (1 / 10000) (1 / 1000)

/-- The printed rate `1 / (2 η)` of each record in the second example. -/
noncomputable def manyRate : ℝ := 1 / (2 * manyWeight)

/-- The printed noise scale of the second example. -/
noncomputable def manyScale : ℝ :=
  1 / (probit ((1 / 1000 - (1 - manyRate) * (1 / 10000)) / manyRate) - probit (1 / 10000))

private lemma probit_p_lt : probit (1 / 10000) < -(371898 / 100000) := by
  rw [← Phi_strictMono.lt_iff_lt, Phi_probit (by norm_num) (by norm_num)]
  have h : ((100001 / 1000000000 : ℚ) : ℝ) ≤ Phi ((-(371898 / 100000) : ℚ) : ℝ) := le_Phi_of (by decide +kernel)
  push_cast at h
  linarith

private lemma lt_probit_p : -(372 / 100) < probit (1 / 10000) := by
  rw [← Phi_strictMono.lt_iff_lt, Phi_probit (by norm_num) (by norm_num)]
  have h : Phi ((-(372 / 100) : ℚ) : ℝ) ≤ ((9999 / 100000000 : ℚ) : ℝ) := Phi_le_of (by decide +kernel)
  push_cast at h
  linarith

private lemma lt_probit_r : -(309027 / 100000) < probit (1 / 1000) := by
  rw [← Phi_strictMono.lt_iff_lt, Phi_probit (by norm_num) (by norm_num)]
  have h : Phi ((-(309027 / 100000) : ℚ) : ℝ) ≤ ((9999999 / 10000000000 : ℚ) : ℝ) := Phi_le_of (by decide +kernel)
  push_cast at h
  linarith

private lemma probit_r_lt : probit (1 / 1000) < -(309 / 100) := by
  rw [← Phi_strictMono.lt_iff_lt, Phi_probit (by norm_num) (by norm_num)]
  have h : ((10001 / 10000000 : ℚ) : ℝ) ≤ Phi ((-(309 / 100) : ℚ) : ℝ) := le_Phi_of (by decide +kernel)
  push_cast at h
  linarith

private lemma manyWeight_eq : manyWeight = probit (1 / 1000) - probit (1 / 10000) := by
  rw [manyWeight, secretBudget, probit_one_sub (by norm_num) (by norm_num), probit_one_sub (by norm_num) (by norm_num)]
  ring

/-- Rational bounds for the weight `η` of the second example. -/
theorem manyWeight_mem : 62871 / 100000 < manyWeight ∧ manyWeight < 63 / 100 := by
  rw [manyWeight_eq]
  constructor <;> linarith [probit_p_lt, lt_probit_p, lt_probit_r, probit_r_lt]

/-- Rational bounds for the printed rate of the second example. -/
theorem manyRate_mem : 79 / 100 < manyRate ∧ manyRate < 7953 / 10000 := by
  obtain ⟨h1, h2⟩ := manyWeight_mem
  rw [manyRate]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- Algorithm 1 gives the weights `η`, the rates `1 / (2 η)` and the scale `manyScale` for the second example. -/
theorem many_printed_parameters :
    OptimalWeights (fun s : Fin 2 => {s}) (fun _ => secretBudget (1 / 10000) (1 / 1000)) (fun _ : Fin 2 => manyWeight) ∧
    printedRate (fun _ : Fin 2 => manyWeight) = (fun _ => manyRate) ∧ 0 < manyScale ∧
    IsPrintedScale (fun _ : Fin 2 => manyRate) (fun s : Fin 2 => {s}) (fun _ => 1 / 10000) (fun _ => 1 / 1000) manyScale := by
  obtain ⟨h1, h2⟩ := manyWeight_mem
  obtain ⟨h3, h4⟩ := manyRate_mem
  refine ⟨⟨fun _ => by linarith, fun _ => by simp [manyWeight], fun w' _ h => ?_⟩, ?_, ?_⟩
  · refine sum_le_sum fun i _ => ?_
    have h5 := h i
    rwa [sum_singleton] at h5
  · funext i
    simp only [printedRate, ciSup_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, manyRate]
    have : manyWeight ≠ 0 := by linarith
    push_cast
    field_simp
  · have h := isPrintedScale_singleton (Sec := Fin 2) (ρ := fun _ : Fin 2 => manyRate) (c := id) (q := manyRate) (p := 1 / 10000)
      (r := 1 / 1000)
      (fun _ => rfl) (by linarith) (by norm_num) (by norm_num) (by linarith)
    exact ⟨one_div_pos.2 h.1, h.2⟩

/-- The displacement of the attacked cluster in units of the noise. -/
theorem many_shift_gt : 959 / 1000 < √(1 + (98 / 101) ^ 2) / manyScale := by
  obtain ⟨h3, h4⟩ := manyRate_mem
  obtain ⟨-, -, hpos, hsc⟩ := many_printed_parameters
  -- the scale `1 / 0.6883` is feasible
  have hmem : (10000 / 6883 : ℝ) ∈ {τ : ℝ | 0 < τ ∧ ∀ s : Fin 2, scalarPower (fun _ : Fin 2 => manyRate) {s} τ (1 / 10000) ≤ 1 / 1000} := by
    refine ⟨by norm_num, fun s => ?_⟩
    rw [scalarPower_singleton _ _ _ _ (by norm_num) (by norm_num)]
    have h : Phi ((-(303068 / 100000) : ℚ) : ℝ) ≤ ((1221 / 1000000 : ℚ) : ℝ) := Phi_le_of (by decide +kernel)
    push_cast at h
    have h5 : Phi (probit (1 / 10000) + 1 / (10000 / 6883)) ≤ 1221 / 1000000 := by
      refine (Phi_strictMono.monotone ?_).trans h
      norm_num
      linarith [probit_p_lt]
    nlinarith
  have h6 : manyScale ≤ 10000 / 6883 := hsc.2 hmem
  rw [lt_div_iff₀ hpos]
  linarith [sqrt_shift_gt]

private lemma many_setting {assign : CexSpace 798 → Option (Fin 799)} (h : (manyClusters assign).IsNearest) (a : Fin 10000) :
    CexSetting (manyClusters assign) some (manyData a) 0 (Fin.ofNat 799 a) where
  inj := Option.some_injective _
  size _ := rfl
  center _ := rfl
  record := by simp [manyData]
  assign := by
    have h1 := h (cexVec (Fin.ofNat 799 a)) (some (Fin.ofNat 799 a))
    change dist _ ((assign (cexVec (Fin.ofNat 799 a))).elim (-cexBase 798) cexCenter) ≤ dist _ (cexCenter (Fin.ofNat 799 a)) at h1
    rw [dist_cexVec_self] at h1
    change assign (cexVec (Fin.ofNat 799 a)) = _
    rcases h2 : assign (cexVec (Fin.ofNat 799 a)) with _ | j
    · rw [h2] at h1
      exact absurd h1 (not_le.2 (lt_dist_cexVec_base _))
    · rw [h2] at h1
      by_contra hne
      exact absurd h1 (not_le.2 (lt_dist_cexVec fun h => hne (by rw [h])))
  other l hl j := by
    have hx : manyData a l = -cexBase 798 := by simp [manyData, hl]
    rw [hx, clip_of_norm_le (by rw [norm_neg, norm_cexBase])]
    intro h2
    have h1 := h (-cexBase 798) none
    rw [h2] at h1
    change dist _ (cexCenter j) ≤ dist _ (-cexBase 798) at h1
    rw [dist_self] at h1
    exact neg_base_ne_center j (dist_le_zero.1 h1)

private lemma many_rep (i : Fin 799) : Fin.ofNat 799 ((⟨i, by omega⟩ : Fin 10000) : ℕ) = i := by
  ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt i.2]

/-- **The success of the attack with 800 clusters.** -/
theorem many_secrets_success {assign : CexSpace 798 → Option (Fin 799)} (h : (manyClusters assign).IsNearest) :
    ∑ a : Fin 10000, 1 / 10000 * (sampledRelease (manyClusters assign) 1 manyScale (fun _ => manyRate) (manyData a)).real
        {y | (a : ℕ) < 799 ∧ y ∈ cexWin manyScale some (Fin.ofNat 799 a)} =
      1 / 10000 * (1 - manyRate + manyRate * (799 * winProb 798 (√(1 + (98 / 101) ^ 2) / manyScale))) := by
  obtain ⟨h3, h4⟩ := manyRate_mem
  have h1 := attack_success (X := Fin 10000) (f := fun a => Fin.ofNat 799 a) (g := fun i => ⟨i, by omega⟩) many_rep
      (fun a => many_setting h a)
    many_printed_parameters.2.2.1 (ρ := fun _ => manyRate) (fun _ => ⟨by linarith, by linarith⟩)
  rw [Fintype.card_fin, show ((10000 : ℕ) : ℝ) = 10000 by norm_num, show ((798 : ℕ) : ℝ) + 1 = 799 by norm_num] at h1
  rw [← h1]
  refine sum_congr rfl fun a _ => ?_
  have h2 : (⟨(Fin.ofNat 799 a : Fin 799), by omega⟩ : Fin 10000) = a ↔ (a : ℕ) < 799 := by
    rw [Fin.ext_iff]
    simp only [Fin.ofNat]
    omega
  simp only [h2]

/-- The success of the attack is more than `0.001068`, and the budget is `0.001`. -/
theorem many_success_gt :
    1068 / 1000000 < 1 / 10000 * (1 - manyRate + manyRate * (799 * winProb 798 (√(1 + (98 / 101) ^ 2) / manyScale))) := by
  obtain ⟨h3, h4⟩ := manyRate_mem
  have h5 := winProb_798_gt.trans_le (winProb_mono 798 many_shift_gt.le)
  set W := winProb 798 (√(1 + (98 / 101) ^ 2) / manyScale)
  have h6 : 79 / 100 * (799 * (166 / 10000) - 1) < manyRate * (799 * W - 1) :=
    mul_lt_mul'' h3 (by linarith) (by norm_num) (by norm_num)
  linarith

/-- **800 clusters.** The joint release with the printed parameters is not `(10⁻⁴, 10⁻³)`-protected for the first record. -/
theorem many_secrets_not_protected {assign : CexSpace 798 → Option (Fin 799)} (h : (manyClusters assign).IsNearest) :
    ¬ MeasureSecretProtected (1 / 10000) (1 / 1000) fun a : Fin 10000 =>
      sampledRelease (manyClusters assign) 1 manyScale (fun _ => manyRate) (manyData a) := by
  intro hprot
  obtain ⟨h3, h4⟩ := manyRate_mem
  have h1 := attack_le_of_protected (X := Fin 10000) (f := fun a => Fin.ofNat 799 a) (g := fun i => ⟨i, by omega⟩) many_rep
      (fun a => many_setting h a)
    many_printed_parameters.2.2.1 (ρ := fun _ => manyRate) (fun _ => ⟨by linarith, by linarith⟩) (p := 1 / 10000) (by simp) hprot
  have h2 := many_success_gt
  rw [Fintype.card_fin, show ((10000 : ℕ) : ℝ) = 10000 by norm_num, show ((798 : ℕ) : ℝ) + 1 = 799 by norm_num] at h1
  linarith

/-- **The guarantee as printed fails** for 800 clusters, two private records, two secrets, 10000 candidates, `p = 10⁻⁴` and `r =
10⁻³`, under the reading of `OneRoundClaim`. `not_boxedOneRoundClaim_many` is the version with the bound `w_i ≤ 1`. -/
theorem not_oneRoundClaim_many :
    ¬ OneRoundClaim 1 (Option (Fin 799)) (Fin 2) (Fin 10000) (CexSpace 798) (fun _ : Fin 2 => 1 / 10000) (fun _ => 1 / 1000) := by
  intro hclaim
  obtain ⟨assign, h⟩ := exists_isNearest (fun _ : Option (Fin 799) => 100) fun k => k.elim (-cexBase 798) cexCenter
  obtain ⟨h1, h2, h3, h4⟩ := many_printed_parameters
  obtain ⟨h5, h6⟩ := manyRate_mem
  have h7 := hclaim (manyClusters assign) 1 manyScale (fun s => {s}) (fun _ => manyWeight) 0 manyData h
      (fun _ => by simp [manyClusters]) one_pos
    (fun k => ?_) h1 (by rw [h2]; exact fun _ => ⟨by linarith, by linarith⟩) (by rw [h2]; exact h4) (fun a b i hi => ?_)
  · rw [h2, one_mul] at h7
    exact many_secrets_not_protected h h7
  · cases k with
    | none => simp [manyClusters, norm_cexBase]
    | some k => exact (norm_cexCenter k).le
  · have : i ≠ 0 := by simpa using hi
    simp [manyData, this]

end EightHundred

section Boxed

/-! ### The printed bound `w_i ≤ 1` on each weight

Equation (6) of SecPE has the constraint `0 ≤ w_i ≤ 1`. `OptimalWeights` does not have the upper bound. This section adds it. The two
examples also refute the claim with the upper bound, and the repair also holds with it. -/

/-- `w` is an optimal solution of the linear program of Algorithm 1 **with the printed constraint `0 ≤ w_i ≤ 1`** (Equation (6) of
SecPE): each weight is between `0` and `1`, the total weight of the records `J s` that carry the secret `s` is at most the budget `η s`,
and the total weight is maximal among all weights that satisfy these constraints. The total weight as the objective is an interpretation;
see `OptimalWeights`. -/
structure BoxedOptimalWeights {ι Sec : Type*} [Fintype ι] (J : Sec → Finset ι) (η : Sec → ℝ) (w : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  le_one : ∀ i, w i ≤ 1
  budget : ∀ s, ∑ i ∈ J s, w i ≤ η s
  optimal : ∀ w' : ι → ℝ, (∀ i, 0 ≤ w' i) → (∀ i, w' i ≤ 1) → (∀ s, ∑ i ∈ J s, w' i ≤ η s) → ∑ i, w' i ≤ ∑ i, w i

/-- Optimal weights without the upper bound are also optimal with the upper bound, if each of them is at most `1`. -/
theorem OptimalWeights.boxed {ι Sec : Type*} [Fintype ι] {J : Sec → Finset ι} {η : Sec → ℝ} {w : ι → ℝ} (h : OptimalWeights J η w)
    (h1 : ∀ i, w i ≤ 1) : BoxedOptimalWeights J η w :=
  ⟨h.nonneg, h1, h.budget, fun w' h0 _ hb => h.optimal w' h0 hb⟩

/-- **The claim of Theorem 1 of SecPE for one round, with the printed constraint `w_i ≤ 1`** and a noise factor `lam`. This is
`OneRoundClaim` with `BoxedOptimalWeights` in the place of `OptimalWeights`. All other hypotheses are the same. -/
def BoxedOneRoundClaim (lam : ℝ) (κ ι : Type*) {Sec : Type*} (X E : Type*) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p r : Sec → ℝ) : Prop :=
  ∀ (G : PublicClusters κ E) (R σ : ℝ) (J : Sec → Finset ι) (w : ι → ℝ) (s : Sec) (data : X → ι → E),
    G.IsNearest → (∀ k, 0 < G.size k) → 0 < R → (∀ k, ‖G.center k‖ ≤ R) →
    BoxedOptimalWeights J (fun s => secretBudget (p s) (r s)) w → (∀ i, 0 ≤ printedRate w i ∧ printedRate w i ≤ 1) →
    IsPrintedScale (printedRate w) J p r σ → (∀ a b, ∀ i ∉ J s, data a i = data b i) →
    MeasureSecretProtected (p s) (r s) fun a => sampledRelease G R (lam * σ) (printedRate w) (data a)

/-- **With the printed constraint `w_i ≤ 1`, the guarantee as printed also fails** for four clusters, one private record, one secret,
four candidates, `p = 1/4` and `r = Φ(Φ⁻¹(1/4) + 1)`. The weight of the example is `1`. -/
theorem not_boxedOneRoundClaim_four :
    ¬ BoxedOneRoundClaim 1 (Fin 4) (Fin 1) (Fin 4) (CexSpace 3) (fun _ : Fin 1 => 1 / 4) (fun _ => fourBudget) := by
  intro hclaim
  obtain ⟨assign, h⟩ := exists_isNearest (fun _ : Fin 4 => 100) (cexCenter (n := 3))
  obtain ⟨h1, h2, h3⟩ := four_printed_parameters
  have h4 := hclaim (fourClusters assign) 1 1 (fun _ => {0}) (fun _ => 1) 0 (fun a _ => cexVec a) h
    (fun _ => by simp [fourClusters]) one_pos (fun k => (norm_cexCenter k).le) (h1.boxed fun _ => le_rfl)
    (by rw [h2]; norm_num) (by rw [h2]; exact h3) (fun a b i hi => absurd (by simp [Subsingleton.elim i 0]) hi)
  rw [h2, one_mul] at h4
  exact four_secrets_not_protected h h4

/-- **With the printed constraint `w_i ≤ 1`, the guarantee as printed also fails** for 800 clusters, two private records, two secrets,
10000 candidates, `p = 10⁻⁴` and `r = 10⁻³`. The two weights of the example are `manyWeight < 0.63`. -/
theorem not_boxedOneRoundClaim_many :
    ¬ BoxedOneRoundClaim 1 (Option (Fin 799)) (Fin 2) (Fin 10000) (CexSpace 798) (fun _ : Fin 2 => 1 / 10000) (fun _ => 1 / 1000) := by
  intro hclaim
  obtain ⟨assign, h⟩ := exists_isNearest (fun _ : Option (Fin 799) => 100) fun k => k.elim (-cexBase 798) cexCenter
  obtain ⟨h1, h2, h3, h4⟩ := many_printed_parameters
  obtain ⟨h5, h6⟩ := manyRate_mem
  have h7 := hclaim (manyClusters assign) 1 manyScale (fun s => {s}) (fun _ => manyWeight) 0 manyData h
    (fun _ => by simp [manyClusters]) one_pos (fun k => ?_) (h1.boxed fun _ => by linarith [manyWeight_mem.2])
    (by rw [h2]; exact fun _ => ⟨by linarith, by linarith⟩) (by rw [h2]; exact h4) (fun a b i hi => ?_)
  · rw [h2, one_mul] at h7
    exact many_secrets_not_protected h h7
  · cases k with
    | none => simp [manyClusters, norm_cexBase]
    | some k => exact (norm_cexCenter k).le
  · have : i ≠ 0 := by simpa using hi
    simp [manyData, this]

/-- **The repair with the printed constraint `w_i ≤ 1`**: with the factor `√2` on both noises, `BoxedOneRoundClaim` holds if
`0 < p s < 1` for each secret. -/
theorem boxedOneRoundClaim_sqrt_two (κ ι : Type*) {Sec : Type*} (X E : Type*) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p r : Sec → ℝ}
    (hp : ∀ s, 0 < p s ∧ p s < 1) : BoxedOneRoundClaim (√2) κ ι X E p r :=
  fun _ _ _ _ _ s _ _ hG hR hc _ hρ hσ hdata =>
    repaired_release_protected hR hG hc hσ.1.1 hρ (hp s).1 (hp s).2 (hσ.1.2 s) hdata

/-- **The upper bound `w_i ≤ 1` matters for the linear program.** One record and one secret, `p = Φ(-1)` and `r = Φ(1)`: the budget is
`2`. `OptimalWeights` accepts the weight `2`, and its printed rate is `1/2`. The printed constraint excludes this weight. -/
theorem optimalWeights_two :
    OptimalWeights (fun _ : Fin 1 => {0}) (fun _ => secretBudget (Phi (-1)) (Phi 1)) (fun _ : Fin 1 => 2) ∧
      printedRate (fun _ : Fin 1 => 2) 0 = 1 / 2 := by
  have h : secretBudget (Phi (-1)) (Phi 1) = 2 := by
    rw [secretBudget, probit_one_sub (Phi_pos _) (Phi_lt_one _), probit_one_sub (Phi_pos _) (Phi_lt_one _), probit_Phi, probit_Phi]
    norm_num
  simp only [h]
  refine ⟨⟨fun _ => by norm_num, fun _ => by simp, fun w _ hw => ?_⟩, ?_⟩
  · simpa using hw 0
  · norm_num [printedRate, ciSup_const]

/-- **The smallest positive noise scale of Algorithm 1 does not always exist.** Two secrets, each in its own record, `p = 1/4` and
`r = 3/4`. With the printed constraint `w_i ≤ 1` the optimal weights are `1`, and the printed rates are `1/2`. The power of each test of
the level `p` is at most `5/8 < r` for each positive scale. So each positive scale satisfies the budget, and there is no least one. For
these weights and rates `BoxedOneRoundClaim` says nothing, because its hypothesis about the scale is false. -/
theorem not_isPrintedScale_half :
    BoxedOptimalWeights (fun s : Fin 2 => {s}) (fun _ => secretBudget (1 / 4) (3 / 4)) (fun _ : Fin 2 => 1) ∧
    printedRate (fun _ : Fin 2 => 1) = (fun _ => 1 / 2) ∧
    ∀ σ, ¬ IsPrintedScale (fun _ : Fin 2 => 1 / 2) (fun s : Fin 2 => {s}) (fun _ => 1 / 4) (fun _ => 3 / 4) σ := by
  have hη : 1 ≤ secretBudget (1 / 4) (3 / 4) := by
    rw [secretBudget, probit_one_sub (by norm_num) (by norm_num), show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
    linarith [probit_quarter_lt]
  refine ⟨⟨fun _ => zero_le_one, fun _ => le_rfl, fun s => by simpa using hη, fun w' _ h1 _ => sum_le_sum fun i _ => h1 i⟩, ?_,
    fun σ hσ => ?_⟩
  · funext i
    norm_num [printedRate, ciSup_const]
  · have h0 : 0 < σ := hσ.1.1
    have hle : σ ≤ σ / 2 := by
      refine hσ.2 ⟨by positivity, fun s => ?_⟩
      rw [scalarPower_singleton _ _ _ _ (by norm_num) (by norm_num)]
      linarith [Phi_lt_one (probit (1 / 4) + 1 / (σ / 2))]
    linarith

/-- **When the protection is empty.** If the number of candidates times `p` is less than `1`, no prior has all probabilities at most
`p`, so `MeasureSecretProtected p r` holds for each release. In the two examples this product is `1`. -/
theorem measureSecretProtected_of_card_mul_lt {X Ω : Type*} [Fintype X] [MeasurableSpace Ω] {p r : ℝ}
    (h : (Fintype.card X : ℝ) * p < 1) (P : X → Measure Ω) : MeasureSecretProtected p r P := by
  intro π hπ
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hπ.2 i)
  rw [hπ.1.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact absurd hsum (not_le.2 h)

end Boxed

end CountCenter

end DPLean
