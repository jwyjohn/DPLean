import DPLean.Core.GaussianComposition
import DPLean.Core.GaussianMulti
import DPLean.Core.GaussianProfile
import DPLean.Core.Sensitivity
import DPLean.OneDirection.RandomShift
import DPLean.Sampling.ClientFirstBound
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Probability.UniformOn

/-!
# Fed-SGM: the printed sketch-size scaling of the noise variance fails for the final gradient-descent model

**The printed statement.** Fed-SGM, *Sketched Gaussian Mechanism for Private Federated Learning* (arXiv 2509.08195v1, 9 September 2025),
adds Gaussian noise to a Gaussian sketch `R g ∈ ℝ^b` of a clipped client update. The privacy theorem (Theorem 4.1 in Section 4.1, with
Equation (5)) says that there are absolute constants `c₃, c₄ > 0` such that, for `q = N / C`, `δ > 0` and `0 < ε ≤ c₃ q √T`, the noise
variance

`σ² ≥ c₄ q τ² √T log(2 q T / δ) / (√b ε)`

is sufficient for client-level `(ε, δ)`-DP. So the printed variance decreases as `1/√b` in the sketch size `b`. But the model update of
Algorithm 2 uses `Rᵀ` with the same matrix `R`.

**The reading.** We use fixed-roster client replacement, the gradient-descent (GD) global optimizer of Appendix C, and a known initial
model. The observer receives only the final model `θ_T`. The sketch matrices, the client selections and the Gaussian noise stay hidden.

This file has two separate negative results. They are about different claims.

* **(a) Theorem 4.1 as printed fails for each choice of its absolute constants.** For all `c₃, c₄ > 0` we construct parameters that satisfy
  Equation (5) and the printed budget condition, and for which the differential privacy inequality as printed fails. The construction has one
  client, one round, `τ = 1`, `ε = min(1, c₃/2)`, `δ = 1/4` and a sufficiently large sketch size `b`. These constructed parameters are far
  from the parameters of the experiments of the paper.
* **(b) The privacy pair that the paper reports for its BERT experiment does not hold for worst-case client losses under the GD server.** The
  reported settings are `C = 625`, `N = 4`, `K = 18`, `T = 200`, `b = 200000`, `τ = 1`, the noise scale `0.1071` (we take this displayed value
  as exact) and the pair `(1.44, 10⁻⁵)`. This result is about the reported pair. It is NOT a failure of Theorem 4.1 at these parameters: the
  budget condition `1.44 ≤ c₃ q √T` of the theorem needs `c₃ > 15.9` there (`bert_budget_condition`), and the paper gives no values of the
  constants. By numerical evaluation (not in Lean), the noise condition of Equation (5) at these parameters needs approximately
  `c₄ ≤ 6.554`. The audit report says that Section 5 of the paper takes the experimental noise scales from a numerical computation with Rényi
  differential privacy.

**What the results do not say.** The client losses are worst-case losses. Nothing is claimed about the trained models of the paper, and no
leakage from a trained checkpoint is shown. The paper also reports experiments with Adam as the global optimizer. The results do not cover
Adam.

**What stays valid.** The accuracy measurements of the paper are not affected. The optimization theorem (also with the number 4.1, in Section
4.2) is a different statement, and this file does not treat it. The marginal Gaussian law of the sketch of a fixed vector, for the entry
variance `1/b`, stays valid. A changed mechanism, which also clips the sketched vectors, has a proved guarantee without the factor `1/√b`
(`fedSGMClipped_gdp`).

**The setting.** There are `C` clients. The loss of a client is a `C¹` function on `ℝ^d` (`FedLoss`); it represents the empirical loss of
the data of the client. In each round, `N` clients are selected uniformly without replacement, independently of the other rounds. Each
selected client does `K` deterministic full-batch gradient steps, divides the displacement by the local learning rate, and clips it to the
norm `τ` (`fedUpdate`). It sends `ηl (R g_c + z_c)` with `z_c ~ N(0, σ² I_b)`. The matrix `R` has independent `N(0, v)` entries, it is fresh
in each round, and it is the same for all clients of the round. Algorithm 2 averages the messages and broadcasts the average. The GD update
applies the transpose of the same matrix: the model moves by `- ηg Rᵀ (average)` (`fedRound`). `fedSGM` is the law of `θ_T`. Two inputs are
adjacent if the losses of at most one client differ (`FedClientAdj`). The counterexamples are realized by identical examples within each
client, so minibatch gradients are equal to the full-batch gradients.

**The results.**

* *Theorem A, two scalar laws.* For `b ≥ 1`, let `X_i, Z_i` be `2 b` independent standard normal variables, `U = (1/b) ∑ X_i²` and
  `V = (s/√b) ∑ X_i Z_i`. The hockey-stick divergence of `U + V` from `V` is at least `1 - 8/b - 4 (1 + e^ε) s²`
  (`sketchScalar_event`, `sketchScalar_hockeyStick`). For `b ≥ 100`, `s² ≤ 1/100`, `ε ≤ 1` it is more than `3/4`
  (`sketchScalar_hockeyStick_gt`). These laws arise from one coordinate of `Rᵀ (R g + z)` for `g = e_j` and `g = 0`, if the sketch entries
  have the variance `1/b` and the independent noise coordinates have the variance `s²` (`desketch_coord_law`).
* *Claim (a): no absolute constants are sufficient.* `FedSGMPrivacyClaim entryVar c₃ c₄` is the printed statement for fixed constants, in the
  reading above. It is false for all `c₃, c₄ > 0` (`not_fedSGMPrivacyClaim`), for the entry variance `1/b` (`not_fedSGMPrivacyClaim_inv`) and
  for the entry variance `1/√b` (`not_fedSGMPrivacyClaim_invSqrt`). The explicit form is `fedSGM_oneClient_gap`, `fedSGM_oneClient_fails`:
  one client, one round, `b ≥ max(100, 10000 K₀²)` with `K₀ = c₄ log 8 / ε`; the divergence is more than `3/4`, and the target `δ` is `1/4`.
* *Many clients and many rounds.* Let `P₁, P₀` be the laws of `θ_T` for one tilted client and for constant losses, and let `v ≥ 1/b`. One
  event has the gap `P₁(E) - e^ε P₀(E) ≥ 1 - (1 - N/C)^T - 8 T (N/C) / b - 4 T N (1 + e^ε) σ² / τ²` (`fedSGM_event_bounds`,
  `fedSGM_event_gap`). Fix `1 ≤ N ≤ C`, `T ≥ 1`, `τ > 0`, `ε > 0`, `c₄ > 0` and `0 < δ < 1 - (1 - N/C)^T`. For every sufficiently large `b`,
  if the variance is equal to Equation (5), then the final GD model violates `(ε, δ)`-DP on a fixed-roster replacement pair, for both
  readings of the entry variance (`fedSGM_eventually_fails`). This asymptotic statement is about the calibration formula. An application to
  Theorem 4.1 also needs its budget condition `ε ≤ c₃ q √T`. The Lean theorem has no hypothesis on the signs of `ε` and `c₄`, and it accepts
  `δ = 0`. The published formula has no meaning for `δ = 0`, and for some nonpositive `ε` or `c₄` no noise scale satisfies the equality. For
  such values the theorem says nothing about the paper.
* *Claim (b): the BERT settings.* The theorems hold for each fixed initial model, each number `K ≥ 1` of local steps, each pair of positive
  learning rates and each dimension `d ≥ 1`. With the entry variance `1/b`, one event of the final GD model has a gap of more than `0.0023` at
  `ε = 1.44` (`fedSGM_bert_gap`). This excludes `(1.44, δ)`-DP for each `0 ≤ δ ≤ 0.0023`, and so for the reported `10⁻⁵`
  (`fedSGM_bert_fails`). With the entry variance `1/√b`, another event of the final model has a gap of more than `1/4`
  (`fedSGM_bert_gap_invSqrt`).
* *A corrected mechanism.* Each client clips the sketched vector `R g_c` to the norm `τ` before it adds the noise. The original clipping of
  the local update stays. For `σ > 0` the final GD model is then `√T (2 τ) / (√N σ)`-GDP (Gaussian differential privacy) for fixed-roster
  replacement (`fedSGMClipped_gdp`, `fedSGMClipped_approx`). The parameter does not contain `b`. The factor `2` is necessary for the
  sensitivity under replacement, because two clipped vectors can be opposite. The general theorem for an arbitrary measurable state
  (`clipSketch_run_gdp`) also permits a state that keeps the selected sets, the matrices and the noisy sums over the selected clients. The
  file does not separately instantiate that transcript state. Individual client messages are outside this guarantee. We do not claim that the
  GDP parameter is optimal for an observer of the final model only.

**The proof.** The changed client has the loss `(τ/K) θ_j`, and each other client has a constant loss. All local updates are then `τ e_j`
or `0`, and the clipping has no effect. The coordinate `j` of `θ₀ - θ_T`, divided by `ηg ηl / N`, is
`∑_t (1[c₀ selected] τ ‖R_t e_j‖² + ∑_{c selected} ⟨R_t e_j, z_{c,t}⟩)`. The signal does not become smaller with `b`: for the entry
variance `1/b`, `‖R_t e_j‖²` has the mean `1` and the variance `2/b`. The noise has the variance `T N σ²`. Chebyshev's bound for the event
"more than half of one signal" gives the gap. For the BERT settings the tested event is `(θ₀_j - θ_T_j) / (ηg ηl / 4) > 8.64`. Conditional on
the matrices and the selected clients, this statistic is Gaussian. The proof bounds the probability for the changed input with the
participation counts zero to six. It also bounds the tail for the reference input and the probability of exceptional sketch norms (at most
`10⁻⁶`, from Chernoff bounds for sums of squares). The normal tails have rational bounds from the alternating series. The corrected guarantee
is the Gaussian mechanism for the noisy sum with the sensitivity `2 τ` and the noise scale `√N σ`, for each fixed matrix and selected set,
with adaptive Gaussian composition over the rounds.

**Verdicts for the version.** They are from the earlier review `reviews/codex_scan9_peft_check.md` (Section 2.1) and from the audit report
`reviews/codex_scan10_lean_audit_d3.md` (Section 3). The version is arXiv v1.

| Claim in arXiv v1 | Verdict of the reports | In this file |
|---|---|---|
| Theorem 4.1 (privacy), final GD model, arbitrary positive constants | fails as printed, for constructed parameters | **yes** |
| Theorem 4.1, the observer also knows `R_t` | fails as printed, for the same parameters | not in Lean (`θ_T` is a function of what this observer sees) |
| Theorem 4.1 at the BERT parameters | not established: the paper gives no constants, and the budget condition needs `c₃ > 15.9` | only `bert_budget_condition` |
| Privacy pair reported for the BERT experiment, final GD model | does not hold for worst-case client losses | **yes** |
| The same pair, an observer of all reconstructed updates | the earlier review gives a violation under this additional observation convention | no |
| The same pair, final model with the Adam or AMSGrad optimizer | no violation is established | no |
| Theorem 3.2, the optimizer uses `R_t` again | depends on a reading | no |
| Theorems 3.1 and 3.2, hidden sketch, growing budget, unrestricted optimizer | the unrestricted statements fail as printed | no |
| Lemmas 3.2 and 3.4, all Rényi orders | the unrestricted statements fail as printed | no |
| NeurIPS 2025 version of the theorems | not checked: only the abstract was read | no |

The counterexamples of the earlier review for Theorems 3.1 and 3.2 use the printed growing-budget ranges and an optimizer that keeps
information about the hidden sketches. Their asymptotic parameters are far from ordinary training with a fixed budget. The counterexamples for
the Rényi inequalities of Lemmas 3.2 and 3.4 use finite orders and a sketch of size `b = 1`. All these results are outside this file. The
marginal Gaussian law and the Gaussian divergence formula on its finite-integral domain stay valid.

**Modelling choices** (Section 2.3 of the earlier review, with the additions of the audit report).

| Choice | Verdict |
|---|---|
| All data of one named client change; the list of clients is fixed | natural reading of the client-level description and of Algorithm 2 |
| The other input has a zero update of the changed client; the other clients have zero updates | permitted by constant losses |
| Removal of a client, with selection from `C - 1` clients | the paper does not specify it; not in this file |
| Independent uniform client selections in different rounds | natural reading of fresh uniform sampling; explicit in Lean |
| One common sketch matrix for all clients of a round, fresh in each round | matches Algorithm 2 |
| Independent Gaussian noise of each selected client | matches the covariance in the analysis of the paper |
| Entry variance `1/b` | the value that the covariance computations of the paper use |
| Entry variance `1/√b` | the literal variance reading of Definition 3.1 |
| GD as the global optimizer | specified in Appendix C; Section 5 reports GD and Adam experiments |
| A fixed and known initial model | an additional convention: Algorithm 2 has a random initialization and gives no law for it |
| The initialization of the experiments | not verified |
| The observer sees only `θ_T` | matches the paper (the output of Algorithm 2) |
| A client can compute the reconstructed aggregate with the sketch matrix | supported by Algorithm 2; not used for the failure |
| The server knows the sketch matrix | the paper does not specify it |
| The outside observer sees each reconstructed update | differs from the paper; not used for the failure |
| The observer sees only the average sketch and never `Rᵀ` of it | differs; not in this file |
| Constant positive learning rates, linear losses | permitted by the paper |
| A trained BERT model has these gradients | the reports cannot tell; the losses here are worst-case losses |
| Full-batch deterministic local gradients | equal to minibatch gradients if all examples of a client are identical |
| `C¹` losses | an additional restriction; it makes the claim weaker, so its failure is stronger |
| `δ < 1` in `FedSGMPrivacyClaim` | an additional restriction, with the same effect |
| Noise is drawn for all clients, and only the selected clients use it | the law of the output is the same |

The two entry variances are alternative readings of an inconsistent notation. They are not two descriptions of the same law. The
counterexamples need only a known initial value of the tested coordinate: the event contains only `θ₀_j` and `θ_T_j`. The Lean theorems are
for each fixed initial model. An initial model that is random in the other coordinates is not in Lean.

**Limits.** Lean proves a lower bound for one event of the final GD model. The smallest valid `δ` for the complete law of the final model is
not determined. *Not in Lean:* the mathematical certificate of the earlier review gives a gap of more than `0.00294` at the same threshold.
*Numerical, not in Lean:* with all squared sketch-column norms equal to one, the gap is approximately `0.00305679`; the audit report gives
approximately `0.00305686` for the finite sketch. The file does not treat the Adam and AMSGrad server steps, a server that sees the
individual messages, the hidden-sketch theorems of Section 3, or the Rényi repair of the unchanged mechanism (Equation (10) of the earlier
review). `fedSGM_oneClient_fails` and `fedSGM_bert_fails` are about a worst-case pair of inputs, not about real data.

**Earlier work.**

* *The privacy concern: PARTLY KNOWN.* A machine-generated Pith review dated 4 August 2026 identifies the conditional Gaussian shift that is
  available to clients who know the sketch matrix. Pith labels that review as unreviewed by a person. The page proposes a one-round
  diagnostic (`d = 1000`, `b = 100`) and questions the experimental accounting. We did not find there a counterexample that uses only the
  final model with hidden matrices, or an evaluated finite-sketch certificate for the reported BERT settings.
* *Clipping the projected client vectors before the noise: KNOWN as a construction.* The audit report names Chen, Choquette-Choo, Kairouz and
  Suresh, *The Fundamental Price of Secure Aggregation in Differentially Private Federated Learning* (arXiv 2203.03761), Section 5 and Lemma
  5.1. That work has a public random projection, clipping of the projected client vectors, Gaussian noise on the aggregate, and
  reconstruction with the transpose. Its projection law, clipping radius and accounting differ from this file.
* *The GDP guarantee of the corrected mechanism: FOLLOWS EASILY* from Gaussian sensitivity and adaptive composition. The audit report names
  *Gaussian Differential Privacy* (arXiv 1905.02383), Theorem 2.7 and Corollary 3.3.
* *The counterexample with the final GD model for all constants, and the finite-sketch certificate for the reported BERT pair: NOT FOUND.* We
  did not find an earlier public proof of these two results, and the reports found no public erratum.
* Related papers that the reports name: *LoRA and Privacy* (arXiv 2601.21719v1, Theorem 5) conditions on a random Wishart projection, for a
  different order of the operations; *The Fast Mixing Mechanism* (arXiv 2605.30600v1, Section 2.3) discusses the privacy of Gaussian sketches;
  *LoRA Provides Differential Privacy by Design* (arXiv 2409.17538v9, Section 3) discusses the vector sketch mechanism; *The Gaussian Mixing
  Mechanism* (arXiv 2505.24603v2, Lemma 2) has the divergence formula for two Gaussian covariances with a positivity condition.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### Moments of Gaussian arrays -/

section Moments

variable {κ : Type*} [Fintype κ]

/-- A linear form of independent centred normal variables, plus a constant. -/
private lemma gaussArray_linear (w : ℝ≥0) (m : ℝ) (a : κ → ℝ) :
    (Measure.pi fun _ : κ => gaussianReal 0 w).map (fun z => m + ∑ k, a k * z k)
      = gaussianReal m (w * Real.toNNReal (∑ k, a k ^ 2)) := by
  set μ : Measure (κ → ℝ) := Measure.pi fun _ : κ => gaussianReal 0 w with hμ
  have hlaw : ∀ k, HasLaw (fun z : κ → ℝ => a k * z k) (gaussianReal (a k * 0) (⟨a k ^ 2, sq_nonneg _⟩ * w)) μ := fun k =>
    gaussianReal_const_mul ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩ (a k)
  have hind : iIndepFun (fun k (z : κ → ℝ) => a k * z k) μ :=
    iIndepFun_pi (X := fun k x => a k * x) fun k => by fun_prop
  have hG : HasGaussianLaw (fun z : κ → ℝ => ∑ k, a k * z k) μ :=
    hind.hasGaussianLaw_fun_sum fun k => (hlaw k).hasGaussianLaw
  have hmem : ∀ k, MemLp (fun x : ℝ => a k * x) 2 (gaussianReal 0 w) := fun k =>
    (memLp_id_gaussianReal 2).const_mul (a k)
  have hmean : ∫ z, ∑ k, a k * z k ∂μ = 0 := by
    rw [integral_finsetSum _ fun k _ => ((hlaw k).hasGaussianLaw).integrable]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := (hlaw k).integral_eq
    simpa using this
  have hvar : Var[fun z : κ → ℝ => ∑ k, a k * z k; μ] = w * ∑ k, a k ^ 2 := by
    have h := variance_sum_pi (μ := fun _ : κ => gaussianReal 0 w) (X := fun k x => a k * x) hmem
    have e : (∑ k, fun z : κ → ℝ => a k * z k) = fun z : κ → ℝ => ∑ k, a k * z k := by
      ext z; simp
    rw [e] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [variance_const_mul, variance_fun_id_gaussianReal]
    ring
  have h1 := hG.map_eq_gaussianReal
  rw [hmean, hvar] at h1
  have h2 : (fun z : κ → ℝ => m + ∑ k, a k * z k) = (fun x => m + x) ∘ fun z => ∑ k, a k * z k := rfl
  rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_const_add, zero_add]
  congr 1
  rw [Real.toNNReal_mul w.coe_nonneg, Real.toNNReal_coe]

/-- The second moment of a normal variable. -/
private lemma gauss_sq_lintegral (m : ℝ) (v : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(gaussianReal m v) = ENNReal.ofReal (m ^ 2 + v) := by
  have hm : MemLp (fun x : ℝ => x) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  rw [← ofReal_integral_eq_lintegral_ofReal hm.integrable_sq (ae_of_all _ fun y => sq_nonneg y)]
  congr 1
  have h := variance_eq_sub hm
  rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at h
  simp only [Pi.pow_apply] at h
  linarith

/-- The second moment of a linear form of independent centred normal variables, plus a constant. -/
private lemma gaussArray_sq_lintegral (w : ℝ≥0) (m : ℝ) (a : κ → ℝ) :
    ∫⁻ z, ENNReal.ofReal ((m + ∑ k, a k * z k) ^ 2) ∂(Measure.pi fun _ : κ => gaussianReal 0 w)
      = ENNReal.ofReal (m ^ 2 + w * ∑ k, a k ^ 2) := by
  have h := lintegral_map (μ := Measure.pi fun _ : κ => gaussianReal 0 w) (f := fun y : ℝ => ENNReal.ofReal (y ^ 2))
    (g := fun z => m + ∑ k, a k * z k) (by fun_prop) (by fun_prop)
  rw [← h, gaussArray_linear, gauss_sq_lintegral]
  congr 2
  push_cast
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ => sq_nonneg _)]

/-- The fourth moment of a centred normal variable. -/
private lemma gauss_fourth (v : ℝ≥0) : ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 v)) := by
    rw [integrableExpSet_fun_id_gaussianReal]; simp
  have h := iteratedDeriv_mgf_zero h0 4
  change _ = ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) at h
  rw [← h, mgf_fun_id_gaussianReal]
  set f : ℝ → ℝ := fun t => Real.exp (0 * t + v * t ^ 2 / 2) with hf
  have hd : ∀ t, HasDerivAt f (v * t * f t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => 0 * t + v * t ^ 2 / 2) (v * t) t := by
      refine (((hasDerivAt_id t).const_mul (0 : ℝ)).add (((hasDerivAt_pow 2 t).const_mul (v : ℝ)).div_const 2)).congr_deriv ?_
      simp; ring
    exact h1.exp.congr_deriv (by rw [hf]; ring)
  have d1 : deriv f = fun t => v * t * f t := funext fun t => (hd t).deriv
  have d2 : deriv (fun t => v * t * f t) = fun t => (v + v ^ 2 * t ^ 2) * f t := funext fun t => by
    refine HasDerivAt.deriv ?_
    exact (((hasDerivAt_id t).const_mul (v : ℝ)).mul (hd t)).congr_deriv (by simp; ring)
  have d3 : deriv (fun t => (v + v ^ 2 * t ^ 2) * f t) = fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t := funext fun t => by
    refine HasDerivAt.deriv ?_
    exact ((((hasDerivAt_pow 2 t).const_mul ((v : ℝ) ^ 2)).const_add (v : ℝ)).mul (hd t)).congr_deriv (by simp; ring)
  have d4 : deriv (fun t => (3 * (v : ℝ) ^ 2 * t + v ^ 3 * t ^ 3) * f t) 0 = 3 * (v : ℝ) ^ 2 := by
    refine HasDerivAt.deriv ?_
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul (3 * (v : ℝ) ^ 2)).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul ((v : ℝ) ^ 3))).mul
      (hd 0)).congr_deriv (by simp [hf])
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [d1, d2, d3, d4]

private lemma memLp_gauss_sq (v : ℝ≥0) : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := (memLp_id_gaussianReal' (μ := 0) (v := v) 4 (by simp)).integrable_norm_pow (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  rw [← abs_pow, abs_of_nonneg (by positivity)]
  ring

private lemma gauss_sq_integral (v : ℝ≥0) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := v) 2)
  rw [variance_id_gaussianReal] at h
  simpa using h.symm

private lemma gauss_sq_variance (v : ℝ≥0) : Var[fun x : ℝ => x ^ 2; gaussianReal 0 v] = 2 * (v : ℝ) ^ 2 := by
  rw [variance_eq_sub (memLp_gauss_sq v), gauss_sq_integral]
  have : ∫ x, ((fun x : ℝ => x ^ 2) ^ 2) x ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
    rw [← gauss_fourth]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [Pi.pow_apply]; ring)
  rw [this]; ring

/-- The mean of the sum of squares. -/
private lemma chi_integral (b : ℕ) (v : ℝ≥0) : ∫ x, ∑ i, x i ^ 2 ∂(Measure.pi fun _ : Fin b => gaussianReal 0 v) = b * v := by
  have hm : ∀ i : Fin b, MemLp (fun x : Fin b → ℝ => x i ^ 2) 2 (Measure.pi fun _ : Fin b => gaussianReal 0 v) := fun i =>
    (memLp_gauss_sq v).comp_measurePreserving (measurePreserving_eval (fun _ : Fin b => gaussianReal 0 v) i)
  rw [integral_finsetSum _ fun i _ => (hm i).integrable (by norm_num)]
  have : ∀ i : Fin b, ∫ x, x i ^ 2 ∂(Measure.pi fun _ : Fin b => gaussianReal 0 v) = v := fun i => by
    have h := integral_map (μ := Measure.pi fun _ : Fin b => gaussianReal 0 v) (measurable_pi_apply i).aemeasurable
      (f := fun y : ℝ => y ^ 2) (by fun_prop)
    have h2 : (Measure.pi fun _ : Fin b => gaussianReal 0 v).map (fun x => x i) = gaussianReal 0 v :=
      (measurePreserving_eval (fun _ : Fin b => gaussianReal 0 v) i).map_eq
    rw [h2, gauss_sq_integral] at h
    exact h.symm
  simp [this]

/-- The centred sum of squares of `b` independent `N(0, v)` variables has the variance `2 b v²`. -/
private lemma chi_sq_lintegral (b : ℕ) (v : ℝ≥0) (A : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((A * (∑ i, x i ^ 2 - b * v)) ^ 2) ∂(Measure.pi fun _ : Fin b => gaussianReal 0 v)
      = ENNReal.ofReal (A ^ 2 * (2 * b * (v : ℝ) ^ 2)) := by
  set μ : Measure (Fin b → ℝ) := Measure.pi fun _ : Fin b => gaussianReal 0 v with hμ
  have hm : ∀ i : Fin b, MemLp (fun x : Fin b → ℝ => x i ^ 2) 2 μ := fun i =>
    (memLp_gauss_sq v).comp_measurePreserving (measurePreserving_eval (fun _ : Fin b => gaussianReal 0 v) i)
  have hS : MemLp (fun x : Fin b → ℝ => ∑ i, x i ^ 2) 2 μ := memLp_finsetSum _ fun i _ => hm i
  have hmean : ∫ x, ∑ i, x i ^ 2 ∂μ = b * v := chi_integral b v
  have hvar : Var[fun x : Fin b → ℝ => ∑ i, x i ^ 2; μ] = 2 * b * (v : ℝ) ^ 2 := by
    have h := variance_sum_pi (μ := fun _ : Fin b => gaussianReal 0 v) (X := fun _ x => x ^ 2) fun _ => memLp_gauss_sq v
    have e : (∑ i, fun x : Fin b → ℝ => x i ^ 2) = fun x : Fin b → ℝ => ∑ i, x i ^ 2 := by ext x; simp
    rw [e] at h
    rw [h]
    simp only [gauss_sq_variance, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hc : MemLp (fun x : Fin b → ℝ => A * (∑ i, x i ^ 2 - b * v)) 2 μ := (hS.sub (memLp_const _)).const_mul A
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrable_sq (ae_of_all _ fun y => sq_nonneg _)]
  congr 1
  rw [variance_eq_integral hS.aestronglyMeasurable.aemeasurable, hmean] at hvar
  simp_rw [mul_pow]
  rw [integral_const_mul, hvar]

/-- The mean of the sum of squares, as an integral in `ℝ≥0∞`. -/
private lemma chi_lintegral (b : ℕ) (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (∑ i, x i ^ 2) ∂(Measure.pi fun _ : Fin b => gaussianReal 0 v) = ENNReal.ofReal (b * v) := by
  have h1 : ∀ i : Fin b, ∫⁻ x, ENNReal.ofReal (x i ^ 2) ∂(Measure.pi fun _ : Fin b => gaussianReal 0 v) = v := fun i => by
    rw [(measurePreserving_eval (fun _ : Fin b => gaussianReal 0 v) i).lintegral_comp
      (f := fun y : ℝ => ENNReal.ofReal (y ^ 2)) (by fun_prop), gauss_sq_lintegral]
    simp
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  rw [lintegral_finsetSum _ fun i _ => by fun_prop]
  simp [h1, ENNReal.ofReal_mul]

/-- One column of a Gaussian matrix. -/
private lemma column_law (b d : ℕ) (v : ℝ≥0) (j : Fin d) :
    MeasurePreserving (fun (R : Fin b × Fin d → ℝ) i => R (i, j)) (Measure.pi fun _ => gaussianReal 0 v)
      (Measure.pi fun _ : Fin b => gaussianReal 0 v) := by
  refine ⟨by fun_prop, ?_⟩
  have h0 : iIndepFun (fun (p : Fin b × Fin d) (R : Fin b × Fin d → ℝ) => R p) (Measure.pi fun _ => gaussianReal 0 v) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => by fun_prop
  have h := h0.precomp (g := fun i : Fin b => (i, j)) fun i i' hi => by simpa using hi
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply (i, j)).aemeasurable] at h
  rw [h]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin b × Fin d => gaussianReal 0 v) (i, j)).map_eq

end Moments

/-! ### The mechanism -/

/-- The training loss of one client: a continuously differentiable function of the model `θ ∈ ℝ^d`. -/
abbrev FedLoss (d : ℕ) := {ℓ : EuclideanSpace ℝ (Fin d) → ℝ // ContDiff ℝ 1 ℓ}

/-- `K` local gradient steps with the learning rate `ηl`, from the model `θ`. -/
noncomputable def fedLocalRun {d : ℕ} (ηl : ℝ) (K : ℕ) (ℓ : FedLoss d) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (fun x => x - ηl • gradient ℓ.1 x)^[K] θ

/-- The clipped update of one client: the local displacement divided by the local learning rate, clipped to the norm `τ`. -/
noncomputable def fedUpdate {d : ℕ} (τ ηl : ℝ) (K : ℕ) (ℓ : FedLoss d) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  clip τ (ηl⁻¹ • (θ - fedLocalRun ηl K ℓ θ))

/-- The random draws of one round: the set of the selected clients, the `b × d` sketch matrix `R`, and the noise vector
`z c ∈ ℝ^b` of each client `c`. -/
abbrev SketchDraw (C b d : ℕ) := Finset (Fin C) × (Fin b × Fin d → ℝ) × (Fin C × Fin b → ℝ)

/-- The law of the draws of one round. The set of `N` clients is uniform (sampling without replacement). The entries of `R` are
independent `N(0, v)` variables. The noise coordinates are independent `N(0, σ²)` variables. The three parts are independent. -/
noncomputable def sketchDrawLaw (C N b d : ℕ) (v σ : ℝ≥0) : Measure (SketchDraw C b d) :=
  (uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C)))).prod
    ((Measure.pi fun _ => gaussianReal 0 v).prod (Measure.pi fun _ => gaussianReal 0 (σ ^ 2)))

/-- The sketch `R g`. -/
noncomputable def fedSketch {b d : ℕ} (R : Fin b × Fin d → ℝ) (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin b) :=
  WithLp.toLp 2 fun i => ∑ j, R (i, j) * g j

/-- The reconstruction `Rᵀ y`. -/
noncomputable def fedDesketch {b d : ℕ} (R : Fin b × Fin d → ℝ) (y : EuclideanSpace ℝ (Fin b)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => ∑ i, R (i, j) * y i

/-- **One round of Algorithm 2 with the gradient-descent server step.** Each selected client `c` sends `ηl (R g_c + z_c)`. The server
averages the `N` messages. The model moves by `- ηg Rᵀ (average)`, with the same matrix `R`. -/
noncomputable def fedRound {C b d : ℕ} (N K : ℕ) (τ ηl ηg : ℝ) (ℓ : Fin C → FedLoss d) (θ : EuclideanSpace ℝ (Fin d))
    (r : SketchDraw C b d) : EuclideanSpace ℝ (Fin d) :=
  θ - ηg • fedDesketch r.2.1 ((N : ℝ)⁻¹ • ∑ c ∈ r.1,
    ηl • (fedSketch r.2.1 (fedUpdate τ ηl K (ℓ c) θ) + WithLp.toLp 2 fun i => r.2.2 (c, i)))

/-- `T` rounds of a randomized step. The round `t` uses the draw `ω t`. -/
def runRounds {X Y : Type*} (step : X → Y → X) (θ₀ : X) : (T : ℕ) → (Fin T → Y) → X
  | 0, _ => θ₀
  | T + 1, ω => step (runRounds step θ₀ T fun t => ω t.castSucc) (ω (Fin.last T))

/-- **Algorithm 2 of the paper, the law of the final model `θ_T`**, for the client losses `ℓ`. `C` clients, `N` selected clients in
each round, the sketch size `b`, the model dimension `d`, `T` rounds, `K` local steps, the clipping radius `τ`, the learning rates `ηl`
and `ηg`, the entry variance `v` of the sketch matrices, the noise scale `σ`, the initial model `θ₀`. Only `θ_T` is released: the
sketch matrices, the selected sets and the noise stay hidden. -/
noncomputable def fedSGM {C d : ℕ} (N b T K : ℕ) (τ ηl ηg : ℝ) (v σ : ℝ≥0) (θ₀ : EuclideanSpace ℝ (Fin d))
    (ℓ : Fin C → FedLoss d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ).map (runRounds (fedRound N K τ ηl ηg ℓ) θ₀ T)

/-- Client-level adjacency with a fixed roster: the losses of at most one client differ. -/
def FedClientAdj {C d : ℕ} (ℓ ℓ' : Fin C → FedLoss d) : Prop := ∃ c, ∀ c', c' ≠ c → ℓ c' = ℓ' c'

/-! ### The draws of one round -/

section Draws

variable {C N b d : ℕ} {v σ : ℝ≥0}

private lemma isProb_uniform (h : N ≤ C) : IsProbabilityMeasure
    (uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C)))) := by
  refine isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  rw [Finset.coe_nonempty, Finset.powersetCard_nonempty]
  simpa using h

private lemma isProb_sketchDrawLaw (h : N ≤ C) : IsProbabilityMeasure (sketchDrawLaw C N b d v σ) := by
  have := isProb_uniform h
  unfold sketchDrawLaw
  infer_instance

/-- The number of sets of size `N` that contain `c`, times `C`. -/
private lemma card_mem_powersetCard' (c : Fin C) (hN : 1 ≤ N) :
    C * ((Finset.powersetCard N (Finset.univ : Finset (Fin C))).filter fun S => c ∈ S).card = C.choose N * N := by
  -- double counting over all clients, and symmetry
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, C = m + 1 := ⟨C - 1, by have := c.pos; omega⟩
  have h : ((Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (m + 1)))).filter fun S => c ∈ S).card
      = (Finset.powersetCard k (Finset.univ.erase c)).card := by
    refine Finset.card_nbij' (fun S => S.erase c) (fun S => insert c S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hS
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), by rw [Finset.card_erase_of_mem hS.2]; omega⟩
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      have : c ∉ S := fun h => by simpa using hS.1 h
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem this, hS.2]⟩, Finset.mem_insert_self _ _⟩
    · intro S hS
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS
      exact Finset.insert_erase hS.2
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      exact Finset.erase_insert fun h => by simpa using hS.1 h
  rw [h, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]
  exact Nat.add_one_mul_choose_eq m k

/-- A fixed client is selected with the probability `N / C`. -/
private lemma uniform_mem (c : Fin C) (hN : 1 ≤ N) (h : N ≤ C) :
    (uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C)))) {S | c ∈ S}
      = ENNReal.ofReal (N / C) := by
  classical
  have hs : {S : Finset (Fin C) | c ∈ S} = ↑(Finset.univ.filter fun S : Finset (Fin C) => c ∈ S) := by ext; simp
  have hC : 0 < C := c.pos
  have hch : 0 < C.choose N := Nat.choose_pos h
  rw [hs, uniformOn_apply_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have e : Finset.powersetCard N (Finset.univ : Finset (Fin C)) ∩ Finset.univ.filter (fun S => c ∈ S)
      = (Finset.powersetCard N (Finset.univ : Finset (Fin C))).filter fun S => c ∈ S := by
    ext S; simp
  rw [e]
  have h1 := card_mem_powersetCard' c hN
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.div_eq_div_iff (by positivity) (by simp) (by positivity) (by simp)]
  exact_mod_cast h1

/-- The selected set has `N` elements. -/
private lemma uniform_card (h : N ≤ C) :
    ∀ᵐ S ∂(uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C)))), S.card = N := by
  have := isProb_uniform h
  have h1 : (uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C))))
      (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C))) = 1 := by
    refine uniformOn_self (Finset.finite_toSet _) ?_
    rw [Finset.coe_nonempty, Finset.powersetCard_nonempty]
    simpa using h
  filter_upwards [(mem_ae_iff_prob_eq_one (Finset.measurableSet _)).2 h1] with S hS
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
  exact hS.2

end Draws

/-! ### Measurability -/

section Measurability

variable {C b d : ℕ}

private lemma continuous_gradient_fedLoss (ℓ : FedLoss d) : Continuous (gradient ℓ.1) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp (ℓ.2.continuous_fderiv one_ne_zero)

private lemma continuous_fedUpdate {τ : ℝ} (hτ : 0 ≤ τ) (ηl : ℝ) (K : ℕ) (ℓ : FedLoss d) : Continuous (fedUpdate τ ηl K ℓ) := by
  have h1 : Continuous (fedLocalRun ηl K ℓ) :=
    (continuous_id.sub ((continuous_gradient_fedLoss ℓ).const_smul ηl)).iterate K
  have h2 : Continuous fun θ => ηl⁻¹ • (θ - fedLocalRun ηl K ℓ θ) := by fun_prop
  exact (lipschitzWith_clip hτ).continuous.comp h2

private lemma continuous_fedSketch : Continuous fun p : (Fin b × Fin d → ℝ) × EuclideanSpace ℝ (Fin d) => fedSketch p.1 p.2 := by
  unfold fedSketch
  fun_prop

private lemma continuous_fedDesketch :
    Continuous fun p : (Fin b × Fin d → ℝ) × EuclideanSpace ℝ (Fin b) => fedDesketch p.1 p.2 := by
  unfold fedDesketch
  fun_prop

/-- A sum over the selected clients is measurable. -/
private lemma measurable_selected_sum {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {S : X → Finset (Fin C)} (hS : Measurable S) {f : Fin C → X → E} (hf : ∀ c, Measurable (f c)) :
    Measurable fun x => ∑ c ∈ S x, f c x := by
  have e : (fun x => ∑ c ∈ S x, f c x) = fun x => ∑ c, if c ∈ S x then f c x else 0 := by
    funext x
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e]
  refine Finset.measurable_sum _ fun c _ => ?_
  exact Measurable.ite (measurableSet_setOfPred.2 ((measurable_finset_mem c).comp hS)) (hf c) measurable_const

/-- The message of one client is measurable in the model and the draws. -/
private lemma measurable_fedMessage {τ : ℝ} (hτ : 0 ≤ τ) (K : ℕ) (ηl : ℝ) (ℓ : FedLoss d) (c : Fin C) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × SketchDraw C b d =>
      ηl • (fedSketch p.2.2.1 (fedUpdate τ ηl K ℓ p.1) + WithLp.toLp 2 fun i => p.2.2.2 (c, i)) := by
  have h0 : Measurable fun p : EuclideanSpace ℝ (Fin d) × SketchDraw C b d => (p.2.2.1, fedUpdate τ ηl K ℓ p.1) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((continuous_fedUpdate hτ ηl K ℓ).measurable.comp measurable_fst)
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × SketchDraw C b d => fedSketch p.2.2.1 (fedUpdate τ ηl K ℓ p.1) :=
    continuous_fedSketch.measurable.comp h0
  have h2 : Measurable fun z : Fin C × Fin b → ℝ => (WithLp.toLp 2 fun i => z (c, i) : EuclideanSpace ℝ (Fin b)) := by fun_prop
  have h3 : Measurable fun p : EuclideanSpace ℝ (Fin d) × SketchDraw C b d => p.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact (h1.add (h2.comp h3)).const_smul ηl

/-- A step `θ - ηg Rᵀ (s/N)` is measurable if the sum `s` of the messages is measurable. -/
private lemma measurable_fedStep (N : ℕ) (ηg : ℝ) {s : EuclideanSpace ℝ (Fin d) × SketchDraw C b d → EuclideanSpace ℝ (Fin b)}
    (hs : Measurable s) : Measurable fun p : EuclideanSpace ℝ (Fin d) × SketchDraw C b d =>
      p.1 - ηg • fedDesketch p.2.2.1 ((N : ℝ)⁻¹ • s p) := by
  have hs' : Measurable fun p => (N : ℝ)⁻¹ • s p := (measurable_const_smul ((N : ℝ)⁻¹)).comp hs
  have h0 : Measurable fun p : EuclideanSpace ℝ (Fin d) × SketchDraw C b d => (p.2.2.1, (N : ℝ)⁻¹ • s p) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk hs'
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × SketchDraw C b d => fedDesketch p.2.2.1 ((N : ℝ)⁻¹ • s p) :=
    continuous_fedDesketch.measurable.comp h0
  exact measurable_fst.sub (h1.const_smul ηg)

private lemma measurable_fedRound {τ : ℝ} (hτ : 0 ≤ τ) (N K : ℕ) (ηl ηg : ℝ) (ℓ : Fin C → FedLoss d) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × SketchDraw C b d => fedRound N K τ ηl ηg ℓ p.1 p.2 :=
  measurable_fedStep N ηg (measurable_selected_sum (measurable_fst.comp measurable_snd) fun c =>
    measurable_fedMessage hτ K ηl (ℓ c) c)

private lemma measurable_runRounds {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {step : X → Y → X}
    (h : Measurable fun p : X × Y => step p.1 p.2) (θ₀ : X) : ∀ T, Measurable (runRounds step θ₀ T)
  | 0 => measurable_const
  | T + 1 => h.comp (((measurable_runRounds h θ₀ T).comp (by fun_prop)).prodMk (measurable_pi_apply (Fin.last T)))

end Measurability

/-! ### Linear losses -/

section Linear

variable {C b d : ℕ}

/-- The linear loss `θ ↦ a θ_j`. For `a = 0` it is the constant loss `0`. -/
noncomputable def coordLoss (a : ℝ) (j : Fin d) : FedLoss d := ⟨fun θ => a * θ j, by fun_prop⟩

private lemma gradient_coordLoss (a : ℝ) (j : Fin d) (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (coordLoss a j).1 θ = a • EuclideanSpace.single j 1 := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : (coordLoss a j).1 = fun θ => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (a • EuclideanSpace.single j 1)) θ := by
    funext θ
    simp [coordLoss, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

private lemma fedLocalRun_coordLoss (ηl : ℝ) (K : ℕ) (a : ℝ) (j : Fin d) (θ : EuclideanSpace ℝ (Fin d)) :
    fedLocalRun ηl K (coordLoss a j) θ = θ - (K * (ηl * a)) • EuclideanSpace.single j 1 := by
  unfold fedLocalRun
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply', ih, gradient_coordLoss]
    push_cast
    module

/-- **The clipped update of a linear loss.** `K` local steps on `θ ↦ a θ_j` give the update `(K a) e_j`; the clipping has no effect for
`|K a| ≤ τ`. -/
private lemma fedUpdate_coordLoss {τ ηl a : ℝ} {K : ℕ} (hη : ηl ≠ 0) (ha : |K * a| ≤ τ) (j : Fin d) (θ : EuclideanSpace ℝ (Fin d)) :
    fedUpdate τ ηl K (coordLoss a j) θ = EuclideanSpace.single j (K * a) := by
  have e : ηl⁻¹ • (θ - fedLocalRun ηl K (coordLoss a j) θ) = EuclideanSpace.single j (K * a) := by
    rw [fedLocalRun_coordLoss, sub_sub_cancel, smul_smul]
    rw [show ηl⁻¹ * (K * (ηl * a)) = K * a by field_simp]
    ext i
    simp
  rw [fedUpdate, e, clip_of_norm_le]
  simpa using ha

/-- The data of the counterexample: the client `c₀` has the linear loss `(a / K) θ_j`, and each other client has a constant loss. -/
noncomputable def tiltedClients (C K : ℕ) {d : ℕ} (a : ℝ) (c₀ : Fin C) (j : Fin d) : Fin C → FedLoss d := fun c =>
  if c = c₀ then coordLoss (a / K) j else coordLoss 0 j

/-- The neighbouring data: each client has a constant loss. -/
noncomputable def constantClients (C : ℕ) {d : ℕ} (j : Fin d) : Fin C → FedLoss d := fun _ => coordLoss 0 j

theorem fedClientAdj_tilted (C K : ℕ) {d : ℕ} (a : ℝ) (c₀ : Fin C) (j : Fin d) :
    FedClientAdj (constantClients C j) (tiltedClients C K a c₀ j) :=
  ⟨c₀, fun c hc => by simp [tiltedClients, constantClients, hc]⟩

private lemma tiltedClients_zero (C K : ℕ) {d : ℕ} (c₀ : Fin C) (j : Fin d) : tiltedClients C K 0 c₀ j = constantClients C j := by
  funext c
  simp [tiltedClients, constantClients]

/-- The test statistic of one round: the signal `a ‖R e_j‖²` if the client `c₀` is selected, plus the noise
`∑_{c selected} ⟨R e_j, z_c⟩`. -/
private noncomputable def roundStat (a : ℝ) (c₀ : Fin C) (j : Fin d) (r : SketchDraw C b d) : ℝ :=
  (if c₀ ∈ r.1 then a else 0) * ∑ i, r.2.1 (i, j) ^ 2 + ∑ p : Fin C × Fin b, (if p.1 ∈ r.1 then r.2.1 (p.2, j) else 0) * r.2.2 p

private lemma fedSketch_single (R : Fin b × Fin d → ℝ) (j : Fin d) (x : ℝ) (i : Fin b) :
    fedSketch R (EuclideanSpace.single j x) i = R (i, j) * x := by
  simp [fedSketch]

/-- **The tested coordinate of one round.** -/
private lemma fedRound_coord {N K : ℕ} (hK : K ≠ 0) {τ ηl a : ℝ} (ηg : ℝ) (hη : ηl ≠ 0) (ha : |a| ≤ τ) (c₀ : Fin C) (j : Fin d)
    (θ : EuclideanSpace ℝ (Fin d)) (r : SketchDraw C b d) :
    fedRound N K τ ηl ηg (tiltedClients C K a c₀ j) θ r j = θ j - ηg * ηl / N * roundStat a c₀ j r := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hu : ∀ c, fedUpdate τ ηl K (tiltedClients C K a c₀ j c) θ = EuclideanSpace.single j (if c = c₀ then a else 0) := fun c => by
    unfold tiltedClients
    split_ifs with h
    · rw [fedUpdate_coordLoss hη (by rwa [mul_div_cancel₀ _ hK']), mul_div_cancel₀ _ hK']
    · rw [fedUpdate_coordLoss hη (by simpa using (abs_nonneg a).trans ha)]
      simp
  have hin : ∀ i : Fin b, ∑ c ∈ r.1, r.2.1 (i, j) * (r.2.1 (i, j) * (if c = c₀ then a else 0) + r.2.2 (c, i))
      = (if c₀ ∈ r.1 then a else 0) * r.2.1 (i, j) ^ 2 + ∑ c, (if c ∈ r.1 then r.2.1 (i, j) else 0) * r.2.2 (c, i) := fun i => by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter]
    congr 1
    split_ifs <;> ring
  have hsum : ∑ i, r.2.1 (i, j) * ∑ c ∈ r.1, (r.2.1 (i, j) * (if c = c₀ then a else 0) + r.2.2 (c, i)) = roundStat a c₀ j r := by
    have hin' : ∀ i : Fin b, r.2.1 (i, j) * ∑ c ∈ r.1, (r.2.1 (i, j) * (if c = c₀ then a else 0) + r.2.2 (c, i)) = _ := fun i =>
      (Finset.mul_sum _ _ _).trans (hin i)
    rw [Finset.sum_congr rfl fun i _ => hin' i, Finset.sum_add_distrib, roundStat, Finset.mul_sum, Fintype.sum_prod_type_right]
  rw [← hsum]
  simp only [fedRound, hu, PiLp.sub_apply, PiLp.smul_apply, fedDesketch, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply,
    fedSketch_single, smul_eq_mul]
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The tested coordinate of the final model.** -/
private lemma runRounds_coord {N K : ℕ} (hK : K ≠ 0) {τ ηl a : ℝ} (ηg : ℝ) (hη : ηl ≠ 0) (ha : |a| ≤ τ) (c₀ : Fin C) (j : Fin d)
    (θ₀ : EuclideanSpace ℝ (Fin d)) : ∀ (T : ℕ) (ω : Fin T → SketchDraw C b d),
    runRounds (fedRound N K τ ηl ηg (tiltedClients C K a c₀ j)) θ₀ T ω j
      = θ₀ j - ηg * ηl / N * ∑ t, roundStat a c₀ j (ω t)
  | 0, _ => by simp [runRounds]
  | T + 1, ω => by
    rw [runRounds, fedRound_coord hK ηg hη ha, runRounds_coord hK ηg hη ha c₀ j θ₀ T, Fin.sum_univ_castSucc]
    ring

end Linear

/-! ### The moments of the statistic of one round -/

section RoundMoments

variable {C N b d : ℕ} {v σ : ℝ≥0}

/-- The statistic of one round minus its conditional mean. -/
private noncomputable def roundDev (a : ℝ) (v : ℝ≥0) (c₀ : Fin C) (j : Fin d) (r : SketchDraw C b d) : ℝ :=
  roundStat a c₀ j r - (if c₀ ∈ r.1 then a else 0) * (b * v)

private lemma measurable_roundStat (a : ℝ) (c₀ : Fin C) (j : Fin d) :
    Measurable (roundStat a c₀ j : SketchDraw C b d → ℝ) := by
  have hm : ∀ c : Fin C, MeasurableSet {r : SketchDraw C b d | c ∈ r.1} := fun c =>
    measurableSet_setOfPred.2 ((measurable_finset_mem c).comp measurable_fst)
  unfold roundStat
  refine Measurable.add (Measurable.mul (Measurable.ite (hm c₀) measurable_const measurable_const) (by fun_prop)) ?_
  refine Finset.measurable_sum _ fun p _ => Measurable.mul (Measurable.ite (hm p.1) (by fun_prop) measurable_const) (by fun_prop)

private lemma measurable_roundDev (a : ℝ) (v : ℝ≥0) (c₀ : Fin C) (j : Fin d) :
    Measurable (roundDev a v c₀ j : SketchDraw C b d → ℝ) := by
  have hm : MeasurableSet {r : SketchDraw C b d | c₀ ∈ r.1} :=
    measurableSet_setOfPred.2 ((measurable_finset_mem c₀).comp measurable_fst)
  exact (measurable_roundStat a c₀ j).sub ((Measurable.ite hm measurable_const measurable_const).mul_const _)

private lemma sum_noise_sq (S : Finset (Fin C)) (R : Fin b × Fin d → ℝ) (j : Fin d) :
    ∑ p : Fin C × Fin b, (if p.1 ∈ S then R (p.2, j) else 0) ^ 2 = S.card * ∑ i, R (i, j) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have : ∀ c : Fin C, ∑ i : Fin b, (if c ∈ S then R (i, j) else 0) ^ 2 = if c ∈ S then ∑ i, R (i, j) ^ 2 else 0 := fun c => by
    split_ifs <;> simp
  simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **The second moment of the deviation in one round**: `q a² (2 b v²) + σ² N b v` with `q = N / C`. -/
private lemma roundDev_sq_lintegral (hN : 1 ≤ N) (hNC : N ≤ C) (a : ℝ) (c₀ : Fin C) (j : Fin d) :
    ∫⁻ r, ENNReal.ofReal (roundDev a v c₀ j r ^ 2) ∂(sketchDrawLaw C N b d v σ)
      = ENNReal.ofReal (N / C * (a ^ 2 * (2 * b * (v : ℝ) ^ 2)) + (σ : ℝ) ^ 2 * (N * (b * v))) := by
  have := isProb_uniform hNC
  have hmeas : Measurable fun r : SketchDraw C b d => ENNReal.ofReal (roundDev a v c₀ j r ^ 2) :=
    ((measurable_roundDev a v c₀ j).pow_const 2).ennreal_ofReal
  unfold sketchDrawLaw
  rw [lintegral_prod _ hmeas.aemeasurable]
  -- the integral over the matrix and the noise, for a fixed selected set
  have hin : ∀ S : Finset (Fin C), ∫⁻ y, ENNReal.ofReal (roundDev a v c₀ j (S, y) ^ 2)
      ∂((Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 v).prod (Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2)))
      = (if c₀ ∈ S then ENNReal.ofReal (a ^ 2 * (2 * b * (v : ℝ) ^ 2)) else 0)
        + ENNReal.ofReal ((σ : ℝ) ^ 2 * S.card) * ENNReal.ofReal (b * v) := fun S => by
    have hS : Measurable fun y : (Fin b × Fin d → ℝ) × (Fin C × Fin b → ℝ) => ENNReal.ofReal (roundDev a v c₀ j (S, y) ^ 2) :=
      hmeas.comp measurable_prodMk_left
    rw [lintegral_prod _ hS.aemeasurable]
    have h1 : ∀ R : Fin b × Fin d → ℝ, ∫⁻ z, ENNReal.ofReal (roundDev a v c₀ j (S, R, z) ^ 2)
        ∂(Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2))
        = ENNReal.ofReal (((if c₀ ∈ S then a else 0) * (∑ i, R (i, j) ^ 2 - b * v)) ^ 2)
          + ENNReal.ofReal ((σ : ℝ) ^ 2 * S.card) * ENNReal.ofReal (∑ i, R (i, j) ^ 2) := fun R => by
      have h := gaussArray_sq_lintegral (σ ^ 2) ((if c₀ ∈ S then a else 0) * (∑ i, R (i, j) ^ 2 - b * v))
        (fun p : Fin C × Fin b => if p.1 ∈ S then R (p.2, j) else 0)
      rw [sum_noise_sq] at h
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
      have e : ∀ z, roundDev a v c₀ j (S, R, z) = (if c₀ ∈ S then a else 0) * (∑ i, R (i, j) ^ 2 - b * v)
          + ∑ p : Fin C × Fin b, (if p.1 ∈ S then R (p.2, j) else 0) * z p := fun z => by
        simp only [roundDev, roundStat]
        ring
      simp_rw [e]
      rw [h]
      congr 2
      push_cast
      ring
    simp_rw [h1]
    have hcol := column_law b d v j
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    rw [hcol.lintegral_comp (f := fun x : Fin b → ℝ => ENNReal.ofReal (∑ i, x i ^ 2)) (by fun_prop), chi_lintegral,
      hcol.lintegral_comp (f := fun x : Fin b → ℝ => ENNReal.ofReal (((if c₀ ∈ S then a else 0) * (∑ i, x i ^ 2 - b * v)) ^ 2))
        (by fun_prop), chi_sq_lintegral]
    congr 1
    split_ifs <;> simp
  simp_rw [hin]
  -- the integral over the selected set
  have hc : ∀ᵐ S ∂(uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C)))),
      (if c₀ ∈ S then ENNReal.ofReal (a ^ 2 * (2 * b * (v : ℝ) ^ 2)) else 0)
        + ENNReal.ofReal ((σ : ℝ) ^ 2 * S.card) * ENNReal.ofReal (b * v)
      = {S | c₀ ∈ S}.indicator (fun _ => ENNReal.ofReal (a ^ 2 * (2 * b * (v : ℝ) ^ 2))) S
        + ENNReal.ofReal ((σ : ℝ) ^ 2 * N) * ENNReal.ofReal (b * v) := by
    filter_upwards [uniform_card hNC] with S hS
    rw [hS]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [lintegral_congr_ae hc, lintegral_add_right _ measurable_const, lintegral_indicator_const (measurableSet_mem_finset c₀),
    uniform_mem c₀ hN hNC, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma memLp_roundDev (hN : 1 ≤ N) (hNC : N ≤ C) (a : ℝ) (c₀ : Fin C) (j : Fin d) :
    MemLp (roundDev a v c₀ j) 2 (sketchDrawLaw C N b d v σ) := by
  have hm := measurable_roundDev (b := b) a v c₀ j
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun r => sq_nonneg _), roundDev_sq_lintegral hN hNC]
  exact ENNReal.ofReal_lt_top

private lemma roundDev_sq_integral (hN : 1 ≤ N) (hNC : N ≤ C) (a : ℝ) (c₀ : Fin C) (j : Fin d) :
    ∫ r, roundDev a v c₀ j r ^ 2 ∂(sketchDrawLaw C N b d v σ)
      = N / C * (a ^ 2 * (2 * b * (v : ℝ) ^ 2)) + (σ : ℝ) ^ 2 * (N * (b * v)) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => sq_nonneg _)
    ((measurable_roundDev a v c₀ j).pow_const 2).aestronglyMeasurable, roundDev_sq_lintegral hN hNC,
    ENNReal.toReal_ofReal (by positivity)]

/-- The deviation has the mean zero. -/
private lemma roundDev_integral (hN : 1 ≤ N) (hNC : N ≤ C) (a : ℝ) (c₀ : Fin C) (j : Fin d) :
    ∫ r, roundDev a v c₀ j r ∂(sketchDrawLaw C N b d v σ) = 0 := by
  have := isProb_uniform hNC
  have := isProb_sketchDrawLaw (b := b) (d := d) (v := v) (σ := σ) hNC
  have h0 := (memLp_roundDev (b := b) (v := v) (σ := σ) hN hNC 0 c₀ j).integrable one_le_two
  have h1 := (memLp_roundDev (b := b) (v := v) (σ := σ) hN hNC a c₀ j).integrable one_le_two
  -- the noise part is odd in the noise
  have hodd : ∫ r, roundDev 0 v c₀ j r ∂(sketchDrawLaw C N b d v σ) = 0 := by
    have hneg : MeasurePreserving (fun z : Fin C × Fin b → ℝ => fun p => -z p) (Measure.pi fun _ => gaussianReal 0 (σ ^ 2))
        (Measure.pi fun _ => gaussianReal 0 (σ ^ 2)) :=
      measurePreserving_pi _ _ fun _ => ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    have hmp : MeasurePreserving (Prod.map id (Prod.map id fun z : Fin C × Fin b → ℝ => fun p => -z p))
        (sketchDrawLaw C N b d v σ) (sketchDrawLaw C N b d v σ) :=
      (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod hneg)
    have h2 : ∫ r, roundDev 0 v c₀ j r ∂(sketchDrawLaw C N b d v σ)
        = ∫ r, roundDev 0 v c₀ j (Prod.map id (Prod.map id fun z : Fin C × Fin b → ℝ => fun p => -z p) r)
          ∂(sketchDrawLaw C N b d v σ) := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable (measurable_roundDev 0 v c₀ j).aestronglyMeasurable
    have h3 : ∀ r : SketchDraw C b d, roundDev 0 v c₀ j (Prod.map id (Prod.map id fun z : Fin C × Fin b → ℝ => fun p => -z p) r)
        = -roundDev 0 v c₀ j r := fun r => by
      simp [roundDev, roundStat]
    simp_rw [h3, integral_neg] at h2
    linarith
  -- the signal part is a product of independent factors
  have hsig : ∫ r, (roundDev a v c₀ j r - roundDev 0 v c₀ j r) ∂(sketchDrawLaw C N b d v σ) = 0 := by
    have e : ∀ r : SketchDraw C b d, roundDev a v c₀ j r - roundDev 0 v c₀ j r
        = (if c₀ ∈ r.1 then a else 0) * (∑ i, r.2.1 (i, j) ^ 2 - b * v) := fun r => by
      simp only [roundDev, roundStat, ite_self]
      ring
    simp_rw [e]
    unfold sketchDrawLaw
    rw [integral_prod_mul (fun S : Finset (Fin C) => if c₀ ∈ S then a else 0)
      (fun y : (Fin b × Fin d → ℝ) × (Fin C × Fin b → ℝ) => ∑ i, y.1 (i, j) ^ 2 - b * v)]
    have h4 : ∫ y : (Fin b × Fin d → ℝ) × (Fin C × Fin b → ℝ), (∑ i, y.1 (i, j) ^ 2 - b * v)
        ∂((Measure.pi fun _ => gaussianReal 0 v).prod (Measure.pi fun _ => gaussianReal 0 (σ ^ 2))) = 0 := by
      have hmp := (column_law b d v j).comp (measurePreserving_fst (μ := Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 v)
        (ν := Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2)))
      have h5 := integral_map (μ := (Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 v).prod
        (Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2))) hmp.measurable.aemeasurable
        (f := fun x : Fin b → ℝ => ∑ i, x i ^ 2 - b * v) (Measurable.aestronglyMeasurable (by fun_prop))
      rw [hmp.map_eq] at h5
      refine h5.symm.trans ?_
      have hi : Integrable (fun x : Fin b → ℝ => ∑ i, x i ^ 2) (Measure.pi fun _ : Fin b => gaussianReal 0 v) :=
        integrable_finsetSum _ fun i _ => ((memLp_gauss_sq v).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin b => gaussianReal 0 v) i)).integrable one_le_two
      rw [integral_sub hi (integrable_const _), chi_integral]
      simp
    rw [h4, mul_zero]
  rw [integral_sub h1 h0, hodd, sub_zero] at hsig
  exact hsig

/-- The probability that a fixed client is not selected in one round. -/
private lemma sketchDraw_notMem (hN : 1 ≤ N) (hNC : N ≤ C) (c₀ : Fin C) :
    sketchDrawLaw C N b d v σ {r | c₀ ∉ r.1} = ENNReal.ofReal (1 - N / C) := by
  have := isProb_uniform hNC
  have e : {r : SketchDraw C b d | c₀ ∉ r.1} = {S : Finset (Fin C) | c₀ ∈ S}ᶜ ×ˢ Set.univ := by ext; simp
  rw [e, sketchDrawLaw, Measure.prod_prod, measure_univ, mul_one, prob_compl_eq_one_sub (measurableSet_mem_finset c₀),
    uniform_mem c₀ hN hNC, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

end RoundMoments

/-! ### From one event to a privacy failure -/

section Events

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One event bounds the hockey-stick divergence from below. -/
private lemma ofReal_event_le_hockeyStick {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] (ε : ℝ) {S : Set Ω}
    (hS : MeasurableSet S) : ENNReal.ofReal (P.real S - Real.exp ε * Q.real S) ≤ hockeyStick ε P Q := by
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (S : Set Ω) (_ : MeasurableSet S) => P S - ENNReal.ofReal (Real.exp ε) * Q S) S hS)
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (Real.exp_pos ε).le, ofReal_measureReal, ofReal_measureReal]

/-- A gap larger than `δ` for one event excludes `(ε, δ)`-indistinguishability. -/
private lemma not_indist_of_event {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] {ε δ : ℝ} (hδ : 0 ≤ δ) {S : Set Ω}
    (hS : MeasurableSet S) (h : δ < P.real S - Real.exp ε * Q.real S) :
    ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) Q P := fun hI => by
  have h1 := (ofReal_event_le_hockeyStick (P := P) (Q := Q) ε hS).trans (hockeyStick_le_iff.2 hI)
  exact absurd ((ENNReal.ofReal_le_ofReal_iff hδ).1 h1) (not_le.2 h)

/-- Chebyshev's bound from a second moment. -/
private lemma chebyshev_of_sq {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (h : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal B) : P.real {ω | c ≤ |X ω|} ≤ B / c ^ 2 := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := P) (f := fun ω => ENNReal.ofReal (X ω ^ 2)) (hX.pow_const 2).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal (c ^ 2))
  have e : {ω | ENNReal.ofReal (c ^ 2) ≤ ENNReal.ofReal (X ω ^ 2)} = {ω | c ≤ |X ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), sq_le_sq, abs_of_pos hc]
  rw [e] at h1
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (Or.inl (by simp; positivity)) (Or.inl (by simp)),
    mul_comm]
  exact h1.trans h

end Events

/-! ### Theorem A: the scalar laws -/

section Scalar

/-- The two arrays `X, Z ∈ ℝ^b` of independent standard normal variables. -/
noncomputable def sketchPairLaw (b : ℕ) : Measure ((Fin b → ℝ) × (Fin b → ℝ)) :=
  (Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)

instance (b : ℕ) : IsProbabilityMeasure (sketchPairLaw b) := by unfold sketchPairLaw; infer_instance

/-- The signal term `U = (1/b) ∑ X_i²`. -/
noncomputable def sketchU (b : ℕ) (p : (Fin b → ℝ) × (Fin b → ℝ)) : ℝ := 1 / b * ∑ i, p.1 i ^ 2

/-- The noise term `V = (s/√b) ∑ X_i Z_i`. -/
noncomputable def sketchV (b : ℕ) (s : ℝ) (p : (Fin b → ℝ) × (Fin b → ℝ)) : ℝ := s / √b * ∑ i, p.1 i * p.2 i

private lemma measurable_sketchU (b : ℕ) : Measurable (sketchU b) := by unfold sketchU; fun_prop

private lemma measurable_sketchV (b : ℕ) (s : ℝ) : Measurable (sketchV b s) := by unfold sketchV; fun_prop

/-- The second moment of `a (U - 1) + V` is `a² (2/b) + s²`. -/
private lemma sketchUV_sq {b : ℕ} (hb : 1 ≤ b) (s a : ℝ) :
    ∫⁻ p, ENNReal.ofReal ((a * (sketchU b p - 1) + sketchV b s p) ^ 2) ∂(sketchPairLaw b)
      = ENNReal.ofReal (a ^ 2 * (2 / b) + s ^ 2) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hm : Measurable fun p : (Fin b → ℝ) × (Fin b → ℝ) => ENNReal.ofReal ((a * (sketchU b p - 1) + sketchV b s p) ^ 2) := by
    have := measurable_sketchU b
    have := measurable_sketchV b s
    fun_prop
  unfold sketchPairLaw
  rw [lintegral_prod _ hm.aemeasurable]
  have h1 : ∀ x : Fin b → ℝ, ∫⁻ z, ENNReal.ofReal ((a * (sketchU b (x, z) - 1) + sketchV b s (x, z)) ^ 2)
      ∂(Measure.pi fun _ => gaussianReal 0 1)
      = ENNReal.ofReal ((a / b * (∑ i, x i ^ 2 - b * (1 : ℝ≥0))) ^ 2)
        + ENNReal.ofReal (s ^ 2 / b) * ENNReal.ofReal (∑ i, x i ^ 2) := fun x => by
    have h := gaussArray_sq_lintegral 1 (a / b * (∑ i, x i ^ 2 - b * (1 : ℝ≥0))) (fun i => s / √b * x i)
    have e : ∀ z : Fin b → ℝ, a * (sketchU b (x, z) - 1) + sketchV b s (x, z)
        = a / b * (∑ i, x i ^ 2 - b * (1 : ℝ≥0)) + ∑ i, s / √b * x i * z i := fun z => by
      simp only [sketchU, sketchV, NNReal.coe_one, Finset.mul_sum, mul_assoc]
      congr 1
      rw [← Finset.mul_sum]
      field_simp
    simp_rw [e]
    rw [h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    congr 2
    simp only [mul_pow, div_pow, Real.sq_sqrt hb0.le, ← Finset.mul_sum, NNReal.coe_one, one_mul]
  simp_rw [h1]
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), chi_lintegral, chi_sq_lintegral,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [NNReal.coe_one]
  field_simp

/-- **Theorem A, one event.** Let `P` be the law of `U + V` and `Q` the law of `V`, with `b ≥ 1`. For the event `y > 1/2` and every
real `ε`, `P(y > 1/2) - e^ε Q(y > 1/2) ≥ 1 - 8/b - 4 (1 + e^ε) s²`. -/
theorem sketchScalar_event {b : ℕ} (hb : 1 ≤ b) (s ε : ℝ) :
    1 - 8 / b - 4 * (1 + Real.exp ε) * s ^ 2
      ≤ ((sketchPairLaw b).map fun p => sketchU b p + sketchV b s p).real {y | 1 / 2 < y}
        - Real.exp ε * ((sketchPairLaw b).map (sketchV b s)).real {y | 1 / 2 < y} := by
  have hU := measurable_sketchU b
  have hV := measurable_sketchV b s
  have hS : MeasurableSet {y : ℝ | 1 / 2 < y} := measurableSet_Ioi
  rw [map_measureReal_apply (by fun_prop) hS, map_measureReal_apply hV hS]
  -- the changed input
  have h1 := chebyshev_of_sq (P := sketchPairLaw b) (X := fun p => sketchU b p - 1 + sketchV b s p) (by fun_prop)
    (B := 2 / b + s ^ 2) (c := 1 / 2) (by positivity) (by norm_num) (by
      have := sketchUV_sq hb s 1
      simp only [one_mul, one_pow] at this
      exact this.le)
  have h2 : 1 - (sketchPairLaw b).real {p | 1 / 2 ≤ |sketchU b p - 1 + sketchV b s p|}
      ≤ (sketchPairLaw b).real ((fun p => sketchU b p + sketchV b s p) ⁻¹' {y | 1 / 2 < y}) := by
    rw [← probReal_compl_eq_one_sub (measurableSet_le measurable_const (by fun_prop))]
    refine measureReal_mono fun p hp => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_preimage] at hp ⊢
    linarith [(abs_lt.1 hp).1]
  -- the other input
  have h3 := chebyshev_of_sq (P := sketchPairLaw b) (X := sketchV b s) hV
    (B := s ^ 2) (c := 1 / 2) (by positivity) (by norm_num) (by
      have := sketchUV_sq hb s 0
      simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this.le)
  have h4 : (sketchPairLaw b).real (sketchV b s ⁻¹' {y | 1 / 2 < y}) ≤ (sketchPairLaw b).real {p | 1 / 2 ≤ |sketchV b s p|} := by
    refine measureReal_mono fun p hp => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hp ⊢
    exact hp.le.trans (le_abs_self _)
  have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) (Real.exp_pos ε).le
  have e1 : (2 / b + s ^ 2) / (1 / 2) ^ 2 = 8 / b + 4 * s ^ 2 := by ring
  have e2 : s ^ 2 / (1 / 2) ^ 2 = 4 * s ^ 2 := by ring
  rw [e1] at h1
  rw [e2] at h5
  linarith

/-- **Theorem A.** `U = (1/b) ∑ X_i²` and `V = (s/√b) ∑ X_i Z_i` for `2 b` independent standard normal variables `X_i, Z_i`. The
hockey-stick divergence of the law of `U + V` from the law of `V` is at least `1 - 8/b - 4 (1 + e^ε) s²`. -/
theorem sketchScalar_hockeyStick {b : ℕ} (hb : 1 ≤ b) (s ε : ℝ) :
    ENNReal.ofReal (1 - 8 / b - 4 * (1 + Real.exp ε) * s ^ 2)
      ≤ hockeyStick ε ((sketchPairLaw b).map fun p => sketchU b p + sketchV b s p) ((sketchPairLaw b).map (sketchV b s)) := by
  have hU := measurable_sketchU b
  have hV := measurable_sketchV b s
  have : IsProbabilityMeasure ((sketchPairLaw b).map fun p => sketchU b p + sketchV b s p) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure ((sketchPairLaw b).map (sketchV b s)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  exact (ENNReal.ofReal_le_ofReal (sketchScalar_event hb s ε)).trans (ofReal_event_le_hockeyStick ε measurableSet_Ioi)

/-- The numbers of the special case: `b ≥ 100`, `x ≤ 1/100`, `ε ≤ 1`. -/
private lemma three_quarters_lt {b : ℕ} (hb : 100 ≤ b) {x ε : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hε : ε ≤ 1) :
    3 / 4 < 1 - 8 / b - 4 * (1 + Real.exp ε) * x := by
  have h1 : (8 : ℝ) / b ≤ 8 / 100 := by
    have : (100 : ℝ) ≤ b := by exact_mod_cast hb
    gcongr
  have h2 : Real.exp ε < 3 := (Real.exp_le_exp.2 hε).trans_lt (by linarith [Real.exp_one_lt_d9])
  have h3 : 4 * (1 + Real.exp ε) * x ≤ 4 * (1 + 3) * (1 / 100) := by gcongr
  linarith

/-- **Theorem A, the special case.** For `b ≥ 100`, `s² ≤ 1/100` and `ε ≤ 1` the divergence is more than `3/4`. -/
theorem sketchScalar_hockeyStick_gt {b : ℕ} (hb : 100 ≤ b) {s ε : ℝ} (hs : s ^ 2 ≤ 1 / 100) (hε : ε ≤ 1) :
    ENNReal.ofReal (3 / 4)
      < hockeyStick ε ((sketchPairLaw b).map fun p => sketchU b p + sketchV b s p) ((sketchPairLaw b).map (sketchV b s)) := by
  refine lt_of_lt_of_le ?_ (sketchScalar_hockeyStick (by omega) s ε)
  have := three_quarters_lt hb (sq_nonneg s) hs hε
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 this

end Scalar

/-! ### The final model of Algorithm 2 -/

section Final

variable {C N b d T K : ℕ} {τ ηl ηg : ℝ} {v σ : ℝ≥0}

theorem isProbabilityMeasure_fedSGM (hNC : N ≤ C) (hτ : 0 ≤ τ) (ηl ηg : ℝ) (v σ : ℝ≥0) (b T K : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin C → FedLoss d) : IsProbabilityMeasure (fedSGM N b T K τ ηl ηg v σ θ₀ ℓ) := by
  have := isProb_sketchDrawLaw (b := b) (d := d) (v := v) (σ := σ) hNC
  exact (Measure.isProbabilityMeasure_map_iff (measurable_runRounds (measurable_fedRound hτ N K ηl ηg ℓ) θ₀ T).aemeasurable).2
    inferInstance

/-- The total deviation over `T` rounds is small with a high probability. -/
private lemma sum_roundDev_chebyshev (hN : 1 ≤ N) (hNC : N ≤ C) (a : ℝ) (c₀ : Fin C) (j : Fin d) (T : ℕ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ).real {ω | c ≤ |∑ t, roundDev a v c₀ j (ω t)|}
      ≤ T * (N / C * (a ^ 2 * (2 * b * (v : ℝ) ^ 2)) + (σ : ℝ) ^ 2 * (N * (b * v))) / c ^ 2 := by
  have := isProb_sketchDrawLaw (b := b) (d := d) (v := v) (σ := σ) hNC
  have hm := memLp_roundDev (b := b) (v := v) (σ := σ) hN hNC a c₀ j
  have hmt : ∀ t : Fin T, MemLp (fun ω : Fin T → SketchDraw C b d => roundDev a v c₀ j (ω t)) 2
      (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ) := fun t =>
    hm.comp_measurePreserving (measurePreserving_eval (fun _ : Fin T => sketchDrawLaw C N b d v σ) t)
  have hS : MemLp (fun ω : Fin T → SketchDraw C b d => ∑ t, roundDev a v c₀ j (ω t)) 2
      (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ) := memLp_finsetSum _ fun t _ => hmt t
  have hmean : ∫ ω, ∑ t, roundDev a v c₀ j (ω t) ∂(Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ) = 0 := by
    rw [integral_finsetSum _ fun t _ => (hmt t).integrable one_le_two]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h := integral_map (μ := Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ) (measurable_pi_apply t).aemeasurable
      (f := roundDev a v c₀ j) (measurable_roundDev a v c₀ j).aestronglyMeasurable
    have h2 : (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ).map (fun ω => ω t) = sketchDrawLaw C N b d v σ :=
      (measurePreserving_eval (fun _ : Fin T => sketchDrawLaw C N b d v σ) t).map_eq
    rw [h2, roundDev_integral hN hNC] at h
    exact h.symm
  have h1 : Var[roundDev a v c₀ j; sketchDrawLaw C N b d v σ]
      = N / C * (a ^ 2 * (2 * b * (v : ℝ) ^ 2)) + (σ : ℝ) ^ 2 * (N * (b * v)) := by
    rw [variance_eq_sub hm, roundDev_integral hN hNC, ← roundDev_sq_integral hN hNC a c₀ j]
    simp
  have h2 := variance_sum_pi (μ := fun _ : Fin T => sketchDrawLaw C N b d v σ) (X := fun _ => roundDev a v c₀ j) fun _ => hm
  have e : (∑ t : Fin T, fun ω : Fin T → SketchDraw C b d => roundDev a v c₀ j (ω t)) = fun ω => ∑ t, roundDev a v c₀ j (ω t) := by
    ext ω; simp
  rw [e] at h2
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := meas_ge_le_variance_div_sq hS hc
  rw [hmean, h2] at h3
  simp only [sub_zero] at h3
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

/-- The probability that the client `c₀` is selected in at least one of the `T` rounds. -/
private lemma prob_selected (hN : 1 ≤ N) (hNC : N ≤ C) (c₀ : Fin C) (T : ℕ) :
    (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ).real {ω | ∃ t, c₀ ∈ (ω t).1} = 1 - (1 - (N : ℝ) / C) ^ T := by
  have := isProb_sketchDrawLaw (b := b) (d := d) (v := v) (σ := σ) hNC
  have hC : (0 : ℝ) < C := by exact_mod_cast c₀.pos
  have hq : (N : ℝ) / C ≤ 1 := by
    rw [div_le_one hC]; exact_mod_cast hNC
  have hm : MeasurableSet {r : SketchDraw C b d | c₀ ∉ r.1} :=
    measurableSet_setOfPred.2 ((measurable_finset_notMem c₀).comp measurable_fst)
  have e : {ω : Fin T → SketchDraw C b d | ∃ t, c₀ ∈ (ω t).1} = (Set.univ.pi fun _ : Fin T => {r : SketchDraw C b d | c₀ ∉ r.1})ᶜ := by
    ext ω; simp
  rw [e, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => hm), measureReal_def, Measure.pi_pi]
  simp only [sketchDraw_notMem hN hNC, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]

/-- The test event for the final model: the coordinate `j` moved down by more than `x`. -/
def modelEvent (θ₀ : EuclideanSpace ℝ (Fin d)) (j : Fin d) (x : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {θ | x < θ₀ j - θ j}

private lemma measurableSet_modelEvent (θ₀ : EuclideanSpace ℝ (Fin d)) (j : Fin d) (x : ℝ) : MeasurableSet (modelEvent θ₀ j x) :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The probability of the test event, in terms of the round statistics. -/
private lemma fedSGM_modelEvent (hN : 1 ≤ N) (hK : 1 ≤ K) (hηl : 0 < ηl) (hηg : 0 < ηg) {a : ℝ} (ha : |a| ≤ τ) (c₀ : Fin C) (j : Fin d)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    (fedSGM N b T K τ ηl ηg v σ θ₀ (tiltedClients C K a c₀ j)).real (modelEvent θ₀ j (ηg * ηl / N * y))
      = (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ).real {ω | y < ∑ t, roundStat a c₀ j (ω t)} := by
  have hτ : 0 ≤ τ := (abs_nonneg a).trans ha
  have hκ : (0 : ℝ) < ηg * ηl / N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [fedSGM, map_measureReal_apply (measurable_runRounds (measurable_fedRound hτ N K ηl ηg _) θ₀ T) (measurableSet_modelEvent _ _ _)]
  congr 1
  ext ω
  simp only [modelEvent, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [runRounds_coord (by omega) ηg hηl.ne' ha, sub_sub_cancel, mul_lt_mul_iff_right₀ hκ]

/-- **The two probabilities of the test event** for the final model of Algorithm 2 with `C` clients, `N` selected clients, `T` rounds, and
the entry variance `v > 0` of the sketch matrices. -/
theorem fedSGM_event_bounds (hN : 1 ≤ N) (hNC : N ≤ C) (hb : 1 ≤ b) (hK : 1 ≤ K) (hτ : 0 < τ) (hηl : 0 < ηl) (hηg : 0 < ηg)
    (hv : 0 < v) (σ : ℝ≥0) (c₀ : Fin C) (j : Fin d) (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    1 - (1 - (N : ℝ) / C) ^ T - 8 * T * (N / C) / b - 4 * T * N * σ ^ 2 / (τ ^ 2 * (b * v))
        ≤ (fedSGM N b T K τ ηl ηg v σ θ₀ (tiltedClients C K τ c₀ j)).real (modelEvent θ₀ j (ηg * ηl / N * (τ * (b * v) / 2))) ∧
      (fedSGM N b T K τ ηl ηg v σ θ₀ (constantClients C j)).real (modelEvent θ₀ j (ηg * ηl / N * (τ * (b * v) / 2)))
        ≤ 4 * T * N * σ ^ 2 / (τ ^ 2 * (b * v)) := by
  have := isProb_sketchDrawLaw (b := b) (d := d) (v := v) (σ := σ) hNC
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hc : 0 < τ * (b * v) / 2 := by positivity
  constructor
  · rw [fedSGM_modelEvent hN hK hηl hηg (by rw [abs_of_pos hτ]) c₀ j θ₀]
    have h1 := sum_roundDev_chebyshev (b := b) (v := v) (σ := σ) hN hNC τ c₀ j T hc
    have h2 := prob_selected (b := b) (d := d) (v := v) (σ := σ) hN hNC c₀ T
    have hsub : {ω : Fin T → SketchDraw C b d | ∃ t, c₀ ∈ (ω t).1} ⊆ {ω | τ * (b * v) / 2 < ∑ t, roundStat τ c₀ j (ω t)}
        ∪ {ω | τ * (b * v) / 2 ≤ |∑ t, roundDev τ v c₀ j (ω t)|} := by
      rintro ω ⟨t, ht⟩
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hcon
      have e : ∑ t, roundStat τ c₀ j (ω t) = ∑ t, roundDev τ v c₀ j (ω t) + ∑ t, (if c₀ ∈ (ω t).1 then τ else 0) * (b * v) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by rw [roundDev]; ring
      have h3 : τ * (b * v) ≤ ∑ t, (if c₀ ∈ (ω t).1 then τ else 0) * (b * v) := by
        refine le_trans (by simp [ht]) (Finset.single_le_sum (f := fun t => (if c₀ ∈ (ω t).1 then τ else 0) * ((b : ℝ) * v))
          (fun s _ => ?_) (Finset.mem_univ t))
        split_ifs <;> positivity
      have := (abs_lt.1 hcon.2).1
      linarith [hcon.1]
    have h4 := (measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ) _)).trans
      (measureReal_union_le _ _)
    rw [h2] at h4
    have e : (T : ℝ) * (N / C * (τ ^ 2 * (2 * b * (v : ℝ) ^ 2)) + (σ : ℝ) ^ 2 * (N * (b * v))) / (τ * (b * v) / 2) ^ 2
        = 8 * T * (N / C) / b + 4 * T * N * σ ^ 2 / (τ ^ 2 * (b * v)) := by
      field_simp
      ring
    rw [e] at h1
    linarith
  · rw [← tiltedClients_zero C K c₀ j, fedSGM_modelEvent hN hK hηl hηg (by simpa using hτ.le) c₀ j θ₀]
    have h1 := sum_roundDev_chebyshev (b := b) (v := v) (σ := σ) hN hNC 0 c₀ j T hc
    have e : (T : ℝ) * (N / C * (0 ^ 2 * (2 * b * (v : ℝ) ^ 2)) + (σ : ℝ) ^ 2 * (N * (b * v))) / (τ * (b * v) / 2) ^ 2
        = 4 * T * N * σ ^ 2 / (τ ^ 2 * (b * v)) := by
      field_simp
      ring
    rw [e] at h1
    refine le_trans (measureReal_mono fun ω hω => ?_) h1
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have e2 : ∀ r : SketchDraw C b d, roundDev 0 v c₀ j r = roundStat 0 c₀ j r := fun r => by simp [roundDev]
    simp_rw [e2]
    exact hω.le.trans (le_abs_self _)

/-- **The gap of the test event** for an entry variance `v ≥ 1/b`. This covers the two readings `v = 1/b` and `v = 1/√b`. -/
theorem fedSGM_event_gap (hN : 1 ≤ N) (hNC : N ≤ C) (hb : 1 ≤ b) (hK : 1 ≤ K) (hτ : 0 < τ) (hηl : 0 < ηl) (hηg : 0 < ηg)
    (hv : 1 / (b : ℝ) ≤ v) (σ : ℝ≥0) (c₀ : Fin C) (j : Fin d) (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (ε : ℝ) :
    1 - (1 - (N : ℝ) / C) ^ T - 8 * T * (N / C) / b - 4 * T * N * (1 + Real.exp ε) * σ ^ 2 / τ ^ 2
      ≤ (fedSGM N b T K τ ηl ηg v σ θ₀ (tiltedClients C K τ c₀ j)).real (modelEvent θ₀ j (ηg * ηl / N * (τ * (b * v) / 2)))
        - Real.exp ε
          * (fedSGM N b T K τ ηl ηg v σ θ₀ (constantClients C j)).real (modelEvent θ₀ j (ηg * ηl / N * (τ * (b * v) / 2))) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hv0 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hv
  have hbv : 1 ≤ b * (v : ℝ) := by
    rw [div_le_iff₀ hb0] at hv
    linarith
  obtain ⟨h1, h2⟩ := fedSGM_event_bounds hN hNC hb hK hτ hηl hηg (by exact_mod_cast hv0) σ c₀ j θ₀ T
  have h3 : 4 * T * N * (σ : ℝ) ^ 2 / (τ ^ 2 * (b * v)) ≤ 4 * T * N * σ ^ 2 / τ ^ 2 := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) hbv
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos ε).le
  have e : 4 * T * N * (1 + Real.exp ε) * (σ : ℝ) ^ 2 / τ ^ 2
      = 4 * T * N * σ ^ 2 / τ ^ 2 + Real.exp ε * (4 * T * N * σ ^ 2 / τ ^ 2) := by ring
  rw [e]
  linarith

end Final

/-! ### The matrix form of Theorem A -/

section MatrixForm

/-- **The scalar laws of Theorem A come from the matrix mechanism.** Let `R` be a `b × d` matrix with independent `N(0, 1/b)` entries, and
let `z ∈ ℝ^b` have independent `N(0, s²)` coordinates. The coordinate `j` of `Rᵀ (R (a e_j) + z)` has the law of `a U + V`. For `a = 1`
this is the changed input, and for `a = 0` it is the other input. -/
theorem desketch_coord_law {b d : ℕ} (hb : 1 ≤ b) (s : ℝ≥0) (a : ℝ) (j : Fin d) :
    ((Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 (b : ℝ≥0)⁻¹).prod (Measure.pi fun _ : Fin b => gaussianReal 0 (s ^ 2))).map
        (fun p => fedDesketch p.1 (fedSketch p.1 (EuclideanSpace.single j a) + WithLp.toLp 2 p.2) j)
      = (sketchPairLaw b).map fun p => a * sketchU b p + sketchV b s p := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  set F : (Fin b → ℝ) × (Fin b → ℝ) → ℝ := fun p => a * ∑ i, p.1 i ^ 2 + ∑ i, p.1 i * p.2 i with hF
  have hFm : Measurable F := by fun_prop
  -- the left side depends on the column `j` only
  have h1 : (fun p : (Fin b × Fin d → ℝ) × (Fin b → ℝ) =>
      fedDesketch p.1 (fedSketch p.1 (EuclideanSpace.single j a) + WithLp.toLp 2 p.2) j)
      = F ∘ Prod.map (fun R i => R (i, j)) id := by
    funext p
    simp only [fedDesketch, PiLp.add_apply, fedSketch_single, hF, Function.comp, Prod.map, id, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hL := (column_law b d (b : ℝ≥0)⁻¹ j).prod (MeasurePreserving.id (Measure.pi fun _ : Fin b => gaussianReal 0 (s ^ 2)))
  -- the right side is a scaling of standard normal variables
  have hX : MeasurePreserving (fun (x : Fin b → ℝ) i => (√b)⁻¹ * x i) (Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => gaussianReal 0 (b : ℝ≥0)⁻¹) := by
    refine measurePreserving_pi _ _ fun _ => ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hb0.le]
  have hZ : MeasurePreserving (fun (z : Fin b → ℝ) i => (s : ℝ) * z i) (Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => gaussianReal 0 (s ^ 2)) := by
    refine measurePreserving_pi _ _ fun _ => ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  have h2 : (fun p : (Fin b → ℝ) × (Fin b → ℝ) => a * sketchU b p + sketchV b s p)
      = F ∘ Prod.map (fun (x : Fin b → ℝ) i => (√b)⁻¹ * x i) (fun (z : Fin b → ℝ) i => (s : ℝ) * z i) := by
    funext p
    simp only [hF, sketchU, sketchV, Function.comp, Prod.map, mul_pow, inv_pow, Real.sq_sqrt hb0.le, ← Finset.mul_sum]
    rw [one_div]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [h1, h2, ← Measure.map_map hFm hL.measurable, hL.map_eq, sketchPairLaw, ← Measure.map_map hFm (hX.prod hZ).measurable,
    (hX.prod hZ).map_eq]

end MatrixForm

/-! ### The printed guarantee -/

section Claim

/-- The largest privacy budget that Theorem 4.1 of the paper permits: `c₃ q √T`. -/
noncomputable def printedBudget (c₃ q : ℝ) (T : ℕ) : ℝ := c₃ * q * √T

/-- The noise variance of Equation (5) of the paper: `c₄ q τ² √T log(2 q T / δ) / (√b ε)`. The published formula is for positive `ε`, `δ` and
`c₄`. The Lean definition gives a number for all real values, because division by zero and the logarithm of zero are total in Lean. -/
noncomputable def printedNoiseVar (c₄ q τ : ℝ) (b T : ℕ) (ε δ : ℝ) : ℝ :=
  c₄ * q * τ ^ 2 * √T * Real.log (2 * q * T / δ) / (√b * ε)

/-- **The statement of the privacy theorem (Theorem 4.1) for fixed constants `c₃, c₄`**, for the final model of Algorithm 2 with the
gradient-descent server step. `entryVar b` is the variance of the entries of a sketch matrix with `b` rows. The premises are
`0 < ε ≤ c₃ q √T`, `0 < δ < 1` and `σ² ≥` the printed value, with `q = N / C`. The conclusion is `(ε, δ)`-DP for the replacement of all data
of one client, with a fixed list of clients and a fixed known initial model `θ₀`. -/
def FedSGMPrivacyClaim (entryVar : ℕ → ℝ≥0) (c₃ c₄ : ℝ) : Prop :=
  ∀ (C N b d T K : ℕ) (τ ηl ηg ε δ : ℝ) (σ : ℝ≥0) (θ₀ : EuclideanSpace ℝ (Fin d)),
    1 ≤ N → N ≤ C → 1 ≤ b → 1 ≤ d → 1 ≤ T → 1 ≤ K → 0 < τ → 0 < ηl → 0 < ηg → 0 < ε → ε ≤ printedBudget c₃ (N / C) T →
    0 < δ → δ < 1 → printedNoiseVar c₄ (N / C) τ b T ε δ ≤ (σ : ℝ) ^ 2 →
    DP FedClientAdj (Curve.approx ε (ENNReal.ofReal δ)) (fun ℓ : Fin C → FedLoss d => fedSGM N b T K τ ηl ηg (entryVar b) σ θ₀ ℓ)

/-- The budget of Corollary A1. -/
noncomputable def oneClientEps (c₃ : ℝ) : ℝ := min 1 (c₃ / 2)

/-- **Corollary A1, the explicit form.** One client, one round (`C = N = T = 1`), clipping radius `1`, `ε = min(1, c₃/2)`, `δ = 1/4`,
`b ≥ max(100, 10000 K₀²)` with `K₀ = c₄ log 8 / ε`, and exactly the printed noise variance. Then the premises of the printed theorem
hold, and one event for the final model has a gap `P(E) - e^ε Q(E)` of more than `3/4`. Each dimension `d ≥ 1`, each number `K ≥ 1` of
local steps, each pair of positive learning rates, each initial model and each entry variance `v ≥ 1/b` is permitted. The parameters are
constructed for this statement. They are far from the parameters of the experiments of the paper. -/
theorem fedSGM_oneClient_gap {c₃ c₄ : ℝ} (h3 : 0 < c₃) (h4 : 0 < c₄) {b d K : ℕ}
    (hb : max 100 (10000 * (c₄ * Real.log 8 / oneClientEps c₃) ^ 2) ≤ (b : ℝ)) (hK : 1 ≤ K) {ηl ηg : ℝ} (hηl : 0 < ηl) (hηg : 0 < ηg)
    {v σ : ℝ≥0} (hv : 1 / (b : ℝ) ≤ v) (hσ : (σ : ℝ) ^ 2 = printedNoiseVar c₄ 1 1 b 1 (oneClientEps c₃) (1 / 4))
    (j : Fin d) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    0 < oneClientEps c₃ ∧ oneClientEps c₃ ≤ printedBudget c₃ 1 1 ∧
      3 / 4 < (fedSGM 1 b 1 K 1 ηl ηg v σ θ₀ (tiltedClients 1 K 1 0 j)).real (modelEvent θ₀ j (ηg * ηl * (b * v) / 2))
        - Real.exp (oneClientEps c₃)
          * (fedSGM 1 b 1 K 1 ηl ηg v σ θ₀ (constantClients 1 j)).real (modelEvent θ₀ j (ηg * ηl * (b * v) / 2)) := by
  have hε : 0 < oneClientEps c₃ := lt_min one_pos (by positivity)
  have hε1 : oneClientEps c₃ ≤ 1 := min_le_left _ _
  refine ⟨hε, ?_, ?_⟩
  · simp only [printedBudget, Nat.cast_one, Real.sqrt_one, mul_one]
    exact (min_le_right _ _).trans (by linarith)
  have hb100 : 100 ≤ b := by
    have := (le_max_left _ _).trans hb
    exact_mod_cast this
  have hb0 : (0 : ℝ) < b := by positivity
  set K₀ := c₄ * Real.log 8 / oneClientEps c₃ with hK0
  have hK0pos : 0 < K₀ := by
    have : 0 < Real.log 8 := Real.log_pos (by norm_num)
    positivity
  -- the printed variance is at most `1/100`
  have hσ' : (σ : ℝ) ^ 2 = K₀ / √b := by
    rw [hσ, printedNoiseVar, hK0]
    norm_num
    field_simp
  have hs : (σ : ℝ) ^ 2 ≤ 1 / 100 := by
    rw [hσ', div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    refine Real.le_sqrt_of_sq_le ?_
    calc (K₀ * 100) ^ 2 = 10000 * K₀ ^ 2 := by ring
      _ ≤ (b : ℝ) := (le_max_right _ _).trans hb
  have hgap := fedSGM_event_gap (C := 1) (N := 1) (b := b) (K := K) (τ := 1) le_rfl le_rfl (by omega) hK one_pos hηl hηg hv σ 0 j θ₀ 1
    (oneClientEps c₃)
  have h34 := three_quarters_lt hb100 (sq_nonneg (σ : ℝ)) hs hε1
  have e : ηg * ηl / ((1 : ℕ) : ℝ) * (1 * (b * v) / 2) = ηg * ηl * (b * v) / 2 := by push_cast; ring
  rw [e] at hgap
  refine lt_of_lt_of_le ?_ hgap
  convert h34 using 1
  norm_num

/-- **Corollary A1.** Under the hypotheses of `fedSGM_oneClient_gap` the final model is not `(ε, 1/4)`-DP with `ε = min(1, c₃/2)`, for the
adjacent pair `constantClients`, `tiltedClients`. The hockey-stick divergence is more than `3/4`; the printed guarantee for these constructed
parameters is `1/4`. -/
theorem fedSGM_oneClient_fails {c₃ c₄ : ℝ} (h3 : 0 < c₃) (h4 : 0 < c₄) {b d K : ℕ}
    (hb : max 100 (10000 * (c₄ * Real.log 8 / oneClientEps c₃) ^ 2) ≤ (b : ℝ)) (hK : 1 ≤ K) {ηl ηg : ℝ} (hηl : 0 < ηl) (hηg : 0 < ηg)
    {v σ : ℝ≥0} (hv : 1 / (b : ℝ) ≤ v) (hσ : (σ : ℝ) ^ 2 = printedNoiseVar c₄ 1 1 b 1 (oneClientEps c₃) (1 / 4))
    (j : Fin d) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (3 / 4) < hockeyStick (oneClientEps c₃) (fedSGM 1 b 1 K 1 ηl ηg v σ θ₀ (tiltedClients 1 K 1 0 j))
        (fedSGM 1 b 1 K 1 ηl ηg v σ θ₀ (constantClients 1 j)) ∧
      ¬ DP FedClientAdj (Curve.approx (oneClientEps c₃) (ENNReal.ofReal (1 / 4)))
        (fun ℓ : Fin 1 → FedLoss d => fedSGM 1 b 1 K 1 ηl ηg v σ θ₀ ℓ) := by
  obtain ⟨_, _, hg⟩ := fedSGM_oneClient_gap h3 h4 hb hK hηl hηg hv hσ j θ₀
  have := isProbabilityMeasure_fedSGM (C := 1) le_rfl zero_le_one ηl ηg v σ b 1 K θ₀ (tiltedClients 1 K 1 0 j)
  have := isProbabilityMeasure_fedSGM (C := 1) le_rfl zero_le_one ηl ηg v σ b 1 K θ₀ (constantClients 1 j)
  refine ⟨?_, fun hdp => ?_⟩
  · refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hg) ?_
    exact ofReal_event_le_hockeyStick _ (measurableSet_modelEvent _ _ _)
  · exact not_indist_of_event (by norm_num) (measurableSet_modelEvent _ _ _) (lt_trans (by norm_num) hg)
      (hdp (fedClientAdj_tilted 1 K 1 0 j))

/-- **No absolute constants are sufficient.** For all `c₃, c₄ > 0` the statement of Theorem 4.1 fails in the reading `FedSGMPrivacyClaim`,
for each entry variance that is at least `1/b`. The counterexample has the constructed parameters of `fedSGM_oneClient_fails`. -/
theorem not_fedSGMPrivacyClaim {entryVar : ℕ → ℝ≥0} (hv : ∀ b : ℕ, 1 ≤ b → 1 / (b : ℝ) ≤ entryVar b) {c₃ c₄ : ℝ} (h3 : 0 < c₃)
    (h4 : 0 < c₄) : ¬ FedSGMPrivacyClaim entryVar c₃ c₄ := by
  intro h
  obtain ⟨b, hb⟩ := exists_nat_ge (max 100 (10000 * (c₄ * Real.log 8 / oneClientEps c₃) ^ 2))
  have hb1 : 1 ≤ b := by
    have := (le_max_left _ _).trans hb
    exact_mod_cast (by norm_num : (1 : ℝ) ≤ 100).trans this
  have hε : 0 < oneClientEps c₃ := lt_min one_pos (by positivity)
  have hpos : 0 ≤ printedNoiseVar c₄ 1 1 b 1 (oneClientEps c₃) (1 / 4) := by
    have : 0 ≤ Real.log (2 * 1 * ((1 : ℕ) : ℝ) / (1 / 4)) := Real.log_nonneg (by norm_num)
    unfold printedNoiseVar
    positivity
  set σ : ℝ≥0 := ⟨√(printedNoiseVar c₄ 1 1 b 1 (oneClientEps c₃) (1 / 4)), Real.sqrt_nonneg _⟩ with hσdef
  have hσ : (σ : ℝ) ^ 2 = printedNoiseVar c₄ 1 1 b 1 (oneClientEps c₃) (1 / 4) := Real.sq_sqrt hpos
  refine (fedSGM_oneClient_fails h3 h4 hb (K := 1) (d := 1) le_rfl one_pos one_pos (hv b hb1) hσ 0 0).2 ?_
  have hbud := (fedSGM_oneClient_gap h3 h4 hb (K := 1) (d := 1) le_rfl one_pos one_pos (hv b hb1) hσ 0 0).2.1
  exact h 1 1 b 1 1 1 1 1 1 (oneClientEps c₃) (1 / 4) σ 0 le_rfl le_rfl hb1 le_rfl le_rfl le_rfl one_pos one_pos one_pos hε
    (by simpa using hbud) (by norm_num) (by norm_num) (by simpa using hσ.ge)

/-- The reading `v = 1/b` of the entry law (the covariance computations of the paper use it). -/
theorem not_fedSGMPrivacyClaim_inv : ¬ ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ FedSGMPrivacyClaim (fun b => (b : ℝ≥0)⁻¹) c₃ c₄ := by
  rintro ⟨c₃, c₄, h3, h4, h⟩
  exact not_fedSGMPrivacyClaim (fun b _ => by simp) h3 h4 h

/-- The reading `v = 1/√b` of the entry law: the literal variance reading of Definition 3.1 of the paper. -/
theorem not_fedSGMPrivacyClaim_invSqrt :
    ¬ ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ FedSGMPrivacyClaim (fun b => (NNReal.sqrt b)⁻¹) c₃ c₄ := by
  rintro ⟨c₃, c₄, h3, h4, h⟩
  refine not_fedSGMPrivacyClaim (fun b hb => ?_) h3 h4 h
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have : √(b : ℝ) ≤ b := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  simp only [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, one_div]
  gcongr

/-- **The failure for fixed training parameters.** Fix `1 ≤ N ≤ C`, `T ≥ 1`, `τ > 0`, `ε > 0`, `c₄ > 0` and `0 < δ < 1 - (1 - N/C)^T`. For
every sufficiently large sketch size `b`, if the noise variance is equal to Equation (5), then the final GD model violates `(ε, δ)`-DP on a
fixed-roster replacement pair. The threshold for `b` does not depend on `d`, `K`, the learning rates, the initial model or the entry
variance `v ≥ 1/b`. This asymptotic statement is about the calibration formula. An application to Theorem 4.1 also needs its budget
condition. The Lean statement also accepts `δ = 0` and nonpositive `ε` or `c₄`. The published formula is not defined for `δ = 0`, and for
some of the other values no noise scale satisfies the hypothesis. The theorem says nothing about the paper for such values. -/
theorem fedSGM_eventually_fails {C N T : ℕ} (hN : 1 ≤ N) (hNC : N ≤ C) {τ ε δ c₄ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (hδ1 : δ < 1 - (1 - (N : ℝ) / C) ^ T) (c₀ : Fin C) :
    ∀ᶠ b : ℕ in atTop, ∀ (d K : ℕ) (j : Fin d) (θ₀ : EuclideanSpace ℝ (Fin d)) (ηl ηg : ℝ) (v σ : ℝ≥0), 1 ≤ K → 0 < ηl → 0 < ηg →
      1 / (b : ℝ) ≤ v → (σ : ℝ) ^ 2 = printedNoiseVar c₄ (N / C) τ b T ε δ →
      ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) (fedSGM N b T K τ ηl ηg v σ θ₀ (constantClients C j))
        (fedSGM N b T K τ ηl ηg v σ θ₀ (tiltedClients C K τ c₀ j)) := by
  set A := c₄ * (N / C) * τ ^ 2 * √T * Real.log (2 * (N / C) * T / δ) / ε with hA
  have hcast : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun b : ℕ => √(b : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hcast
  have hlim : Tendsto (fun b : ℕ => 1 - (1 - (N : ℝ) / C) ^ T - 8 * T * (N / C) / b
      - 4 * T * N * (1 + Real.exp ε) * (A / √b) / τ ^ 2) atTop
      (𝓝 (1 - (1 - (N : ℝ) / C) ^ T - 0 - 4 * T * N * (1 + Real.exp ε) * 0 / τ ^ 2)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hcast))).sub
      (((tendsto_const_nhds.div_atTop hsqrt).const_mul _).div_const _)
  rw [mul_zero, zero_div, sub_zero, sub_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hδ1), eventually_ge_atTop 1] with b hb hb1 d K j θ₀ ηl ηg v σ hK hηl hηg hv hσ
  have := isProbabilityMeasure_fedSGM hNC hτ.le ηl ηg v σ b T K θ₀ (tiltedClients C K τ c₀ j)
  have := isProbabilityMeasure_fedSGM hNC hτ.le ηl ηg v σ b T K θ₀ (constantClients C j)
  have hgap := fedSGM_event_gap hN hNC hb1 hK hτ hηl hηg hv σ c₀ j θ₀ T ε
  have e : (σ : ℝ) ^ 2 = A / √b := by
    rw [hσ, printedNoiseVar, hA, div_div, mul_comm (√(b : ℝ)) ε]
  rw [e] at hgap
  exact not_indist_of_event hδ (measurableSet_modelEvent _ _ _) (hb.trans_le hgap)

end Claim

/-! ### The corrected mechanism: clip the sketched vectors -/

section Corrected

/-- Composition for a second stage that uses independent randomness `ν`. The second-stage bound is necessary for almost all first
outputs only. -/
private lemma gdp_map_prod {Ω Z X : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X] {P Q : Measure Ω} {ν : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν] {μ₁ μ₂ : ℝ} (h : Indist (Curve.gdp μ₁) P Q)
    {F F' : Ω × Z → X} (hF : Measurable F) (hF' : Measurable F')
    (h2 : ∀ᵐ ω ∂Q, Indist (Curve.gdp μ₂) (ν.map fun z => F (ω, z)) (ν.map fun z => F' (ω, z))) :
    Indist (Curve.gdp (√(μ₁ ^ 2 + μ₂ ^ 2))) ((P.prod ν).map F) ((Q.prod ν).map F') := by
  intro S hS
  rw [Measure.map_apply hF hS, Measure.map_apply hF' hS, Measure.prod_apply (hF hS), Measure.prod_apply (hF' hS)]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_gdp_le h μ₂ (measurable_measure_prodMk_left (hF hS)) fun ω => prob_le_one)
  filter_upwards [h2] with ω hω
  have h3 := hω hS
  have m1 : Measurable fun z => F (ω, z) := hF.comp measurable_prodMk_left
  have m2 : Measurable fun z => F' (ω, z) := hF'.comp measurable_prodMk_left
  rw [Measure.map_apply m1 hS, Measure.map_apply m2 hS] at h3
  exact h3

/-- A common independent first stage does not change the parameter. -/
private lemma gdp_map_prod_common {Ω Z X : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
    {P : Measure Ω} {ν : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {μ : ℝ} (hμ : 0 ≤ μ) {F F' : Ω × Z → X} (hF : Measurable F) (hF' : Measurable F')
    (h2 : ∀ᵐ ω ∂P, Indist (Curve.gdp μ) (ν.map fun z => F (ω, z)) (ν.map fun z => F' (ω, z))) :
    Indist (Curve.gdp μ) ((P.prod ν).map F) ((P.prod ν).map F') := by
  have h0 : Indist (Curve.gdp 0) P P := (Indist.refl P).mono (Curve.gdp_zero.ge)
  have h := gdp_map_prod h0 hF hF' h2
  rwa [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hμ] at h

/-- The law of the state after `T + 1` rounds. -/
private lemma map_runRounds_succ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {step : X → Y → X}
    (h : Measurable fun p : X × Y => step p.1 p.2) (ρ : Measure Y) [IsProbabilityMeasure ρ] (θ₀ : X) (T : ℕ) :
    (Measure.pi fun _ : Fin (T + 1) => ρ).map (runRounds step θ₀ (T + 1))
      = (((Measure.pi fun _ : Fin T => ρ).map (runRounds step θ₀ T)).prod ρ).map fun p => step p.1 p.2 := by
  have hrun := measurable_runRounds h θ₀ T
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => ρ) (Fin.last T)
  have hsw := Measure.measurePreserving_swap (μ := ρ) (ν := Measure.pi fun _ : Fin T => ρ)
  have h2 := Measure.map_prod_map (Measure.pi fun _ : Fin T => ρ) ρ hrun (measurable_id (α := Y))
  rw [Measure.map_id] at h2
  rw [h2, Measure.map_map h (hrun.prodMap measurable_id), ← hsw.map_eq,
    Measure.map_map (h.comp (hrun.prodMap measurable_id)) hsw.measurable, ← hmp.map_eq,
    Measure.map_map ((h.comp (hrun.prodMap measurable_id)).comp hsw.measurable) hmp.measurable]
  congr 1
  funext ω
  have e : (Fin.last T).removeNth ω = fun t => ω t.castSucc := by
    funext t
    simp [Fin.removeNth]
  simp only [runRounds, Function.comp, MeasurableEquiv.piFinSuccAbove_apply, Prod.swap, Prod.map, id, Fin.insertNthEquiv_symm_apply, e]

/-- **Adaptive composition over `T` rounds.** If one round is `μ`-GDP from each state, then the state after `T` rounds is
`(√T μ)`-GDP. -/
private lemma runRounds_gdp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {step step' : X → Y → X}
    (h : Measurable fun p : X × Y => step p.1 p.2) (h' : Measurable fun p : X × Y => step' p.1 p.2) (ρ : Measure Y)
    [IsProbabilityMeasure ρ] {μ : ℝ} (hμ : 0 ≤ μ) (hs : ∀ x, Indist (Curve.gdp μ) (ρ.map (step x)) (ρ.map (step' x))) (θ₀ : X) :
    ∀ T : ℕ, Indist (Curve.gdp (√T * μ)) ((Measure.pi fun _ : Fin T => ρ).map (runRounds step θ₀ T))
      ((Measure.pi fun _ : Fin T => ρ).map (runRounds step' θ₀ T))
  | 0 => by
    have e : runRounds step θ₀ 0 = runRounds step' θ₀ 0 := rfl
    rw [e, Nat.cast_zero, Real.sqrt_zero, zero_mul]
    exact (Indist.refl _).mono (Curve.gdp_zero.ge)
  | T + 1 => by
    have ih := runRounds_gdp h h' ρ hμ hs θ₀ T
    have : IsProbabilityMeasure ((Measure.pi fun _ : Fin T => ρ).map (runRounds step θ₀ T)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_runRounds h θ₀ T).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ((Measure.pi fun _ : Fin T => ρ).map (runRounds step' θ₀ T)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_runRounds h' θ₀ T).aemeasurable).2 inferInstance
    rw [map_runRounds_succ h, map_runRounds_succ h']
    have h3 := gdp_map_prod ih h h' (Eventually.of_forall hs)
    refine h3.mono (Curve.gdp_mono (le_of_eq ?_))
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [show (T : ℝ) * μ ^ 2 + μ ^ 2 = (T + 1) * μ ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hμ]
    push_cast
    rfl

variable {C N b d : ℕ}

/-- The sum of the noise vectors of the selected clients has the law `N(0, |S| σ² I_b)`. -/
private lemma sum_noise_law (S : Finset (Fin C)) (σ : ℝ≥0) :
    (Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2)).map
        (fun z => ∑ c ∈ S, (WithLp.toLp 2 fun i => z (c, i) : EuclideanSpace ℝ (Fin b)))
      = isoGaussian (EuclideanSpace ℝ (Fin b)) (√S.card * σ) := by
  have hm : Measurable fun z : Fin C × Fin b → ℝ => ∑ c ∈ S, (WithLp.toLp 2 fun i => z (c, i) : EuclideanSpace ℝ (Fin b)) :=
    Finset.measurable_sum _ fun c _ => by fun_prop
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2)).map
      (fun z => ∑ c ∈ S, (WithLp.toLp 2 fun i => z (c, i) : EuclideanSpace ℝ (Fin b)))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  -- the left side: a linear form of independent normal variables
  have h1 := gaussArray_linear (σ ^ 2) 0 (fun p : Fin C × Fin b => if p.1 ∈ S then t p.2 else 0)
  have e1 : ∀ z : Fin C × Fin b → ℝ, inner ℝ (∑ c ∈ S, (WithLp.toLp 2 fun i => z (c, i) : EuclideanSpace ℝ (Fin b))) t
      = 0 + ∑ p : Fin C × Fin b, (if p.1 ∈ S then t p.2 else 0) * z p := fun z => by
    rw [zero_add, sum_inner, Fintype.sum_prod_type]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ite_mul, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => c ∈ S)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun i _ => ite_eq_left hc]
    rw [left_eq_add]
    refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun i _ => ?_
    exact ite_eq_right (Finset.mem_filter.1 hc).2
  have e2 : ∑ p : Fin C × Fin b, (if p.1 ∈ S then t p.2 else 0) ^ 2 = S.card * ‖t‖ ^ 2 := by
    have := sum_noise_sq (d := 1) S (fun q => t q.1) 0
    rw [this, EuclideanSpace.real_norm_sq_eq]
  have h2 : charFun ((Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2)).map
      (fun z => ∑ c ∈ S, (WithLp.toLp 2 fun i => z (c, i) : EuclideanSpace ℝ (Fin b)))) t
      = charFun (gaussianReal 0 (σ ^ 2 * Real.toNNReal (S.card * ‖t‖ ^ 2))) 1 := by
    have hm2 : Measurable fun z : Fin C × Fin b → ℝ => 0 + ∑ p : Fin C × Fin b, (if p.1 ∈ S then t p.2 else 0) * z p :=
      measurable_const.add (Finset.measurable_sum _ fun p _ => (measurable_pi_apply p).const_mul _)
    rw [← e2, ← h1, charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop),
      integral_map hm2.aemeasurable (by fun_prop)]
    simp only [e1]
    simp
  rw [h2, charFun_gaussianReal, isoGaussian, charFun_map_smul, charFun_stdGaussian]
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  have : ((√(S.card : ℝ) : ℝ) : ℂ) ^ 2 = (S.card : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hc]; simp
  push_cast
  rw [mul_pow, mul_pow, this]
  ring

/-- One round with clipped sketches, for a general state `x`. The client `c` has the vector `g c x`. The release of the round is the
selected set, the sketch matrix `R` and the noisy sum `∑_{c selected} (clip_τ (R (g c x)) + z_c)`. The next state is an arbitrary
function `upd` of the old state and this release. -/
noncomputable def clipSketchStep {X : Type*} (τ : ℝ)
    (upd : X × Finset (Fin C) × (Fin b × Fin d → ℝ) × EuclideanSpace ℝ (Fin b) → X) (g : Fin C → X → EuclideanSpace ℝ (Fin d)) (x : X)
    (r : SketchDraw C b d) : X :=
  upd (x, r.1, r.2.1, ∑ c ∈ r.1, (clip τ (fedSketch r.2.1 (g c x)) + WithLp.toLp 2 fun i => r.2.2 (c, i)))

private lemma measurable_clipSketchStep {X : Type*} [MeasurableSpace X] {τ : ℝ} (hτ : 0 ≤ τ)
    {upd : X × Finset (Fin C) × (Fin b × Fin d → ℝ) × EuclideanSpace ℝ (Fin b) → X} (hu : Measurable upd)
    {g : Fin C → X → EuclideanSpace ℝ (Fin d)} (hg : ∀ c, Measurable (g c)) :
    Measurable fun p : X × SketchDraw C b d => clipSketchStep τ upd g p.1 p.2 := by
  have h1 : Measurable fun p : X × SketchDraw C b d => p.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have h2 : Measurable fun p : X × SketchDraw C b d => p.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h3 : ∀ c : Fin C, Measurable fun p : X × SketchDraw C b d =>
      clip τ (fedSketch p.2.2.1 (g c p.1)) + (WithLp.toLp 2 fun i => p.2.2.2 (c, i) : EuclideanSpace ℝ (Fin b)) := fun c => by
    have h4 : Measurable fun p : X × SketchDraw C b d => fedSketch p.2.2.1 (g c p.1) :=
      continuous_fedSketch.measurable.comp (h1.prodMk ((hg c).comp measurable_fst))
    have h5 : Measurable fun z : Fin C × Fin b → ℝ => (WithLp.toLp 2 fun i => z (c, i) : EuclideanSpace ℝ (Fin b)) := by fun_prop
    exact ((lipschitzWith_clip hτ).continuous.measurable.comp h4).add (h5.comp h2)
  have h6 : Measurable fun p : X × SketchDraw C b d => p.2.1 := measurable_fst.comp measurable_snd
  exact hu.comp (measurable_fst.prodMk (h6.prodMk (h1.prodMk (measurable_selected_sum h6 h3))))

/-- **One round of the corrected mechanism.** If the clipped sketches of the two inputs differ for one client only, and by at most `Δ`,
then the next states are `Δ / (√N σ)`-GDP close. The matrix and the selected set can be public. -/
private lemma clipSketchStep_gdp {X : Type*} [MeasurableSpace X] (hN : 1 ≤ N) (hNC : N ≤ C) {τ : ℝ} (hτ : 0 ≤ τ) {σ : ℝ≥0} (hσ : 0 < σ)
    (v : ℝ≥0) {upd : X × Finset (Fin C) × (Fin b × Fin d → ℝ) × EuclideanSpace ℝ (Fin b) → X} (hu : Measurable upd)
    {g g' : Fin C → X → EuclideanSpace ℝ (Fin d)} (hg : ∀ c, Measurable (g c)) (hg' : ∀ c, Measurable (g' c)) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {c₀ : Fin C} (h : ∀ c, c ≠ c₀ → g c = g' c)
    (h0 : ∀ (R : Fin b × Fin d → ℝ) (x : X), ‖clip τ (fedSketch R (g c₀ x)) - clip τ (fedSketch R (g' c₀ x))‖ ≤ Δ) (x : X) :
    Indist (Curve.gdp (Δ / (√N * σ))) ((sketchDrawLaw C N b d v σ).map (clipSketchStep τ upd g x))
      ((sketchDrawLaw C N b d v σ).map (clipSketchStep τ upd g' x)) := by
  have := isProb_uniform hNC
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hs : 0 < √(N : ℝ) * σ := by positivity
  have m1 : Measurable (clipSketchStep τ upd g x : SketchDraw C b d → X) :=
    (measurable_clipSketchStep hτ hu hg).comp measurable_prodMk_left
  have m2 : Measurable (clipSketchStep τ upd g' x : SketchDraw C b d → X) :=
    (measurable_clipSketchStep hτ hu hg').comp measurable_prodMk_left
  -- reveal the selected set
  refine gdp_map_prod_common (by positivity) m1 m2 ?_
  filter_upwards [uniform_card hNC] with S hS
  -- reveal the sketch matrix
  refine gdp_map_prod_common (by positivity) (m1.comp measurable_prodMk_left) (m2.comp measurable_prodMk_left)
    (Eventually.of_forall fun R => ?_)
  -- the Gaussian mechanism for the noisy sum
  set q : (Fin C → X → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin b) := fun f => ∑ c ∈ S, clip τ (fedSketch R (f c x)) with hq
  have hdist : dist (q g) (q g') ≤ Δ := by
    rw [dist_eq_norm, hq, ← Finset.sum_sub_distrib]
    by_cases hc : c₀ ∈ S
    · rw [Finset.sum_eq_single_of_mem c₀ hc fun c _ hne => by rw [h c hne, sub_self]]
      exact h0 R x
    · rw [Finset.sum_eq_zero fun c hcS => by rw [h c fun hcc => hc (hcc ▸ hcS), sub_self], norm_zero]
      exact hΔ
  have hG := (ShiftNoise.ofGDP (isoGaussian (EuclideanSpace ℝ (Fin b)) (√N * σ)) (√N * σ) hs (isoGaussian_isGDPNoise hs)).indist_of_dist_le
    hdist
  rw [ShiftNoise.ofGDP_curve] at hG
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin b) => upd (x, S, R, y) := by fun_prop
  have hsum : Measurable fun z : Fin C × Fin b → ℝ => ∑ c ∈ S, (WithLp.toLp 2 fun i => z (c, i) : EuclideanSpace ℝ (Fin b)) :=
    Finset.measurable_sum _ fun c _ => by fun_prop
  have hE : ∀ f : Fin C → X → EuclideanSpace ℝ (Fin d),
      (Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2)).map (fun z => clipSketchStep τ upd f x (S, R, z))
        = ((isoGaussian (EuclideanSpace ℝ (Fin b)) (√N * σ)).map fun y => q f + y).map fun y => upd (x, S, R, y) := fun f => by
    rw [← hS, ← sum_noise_law S σ, Measure.map_map (by fun_prop) hsum, Measure.map_map hm (by fun_prop)]
    congr 1
    funext z
    simp only [clipSketchStep, Function.comp, hq, Finset.sum_add_distrib]
  have hF := hG.map hm
  change Indist _ (Measure.map _ ((isoGaussian (EuclideanSpace ℝ (Fin b)) (√N * σ)).map _))
    (Measure.map _ ((isoGaussian (EuclideanSpace ℝ (Fin b)) (√N * σ)).map _)) at hF
  rw [← hE g, ← hE g'] at hF
  exact hF

/-- **The corrected guarantee, general form.** `T` adaptive rounds with clipped sketches. The state space `X` and the update `upd` are
arbitrary (measurable). So the state can keep all selected sets, all sketch matrices, all noisy sums over the selected clients and all
models. It cannot keep the individual messages of the clients, because `upd` receives only their sum.
If the clipped sketches of the two inputs differ for one client only, and by at most `Δ`, then the final states are
`√T Δ / (√N σ)`-GDP close. The parameter does not contain the sketch size `b` or the entry variance `v`. -/
theorem clipSketch_run_gdp {X : Type*} [MeasurableSpace X] (hN : 1 ≤ N) (hNC : N ≤ C) {τ : ℝ} (hτ : 0 ≤ τ) {σ : ℝ≥0} (hσ : 0 < σ)
    (v : ℝ≥0) {upd : X × Finset (Fin C) × (Fin b × Fin d → ℝ) × EuclideanSpace ℝ (Fin b) → X} (hu : Measurable upd)
    {g g' : Fin C → X → EuclideanSpace ℝ (Fin d)} (hg : ∀ c, Measurable (g c)) (hg' : ∀ c, Measurable (g' c)) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {c₀ : Fin C} (h : ∀ c, c ≠ c₀ → g c = g' c)
    (h0 : ∀ (R : Fin b × Fin d → ℝ) (x : X), ‖clip τ (fedSketch R (g c₀ x)) - clip τ (fedSketch R (g' c₀ x))‖ ≤ Δ) (x₀ : X) (T : ℕ) :
    Indist (Curve.gdp (√T * (Δ / (√N * σ))))
      ((Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ).map (runRounds (clipSketchStep τ upd g) x₀ T))
      ((Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ).map (runRounds (clipSketchStep τ upd g') x₀ T)) := by
  have := isProb_sketchDrawLaw (b := b) (d := d) (v := v) (σ := σ) hNC
  exact runRounds_gdp (measurable_clipSketchStep hτ hu hg) (measurable_clipSketchStep hτ hu hg') _ (by positivity)
    (clipSketchStep_gdp hN hNC hτ hσ v hu hg hg' hΔ h h0) x₀ T

/-- **One round of the corrected algorithm.** The only change from `fedRound`: each selected client clips its sketch `R g_c` to the norm
`τ` before it adds the noise. -/
noncomputable def fedRoundClipped (N K : ℕ) (τ ηl ηg : ℝ) (ℓ : Fin C → FedLoss d) (θ : EuclideanSpace ℝ (Fin d))
    (r : SketchDraw C b d) : EuclideanSpace ℝ (Fin d) :=
  θ - ηg • fedDesketch r.2.1 ((N : ℝ)⁻¹ • ∑ c ∈ r.1,
    ηl • (clip τ (fedSketch r.2.1 (fedUpdate τ ηl K (ℓ c) θ)) + WithLp.toLp 2 fun i => r.2.2 (c, i)))

/-- The law of the final model of the corrected algorithm. -/
noncomputable def fedSGMClipped (N b T K : ℕ) (τ ηl ηg : ℝ) (v σ : ℝ≥0) (θ₀ : EuclideanSpace ℝ (Fin d))
    (ℓ : Fin C → FedLoss d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ).map (runRounds (fedRoundClipped N K τ ηl ηg ℓ) θ₀ T)

/-- **The corrected guarantee.** With clipped sketches and `σ > 0`, the final GD model is `√T (2 τ) / (√N σ)`-GDP for the replacement of all
data of one client, with a fixed list of clients. The parameter does not contain the sketch size `b`. For public matrices see
`clipSketch_run_gdp`. -/
theorem fedSGMClipped_gdp (hN : 1 ≤ N) (hNC : N ≤ C) {τ : ℝ} (hτ : 0 ≤ τ) {σ : ℝ≥0} (hσ : 0 < σ) (v : ℝ≥0) (T K : ℕ) (ηl ηg : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    DP FedClientAdj (Curve.gdp (√T * (2 * τ / (√N * σ))))
      (fun ℓ : Fin C → FedLoss d => fedSGMClipped N b T K τ ηl ηg v σ θ₀ ℓ) := by
  rintro ℓ ℓ' ⟨c₀, hc⟩
  set upd : EuclideanSpace ℝ (Fin d) × Finset (Fin C) × (Fin b × Fin d → ℝ) × EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin d) :=
    fun p => p.1 - ηg • fedDesketch p.2.2.1 ((N : ℝ)⁻¹ • ηl • p.2.2.2) with hupd
  have hu : Measurable upd := by
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin d) × (Fin b × Fin d → ℝ) × EuclideanSpace ℝ (Fin b) =>
        p.1 - ηg • fedDesketch p.2.1 ((N : ℝ)⁻¹ • ηl • p.2.2) := by
      have h2 : Continuous fun p : EuclideanSpace ℝ (Fin d) × (Fin b × Fin d → ℝ) × EuclideanSpace ℝ (Fin b) =>
          fedDesketch p.2.1 ((N : ℝ)⁻¹ • ηl • p.2.2) :=
        continuous_fedDesketch.comp (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × (Fin b × Fin d → ℝ) ×
          EuclideanSpace ℝ (Fin b) => (p.2.1, (N : ℝ)⁻¹ • ηl • p.2.2))
      fun_prop
    exact h1.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hstep : ∀ ℓ : Fin C → FedLoss d, (fedRoundClipped N K τ ηl ηg ℓ : _ → SketchDraw C b d → _)
      = clipSketchStep τ upd fun c => fedUpdate τ ηl K (ℓ c) := fun ℓ => by
    funext θ r
    simp only [fedRoundClipped, clipSketchStep, hupd, ← Finset.smul_sum]
  simp only [fedSGMClipped, hstep]
  exact clipSketch_run_gdp hN hNC hτ hσ v hu (fun c => (continuous_fedUpdate hτ ηl K (ℓ c)).measurable)
    (fun c => (continuous_fedUpdate hτ ηl K (ℓ' c)).measurable) (by positivity) (fun c hne => by rw [hc c hne])
    (fun R θ => norm_clip_sub_clip_le_two hτ _ _) θ₀ T

/-- The corrected guarantee as `(ε, δ)`-DP, with the exact Gaussian profile `deltaGauss ε μ` at `μ = √T (2 τ) / (√N σ)`. -/
theorem fedSGMClipped_approx (hN : 1 ≤ N) (hNC : N ≤ C) {τ : ℝ} (hτ : 0 < τ) {σ : ℝ≥0} (hσ : 0 < σ) (v : ℝ≥0) {T : ℕ} (hT : 1 ≤ T)
    (K : ℕ) (ηl ηg : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    DP FedClientAdj (Curve.approx ε (deltaGauss ε (√T * (2 * τ / (√N * σ)))))
      (fun ℓ : Fin C → FedLoss d => fedSGMClipped N b T K τ ηl ηg v σ θ₀ ℓ) := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < T := by exact_mod_cast hT
  have h3 : (0 : ℝ) < σ := by exact_mod_cast hσ
  exact DP.approx_of_gdp (by positivity) hε (fedSGMClipped_gdp hN hNC hτ.le hσ v T K ηl ηg θ₀)

end Corrected

/-! ### Tail bounds for sums of squares -/

section Chernoff

variable {κ : Type*} [Fintype κ]

/-- The exponential moment of the square of a standard normal variable. -/
private lemma gauss_exp_sq {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * t))⁻¹ := by
  have hb : 0 < 1 / 2 - t := by linarith
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (t * x ^ 2) = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := fun x => by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, e]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp

/-- The exponential moment of a sum of squares of independent standard normal variables. -/
private lemma chi_exp {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : κ → ℝ => Real.exp (t * ∑ i, x i ^ 2)) (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ x, Real.exp (t * ∑ i, x i ^ 2) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) = (√(1 - 2 * t))⁻¹ ^ Fintype.card κ := by
  have e : (fun x : κ → ℝ => Real.exp (t * ∑ i, x i ^ 2)) = fun x => ∏ i, Real.exp (t * x i ^ 2) := by
    funext x
    rw [Finset.mul_sum, Real.exp_sum]
  rw [e]
  refine ⟨Integrable.fintype_prod (f := fun _ x => Real.exp (t * x ^ 2)) fun _ => (gauss_exp_sq ht).1, ?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun _ (x : ℝ) => Real.exp (t * x ^ 2))]
  simp [(gauss_exp_sq ht).2]

/-- The lower tail: `P(∑ X_i² ≤ (1 - y) n) ≤ e^(-n y²/4)` for `y ≥ 0`. -/
private lemma chi_lower {y : ℝ} (hy : 0 ≤ y) :
    (Measure.pi fun _ : κ => gaussianReal 0 1).real {x | ∑ i, x i ^ 2 ≤ (1 - y) * Fintype.card κ}
      ≤ Real.exp (-(Fintype.card κ * y ^ 2 / 4)) := by
  obtain ⟨h1, h2⟩ := chi_exp (κ := κ) (t := -(y / 2)) (by linarith)
  have h := measure_le_le_exp_mul_mgf (μ := Measure.pi fun _ : κ => gaussianReal 0 1) (X := fun x => ∑ i, x i ^ 2)
    ((1 - y) * Fintype.card κ) (neg_nonpos.2 (by positivity : 0 ≤ y / 2)) h1
  rw [mgf, h2] at h
  refine h.trans ?_
  have h3 : (√(1 - 2 * -(y / 2)))⁻¹ ≤ Real.exp (-(y / 2) + y ^ 2 / 4) := by
    rw [show 1 - 2 * -(y / 2) = 1 + y by ring, ← Real.exp_log (by positivity : 0 < (√(1 + y))⁻¹), Real.log_inv,
      Real.log_sqrt (by positivity)]
    refine Real.exp_le_exp.2 ?_
    have := Real.le_log_one_add_of_nonneg hy
    have h4 : y - y ^ 2 / 2 ≤ 2 * y / (y + 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_nonneg hy 3]
    linarith
  calc _ ≤ Real.exp (-(-(y / 2)) * ((1 - y) * Fintype.card κ)) * Real.exp (-(y / 2) + y ^ 2 / 4) ^ Fintype.card κ := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- The upper tail: `P(∑ X_i² ≥ (1 + y) n) ≤ e^(-n y²/8)` for `0 ≤ y ≤ 1/2`. -/
private lemma chi_upper {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    (Measure.pi fun _ : κ => gaussianReal 0 1).real {x | (1 + y) * Fintype.card κ ≤ ∑ i, x i ^ 2}
      ≤ Real.exp (-(Fintype.card κ * y ^ 2 / 8)) := by
  obtain ⟨h1, h2⟩ := chi_exp (κ := κ) (t := y / 4) (by linarith)
  have h := measure_ge_le_exp_mul_mgf (μ := Measure.pi fun _ : κ => gaussianReal 0 1) (X := fun x => ∑ i, x i ^ 2)
    ((1 + y) * Fintype.card κ) (by positivity : 0 ≤ y / 4) h1
  rw [mgf, h2] at h
  refine h.trans ?_
  have h3 : (√(1 - 2 * (y / 4)))⁻¹ ≤ Real.exp (y / 4 + y ^ 2 / 8) := by
    have h0 : (0 : ℝ) < 1 - y / 2 := by linarith
    rw [show 1 - 2 * (y / 4) = 1 - y / 2 by ring, ← Real.exp_log (by positivity : 0 < (√(1 - y / 2))⁻¹), Real.log_inv,
      Real.log_sqrt h0.le]
    refine Real.exp_le_exp.2 ?_
    -- `(1 - u) e^(u + u²) ≥ 1` with `u = y / 2`
    have h4 : 1 ≤ (1 - y / 2) * Real.exp (y / 2 + y ^ 2 / 4) := by
      have h5 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ y / 2 + y ^ 2 / 4)
      have h6 : 1 ≤ (1 - y / 2) * (1 + (y / 2 + y ^ 2 / 4) + (y / 2 + y ^ 2 / 4) ^ 2 / 2) := by
        nlinarith [pow_nonneg hy 3, pow_nonneg hy 4, pow_nonneg hy 2, mul_nonneg (pow_nonneg hy 2) (sub_nonneg.2 hy1),
          mul_nonneg (pow_nonneg hy 3) (sub_nonneg.2 hy1), mul_nonneg (pow_nonneg hy 4) (sub_nonneg.2 hy1)]
      exact h6.trans (mul_le_mul_of_nonneg_left h5 h0.le)
    have h7 := Real.log_le_log one_pos h4
    rw [Real.log_one, Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at h7
    linarith
  calc _ ≤ Real.exp (-(y / 4) * ((1 + y) * Fintype.card κ)) * Real.exp (y / 4 + y ^ 2 / 8) ^ Fintype.card κ := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- Scaling: `N(0, v)` variables are `√v` times standard normal variables. -/
private lemma pi_scale (v : ℝ≥0) :
    MeasurePreserving (fun (x : κ → ℝ) i => √(v : ℝ) * x i) (Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => gaussianReal 0 v) := by
  refine measurePreserving_pi _ _ fun _ => ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp

private lemma chi_lower_var {v : ℝ≥0} (hv : 0 < v) {y : ℝ} (hy : 0 ≤ y) :
    (Measure.pi fun _ : κ => gaussianReal 0 v).real {x | ∑ i, x i ^ 2 ≤ (1 - y) * (Fintype.card κ * v)}
      ≤ Real.exp (-(Fintype.card κ * y ^ 2 / 4)) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  rw [← (pi_scale (κ := κ) v).map_eq, map_measureReal_apply (pi_scale v).measurable (measurableSet_le (by fun_prop) measurable_const)]
  refine le_trans (le_of_eq ?_) (chi_lower hy)
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_pow, Real.sq_sqrt hv0.le, ← Finset.mul_sum]
  rw [show (1 - y) * (Fintype.card κ * (v : ℝ)) = v * ((1 - y) * Fintype.card κ) by ring, mul_le_mul_iff_right₀ hv0]

private lemma chi_upper_var {v : ℝ≥0} (hv : 0 < v) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    (Measure.pi fun _ : κ => gaussianReal 0 v).real {x | (1 + y) * (Fintype.card κ * v) ≤ ∑ i, x i ^ 2}
      ≤ Real.exp (-(Fintype.card κ * y ^ 2 / 8)) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  rw [← (pi_scale (κ := κ) v).map_eq, map_measureReal_apply (pi_scale v).measurable (measurableSet_le measurable_const (by fun_prop))]
  refine le_trans (le_of_eq ?_) (chi_upper hy hy1)
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_pow, Real.sq_sqrt hv0.le, ← Finset.mul_sum]
  rw [show (1 + y) * (Fintype.card κ * (v : ℝ)) = v * ((1 + y) * Fintype.card κ) by ring, mul_le_mul_iff_right₀ hv0]

/-- A product of product measures is a product measure over the pairs of indices. -/
private lemma pi_uncurry {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (x : ι → κ → ℝ) (p : ι × κ) => x p.1 p.2) (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : ι × κ => μ) := by
  have hm : Measurable fun (x : ι → κ → ℝ) (p : ι × κ) => x p.1 p.2 := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun (x : ι → κ → ℝ) (p : ι × κ) => x p.1 p.2) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => Set.univ.pi fun k => s (i, k) := by
    ext x; simp [Set.mem_pi]
  rw [e, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

end Chernoff

/-! ### The conditional normal law of the statistic -/

section Conditional

variable {C N b d T : ℕ} {σ : ℝ≥0}

/-- The upper tail of a normal law. -/
private lemma gaussianReal_Ioi {m y : ℝ} {w : ℝ≥0} (hw : 0 < w) :
    (gaussianReal m w).real (Set.Ioi y) = Phi ((m - y) / √w) := by
  have hw0 : (0 : ℝ) < √(w : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hw)
  have e : gaussianReal m w = (gaussianReal 0 1).map fun x => m + √(w : ℝ) * x := by
    have h : (fun x : ℝ => m + √(w : ℝ) * x) = (fun x => m + x) ∘ fun x => √(w : ℝ) * x := rfl
    rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp
  rw [e, map_measureReal_apply (by fun_prop) measurableSet_Ioi, show (m - y) / √(w : ℝ) = 0 - (y - m) / √(w : ℝ) by ring,
    ← gaussianReal_real_Ioi]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi]
  rw [div_lt_iff₀ hw0]
  constructor <;> intro h <;> linarith

/-- The squared norm of the tested column of the matrix. -/
private def colSq (j : Fin d) (R : Fin b × Fin d → ℝ) : ℝ := ∑ i, R (i, j) ^ 2

private lemma measurable_colSq (j : Fin d) : Measurable (colSq j : (Fin b × Fin d → ℝ) → ℝ) := by unfold colSq; fun_prop

private lemma colSq_nonneg (j : Fin d) (R : Fin b × Fin d → ℝ) : 0 ≤ colSq j R := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The draws of `T` rounds, sorted into three independent arrays: the selected sets, the matrices, the noise. -/
private lemma split_law (hNC : N ≤ C) (v : ℝ≥0) :
    MeasurePreserving (fun ω : Fin T → SketchDraw C b d => ((fun t => (ω t).1), (fun t => (ω t).2.1), fun t => (ω t).2.2))
      (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d v σ)
      ((Measure.pi fun _ : Fin T =>
          uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C)))).prod
        ((Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 v).prod
          (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2)))) := by
  have := isProb_uniform hNC
  have h1 := measurePreserving_arrowProdEquivProdArrow (Finset (Fin C)) ((Fin b × Fin d → ℝ) × (Fin C × Fin b → ℝ)) (Fin T)
    (fun _ => uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C))))
    (fun _ => (Measure.pi fun _ => gaussianReal 0 v).prod (Measure.pi fun _ => gaussianReal 0 (σ ^ 2)))
  have h2 := measurePreserving_arrowProdEquivProdArrow (Fin b × Fin d → ℝ) (Fin C × Fin b → ℝ) (Fin T)
    (fun _ => Measure.pi fun _ => gaussianReal 0 v) (fun _ => Measure.pi fun _ => gaussianReal 0 (σ ^ 2))
  exact ((MeasurePreserving.id _).prod h2).comp h1

/-- **The conditional tail.** For fixed selected sets of size `N` and fixed matrices, the statistic is normal with the mean
`a ∑_{t : c₀ selected} X_t` and the variance `N σ² ∑_t X_t`, where `X_t` is the squared norm of the tested column in the round `t`. -/
private lemma cond_tail (hN : 1 ≤ N) (hσ : 0 < σ) (a y : ℝ) (c₀ : Fin C) (j : Fin d) {s : Fin T → Finset (Fin C)} (hs : ∀ t, (s t).card = N)
    (R : Fin T → Fin b × Fin d → ℝ) (hV : 0 < ∑ t, colSq j (R t)) :
    (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2)).real
        {z | y < ∑ t, roundStat a c₀ j (s t, R t, z t)}
      = Phi ((a * (∑ t, if c₀ ∈ s t then colSq j (R t) else 0) - y) / (√N * σ * √(∑ t, colSq j (R t)))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast hσ
  set m := a * ∑ t, (if c₀ ∈ s t then colSq j (R t) else 0) with hm
  set f : Fin T × (Fin C × Fin b) → ℝ := fun p => if p.2.1 ∈ s p.1 then R p.1 (p.2.2, j) else 0 with hf
  have hsum : ∑ p, f p ^ 2 = N * ∑ t, colSq j (R t) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := sum_noise_sq (s t) (R t) j
    rw [hs] at this
    exact this
  have hU := pi_uncurry (ι := Fin T) (κ := Fin C × Fin b) (gaussianReal 0 (σ ^ 2))
  have hL := gaussArray_linear (σ ^ 2) m f
  have hLm : Measurable fun z : Fin T × (Fin C × Fin b) → ℝ => m + ∑ p, f p * z p := by fun_prop
  have hw : 0 < σ ^ 2 * Real.toNNReal (∑ p, f p ^ 2) := by
    rw [hsum]
    exact mul_pos (pow_pos hσ 2) (Real.toNNReal_pos.2 (by positivity))
  have hset : {z : Fin T → Fin C × Fin b → ℝ | y < ∑ t, roundStat a c₀ j (s t, R t, z t)}
      = (fun z (p : Fin T × (Fin C × Fin b)) => z p.1 p.2) ⁻¹' ((fun z => m + ∑ p, f p * z p) ⁻¹' Set.Ioi y) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    have : ∑ t, roundStat a c₀ j (s t, R t, z t) = m + ∑ p : Fin T × (Fin C × Fin b), f p * z p.1 p.2 := by
      rw [Fintype.sum_prod_type, hm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [roundStat, hf, colSq]
      split_ifs <;> simp
    rw [this]
  rw [hset, ← map_measureReal_apply hU.measurable (hLm measurableSet_Ioi), hU.map_eq, ← map_measureReal_apply hLm measurableSet_Ioi, hL,
    gaussianReal_Ioi hw]
  congr 2
  rw [hsum]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ0.le, Real.sqrt_mul hN0.le]
  ring

/-- The number of the rounds in which the client `c₀` is selected. -/
private def partCount (c₀ : Fin C) (s : Fin T → Finset (Fin C)) : ℕ := (Finset.univ.filter fun t => c₀ ∈ s t).card

/-- The number of participations is binomial. -/
private lemma partCount_law (hN : 1 ≤ N) (hNC : N ≤ C) (c₀ : Fin C) (k : ℕ) :
    (Measure.pi fun _ : Fin T => uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C))))
        {s | partCount c₀ s = k}
      = ENNReal.ofReal (T.choose k * (N / C : ℝ) ^ k * (1 - N / C : ℝ) ^ (T - k)) := by
  have := isProb_uniform hNC
  have hC : (0 : ℝ) < C := by exact_mod_cast c₀.pos
  have hq : (N : ℝ) / C ≤ 1 := by
    rw [div_le_one hC]; exact_mod_cast hNC
  set U : Measure (Finset (Fin C)) := uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C))) with hU
  have hdec : {s : Fin T → Finset (Fin C) | partCount c₀ s = k}
      = ⋃ B ∈ Finset.powersetCard k (Finset.univ : Finset (Fin T)),
        Set.univ.pi fun t => if t ∈ B then {S : Finset (Fin C) | c₀ ∈ S} else {S | c₀ ∈ S}ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and, exists_prop, Set.mem_pi,
      Set.mem_univ, true_implies]
    constructor
    · intro h
      refine ⟨Finset.univ.filter fun t => c₀ ∈ s t, h, fun t => ?_⟩
      by_cases ht : c₀ ∈ s t <;> simp [ht]
    · rintro ⟨B, hB, h⟩
      rw [partCount, ← hB]
      congr 1
      ext t
      have := h t
      by_cases ht : t ∈ B <;> simp_all
  have hbox : ∀ B ∈ Finset.powersetCard k (Finset.univ : Finset (Fin T)),
      (Measure.pi fun _ : Fin T => U) (Set.univ.pi fun t => if t ∈ B then {S : Finset (Fin C) | c₀ ∈ S} else {S | c₀ ∈ S}ᶜ)
        = ENNReal.ofReal ((N / C : ℝ) ^ k * (1 - N / C : ℝ) ^ (T - k)) := fun B hB => by
    rw [Finset.mem_powersetCard] at hB
    have h1 : ∀ t, U (if t ∈ B then {S : Finset (Fin C) | c₀ ∈ S} else {S | c₀ ∈ S}ᶜ)
        = if t ∈ B then ENNReal.ofReal (N / C) else ENNReal.ofReal (1 - N / C) := fun t => by
      split_ifs
      · exact uniform_mem c₀ hN hNC
      · rw [prob_compl_eq_one_sub (measurableSet_mem_finset c₀), uniform_mem c₀ hN hNC, ENNReal.ofReal_sub _ (by positivity),
          ENNReal.ofReal_one]
    rw [Measure.pi_pi]
    simp only [h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, hB.2,
      Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, hB.2,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  rw [hdec, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl hbox, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  · intro B _ B' _ hne
    refine Set.disjoint_left.2 fun s hs hs' => hne ?_
    ext t
    have h1 := hs t (Set.mem_univ t)
    have h2 := hs' t (Set.mem_univ t)
    by_cases ht : t ∈ B <;> by_cases ht' : t ∈ B' <;> simp_all
  · exact fun B _ => MeasurableSet.of_discrete

/-- The good event for the matrices: each tested column has a squared norm of at least `1 - x`, and the mean over the rounds is in
`[1 - y, 1 + y]`. -/
private def goodSketch (x y : ℝ) (j : Fin d) : Set (Fin T → Fin b × Fin d → ℝ) :=
  {R | (∀ t, 1 - x ≤ colSq j (R t)) ∧ (1 - y) * T ≤ ∑ t, colSq j (R t) ∧ ∑ t, colSq j (R t) ≤ (1 + y) * T}

private lemma measurableSet_goodSketch (x y : ℝ) (j : Fin d) : MeasurableSet (goodSketch x y j : Set (Fin T → Fin b × Fin d → ℝ)) := by
  have h : ∀ t : Fin T, Measurable fun R : Fin T → Fin b × Fin d → ℝ => colSq j (R t) := fun t =>
    (measurable_colSq j).comp (measurable_pi_apply t)
  have hs : Measurable fun R : Fin T → Fin b × Fin d → ℝ => ∑ t, colSq j (R t) := Finset.measurable_sum _ fun t _ => h t
  have h1 : MeasurableSet {R : Fin T → Fin b × Fin d → ℝ | ∀ t, 1 - x ≤ colSq j (R t)} := by
    have e : {R : Fin T → Fin b × Fin d → ℝ | ∀ t, 1 - x ≤ colSq j (R t)} = ⋂ t, {R | 1 - x ≤ colSq j (R t)} := by ext; simp
    rw [e]
    exact MeasurableSet.iInter fun t => measurableSet_le measurable_const (h t)
  exact h1.inter ((measurableSet_le measurable_const hs).inter (measurableSet_le hs measurable_const))

/-- **The good event has a high probability** (entry variance `1/b`). -/
private lemma goodSketch_compl (hb : 1 ≤ b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1 / 2) (j : Fin d) :
    (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 (b : ℝ≥0)⁻¹).real (goodSketch x y j)ᶜ
      ≤ T * Real.exp (-(b * x ^ 2 / 4)) + Real.exp (-(T * b * y ^ 2 / 4)) + Real.exp (-(T * b * y ^ 2 / 8)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hv : (0 : ℝ≥0) < (b : ℝ≥0)⁻¹ := inv_pos.2 (by exact_mod_cast hb)
  set M := Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 (b : ℝ≥0)⁻¹ with hM
  -- all tested columns together
  have hall : MeasurePreserving (fun (R : Fin T → Fin b × Fin d → ℝ) (p : Fin T × Fin b) => R p.1 (p.2, j)) M
      (Measure.pi fun _ : Fin T × Fin b => gaussianReal 0 (b : ℝ≥0)⁻¹) :=
    (pi_uncurry (gaussianReal 0 (b : ℝ≥0)⁻¹)).comp (measurePreserving_pi _ _ fun _ => column_law b d _ j)
  have hcol : ∀ t, MeasurePreserving (fun (R : Fin T → Fin b × Fin d → ℝ) (i : Fin b) => R t (i, j)) M
      (Measure.pi fun _ : Fin b => gaussianReal 0 (b : ℝ≥0)⁻¹) := fun t =>
    (column_law b d _ j).comp (measurePreserving_eval (fun _ : Fin T => Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 (b : ℝ≥0)⁻¹) t)
  have hsub : (goodSketch x y j)ᶜ ⊆ (⋃ t : Fin T, {R : Fin T → Fin b × Fin d → ℝ |
        ∑ i, R t (i, j) ^ 2 ≤ (1 - x) * (Fintype.card (Fin b) * ((b : ℝ≥0)⁻¹ : ℝ≥0))})
      ∪ {R | ∑ p : Fin T × Fin b, R p.1 (p.2, j) ^ 2 ≤ (1 - y) * (Fintype.card (Fin T × Fin b) * ((b : ℝ≥0)⁻¹ : ℝ≥0))}
      ∪ {R | (1 + y) * (Fintype.card (Fin T × Fin b) * ((b : ℝ≥0)⁻¹ : ℝ≥0)) ≤ ∑ p : Fin T × Fin b, R p.1 (p.2, j) ^ 2} := by
    intro R hR
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le, Fintype.card_prod, Fintype.card_fin,
      Fintype.sum_prod_type, NNReal.coe_inv, NNReal.coe_natCast, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hb0.ne', mul_one] at hcon
    exact hR ⟨fun t => (hcon.1.1 t).le, hcon.1.2.le, hcon.2.le⟩
  have h1 : M.real (⋃ t : Fin T, {R : Fin T → Fin b × Fin d → ℝ |
        ∑ i, R t (i, j) ^ 2 ≤ (1 - x) * (Fintype.card (Fin b) * ((b : ℝ≥0)⁻¹ : ℝ≥0))})
      ≤ T * Real.exp (-(b * x ^ 2 / 4)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc _ ≤ ∑ _ : Fin T, Real.exp (-(b * x ^ 2 / 4)) := Finset.sum_le_sum fun t _ => by
          have h := chi_lower_var (κ := Fin b) hv hx
          rw [← (hcol t).map_eq, map_measureReal_apply (hcol t).measurable (measurableSet_le (by fun_prop) measurable_const),
            Fintype.card_fin] at h
          rw [Fintype.card_fin]
          exact h
      _ = _ := by simp
  have h2 := chi_lower_var (κ := Fin T × Fin b) hv hy
  rw [← hall.map_eq, map_measureReal_apply hall.measurable (measurableSet_le (by fun_prop) measurable_const)] at h2
  have h3 := chi_upper_var (κ := Fin T × Fin b) hv hy hy1
  rw [← hall.map_eq, map_measureReal_apply hall.measurable (measurableSet_le measurable_const (by fun_prop))] at h3
  have hcard : ((Fintype.card (Fin T × Fin b) : ℕ) : ℝ) = T * b := by simp
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add h1 ?_)) ?_))
  · rw [← hcard]; exact h2
  · rw [← hcard]; exact h3

end Conditional

section Certificate

variable {C N b d T : ℕ} {σ : ℝ≥0}

private lemma measurableSet_statEvent (a : ℝ) (c₀ : Fin C) (j : Fin d) (t₀ : ℝ) : MeasurableSet {p : (Fin T → Finset (Fin C)) ×
    (Fin T → Fin b × Fin d → ℝ) × (Fin T → Fin C × Fin b → ℝ) | t₀ < ∑ t, roundStat a c₀ j (p.1 t, p.2.1 t, p.2.2 t)} := by
  refine measurableSet_lt measurable_const (Finset.measurable_sum _ fun t _ => (measurable_roundStat a c₀ j).comp ?_)
  exact ((measurable_pi_apply t).comp measurable_fst).prodMk
    (((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)))

/-- **A lower bound for the changed input.** Condition on the participation count `k < m` and on the good event. -/
private lemma roundStat_tail_lower (hN : 1 ≤ N) (hNC : N ≤ C) (hσ : 0 < σ) (hT : 1 ≤ T) (c₀ : Fin C) (j : Fin d)
    {x y t₀ : ℝ} (hy : y < 1) (m : ℕ) (hm : ∀ k < m, (1 - x) * k ≤ t₀) :
    (∑ k ∈ Finset.range m, T.choose k * (N / C : ℝ) ^ k * (1 - N / C : ℝ) ^ (T - k)
          * Phi (((1 - x) * k - t₀) / (√N * σ * √((1 - y) * T))))
        * (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 (b : ℝ≥0)⁻¹).real (goodSketch x y j)
      ≤ (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d (b : ℝ≥0)⁻¹ σ).real {ω | t₀ < ∑ t, roundStat 1 c₀ j (ω t)} := by
  have := isProb_uniform hNC
  have := isProb_sketchDrawLaw (b := b) (d := d) (v := (b : ℝ≥0)⁻¹) (σ := σ) hNC
  have hC : (0 : ℝ) < C := by exact_mod_cast c₀.pos
  have hq : (N : ℝ) / C ≤ 1 := by
    rw [div_le_one hC]; exact_mod_cast hNC
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hyT : 0 < (1 - y) * T := mul_pos (by linarith) hT0
  set A := Measure.pi fun _ : Fin T => uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C))) with hA
  set M := Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 (b : ℝ≥0)⁻¹ with hM
  set Z := Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2) with hZ
  set φ : ℕ → ℝ := fun k => Phi (((1 - x) * k - t₀) / (√N * σ * √((1 - y) * T))) with hφ
  have hsp := split_law (T := T) (b := b) (d := d) (σ := σ) hNC (b : ℝ≥0)⁻¹
  set E : Set ((Fin T → Finset (Fin C)) × (Fin T → Fin b × Fin d → ℝ) × (Fin T → Fin C × Fin b → ℝ)) :=
    {p | t₀ < ∑ t, roundStat 1 c₀ j (p.1 t, p.2.1 t, p.2.2 t)} with hE
  have hEm : MeasurableSet E := measurableSet_statEvent 1 c₀ j t₀
  have e0 : (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d (b : ℝ≥0)⁻¹ σ).real {ω | t₀ < ∑ t, roundStat 1 c₀ j (ω t)}
      = (A.prod (M.prod Z)).real E := by
    rw [← hsp.map_eq, map_measureReal_apply hsp.measurable hEm]
    rfl
  rw [e0]
  have hcard : ∀ᵐ s ∂A, ∀ t, (s t).card = N := by
    rw [ae_all_iff]
    intro t
    exact (measurePreserving_eval (fun _ : Fin T =>
      uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C)))) t).quasiMeasurePreserving.ae
        (uniform_card hNC)
  -- the bound for fixed selected sets
  have hin : ∀ᵐ s ∂A, ∑ k ∈ Finset.range m, {s | partCount c₀ s = k}.indicator (fun _ => ENNReal.ofReal (φ k) * M (goodSketch x y j)) s
      ≤ (M.prod Z) (Prod.mk s ⁻¹' E) := by
    filter_upwards [hcard] with s hs
    by_cases hk : partCount c₀ s < m
    · rw [Finset.sum_eq_single_of_mem (partCount c₀ s) (Finset.mem_range.2 hk) fun k _ hne => Set.indicator_of_notMem
        (by simpa using hne.symm) _, Set.indicator_of_mem (by simp)]
      rw [Measure.prod_apply (measurable_prodMk_left hEm), ← setLIntegral_const]
      refine (setLIntegral_mono' (measurableSet_goodSketch x y j) fun R hR => ?_).trans (setLIntegral_le_lintegral _ _)
      obtain ⟨h1, h2, h3⟩ := hR
      have hV : 0 < ∑ t, colSq j (R t) := hyT.trans_le h2
      have hc := cond_tail hN hσ 1 t₀ c₀ j hs R hV
      have hset : Prod.mk R ⁻¹' (Prod.mk s ⁻¹' E) = {z | t₀ < ∑ t, roundStat 1 c₀ j (s t, R t, z t)} := rfl
      rw [hset, ← ofReal_measureReal, hc]
      refine ENNReal.ofReal_le_ofReal (Phi_strictMono.monotone ?_)
      -- the signal is at least `(1 - x) k`
      have hS : (1 - x) * partCount c₀ s ≤ ∑ t, if c₀ ∈ s t then colSq j (R t) else 0 := by
        rw [partCount, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        exact Finset.sum_le_sum fun t _ => by split_ifs <;> [exact h1 t; exact le_rfl]
      have hneg := hm _ hk
      have hsq : √((1 - y) * T) ≤ √(∑ t, colSq j (R t)) := Real.sqrt_le_sqrt h2
      have hD : 0 < √(N : ℝ) * σ * √((1 - y) * T) := by positivity
      rw [one_mul]
      calc ((1 - x) * partCount c₀ s - t₀) / (√N * σ * √((1 - y) * T))
          ≤ ((1 - x) * partCount c₀ s - t₀) / (√N * σ * √(∑ t, colSq j (R t))) := by
            rw [← neg_le_neg_iff, ← neg_div, ← neg_div, neg_sub]
            gcongr
        _ ≤ _ := by gcongr
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun k hk' => Set.indicator_of_notMem ?_ _) zero_le
      have := Finset.mem_range.1 hk'
      simp only [Set.mem_ofPred_eq]
      omega
  -- integrate over the selected sets
  have hfin : ∑ k ∈ Finset.range m, ENNReal.ofReal (φ k) * M (goodSketch x y j) * A {s | partCount c₀ s = k} ≤ (A.prod (M.prod Z)) E := by
    rw [Measure.prod_apply hEm]
    refine le_trans (le_of_eq ?_) (lintegral_mono_ae hin)
    have hmk : ∀ k, MeasurableSet {s : Fin T → Finset (Fin C) | partCount c₀ s = k} := fun k => MeasurableSet.of_discrete
    rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (hmk k)]
    exact Finset.sum_congr rfl fun k _ => (lintegral_indicator_const (hmk k) _).symm
  have h4 := ENNReal.toReal_mono (measure_ne_top _ _) hfin
  rw [ENNReal.toReal_sum fun k _ => by finiteness] at h4
  refine le_trans (le_of_eq ?_) h4
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partCount_law hN hNC, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Phi_pos _).le, ENNReal.toReal_ofReal]
  · simp only [measureReal_def]
    ring
  · have : (0 : ℝ) ≤ 1 - N / C := by linarith
    positivity

/-- **An upper bound for the other input.** -/
private lemma roundStat_tail_upper (hN : 1 ≤ N) (hNC : N ≤ C) (hσ : 0 < σ) (hT : 1 ≤ T) (c₀ : Fin C) (j : Fin d)
    {x y t₀ : ℝ} (hy : y < 1) (ht : 0 ≤ t₀) :
    (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d (b : ℝ≥0)⁻¹ σ).real {ω | t₀ < ∑ t, roundStat 0 c₀ j (ω t)}
      ≤ Phi (-(t₀ / (√N * σ * √((1 + y) * T))))
        + (Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 (b : ℝ≥0)⁻¹).real (goodSketch x y j)ᶜ := by
  have := isProb_uniform hNC
  have := isProb_sketchDrawLaw (b := b) (d := d) (v := (b : ℝ≥0)⁻¹) (σ := σ) hNC
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hyT : 0 < (1 - y) * T := mul_pos (by linarith) hT0
  set A := Measure.pi fun _ : Fin T => uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C))) with hA
  set M := Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin b × Fin d => gaussianReal 0 (b : ℝ≥0)⁻¹ with hM
  set Z := Measure.pi fun _ : Fin T => Measure.pi fun _ : Fin C × Fin b => gaussianReal 0 (σ ^ 2) with hZ
  set p := Phi (-(t₀ / (√N * σ * √((1 + y) * T)))) with hp
  have hsp := split_law (T := T) (b := b) (d := d) (σ := σ) hNC (b : ℝ≥0)⁻¹
  set E : Set ((Fin T → Finset (Fin C)) × (Fin T → Fin b × Fin d → ℝ) × (Fin T → Fin C × Fin b → ℝ)) :=
    {p | t₀ < ∑ t, roundStat 0 c₀ j (p.1 t, p.2.1 t, p.2.2 t)} with hE
  have hEm : MeasurableSet E := measurableSet_statEvent 0 c₀ j t₀
  have e0 : (Measure.pi fun _ : Fin T => sketchDrawLaw C N b d (b : ℝ≥0)⁻¹ σ).real {ω | t₀ < ∑ t, roundStat 0 c₀ j (ω t)}
      = (A.prod (M.prod Z)).real E := by
    rw [← hsp.map_eq, map_measureReal_apply hsp.measurable hEm]
    rfl
  rw [e0]
  have hcard : ∀ᵐ s ∂A, ∀ t, (s t).card = N := by
    rw [ae_all_iff]
    intro t
    exact (measurePreserving_eval (fun _ : Fin T =>
      uniformOn (↑(Finset.powersetCard N (Finset.univ : Finset (Fin C))) : Set (Finset (Fin C)))) t).quasiMeasurePreserving.ae
        (uniform_card hNC)
  have hin : ∀ᵐ s ∂A, (M.prod Z) (Prod.mk s ⁻¹' E) ≤ ENNReal.ofReal p + M (goodSketch x y j)ᶜ := by
    filter_upwards [hcard] with s hs
    rw [Measure.prod_apply (measurable_prodMk_left hEm)]
    calc ∫⁻ R, Z (Prod.mk R ⁻¹' (Prod.mk s ⁻¹' E)) ∂M
        ≤ ∫⁻ R, (ENNReal.ofReal p + (goodSketch x y j)ᶜ.indicator (fun _ => 1) R) ∂M := by
          refine lintegral_mono fun R => ?_
          by_cases hR : R ∈ goodSketch x y j
          · refine le_add_right ?_
            obtain ⟨h1, h2, h3⟩ := hR
            have hV : 0 < ∑ t, colSq j (R t) := hyT.trans_le h2
            have hc := cond_tail hN hσ 0 t₀ c₀ j hs R hV
            have hset : Prod.mk R ⁻¹' (Prod.mk s ⁻¹' E) = {z | t₀ < ∑ t, roundStat 0 c₀ j (s t, R t, z t)} := rfl
            rw [hset, ← ofReal_measureReal, hc]
            refine ENNReal.ofReal_le_ofReal (Phi_strictMono.monotone ?_)
            rw [zero_mul, zero_sub, neg_div]
            gcongr
          · rw [Set.indicator_of_mem hR]
            exact prob_le_one.trans le_add_self
      _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_const (measurableSet_goodSketch x y j).compl, one_mul]
  have h4 : (A.prod (M.prod Z)) E ≤ ENNReal.ofReal p + M (goodSketch x y j)ᶜ := by
    rw [Measure.prod_apply hEm]
    refine (lintegral_mono_ae hin).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  have h5 := ENNReal.toReal_mono (by finiteness) h4
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (Phi_pos _).le] at h5
  exact h5

end Certificate

/-! ### The numbers for the parameters of the BERT experiment -/

section Bert

private lemma sketch_inv_sqrt_two_pi : 0.3989422 ≤ (√(2 * Real.pi))⁻¹ ∧ (√(2 * Real.pi))⁻¹ ≤ 0.3989423 := by
  have hs : 0 < √(2 * Real.pi) := by positivity
  constructor
  · rw [le_inv_comm₀ (by norm_num) hs]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith
  · rw [inv_le_comm₀ hs (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith

/-- A lower bound for a lower tail, from `21` terms of the series. -/
private lemma le_Phi_neg_series {x l : ℝ} (hx : 0 ≤ x) (hG : 0 ≤ gaussSeries 21 x) (h : 1 / 2 + 0.3989423 * gaussSeries 21 x ≤ 1 - l) :
    l ≤ Phi (-x) := by
  have h1 := Phi_series_alternating 21 hx
  rw [show ((-1 : ℝ)) ^ 21 = -1 by norm_num] at h1
  rw [Phi_neg]
  linarith [mul_le_mul_of_nonneg_right sketch_inv_sqrt_two_pi.2 hG]

/-- An upper bound for a lower tail, from `22` terms of the series. -/
private lemma Phi_neg_le_series {x l : ℝ} (hx : 0 ≤ x) (hG : 0 ≤ gaussSeries 22 x) (h : 1 - l ≤ 1 / 2 + 0.3989422 * gaussSeries 22 x) :
    Phi (-x) ≤ l := by
  have h1 := Phi_series_alternating 22 hx
  rw [show ((-1 : ℝ)) ^ 22 = 1 by norm_num, one_mul] at h1
  rw [Phi_neg]
  linarith [mul_le_mul_of_nonneg_right sketch_inv_sqrt_two_pi.1 hG]

/-- Lower bounds for the seven normal tails, for the counts `k = 0, …, 6`. -/
private noncomputable def bertLow : ℕ → ℝ
  | 0 => 0.002146
  | 1 => 0.005671
  | 2 => 0.013621
  | 3 => 0.029775
  | 4 => 0.059355
  | 5 => 0.108192
  | 6 => 0.180804
  | _ => 0

/-- The points of the seven normal tails (upper bounds of the exact points). -/
private noncomputable def bertPoint : ℕ → ℝ
  | 0 => 2.8558
  | 1 => 2.5319
  | 2 => 2.2080
  | 3 => 1.8841
  | 4 => 1.5602
  | 5 => 1.2362
  | 6 => 0.9123
  | _ => 0

private lemma bertLow_le {k : ℕ} (hk : k < 7) : bertLow k ≤ Phi (-bertPoint k) := by
  interval_cases k <;> refine le_Phi_neg_series ?_ ?_ ?_ <;>
    simp only [bertPoint, bertLow, gaussSeries, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] <;> norm_num

private lemma bert_null : Phi (-2.8486) ≤ 0.002197 := by
  refine Phi_neg_le_series (by norm_num) ?_ ?_ <;>
    simp only [gaussSeries, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] <;> norm_num

private lemma exp_bert : Real.exp (36 / 25) ≤ 4.2207 := by
  have h := Real.exp_bound' (x := 18 / 25) (by norm_num) (by norm_num) (n := 12) (by norm_num)
  have h2 : Real.exp (18 / 25) ≤ 2.054434 := by
    refine h.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc Real.exp (36 / 25) = Real.exp (18 / 25) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2.054434 ^ 2 := by gcongr
    _ ≤ 4.2207 := by norm_num

private lemma bert_sum : 0.01159
    ≤ ∑ k ∈ Finset.range 7, (Nat.choose 200 k : ℝ) * (4 / 625 : ℝ) ^ k * (1 - 4 / 625 : ℝ) ^ (200 - k) * bertLow k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bertLow]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

/-- The good event fails with a probability of at most `10⁻⁶`. -/
private lemma bert_error : (200 : ℝ) * Real.exp (-(200000 * (1 / 50) ^ 2 / 4)) + Real.exp (-(200 * 200000 * (1 / 400) ^ 2 / 4))
    + Real.exp (-(200 * 200000 * (1 / 400) ^ 2 / 8)) ≤ 1 / 10 ^ 6 := by
  have h20 : Real.exp (-20) ≤ 1 / 4 * 10⁻¹ ^ 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (1 / 4 * 10⁻¹ ^ 8 : ℝ)⁻¹ ≤ 2.718 ^ 20 := by norm_num
      _ ≤ Real.exp 1 ^ 20 := by
        gcongr
        linarith [Real.exp_one_gt_d9]
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp (-(200000 * (1 / 50) ^ 2 / 4)) = Real.exp (-20) := by norm_num
  have h2 : Real.exp (-(200 * 200000 * (1 / 400) ^ 2 / 4)) ≤ Real.exp (-20) := Real.exp_le_exp.2 (by norm_num)
  have h3 : Real.exp (-(200 * 200000 * (1 / 400) ^ 2 / 8)) ≤ Real.exp (-20) := Real.exp_le_exp.2 (by norm_num)
  rw [h1]
  norm_num at h20 ⊢
  linarith

/-- The noise scale that the paper displays for the BERT experiment with the reported budget `ε = 1.44`. The displayed value `0.1071` is taken
as exact. -/
noncomputable def bertSigma : ℝ≥0 := 1071 / 10000

private lemma bertSigma_coe : (bertSigma : ℝ) = 1071 / 10000 := by simp [bertSigma]

/-- **The BERT parameters, the statistic.** `C = 625`, `N = 4`, `T = 200`, `b = 200000`, `σ_g = 0.1071`, entry variance `1/b`. The event is
"the statistic is more than `8.64`". -/
private lemma bert_stat_gap {d : ℕ} (c₀ : Fin 625) (j : Fin d) :
    23 / 10000 < (Measure.pi fun _ : Fin 200 => sketchDrawLaw 625 4 200000 d ((200000 : ℕ) : ℝ≥0)⁻¹ bertSigma).real
          {ω | 216 / 25 < ∑ t, roundStat 1 c₀ j (ω t)}
        - Real.exp (36 / 25) * (Measure.pi fun _ : Fin 200 => sketchDrawLaw 625 4 200000 d ((200000 : ℕ) : ℝ≥0)⁻¹ bertSigma).real
          {ω | 216 / 25 < ∑ t, roundStat 0 c₀ j (ω t)} := by
  have hσ : 0 < bertSigma := by unfold bertSigma; positivity
  have h1 := roundStat_tail_lower (b := 200000) (T := 200) (N := 4) (by norm_num) (by norm_num) hσ (by norm_num) c₀ j
    (x := 1 / 50) (y := 1 / 400) (t₀ := 216 / 25) (by norm_num) 7 (fun k hk => by
      have : (k : ℝ) ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.1 hk
      linarith)
  have h2 := roundStat_tail_upper (b := 200000) (T := 200) (N := 4) (by norm_num) (by norm_num) hσ (by norm_num) c₀ j
    (x := 1 / 50) (y := 1 / 400) (t₀ := 216 / 25) (by norm_num) (by norm_num)
  have h3 := goodSketch_compl (b := 200000) (T := 200) (by norm_num) (x := 1 / 50) (y := 1 / 400) (by norm_num) (by norm_num)
    (by norm_num) j
  set M := Measure.pi fun _ : Fin 200 => Measure.pi fun _ : Fin 200000 × Fin d => gaussianReal 0 ((200000 : ℕ) : ℝ≥0)⁻¹ with hM
  have h4 : M.real (goodSketch (1 / 50) (1 / 400) j)ᶜ ≤ 1 / 10 ^ 6 := by
    refine h3.trans (le_trans (le_of_eq ?_) bert_error)
    norm_num
  have h5 : 1 - 1 / 10 ^ 6 ≤ M.real (goodSketch (1 / 50) (1 / 400) j) := by
    rw [probReal_compl_eq_one_sub (measurableSet_goodSketch _ _ _)] at h4
    linarith
  -- the scale of the noise
  have hs4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hD1 : 0.2142 * 14.1244 ≤ √((4 : ℕ) : ℝ) * bertSigma * √((1 - 1 / 400) * ((200 : ℕ) : ℝ)) := by
    rw [hs4, bertSigma_coe]
    have : 14.1244 ≤ √((1 - 1 / 400) * ((200 : ℕ) : ℝ)) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hD2 : √((4 : ℕ) : ℝ) * bertSigma * √((1 + 1 / 400) * ((200 : ℕ) : ℝ)) ≤ 0.2142 * 14.15981 := by
    rw [hs4, bertSigma_coe]
    have : √((1 + 1 / 400) * ((200 : ℕ) : ℝ)) ≤ 14.15981 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have hD0 : 0 < √((4 : ℕ) : ℝ) * bertSigma * √((1 + 1 / 400) * ((200 : ℕ) : ℝ)) := by
    rw [hs4, bertSigma_coe]; positivity
  -- the changed input
  have h6 : ∀ k ∈ Finset.range 7, (Nat.choose 200 k : ℝ) * (4 / 625 : ℝ) ^ k * (1 - 4 / 625 : ℝ) ^ (200 - k) * bertLow k
      ≤ (Nat.choose 200 k : ℝ) * (((4 : ℕ) : ℝ) / ((625 : ℕ) : ℝ)) ^ k * (1 - ((4 : ℕ) : ℝ) / ((625 : ℕ) : ℝ)) ^ (200 - k)
        * Phi (((1 - 1 / 50) * k - 216 / 25) / (√((4 : ℕ) : ℝ) * bertSigma * √((1 - 1 / 400) * ((200 : ℕ) : ℝ)))) := fun k hk => by
    have hk7 := Finset.mem_range.1 hk
    have h7 : bertLow k ≤ Phi (((1 - 1 / 50) * k - 216 / 25) / (√((4 : ℕ) : ℝ) * bertSigma * √((1 - 1 / 400) * ((200 : ℕ) : ℝ)))) := by
      refine (bertLow_le hk7).trans (Phi_strictMono.monotone ?_)
      rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) hD1)]
      have h8 : 216 / 25 - (1 - 1 / 50) * (k : ℝ) ≤ bertPoint k * (0.2142 * 14.1244) := by
        interval_cases k <;> norm_num [bertPoint]
      have h9 : bertPoint k * (0.2142 * 14.1244) ≤ bertPoint k * (√((4 : ℕ) : ℝ) * bertSigma * √((1 - 1 / 400) * ((200 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hD1 (by interval_cases k <;> norm_num [bertPoint])
      linarith
    push_cast at h7 ⊢
    have : (0 : ℝ) ≤ 1 - 4 / 625 := by norm_num
    gcongr
  have h10 := bert_sum.trans (Finset.sum_le_sum h6)
  have h11 := (mul_le_mul h10 h5 (by norm_num) (by linarith)).trans h1
  -- the other input
  have h12 : Phi (-(216 / 25 / (√((4 : ℕ) : ℝ) * bertSigma * √((1 + 1 / 400) * ((200 : ℕ) : ℝ))))) ≤ 0.002197 := by
    refine (Phi_strictMono.monotone ?_).trans bert_null
    rw [neg_le_neg_iff, le_div_iff₀ hD0]
    linarith
  have h13 := h2.trans (add_le_add h12 h4)
  have h14 := mul_le_mul exp_bert h13 measureReal_nonneg (by norm_num)
  norm_num at h11 h14 ⊢
  linarith

end Bert

/-! ### The final model at the parameters of the BERT experiment -/

section BertFinal

/-- **Theorem C, for the final model.** The parameters of the BERT experiment (`C = 625`, `N = 4`, `T = 200`, `b = 200000`, `τ = 1`,
`σ_g = 0.1071`) with the GD server step, the entry variance `1/b`, and `ε = 1.44`. The tested event is
`(θ₀_j - θ_T_j) / (ηg ηl / 4) > 8.64`. For worst-case client losses the gap `P(E) - e^ε Q(E)` is more than `0.0023`. -/
theorem fedSGM_bert_gap {d K : ℕ} (hK : 1 ≤ K) {ηl ηg : ℝ} (hηl : 0 < ηl) (hηg : 0 < ηg) (c₀ : Fin 625) (j : Fin d)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    23 / 10000 < (fedSGM 4 200000 200 K 1 ηl ηg ((200000 : ℕ) : ℝ≥0)⁻¹ bertSigma θ₀ (tiltedClients 625 K 1 c₀ j)).real
          (modelEvent θ₀ j (ηg * ηl / (4 : ℕ) * (216 / 25)))
        - Real.exp (36 / 25) * (fedSGM 4 200000 200 K 1 ηl ηg ((200000 : ℕ) : ℝ≥0)⁻¹ bertSigma θ₀ (constantClients 625 j)).real
          (modelEvent θ₀ j (ηg * ηl / (4 : ℕ) * (216 / 25))) := by
  rw [← tiltedClients_zero 625 K c₀ j, fedSGM_modelEvent (by norm_num) hK hηl hηg (by norm_num) c₀ j θ₀,
    fedSGM_modelEvent (by norm_num) hK hηl hηg (by norm_num) c₀ j θ₀]
  exact bert_stat_gap c₀ j

/-- **The final GD model at the BERT parameters is not `(1.44, δ)`-DP for each `0 ≤ δ ≤ 0.0023`.** So the pair `(1.44, 10⁻⁵)` that the paper
reports for this experiment does not hold for worst-case client losses under the GD server step. This is a statement about the reported
pair. It is not a failure of Theorem 4.1 at these parameters (see `bert_budget_condition`). It does not cover the Adam experiments, and it
says nothing about the trained models of the paper. -/
theorem fedSGM_bert_fails {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) {ηl ηg : ℝ} (hηl : 0 < ηl) (hηg : 0 < ηg)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 23 / 10000) :
    ¬ DP FedClientAdj (Curve.approx (36 / 25) (ENNReal.ofReal δ))
      (fun ℓ : Fin 625 → FedLoss d => fedSGM 4 200000 200 K 1 ηl ηg ((200000 : ℕ) : ℝ≥0)⁻¹ bertSigma θ₀ ℓ) := fun h => by
  have := isProbabilityMeasure_fedSGM (C := 625) (N := 4) (by norm_num) zero_le_one ηl ηg ((200000 : ℕ) : ℝ≥0)⁻¹ bertSigma 200000 200 K θ₀
    (tiltedClients 625 K 1 0 ⟨0, hd⟩)
  have := isProbabilityMeasure_fedSGM (C := 625) (N := 4) (by norm_num) zero_le_one ηl ηg ((200000 : ℕ) : ℝ≥0)⁻¹ bertSigma 200000 200 K θ₀
    (constantClients 625 ⟨0, hd⟩)
  exact not_indist_of_event hδ0 (measurableSet_modelEvent _ _ _) (hδ.trans_lt (fedSGM_bert_gap hK hηl hηg 0 ⟨0, hd⟩ θ₀))
    (h (fedClientAdj_tilted 625 K 1 0 ⟨0, hd⟩))

/-- **The same parameters with the entry variance `1/√b`** (the literal variance reading of Definition 3.1). Another event of the final GD
model then has a gap of more than `1/4`. -/
theorem fedSGM_bert_gap_invSqrt {d K : ℕ} (hK : 1 ≤ K) {ηl ηg : ℝ} (hηl : 0 < ηl) (hηg : 0 < ηg) (c₀ : Fin 625) (j : Fin d)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ S, MeasurableSet S ∧
      1 / 4 < (fedSGM 4 200000 200 K 1 ηl ηg (NNReal.sqrt (200000 : ℕ))⁻¹ bertSigma θ₀ (tiltedClients 625 K 1 c₀ j)).real S
        - Real.exp (36 / 25)
          * (fedSGM 4 200000 200 K 1 ηl ηg (NNReal.sqrt (200000 : ℕ))⁻¹ bertSigma θ₀ (constantClients 625 j)).real S := by
  obtain ⟨h1, h2⟩ := fedSGM_event_bounds (C := 625) (N := 4) (b := 200000) (v := (NNReal.sqrt (200000 : ℕ))⁻¹) (by norm_num) (by norm_num)
    (by norm_num) hK one_pos hηl hηg (by positivity) bertSigma c₀ j θ₀ 200
  refine ⟨_, measurableSet_modelEvent _ _ _, lt_of_lt_of_le ?_ (sub_le_sub h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))⟩
  have hs : (447 : ℝ) ≤ ((200000 : ℕ) : ℝ) * ((NNReal.sqrt (200000 : ℕ))⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, ← div_eq_mul_inv, Real.div_sqrt]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : 4 * ((200 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) * (bertSigma : ℝ) ^ 2
      / (1 ^ 2 * (((200000 : ℕ) : ℝ) * ((NNReal.sqrt (200000 : ℕ))⁻¹ : ℝ≥0))) ≤ 0.08212 := by
    rw [bertSigma_coe, div_le_iff₀ (by positivity)]
    norm_num at hs ⊢
    linarith
  have h4 := mul_le_mul exp_bert h3 (by positivity) (by norm_num)
  norm_num at h3 h4 ⊢
  linarith

/-- **The budget condition of Theorem 4.1 at the BERT parameters.** For `q = 4/625`, `T = 200` and `ε = 1.44` the condition
`ε ≤ c₃ q √T` is possible only for `c₃ > 15.9`. The paper gives no value of `c₃`. So `fedSGM_bert_fails` is a statement about the pair
reported for the experiment, and it is not a counterexample to Theorem 4.1 at these parameters. -/
theorem bert_budget_condition {c₃ : ℝ} (h : 36 / 25 ≤ printedBudget c₃ (4 / 625) 200) : 15.9 < c₃ := by
  have h1 : √((200 : ℕ) : ℝ) ≤ 14.1422 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : 0 ≤ √((200 : ℕ) : ℝ) := Real.sqrt_nonneg _
  unfold printedBudget at h
  by_contra hc
  nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) h2]

end BertFinal

end DPLean
