import DPLean.Core.GaussianProfile
import DPLean.OneDirection.RandomShift
import DPLean.Sampling.SiloUserNaive

/-!
# Limits of joint noise scaling for adaptive private local steps

**Read this first.** This file examines Theorem 1 of FedASK, arXiv 2507.09990v1 (14 July 2025). The theorem gives a noise variance for
private local training of LoRA factors in federated learning:
`σ² = O(q_D² m q_K T log (2/δ) log (2 T q_K/δ) / (ε² K))`, with `K` clients, client sampling rate `q_K`, local sampling rate
`q_D`, `m` local steps and `T` rounds. The privacy unit is one record, and the observer sees only the final global factors. The result
of this file depends on three points. (1) *The reading.* We read the symbol `O` as "one positive constant `C₀` is sufficient for all
parameters". The theorem does not say on which parameters the constant can depend. (2) *The parameters.* With this reading **the
guarantee as printed fails for these parameters**: for each `C₀ > 0` and each integer `n ≥ 50000 max (1, C₀)`, take `K = n³`, `q_K = 1`,
`q_D = n⁻³`, `m = n⁷`, `T = 1`, `ε = 1/2`, `δ = e⁻ⁿ`. The family satisfies the conditions of small local sampling and high privacy that the
analysis cites. But the parameters are asymptotic and **far from the experiments of the paper**. For `n = 50000` they are
`1.25 · 10¹⁴` clients and `7.8125 · 10³²` local steps (numerical values). The paper reports these settings: rank 64, batch size 8 and
4000 rounds, or rank 128, batch size 6 and 8000 rounds; ten local steps; privacy budgets 1, 3 and 6. (3) *The part in Lean.* The Lean
theorems are about a scalar recursion and the sum of its final values over the clients (`fedAggregate`). **The reduction from the
final LoRA factors to this sum is a written argument. It is not in Lean**, except for one identity (`rankOne_reconstruction`). It is in
the section "The reduction" below. We do not say that a reported checkpoint exceeds its budget.

What stays valid: the bound `√(m T)/σ`-GDP without the factor `1/K` (`FedAlg.run_gdp`), and the division of the variance by `K` for
one local step (`fedAggregate_one_gdp`). More items are in "Which statements stay valid" below.

**Sources.** The comparison with the paper is from the referee report `reviews/codex_scan9_peft_check.md` (Section 6) and from the audit
report `reviews/codex_scan10_lean_audit_d2.md` (Section 4). The audit report compared `fedaskVar` with Theorem 1 of version v1: the two
expressions agree if a positive constant `C₀` replaces the symbol `O`. We did not read the paper for this file.

## The setting

A record is a continuously differentiable scalar loss with its derivative in `[-1/2, 1/2]` (`LocalLoss`), so a replacement changes a
gradient by at most `1`, and this value is attained (`abs_grad_sub_isGreatest`). A client starts at `X₀ = 0`. In each local step it
draws one of its `N` records with the uniform law and sets `X_{j+1} = X_j - g(X_j) + ξ`, `ξ ~ N(0, v)` (`lsaStep`, `localRun`). The draws
and the noises are independent for different steps and clients. The observer sees the sum of the final values of the `K` clients
(`fedAggregate`). Adjacency is the replacement of one record of one client (`FedAdj`). The numbers of clients and records are fixed.
`fedaskVar C₀ …` is the printed expression with the constant `C₀`.

## The results

* `lintegral_abs_softRun_le`, `abs_moment_softRecursion`: let `X₀ = 0` and `X_{j+1} = sign(X_j) (|X_j| - 1/2)₊ + ξ_{j+1}` with independent
  `N(0, v)` noises. Then `E|X_j| ≤ v + 1/4` for each `j`. The first form is for the law of the recursion, the second form is for random
  variables on any probability space. So for a client with the loss `x²/2` for `|x| ≤ 1/2`, `|x|/2 - 1/8` for `|x| > 1/2`
  (`softLoss_eq`), the noises of its `m` steps do not add up in its final value.
* `hockeyStick_fedAggregate_ge`: for all `K, N, m ≥ 1`, each `v ≥ 0` and each real `ε`, two data sets that differ in one record have the
  divergence `H_ε ≥ 1 - (1 + e^ε) r` with `r = (K - 1)(v + 1/4)(8N/m) + m (v + 1/4)(8N/m)²`. For small `m` or large `v` this bound can be
  trivial.
* `hockeyStick_family_ge`: for `K = N = n³`, `m = n⁷` and each variance `v`: `H_{1/2} ≥ 1 - 216 (v + 1/4)/n`.
* `fedask_hockeyStick_gt`, `fedask_printed_scaling_fails`: with the printed variance for the parameters above, `H_{1/2} > 9/10`. This is
  larger than `δ = e⁻ⁿ`, so the aggregate is not `(1/2, e⁻ⁿ)`-DP. In this family the printed variance is at most `16 C₀`
  (`fedaskVar_family_le`). The bound `hockeyStick_family_ge` gives the same conclusion for each variance of at most `16 C₀`, so also for a
  smaller choice in the printed order (a direct consequence, not a separate theorem). Numerical example (not a separate theorem): for
  `C₀ = 1` and `n = 50000`, the lower bound `1 - 216 (16 C₀ + 1/4)/n` is `4649/5000 = 0.9298`.
* `fedask_family_regime`, `fedask_no_constant`: in the family the noise standard deviation is at least `2 √C₀ q_D √(m / log (2 T q_K/δ))`.
  For each `C₀ > 0` there are failing parameters with `ε < 1`, this noise condition, and arbitrarily small `q_D` and `δ`.
* `fedask_one_step_fails`: the unrestricted formula also fails for one client and one local step: `K = T = m = q_K = 1`, `q_D = 1/n`,
  `ε = 1`, `δ = 1/(4n)`, each `C₀ > 0` and all large `n`. The noise goes to `0`, but the example satisfies the cited lower bound on the
  noise: the standard deviation is at least `√C₀ q_D √(m / log (2 T q_K/δ))` (`fedask_one_step_regime`). Also `q_D` goes to `0`. The cited
  condition that the example does not satisfy is `ε < 1`, because here `ε = 1`. But the same example fails for each fixed `ε > 0`
  (`fedask_one_step_fails_each`), so a restriction to `ε < 1` alone does not remove it. We do not claim that it satisfies each premise of
  the cited analysis. Since `K = 1`, this example is about the dependence on the local sampling rate, and not about the division by `K`. The family with
  many local steps shows separately that the uniform joint scaling fails.
* `fedAggregate_gdp`: for `K, N ≥ 1` and `σ > 0`, the same scalar mechanism is `√m/σ`-GDP.
* `fedAggregate_one_gdp`: for `K, N ≥ 1`, `σ > 0` and one local step it is `1/(σ √K)`-GDP. So for one local step the division of the
  variance by `K` is valid. These two results are sufficient bounds. They do not say that the GDP parameter is exact.
* `FedAlg.run_gdp`: the corrected theorem for `T` rounds, for gradients in any Euclidean space and any server computation. The clients run
  in a fixed order, and each gradient query gets fresh independent noise `N(0, σ² I)` with `σ > 0`. The conditions are: the two data sets agree
  outside one client; from each fixed state, each query of this client changes by at most `1`; the state updates are measurable; the
  selection and the server computation are Markov kernels that are the same for both data sets. These kernels can depend on the current
  state. The data enter only through the noisy queries. Then the full final state is `√(m T)/σ`-GDP.
* `FedAlg.final_approx`: under the same conditions, with `m T > 0`, `ε ≥ 0` and `G_ε(√(m T)/σ) ≤ δ`, each measurable function of the final
  state satisfies the `(ε, δ)` bound. Both theorems are for one ordered pair of data sets. For the DP statement, use them for each
  adjacent pair in both orders. The bound is conservative: it has no gain from the sampling. A valid accountant for the sampled Gaussian
  mechanism can replace it when its assumptions hold.

## The proof

*An ordinary client forgets its noise.* Let `F` be the soft threshold. The map `f ↦ E f(F(·) + ξ)` keeps the class of functions that
increase with `|x|` (reflection of the Gaussian density at the middle of two centres). Such a function has its smallest value at `0`, so
`E f(X_j)` does not decrease in `j`. Take `f(x) = x²`. From `F(x)² ≤ x² - |x| + 1/4` we get
`0 ≤ E X_{j+1}² - E X_j² ≤ v + 1/4 - E|X_j|`.

*The test.* The distinguished client has constant gradients, so its mean grows as `m/(2N)` with the changed record and stays `0` without
it, and its variance is at most `m (v + 1/4)`. The other `K - 1` clients add at most `(K - 1)(v + 1/4)` to the first absolute moment of the
sum. The event is "the sum is above `m/(4N)`". Markov and Chebyshev bound both errors by `r`.

*Where the printed argument needs more.* Appendix A.2, Step 2, equation (21) divides the local Rényi cost by the number of participating
clients. Disjoint data sets alone give a parallel-composition bound, and this bound has no such factor. The Gaussian noise of the LAST
step of each client stays in the scalar sum. But adaptive gradients can strongly reduce the effect of the earlier noises. So the sum does
not always have the full noise of all steps of all clients. The counterexample excludes the stated uniform variance scaling for an
observer of the final factors.

## The reduction from the final LoRA factors (a written argument, not in Lean)

1. Take a dimension `d_l ≥ 2`, `r = α = γ = 1` (each one separately), `A⁰ = e₁ᵀ`, `B⁰ = 0`, `W₀ = 0` and no oversketching (`p = 0`). `A` is
   fixed in the private local round. The local weight matrix is `W = W₀ + (α/r) B A = B e₁ᵀ`, so `W₁₁ = B₁`. This step needs `α/r = 1`; the
   condition `γ α/r = 1` alone is not sufficient.
2. A record with the scalar loss `ℓ` has the loss `W ↦ ℓ(W₁₁)`. Its full gradient is `ℓ'(B₁) E₁₁`, with a Frobenius norm of at most `1/2`.
   So the clipping at `1` changes nothing.
3. Equation (7) of the paper subtracts the noisy gradient multiplied by `Aᵀ`. So the first coordinate of `B` follows
   `B₁ - ℓ'(B₁) - Z₁₁` in each step. A centred Gaussian and its negative have the same law, so this is `lsaStep`. The other coordinates
   of `B` have no effect on `B₁`.
4. Let `b_k` be the column of client `k` and `b = Σ_k b_k`. The first sketch is `b (e₁ᵀ Ω)`. For a Gaussian sketch `Ω`, independent of the
   local randomness, the scalar `e₁ᵀ Ω` is almost surely not `0`.
5. For `b ≠ 0`, the thin QR step gives a unit vector `Q` in the direction of `b`, so `Q Qᵀ b = b`. For `b = 0`, this identity is true for each
   unit vector that completes the QR step. The identity `⟨q, b⟩ q = b` is the part in Lean (`rankOne_reconstruction`).
6. The second aggregate is `e₁ bᵀ Q`. After the transposition, the SVD gets `Qᵀ b e₁ᵀ`. The rank of this matrix is at most one, so the
   rank-one SVD returns it exactly. Then `B¹ A¹ = Q Qᵀ b e₁ᵀ = b e₁ᵀ`.
7. So the first entry of the final product `B¹ A¹` is the sum of the final scalar values, which has the law `fedAggregate`. If the server
   averages, this entry is a known multiple of the sum.

The Gaussian sketch, the QR step, the SVD and the law of the final factors are not in Lean.

## Modelling choices

Theorem 1 and Algorithm 1 leave some details open. The table gives our explicit choices for the private branch of Algorithm 1. The
classification is that of the audit report, Section 4.2.

| Choice | Relation to the paper |
|---|---|
| Replacement of one record of one client; fixed numbers of clients and records | COMPATIBLE with Definition 1. This is a reading: the definition also uses words about presence and absence. |
| Disjoint data sets of the clients | USED in Appendix A.2. Here different clients have different record positions. |
| The private branch; `A` is fixed in the local round | EXPLICIT (Algorithm 1, Section 3.2) |
| Rank one; each dimension `d_l ≥ 2` | PERMITTED by Theorem 1 |
| `A⁰ = e₁ᵀ`, `B⁰ = 0`, `W₀ = 0` | PERMITTED. Algorithm 1 gives no law for the initial values. |
| `r = α = γ = 1` | PERMITTED |
| All clients selected, one communication round | PERMITTED (no strict restriction in Theorem 1) |
| One uniform record in each step | A READING as sampling with a fixed size. Algorithm 1 does not fully specify the sampling law. |
| Independent draws in different steps and clients | AN ASSUMPTION of the model, compatible with the local procedure |
| Fresh independent Gaussian noise in each step | NECESSARY for the reduction |
| Gradients in `[-1/2, 1/2]` | PERMITTED. The sensitivity `1` is attained in this class. The changed record of the many-step example changes a gradient by `1/2`. |
| No oversketching, `p = 0` | PERMITTED, and used in Section 5.3 of the paper |
| A Gaussian sketch | SPECIFIED in the analysis of the aggregation. Algorithm 1 only says that a projection is generated. |
| Sum of the clients | EXPLICIT in Algorithm 1. Other passages use averages. A known scale does not change the test. |
| The observer sees only the final factors | EXPLICIT in Theorem 1 |
| The training configurations that the paper reports | DIFFERENT losses, ranks, sample sizes and schedules |

## Verdicts for each version

All verdicts "fails" are for the reading "one positive constant `C₀` is sufficient for all parameters". For the final factors they
also use the written reduction above.

| Version and example | Verdict |
|---|---|
| v1, Theorem 1, one client and one local step, `ε = 1` | The guarantee as printed FAILS for these parameters |
| v1, Theorem 1, many local steps, with the cited conditions of small sampling and high privacy | The guarantee as printed FAILS for these parameters, for an observer of the final factors |
| v1, the observer sees the individual client messages | DEPENDS ON A READING (a stronger observer than in Theorem 1) |
| v1, one local step, all clients, independent full-batch Gaussian noise | NO FAILURE (the gain `1/K` is valid) |
| NeurIPS 2025 text | NO VERDICT (the audit report read only the abstract, and not the full text) |

## Which statements stay valid

* Fix a common previous history. With disjoint data sets of the clients, the privacy cost of the joint private output of the clients is
  at most the largest local cost. The later aggregation is post-processing.
* If each client adds fresh independent noise `N(0, σ² I)` one time, after its last use of the data, the sum of `K` clients has the noise
  variance `K σ²`. For an observer of this sum only, the gain `1/K` in the variance for each client is valid. The case of one local step is
  `fedAggregate_one_gdp`.
* The joint output of the two sketches is post-processing of the private local factors, the previous state and public information. This is
  also true although the second sketch depends on the first sketch.

## Limits

The constants are for a proof and not for practice: the smallest `n` is `50000`. The lower bound `hockeyStick_fedAggregate_ge` is not
sharp. The file has no statement about the utility results of the paper and no statement about its public code. In `FedAlg` the clients
run one after the other. For a parallel program, each client must read and change only its own part of the state (not in Lean).

## Earlier work: PARTLY KNOWN

* The objection to the division by the number of clients: PARTLY KNOWN. A public machine review of the paper on the site Pith (6 August
  2026) questions equation (21) and says that disjoint data sets alone do not give this division. It also discusses the difference between
  an observer of the individual messages and an observer of the aggregate. The audit report found no explicit lower bound for the final
  factors there. (Some passages say that the costs of the clients must be added. For disjoint data sets the parallel bound is the largest
  local cost.)
* Related joint noise scaling: "Differentially Private Federated Learning on Heterogeneous Data", arXiv 2111.09278v3 (5 January 2023),
  Theorem 4.1. Its calibration has a lower bound on the standard deviation and a privacy conclusion of the order `O(ε)`, so its statement
  is different from the FedASK expression. Its Assumption 1 is the source of the high-privacy conditions above.
* Several private local steps and the release of the aggregate: "On Using Secure Aggregation in Differentially Private Federated Learning
  with Multiple Local Steps", arXiv 2407.19286v2 (24 March 2025), Theorems 4.6 and 4.7. They are about sum-dominating mechanisms and
  auxiliary local states.
* This file gives no verdict on the theorems of these two papers. For Theorem 4.6 of the second paper see `Sampling/MergedLocalModels.lean`.
* The objection that several local steps with secure aggregation can violate the sequential assumption of the accountant is KNOWN:
  arXiv 2101.11693 (2021), Section 2. That source has no lower bound.
* NOT FOUND: the explicit construction with bounded gradients and its lower bound for the final factors. The reports also checked parts of
  five later papers and found no such counterexample there: SeFoRA (arXiv 2608.10144v1), FedGSA (arXiv 2608.03267v1), "From Bilinear to
  Linear" (arXiv 2609.26091v1), "Stable-Plastic Subspace Construction" (arXiv 2610.17904v1) and "On the Observability of Heterogeneous
  Federated LoRA" (arXiv 2612.17976v2).

Difference from the referee report. In the one-step example the report uses the gradients `0` and `-1`. This file uses `1/2` and `-1/2`, so
that each record is a `LocalLoss`. The two scalar experiments differ by a known translation.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.LocalSteps

/-! ### The model: records, one local step, the local run, the aggregate -/

/-- **A record** of the scalar model: a continuously differentiable loss of the observed coordinate, with its
derivative in `[-1/2, 1/2]`. In the rank-one reduction the loss of a record is `W ↦ ℓ (W₁₁)`, so the full-matrix
gradient is `ℓ' (W₁₁) E₁₁` and its Frobenius norm is at most `1/2`. The replacement of a record changes the gradient by
at most `1` (`abs_grad_sub_isGreatest`). This is the sensitivity `C = 1` of the printed theorem. -/
structure LocalLoss where
  /-- The loss of the observed coordinate. -/
  toFun : ℝ → ℝ
  /-- The loss is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 toFun
  /-- The derivative is in `[-1/2, 1/2]`. -/
  bound : ∀ x, |deriv toFun x| ≤ 1 / 2

/-- The gradient (the derivative) of a record. -/
noncomputable def LocalLoss.grad (l : LocalLoss) : ℝ → ℝ := deriv l.toFun

/-- The gradient of a record is continuous. -/
theorem LocalLoss.continuous_grad (l : LocalLoss) : Continuous l.grad :=
  l.contDiff.continuous_deriv le_rfl

/-- The derivative of `x ↦ ∫₀ˣ g` is `g`. -/
theorem deriv_primitive {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (fun x => ∫ t in (0 : ℝ)..x, g t) = g := by
  funext x
  exact hg.deriv_integral g 0 x

/-- The record with a given continuous gradient `g`: the loss is `x ↦ ∫₀ˣ g`. -/
noncomputable def LocalLoss.ofGrad (g : ℝ → ℝ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1 / 2) :
    LocalLoss where
  toFun x := ∫ t in (0 : ℝ)..x, g t
  contDiff := by
    rw [contDiff_one_iff_deriv, deriv_primitive hg]
    exact ⟨fun x => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt, hg⟩
  bound x := by rw [deriv_primitive hg]; exact hb x

/-- The gradient of `ofGrad g` is `g`. -/
@[simp] theorem LocalLoss.grad_ofGrad (g : ℝ → ℝ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1 / 2) :
    (LocalLoss.ofGrad g hg hb).grad = g := deriv_primitive hg

/-- The gradient of the ordinary record: `g(x) = max (-1/2, min (x, 1/2))`. -/
noncomputable def softGrad (x : ℝ) : ℝ := max (-(1 / 2)) (min x (1 / 2))

/-- `softGrad` is continuous. -/
theorem continuous_softGrad : Continuous softGrad := by unfold softGrad; fun_prop

/-- `|softGrad x| ≤ 1/2`. -/
theorem abs_softGrad_le (x : ℝ) : |softGrad x| ≤ 1 / 2 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- A gradient step with `softGrad` is the soft threshold: `x - g(x) = sign(x) (|x| - 1/2)₊`. -/
theorem sub_softGrad (x : ℝ) : x - softGrad x = SignType.sign x * max (|x| - 1 / 2) 0 := by
  unfold softGrad
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h, abs_of_neg h, min_eq_left (by linarith)]
    rcases le_total x (-(1/2)) with h1 | h1
    · rw [max_eq_left h1, max_eq_left (by linarith)]; simp; ring
    · rw [max_eq_right h1, max_eq_right (by linarith)]; simp
  · subst h; norm_num
  · rw [sign_pos h, abs_of_pos h]
    rcases le_total x (1/2) with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith), max_eq_right (by linarith)]; simp
    · rw [min_eq_right h1, max_eq_right (by norm_num), max_eq_left (by linarith)]; simp

/-- The absolute value of the soft threshold. -/
theorem abs_sub_softGrad (x : ℝ) : |x - softGrad x| = max (|x| - 1 / 2) 0 := by
  unfold softGrad
  rcases le_total x (-(1/2)) with h1 | h1
  · rw [min_eq_left (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_total x (1/2) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero,
        max_eq_right (by linarith [abs_le.2 ⟨h1, h2⟩])]
    · rw [min_eq_right h2, max_eq_right (by norm_num), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), max_eq_left (by linarith)]

/-- The energy inequality `F(x)² ≤ x² - |x| + 1/4` for the soft threshold `F`. -/
theorem sq_sub_softGrad_add_abs_le (x : ℝ) : (x - softGrad x) ^ 2 + |x| ≤ x ^ 2 + 1 / 4 := by
  rw [← sq_abs (x - softGrad x), abs_sub_softGrad, ← sq_abs x]
  rcases le_total (|x|) (1/2) with h | h
  · rw [max_eq_right (by linarith)]; nlinarith [sq_nonneg (|x| - 1/2)]
  · rw [max_eq_left (by linarith)]; nlinarith

/-! ### Gaussian smoothing and radially increasing functions -/

/-- `f` is a nondecreasing function of `|x|` (so it is even). -/
def RadialMono (f : ℝ → ℝ≥0∞) : Prop := ∀ x y, |x| ≤ |y| → f x ≤ f y

/-- A radially increasing function is even. -/
theorem RadialMono.even {f : ℝ → ℝ≥0∞} (hf : RadialMono f) (x : ℝ) : f (-x) = f x :=
  le_antisymm (hf _ _ (abs_neg x).le) (hf _ _ (abs_neg x).ge)

/-- The reflection `y ↦ a + b - y` exchanges the densities with the centres `a` and `b`. -/
theorem gaussianPDF_reflect (v : ℝ≥0) (a b y : ℝ) :
    gaussianPDF a v (a + b - y) = gaussianPDF b v y := by
  simp only [gaussianPDF, gaussianPDFReal]
  congr 4
  ring

/-- The density is larger for the nearer centre. -/
theorem gaussianPDF_mono_dist (v : ℝ≥0) {a b y : ℝ} (h : (y - b) ^ 2 ≤ (y - a) ^ 2) :
    gaussianPDF a v y ≤ gaussianPDF b v y := by
  simp only [gaussianPDF, gaussianPDFReal]
  gcongr

/-- The rearrangement inequality for two pairs in `[0, ∞]`. -/
theorem ennreal_rearrange {p p' q q' : ℝ≥0∞} (hp : p ≤ p') (hq : q ≤ q') :
    p * q' + p' * q ≤ p * q + p' * q' := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hp
  calc p * q' + (p + d) * q = p * q + p * q' + d * q := by ring
    _ ≤ p * q + p * q' + d * q' := by gcongr
    _ = p * q + (p + d) * q' := by ring

/-- **Gaussian smoothing keeps radial monotonicity**, for shifts `0 ≤ a ≤ b`. -/
theorem RadialMono.lintegral_shift_le {f : ℝ → ℝ≥0∞} (hf : RadialMono f) (hm : Measurable f)
    (v : ℝ≥0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ z, f (a + z) ∂gaussianReal 0 v ≤ ∫⁻ z, f (b + z) ∂gaussianReal 0 v := by
  have shift : ∀ c : ℝ, ∫⁻ z, f (c + z) ∂gaussianReal 0 v = ∫⁻ y, f y ∂gaussianReal c v := by
    intro c
    rw [← lintegral_map hm (measurable_const_add c), gaussianReal_map_const_add, zero_add]
  rw [shift, shift]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, gaussianReal_zero_var, lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    exact hf _ _ (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)])
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  simp only [Pi.mul_apply]
  -- symmetrise with the reflection `y ↦ a + b - y`
  have sym : ∀ c : ℝ, 2 * ∫⁻ y, gaussianPDF c v y * f y
      = ∫⁻ y, (gaussianPDF c v y * f y + gaussianPDF c v (a + b - y) * f (a + b - y)) := by
    intro c
    have hm' : Measurable fun y => gaussianPDF c v y * f y := (measurable_gaussianPDF _ _).mul hm
    rw [lintegral_add_left hm',
      lintegral_sub_left_eq_self (fun y => gaussianPDF c v y * f y) (a + b), two_mul]
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [sym, sym]
  refine lintegral_mono fun y => ?_
  have e1 := gaussianPDF_reflect v a b y
  have e2 := gaussianPDF_reflect v b a y
  rw [add_comm b a] at e2
  simp only [e1, e2]
  -- the point nearer to `b` has the larger weight for the centre `b`
  rcases le_total (a + b) (2 * y) with h | h
  · have hp : gaussianPDF a v y ≤ gaussianPDF b v y := gaussianPDF_mono_dist v (by nlinarith)
    have hq : f (a + b - y) ≤ f y :=
      hf _ _ (abs_le_abs (by linarith) (by linarith))
    have := ennreal_rearrange hp hq
    rwa [add_comm (gaussianPDF a v y * f (a + b - y))] at this
  · have hp : gaussianPDF b v y ≤ gaussianPDF a v y := gaussianPDF_mono_dist v (by nlinarith)
    have hq : f y ≤ f (a + b - y) := by
      refine hf _ _ ?_
      rw [abs_of_nonneg (a := a + b - y) (by linarith)]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have := ennreal_rearrange hp hq
    rwa [add_comm (gaussianPDF b v y * f (a + b - y))] at this

/-- **Gaussian smoothing keeps the class of radially increasing functions.** -/
theorem RadialMono.lintegral_gaussian {f : ℝ → ℝ≥0∞} (hf : RadialMono f) (hm : Measurable f)
    (v : ℝ≥0) : RadialMono fun x => ∫⁻ z, f (x + z) ∂gaussianReal 0 v := by
  have hneg : ∀ x : ℝ, ∫⁻ z, f (-x + z) ∂gaussianReal 0 v = ∫⁻ z, f (x + z) ∂gaussianReal 0 v := by
    intro x
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [lintegral_map (by fun_prop) measurable_neg]
    refine lintegral_congr fun z => ?_
    rw [← neg_add, hf.even]
  have habs : ∀ x : ℝ, ∫⁻ z, f (x + z) ∂gaussianReal 0 v = ∫⁻ z, f (|x| + z) ∂gaussianReal 0 v := by
    intro x
    rcases abs_choice x with h | h <;> rw [h]
    exact (hneg x).symm
  intro x y hxy
  simp only
  rw [habs x, habs y]
  exact hf.lintegral_shift_le hm v (abs_nonneg x) hxy

/-! ### The kernels -/

/-- The randomness of one local step: a record index with the uniform law on the `N` records of the client (one record
for each step, `q_D = 1/N`), and independent noise `N(0, v)`. For `N = 0` this is the zero measure. -/
noncomputable def lsaNoise (N : ℕ) (v : ℝ≥0) : Measure (Fin N × ℝ) :=
  (uniformOn (Set.univ : Set (Fin N))).prod (gaussianReal 0 v)

/-- **One local step** from the state `x`: draw an index `i` and a noise `z`, go to `x - g_i(x) + z`. This is one
coordinate of the private local update of `B` with a fixed matrix `A` and learning rate `1`. -/
noncomputable def lsaStep {N : ℕ} (v : ℝ≥0) (d : Fin N → LocalLoss) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (lsaNoise N v)).map
    fun p : ℝ × (Fin N × ℝ) => p.1 - (d p.2.1).grad p.1 + p.2.2

/-- **The local run**: the law of the coordinate after `m` local steps from `0`. The steps are adaptive. -/
noncomputable def localRun {N : ℕ} (v : ℝ≥0) (d : Fin N → LocalLoss) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | m + 1 => (localRun v d m).bind (lsaStep v d)

/-- **The aggregate**: the law of the sum of the final coordinates of the `K` clients, after one communication round
with `m` local steps. The clients are independent. The observer sees this sum and nothing else. -/
noncomputable def fedAggregate {K N : ℕ} (v : ℝ≥0) (m : ℕ) (D : Fin K → Fin N → LocalLoss) :
    Measure ℝ :=
  (Measure.pi fun k => localRun v (D k) m).map fun x => ∑ k, x k

variable {N : ℕ}

/-- The randomness of a step is a probability measure for `N ≠ 0`. -/
instance lsaNoise_prob [NeZero N] (v : ℝ≥0) : IsProbabilityMeasure (lsaNoise N v) := by
  unfold lsaNoise; infer_instance

/-- The transition of one local step is measurable. -/
theorem measurable_lsaUpdate (d : Fin N → LocalLoss) :
    Measurable fun p : ℝ × (Fin N × ℝ) => p.1 - (d p.2.1).grad p.1 + p.2.2 := by
  have h : Measurable fun q : Fin N × ℝ => (d q.1).grad q.2 :=
    measurable_from_prod_countable_right fun i => (d i).continuous_grad.measurable
  have h' : Measurable fun p : ℝ × (Fin N × ℝ) => (d p.2.1).grad p.1 :=
    h.comp (measurable_snd.fst.prodMk measurable_fst)
  exact (measurable_fst.sub h').add measurable_snd.snd

/-- One local step is a Markov kernel. -/
instance lsaStep_markov [NeZero N] (v : ℝ≥0) (d : Fin N → LocalLoss) :
    IsMarkovKernel (lsaStep v d) := by
  unfold lsaStep
  exact Kernel.IsMarkovKernel.map _ (measurable_lsaUpdate d)

/-- The law of the local run is a probability measure. -/
instance localRun_prob [NeZero N] (v : ℝ≥0) (d : Fin N → LocalLoss) (m : ℕ) :
    IsProbabilityMeasure (localRun v d m) := by
  induction m with
  | zero => unfold localRun; infer_instance
  | succ m ih => unfold localRun; infer_instance

/-- One step from the state `x`. -/
theorem lsaStep_apply [NeZero N] (v : ℝ≥0) (d : Fin N → LocalLoss) (x : ℝ) :
    lsaStep v d x = (lsaNoise N v).map fun z => x - (d z.1).grad x + z.2 := by
  rw [lsaStep, Kernel.map_apply _ (measurable_lsaUpdate d), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_lsaUpdate d) measurable_prodMk_left]
  rfl

/-- An integral for one step from `x`. -/
theorem lintegral_lsaStep [NeZero N] (v : ℝ≥0) (d : Fin N → LocalLoss) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (x : ℝ) :
    ∫⁻ y, f y ∂lsaStep v d x = ∫⁻ z, f (x - (d z.1).grad x + z.2) ∂lsaNoise N v := by
  rw [lsaStep_apply, lintegral_map hf]
  exact (measurable_lsaUpdate d).comp measurable_prodMk_left

/-- The step with equal records does not depend on the index. -/
theorem lintegral_lsaStep_const [NeZero N] (v : ℝ≥0) (l : LocalLoss) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (x : ℝ) :
    ∫⁻ y, f y ∂lsaStep v (fun _ : Fin N => l) x
      = ∫⁻ z, f (x - l.grad x + z) ∂gaussianReal 0 v := by
  rw [lintegral_lsaStep v _ hf]
  have h : (lsaNoise N v).map Prod.snd = gaussianReal 0 v := by
    rw [lsaNoise, Measure.map_snd_prod, measure_univ, one_smul]
  rw [← h, lintegral_map (by fun_prop) measurable_snd]

/-- An integral for `m + 1` steps. -/
theorem lintegral_localRun_succ (v : ℝ≥0) (d : Fin N → LocalLoss) (m : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂localRun v d (m + 1) = ∫⁻ x, ∫⁻ y, f y ∂lsaStep v d x ∂localRun v d m := by
  rw [localRun, Measure.lintegral_bind (lsaStep v d).aemeasurable hf.aemeasurable]

/-! ### An ordinary client forgets its noise -/

/-- The ordinary record: the loss with the gradient `softGrad`. See `softLoss_eq` for the formula. -/
noncomputable def softLoss : LocalLoss := .ofGrad softGrad continuous_softGrad abs_softGrad_le

/-- For `x ≥ 0` the integral of `softGrad` is `x²/2` up to `1/2`, then `x/2 - 1/8`. -/
theorem integral_softGrad_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, softGrad t = if x ≤ 1 / 2 then x ^ 2 / 2 else x / 2 - 1 / 8 := by
  have small : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → ∫ t in (0 : ℝ)..y, softGrad t = y ^ 2 / 2 := by
    intro y h0 h1
    rw [intervalIntegral.integral_congr (g := fun t => t), integral_id]
    · ring
    · intro t ht
      rw [Set.uIcc_of_le h0] at ht
      simp only [softGrad]
      rw [min_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
  split_ifs with h
  · exact small x hx h
  · have h' : 1 / 2 ≤ x := (not_le.1 h).le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_softGrad.intervalIntegrable 0 (1 / 2))
      (continuous_softGrad.intervalIntegrable (1 / 2) x), small _ (by norm_num) le_rfl,
      intervalIntegral.integral_congr (g := fun _ => 1 / 2), intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; ring
    · intro t ht
      rw [Set.uIcc_of_le h'] at ht
      simp only [softGrad]
      rw [min_eq_right ht.1, max_eq_right (by norm_num)]

/-- **The loss of an ordinary record**: `x²/2` for `|x| ≤ 1/2` and `|x|/2 - 1/8` for `|x| > 1/2`. -/
theorem softLoss_eq (x : ℝ) :
    softLoss.toFun x = if |x| ≤ 1 / 2 then x ^ 2 / 2 else |x| / 2 - 1 / 8 := by
  change ∫ t in (0 : ℝ)..x, softGrad t = _
  have key : ∫ t in (0 : ℝ)..x, softGrad t = ∫ t in (0 : ℝ)..|x|, softGrad t := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · have e : ∀ t, softGrad (-t) = -softGrad t := by
        intro t
        unfold softGrad
        rcases le_total t (-(1 / 2)) with h1 | h1
        · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_left h1,
            max_eq_right (by norm_num)]; ring
        · rcases le_total t (1 / 2) with h2 | h2
          · rw [min_eq_left (by linarith), min_eq_left h2, max_eq_right (by linarith),
              max_eq_right h1]
          · rw [min_eq_left (by linarith), min_eq_right h2, max_eq_left (by linarith),
              max_eq_right (by norm_num)]
      have h1 : ∫ t in (0 : ℝ)..(-x), softGrad (-t) = ∫ t in (-(-x))..(-0), softGrad t :=
        intervalIntegral.integral_comp_neg softGrad
      have h2 : ∫ t in (0 : ℝ)..(-x), softGrad (-t) = -∫ t in (0 : ℝ)..(-x), softGrad t := by
        rw [← intervalIntegral.integral_neg]
        simp only [e]
      rw [h2, neg_neg, neg_zero, intervalIntegral.integral_symm 0 x] at h1
      rw [abs_of_nonpos h]
      exact (neg_inj.1 h1).symm
  rw [key, integral_softGrad_of_nonneg (abs_nonneg x), sq_abs]

/-- The transition operator of an ordinary client: `f ↦ (x ↦ E f(F(x) + ξ))` with the soft threshold `F`. -/
noncomputable def softOp (v : ℝ≥0) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, f (x - softGrad x + z) ∂gaussianReal 0 v

/-- The operator keeps measurability. -/
theorem measurable_softOp (v : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (softOp v f) := by
  have h : Measurable fun p : ℝ × ℝ => f (p.1 - softGrad p.1 + p.2) :=
    hf.comp ((measurable_fst.sub (continuous_softGrad.measurable.comp measurable_fst)).add
      measurable_snd)
  exact h.lintegral_prod_right'

/-- The operator keeps the class of radially increasing functions. -/
theorem RadialMono.softOp {f : ℝ → ℝ≥0∞} (hf : RadialMono f) (hm : Measurable f) (v : ℝ≥0) :
    RadialMono (softOp v f) := by
  intro x y hxy
  refine hf.lintegral_gaussian hm v _ _ ?_
  rw [abs_sub_softGrad, abs_sub_softGrad]
  gcongr

/-- One more step is one application of the operator. -/
theorem lintegral_softRun_succ [NeZero N] (v : ℝ≥0) (m : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂localRun v (fun _ : Fin N => softLoss) (m + 1)
      = ∫⁻ x, softOp v f x ∂localRun v (fun _ : Fin N => softLoss) m := by
  rw [lintegral_localRun_succ v _ m hf]
  refine lintegral_congr fun x => ?_
  rw [lintegral_lsaStep_const v softLoss hf x]
  simp [softOp, softLoss]

/-- The run is the iterated operator at `0`. -/
theorem lintegral_softRun_eq_iterate [NeZero N] (v : ℝ≥0) (m : ℕ) : ∀ {f : ℝ → ℝ≥0∞},
    Measurable f → ∫⁻ y, f y ∂localRun v (fun _ : Fin N => softLoss) m = (softOp v)^[m] f 0 := by
  induction m with
  | zero => intro f hf; simp [localRun, lintegral_dirac' _ hf]
  | succ m ih =>
    intro f hf
    rw [lintegral_softRun_succ v m hf, ih (measurable_softOp v hf), Function.iterate_succ_apply]

/-- **Stochastic monotonicity in time**: `E f(X_m) ≤ E f(X_{m+1})` for each radially increasing `f`. -/
theorem lintegral_softRun_mono [NeZero N] (v : ℝ≥0) (m : ℕ) {f : ℝ → ℝ≥0∞} (hf : RadialMono f)
    (hm : Measurable f) :
    ∫⁻ y, f y ∂localRun v (fun _ : Fin N => softLoss) m
      ≤ ∫⁻ y, f y ∂localRun v (fun _ : Fin N => softLoss) (m + 1) := by
  rw [lintegral_softRun_eq_iterate v m hm, lintegral_softRun_eq_iterate v (m + 1) hm,
    Function.iterate_succ_apply']
  have key : ∀ k : ℕ, RadialMono ((softOp v)^[k] f) ∧ Measurable ((softOp v)^[k] f) := by
    intro k
    induction k with
    | zero => exact ⟨hf, hm⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.softOp ih.2 v, measurable_softOp v ih.2⟩
  set F := (softOp v)^[m] f
  calc F 0 = ∫⁻ _, F 0 ∂gaussianReal 0 v := by simp
    _ ≤ ∫⁻ z, F (0 - softGrad 0 + z) ∂gaussianReal 0 v :=
        lintegral_mono fun z => (key m).1 _ _ (by simp)

/-- The second moment of `N(a, v)` is `a² + v`. -/
theorem lintegral_sq_add_gaussian (v : ℝ≥0) (a : ℝ) :
    ∫⁻ z, ENNReal.ofReal ((a + z) ^ 2) ∂gaussianReal 0 v = ENNReal.ofReal (a ^ 2 + v) := by
  have hL : MemLp (fun z : ℝ => a + z) 2 (gaussianReal 0 v) :=
    (memLp_const a).add (memLp_id_gaussianReal 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (ae_of_all _ fun z => sq_nonneg _)]
  congr 1
  have h := variance_eq_sub hL
  have h1 : Var[fun z : ℝ => a + z; gaussianReal 0 v] = v := by
    rw [variance_const_add (by fun_prop)]
    exact variance_id_gaussianReal
  have h2 : ∫ z, (a + z) ∂gaussianReal 0 v = a := by
    have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [integral_add (integrable_const _) hi, integral_id_gaussianReal]
    simp
  rw [h1, h2] at h
  simp only [Pi.pow_apply] at h
  linarith

/-- The recurrence of the second moments: `E X_{m+1}² + E|X_m| ≤ E X_m² + v + 1/4`. -/
theorem softRun_energy [NeZero N] (v : ℝ≥0) (m : ℕ) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂localRun v (fun _ : Fin N => softLoss) (m + 1)
        + ∫⁻ y, ENNReal.ofReal |y| ∂localRun v (fun _ : Fin N => softLoss) m
      ≤ ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂localRun v (fun _ : Fin N => softLoss) m
        + ENNReal.ofReal (v + 1 / 4) := by
  rw [lintegral_softRun_succ v m (by fun_prop), ← lintegral_add_right _ (by fun_prop)]
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal (y ^ 2) + ENNReal.ofReal (v + 1 / 4))
        ∂localRun v (fun _ : Fin N => softLoss) m := by
        refine lintegral_mono fun y => ?_
        rw [softOp, lintegral_sq_add_gaussian, ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith [sq_sub_softGrad_add_abs_le y])
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

/-- The second moments are finite. -/
theorem softRun_sq_ne_top [NeZero N] (v : ℝ≥0) (m : ℕ) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂localRun v (fun _ : Fin N => softLoss) m ≠ ⊤ := by
  induction m with
  | zero => simp [localRun, lintegral_dirac' _ (show Measurable fun y : ℝ => ENNReal.ofReal (y ^ 2)
      by fun_prop)]
  | succ m ih =>
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, ENNReal.ofReal_ne_top⟩)
      (le_self_add.trans (softRun_energy v m))

/-- **The absolute moment of an ordinary client is bounded uniformly in the number of local steps**:
`E|X_m| ≤ v + 1/4`. Here `X_m` is the final coordinate of a client whose records all have the loss `softLoss`. -/
theorem lintegral_abs_softRun_le [NeZero N] (v : ℝ≥0) (m : ℕ) :
    ∫⁻ y, ENNReal.ofReal |y| ∂localRun v (fun _ : Fin N => softLoss) m
      ≤ ENNReal.ofReal (v + 1 / 4) := by
  have hr : RadialMono fun y : ℝ => ENNReal.ofReal (y ^ 2) := fun x y h =>
    ENNReal.ofReal_le_ofReal (sq_le_sq.2 h)
  have h1 := lintegral_softRun_mono (N := N) v m hr (by fun_prop)
  have h2 := softRun_energy (N := N) v m
  have h3 := (add_le_add_left h1 _).trans h2
  exact (ENNReal.add_le_add_iff_left (softRun_sq_ne_top v m)).1 h3

/-! ### The distinguished client -/

/-- The record with the linear loss `x ↦ c x` (constant gradient `c`). -/
noncomputable def linLoss (c : ℝ) (hc : |c| ≤ 1 / 2) : LocalLoss :=
  .ofGrad (fun _ => c) continuous_const fun _ => hc

/-- The law after one more step is the image of the product of the state and the randomness. -/
theorem bind_lsaStep [NeZero N] (v : ℝ≥0) (d : Fin N → LocalLoss) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    μ.bind (lsaStep v d)
      = (μ.prod (lsaNoise N v)).map fun p => p.1 - (d p.2.1).grad p.1 + p.2.2 := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_bind (lsaStep v d).aemeasurable hf.aemeasurable,
    lintegral_map hf (measurable_lsaUpdate d),
    lintegral_prod (fun p : ℝ × (Fin N × ℝ) => f (p.1 - (d p.2.1).grad p.1 + p.2.2))
      (hf.comp (measurable_lsaUpdate d)).aemeasurable]
  exact lintegral_congr fun x => lintegral_lsaStep v d hf x

/-- A client whose records have constant gradients `-c i`: after `m` steps the mean is `m E c_I`, and the variance is at
most `m (v + 1/4)`. -/
theorem linRun_moments [NeZero N] (v : ℝ≥0) (d : Fin N → LocalLoss) (c : Fin N → ℝ)
    (hc : ∀ i, |c i| ≤ 1 / 2) (hd : ∀ i x, (d i).grad x = -c i) (m : ℕ) :
    MemLp id 2 (localRun v d m) ∧
      ∫ x, id x ∂localRun v d m = m * ∫ i, c i ∂uniformOn (Set.univ : Set (Fin N)) ∧
      Var[id; localRun v d m] ≤ m * (v + 1 / 4) := by
  set U := uniformOn (Set.univ : Set (Fin N)) with hU
  have cm : Measurable c := measurable_of_finite c
  -- the increment `W = c_I + ξ`
  have hcL : MemLp c 2 U := MemLp.of_bound cm.aestronglyMeasurable (1 / 2) (ae_of_all _ hc)
  have hξL : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hc1 : MemLp (fun z : Fin N × ℝ => c z.1) 2 (lsaNoise N v) := hcL.comp_fst _
  have hx1 : MemLp (fun z : Fin N × ℝ => id z.2) 2 (lsaNoise N v) := hξL.comp_snd _
  have hW : MemLp (fun z : Fin N × ℝ => c z.1 + id z.2) 2 (lsaNoise N v) := hc1.add hx1
  have hWm : ∫ z, (c z.1 + id z.2) ∂lsaNoise N v = ∫ i, c i ∂U := by
    rw [integral_add (hc1.integrable one_le_two) (hx1.integrable one_le_two), lsaNoise,
      integral_fun_fst (μ := U) (ν := gaussianReal 0 v) c,
      integral_fun_snd (μ := U) (ν := gaussianReal 0 v) id]
    simp [integral_id_gaussianReal]
  have hWv : Var[fun z : Fin N × ℝ => c z.1 + id z.2; lsaNoise N v] ≤ v + 1 / 4 := by
    have hi : IndepFun (fun z : Fin N × ℝ => c z.1) (fun z : Fin N × ℝ => id z.2)
        (lsaNoise N v) := indepFun_prod cm measurable_id
    have h := hi.variance_add hc1 hx1
    have e1 : Var[fun z : Fin N × ℝ => c z.1; lsaNoise N v] = Var[c; U] := by
      have : U = (lsaNoise N v).map Prod.fst := by simp [lsaNoise, hU]
      rw [this, variance_map cm.aemeasurable measurable_fst.aemeasurable]; rfl
    have e2 : Var[fun z : Fin N × ℝ => id z.2; lsaNoise N v] = v := by
      have : gaussianReal 0 v = (lsaNoise N v).map Prod.snd := by simp [lsaNoise]
      rw [← variance_id_gaussianReal (μ := 0) (v := v), this,
        variance_map measurable_id.aemeasurable measurable_snd.aemeasurable]; rfl
    have e3 : Var[c; U] ≤ 1 / 4 := by
      have := variance_le_sq_of_bounded (μ := U) (X := c) (a := -(1/2)) (b := 1/2)
        (ae_of_all _ fun i => abs_le.1 (hc i)) cm.aemeasurable
      norm_num at this ⊢
      exact this
    change Var[(fun z : Fin N × ℝ => c z.1) + (fun z : Fin N × ℝ => id z.2); lsaNoise N v] ≤ _
    rw [h, e1, e2]
    linarith
  induction m with
  | zero =>
    refine ⟨MemLp.of_bound aestronglyMeasurable_id 0 ?_, by simp [localRun], by simp [localRun]⟩
    rw [localRun, ae_dirac_eq]
    exact (norm_zero (E := ℝ)).le
  | succ m ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    set μ := localRun v d m
    set W : Fin N × ℝ → ℝ := fun z => c z.1 + id z.2 with hWdef
    have Wm : Measurable W := (cm.comp measurable_fst).add (measurable_id.comp measurable_snd)
    have hlaw : localRun v d (m + 1) = (μ.prod (lsaNoise N v)).map fun p => id p.1 + W p.2 := by
      rw [localRun, bind_lsaStep]
      congr 1
      funext p
      rw [hd]
      simp only [hWdef, id]
      ring
    have hL1 : MemLp (fun p : ℝ × (Fin N × ℝ) => id p.1) 2 (μ.prod (lsaNoise N v)) :=
      ih1.comp_fst _
    have hL2 : MemLp (fun p : ℝ × (Fin N × ℝ) => W p.2) 2 (μ.prod (lsaNoise N v)) :=
      hW.comp_snd _
    have hm : Measurable fun p : ℝ × (Fin N × ℝ) => id p.1 + W p.2 :=
      (measurable_id.comp measurable_fst).add (Wm.comp measurable_snd)
    refine ⟨?_, ?_, ?_⟩
    · rw [hlaw, memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable]
      exact hL1.add hL2
    · rw [hlaw, integral_map hm.aemeasurable aestronglyMeasurable_id]
      change ∫ p : ℝ × (Fin N × ℝ), (id p.1 + W p.2) ∂μ.prod (lsaNoise N v) = _
      rw [integral_add (hL1.integrable one_le_two) (hL2.integrable one_le_two),
        integral_fun_fst (μ := μ) (ν := lsaNoise N v) id,
        integral_fun_snd (μ := μ) (ν := lsaNoise N v) W, hWm]
      simp only [ih2, probReal_univ, one_smul]
      push_cast
      ring
    · have hi : IndepFun (fun p : ℝ × (Fin N × ℝ) => id p.1) (fun p : ℝ × (Fin N × ℝ) => W p.2)
          (μ.prod (lsaNoise N v)) := indepFun_prod measurable_id Wm
      have h := hi.variance_add hL1 hL2
      have e1 : Var[fun p : ℝ × (Fin N × ℝ) => id p.1; μ.prod (lsaNoise N v)] = Var[id; μ] := by
        have : μ = (μ.prod (lsaNoise N v)).map Prod.fst := by simp
        conv_rhs => rw [this]
        rw [variance_map measurable_id.aemeasurable measurable_fst.aemeasurable]; rfl
      have e2 : Var[fun p : ℝ × (Fin N × ℝ) => W p.2; μ.prod (lsaNoise N v)]
          = Var[W; lsaNoise N v] := by
        have : lsaNoise N v = (μ.prod (lsaNoise N v)).map Prod.snd := by simp
        conv_rhs => rw [this]
        rw [variance_map Wm.aemeasurable measurable_snd.aemeasurable]; rfl
      rw [hlaw, variance_map measurable_id.aemeasurable hm.aemeasurable]
      change Var[(fun p : ℝ × (Fin N × ℝ) => id p.1) + (fun p : ℝ × (Fin N × ℝ) => W p.2);
        μ.prod (lsaNoise N v)] ≤ _
      rw [h, e1, e2]
      push_cast
      linarith

/-! ### Deviation of the aggregate -/

/-- **Deviation of the sum.** One distinguished coordinate with mean `t` and variance at most `V`; the other `K - 1`
coordinates with first absolute moment at most `B`. Markov and Chebyshev at the distance `s` give the bound. -/
theorem pi_sum_deviation {K : ℕ} (μ : Fin K → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    (k₀ : Fin K) {t s B V : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (h1 : ∀ k, k ≠ k₀ → ∫⁻ y, ENNReal.ofReal |y| ∂μ k ≤ ENNReal.ofReal B)
    (hL : MemLp id 2 (μ k₀)) (hmean : ∫ x, id x ∂μ k₀ = t) (hvar : Var[id; μ k₀] ≤ V) :
    (Measure.pi μ) {x | 2 * s ≤ |∑ k, x k - t|}
      ≤ ENNReal.ofReal ((K - 1) * B / s + V / s ^ 2) := by
  classical
  have hV : 0 ≤ V := (variance_nonneg _ _).trans hvar
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast (Fin.pos k₀)
  set O := Finset.univ.erase k₀ with hO
  -- the ordinary clients: Markov
  have hU : (Measure.pi μ) {x | s ≤ |∑ k ∈ O, x k|} ≤ ENNReal.ofReal ((K - 1) * B / s) := by
    have hm : Measurable fun x : Fin K → ℝ => ENNReal.ofReal |∑ k ∈ O, x k| := by fun_prop
    have hint : ∫⁻ x, ENNReal.ofReal |∑ k ∈ O, x k| ∂Measure.pi μ
        ≤ ENNReal.ofReal ((K - 1) * B) := by
      calc _ ≤ ∫⁻ x, ∑ k ∈ O, ENNReal.ofReal |x k| ∂Measure.pi μ := by
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => abs_nonneg _]
            exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ k ∈ O, ∫⁻ x, ENNReal.ofReal |x k| ∂Measure.pi μ :=
            lintegral_finsetSum _ fun k _ => by fun_prop
        _ ≤ ∑ k ∈ O, ENNReal.ofReal B := by
            refine Finset.sum_le_sum fun k hk => ?_
            refine le_trans (le_of_eq ?_) (h1 k (Finset.ne_of_mem_erase hk))
            exact (measurePreserving_eval μ k).lintegral_comp
              (f := fun y : ℝ => ENNReal.ofReal |y|) (by fun_prop)
        _ = ENNReal.ofReal ((K - 1) * B) := by
            rw [Finset.sum_const, hO, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by linarith),
              ← Nat.cast_pred (Fin.pos k₀), ENNReal.ofReal_natCast]
    calc _ = (Measure.pi μ) {x | ENNReal.ofReal s ≤ ENNReal.ofReal |∑ k ∈ O, x k|} := by
          congr 1
          ext x
          exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
      _ ≤ (∫⁻ x, ENNReal.ofReal |∑ k ∈ O, x k| ∂Measure.pi μ) / ENNReal.ofReal s :=
          meas_ge_le_lintegral_div hm.aemeasurable (by simpa using hs) ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((K - 1) * B) / ENNReal.ofReal s := by gcongr
      _ = _ := (ENNReal.ofReal_div_of_pos hs).symm
  -- the distinguished client: Chebyshev
  have hY : (Measure.pi μ) {x | s ≤ |x k₀ - t|} ≤ ENNReal.ofReal (V / s ^ 2) := by
    have e : (Measure.pi μ) {x | s ≤ |x k₀ - t|} = μ k₀ {y | s ≤ |id y - ∫ x, id x ∂μ k₀|} := by
      rw [hmean]
      exact (measurePreserving_eval μ k₀).measure_preimage
        (s := {y : ℝ | s ≤ |id y - t|})
        (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet
    rw [e]
    refine (meas_ge_le_variance_div_sq hL hs).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  calc _ ≤ (Measure.pi μ) ({x | s ≤ |∑ k ∈ O, x k|} ∪ {x | s ≤ |x k₀ - t|}) := by
        refine measure_mono fun x hx => ?_
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hx
        have e : ∑ k, x k - t = ∑ k ∈ O, x k + (x k₀ - t) := by
          rw [hO, ← Finset.sum_erase_add _ _ (Finset.mem_univ k₀)]; ring
        rw [e] at hx
        linarith [abs_add_le (∑ k ∈ O, x k) (x k₀ - t)]
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((K - 1) * B / s) + ENNReal.ofReal (V / s ^ 2) := add_le_add hU hY
    _ = _ := (ENNReal.ofReal_add (div_nonneg (mul_nonneg (by linarith) hB) hs.le)
        (by positivity)).symm

/-! ### The lower bound on the hockey-stick divergence -/

/-- **The two data sets.** Client `0` is the distinguished client: all its records have the loss `0`, but in the data
set `b = true` its record `0` has the loss `x ↦ -x/2`. All records of all other clients have the loss `softLoss`. The two
data sets differ in one record of one client (`fedAdj_lsaData`). -/
noncomputable def lsaData (K N : ℕ) (b : Bool) : Fin K → Fin N → LocalLoss := fun k i =>
  if k.val = 0 then
    if i.val = 0 ∧ b = true then linLoss (-(1 / 2)) (by norm_num) else linLoss 0 (by norm_num)
  else softLoss

/-- The negative gradient of the records of the distinguished client. -/
noncomputable def lsaShift (N : ℕ) (b : Bool) (i : Fin N) : ℝ :=
  if i.val = 0 ∧ b = true then 1 / 2 else 0

/-- The mean of the negative gradient of a random record of the distinguished client. -/
theorem integral_lsaShift [NeZero N] (b : Bool) :
    ∫ i, lsaShift N b i ∂uniformOn (Set.univ : Set (Fin N)) = if b then 1 / (2 * N : ℝ) else 0 := by
  have h : lsaShift N b = Set.indicator {(0 : Fin N)} fun _ => if b then (1 / 2 : ℝ) else 0 := by
    funext i
    by_cases hi : i = 0
    · subst hi; cases b <;> simp [lsaShift]
    · have : i.val ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
      simp [lsaShift, hi, this]
  rw [h, integral_indicator_const _ (measurableSet_singleton _), measureReal_def, uniformOn_univ]
  cases b <;> simp

/-- The bound for each of the two error probabilities of the threshold test:
`(K - 1)(v + 1/4)(8N/m) + m (v + 1/4)(8N/m)²`. -/
noncomputable def lsaErr (K N m : ℕ) (v : ℝ) : ℝ :=
  (K - 1) * (v + 1 / 4) * (8 * N / m) + m * (v + 1 / 4) * (8 * N / m) ^ 2

/-- Under each data set, the probability that the aggregate is at the distance `m/(4N)` or more from its centre
(`m/(2N)` with the changed record, `0` without it) is at most `lsaErr`. -/
theorem fedAggregate_deviation {K m : ℕ} [NeZero N] (hK : 0 < K) (hm : 0 < m) (v : ℝ≥0) (b : Bool) :
    fedAggregate v m (lsaData K N b)
        {y | (m : ℝ) / (4 * N) ≤ |y - if b then (m : ℝ) / (2 * N) else 0|}
      ≤ ENNReal.ofReal (lsaErr K N m v) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : (0 : ℝ) < m / (8 * N) := by positivity
  rw [fedAggregate, Measure.map_apply (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop))]
  have hcl : ∀ i, |lsaShift N b i| ≤ 1 / 2 := by
    intro i; unfold lsaShift; split_ifs <;> norm_num
  have hd : ∀ i x, (lsaData K N b ⟨0, hK⟩ i).grad x = -lsaShift N b i := by
    intro i x; simp only [lsaData, lsaShift, ite_true]
    split_ifs <;> simp [linLoss]
  obtain ⟨h1, h2, h3⟩ := linRun_moments v (lsaData K N b ⟨0, hK⟩) (lsaShift N b) hcl hd m
  have hmean : ∫ x, id x ∂localRun v (lsaData K N b ⟨0, hK⟩) m
      = if b then (m : ℝ) / (2 * N) else 0 := by
    rw [h2, integral_lsaShift]; cases b <;> simp; ring
  have hord : ∀ k : Fin K, k ≠ ⟨0, hK⟩ → ∫⁻ y, ENNReal.ofReal |y| ∂localRun v (lsaData K N b k) m
      ≤ ENNReal.ofReal (v + 1 / 4) := by
    intro k hk
    have : lsaData K N b k = fun _ => softLoss := by
      funext i
      have : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [lsaData, this]
    rw [this]
    exact lintegral_abs_softRun_le v m
  have h := pi_sum_deviation (fun k => localRun v (lsaData K N b k) m) ⟨0, hK⟩ hs
    (by positivity) hord h1 hmean h3
  refine le_trans (le_of_eq ?_) (h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [show 2 * ((m : ℝ) / (8 * N)) = m / (4 * N) by ring]
  · unfold lsaErr; field_simp

/-- An event test gives a lower bound on the hockey-stick divergence. -/
theorem le_hockeyStick_of_errors {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r)
    (h1 : P Sᶜ ≤ ENNReal.ofReal r) (h2 : Q S ≤ ENNReal.ofReal r) (ε : ℝ) :
    ENNReal.ofReal (1 - (1 + Real.exp ε) * r) ≤ hockeyStick ε P Q := by
  have h := apply_le_hockeyStick ε P Q hS
  have h3 : (1 : ℝ≥0∞) ≤ P S + P Sᶜ := by rw [measure_add_measure_compl hS, measure_univ]
  have h4 : (1 : ℝ≥0∞) ≤ hockeyStick ε P Q + ENNReal.ofReal ((1 + Real.exp ε) * r) := by
    calc (1 : ℝ≥0∞) ≤ P S + P Sᶜ := h3
      _ ≤ (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal r + hockeyStick ε P Q)
          + ENNReal.ofReal r := by gcongr; exact h.trans (by gcongr)
      _ = _ := by
        rw [add_mul, one_mul, ENNReal.ofReal_add hr (by positivity),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 h4

/-- **The lower bound for all parameters.** `K ≥ 1` clients, `N ≥ 1` records for each client, `m ≥ 1` local steps, noise
variance `v`, each real `ε`. The test is "the aggregate is above `m/(4N)`". An ordinary client adds at most `v + 1/4` to the
first absolute moment of the aggregate, also when `m` is large. -/
theorem hockeyStick_fedAggregate_ge {K m : ℕ} [NeZero N] (hK : 0 < K) (hm : 0 < m) (v : ℝ≥0)
    (ε : ℝ) :
    ENNReal.ofReal (1 - (1 + Real.exp ε) * lsaErr K N m v)
      ≤ hockeyStick ε (fedAggregate v m (lsaData K N true))
          (fedAggregate v m (lsaData K N false)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have : IsProbabilityMeasure (fedAggregate v m (lsaData K N true)) := by
    unfold fedAggregate
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hr : 0 ≤ lsaErr K N m v := by
    unfold lsaErr
    have : 0 ≤ (K : ℝ) - 1 := by linarith
    positivity
  refine le_hockeyStick_of_errors (S := {y | (m : ℝ) / (4 * N) < y})
    (measurableSet_lt measurable_const measurable_id) hr ?_ ?_ ε
  · refine (measure_mono fun y hy => ?_).trans (fedAggregate_deviation hK hm v true)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, ite_true] at hy ⊢
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have : (m : ℝ) / (2 * N) = m / (4 * N) + m / (4 * N) := by ring
    linarith
  · refine (measure_mono fun y hy => ?_).trans (fedAggregate_deviation hK hm v false)
    simp only [Set.mem_ofPred_eq] at hy ⊢
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    exact hy.le.trans (le_abs_self _)

/-! ### The printed noise -/

/-- **The printed noise scale** of Theorem 1, with an explicit constant `C₀` in place of the symbol `O`:
`C₀ q_D² m q_K T log (2/δ) log (2 T q_K/δ) / (ε² K)`. -/
noncomputable def fedaskVar (C₀ ε δ qD qK : ℝ) (m T K : ℕ) : ℝ :=
  C₀ * (qD ^ 2 * m * qK * T * Real.log (2 / δ) * Real.log (2 * T * qK / δ) / (ε ^ 2 * K))

/-- **Adjacency**: the replacement of one record of one client. The numbers of clients and records do not change. -/
def FedAdj {K N : ℕ} {R : Type*} (D D' : Fin K → Fin N → R) : Prop :=
  ∃ k i, ∀ k' i', (k', i') ≠ (k, i) → D' k' i' = D k' i'

/-- The two data sets of the lower bound differ in one record of one client. -/
theorem fedAdj_lsaData {K N : ℕ} (hK : 0 < K) (hN : 0 < N) (b b' : Bool) :
    FedAdj (lsaData K N b) (lsaData K N b') := by
  refine ⟨⟨0, hK⟩, ⟨0, hN⟩, fun k i h => ?_⟩
  unfold lsaData
  by_cases hk : k.val = 0
  · have hi : i.val ≠ 0 := fun hi => h (Prod.ext (Fin.ext hk) (Fin.ext hi))
    simp [hi]
  · simp [hk]

/-- The printed variance for the family `K = N = n³`, `q_D = n⁻³`, `q_K = 1`, `m = n⁷`, `T = 1`, `ε = 1/2`, `δ = e⁻ⁿ` is
`4 C₀ ((n + log 2)/n)²`. -/
theorem fedaskVar_family (C₀ : ℝ) {n : ℕ} (hn : 0 < n) :
    fedaskVar C₀ (1 / 2) (Real.exp (-n)) (1 / (n ^ 3 : ℕ)) 1 (n ^ 7) 1 (n ^ 3)
      = 4 * C₀ * ((n + Real.log 2) / n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.log (2 / Real.exp (-n)) = n + Real.log 2 := by
    rw [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  unfold fedaskVar
  rw [Nat.cast_one, mul_one, mul_one, mul_one, mul_one, hl]
  push_cast
  field_simp
  ring

/-- In the family the printed variance is at most `16 C₀`, for each `n ≥ 1`. -/
theorem fedaskVar_family_le {C₀ : ℝ} (hC : 0 < C₀) {n : ℕ} (hn : 0 < n) :
    fedaskVar C₀ (1 / 2) (Real.exp (-n)) (1 / (n ^ 3 : ℕ)) 1 (n ^ 7) 1 (n ^ 3) ≤ 16 * C₀ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fedaskVar_family C₀ hn]
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h : (n + Real.log 2) / n ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h0 : 0 ≤ (n + Real.log 2) / n := by positivity
  nlinarith [pow_le_pow_left₀ h0 h 2]

/-- In the family each error probability is at most `72 (v + 1/4)/n`. -/
theorem lsaErr_family {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 ≤ v) :
    lsaErr (n ^ 3) (n ^ 3) (n ^ 7) v ≤ 72 * (v + 1 / 4) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : 72 * (v + 1 / 4) / n - lsaErr (n ^ 3) (n ^ 3) (n ^ 7) v = 8 * (v + 1 / 4) / n ^ 4 := by
    unfold lsaErr
    push_cast
    field_simp
    ring
  have : 0 ≤ 8 * (v + 1 / 4) / (n : ℝ) ^ 4 := by positivity
  linarith

/-- `1 + e^{1/2} < 3`. -/
theorem one_add_exp_half_lt : 1 + Real.exp (1 / 2) < 3 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]

/-- **The lower bound in the family** `K = N = n³`, `m = n⁷`: for each `n ≥ 1` and each noise variance `v`,
`H_{1/2}(P, Q) ≥ 1 - 216 (v + 1/4)/n`. -/
theorem hockeyStick_family_ge {n : ℕ} (hn : 0 < n) (v : ℝ≥0) :
    ENNReal.ofReal (1 - 216 * (v + 1 / 4) / n)
      ≤ hockeyStick (1 / 2) (fedAggregate v (n ^ 7) (lsaData (n ^ 3) (n ^ 3) true))
          (fedAggregate v (n ^ 7) (lsaData (n ^ 3) (n ^ 3) false)) := by
  have : NeZero (n ^ 3) := ⟨(pow_pos hn 3).ne'⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (hockeyStick_fedAggregate_ge (N := n ^ 3) (pow_pos hn 3) (pow_pos hn 7) v (1 / 2))
  have h1 := lsaErr_family hn v.2
  have h2 := one_add_exp_half_lt
  have h3 : (0 : ℝ) ≤ 72 * (v + 1 / 4) / n := by positivity
  have h4 : (216 : ℝ) * (v + 1 / 4) / n = 3 * (72 * (v + 1 / 4) / n) := by ring
  have h5 : (1 + Real.exp (1 / 2)) * lsaErr (n ^ 3) (n ^ 3) (n ^ 7) v
      ≤ 3 * (72 * (v + 1 / 4) / n) := by
    have h0 : 0 ≤ 1 + Real.exp (1 / 2) := by positivity
    exact (mul_le_mul_of_nonneg_left h1 h0).trans (mul_le_mul_of_nonneg_right h2.le h3)
  rw [h4]
  change 1 - 3 * (72 * ((v : ℝ) + 1 / 4) / n) ≤ _
  linarith

/-- **The printed noise gives a divergence above `9/10`** in the family, for each constant `C₀ > 0` and each integer
`n ≥ 50000 max (1, C₀)`. -/
theorem fedask_hockeyStick_gt {C₀ : ℝ} (hC : 0 < C₀) {n : ℕ} (hn : 50000 * max 1 C₀ ≤ n) :
    ENNReal.ofReal (9 / 10) <
      hockeyStick (1 / 2)
        (fedAggregate (fedaskVar C₀ (1 / 2) (Real.exp (-n)) (1 / (n ^ 3 : ℕ)) 1 (n ^ 7) 1
          (n ^ 3)).toNNReal (n ^ 7) (lsaData (n ^ 3) (n ^ 3) true))
        (fedAggregate (fedaskVar C₀ (1 / 2) (Real.exp (-n)) (1 / (n ^ 3 : ℕ)) 1 (n ^ 7) 1
          (n ^ 3)).toNNReal (n ^ 7) (lsaData (n ^ 3) (n ^ 3) false)) := by
  have h1 : (50000 : ℝ) ≤ n := by linarith [le_max_left 1 C₀]
  have h2 : 50000 * C₀ ≤ n := by linarith [le_max_right 1 C₀]
  have hn' : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by exact_mod_cast hn'
  refine lt_of_lt_of_le ?_ (hockeyStick_family_ge hn0 _)
  set v := fedaskVar C₀ (1 / 2) (Real.exp (-n)) (1 / (n ^ 3 : ℕ)) 1 (n ^ 7) 1 (n ^ 3)
  have hv : ((v.toNNReal : ℝ≥0) : ℝ) ≤ 16 * C₀ := by
    rw [Real.coe_toNNReal']
    exact max_le (fedaskVar_family_le hC hn0) (by positivity)
  have h3 : 216 * ((v.toNNReal : ℝ) + 1 / 4) / n < 1 / 10 := by
    rw [div_lt_iff₀ hn']; linarith
  refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- **The printed scaling fails for each constant.** Let `C₀ > 0` and let `n ≥ 50000 max (1, C₀)` be an integer. Take
`K = n³` clients (all selected, `q_K = 1`), `n³` records for each client (`q_D = n⁻³`), `m = n⁷` local steps, `T = 1` round,
`ε = 1/2` and `δ = e⁻ⁿ`. With the noise variance `C₀` times the printed expression, the aggregate is not `(ε, δ)`-DP for
the replacement of one record of one client. -/
theorem fedask_printed_scaling_fails {C₀ : ℝ} (hC : 0 < C₀) {n : ℕ} (hn : 50000 * max 1 C₀ ≤ n) :
    ¬ DP FedAdj (Curve.approx (1 / 2) (ENNReal.ofReal (Real.exp (-n))))
      (fedAggregate (K := n ^ 3) (N := n ^ 3)
        (fedaskVar C₀ (1 / 2) (Real.exp (-n)) (1 / (n ^ 3 : ℕ)) 1 (n ^ 7) 1 (n ^ 3)).toNNReal
        (n ^ 7)) := by
  intro h
  have h1 : (50000 : ℝ) ≤ n := by linarith [le_max_left 1 C₀]
  have hn0 : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have hadj := fedAdj_lsaData (pow_pos hn0 3) (pow_pos hn0 3) false true
  have h2 := hockeyStick_le_iff.2 (dp_iff.1 h _ _ hadj)
  have h3 := (fedask_hockeyStick_gt hC hn).trans_le h2
  have h4 : Real.exp (-(n : ℝ)) ≤ 9 / 10 := by
    have := Real.add_one_le_exp (n : ℝ)
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 2) (by linarith)).trans (by norm_num)
  exact absurd h3 (not_lt.2 (ENNReal.ofReal_le_ofReal h4))

/-- **The high-privacy condition holds in the family**: the noise standard deviation is at least `2 √C₀` times
`q_D √(m / log (2 T q_K/δ))`, for each `n ≥ 1`. -/
theorem fedask_family_regime {C₀ : ℝ} (hC : 0 < C₀) {n : ℕ} (hn : 0 < n) :
    2 * √C₀ * ((1 / (n ^ 3 : ℕ) : ℝ) * √((n ^ 7 : ℕ) / Real.log (2 * (1 : ℕ) * 1 / Real.exp (-n))))
      ≤ √(fedaskVar C₀ (1 / 2) (Real.exp (-n)) (1 / (n ^ 3 : ℕ)) 1 (n ^ 7) 1 (n ^ 3)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hl : Real.log (2 * (1 : ℕ) * 1 / Real.exp (-n)) = n + Real.log 2 := by
    rw [Nat.cast_one, mul_one, mul_one, Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hl, fedaskVar_family C₀ hn]
  have h1 : (1 / (n ^ 3 : ℕ) : ℝ) * √((n ^ 7 : ℕ) / (n + Real.log 2)) ≤ 1 := by
    have h : √(((n ^ 7 : ℕ) : ℝ) / (n + Real.log 2)) ≤ n ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
      push_cast
      nlinarith [pow_pos hn' 6]
    push_cast at h ⊢
    calc _ ≤ 1 / (n : ℝ) ^ 3 * n ^ 3 := by gcongr
      _ = 1 := by field_simp
  have h2 : 2 * √C₀ ≤ √(4 * C₀ * ((n + Real.log 2) / n) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hC.le]
    have : 1 ≤ (n + Real.log 2) / n := by rw [le_div_iff₀ hn']; linarith
    nlinarith [one_le_pow₀ this (n := 2)]
  calc _ ≤ 2 * √C₀ * 1 := by gcongr
    _ ≤ _ := by linarith

/-- **No constant repairs the printed scaling, also in the high-privacy regime.** For each constant `C₀ > 0` and each
`q₀ > 0` there are parameters with `0 < ε < 1`, `δ ≤ q₀`, the local sampling rate `1/N ≤ q₀`, all `K` clients selected, one
round, and a noise standard deviation of at least `2 √C₀ q_D √(m / log (2 T q_K/δ))`, such that the noise variance `C₀` times
the printed expression does not give `(ε, δ)`-DP for the aggregate. -/
theorem fedask_no_constant {C₀ : ℝ} (hC : 0 < C₀) {q₀ : ℝ} (hq : 0 < q₀) :
    ∃ (K N m : ℕ) (ε δ : ℝ), 0 < K ∧ 0 < N ∧ 0 < m ∧ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ ≤ q₀ ∧ 1 / (N : ℝ) ≤ q₀ ∧
      2 * √C₀ * ((1 / N : ℝ) * √(m / Real.log (2 * (1 : ℕ) * 1 / δ)))
        ≤ √(fedaskVar C₀ ε δ (1 / N) 1 m 1 K) ∧
      ¬ DP FedAdj (Curve.approx ε (ENNReal.ofReal δ))
        (fedAggregate (K := K) (N := N) (fedaskVar C₀ ε δ (1 / N) 1 m 1 K).toNNReal m) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max (50000 * max 1 C₀) (1 / q₀))
  have h1 : 50000 * max 1 C₀ ≤ n := (le_max_left _ _).trans hn
  have h2 : 1 / q₀ ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by linarith [le_max_left 1 C₀]
  have hn0 : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have hinv : 1 / (n : ℝ) ≤ q₀ := (one_div_le hq (by linarith)).1 h2
  refine ⟨n ^ 3, n ^ 3, n ^ 7, 1 / 2, Real.exp (-n), pow_pos hn0 3, pow_pos hn0 3, pow_pos hn0 7,
    by norm_num, by norm_num, Real.exp_pos _, ?_, ?_, fedask_family_regime hC hn0,
    fedask_printed_scaling_fails hC h1⟩
  · refine le_trans ?_ hinv
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (n : ℝ)])
  · refine le_trans (one_div_le_one_div_of_le (by linarith) ?_) hinv
    push_cast
    exact le_self_pow₀ hn1 (by norm_num)

/-! ### The one-step example -/

/-- The data sets of the one-step example: one client with `n` records. All records have the loss `x ↦ x/2`, but in the
data set `b = true` the record `0` has the loss `x ↦ -x/2`. -/
noncomputable def oneStepData (n : ℕ) (b : Bool) : Fin 1 → Fin n → LocalLoss := fun _ i =>
  if i.val = 0 ∧ b = true then linLoss (-(1 / 2)) (by norm_num) else linLoss (1 / 2) (by norm_num)

/-- The two data sets differ in one record. -/
theorem fedAdj_oneStepData {n : ℕ} (hn : 0 < n) (b b' : Bool) :
    FedAdj (oneStepData n b) (oneStepData n b') := by
  refine ⟨0, ⟨0, hn⟩, fun k i h => ?_⟩
  have hi : i.val ≠ 0 := fun hi => h (Prod.ext (Subsingleton.elim _ _) (Fin.ext hi))
  simp [oneStepData, hi]

/-- With one client the aggregate is the local run. -/
theorem fedAggregate_one_client [NeZero N] (v : ℝ≥0) (m : ℕ) (D : Fin 1 → Fin N → LocalLoss) :
    fedAggregate v m D = localRun v (D 0) m := by
  rw [fedAggregate]
  simp only [Fin.sum_univ_one]
  exact (measurePreserving_eval (fun k => localRun v (D k) m) 0).map_eq

/-- One local step from `0`. -/
theorem localRun_one [NeZero N] (v : ℝ≥0) (d : Fin N → LocalLoss) :
    localRun v d 1 = lsaStep v d 0 := by
  rw [localRun, localRun, Measure.dirac_bind (lsaStep v d).measurable]

/-- Chebyshev: `P(|z| ≥ 1/2) ≤ 4v` for `z ~ N(0, v)`. -/
theorem gaussian_tail_half (v : ℝ≥0) :
    gaussianReal 0 v {z | 1 / 2 ≤ |z|} ≤ ENNReal.ofReal (4 * v) := by
  have h := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := v) 2)
    (c := 1 / 2) (by norm_num)
  have e : ∫ x, id x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  rw [e, variance_id_gaussianReal] at h
  simp only [id, sub_zero] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-- One client and one local step: the divergence is at least `1/N - 4v (1/N + e^ε)`, for each real `ε`. -/
theorem hockeyStick_oneStep_ge [NeZero N] (v : ℝ≥0) (ε : ℝ) :
    ENNReal.ofReal (1 / N - 4 * v * (1 / N + Real.exp ε))
      ≤ hockeyStick ε (fedAggregate v 1 (oneStepData N true))
          (fedAggregate v 1 (oneStepData N false)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  set S : Set ℝ := Set.Ioi 0
  have hS : MeasurableSet S := measurableSet_Ioi
  have hlaw : ∀ b, fedAggregate v 1 (oneStepData N b) S = lsaNoise N v
      {z | 0 < 0 - (oneStepData N b 0 z.1).grad 0 + z.2} := by
    intro b
    rw [fedAggregate_one_client, localRun_one, lsaStep_apply, Measure.map_apply _ hS]
    · rfl
    · exact (measurable_lsaUpdate _).comp measurable_prodMk_left
  -- the false alarm
  have hQ : fedAggregate v 1 (oneStepData N false) S ≤ ENNReal.ofReal (4 * v) := by
    rw [hlaw]
    refine le_trans ?_ (gaussian_tail_half v)
    have e : gaussianReal 0 v = (lsaNoise N v).map Prod.snd := by simp [lsaNoise]
    rw [e, Measure.map_apply measurable_snd (measurableSet_le measurable_const (by fun_prop))]
    refine measure_mono fun z hz => ?_
    simp only [oneStepData, linLoss, Bool.false_eq_true, and_false, ite_false,
      LocalLoss.grad_ofGrad, Set.mem_ofPred_eq, Set.mem_preimage] at hz ⊢
    exact le_trans (by linarith) (le_abs_self _)
  -- the detection
  have hP : ENNReal.ofReal (1 / N * (1 - 4 * v)) ≤ fedAggregate v 1 (oneStepData N true) S := by
    rw [hlaw]
    have hsub : ({(0 : Fin N)} ×ˢ {z : ℝ | 1 / 2 ≤ |z|}ᶜ : Set (Fin N × ℝ))
        ⊆ {z | 0 < 0 - (oneStepData N true 0 z.1).grad 0 + z.2} := by
      rintro ⟨i, z⟩ ⟨hi, hz⟩
      obtain rfl : i = 0 := hi
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      simp only [oneStepData, linLoss, Fin.val_zero, and_self, ite_true, LocalLoss.grad_ofGrad,
        Set.mem_ofPred_eq]
      linarith [(abs_lt.1 hz).1]
    refine le_trans ?_ (measure_mono hsub)
    have hT : MeasurableSet {z : ℝ | 1 / 2 ≤ |z|} := measurableSet_le measurable_const (by fun_prop)
    rw [lsaNoise, Measure.prod_prod, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      prob_compl_eq_one_sub hT, ENNReal.ofReal_mul (by positivity), one_div,
      ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast, one_div]
    gcongr
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left (gaussian_tail_half v) 1
  have h := apply_le_hockeyStick ε (fedAggregate v 1 (oneStepData N true))
    (fedAggregate v 1 (oneStepData N false)) hS
  rw [show (1 : ℝ) / N - 4 * v * (1 / N + Real.exp ε)
    = 1 / N * (1 - 4 * v) - Real.exp ε * (4 * v) by ring, ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_mul (Real.exp_pos ε).le]
  refine tsub_le_iff_left.2 ((hP.trans h).trans ?_)
  gcongr

/-- **One client, one local step, small sampling rate.** `K = T = m = q_K = 1`, `q_D = 1/n`, `ε = 1`, `δ = 1/(4n)`. For each
constant `C₀ > 0` and all large `n`, the aggregate with the printed noise is not `(ε, δ)`-DP. The printed noise goes to `0`, but it
satisfies the cited lower bound on the noise (`fedask_one_step_regime`). The example is outside the cited conditions because they
need `ε < 1`; `fedask_one_step_fails_each` has each fixed `ε > 0`. Since `K = 1`, the example is not about the division by `K`. -/
theorem fedask_one_step_fails {C₀ : ℝ} (hC : 0 < C₀) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ DP FedAdj (Curve.approx 1 (ENNReal.ofReal (1 / (4 * n))))
        (fedAggregate (K := 1) (N := n)
          (fedaskVar C₀ 1 (1 / (4 * n)) (1 / n) 1 1 1 1).toNNReal 1) := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (c := 1 / (256 * C₀)) (by positivity)
  have h2 : Filter.Tendsto (fun n : ℕ => (8 : ℝ) * n) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [h2.eventually h1, Filter.eventually_ge_atTop 1] with n hlog hn h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : NeZero n := ⟨by omega⟩
  have h3 := (hockeyStick_oneStep_ge (N := n) _ 1).trans
    (hockeyStick_le_iff.2 (dp_iff.1 h _ _ (fedAdj_oneStepData hn false true)))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hv : fedaskVar C₀ 1 (1 / (4 * n)) (1 / n) 1 1 1 1 = C₀ * Real.log (8 * n) ^ 2 / n ^ 2 := by
    unfold fedaskVar
    rw [show (2 : ℝ) / (1 / (4 * n)) = 8 * n by field_simp; norm_num,
      show (2 : ℝ) * (1 : ℕ) * 1 / (1 / (4 * n)) = 8 * n by push_cast; field_simp; norm_num]
    push_cast
    field_simp
  rw [hv, Real.coe_toNNReal _ (by positivity)] at h3
  simp only [id, Real.norm_eq_abs, abs_pow, sq_abs] at hlog
  rw [abs_of_nonneg (by positivity)] at hlog
  have h4 : C₀ * Real.log (8 * n) ^ 2 ≤ n / 32 := by
    calc _ ≤ C₀ * (1 / (256 * C₀) * (8 * n)) := by gcongr
      _ = n / 32 := by field_simp; norm_num
  have h5 : C₀ * Real.log (8 * n) ^ 2 / n ^ 2 ≤ 1 / (32 * n) := by
    calc _ ≤ (n / 32 : ℝ) / n ^ 2 := by gcongr
      _ = _ := by field_simp
  have h6 : 1 / (n : ℝ) + Real.exp 1 ≤ 4 := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
    linarith [Real.exp_one_lt_d9]
  have h7 : 4 * (C₀ * Real.log (8 * n) ^ 2 / n ^ 2) * (1 / n + Real.exp 1)
      ≤ 4 * (1 / (32 * n)) * 4 := by gcongr
  have h8 : 4 * (1 / (32 * (n : ℝ))) * 4 = 1 / (2 * n) := by field_simp; norm_num
  have h9 : 1 / (n : ℝ) - 1 / (2 * n) = 1 / (2 * n) := by field_simp; norm_num
  have h10 : 1 / (4 * (n : ℝ)) < 1 / (2 * n) := by
    apply one_div_lt_one_div_of_lt <;> linarith
  linarith

/-! ### The recursion as random variables -/

/-- **The absolute-moment bound for random variables.** Let `ξ₁, ξ₂, …` be independent with the law `N(0, v)` on any
probability space, `X₀ = 0` and `X_{j+1} = sign(X_j) (|X_j| - 1/2)₊ + ξ_{j+1}`. Then `E|X_j| ≤ v + 1/4` for each `j`. (The
variable `ξ 0` is not used.) -/
theorem abs_moment_softRecursion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℝ≥0) (ξ X : ℕ → Ω → ℝ) (hξm : ∀ j, Measurable (ξ j))
    (hξ : iIndepFun ξ P) (hlaw : ∀ j, P.map (ξ j) = gaussianReal 0 v) (h0 : ∀ ω, X 0 ω = 0)
    (hX : ∀ j ω, X (j + 1) ω
      = SignType.sign (X j ω) * max (|X j ω| - 1 / 2) 0 + ξ (j + 1) ω) (j : ℕ) :
    Integrable (X j) P ∧ ∫ ω, |X j ω| ∂P ≤ v + 1 / 4 := by
  -- `X j` is a measurable function of the noises up to `j`
  have hfun : ∀ j, ∃ g : ((Finset.range (j + 1) : Finset ℕ) → ℝ) → ℝ, Measurable g ∧
      X j = g ∘ fun ω i => ξ i ω := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 0, measurable_const, funext h0⟩
    | succ j ih =>
      obtain ⟨g, hg, he⟩ := ih
      refine ⟨fun y => (fun x => x - softGrad x) (g fun i => y ⟨i, Finset.mem_range.2
        ((Finset.mem_range.1 i.2).trans (Nat.lt_succ_self _))⟩)
        + y ⟨j + 1, Finset.self_mem_range_succ _⟩, ?_, ?_⟩
      · refine Measurable.add ?_ (measurable_pi_apply _)
        exact (measurable_id.sub continuous_softGrad.measurable).comp
          (hg.comp (Measurable.of_eval fun i => measurable_pi_apply _))
      · funext ω
        rw [hX, ← sub_softGrad, he]
        rfl
  have hXm : ∀ j, Measurable (X j) := by
    intro j
    obtain ⟨g, hg, he⟩ := hfun j
    rw [he]; exact hg.comp (Measurable.of_eval fun i => hξm i)
  have hind : ∀ j, IndepFun (X j) (ξ (j + 1)) P := by
    intro j
    obtain ⟨g, hg, he⟩ := hfun j
    have h := hξ.indepFun_finset (Finset.range (j + 1)) {j + 1} (by simp) hξm
    rw [he]
    exact h.comp hg (measurable_pi_apply (⟨j + 1, Finset.mem_singleton_self _⟩ :
      ({j + 1} : Finset ℕ)))
  have hL : ∀ j, P.map (X j) = localRun v (fun _ : Fin 1 => softLoss) j := by
    intro j
    induction j with
    | zero =>
      rw [show X 0 = fun _ => 0 from funext h0, Measure.map_const, measure_univ, one_smul]
      rfl
    | succ j ih =>
      have h := (indepFun_iff_map_prod_eq_prod_map_map (hXm j).aemeasurable
        (hξm (j + 1)).aemeasurable).1 (hind j)
      have hs : Measurable fun p : ℝ × ℝ => p.1 - softGrad p.1 + p.2 :=
        (measurable_fst.sub (continuous_softGrad.measurable.comp measurable_fst)).add measurable_snd
      have e : X (j + 1) = (fun p : ℝ × ℝ => p.1 - softGrad p.1 + p.2) ∘
          fun ω => (X j ω, ξ (j + 1) ω) := by
        funext ω; rw [hX, ← sub_softGrad]; rfl
      rw [e, ← Measure.map_map hs ((hXm j).prodMk (hξm (j + 1))), h, ih, hlaw]
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [lintegral_map hf hs, lintegral_softRun_succ v j hf,
        lintegral_prod (fun p : ℝ × ℝ => f (p.1 - softGrad p.1 + p.2)) (hf.comp hs).aemeasurable]
      rfl
  have hb : ∫⁻ ω, ENNReal.ofReal |X j ω| ∂P ≤ ENNReal.ofReal (v + 1 / 4) := by
    have h := lintegral_abs_softRun_le (N := 1) v j
    rwa [← hL, lintegral_map (by fun_prop) (hXm j)] at h
  have hi : Integrable (X j) P := by
    refine ⟨(hXm j).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hb

/-! ### The valid bound for the same mechanism -/

/-- A common random choice does not change a GDP bound. -/
theorem gdp_bind_common {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (P : Measure A)
    [IsProbabilityMeasure P] {κ η : Kernel A B} [IsMarkovKernel κ] [IsMarkovKernel η] {μ : ℝ}
    (hμ : 0 ≤ μ) (h : ∀ a, Indist (Curve.gdp μ) (κ a) (η a)) :
    Indist (Curve.gdp μ) (P.bind κ) (P.bind η) := by
  have h0 : Indist (Curve.gdp 0) P P := by rw [Curve.gdp_zero]; exact Indist.refl _
  have := (gdp_composes 0 μ).bind h0 h
  rwa [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hμ] at this

/-- Gaussian noise around two centres. -/
theorem gaussian_centres_gdp {σ : ℝ} (hσ : 0 < σ) {x y Δ : ℝ} (h : |x - y| ≤ Δ) :
    Indist (Curve.gdp (Δ / σ)) ((isoGaussian ℝ σ).map fun z => x + z)
      ((isoGaussian ℝ σ).map fun z => y + z) :=
  (ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).indist_of_dist_le
    (by rwa [Real.dist_eq])

/-- The gradients of two records differ by at most `1`. -/
theorem LocalLoss.abs_grad_sub_le (l l' : LocalLoss) (x : ℝ) : |l.grad x - l'.grad x| ≤ 1 := by
  have h1 := abs_le.1 (l.bound x)
  have h2 := abs_le.1 (l'.bound x)
  unfold LocalLoss.grad
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- **The sensitivity bound `1` is attained.** -/
theorem abs_grad_sub_isGreatest :
    IsGreatest {r : ℝ | ∃ (l l' : LocalLoss) (x : ℝ), r = |l.grad x - l'.grad x|} 1 := by
  constructor
  · refine ⟨linLoss (1 / 2) (by norm_num), linLoss (-(1 / 2)) (by norm_num), 0, ?_⟩
    simp only [linLoss, LocalLoss.grad_ofGrad]
    norm_num
  · rintro r ⟨l, l', x, rfl⟩
    exact l.abs_grad_sub_le l' x

/-- One local step from the state `x` is `1/σ`-GDP, for each two data sets of the client. -/
theorem lsaStep_gdp [NeZero N] {σ : ℝ} (hσ : 0 < σ) (d d' : Fin N → LocalLoss) (x : ℝ) :
    Indist (Curve.gdp (1 / σ)) (lsaStep (σ ^ 2).toNNReal d x) (lsaStep (σ ^ 2).toNNReal d' x) := by
  let κ : (Fin N → LocalLoss) → Kernel (Fin N) ℝ := fun d => Kernel.ofFunOfCountable fun i =>
    (isoGaussian ℝ σ).map fun z => x - (d i).grad x + z
  have hκ : ∀ d, IsMarkovKernel (κ d) := fun d => ⟨fun i => by
    change IsProbabilityMeasure ((isoGaussian ℝ σ).map fun z => x - (d i).grad x + z)
    infer_instance⟩
  have e : ∀ d, lsaStep (σ ^ 2).toNNReal d x = (uniformOn (Set.univ : Set (Fin N))).bind (κ d) := by
    intro d
    have hm : Measurable fun z : Fin N × ℝ => x - (d z.1).grad x + z.2 :=
      (measurable_lsaUpdate d).comp measurable_prodMk_left
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_lsaStep _ _ hf, Measure.lintegral_bind (κ d).aemeasurable hf.aemeasurable,
      lsaNoise, lintegral_prod (fun z : Fin N × ℝ => f (x - (d z.1).grad x + z.2))
        (hf.comp hm).aemeasurable, ← sun_iso_real]
    refine lintegral_congr fun i => ?_
    exact (lintegral_map hf (measurable_const_add (x - (d i).grad x))).symm
  rw [e d, e d']
  have := hκ d
  have := hκ d'
  refine gdp_bind_common _ (by positivity) fun i => ?_
  refine gaussian_centres_gdp hσ ?_
  rw [sub_sub_sub_cancel_left]
  exact LocalLoss.abs_grad_sub_le _ _ _

/-- `m` adaptive local steps are `√m/σ`-GDP, for each two data sets of the client. -/
theorem localRun_gdp [NeZero N] {σ : ℝ} (hσ : 0 < σ) (d d' : Fin N → LocalLoss) (m : ℕ) :
    Indist (Curve.gdp (√m / σ)) (localRun (σ ^ 2).toNNReal d m)
      (localRun (σ ^ 2).toNNReal d' m) := by
  induction m with
  | zero => simpa [localRun, Curve.gdp_zero] using Indist.refl _
  | succ m ih =>
    have h := (gdp_composes (√m / σ) (1 / σ)).bind ih (lsaStep_gdp hσ d d')
    have e : √((√m / σ) ^ 2 + (1 / σ) ^ 2) = √((m + 1 : ℕ) : ℝ) / σ := by
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
      push_cast; simp
    rwa [e] at h

/-- If only one factor of a product law changes, the GDP bound of this factor is a bound for the product. -/
theorem pi_gdp_of_one {K : ℕ} (μ μ' : Fin K → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    [∀ k, IsProbabilityMeasure (μ' k)] (k₀ : Fin K) (h : ∀ k, k ≠ k₀ → μ' k = μ k) {θ : ℝ}
    (hθ : 0 ≤ θ) (h0 : Indist (Curve.gdp θ) (μ k₀) (μ' k₀)) :
    Indist (Curve.gdp θ) (Measure.pi μ) (Measure.pi μ') := by
  obtain _ | K := K
  · exact k₀.elim0
  have e : ∀ ν : Fin (K + 1) → Measure ℝ, (∀ k, IsProbabilityMeasure (ν k)) → Measure.pi ν
      = ((ν k₀).prod (Measure.pi fun j => ν (k₀.succAbove j))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k₀).symm := by
    intro ν hν
    exact ((measurePreserving_piFinSuccAbove ν k₀).symm _).map_eq.symm
  have hrest : (fun j => μ' (k₀.succAbove j)) = fun j => μ (k₀.succAbove j) :=
    funext fun j => h _ (Fin.succAbove_ne k₀ j)
  rw [e μ inferInstance, e μ' inferInstance, hrest]
  refine Indist.map ?_ (MeasurableEquiv.measurable _)
  rw [← Measure.compProd_const, ← Measure.compProd_const]
  have h2 := (gdp_composes θ 0).comp (μ k₀) (μ' k₀)
    (Kernel.const ℝ (Measure.pi fun j => μ (k₀.succAbove j)))
    (Kernel.const ℝ (Measure.pi fun j => μ (k₀.succAbove j))) h0
    (fun _ => by rw [Curve.gdp_zero]; exact Indist.refl _)
  rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hθ] at h2

/-- **A valid bound for the same mechanism.** For each number of clients, each number of records and each `m`, the
aggregate with the noise `N(0, σ²)` in each step is `√m/σ`-GDP. There is no factor `1/√K` and no gain from the sampling. -/
theorem fedAggregate_gdp {K : ℕ} [NeZero N] {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    DP (FedAdj (K := K) (N := N)) (Curve.gdp (√m / σ)) (fedAggregate (σ ^ 2).toNNReal m) := by
  rintro D D' ⟨k₀, i₀, h⟩
  refine Indist.map ?_ (by fun_prop)
  refine pi_gdp_of_one _ _ k₀ (fun k hk => ?_) (by positivity) (localRun_gdp hσ _ _ m)
  have : D' k = D k := funext fun i => h k i fun e => hk (congrArg Prod.fst e)
  rw [this]

/-- **One local step: the division of the variance by `K` is valid.** For `m = 1` the aggregate is `1/(σ √K)`-GDP. Each
local noise reaches the sum without a change. -/
theorem fedAggregate_one_gdp {K : ℕ} [NeZero N] {σ : ℝ} (hσ : 0 < σ) :
    DP (FedAdj (K := K) (N := N)) (Curve.gdp (1 / (σ * √K))) (fedAggregate (σ ^ 2).toNNReal 1) := by
  rintro D D' ⟨k₀, i₀, h⟩
  have hK : (0 : ℝ) < K := by exact_mod_cast Fin.pos k₀
  have hs : 0 < σ * √K := by positivity
  let U : Measure (Fin K → Fin N) := Measure.pi fun _ => uniformOn (Set.univ : Set (Fin N))
  let c : (Fin K → Fin N → LocalLoss) → (Fin K → Fin N) → ℝ := fun D i => ∑ k, -(D k (i k)).grad 0
  let κ : (Fin K → Fin N → LocalLoss) → Kernel (Fin K → Fin N) ℝ := fun D =>
    Kernel.ofFunOfCountable fun i => (isoGaussian ℝ (σ * √K)).map fun z => c D i + z
  have hκ : ∀ D, IsMarkovKernel (κ D) := fun D => ⟨fun i => by
    change IsProbabilityMeasure ((isoGaussian ℝ (σ * √K)).map fun z => c D i + z)
    infer_instance⟩
  have e : ∀ D, fedAggregate (σ ^ 2).toNNReal 1 D = U.bind (κ D) := by
    intro D
    have hf : ∀ k, Measurable fun z : Fin N × ℝ => 0 - (D k z.1).grad 0 + z.2 := fun k =>
      (measurable_lsaUpdate (D k)).comp measurable_prodMk_left
    have h1 : (Measure.pi fun k => localRun (σ ^ 2).toNNReal (D k) 1)
        = (Measure.pi fun _ : Fin K => (uniformOn (Set.univ : Set (Fin N))).prod
            (isoGaussian ℝ σ)).map fun z k => 0 - (D k (z k).1).grad 0 + (z k).2 := by
      rw [Measure.pi_map_pi fun k => (hf k).aemeasurable]
      congr 1
      funext k
      rw [localRun_one, lsaStep_apply, lsaNoise, sun_iso_real]
    have hF : Measurable fun (z : Fin K → Fin N × ℝ) (k : Fin K) =>
        0 - (D k (z k).1).grad 0 + (z k).2 :=
      Measurable.of_eval fun k => (hf k).comp (measurable_pi_apply k)
    have h2 := measurePreserving_arrowProdEquivProdArrow (Fin N) ℝ (Fin K)
      (fun _ => uniformOn (Set.univ : Set (Fin N))) (fun _ => isoGaussian ℝ σ)
    have hcm : Measurable (c D) := measurable_of_countable _
    have hsum : Measurable fun p : (Fin K → Fin N) × (Fin K → ℝ) => c D p.1 + ∑ k, p.2 k :=
      (hcm.comp measurable_fst).add (by fun_prop)
    have h3 : fedAggregate (σ ^ 2).toNNReal 1 D
        = (U.prod (Measure.pi fun _ : Fin K => isoGaussian ℝ σ)).map
            fun p => c D p.1 + ∑ k, p.2 k := by
      rw [← h2.map_eq, Measure.map_map hsum h2.measurable, fedAggregate, h1,
        Measure.map_map (by fun_prop) hF]
      congr 1
      funext z
      simp only [Function.comp, c, MeasurableEquiv.arrowProdEquivProdArrow,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zero_sub]
      rfl
    rw [h3]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hsum, Measure.lintegral_bind (κ D).aemeasurable hf.aemeasurable,
      lintegral_prod (fun p : (Fin K → Fin N) × (Fin K → ℝ) => f (c D p.1 + ∑ k, p.2 k))
        (hf.comp hsum).aemeasurable]
    refine lintegral_congr fun i => ?_
    change _ = ∫⁻ y, f y ∂(isoGaussian ℝ (σ * √K)).map fun z => c D i + z
    have h4 := sun_noise_sum (S := Fin K) (E := ℝ) σ
    rw [Fintype.card_fin] at h4
    rw [lintegral_map hf (by fun_prop), ← h4, lintegral_map (by fun_prop) (by fun_prop)]
  rw [e D, e D']
  have := hκ D
  have := hκ D'
  refine gdp_bind_common _ (by positivity) fun i => ?_
  refine gaussian_centres_gdp hs ?_
  -- only the changed client has a different gradient
  have hc : c D i - c D' i = (D' k₀ (i k₀)).grad 0 - (D k₀ (i k₀)).grad 0 := by
    simp only [c, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k₀]
    · ring
    · intro k _ hk
      rw [h k (i k) fun e => hk (congrArg Prod.fst e), sub_self]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hc]
  exact LocalLoss.abs_grad_sub_le _ _ _

/-! ### The corrected theorem for `T` rounds -/

section Rounds

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The two lists of stages add at most `a` to the square of the GDP parameter, for each two initial laws. -/
def GDPBlock (a : ℝ) (l l' : List (Kernel Ω Ω)) : Prop :=
  ∀ (P Q : Measure Ω), IsProbabilityMeasure P → IsProbabilityMeasure Q → ∀ b : ℝ, 0 ≤ b →
    Indist (Curve.gdp √b) P Q →
      IsProbabilityMeasure (runStages P l) ∧ IsProbabilityMeasure (runStages Q l') ∧
        Indist (Curve.gdp √(b + a)) (runStages P l) (runStages Q l')

/-- The empty list. -/
theorem GDPBlock.nil : GDPBlock 0 ([] : List (Kernel Ω Ω)) [] := by
  intro P Q hP hQ b _ h
  exact ⟨hP, hQ, by simpa using h⟩

/-- One stage in front of a list. -/
theorem GDPBlock.cons {a c : ℝ} (hc : 0 ≤ c) {κ η : Kernel Ω Ω} [IsMarkovKernel κ]
    [IsMarkovKernel η] (h : ∀ ω, Indist (Curve.gdp √c) (κ ω) (η ω)) {l l' : List (Kernel Ω Ω)}
    (hl : GDPBlock a l l') : GDPBlock (c + a) (κ :: l) (η :: l') := by
  intro P Q hP hQ b hb hPQ
  have h1 := (gdp_composes √b √c).bind hPQ h
  rw [Real.sq_sqrt hb, Real.sq_sqrt hc] at h1
  have h2 := hl (P.bind κ) (Q.bind η) inferInstance inferInstance (b + c) (by linarith) h1
  rwa [add_assoc] at h2

/-- Two lists one after the other. -/
theorem GDPBlock.append {a c : ℝ} (ha : 0 ≤ a) {l₁ l₁' l₂ l₂' : List (Kernel Ω Ω)}
    (h₁ : GDPBlock a l₁ l₁') (h₂ : GDPBlock c l₂ l₂') : GDPBlock (a + c) (l₁ ++ l₂) (l₁' ++ l₂') := by
  have e : ∀ (l r : List (Kernel Ω Ω)) (P : Measure Ω),
      runStages P (l ++ r) = runStages (runStages P l) r := by
    intro l
    induction l with
    | nil => intro r P; rfl
    | cons κ l ih => intro r P; exact ih r _
  intro P Q hP hQ b hb hPQ
  obtain ⟨p1, p2, p3⟩ := h₁ P Q hP hQ b hb hPQ
  rw [e, e, ← add_assoc]
  exact h₂ _ _ p1 p2 (b + a) (by linarith) p3

/-- A list of blocks. -/
theorem GDPBlock.flatMap {ι : Type*} (f g : ι → List (Kernel Ω Ω)) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, GDPBlock (a i) (f i) (g i)) (l : List ι) :
    GDPBlock (l.map a).sum (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact GDPBlock.nil
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.flatMap_cons]
    exact (h i).append (ha i) ih

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : ℕ}

/-- **A federated training algorithm** with a state in `Ω` and gradients in the Euclidean space `E`. A client has a data
set of type `Z`. The state can hold everything: the models, the local copies, the record indices and the transcript. The
private data enter only through `query`. -/
structure FedAlg (Ω : Type u) [MeasurableSpace Ω] (E Z : Type*) (K : ℕ) where
  /-- The initial state. -/
  init : Measure Ω
  /-- The operations before the local steps of round `t` that do not use the data: the selection of the clients, the draw
  of the record indices, the broadcast. They can depend on the current state. -/
  select : ℕ → Kernel Ω Ω
  /-- `query t k j ω z`: the gradient query of client `k` with the data `z` in its local step `j` of round `t`. -/
  query : ℕ → Fin K → ℕ → Ω → Z → E
  /-- The update of the state from the noisy query. A client that is not selected can leave the state as it is. -/
  upd : ℕ → Fin K → ℕ → Ω × E → Ω
  /-- The computation of the server after round `t` (sketches, QR, SVD, aggregation). It uses only the state. -/
  server : ℕ → Kernel Ω Ω

/-- One local step of client `k`: the query plus fresh noise `N(0, σ² I)`, then the update. -/
noncomputable def FedAlg.localStep (A : FedAlg Ω E Z K) (σ : ℝ) (D : Fin K → Z) (t : ℕ)
    (k : Fin K) (j : ℕ) : Kernel Ω Ω :=
  noisyStep (isoGaussian E σ) (fun ω (D : Fin K → Z) => A.query t k j ω (D k)) (A.upd t k j) D

/-- One round: the operations without data, then `m` local steps of each client, then the server. The clients run one
after the other here, in the order of their indices. To identify this with a parallel run, the queries and the updates of a
client must read and change only its own part of the state (not in Lean). -/
noncomputable def FedAlg.round (A : FedAlg Ω E Z K) (σ : ℝ) (m : ℕ) (D : Fin K → Z) (t : ℕ) :
    List (Kernel Ω Ω) :=
  A.select t :: ((List.finRange K).flatMap (fun k => (List.range m).map (A.localStep σ D t k))
    ++ [A.server t])

/-- **The law of the final state** after `T` rounds. -/
noncomputable def FedAlg.run (A : FedAlg Ω E Z K) (σ : ℝ) (m T : ℕ) (D : Fin K → Z) : Measure Ω :=
  runStages A.init ((List.range T).flatMap (A.round σ m D))

/-- **The corrected theorem.** The data sets differ only in client `k₀` (condition `hD`), and from each fixed state each query of
this client changes by at most `1` (condition `hs`). The updates are measurable (condition `hm`), and `σ > 0`. Then the final state
(so also a full transcript in the state) after `T` rounds with `m` local steps is `√(m T)/σ`-GDP. The selection and the server are
the same Markov kernels for both data sets. They can depend on the current state. The data enter only through the noisy
queries. The theorem is for one ordered pair of data sets. -/
theorem FedAlg.run_gdp (A : FedAlg Ω E Z K) [IsProbabilityMeasure A.init]
    [∀ t, IsMarkovKernel (A.select t)] [∀ t, IsMarkovKernel (A.server t)] {σ : ℝ} (hσ : 0 < σ)
    (m T : ℕ) {D D' : Fin K → Z} (k₀ : Fin K) (hD : ∀ k, k ≠ k₀ → D' k = D k)
    (hm : ∀ t k j (z : Z), Measurable fun p : Ω × E => A.upd t k j (p.1, A.query t k j p.1 z + p.2))
    (hs : ∀ t j ω, ‖A.query t k₀ j ω (D k₀) - A.query t k₀ j ω (D' k₀)‖ ≤ 1) :
    Indist (Curve.gdp (√(m * T) / σ)) (A.run σ m T D) (A.run σ m T D') := by
  have hmk : ∀ D t k j, IsMarkovKernel (A.localStep σ D t k j) := fun D t k j =>
    noisyStep_isMarkovKernel _ _ _ _ (hm t k j (D k))
  have hrefl : ∀ (κ : Kernel Ω Ω) (ω : Ω), Indist (Curve.gdp √0) (κ ω) (κ ω) := by
    intro κ ω; rw [Real.sqrt_zero, Curve.gdp_zero]; exact Indist.refl _
  -- the local steps of one client in one round
  have hclient : ∀ t k, GDPBlock (if k = k₀ then m * (1 / σ ^ 2) else 0)
      ((List.range m).map (A.localStep σ D t k)) ((List.range m).map (A.localStep σ D' t k)) := by
    intro t k
    have hstep : ∀ j ω, Indist (Curve.gdp √(if k = k₀ then 1 / σ ^ 2 else 0))
        (A.localStep σ D t k j ω) (A.localStep σ D' t k j ω) := by
      intro j ω
      split_ifs with hk
      · subst hk
        let G := ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)
        have : SFinite G.ν := inferInstanceAs (SFinite (isoGaussian E σ))
        have h := noisyStep_indist G
          (fun ω (D : Fin K → Z) => A.query t k j ω (D k)) (A.upd t k j)
          (hm t k j (D k)) (hm t k j (D' k)) (hs t j ω)
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hσ.le]
        exact h
      · have hap : ∀ D : Fin K → Z, A.localStep σ D t k j ω
            = (isoGaussian E σ).map fun z => A.upd t k j (ω, A.query t k j ω (D k) + z) :=
          fun D => noisyStep_apply (isoGaussian E σ)
            (fun ω (D : Fin K → Z) => A.query t k j ω (D k)) (A.upd t k j) D (hm t k j (D k)) ω
        have : A.localStep σ D' t k j ω = A.localStep σ D t k j ω := by rw [hap, hap, hD k hk]
        rw [this]
        exact hrefl _ ω
    have := GDPBlock.flatMap (fun j => [A.localStep σ D t k j]) (fun j => [A.localStep σ D' t k j])
      (fun _ => if k = k₀ then 1 / σ ^ 2 else 0) (fun _ => by split_ifs <;> positivity)
      (fun j => by
        have := hmk D t k j
        have := hmk D' t k j
        have h := GDPBlock.nil.cons (by split_ifs <;> positivity) (hstep j)
        rwa [add_zero] at h) (List.range m)
    have e : ∀ D : Fin K → Z, (List.range m).flatMap (fun j => [A.localStep σ D t k j])
        = (List.range m).map (A.localStep σ D t k) := fun D => List.map_eq_flatMap.symm
    have es : ((List.range m).map fun _ => if k = k₀ then 1 / σ ^ 2 else 0).sum
        = if k = k₀ then m * (1 / σ ^ 2) else 0 := by simp
    rwa [e, e, es] at this
  have hround : ∀ t, GDPBlock (m * (1 / σ ^ 2)) (A.round σ m D t) (A.round σ m D' t) := by
    intro t
    have h1 := GDPBlock.flatMap _ _ _ (fun k => by split_ifs <;> positivity) (hclient t)
      (List.finRange K)
    have h2 := (GDPBlock.nil.cons le_rfl (hrefl (A.server t)))
    have h3 := (h1.append (List.sum_nonneg (by
      intro x hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
      split_ifs <;> positivity)) h2).cons le_rfl (hrefl (A.select t))
    have es : (0 : ℝ) + (((List.finRange K).map
        fun k => if k = k₀ then (m : ℝ) * (1 / σ ^ 2) else 0).sum + (0 + 0)) = m * (1 / σ ^ 2) := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
      simp
    rw [es] at h3
    exact h3
  have h := GDPBlock.flatMap _ _ _ (fun _ => by positivity) hround (List.range T)
  obtain ⟨_, _, h3⟩ := h A.init A.init inferInstance inferInstance 0 le_rfl
    (by rw [Real.sqrt_zero, Curve.gdp_zero]; exact Indist.refl _)
  have e : √(0 + ((List.range T).map fun _ => (m : ℝ) * (1 / σ ^ 2)).sum) = √(m * T) / σ := by
    rw [zero_add, List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul,
      show (T : ℝ) * (m * (1 / σ ^ 2)) = m * T / σ ^ 2 by ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq hσ.le]
  rwa [e] at h3

/-- **The corrected guarantee for the final model.** The conditions are those of `FedAlg.run_gdp`, and `m T > 0`. For each measurable
function `f` of the final state, each `ε ≥ 0` and `σ > 0` with `G_ε(√(m T)/σ) ≤ δ`, the release of `f` is `(ε, δ)`-close. `G_ε(μ)` is the
Gaussian profile `deltaGauss ε μ`. -/
theorem FedAlg.final_approx (A : FedAlg Ω E Z K) [IsProbabilityMeasure A.init]
    [∀ t, IsMarkovKernel (A.select t)] [∀ t, IsMarkovKernel (A.server t)] {σ : ℝ} (hσ : 0 < σ)
    {m T : ℕ} (hmT : 0 < m * T) {D D' : Fin K → Z} (k₀ : Fin K) (hD : ∀ k, k ≠ k₀ → D' k = D k)
    (hm : ∀ t k j (z : Z), Measurable fun p : Ω × E => A.upd t k j (p.1, A.query t k j p.1 z + p.2))
    (hs : ∀ t j ω, ‖A.query t k₀ j ω (D k₀) - A.query t k₀ j ω (D' k₀)‖ ≤ 1)
    {Θ : Type*} [MeasurableSpace Θ] {f : Ω → Θ} (hf : Measurable f) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (hδ : deltaGauss ε (√(m * T) / σ) ≤ δ) :
    Indist (Curve.approx ε δ) ((A.run σ m T D).map f) ((A.run σ m T D').map f) := by
  have hpos : (0 : ℝ) < m * T := by exact_mod_cast hmT
  have h := ((A.run_gdp hσ m T k₀ hD hm hs).map hf).approx_of_gdp (by positivity) hε
  exact h.mono (Curve.approx_mono le_rfl hδ)

end Rounds

/-! ### The rank-one reconstruction: algebra only -/

/-- **The algebra of the rank-one reconstruction.** Let `b` be the aggregated column, `w ≠ 0` the scalar of the sketch and
`q` a unit vector with `w b = r q` (the QR step of the first sketch). Then `⟨q, b⟩ q = b`: the projection returns the full
aggregate. The Gaussian sketch, the QR and the SVD routines are not in Lean. -/
theorem rankOne_reconstruction {d : ℕ} (b q : EuclideanSpace ℝ (Fin d)) (hq : ‖q‖ = 1) {w r : ℝ}
    (hw : w ≠ 0) (hqr : w • b = r • q) : (inner ℝ q b) • q = b := by
  have hb : b = (w⁻¹ * r) • q := by rw [mul_smul, ← hqr, smul_smul, inv_mul_cancel₀ hw, one_smul]
  rw [hb, inner_smul_right, real_inner_self_eq_norm_sq, hq]
  simp

/-! ### The noise condition in the one-step example -/

/-- **The one-step example satisfies the cited lower bound on the noise.** For the parameters of `fedask_one_step_fails` and each
`n ≥ 1`, the printed noise standard deviation is at least `√C₀` times `q_D √(m / log (2 T q_K/δ))`. So the small noise is not the
reason why this example is outside the cited conditions. The reason is `ε = 1`; `fedask_one_step_fails_each` is the version for each
fixed `ε > 0`. -/
theorem fedask_one_step_regime {C₀ : ℝ} (hC : 0 < C₀) {n : ℕ} (hn : 0 < n) :
    √C₀ * ((1 / n : ℝ) * √((1 : ℕ) / Real.log (2 * (1 : ℕ) * 1 / (1 / (4 * n)))))
      ≤ √(fedaskVar C₀ 1 (1 / (4 * n)) (1 / n) 1 1 1 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ Real.log (8 * n) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hv : fedaskVar C₀ 1 (1 / (4 * n)) (1 / n) 1 1 1 1 = C₀ * (Real.log (8 * n) / n) ^ 2 := by
    unfold fedaskVar
    rw [show (2 : ℝ) / (1 / (4 * n)) = 8 * n by field_simp; norm_num,
      show (2 : ℝ) * (1 : ℕ) * 1 / (1 / (4 * n)) = 8 * n by push_cast; field_simp; norm_num]
    push_cast
    field_simp
  rw [show (2 : ℝ) * (1 : ℕ) * 1 / (1 / (4 * n)) = 8 * n by push_cast; field_simp; norm_num, hv,
    Real.sqrt_mul hC.le, Real.sqrt_sq (by positivity), Nat.cast_one]
  have h1 : √(1 / Real.log (8 * n)) ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    rwa [div_le_one (by linarith)]
  gcongr
  calc 1 / (n : ℝ) * √(1 / Real.log (8 * n)) ≤ 1 / n * 1 := by gcongr
    _ ≤ Real.log (8 * n) / n := by rw [mul_one]; gcongr

/-- **The one-step example does not depend on `ε = 1`.** `K = T = m = q_K = 1`, `q_D = 1/n`, `δ = 1/(4n)`: for each fixed `ε > 0` and
each `C₀ > 0`, the printed variance is not sufficient for all large `n`. So a restriction to `ε < 1` alone does not remove this example.
We do not claim that the example satisfies each premise of the analysis that the paper cites. -/
theorem fedask_one_step_fails_each {C₀ ε : ℝ} (hC : 0 < C₀) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ DP FedAdj (Curve.approx ε (ENNReal.ofReal (1 / (4 * n))))
        (fedAggregate (K := 1) (N := n)
          (fedaskVar C₀ ε (1 / (4 * n)) (1 / n) 1 1 1 1).toNNReal 1) := by
  set c : ℝ := 1 / (64 * C₀ / ε ^ 2 * (1 + Real.exp ε)) with hc
  have hc0 : 0 < c := by positivity
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (c := c) hc0
  have h2 : Filter.Tendsto (fun n : ℕ => (8 : ℝ) * n) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [h2.eventually h1, Filter.eventually_ge_atTop 1] with n hlog hn h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : NeZero n := ⟨by omega⟩
  have h3 := (hockeyStick_oneStep_ge (N := n) _ ε).trans
    (hockeyStick_le_iff.2 (dp_iff.1 h _ _ (fedAdj_oneStepData hn false true)))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hv : fedaskVar C₀ ε (1 / (4 * n)) (1 / n) 1 1 1 1 = C₀ * Real.log (8 * n) ^ 2 / (ε ^ 2 * n ^ 2) := by
    unfold fedaskVar
    rw [show (2 : ℝ) / (1 / (4 * n)) = 8 * n by field_simp; norm_num,
      show (2 : ℝ) * (1 : ℕ) * 1 / (1 / (4 * n)) = 8 * n by push_cast; field_simp; norm_num]
    push_cast
    field_simp
  rw [hv, Real.coe_toNNReal _ (by positivity)] at h3
  simp only [id, Real.norm_eq_abs, abs_pow, sq_abs] at hlog
  rw [abs_of_nonneg (by positivity)] at hlog
  have h6 : 1 / (n : ℝ) + Real.exp ε ≤ 1 + Real.exp ε := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
    linarith
  have h7 : 4 * (C₀ * Real.log (8 * n) ^ 2 / (ε ^ 2 * n ^ 2)) * (1 / n + Real.exp ε)
      ≤ 4 * (C₀ * (c * (8 * n)) / (ε ^ 2 * n ^ 2)) * (1 + Real.exp ε) := by gcongr
  have h8 : 4 * (C₀ * (c * (8 * n)) / (ε ^ 2 * n ^ 2)) * (1 + Real.exp ε) = 1 / (2 * n) := by
    rw [hc]; field_simp; norm_num
  have h9 : 1 / (n : ℝ) - 1 / (2 * n) = 1 / (2 * n) := by field_simp; norm_num
  have h10 : 1 / (4 * (n : ℝ)) < 1 / (2 * n) := by
    apply one_div_lt_one_div_of_lt <;> linarith
  linarith

end DPLean.LocalSteps
