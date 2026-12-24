import DPLean.OneDirection.Dominate
import DPLean.Renyi.Basic

/-!
# A random number of participations in a Rényi bound for the server

**Read this first.**

* The counterexample is for **Poisson participation**: in each round the server selects each client independently with the probability
  `λ`. The text of the paper states this sampling.
* The linear formula `λ T r` **is valid if the number of participations is always the integer `m = λ T`**, the schedule is independent of
  the data and of the later randomness of the mechanism, and the local bound holds for each history (`renyiLE_scheduledServerRun`).
* **Many parameter settings show no violation** of the `(ε, δ)` statement. The slack of the conversion from Rényi to `(ε, δ)` can
  hide the difference. The theorem here is for one explicit setting.
* **The public code was not checked independently.** Only the research note of this project reports that the public accountant uses the
  logarithmic participation formula. The referee did not inspect the implementation. We found no evidence that the reported experiments
  used the linear server expression.
* The Lean proof is about the fixed-scale Gaussian query of Section 5 of the paper with Poisson participation. Algorithm 3 of the
  paper, line 14, divides by the realized size of the local batch. That is a different experiment, and it is not in this file. A
  separate two-record calculation in Section 1.6 of the referee report shows a failure for that reading also.
* The ACM CCS 2024 text was not compared.

## The setting

Source: arXiv 2401.16251v3 (29 June 2024), Section 5.1, equation (8), note (2), and the "Type I" equation before it. The typeset text
calls the result Theorem 1; the HTML text calls it Theorem 3. There are `T` rounds. In each round the server selects each client with
the probability `λ`. A selected client does `τ` local steps of noisy gradient descent with the record rate `q` and the noise `σ`
(clipping norm `L = 1`), and sends its update. The privacy unit is one record. The server is honest but curious: it sees who takes part
and it sees each update. For an integer order `α ≥ 2` the paper has

* the local upper bound `r_α = τ/(α - 1) log A_α(q, σ)` (`printedLocalRho`; the paper writes `ρ^τ`),
* the server parameter (Type I) `λ T r_α` (`printedServerRho`),
* the outsider parameter (Type II) `T/(α - 1) log (1 - λ + λ e^((α - 1) r_α))`,
* the guarantee (equation (8)): the smallest value over the orders of `server parameter + log(1/δ)/(α - 1)`.

Equation (8) does not write the set of orders. This file has the infimum over the integer orders `α ≥ 2` (`printedServerEps`, written
`ε̂`) and, at `q = 1`, the infimum over the real orders `α > 1` (`printedServerEpsReal`).

## The results

The counterexample. Parameters: `λ = 1/100`, `T = τ = q = σ = L = 1`, `δ = 10^-5`.

* `serverView`: the law `(1 - λ) null + λ N(g, 1)` of the server's view, with a public null symbol. `g = 1` with the target record,
  `g = 0` without it. One training example with these laws: take two records with constant unit gradients, remove the first record in
  the neighbouring data set, and set `q = 1`. Both batches are nonempty. For a fixed-scale Gaussian sum, subtract the common unit
  contribution. This gives `N(1, 1)` and `N(0, 1)` for a selected client.
* `renyiLE_local`: the local bound of the paper holds in the example, in both directions, with `r_α = α/2`.
* `printedServerEps_le`, `orderFortyNine_lt`: `ε̂ ≤ 49/200 + log(100000)/48 < 1/2` (order `49`).
* `serverView_event_gt`: for each `ε ≤ 1/2` the event "the client takes part and its update is in `[3/2, 2]`" has
  `P(A) > e^ε Q(A) + 1/3600`.
* `printedServerEps_fails`, `printedServerEps_fails_event`: **the inequality as printed fails for these parameters.** The hockey-stick
  divergence at `ε̂` is above `1/3600`, more than `27` times `δ`. This is so for the minimum over the integer orders and for the infimum
  over all real orders. (By numbers, the exact value at the order `49`, from a working script that is not in the repository, is about `0.002424`,
  about `242` times `δ`.) The direction is "with the record" against "without the record".
* `renyiLE_serverView_iff`, `not_renyiLE_serverView_linear`: the exact Rényi divergence of this view, and the linear Rényi formula fails
  for it at each real order `α > 1` and each `0 < λ < 1`.

The corrected formula.

* `lintegral_rnDeriv_taggedMix`: the exact moment of one tagged round is `1 - λ + λ M`.
* `mul_lt_poissonRho`: `λ r < log (1 - λ + λ e^((α - 1) r))/(α - 1)` for `0 < λ < 1`, `r > 0`.
* `renyiLE_serverRun`: let `α > 1`, and let the release of a selected client have the Rényi bound `r` in one direction, for each
  history. With independent participation at the rate `λ`, the Rényi divergence of the full transcript of the server in this direction
  is at most `T/(α - 1) log (1 - λ + λ e^((α - 1) r))`. Apply it two times for both directions. This is
  the expression that the paper gives for the other observation model.
  `renyiLE_serverRun_rates` permits a rate that depends on the round index (not on the history).
* `hockeyStick_serverRun_le`: the `(ε, δ)` guarantee, with an infimum over any nonempty set of orders. The infimum need not be attained.
* `renyiLE_scheduledServerRun`: with a schedule that is independent of the data and has exactly `m` participations almost surely, the
  parameter `m r` is valid, also when the server sees the schedule. For `m = λ T` this is the printed formula.
  `RenyiLE.hockeyStick_le` gives the `(ε, δ)` statement.

## The proof

The counterexample: on `[3/2, 2]` the likelihood ratio `e^(x - 1/2)` is at least `e`, and the density of `N(1, 1)` is at least `1/5`. The
series of `e^12` gives `log 100000 < 12`. No value of the normal distribution function is necessary.

The corrected formula: the tag is public, so the likelihood ratio is `1` on the branch without the client and `dP/dQ` on the other
branch. A tagged round has the moment `1 - λ + λ M`, where `M` is the moment of the selected client. Adaptive composition multiplies
upper bounds of the conditional moments that hold for each history. Write `a = (α - 1) r`, and let `N` be the number of
participations. The resulting moment bound is `E e^(a N)`. The printed formula has `e^(a E N)`. For `r > 0` and a random `N` that is not
constant, strict convexity gives `E e^(a N) > e^(a E N)`.

By numbers, at the Figure 5 parameters and `q = 1`, the Gaussian server example has a divergence of about `0.00052912` at the minimum
over the integer orders and of about `0.00289555` at the minimum over the real orders. The second value is above `δ = 0.001`. The
caption does not say which accountant or which list of orders made the figure. These calculations are about the analytic formula. They
are not theorems of this file, and they say nothing about the figure itself.

## Verdicts for each version (from the referee report, Section 1.1)

| Version and example | Verdict |
|---|---|
| v1 (29 January 2024), v2 (30 January 2024), v3 (29 June 2024): Section 5 Gaussian mechanism, one round, Poisson selection | CONFIRMED AS PRINTED FAILS |
| v1, v2, v3: Algorithm 3 with its realized batch divisor (a separate two-record example, not in this file) | CONFIRMED AS PRINTED FAILS |
| v1, v2, v3: a fixed count `λ T` of participations, an independent schedule, a local Rényi guarantee for each history | NOT CONFIRMED (the bound is valid) |
| v1, v2, v3: Figure 5 parameters at `q = 1`, integer orders (by numbers, not in this file) | NOT CONFIRMED (no violation) |
| v1, v2, v3: Figure 5 parameters at `q = 1`, real orders (by numbers, not in this file) | CONFIRMED AS PRINTED FAILS |
| ACM CCS 2024, all examples | NOT CONFIRMED (published text not read) |

## Modelling choices (from the referee report, Section 1.3)

| Modelling choice | Verdict |
|---|---|
| Record addition or removal; the target record is in the first data set | MATCHES THE PAPER (equation (6)) |
| Client selection by independent Bernoulli variables, repeated in each round | MATCHES THE PAPER |
| The server knows whether the target client took part | MATCHES THE PAPER |
| An outside observer receives the selection indicator and the updates | DIFFERS (Type II sees the global model) |
| Linear loss, constant unit gradient; one-dimensional model | MATCHES THE PAPER |
| `T = τ = q = σ = L = 1`; `λ = 1/100`, `δ = 10^-5` | MATCHES THE PAPER (permitted values) |
| Fixed public normalization of the noisy sum | MATCHES THE PAPER (Gaussian query in Section 5) |
| Fixed public normalization as a literal reading of Algorithm 3 | DIFFERS (line 14 divides by the realized batch size) |
| Division by the realized local batch size | MATCHES THE PAPER (Algorithm 3, line 14); not used in this file |
| Learning rate `η = 1` | MATCHES THE PAPER |
| `λ T` as a deterministic participation count | DIFFERS (the stated sampling is Poisson) |
| Minimum over all real orders at `q = 1` | A VALID READING. The Gaussian formula is valid for each real `α > 1`. Section 3.2 discusses real orders and finite lists; equation (8) does not write the set |
| A particular finite list of orders in the experiments | CANNOT TELL |
| Empty communication round | MATCHES THE PAPER for the one-round server event; the test event excludes this branch |
| Empty local batch when `q < 1` | CANNOT TELL for Algorithm 3; the example has no empty local batch |

## Which statements of the paper stay valid (from the referee report, Section 1.12)

* The conversion from Rényi to `(ε, δ)`, adaptive Rényi composition, and post-processing by averaging: valid.
* The local bound for the Poisson-sampled Gaussian query with fixed sensitivity and fixed noise scale: valid under its stated order and
  sensitivity hypotheses. The conditional analysis with different record probabilities is valid if these probabilities do not change
  between the two data sets.
* The enhanced two-stage amplification lemma of Section 5.1 and the Type II composition bound: valid if an actual conditional local
  Rényi guarantee holds.
* Type I with an independent schedule and the fixed participation count `λ T`, and Type I with `λ = 1`: valid if the local guarantee
  holds for each history.
* The local bound applied to the realized divisor in Algorithm 3: the proof of the paper does not establish it.
* The privacy parameters from the fitted inverse function: the referee did not verify them.
* The reported utility results: no demonstrated effect from the Type I difference.

## Wording for a public note (from the external audit)

In arXiv 2401.16251v3, Section 5.1, equation (8), note (2), the server calculation uses `λ T ρ^τ`. Under the Poisson client selection
of Section 4.1 and the fixed-scale Gaussian query of Section 5, the inequality as printed fails for these parameters: `λ = 0.01`,
`T = τ = q = σ = L = 1` and `δ = 10^-5`. The server observes the participation and the update of the selected client. Order 49 gives
`ε̂ < 1/2`. Lean proves a remove divergence above `1/3600`. A numerical evaluation at the order 49 gives `ε ≈ 0.484852614` and a
divergence of about `0.002423996`. A valid conditional local Rényi guarantee gives the logarithmic server bound. An independent
schedule with an exactly fixed participation count permits linear composition. This calculation establishes no effect on the reported experiments. The ACM
publication was not compared.

## Limits

* The file proves statements about its own definitions. The counterexample starts from the two output laws. The training algorithm is
  not formalized.
* `printedServerEps` is an infimum over all integer orders `α ≥ 2`. A finite list of orders with `49` in it is also covered:
  `serverView_event_gt` is for each `ε ≤ 1/2`.
* The corrected formula needs a valid local bound for the real release of the client, for each history. The spaces of the observations
  must be countably generated (all standard Borel spaces are).
* The other observations of the server (for example the updates of the other clients) can depend on the target record only through the
  history and the tagged output of the round.

## Earlier work

The logarithmic one-round expression is already in the two-stage amplification analysis of arXiv 2401.16251 (versions 1 to 3). Its
extension to the tagged transcript of the server follows from the moment of the mixture and from adaptive Rényi composition. The
conversion to `(ε, δ)` is standard. The example, the short proof and the tables are from the referee report
`reviews/codex_scan8_multi_check.md`, Sections 1.1 to 1.14. We did not find an earlier report of the Type I difference that this example
shows.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

/-! ### Part A: tools for the Rényi moment -/

section Tools

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {α : ℝ}

/-- A density with a bounded moment gives a Rényi bound. -/
theorem renyiLE_withDensity {ε : ℝ} {Q : Measure Ω} [SigmaFinite Q] {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (h : ∫⁻ x, f x ^ α ∂Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε))) : RenyiLE α ε (Q.withDensity f) Q := by
  refine ⟨withDensity_absolutelyContinuous _ _, le_trans (le_of_eq ?_) h⟩
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity Q hf] with x hx
  rw [hx]

/-- The Rényi divergence of a law from itself is `0`. -/
theorem renyiLE_refl (P : Measure Ω) [IsProbabilityMeasure P] : RenyiLE α 0 P P := by
  have h := renyiLE_withDensity (α := α) (ε := 0) (Q := P) (f := fun _ => 1) measurable_const (by simp)
  simpa using h

/-- A Rényi bound between probability measures is not negative. -/
theorem RenyiLE.nonneg {ε : ℝ} (hα : 1 < α) {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : RenyiLE α ε P Q) : 0 ≤ ε := by
  have h1 := h.measure_rpow_le hα MeasurableSet.univ
  simp only [measure_univ, ENNReal.one_rpow, mul_one, ENNReal.one_le_ofReal, Real.one_le_exp_iff] at h1
  exact nonneg_of_mul_nonneg_right h1 (by linarith)

/-- A map with a measurable left inverse keeps a Rényi bound. -/
theorem RenyiLE.map_leftInverse {ε : ℝ} {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : RenyiLE α ε P Q)
    {T : Ω → Ω'} {g : Ω' → Ω} (hT : Measurable T) (hg : Measurable g) (hgT : ∀ x, g (T x) = x) :
    RenyiLE α ε (P.map T) (Q.map T) := by
  have hm : Measurable fun y => P.rnDeriv Q (g y) := (Measure.measurable_rnDeriv P Q).comp hg
  have e : P.map T = (Q.map T).withDensity fun y => P.rnDeriv Q (g y) := by
    ext S hS
    rw [withDensity_apply _ hS, setLIntegral_map hS hm hT, Measure.map_apply hT hS]
    simp only [hgT]
    exact (Measure.setLIntegral_rnDeriv h.1 _).symm
  rw [e]
  refine renyiLE_withDensity hm ?_
  rw [lintegral_map (hm.pow_const α) hT]
  simpa only [hgT] using h.2

/-- **Adaptive composition of two releases.** The two Rényi bounds of order `α` add. -/
theorem RenyiLE.compProd [MeasurableSpace.CountableOrCountablyGenerated Ω Ω'] (hα : 1 < α) {a b : ℝ}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {κ η : Kernel Ω Ω'} [IsMarkovKernel κ]
    [IsMarkovKernel η] (h : RenyiLE α a P Q) (hκ : ∀ᵐ x ∂Q, RenyiLE α b (κ x) (η x)) :
    RenyiLE α (a + b) (P ⊗ₘ κ) (Q ⊗ₘ η) := by
  have hα0 : 0 ≤ α := by linarith
  refine ⟨h.1.compProd (h.1.ae_le (hκ.mono fun x hx => hx.1)), ?_⟩
  have hk : Measurable fun p : Ω × Ω' => κ.rnDeriv η p.1 p.2 := Kernel.measurable_rnDeriv κ η
  have hu : Measurable fun x => P.rnDeriv Q x ^ α := (Measure.measurable_rnDeriv P Q).pow_const α
  have e : ∫⁻ p, (P ⊗ₘ κ).rnDeriv (Q ⊗ₘ η) p ^ α ∂(Q ⊗ₘ η)
      = ∫⁻ p, P.rnDeriv Q p.1 ^ α * κ.rnDeriv η p.1 p.2 ^ α ∂(Q ⊗ₘ η) := by
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_measure_compProd P Q κ η] with p hp
    rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hα0]
  have hmp : Measurable fun p : Ω × Ω' => P.rnDeriv Q p.1 ^ α * κ.rnDeriv η p.1 p.2 ^ α :=
    (hu.comp measurable_fst).mul (hk.pow_const α)
  rw [e, Measure.lintegral_compProd hmp]
  calc ∫⁻ x, ∫⁻ y, P.rnDeriv Q x ^ α * κ.rnDeriv η x y ^ α ∂(η x) ∂Q
      ≤ ∫⁻ x, P.rnDeriv Q x ^ α * ENNReal.ofReal (Real.exp ((α - 1) * b)) ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [hκ] with x hx
        rw [lintegral_const_mul _ ((Kernel.measurable_rnDeriv_right κ η x).pow_const α)]
        gcongr
        refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hx.2
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
        rw [hy]
    _ = (∫⁻ x, P.rnDeriv Q x ^ α ∂Q) * ENNReal.ofReal (Real.exp ((α - 1) * b)) := lintegral_mul_const _ hu
    _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * a)) * ENNReal.ofReal (Real.exp ((α - 1) * b)) := by
        gcongr
        exact h.2
    _ = ENNReal.ofReal (Real.exp ((α - 1) * (a + b))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

/-- **Adaptive composition of `T` releases.** Round `t` has the bound `b t` for each history. The transcript has the bound
`∑ t < T, b t`. -/
theorem RenyiLE.adaptiveRun {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] (hα : 1 < α)
    {κ η : ∀ t : ℕ, Kernel (Fin t → Y) Y} [∀ t, IsMarkovKernel (κ t)] [∀ t, IsMarkovKernel (η t)] {b : ℕ → ℝ} (T : ℕ)
    (h : ∀ t < T, ∀ x, RenyiLE α (b t) (κ t x) (η t x)) :
    RenyiLE α (∑ t ∈ range T, b t) (adaptiveRun κ T) (adaptiveRun η T) := by
  induction T with
  | zero => simpa [DPLean.adaptiveRun] using renyiLE_refl (α := α) (Measure.dirac (Fin.elim0 : Fin 0 → Y))
  | succ T ih =>
    rw [sum_range_succ, DPLean.adaptiveRun, DPLean.adaptiveRun]
    refine RenyiLE.map_leftInverse (g := fun h => (fun i => h i.castSucc, h (Fin.last T)))
      ((ih fun t ht => h t (by omega)).compProd hα (ae_of_all _ (h T (by omega)))) measurable_snoc (by fun_prop) ?_
    rintro ⟨x, y⟩
    simp

/-- **From Rényi to `(ε, δ)`.** If `D_α(P ‖ Q) ≤ R`, then the hockey-stick divergence at `R + log(1/δ)/(α - 1)` is at most
`δ`. -/
theorem RenyiLE.hockeyStick_le {R δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) {P Q : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (h : RenyiLE α R P Q) :
    hockeyStick (R + Real.log (1 / δ) / (α - 1)) P Q ≤ ENNReal.ofReal δ := by
  have hα1 : 0 < α - 1 := by linarith
  set ε := R + Real.log (1 / δ) / (α - 1) with hε
  set c := ENNReal.ofReal (Real.exp ε) with hc
  have hc0 : c ≠ 0 := by simp [hc, Real.exp_pos]
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  -- one inequality for the density
  have key : ∀ f : ℝ≥0∞, f ≤ c + c ^ (1 - α) * f ^ α := by
    intro f
    rcases le_or_gt f c with hf | hf
    · exact hf.trans le_self_add
    refine le_trans ?_ le_add_self
    rcases eq_or_ne f ∞ with rfl | hft
    · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top]
      simp [ENNReal.rpow_eq_zero_iff, hc0, hct]
    have hf0 : f ≠ 0 := (hc0.bot_lt.trans hf).ne'
    have hneg : f ^ (1 - α) ≤ c ^ (1 - α) := by
      rw [← neg_sub α 1, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
      exact ENNReal.rpow_le_rpow hf.le hα1.le
    calc f = f ^ (1 - α) * f ^ α := by rw [← ENNReal.rpow_add _ _ hf0 hft]; simp
      _ ≤ c ^ (1 - α) * f ^ α := by gcongr
  have hcm : c ^ (1 - α) * ENNReal.ofReal (Real.exp ((α - 1) * R)) = ENNReal.ofReal δ := by
    rw [hc, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul,
      ← Real.exp_add]
    congr 1
    have : ε * (1 - α) + (α - 1) * R = Real.log δ := by
      rw [hε, one_div, Real.log_inv]; field_simp; ring
    rw [this, Real.exp_log hδ]
  have hm := Measure.measurable_rnDeriv P Q
  refine iSup₂_le fun S hS => tsub_le_iff_left.2 ?_
  calc P S = ∫⁻ x in S, P.rnDeriv Q x ∂Q := (Measure.setLIntegral_rnDeriv h.1 S).symm
    _ ≤ ∫⁻ x in S, (c + c ^ (1 - α) * P.rnDeriv Q x ^ α) ∂Q := lintegral_mono fun x => key _
    _ = c * Q S + c ^ (1 - α) * ∫⁻ x in S, P.rnDeriv Q x ^ α ∂Q := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ (hm.pow_const α)]
    _ ≤ c * Q S + c ^ (1 - α) * ENNReal.ofReal (Real.exp ((α - 1) * R)) := by
        gcongr
        exact (setLIntegral_le_lintegral S _).trans h.2
    _ = _ := by rw [hcm]

end Tools

/-! ### Part B: one round with a released participation tag -/

section Tagged

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

/-- One round with a public tag. With the probability `1 - lam` the client is absent and the server sees `inl z`, where `z` has
the law `R`. With the probability `lam` the client takes part and the server sees `inr y`, where `y` has the law `P`. The law `R`
does not depend on the target record. -/
noncomputable def taggedMix (lam : ℝ) (R : Measure Z) (P : Measure Y) : Measure (Z ⊕ Y) :=
  ENNReal.ofReal (1 - lam) • R.map Sum.inl + ENNReal.ofReal lam • P.map Sum.inr

/-- An integral for the tagged law. -/
theorem lintegral_taggedMix (lam : ℝ) (R : Measure Z) (P : Measure Y) {g : Z ⊕ Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(taggedMix lam R P)
      = ENNReal.ofReal (1 - lam) * ∫⁻ z, g (Sum.inl z) ∂(R) + ENNReal.ofReal lam * ∫⁻ y, g (Sum.inr y) ∂P := by
  rw [taggedMix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_map hg measurable_inl,
    lintegral_map hg measurable_inr, smul_eq_mul, smul_eq_mul]

/-- The probability of an event under the tagged law. -/
theorem taggedMix_apply (lam : ℝ) (R : Measure Z) (P : Measure Y) {S : Set (Z ⊕ Y)} (hS : MeasurableSet S) :
    taggedMix lam R P S
      = ENNReal.ofReal (1 - lam) * R (Sum.inl ⁻¹' S) + ENNReal.ofReal lam * P (Sum.inr ⁻¹' S) := by
  simp [taggedMix, Measure.map_apply measurable_inl hS, Measure.map_apply measurable_inr hS]

theorem isProbabilityMeasure_taggedMix {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (R : Measure Z) (P : Measure Y)
    [IsProbabilityMeasure R] [IsProbabilityMeasure P] : IsProbabilityMeasure (taggedMix lam R P) := by
  refine ⟨?_⟩
  rw [taggedMix_apply _ _ _ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp

variable {α : ℝ} {lam : ℝ} {R : Measure Z} {P Q : Measure Y}

/-- The likelihood ratio of the tagged pair: it is `1` on the branch without the client and `dP/dQ` on the other branch. -/
theorem taggedMix_eq_withDensity [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    taggedMix lam R P = (taggedMix lam R Q).withDensity (Sum.elim (fun _ => 1) (P.rnDeriv Q)) := by
  have hm : Measurable (Sum.elim (fun _ : Z => (1 : ℝ≥0∞)) (P.rnDeriv Q)) :=
    measurable_const.sumElim (Measure.measurable_rnDeriv P Q)
  ext S hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_taggedMix _ _ _ (hm.indicator hS), taggedMix_apply _ _ _ hS]
  congr 2
  · rw [← lintegral_indicator_one (measurable_inl hS)]
    rfl
  · rw [← Measure.setLIntegral_rnDeriv hPQ, ← lintegral_indicator (measurable_inr hS)]
    rfl

/-- **The exact moment of one tagged round**: `1 - lam + lam * M`, where `M` is the moment of the release of the client. -/
theorem lintegral_rnDeriv_taggedMix [IsProbabilityMeasure R] [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    ∫⁻ x, (taggedMix lam R P).rnDeriv (taggedMix lam R Q) x ^ α ∂(taggedMix lam R Q)
      = ENNReal.ofReal (1 - lam) + ENNReal.ofReal lam * ∫⁻ y, P.rnDeriv Q y ^ α ∂Q := by
  have hm : Measurable (Sum.elim (fun _ : Z => (1 : ℝ≥0∞)) (P.rnDeriv Q)) :=
    measurable_const.sumElim (Measure.measurable_rnDeriv P Q)
  have : IsFiniteMeasure (taggedMix lam R Q) := by
    refine ⟨?_⟩
    rw [taggedMix_apply _ _ _ MeasurableSet.univ]
    finiteness
  have e : ∀ᵐ x ∂(taggedMix lam R Q), (taggedMix lam R P).rnDeriv (taggedMix lam R Q) x
      = Sum.elim (fun _ : Z => (1 : ℝ≥0∞)) (P.rnDeriv Q) x := by
    rw [taggedMix_eq_withDensity hPQ]
    exact Measure.rnDeriv_withDensity _ hm
  rw [lintegral_congr_ae (e.mono fun x hx => by rw [hx]), lintegral_taggedMix _ _ _ (hm.pow_const α)]
  simp

/-- The corrected Rényi parameter of one round: `log (1 - lam + lam e^((α - 1) r)) / (α - 1)`. -/
noncomputable def poissonRho (lam α r : ℝ) : ℝ := Real.log (1 - lam + lam * Real.exp ((α - 1) * r)) / (α - 1)

lemma poissonRho_arg_pos (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : ℝ) : 0 < 1 - lam + lam * Real.exp x := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  · have := mul_pos h (Real.exp_pos x)
    linarith

lemma exp_poissonRho (hα : 1 < α) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (r : ℝ) :
    Real.exp ((α - 1) * poissonRho lam α r) = 1 - lam + lam * Real.exp ((α - 1) * r) := by
  rw [poissonRho, mul_div_cancel₀ _ (by linarith), Real.exp_log (poissonRho_arg_pos h0 h1 _)]

/-- Certain participation: the parameter is `r`. -/
theorem poissonRho_one (hα : 1 < α) (r : ℝ) : poissonRho 1 α r = r := by
  have : α - 1 ≠ 0 := by linarith
  simp [poissonRho, this]

/-- No participation: the parameter is `0`. -/
theorem poissonRho_zero (α r : ℝ) : poissonRho 0 α r = 0 := by simp [poissonRho]

/-- **The place where the linear formula is too small.** For `0 < lam < 1` and `r > 0` the value `lam * r` is strictly below the
parameter of one tagged round. The reason is the strict convexity of the exponential function. -/
theorem mul_lt_poissonRho (hα : 1 < α) (h0 : 0 < lam) (h1 : lam < 1) {r : ℝ} (hr : 0 < r) :
    lam * r < poissonRho lam α r := by
  have hα1 : 0 < α - 1 := by linarith
  have hx : (α - 1) * r ≠ 0 := (mul_pos hα1 hr).ne'
  have h := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ ((α - 1) * r)) hx.symm (sub_pos.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [poissonRho, lt_div_iff₀ hα1, Real.lt_log_iff_exp_lt (poissonRho_arg_pos h0.le h1.le _)]
  convert h using 2
  ring

/-- **One tagged round.** If the release of a selected client has the bound `r`, then the round has the bound
`poissonRho lam α r`. -/
theorem RenyiLE.taggedMix (hα : 1 < α) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (R : Measure Z) [IsProbabilityMeasure R]
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {r : ℝ} (h : RenyiLE α r P Q) :
    RenyiLE α (poissonRho lam α r) (taggedMix lam R P) (taggedMix lam R Q) := by
  refine ⟨?_, ?_⟩
  · rw [taggedMix_eq_withDensity h.1]
    exact withDensity_absolutelyContinuous _ _
  · rw [lintegral_rnDeriv_taggedMix h.1, exp_poissonRho hα h0 h1, ENNReal.ofReal_add (by linarith) (by positivity),
      ENNReal.ofReal_mul h0]
    gcongr
    exact h.2

end Tagged

/-! ### Part C: the counterexample -/

/-- The server's view of one round. The client takes part with the probability `lam`. If it is absent, the server sees the null
symbol `inl ()`. If it takes part, the server sees its noisy update `inr y` with `y ∼ N(g, 1)`. The value `g` is the sum of the
gradients: `g = 1` with the target record and `g = 0` without it. -/
noncomputable def serverView (lam g : ℝ) : Measure (Unit ⊕ ℝ) := taggedMix lam (Measure.dirac ()) (gaussianReal g 1)

/-- The factor `A_α(q, σ)` of the printed local bound, for an integer order `α`. -/
noncomputable def printedMoment (α : ℕ) (q σ : ℝ) : ℝ :=
  ∑ l ∈ range (α + 1), (α.choose l : ℝ) * (1 - q) ^ (α - l) * q ^ l * Real.exp (l * (l - 1) / (2 * σ ^ 2))

/-- The printed local Rényi parameter `r_α = τ / (α - 1) * log A_α(q, σ)` of `τ` local steps. -/
noncomputable def printedLocalRho (τ : ℕ) (q σ : ℝ) (α : ℕ) : ℝ := τ / (α - 1) * Real.log (printedMoment α q σ)

/-- The printed server parameter (Type I): `λ T r_α`. -/
noncomputable def printedServerRho (lam : ℝ) (T τ : ℕ) (q σ : ℝ) (α : ℕ) : ℝ := lam * T * printedLocalRho τ q σ α

/-- **The printed server guarantee** (equation (8), note (2)): the smallest value over the integer orders `α ≥ 2` of
`λ T r_α + log (1/δ) / (α - 1)`. -/
noncomputable def printedServerEps (lam : ℝ) (T τ : ℕ) (q σ δ : ℝ) : ℝ :=
  ⨅ α : {α : ℕ // 2 ≤ α}, (printedServerRho lam T τ q σ α + Real.log (1 / δ) / ((α : ℕ) - 1))

/-- The same guarantee at `q = 1` over all real orders `α > 1`, with the local Gaussian parameter `r_α = τ α / (2 σ²)`. -/
noncomputable def printedServerEpsReal (lam : ℝ) (T τ : ℕ) (σ δ : ℝ) : ℝ :=
  ⨅ α : {α : ℝ // 1 < α}, (lam * T * (τ * α / (2 * σ ^ 2)) + Real.log (1 / δ) / ((α : ℝ) - 1))

/-- At `q = 1` the printed local parameter is the Gaussian value `τ α / (2 σ²)`. -/
theorem printedLocalRho_one (τ : ℕ) (σ : ℝ) {α : ℕ} (hα : 2 ≤ α) : printedLocalRho τ 1 σ α = τ * α / (2 * σ ^ 2) := by
  have hm : printedMoment α 1 σ = Real.exp (α * (α - 1) / (2 * σ ^ 2)) := by
    rw [printedMoment, sum_range_succ, sum_eq_zero]
    · simp
    · intro l hl
      have : α - l ≠ 0 := by have := mem_range.1 hl; omega
      simp [this]
  have h1 : (α : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ α := by exact_mod_cast hα
    linarith
  rw [printedLocalRho, hm, Real.log_exp]
  field_simp

/-- The value of the printed guarantee at the order `49`. -/
noncomputable def orderFortyNine : ℝ := 49 / 200 + Real.log 100000 / 48

/-- `e₄₉ < 1/2`. The proof uses 17 terms of the series of `e^12`. -/
theorem orderFortyNine_lt : orderFortyNine < 1 / 2 := by
  have h : Real.log 100000 < 12 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 12) 17)
    norm_num [sum_range_succ, Nat.factorial]
  rw [orderFortyNine]
  linarith

/-- For `λ = 1/100`, `T = τ = q = σ = 1`, `δ = 10^-5` the printed guarantee is at most its value at the order `49`. -/
theorem printedServerEps_le : printedServerEps (1 / 100) 1 1 1 1 (1 / 100000) ≤ orderFortyNine := by
  have hb : BddBelow (Set.range fun α : {α : ℕ // 2 ≤ α} =>
      printedServerRho (1 / 100) 1 1 1 1 α + Real.log (1 / (1 / 100000)) / ((α : ℕ) - 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨α, hα⟩, rfl⟩
    have h2 : (2 : ℝ) ≤ α := by exact_mod_cast hα
    have h1 : 0 ≤ (α : ℝ) - 1 := by linarith
    have h3 : 0 ≤ Real.log (1 / (1 / 100000)) := Real.log_nonneg (by norm_num)
    simp only [printedServerRho, printedLocalRho_one _ _ hα]
    positivity
  refine (ciInf_le hb ⟨49, by norm_num⟩).trans (le_of_eq ?_)
  simp only [printedServerRho, printedLocalRho_one 1 1 (show 2 ≤ 49 by norm_num), orderFortyNine]
  norm_num

/-- The same bound for the guarantee over all real orders. -/
theorem printedServerEpsReal_le : printedServerEpsReal (1 / 100) 1 1 1 (1 / 100000) ≤ orderFortyNine := by
  have hb : BddBelow (Set.range fun α : {α : ℝ // 1 < α} =>
      1 / 100 * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * α / (2 * 1 ^ 2)) + Real.log (1 / (1 / 100000)) / ((α : ℝ) - 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨α, hα⟩, rfl⟩
    have h1 : 0 ≤ α - 1 := by linarith
    have h2 : 0 ≤ α := by linarith
    have h3 : 0 ≤ Real.log (1 / (1 / 100000)) := Real.log_nonneg (by norm_num)
    positivity
  refine (ciInf_le hb ⟨49, by norm_num⟩).trans (le_of_eq ?_)
  rw [orderFortyNine]
  norm_num

/-- `N(1, 1)` has the density `e^(x - 1/2)` with respect to `N(0, 1)`. -/
theorem gaussianReal_one_eq_withDensity :
    gaussianReal 1 1 = (gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (Real.exp (x - 1 / 2)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- `N(0, 1)` has the density `e^(1/2 - x)` with respect to `N(1, 1)`. -/
theorem gaussianReal_zero_eq_withDensity :
    gaussianReal 0 1 = (gaussianReal 1 1).withDensity fun x => ENNReal.ofReal (Real.exp (1 / 2 - x)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- An exponential moment of a unit normal law. -/
private lemma lintegral_exp_gaussian (m a b : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * x + b)) ∂(gaussianReal m 1) = ENNReal.ofReal (Real.exp (m * a + a ^ 2 / 2 + b)) := by
  have hi : Integrable (fun x => Real.exp (a * x)) (gaussianReal m 1) := integrable_exp_mul_gaussianReal a
  have hmgf : ∫ x, Real.exp (a * x) ∂(gaussianReal m 1) = Real.exp (m * a + a ^ 2 / 2) := by
    have h := mgf_gaussianReal (HasLaw.id (μ := gaussianReal m 1)) a
    simpa [mgf] using h
  simp only [Real.exp_add _ b]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const _) (ae_of_all _ fun x => by positivity), integral_mul_const, hmgf]

/-- **The exact local moment** of the release of a selected client: `e^((α - 1) α / 2)`. -/
theorem lintegral_rnDeriv_gaussian (α : ℝ) :
    ∫⁻ x, (gaussianReal 1 1).rnDeriv (gaussianReal 0 1) x ^ α ∂(gaussianReal 0 1)
      = ENNReal.ofReal (Real.exp ((α - 1) * (α / 2))) := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (x - 1 / 2)) := by fun_prop
  have e : ∀ᵐ x ∂(gaussianReal 0 1), (gaussianReal 1 1).rnDeriv (gaussianReal 0 1) x ^ α
      = ENNReal.ofReal (Real.exp (α * x + -(α / 2))) := by
    rw [gaussianReal_one_eq_withDensity]
    filter_upwards [Measure.rnDeriv_withDensity (gaussianReal 0 1) hm] with x hx
    rw [hx, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    ring
  rw [lintegral_congr_ae e, lintegral_exp_gaussian]
  congr 2
  ring

/-- **The local bound holds** in the example, in both directions: the release of a selected client has the Rényi parameter `α/2`,
which is the printed local parameter for `τ = q = σ = 1`. -/
theorem renyiLE_local (α : ℝ) :
    RenyiLE α (α / 2) (gaussianReal 1 1) (gaussianReal 0 1) ∧ RenyiLE α (α / 2) (gaussianReal 0 1) (gaussianReal 1 1) := by
  constructor
  · refine ⟨?_, (lintegral_rnDeriv_gaussian α).le⟩
    rw [gaussianReal_one_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  · have h := renyiLE_withDensity (α := α) (ε := α / 2) (Q := gaussianReal 1 1)
      (f := fun x => ENNReal.ofReal (Real.exp (1 / 2 - x))) (by fun_prop) (by
        have e : ∀ x : ℝ, ENNReal.ofReal (Real.exp (1 / 2 - x)) ^ α = ENNReal.ofReal (Real.exp (-α * x + α / 2)) := by
          intro x
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
          congr 2
          ring
        simp only [e]
        rw [lintegral_exp_gaussian]
        apply le_of_eq
        congr 2
        ring)
    rwa [← gaussianReal_zero_eq_withDensity] at h

/-- **The exact Rényi divergence of the server's view** (remove direction): a number `b` is a bound of order `α` exactly when
`b ≥ log (1 - λ + λ e^((α - 1) α / 2)) / (α - 1)`. -/
theorem renyiLE_serverView_iff {lam α b : ℝ} (hα : 1 < α) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    RenyiLE α b (serverView lam 1) (serverView lam 0) ↔ poissonRho lam α (α / 2) ≤ b := by
  have hloc := (renyiLE_local α).1
  constructor
  · intro h
    have h2 := h.2
    rw [serverView, serverView, lintegral_rnDeriv_taggedMix hloc.1, lintegral_rnDeriv_gaussian α, ← ENNReal.ofReal_mul h0,
      ← ENNReal.ofReal_add (by linarith) (by positivity), ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      ← exp_poissonRho hα h0 h1, Real.exp_le_exp] at h2
    exact le_of_mul_le_mul_left h2 (by linarith)
  · intro h
    exact (hloc.taggedMix hα h0 h1 (Measure.dirac ())).mono hα h

/-- **The linear Rényi formula fails at each order** for the one-round view: for `0 < λ < 1` the value `λ r_α = λ α / 2` is not a
bound for the Rényi divergence of order `α`. -/
theorem not_renyiLE_serverView_linear {lam α : ℝ} (hα : 1 < α) (h0 : 0 < lam) (h1 : lam < 1) :
    ¬ RenyiLE α (lam * (α / 2)) (serverView lam 1) (serverView lam 0) := by
  rw [renyiLE_serverView_iff hα h0.le h1.le, not_le]
  exact mul_lt_poissonRho hα h0 h1 (by linarith)

/-- The test event: the client takes part and its update is in `[3/2, 2]`. -/
def serverTestEvent : Set (Unit ⊕ ℝ) := Sum.inr '' Set.Icc (3 / 2) 2

theorem measurableSet_serverTestEvent : MeasurableSet serverTestEvent := measurableSet_Icc.inr_image

/-- The probability of the test event is `λ` times the normal probability of `[3/2, 2]`. -/
theorem serverView_serverTestEvent {lam : ℝ} (h0 : 0 ≤ lam) (g : ℝ) :
    (serverView lam g).real serverTestEvent = lam * (gaussianReal g 1).real (Set.Icc (3 / 2) 2) := by
  have e1 : (Sum.inl ⁻¹' serverTestEvent : Set Unit) = ∅ := by ext; simp [serverTestEvent]
  have e2 : (Sum.inr ⁻¹' serverTestEvent : Set ℝ) = Set.Icc (3 / 2) 2 := Set.preimage_image_eq _ Sum.inr_injective
  rw [measureReal_def, serverView, taggedMix_apply _ _ _ measurableSet_serverTestEvent, e1, e2]
  simp [measureReal_def, ENNReal.toReal_ofReal h0]

/-- The density of `N(1, 1)` is at least `1/5` on `[3/2, 2]`, so the interval has a probability above `1/12`. -/
private lemma interval_prob : 1 / 12 < (gaussianReal 1 1).real (Set.Icc (3 / 2) 2) := by
  have he : Real.exp (1 / 2) < 1.65 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hpi : √(2 * Real.pi) < 2.6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hpi0 : 0 < √(2 * Real.pi) := by positivity
  have hd : ∀ x ∈ Set.Icc (3 / 2 : ℝ) 2, 1 / 5 ≤ gaussianPDFReal 1 1 x := by
    intro x hx
    have h1 : Real.exp (-(1 / 2)) ≤ Real.exp (-(x - 1) ^ 2 / 2) := by
      rw [Real.exp_le_exp]
      nlinarith [hx.1, hx.2]
    have h2 : 1 / 5 ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) := by
      rw [Real.exp_neg, ← mul_inv, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [Real.exp_pos (1 / 2)]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    exact h2.trans (by gcongr)
  have hi : (gaussianReal 1 1).real (Set.Icc (3 / 2) 2) = ∫ x in Set.Icc (3 / 2 : ℝ) 2, gaussianPDFReal 1 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _
  have h := setIntegral_mono_on (μ := volume) (s := Set.Icc (3 / 2 : ℝ) 2) (f := fun _ => (1 / 5 : ℝ))
    (integrableOn_const (by simp)) (integrable_gaussianPDFReal 1 1).integrableOn measurableSet_Icc hd
  rw [hi]
  refine lt_of_lt_of_le ?_ h
  rw [setIntegral_const]
  norm_num [measureReal_def]

/-- On `[3/2, 2]` the likelihood ratio is at least `e`. -/
private lemma interval_ratio :
    Real.exp 1 * (gaussianReal 0 1).real (Set.Icc (3 / 2) 2) ≤ (gaussianReal 1 1).real (Set.Icc (3 / 2) 2) := by
  have h : ENNReal.ofReal (Real.exp 1) * gaussianReal 0 1 (Set.Icc (3 / 2) 2) ≤ gaussianReal 1 1 (Set.Icc (3 / 2) 2) := by
    rw [gaussianReal_one_eq_withDensity, withDensity_apply _ measurableSet_Icc, ← setLIntegral_const]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    linarith [hx.1]
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2

/-- **The explicit event.** For `λ = 1/100` and each `ε ≤ 1/2`, the test event has
`P(A) > e^ε Q(A) + 1/3600`. -/
theorem serverView_event_gt {ε : ℝ} (hε : ε ≤ 1 / 2) :
    Real.exp ε * (serverView (1 / 100) 0).real serverTestEvent + 1 / 3600 < (serverView (1 / 100) 1).real serverTestEvent := by
  rw [serverView_serverTestEvent (by norm_num), serverView_serverTestEvent (by norm_num)]
  have hp := interval_prob
  have hr := interval_ratio
  set p := (gaussianReal 1 1).real (Set.Icc (3 / 2) 2)
  set q := (gaussianReal 0 1).real (Set.Icc (3 / 2) 2)
  have hq : 0 ≤ q := measureReal_nonneg
  have he : Real.exp ε ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hε
  have h32 : 3 / 2 ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp ε * q ≤ Real.exp (1 / 2) * q := by gcongr
  have h4 : 3 / 2 * (Real.exp (1 / 2) * q) ≤ p := by
    refine le_trans ?_ hr
    rw [h2, mul_assoc]
    gcongr
  linarith

/-- The hockey-stick divergence of the server's view is above `1/3600` for each `ε ≤ 1/2`. -/
theorem hockeyStick_serverView_gt {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal (1 / 3600) < hockeyStick ε (serverView (1 / 100) 1) (serverView (1 / 100) 0) := by
  have : ∀ g, IsProbabilityMeasure (serverView (1 / 100) g) := fun g =>
    isProbabilityMeasure_taggedMix (by norm_num) (by norm_num) _ _
  by_contra hcon
  have h := (apply_le_hockeyStick ε (serverView (1 / 100) 1) (serverView (1 / 100) 0) measurableSet_serverTestEvent).trans
    (add_le_add_right (not_lt.1 hcon) _)
  have h2 := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by norm_num)] at h2
  exact absurd (serverView_event_gt hε) (not_lt.2 h2)

/-- **The printed server guarantee as printed fails for these parameters**: `λ = 1/100`, `T = τ = q = σ = 1`, `δ = 10^-5`. The
divergence at the printed `ε` is above `1/3600`, and `1/3600 > 27 δ`. The first part uses integer orders, the second part uses all
real orders. -/
theorem printedServerEps_fails :
    ENNReal.ofReal (1 / 3600) < hockeyStick (printedServerEps (1 / 100) 1 1 1 1 (1 / 100000))
        (serverView (1 / 100) 1) (serverView (1 / 100) 0) ∧
      ENNReal.ofReal (1 / 3600) < hockeyStick (printedServerEpsReal (1 / 100) 1 1 1 (1 / 100000))
        (serverView (1 / 100) 1) (serverView (1 / 100) 0) ∧
      (27 : ℝ) * (1 / 100000) < 1 / 3600 :=
  ⟨hockeyStick_serverView_gt (printedServerEps_le.trans orderFortyNine_lt.le),
    hockeyStick_serverView_gt (printedServerEpsReal_le.trans orderFortyNine_lt.le), by norm_num⟩

/-- The same result for one explicit event `A`: `P(A) > e^ε̂ Q(A) + δ`, where `ε̂` is the printed guarantee over the integer
orders. -/
theorem printedServerEps_fails_event :
    Real.exp (printedServerEps (1 / 100) 1 1 1 1 (1 / 100000)) * (serverView (1 / 100) 0).real serverTestEvent + 1 / 100000
      < (serverView (1 / 100) 1).real serverTestEvent := by
  linarith [serverView_event_gt (printedServerEps_le.trans orderFortyNine_lt.le)]

/-! ### Part D: the corrected formula for `T` adaptive rounds -/

section Rounds

/-- The disjoint union of two countably generated spaces is countably generated. -/
instance countablyGenerated_sum {Z Y : Type*} [mZ : MeasurableSpace Z] [mY : MeasurableSpace Y]
    [hZ : MeasurableSpace.CountablyGenerated Z] [hY : MeasurableSpace.CountablyGenerated Y] :
    MeasurableSpace.CountablyGenerated (Z ⊕ Y) := by
  obtain ⟨a, ha, ea⟩ := hZ.isCountablyGenerated
  obtain ⟨b, hb, eb⟩ := hY.isCountablyGenerated
  set C : Set (Set (Z ⊕ Y)) := {Set.range Sum.inl} ∪ (Set.image Sum.inl '' a ∪ Set.image Sum.inr '' b) with hC
  have hr : MeasurableSet[MeasurableSpace.generateFrom C] (Set.range (Sum.inl : Z → Z ⊕ Y)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h1 : ∀ s, MeasurableSet[mZ] s → MeasurableSet[MeasurableSpace.generateFrom C] (Sum.inl '' s : Set (Z ⊕ Y)) := by
    intro s hs
    rw [ea] at hs
    induction s, hs using MeasurableSpace.generateFrom_induction with
    | hC t ht _ => exact MeasurableSpace.measurableSet_generateFrom (Or.inr (Or.inl ⟨t, ht, rfl⟩))
    | empty => simp
    | compl t _ ih =>
      have : (Sum.inl '' tᶜ : Set (Z ⊕ Y)) = Set.range Sum.inl \ Sum.inl '' t := by
        ext x; rcases x with x | x <;> simp
      rw [this]
      exact hr.diff ih
    | iUnion f _ ih => rw [Set.image_iUnion]; exact MeasurableSet.iUnion ih
  have h2 : ∀ s, MeasurableSet[mY] s → MeasurableSet[MeasurableSpace.generateFrom C] (Sum.inr '' s : Set (Z ⊕ Y)) := by
    intro s hs
    rw [eb] at hs
    induction s, hs using MeasurableSpace.generateFrom_induction with
    | hC t ht _ => exact MeasurableSpace.measurableSet_generateFrom (Or.inr (Or.inr ⟨t, ht, rfl⟩))
    | empty => simp
    | compl t _ ih =>
      have : (Sum.inr '' tᶜ : Set (Z ⊕ Y)) = (Set.range Sum.inl)ᶜ \ Sum.inr '' t := by
        ext x; rcases x with x | x <;> simp
      rw [this]
      exact hr.compl.diff ih
    | iUnion f _ ih => rw [Set.image_iUnion]; exact MeasurableSet.iUnion ih
  refine ⟨C, (Set.countable_singleton _).union ((ha.image _).union (hb.image _)), le_antisymm ?_ ?_⟩
  · intro S hS
    have : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
      ext x; rcases x with x | x <;> simp
    rw [this]
    exact (h1 _ (measurable_inl hS)).union (h2 _ (measurable_inr hS))
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ (rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact measurableSet_range_inl
    · exact MeasurableSet.inl_image (ea ▸ MeasurableSpace.measurableSet_generateFrom ht)
    · exact MeasurableSet.inr_image (eb ▸ MeasurableSpace.measurableSet_generateFrom ht)

variable {H Z Y O : Type*} [MeasurableSpace H] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace O]

/-- One tagged round as a kernel: the laws `R x` and `P x` can depend on the history `x`. -/
noncomputable def taggedKernel (lam : ℝ) (R : Kernel H Z) (P : Kernel H Y) : Kernel H (Z ⊕ Y) where
  toFun x := taggedMix lam (R x) (P x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [taggedMix_apply _ _ _ hS]
    exact ((R.measurable_coe (measurable_inl hS)).const_mul _).add ((P.measurable_coe (measurable_inr hS)).const_mul _)

theorem isMarkovKernel_taggedKernel {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (R : Kernel H Z) (P : Kernel H Y)
    [IsMarkovKernel R] [IsMarkovKernel P] : IsMarkovKernel (taggedKernel lam R P) :=
  ⟨fun x => isProbabilityMeasure_taggedMix h0 h1 (R x) (P x)⟩

/-- **The server's transcript of `T` adaptive rounds.** In round `t` the client takes part with the probability `lam t`.
The history `x : Fin t → (Z ⊕ Y) × O` holds the earlier observations. The server sees
* the tag and `z ∼ R t x` (client absent) or the update `y ∼ P t x` (client present), and
* the other observations `o ∼ K t (x, ·)`, for example the updates of the other clients. Their law can depend on the history and on
  the tagged output of the same round. It does not depend on the target record in another way. -/
noncomputable def serverRun (lam : ℕ → ℝ) (R : ∀ t, Kernel (Fin t → (Z ⊕ Y) × O) Z) (P : ∀ t, Kernel (Fin t → (Z ⊕ Y) × O) Y)
    (K : ∀ t, Kernel ((Fin t → (Z ⊕ Y) × O) × (Z ⊕ Y)) O) (T : ℕ) : Measure (Fin T → (Z ⊕ Y) × O) :=
  adaptiveRun (fun t => taggedKernel (lam t) (R t) (P t) ⊗ₖ K t) T

variable {lam : ℕ → ℝ} {R : ∀ t, Kernel (Fin t → (Z ⊕ Y) × O) Z} {P Q : ∀ t, Kernel (Fin t → (Z ⊕ Y) × O) Y}
  {K : ∀ t, Kernel ((Fin t → (Z ⊕ Y) × O) × (Z ⊕ Y)) O} [∀ t, IsMarkovKernel (R t)] [∀ t, IsMarkovKernel (P t)]
  [∀ t, IsMarkovKernel (Q t)] [∀ t, IsMarkovKernel (K t)]

theorem isProbabilityMeasure_serverRun (hlam : ∀ t, 0 ≤ lam t ∧ lam t ≤ 1) (T : ℕ) :
    IsProbabilityMeasure (serverRun lam R P K T) := by
  have : ∀ t, IsMarkovKernel (taggedKernel (lam t) (R t) (P t)) := fun t =>
    isMarkovKernel_taggedKernel (hlam t).1 (hlam t).2 _ _
  rw [serverRun]
  infer_instance

variable [MeasurableSpace.CountablyGenerated Z] [MeasurableSpace.CountablyGenerated Y] [MeasurableSpace.CountablyGenerated O]

/-- **The transcript with a participation rate for each round.** If the release of the selected client in round `t` has the Rényi
bound `r` of order `α` for each history, then the full transcript has the bound `∑ t < T, poissonRho (lam t) α r`. -/
theorem renyiLE_serverRun_rates {α r : ℝ} (hα : 1 < α) (hlam : ∀ t, 0 ≤ lam t ∧ lam t ≤ 1) (T : ℕ)
    (h : ∀ t < T, ∀ x, RenyiLE α r (P t x) (Q t x)) :
    RenyiLE α (∑ t ∈ range T, poissonRho (lam t) α r) (serverRun lam R P K T) (serverRun lam R Q K T) := by
  have hP : ∀ t, IsMarkovKernel (taggedKernel (lam t) (R t) (P t)) := fun t =>
    isMarkovKernel_taggedKernel (hlam t).1 (hlam t).2 _ _
  have hQ : ∀ t, IsMarkovKernel (taggedKernel (lam t) (R t) (Q t)) := fun t =>
    isMarkovKernel_taggedKernel (hlam t).1 (hlam t).2 _ _
  refine RenyiLE.adaptiveRun hα T fun t ht x => ?_
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR]
  have h1 : RenyiLE α (poissonRho (lam t) α r) (taggedKernel (lam t) (R t) (P t) x) (taggedKernel (lam t) (R t) (Q t) x) :=
    (h t ht x).taggedMix hα (hlam t).1 (hlam t).2 (R t x)
  simpa using h1.compProd hα (ae_of_all _ fun y => renyiLE_refl ((K t).sectR x y))

/-- **The corrected formula.** With Poisson participation at the rate `p` in each of `T` rounds, the transcript of the server has the
Rényi parameter `T / (α - 1) * log (1 - p + p e^((α - 1) r))`. Exchange `P` and `Q` for the other direction. -/
theorem renyiLE_serverRun {α r p : ℝ} (hα : 1 < α) (h0 : 0 ≤ p) (h1 : p ≤ 1) (T : ℕ)
    (h : ∀ t < T, ∀ x, RenyiLE α r (P t x) (Q t x)) :
    RenyiLE α (T / (α - 1) * Real.log (1 - p + p * Real.exp ((α - 1) * r)))
      (serverRun (fun _ => p) R P K T) (serverRun (fun _ => p) R Q K T) := by
  have := renyiLE_serverRun_rates (R := R) (K := K) hα (fun _ => ⟨h0, h1⟩) T h
  convert this using 1
  rw [sum_const, card_range, nsmul_eq_mul, poissonRho]
  ring

/-- **The corrected `(ε, δ)` guarantee.** Let `A` be a nonempty set of orders `α > 1`, and let the release of the selected client have
the Rényi parameter `r α` for each `α ∈ A`, for each history. Then the hockey-stick divergence of the transcript at
`inf_{α ∈ A} (T / (α - 1) * log (1 - p + p e^((α - 1) r_α)) + log (1/δ) / (α - 1))` is at most `δ`. The infimum need not be
attained. -/
theorem hockeyStick_serverRun_le {p δ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (T : ℕ) {A : Set ℝ}
    (hA : A.Nonempty) (hA1 : ∀ α ∈ A, 1 < α) {r : ℝ → ℝ} (h : ∀ α ∈ A, ∀ t < T, ∀ x, RenyiLE α (r α) (P t x) (Q t x)) :
    hockeyStick (sInf ((fun α => T / (α - 1) * Real.log (1 - p + p * Real.exp ((α - 1) * r α)) + Real.log (1 / δ) / (α - 1)) '' A))
      (serverRun (fun _ => p) R P K T) (serverRun (fun _ => p) R Q K T) ≤ ENNReal.ofReal δ := by
  have hp1 := isProbabilityMeasure_serverRun (R := R) (P := P) (K := K) (fun _ => ⟨h0, h1⟩) T
  have hq1 := isProbabilityMeasure_serverRun (R := R) (P := Q) (K := K) (fun _ => ⟨h0, h1⟩) T
  set f := fun α => T / (α - 1) * Real.log (1 - p + p * Real.exp ((α - 1) * r α)) + Real.log (1 / δ) / (α - 1) with hf
  have hren := fun α (hα : α ∈ A) => renyiLE_serverRun (R := R) (K := K) (hA1 α hα) h0 h1 T (h α hα)
  have hbdd : BddBelow (f '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    have h2 := (hren α hα).nonneg (hA1 α hα)
    have h3 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have h4 : 0 < α - 1 := by linarith [hA1 α hα]
    exact add_nonneg h2 (div_nonneg h3 h4.le)
  refine iSup₂_le fun S hS => tsub_le_iff_left.2 ?_
  have hcl : IsClosed {e : ℝ | serverRun (fun _ => p) R P K T S
      ≤ ENNReal.ofReal (Real.exp e) * serverRun (fun _ => p) R Q K T S + ENNReal.ofReal δ} := by
    refine isClosed_le continuous_const (Continuous.add ?_ continuous_const)
    exact ENNReal.continuous_mul_const (measure_ne_top _ _) |>.comp (ENNReal.continuous_ofReal.comp Real.continuous_exp)
  refine hcl.closure_subset_iff.2 ?_ (csInf_mem_closure (hA.image f) hbdd)
  rintro _ ⟨α, hα, rfl⟩
  exact tsub_le_iff_left.1 ((le_iSup₂ (f := fun (S : Set _) (_ : MeasurableSet S) => serverRun (fun _ => p) R P K T S
    - ENNReal.ofReal (Real.exp (f α)) * serverRun (fun _ => p) R Q K T S) S hS).trans
      ((hren α hα).hockeyStick_le (hA1 α hα) hδ))

/-! ### Part E: a fixed number of participations -/

/-- The participation rates of a fixed schedule `s`: `1` in the rounds of the schedule, `0` in the other rounds. -/
def scheduleRate {T : ℕ} (s : Fin T → Bool) (t : ℕ) : ℝ := if h : t < T then (if s ⟨t, h⟩ then 1 else 0) else 0

lemma scheduleRate_mem {T : ℕ} (s : Fin T → Bool) (t : ℕ) : 0 ≤ scheduleRate s t ∧ scheduleRate s t ≤ 1 := by
  unfold scheduleRate
  split_ifs <;> norm_num

/-- The transcript with a random schedule that the server sees. The schedule has the law `ν`, which does not depend on the data. Given
the schedule `s`, the client takes part exactly in the rounds `t` with `s t = true`. -/
noncomputable def scheduledServerRun {T : ℕ} (ν : Measure (Fin T → Bool)) (R : ∀ t, Kernel (Fin t → (Z ⊕ Y) × O) Z)
    (P : ∀ t, Kernel (Fin t → (Z ⊕ Y) × O) Y) (K : ∀ t, Kernel ((Fin t → (Z ⊕ Y) × O) × (Z ⊕ Y)) O) :
    Measure ((Fin T → Bool) × (Fin T → (Z ⊕ Y) × O)) :=
  ν ⊗ₘ Kernel.ofFunOfCountable fun s => serverRun (scheduleRate s) R P K T

/-- **The linear formula is valid for a fixed number of participations.** If the schedule has exactly `m` participations almost
surely, then the transcript together with the schedule has the Rényi parameter `m r`. For `m = λ T` this is the printed value
`λ T r`. -/
theorem renyiLE_scheduledServerRun {α r : ℝ} (hα : 1 < α) {T m : ℕ} (ν : Measure (Fin T → Bool)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ s ∂ν, (univ.filter fun i => s i = true).card = m) (h : ∀ t < T, ∀ x, RenyiLE α r (P t x) (Q t x)) :
    RenyiLE α (m * r) (scheduledServerRun ν R P K) (scheduledServerRun ν R Q K) := by
  have hP : IsMarkovKernel (Kernel.ofFunOfCountable fun s : Fin T → Bool => serverRun (scheduleRate s) R P K T) :=
    ⟨fun s => isProbabilityMeasure_serverRun (scheduleRate_mem s) T⟩
  have hQ : IsMarkovKernel (Kernel.ofFunOfCountable fun s : Fin T → Bool => serverRun (scheduleRate s) R Q K T) :=
    ⟨fun s => isProbabilityMeasure_serverRun (scheduleRate_mem s) T⟩
  rw [← zero_add ((m : ℝ) * r)]
  refine (renyiLE_refl ν).compProd hα ?_
  filter_upwards [hν] with s hs
  have h1 := renyiLE_serverRun_rates (R := R) (K := K) hα (scheduleRate_mem s) T h
  have e : ∑ t ∈ range T, poissonRho (scheduleRate s t) α r = m * r := by
    rw [← hs, ← Fin.sum_univ_eq_sum_range, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : s i = true
    · simp [scheduleRate, hi, poissonRho_one hα]
    · simp [scheduleRate, hi, poissonRho_zero]
  rw [e] at h1
  exact h1

end Rounds

end DPLean
