import DPLean.Sampling.TwoLevelHospital
import DPLean.MultiAttribution.Refute

/-!
# Two-level sampling against flat sampling: three crossings after two steps

## The setting

The privacy unit is one hospital with `K` patients. `DPLean.Sampling.TwoLevelHospital` compares two samplers for one step: two-level
sampling (the hospital takes part with the probability `h`, then each of its patients with the probability `u`) and flat sampling (each
patient with the probability `h u`). For one step, `K ≥ 2`, `0 < h < 1`, `0 < u ≤ 1` and `σ > 0`, the two privacy curves cross exactly
once on `ε ≥ 0` (`hospitalCurve_unique_crossing`).

This file has `T` steps. The output with the hospital is `hospitalSteps T w σ`, the product of `T` copies of the one-step output
`hospitalOutput w σ`. The output without the hospital is the noise `N(0, σ² I)` in `T` coordinates. Each sampled patient adds the
gradient `1`. So the two pairs are the outputs for a hospital in which all gradients are constantly `1`.

## The results

A research note of this project conjectured: for each `T` the difference of the two curves has at most one sign change on `ε ≥ 0`.
This conjecture is false. The example has `K = 2` patients, `T = 2` steps, `h = 1/2`, `u = 1` and `σ = 1/100`.

* `hospitalStepsDiff_values`: the difference (two-level minus flat) at the levels `2500`, `7500`, `22500`, `27500` is `-3/16`, `1/16`,
  `-1/16`, `3/16`, with errors below `2 · 10⁻¹⁴`.
* `hospitalStepsDiff_signs`, `hospitalStepsCurve_signs`: the four signs `-, +, -, +`, for the remove direction and for the two-sided
  curves (the maximum of the two directions).
* `hospitalStepsCurve_three_crossings`: the two-sided curves are equal at three different positive levels, one in each of the
  intervals `(2500, 7500)`, `(7500, 22500)` and `(22500, 27500)`.
* `not_forall_atMostOneSignChange`: the conjecture of the note is false.

These results are more general.

* `mixCall_le`, `le_mixCall`: bounds for the hockey-stick divergence between a finite mixture of Gaussian shifts and the centered
  Gaussian with the same isotropic noise `σ > 0`, in finite dimension.
* `abs_mixCall_sub_lt`: the central lemma for two steps and counts in `{0, 1, 2}`.
* `continuous_mixCall`, `continuous_hospitalStepsDiff`: the curves are continuous in `ε`.
* `hospitalSteps_add_le_remove`: for each probability law of the count and `ε ≥ 0`, the remove divergence of `T` steps is at least the
  add divergence.

The meaning: after composition, the order of these two privacy curves can change more than one time when `ε` increases. The example has a
very small noise, and the four levels of `ε` are between `2500` and `27500`. It shows that the crossing conjecture without restrictions is false, in a regime that is
extreme and not realistic.

## The proof

The noise is so small that the nine possible shifts `v` in `{0, 1, 2}²` are far from each other. The log-likelihood ratio of the shift
`v` against the centered Gaussian has the mean `‖v‖² / (2 σ²) = 5000 ‖v‖²` under the shifted Gaussian. At a level
`ε = 5000 (N + 1/2)` a shift with `‖v‖² > N` gives almost its full weight to the hockey-stick value, and each other shift gives almost
nothing. So the value is near the total probability of the shifts with `‖v‖² > N`. The squared
lengths are `0, 1, 2, 4, 5, 8`. Two-level sampling has only the counts `0` and `2`, so its probabilities are `3/4, 3/4, 1/4, 1/4` for
`N = 0, 1, 4, 5`. Flat sampling has `15/16, 11/16, 5/16, 1/16`.

The referee report uses Chebyshev's inequality for the error (`1/64`). This file uses exponential moments. For a log-likelihood ratio
`L` and `0 ≤ s ≤ 1`: `(e^L - e^ε)₊ ≤ e^((1 + s) L - s ε)` and `min(e^L, e^ε) ≤ e^((1 - s) L + s ε)`. The means of the right sides under
the noise have a closed form (`integral_exp_shiftLLR`). With `s = 1/20` each error term is at most `e^(-50)`. The intermediate value
theorem gives the three crossings.

## Limits

* The file proves at least three crossings, not exactly three.
* The theorem that the crossing is unique for one step stays valid under its hypotheses (`K ≥ 2`, `0 < h < 1`, `0 < u ≤ 1`, `σ > 0`). It
  does not extend to each number of steps.
* The random search of the note used `σ` between `0.5` and `5` and found no second sign change. This file says nothing about that range.
* The pairs are definitions here. The file does not prove that they dominate the `T` steps for each choice of the gradients.
* The observer sees only the noisy sums. The indicators and the numbers of sampled patients stay hidden.

## Earlier work

The source is the referee report `reviews/codex_scan8_multi_check.md`, Section 3. The conjecture about the crossings is from our own
research note (an internal note of this project, item M6). It is not a statement of a published paper.

* Conjecture 1 of arXiv 2407.07737v1 is a different statement: it compares calibrated noise multipliers. This file proves only the
  statements about the crossings. At `u = 1`, a rescaling of the two-level transcript connects its count law with user-level sampling.
  A separate calibration argument shows that the same example also violates the noise-multiplier inequality of the arXiv version at
  `K = T = 2`, `p = q = 1/2`, `ε = 22500` and `δ = 9/32`. The external audit (`reviews/codex_scan8_lean_audit_b7.md`, Section 5.5)
  checked this argument in its own scratch Lean; it is not a theorem of this file. It is also not a new refutation: the library already
  has general counterexamples to that conjecture in `DPLean/Literature/ElsUlsInterior.lean`.
* arXiv 2401.10294 has the accounting of products of Gaussian mixtures.
* We did not find a construction with more than one crossing for these two count laws in another source.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

/-- The output of `T` independent steps for the hospital. In each step the number of its sampled patients has the law `w`, the
gradient of each sampled patient is `1`, and the noise is `N(0, σ²)`. The output without the hospital is `noisePi fun _ => σ`. -/
noncomputable def hospitalSteps (T : ℕ) {K : ℕ} (w : Fin (K + 1) → ℝ) (σ : ℝ≥0) : Measure (Fin T → ℝ) :=
  Measure.pi fun _ => hospitalOutput w σ

variable {T K : ℕ} {w : Fin (K + 1) → ℝ} {σ : ℝ≥0}

/-! ### `T` steps as a finite mixture -/

/-- `T` steps are a finite mixture of Gaussian products. -/
theorem hospitalSteps_eq_sum (hw : ∀ j, 0 ≤ w j) :
    hospitalSteps T w σ = ∑ c : Fin T → Fin (K + 1), ENNReal.ofReal (∏ t, w (c t)) •
      Measure.pi fun t => gaussianReal ((c t : ℕ) : ℝ) (σ ^ 2) := by
  have : IsFiniteMeasure (hospitalOutput w σ) := by
    refine ⟨?_⟩
    simp only [hospitalOutput, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.ofReal_lt_top
  refine Measure.pi_eq fun s hs => ?_
  simp only [hospitalOutput, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun t _ => hw _]

/-! ### Finite mixtures of shifted Gaussians -/

section Mixture

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The log-likelihood ratio of `N(m, σ² I)` against `N(0, σ² I)`. -/
noncomputable def shiftLLR (σ : ℝ≥0) (m y : ι → ℝ) : ℝ := ∑ t, (m t * y t / σ ^ 2 - m t ^ 2 / (2 * σ ^ 2))

/-- Its mean under `N(m, σ² I)`. -/
noncomputable def shiftKL (σ : ℝ≥0) (m : ι → ℝ) : ℝ := (∑ t, m t ^ 2) / (2 * σ ^ 2)

lemma prod_gexp_eq (σ : ℝ≥0) (m y : ι → ℝ) : ∏ t, gexp σ (m t) (y t) = Real.exp (shiftLLR σ m y) := by
  simp only [gexp, shiftLLR, Real.exp_sum]

private lemma exp_mul_shiftLLR (σ : ℝ≥0) (m y : ι → ℝ) (a : ℝ) : Real.exp (a * shiftLLR σ m y)
    = ∏ t, (Real.exp (a * m t / σ ^ 2 * y t) * Real.exp (-(a * m t ^ 2 / (2 * σ ^ 2)))) := by
  simp only [← Real.exp_add, ← Real.exp_sum, shiftLLR, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

lemma integrable_exp_shiftLLR (σ : ℝ≥0) (m : ι → ℝ) (a : ℝ) :
    Integrable (fun y => Real.exp (a * shiftLLR σ m y)) (noisePi fun _ : ι => σ) := by
  simp only [exp_mul_shiftLLR]
  exact Integrable.fintype_prod (f := fun t x => Real.exp (a * m t / σ ^ 2 * x) * Real.exp (-(a * m t ^ 2 / (2 * σ ^ 2))))
    fun t => (integrable_exp_mul_gaussianReal _).mul_const _

/-- The moments of the likelihood ratio: `E[exp (a L)] = exp (a (a - 1) k)` under the noise, where `k = ‖m‖² / (2 σ²)`. -/
lemma integral_exp_shiftLLR (hσ : σ ≠ 0) (m : ι → ℝ) (a : ℝ) :
    ∫ y, Real.exp (a * shiftLLR σ m y) ∂(noisePi fun _ : ι => σ) = Real.exp (a * (a - 1) * shiftKL σ m) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  simp only [exp_mul_shiftLLR]
  rw [noisePi, integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun t x => Real.exp (a * m t / σ ^ 2 * x) * Real.exp (-(a * m t ^ 2 / (2 * σ ^ 2)))), shiftKL, Finset.sum_div,
    Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun t _ => ?_
  have h := mgf_gaussianReal (p := gaussianReal 0 (σ ^ 2)) (X := id) (μ := 0) (v := σ ^ 2) HasLaw.id (a * m t / σ ^ 2)
  simp only [mgf, id] at h
  rw [integral_mul_const, h, ← Real.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The hockey-stick value of a finite mixture of shifted Gaussians as an integral. -/
noncomputable def mixCall (σ : ℝ≥0) (p : κ → ℝ) (m : κ → ι → ℝ) (ε : ℝ) : ℝ :=
  ∫ y, max (∑ c, p c * Real.exp (shiftLLR σ (m c) y) - Real.exp ε) 0 ∂(noisePi fun _ : ι => σ)

private lemma integrable_mix (σ : ℝ≥0) (p : κ → ℝ) (m : κ → ι → ℝ) :
    Integrable (fun y => ∑ c, p c * Real.exp (shiftLLR σ (m c) y)) (noisePi fun _ : ι => σ) :=
  integrable_finsetSum _ fun c _ => by simpa using (integrable_exp_shiftLLR σ (m c) 1).const_mul (p c)

/-- The hockey-stick divergence of a finite mixture of shifted Gaussians from the noise is `mixCall`. -/
theorem hockeyStick_mixture_eq (hσ : σ ≠ 0) {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c) (m : κ → ι → ℝ) (ε : ℝ) :
    hockeyStick ε (∑ c, ENNReal.ofReal (p c) • Measure.pi fun t => gaussianReal (m c t) (σ ^ 2)) (noisePi fun _ : ι => σ)
      = ENNReal.ofReal (mixCall σ p m ε) := by
  have hi := integrable_mix σ p m
  have hm : Measurable fun y : ι → ℝ => ∑ c, p c * Real.exp (shiftLLR σ (m c) y) := by unfold shiftLLR; fun_prop
  have h := TwoMix.hockeyStick_densities (μ := noisePi fun _ : ι => σ) hm (r := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (integrable_const 1) ε
  have h1 : (noisePi fun _ : ι => σ).withDensity (fun _ => ENNReal.ofReal 1) = noisePi fun _ : ι => σ := by simp
  rw [h1] at h
  rw [sum_smul_pi_gaussian hσ hp]
  simp only [prod_gexp_eq]
  have hi2 : Integrable (fun y => max (∑ c, p c * Real.exp (shiftLLR σ (m c) y) - Real.exp ε) 0) (noisePi fun _ : ι => σ) :=
    (hi.sub (integrable_const _)).pos_part
  rw [h, mixCall, ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun z => le_max_right _ _)]
  refine lintegral_congr fun z => ?_
  rw [mul_one, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

/-- `|H_ε - H_ε'| ≤ |e^ε - e^ε'|`, so the curve is continuous. -/
theorem continuous_mixCall (σ : ℝ≥0) (p : κ → ℝ) (m : κ → ι → ℝ) : Continuous (mixCall σ p m) := by
  have hi := integrable_mix σ p m
  refine continuous_iff_continuousAt.2 fun ε₀ => ?_
  have hint : ∀ ε : ℝ, Integrable (fun y => max (∑ c, p c * Real.exp (shiftLLR σ (m c) y) - Real.exp ε) 0)
      (noisePi fun _ : ι => σ) := fun ε => (hi.sub (integrable_const _)).pos_part
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (g := fun ε => |Real.exp ε - Real.exp ε₀|)
    (fun ε => ?_) ?_)
  · rw [Real.dist_eq, mixCall, mixCall, ← integral_sub (hint ε) (hint ε₀)]
    refine (abs_integral_le_integral_abs).trans ((integral_mono ((hint ε).sub (hint ε₀)).abs
      (integrable_const |Real.exp ε - Real.exp ε₀|) fun y => ?_).trans (by simp))
    refine (abs_max_sub_max_le_abs _ _ 0).trans (le_of_eq ?_)
    rw [abs_sub_comm (Real.exp ε)]
    congr 1
    ring
  · have : Filter.Tendsto (fun ε => |Real.exp ε - Real.exp ε₀|) (nhds ε₀) (nhds |Real.exp ε₀ - Real.exp ε₀|) :=
      ((Real.continuous_exp.sub continuous_const).abs).tendsto ε₀
    simpa using this

/-- **Upper bound.** Let `k c = ‖m c‖² / (2 σ²)`. For each set `B` of indices and each `s ≥ 0`, the hockey-stick value of the mixture
is at most the weight of `B` plus an exponentially small term for each index outside `B`. The bound is useful if `B` has all the
indices with `k c` near or above `ε`. -/
theorem mixCall_le (hσ : σ ≠ 0) {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) (m : κ → ι → ℝ) (ε : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (B : Finset κ) [DecidableEq κ] :
    mixCall σ p m ε ≤ ∑ c ∈ B, p c + ∑ c ∈ Bᶜ, p c * Real.exp (s * ((1 + s) * shiftKL σ (m c) - ε)) := by
  have hi1 : ∀ c, Integrable (fun y => p c * Real.exp (shiftLLR σ (m c) y)) (noisePi fun _ : ι => σ) := fun c => by
    simpa using (integrable_exp_shiftLLR σ (m c) 1).const_mul (p c)
  have hi2 : ∀ c, Integrable (fun y => p c * (Real.exp (-(s * ε)) * Real.exp ((1 + s) * shiftLLR σ (m c) y)))
      (noisePi fun _ : ι => σ) := fun c => ((integrable_exp_shiftLLR σ (m c) (1 + s)).const_mul _).const_mul _
  have e : ∑ c ∈ B, p c + ∑ c ∈ Bᶜ, p c * Real.exp (s * ((1 + s) * shiftKL σ (m c) - ε))
      = ∫ y, (∑ c ∈ B, p c * Real.exp (shiftLLR σ (m c) y)
        + ∑ c ∈ Bᶜ, p c * (Real.exp (-(s * ε)) * Real.exp ((1 + s) * shiftLLR σ (m c) y))) ∂(noisePi fun _ : ι => σ) := by
    rw [integral_add (integrable_finsetSum _ fun c _ => hi1 c) (integrable_finsetSum _ fun c _ => hi2 c),
      integral_finsetSum _ fun c _ => hi1 c, integral_finsetSum _ fun c _ => hi2 c]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      have := integral_exp_shiftLLR hσ (m c) 1
      simp only [one_mul, sub_self, zero_mul, Real.exp_zero] at this
      rw [integral_const_mul, this, mul_one]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_const_mul, integral_const_mul, integral_exp_shiftLLR hσ, ← Real.exp_add]
      congr 2
      ring
  rw [e]
  refine integral_mono ((integrable_mix σ p m).sub (integrable_const _)).pos_part
    ((integrable_finsetSum _ fun c _ => hi1 c).add (integrable_finsetSum _ fun c _ => hi2 c)) fun y => ?_
  have hB : 0 ≤ ∑ c ∈ B, p c * Real.exp (shiftLLR σ (m c) y) :=
    Finset.sum_nonneg fun c _ => mul_nonneg (hp c) (Real.exp_pos _).le
  have hBc : 0 ≤ ∑ c ∈ Bᶜ, p c * (Real.exp (-(s * ε)) * Real.exp ((1 + s) * shiftLLR σ (m c) y)) :=
    Finset.sum_nonneg fun c _ => mul_nonneg (hp c) (by positivity)
  refine max_le ?_ (add_nonneg hB hBc)
  have e2 : ∑ c, p c * Real.exp (shiftLLR σ (m c) y) - Real.exp ε
      = ∑ c ∈ B, p c * (Real.exp (shiftLLR σ (m c) y) - Real.exp ε)
        + ∑ c ∈ Bᶜ, p c * (Real.exp (shiftLLR σ (m c) y) - Real.exp ε) := by
    rw [Finset.sum_add_sum_compl]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  rw [e2]
  refine add_le_add (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos ε]) (hp c))
    (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hp c))
  -- `e^L - e^ε ≤ e^((1 + s) L - s ε)`
  rw [← Real.exp_add]
  rcases le_total (shiftLLR σ (m c) y) ε with h | h
  · linarith [Real.exp_le_exp.2 h, Real.exp_pos (-(s * ε) + (1 + s) * shiftLLR σ (m c) y)]
  · have : Real.exp (shiftLLR σ (m c) y) ≤ Real.exp (-(s * ε) + (1 + s) * shiftLLR σ (m c) y) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith [Real.exp_pos ε]

/-- **Lower bound.** For each set `B` of indices and each `s` in `[0, 1]`, the hockey-stick value of the mixture is at least the weight
of `B` minus an exponentially small term for each index in `B`. The bound is useful if `k c` is larger than `ε` for each `c` in `B`. -/
theorem le_mixCall (hσ : σ ≠ 0) {p : κ → ℝ} (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) (m : κ → ι → ℝ) (ε : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (B : Finset κ) :
    ∑ c ∈ B, p c - ∑ c ∈ B, Real.exp (s * (ε - (1 - s) * shiftKL σ (m c))) ≤ mixCall σ p m ε := by
  have hi1 : ∀ c, Integrable (fun y => p c * Real.exp (shiftLLR σ (m c) y)) (noisePi fun _ : ι => σ) := fun c => by
    simpa using (integrable_exp_shiftLLR σ (m c) 1).const_mul (p c)
  have hi2 : ∀ c, Integrable (fun y => Real.exp (s * ε) * Real.exp ((1 - s) * shiftLLR σ (m c) y))
      (noisePi fun _ : ι => σ) := fun c => (integrable_exp_shiftLLR σ (m c) (1 - s)).const_mul _
  have e : ∑ c ∈ B, p c - ∑ c ∈ B, Real.exp (s * (ε - (1 - s) * shiftKL σ (m c)))
      = ∫ y, (∑ c ∈ B, p c * Real.exp (shiftLLR σ (m c) y)
        - ∑ c ∈ B, Real.exp (s * ε) * Real.exp ((1 - s) * shiftLLR σ (m c) y)) ∂(noisePi fun _ : ι => σ) := by
    rw [integral_sub (integrable_finsetSum _ fun c _ => hi1 c) (integrable_finsetSum _ fun c _ => hi2 c),
      integral_finsetSum _ fun c _ => hi1 c, integral_finsetSum _ fun c _ => hi2 c]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      have := integral_exp_shiftLLR hσ (m c) 1
      simp only [one_mul, sub_self, zero_mul, Real.exp_zero, mul_zero] at this
      rw [integral_const_mul, this, mul_one]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_const_mul, integral_exp_shiftLLR hσ, ← Real.exp_add]
      congr 1
      ring
  rw [e]
  refine integral_mono ((integrable_finsetSum _ fun c _ => hi1 c).sub (integrable_finsetSum _ fun c _ => hi2 c))
    ((integrable_mix σ p m).sub (integrable_const _)).pos_part fun y => ?_
  have hx : ∀ c, 0 ≤ p c * Real.exp (shiftLLR σ (m c) y) := fun c => mul_nonneg (hp c) (Real.exp_pos _).le
  have hq0 : ∀ c, 0 ≤ Real.exp (s * ε) * Real.exp ((1 - s) * shiftLLR σ (m c) y) := fun c => by positivity
  -- `min (p e^L) (e^ε) ≤ e^(s ε + (1 - s) L)`
  have hq : ∀ c, min (p c * Real.exp (shiftLLR σ (m c) y)) (Real.exp ε)
      ≤ Real.exp (s * ε) * Real.exp ((1 - s) * shiftLLR σ (m c) y) := fun c => by
    have hpc : p c ≤ 1 := hp1 ▸ Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ c)
    rw [← Real.exp_add]
    rcases le_total (shiftLLR σ (m c) y) ε with h | h
    · refine (min_le_left _ _).trans ((mul_le_of_le_one_left (Real.exp_pos _).le hpc).trans (Real.exp_le_exp.2 ?_))
      nlinarith
    · refine (min_le_right _ _).trans (Real.exp_le_exp.2 ?_)
      nlinarith
  have hR : ∑ c ∈ B, p c * Real.exp (shiftLLR σ (m c) y) ≤ ∑ c, p c * Real.exp (shiftLLR σ (m c) y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun c _ _ => hx c
  change ∑ c ∈ B, p c * Real.exp (shiftLLR σ (m c) y)
      - ∑ c ∈ B, Real.exp (s * ε) * Real.exp ((1 - s) * shiftLLR σ (m c) y)
    ≤ max (∑ c, p c * Real.exp (shiftLLR σ (m c) y) - Real.exp ε) 0
  by_cases hbig : ∃ c ∈ B, Real.exp ε ≤ p c * Real.exp (shiftLLR σ (m c) y)
  · obtain ⟨c, hc, hle⟩ := hbig
    have h1 := hq c
    rw [min_eq_right hle] at h1
    have h2 := Finset.single_le_sum (fun i _ => hq0 i) hc
    exact le_max_of_le_left (by linarith)
  · push Not at hbig
    refine le_max_of_le_right (sub_nonpos.2 (Finset.sum_le_sum fun c hc => ?_))
    have h1 := hq c
    rwa [min_eq_left (hbig c hc).le] at h1

end Mixture

/-! ### The two-sided curve of `T` steps -/

section Steps

variable {T K : ℕ} {w : Fin (K + 1) → ℝ} {σ : ℝ≥0}

private lemma sum_prod_weight (hw1 : ∑ j, w j = 1) : ∑ c : Fin T → Fin (K + 1), ∏ t, w (c t) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset (Fin (K + 1)))) fun _ j => w j
  simp only [hw1, Finset.prod_const_one, Fintype.piFinset_univ] at h
  exact h.symm

/-- The hockey-stick value of `T` steps in the remove direction, as an integral. -/
theorem hockeyStick_hospitalSteps (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) (ε : ℝ) :
    hockeyStick ε (hospitalSteps T w σ) (noisePi fun _ => σ)
      = ENNReal.ofReal (mixCall σ (fun c : Fin T → Fin (K + 1) => ∏ t, w (c t)) (fun c t => ((c t : ℕ) : ℝ)) ε) := by
  rw [hospitalSteps_eq_sum hw]
  exact hockeyStick_mixture_eq hσ (fun c => Finset.prod_nonneg fun t _ => hw _) _ ε

/-- For `T` steps and each count law the remove direction is the larger one for `ε ≥ 0`. -/
theorem hospitalSteps_add_le_remove (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (noisePi fun _ => σ) (hospitalSteps T w σ)
      ≤ hockeyStick ε (hospitalSteps T w σ) (noisePi fun _ => σ) := by
  rw [hospitalSteps_eq_sum hw]
  exact remove_dominates_add_finite_mixture (fun c : Fin T → Fin (K + 1) => ENNReal.ofReal (∏ t, w (c t)))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => Finset.prod_nonneg fun t _ => hw _, sum_prod_weight hw1,
      ENNReal.ofReal_one])
    (fun c t => ((c t : ℕ) : ℝ)) (fun _ => σ) (fun _ => hσ) hε

/-- The two-sided `δ` of `T` steps for the unit "one hospital": the larger one of the two directions. For one step the library has
`hospitalCurve`. -/
noncomputable def hospitalStepsCurve (T : ℕ) {K : ℕ} (w : Fin (K + 1) → ℝ) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  max (hockeyStick ε (hospitalSteps T w σ) (noisePi fun _ => σ)) (hockeyStick ε (noisePi fun _ => σ) (hospitalSteps T w σ))

/-- For `ε ≥ 0` the two-sided curve is the curve of the remove direction. -/
theorem hospitalStepsCurve_eq (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    hospitalStepsCurve T w σ ε = hockeyStick ε (hospitalSteps T w σ) (noisePi fun _ => σ) :=
  max_eq_left (hospitalSteps_add_le_remove hσ hw hw1 hε)

/-- The difference of the two hockey-stick values after `T` steps in the remove direction: two-level sampling (the hospital with the
probability `h`, then each of its `K` patients with the probability `u`) minus flat sampling (each patient with the probability
`h u`). A negative value says that two-level sampling is better. -/
noncomputable def hospitalStepsDiff (T K : ℕ) (h u : ℝ) (σ : ℝ≥0) (ε : ℝ) : ℝ :=
  (hockeyStick ε (hospitalSteps T (hospitalWeight K h u) σ) (noisePi fun _ => σ)).toReal
    - (hockeyStick ε (hospitalSteps T (binomWeight K (h * u)) σ) (noisePi fun _ => σ)).toReal

private lemma mixCall_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : ℝ≥0) (p : κ → ℝ) (m : κ → ι → ℝ) (ε : ℝ) :
    0 ≤ mixCall σ p m ε := integral_nonneg fun _ => le_max_right _ _

private lemma toReal_steps (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) (ε : ℝ) :
    (hockeyStick ε (hospitalSteps T w σ) (noisePi fun _ => σ)).toReal
      = mixCall σ (fun c : Fin T → Fin (K + 1) => ∏ t, w (c t)) (fun c t => ((c t : ℕ) : ℝ)) ε := by
  rw [hockeyStick_hospitalSteps hσ hw, ENNReal.toReal_ofReal (mixCall_nonneg _ _ _ _)]

/-- The difference is a continuous function of `ε`. -/
theorem continuous_hospitalStepsDiff (T K : ℕ) {h u : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hσ : σ ≠ 0) :
    Continuous (hospitalStepsDiff T K h u σ) := by
  have e : hospitalStepsDiff T K h u σ = fun ε =>
      mixCall σ (fun c : Fin T → Fin (K + 1) => ∏ t, hospitalWeight K h u (c t)) (fun c t => ((c t : ℕ) : ℝ)) ε
        - mixCall σ (fun c : Fin T → Fin (K + 1) => ∏ t, binomWeight K (h * u) (c t)) (fun c t => ((c t : ℕ) : ℝ)) ε := by
    ext ε
    rw [hospitalStepsDiff, toReal_steps hσ (hospitalWeight_nonneg h0 h1 u0 u1),
      toReal_steps hσ (binomWeight_nonneg_of_mem (mul_nonneg h0 u0) ((mul_le_of_le_one_right h0 u1).trans h1))]
  rw [e]
  exact (continuous_mixCall _ _ _).sub (continuous_mixCall _ _ _)

/-- The two-sided curves are in the same order as the sign of the difference, for `ε ≥ 0`. -/
theorem hospitalStepsDiff_sign (T K : ℕ) {h u : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hσ : σ ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (hospitalStepsDiff T K h u σ ε < 0
        ↔ hospitalStepsCurve T (hospitalWeight K h u) σ ε < hospitalStepsCurve T (binomWeight K (h * u)) σ ε) ∧
      (0 < hospitalStepsDiff T K h u σ ε
        ↔ hospitalStepsCurve T (binomWeight K (h * u)) σ ε < hospitalStepsCurve T (hospitalWeight K h u) σ ε) ∧
      (hospitalStepsDiff T K h u σ ε = 0
        ↔ hospitalStepsCurve T (hospitalWeight K h u) σ ε = hospitalStepsCurve T (binomWeight K (h * u)) σ ε) := by
  have hw := hospitalWeight_nonneg (K := K) h0 h1 u0 u1
  have hf := binomWeight_nonneg_of_mem (K := K) (mul_nonneg h0 u0) ((mul_le_of_le_one_right h0 u1).trans h1)
  rw [hospitalStepsCurve_eq hσ hw (sum_hospitalWeight K h u) hε, hospitalStepsCurve_eq hσ hf (sum_binomWeight K (h * u)) hε,
    hospitalStepsDiff]
  have fW : hockeyStick ε (hospitalSteps T (hospitalWeight K h u) σ) (noisePi fun _ => σ) ≠ ∞ := by
    rw [hockeyStick_hospitalSteps hσ hw]; exact ENNReal.ofReal_ne_top
  have fF : hockeyStick ε (hospitalSteps T (binomWeight K (h * u)) σ) (noisePi fun _ => σ) ≠ ∞ := by
    rw [hockeyStick_hospitalSteps hσ hf]; exact ENNReal.ofReal_ne_top
  rw [sub_neg, sub_pos, sub_eq_zero, ENNReal.toReal_lt_toReal fW fF, ENNReal.toReal_lt_toReal fF fW,
    ENNReal.toReal_eq_toReal_iff' fW fF]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

end Steps

/-! ### Two patients, two steps, `σ = 1 / 100` -/

/-- The squared length of a vector of two counts. -/
def countSq (c : Fin 2 → Fin 3) : ℕ := ∑ t, (c t : ℕ) ^ 2

private lemma shiftKL_count (c : Fin 2 → Fin 3) :
    shiftKL (1 / 100) (fun t => ((c t : ℕ) : ℝ)) = 5000 * (countSq c : ℝ) := by
  simp only [shiftKL, countSq]
  push_cast
  ring

private lemma exp_neg_fifty : Real.exp (-50) ≤ 1 / 2 ^ 50 := by
  have h : (2 : ℝ) ^ 50 ≤ Real.exp 50 := by
    have h1 : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 50
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) h

/-- **The central lemma.** Take each law `p` on the nine vectors of two counts in `{0, 1, 2}` and the noise `σ = 1 / 100`. At the level
`ε = 5000 (N + 1/2)`, `N ≤ 5`, the hockey-stick value of the mixture is the probability that the squared length of the count vector is
larger than `N`, with an error below `10⁻¹⁴`. -/
theorem abs_mixCall_sub_lt {p : (Fin 2 → Fin 3) → ℝ} (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) {N : ℕ} (hN : N ≤ 5) :
    |mixCall (1 / 100) p (fun c t => ((c t : ℕ) : ℝ)) (5000 * (N + 1 / 2)) - ∑ c with N < countSq c, p c| < 1 / 10 ^ 14 := by
  have hσ : (1 / 100 : ℝ≥0) ≠ 0 := by norm_num
  have hN' : (N : ℝ) ≤ 5 := by exact_mod_cast hN
  have he := exp_neg_fifty
  have hU := mixCall_le hσ hp hp1 (fun c t => ((c t : ℕ) : ℝ)) (5000 * (N + 1 / 2)) (s := 1 / 20) (by norm_num)
    (univ.filter fun c => N < countSq c)
  have hL := le_mixCall hσ hp hp1 (fun c t => ((c t : ℕ) : ℝ)) (5000 * (N + 1 / 2)) (s := 1 / 20) (by norm_num) (by norm_num)
    (univ.filter fun c => N < countSq c)
  simp only [shiftKL_count] at hU hL
  have h1 : ∑ c ∈ (univ.filter fun c => N < countSq c)ᶜ,
      p c * Real.exp (1 / 20 * ((1 + 1 / 20) * (5000 * (countSq c : ℝ)) - 5000 * (N + 1 / 2))) ≤ 1 / 2 ^ 50 := by
    calc _ ≤ ∑ c ∈ (univ.filter fun c => N < countSq c)ᶜ, p c * (1 / 2 ^ 50) := by
          refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans he) (hp c)
          have : countSq c ≤ N := by simpa using hc
          have : (countSq c : ℝ) ≤ N := by exact_mod_cast this
          linarith
      _ ≤ ∑ c, p c * (1 / 2 ^ 50) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => mul_nonneg (hp c) (by positivity)
      _ = 1 / 2 ^ 50 := by rw [← Finset.sum_mul, hp1, one_mul]
  have h2 : ∑ c with N < countSq c,
      Real.exp (1 / 20 * (5000 * (N + 1 / 2) - (1 - 1 / 20) * (5000 * (countSq c : ℝ)))) ≤ 9 * (1 / 2 ^ 50) := by
    calc _ ≤ ∑ c with N < countSq c, (1 / 2 ^ 50 : ℝ) := by
          refine Finset.sum_le_sum fun c hc => (Real.exp_le_exp.2 ?_).trans he
          have : N + 1 ≤ countSq c := by simpa using hc
          have : (N : ℝ) + 1 ≤ countSq c := by exact_mod_cast this
          linarith
      _ ≤ ∑ c : Fin 2 → Fin 3, (1 / 2 ^ 50 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => by positivity
      _ = 9 * (1 / 2 ^ 50) := by simp
  have h3 : (9 * (1 / 2 ^ 50) : ℝ) < 1 / 10 ^ 14 := by norm_num
  have h4 : (1 / 2 ^ 50 : ℝ) < 1 / 10 ^ 14 := by norm_num
  rw [abs_lt]
  constructor <;> linarith

private lemma sum_count (w : Fin 3 → ℝ) (N : ℕ) :
    ∑ c : Fin 2 → Fin 3 with N < countSq c, ∏ t, w (c t)
      = ∑ a : Fin 3, ∑ b : Fin 3, if N < (a : ℕ) ^ 2 + (b : ℕ) ^ 2 then w a * w b else 0 := by
  rw [Finset.sum_filter, ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  simp [countSq, Fin.sum_univ_two, Fin.prod_univ_two]

private lemma weight_two : hospitalWeight 2 (1 / 2) 1 = ![1 / 2, 0, 1 / 2] := by
  ext j; fin_cases j <;> norm_num [hospitalWeight, binomWeight]

private lemma flat_two : binomWeight 2 (1 / 2 * 1) = ![1 / 4, 1 / 2, 1 / 4] := by
  ext j; fin_cases j <;> norm_num [binomWeight]

/-- The difference of the two curves at `ε = 5000 (N + 1/2)` is the difference of two count probabilities, with an error below
`2 · 10⁻¹⁴`. -/
private lemma diff_near {N : ℕ} (hN : N ≤ 5) :
    |hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100) (5000 * (N + 1 / 2))
      - ((∑ c with N < countSq c, ∏ t, hospitalWeight 2 (1 / 2) 1 (c t))
        - ∑ c with N < countSq c, ∏ t, binomWeight 2 (1 / 2 * 1) (c t))| < 2 / 10 ^ 14 := by
  have hσ : (1 / 100 : ℝ≥0) ≠ 0 := by norm_num
  have hw := hospitalWeight_nonneg (K := 2) (h := 1 / 2) (u := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hf := binomWeight_nonneg_of_mem (K := 2) (p := 1 / 2 * 1) (by norm_num) (by norm_num)
  have a := abs_lt.1 (abs_mixCall_sub_lt (p := fun c => ∏ t, hospitalWeight 2 (1 / 2) 1 (c t))
    (fun c => Finset.prod_nonneg fun t _ => hw _) (sum_prod_weight (sum_hospitalWeight 2 _ _)) hN)
  have b := abs_lt.1 (abs_mixCall_sub_lt (p := fun c => ∏ t, binomWeight 2 (1 / 2 * 1) (c t))
    (fun c => Finset.prod_nonneg fun t _ => hf _) (sum_prod_weight (sum_binomWeight 2 _)) hN)
  rw [hospitalStepsDiff, toReal_steps hσ hw, toReal_steps hσ hf, abs_lt]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **The four values.** `K = 2` patients, `T = 2` steps, `h = 1/2`, `u = 1`, `σ = 1/100`. The difference of the two curves (two-level
minus flat) is `-3/16`, `1/16`, `-1/16`, `3/16` at the levels `2500`, `7500`, `22500`, `27500`, with errors below `2 · 10⁻¹⁴`. -/
theorem hospitalStepsDiff_values :
    |hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100) 2500 - (-3 / 16)| < 2 / 10 ^ 14 ∧
      |hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100) 7500 - 1 / 16| < 2 / 10 ^ 14 ∧
      |hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100) 22500 - (-1 / 16)| < 2 / 10 ^ 14 ∧
      |hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100) 27500 - 3 / 16| < 2 / 10 ^ 14 := by
  have h0 := diff_near (N := 0) (by norm_num)
  have h1 := diff_near (N := 1) (by norm_num)
  have h4 := diff_near (N := 4) (by norm_num)
  have h5 := diff_near (N := 5) (by norm_num)
  rw [sum_count, sum_count, weight_two, flat_two] at h0 h1 h4 h5
  simp only [Fin.sum_univ_three] at h0 h1 h4 h5
  norm_num at h0 h1 h4 h5 ⊢
  exact ⟨h0, h1, h4, h5⟩

/-- **The four signs.** `K = 2` patients, `T = 2` steps, `h = 1/2`, `u = 1`, `σ = 1/100`. -/
theorem hospitalStepsDiff_signs :
    hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100) 2500 < 0 ∧ 0 < hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100) 7500 ∧
      hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100) 22500 < 0 ∧ 0 < hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100) 27500 := by
  obtain ⟨a, b, c, d⟩ := hospitalStepsDiff_values
  rw [abs_lt] at a b c d
  norm_num at a b c d
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [a.2]
  · linarith [b.1]
  · linarith [c.2]
  · linarith [d.1]

/-- **The four signs for the two-sided curves.** The better sampler changes three times: two-level sampling is strictly better at
`ε = 2500` and `ε = 22500`, and flat sampling is strictly better at `ε = 7500` and `ε = 27500`. -/
theorem hospitalStepsCurve_signs :
    let W := hospitalStepsCurve 2 (hospitalWeight 2 (1 / 2) 1) (1 / 100)
    let F := hospitalStepsCurve 2 (binomWeight 2 (1 / 2 * 1)) (1 / 100)
    W 2500 < F 2500 ∧ F 7500 < W 7500 ∧ W 22500 < F 22500 ∧ F 27500 < W 27500 := by
  obtain ⟨a, b, c, d⟩ := hospitalStepsDiff_signs
  have h := fun (ε : ℝ) (hε : 0 ≤ ε) => hospitalStepsDiff_sign (σ := 1 / 100) 2 2 (h := 1 / 2) (u := 1) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) hε
  exact ⟨(h _ (by norm_num)).1.1 a, (h _ (by norm_num)).2.1.1 b, (h _ (by norm_num)).1.1 c, (h _ (by norm_num)).2.1.1 d⟩

/-- **At least three crossings.** The two-sided curves of the two samplers are equal at three different positive levels, one in each
interval between the four levels of `hospitalStepsCurve_signs`. -/
theorem hospitalStepsCurve_three_crossings :
    let W := hospitalStepsCurve 2 (hospitalWeight 2 (1 / 2) 1) (1 / 100)
    let F := hospitalStepsCurve 2 (binomWeight 2 (1 / 2 * 1)) (1 / 100)
    ∃ ε₁ ε₂ ε₃ : ℝ, ε₁ ∈ Set.Ioo 2500 7500 ∧ ε₂ ∈ Set.Ioo 7500 22500 ∧ ε₃ ∈ Set.Ioo 22500 27500 ∧
      W ε₁ = F ε₁ ∧ W ε₂ = F ε₂ ∧ W ε₃ = F ε₃ := by
  obtain ⟨a, b, c, d⟩ := hospitalStepsDiff_signs
  have hc : Continuous (hospitalStepsDiff 2 2 (1 / 2) 1 (1 / 100)) :=
    continuous_hospitalStepsDiff 2 2 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  have h := fun (ε : ℝ) (hε : 0 ≤ ε) => hospitalStepsDiff_sign (σ := 1 / 100) 2 2 (h := 1 / 2) (u := 1) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) hε
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo (by norm_num) hc.continuousOn (Set.mem_Ioo.2 ⟨a, b⟩)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo' (by norm_num) hc.continuousOn (Set.mem_Ioo.2 ⟨c, b⟩)
  obtain ⟨z, hz, ez⟩ := intermediate_value_Ioo (by norm_num) hc.continuousOn (Set.mem_Ioo.2 ⟨c, d⟩)
  exact ⟨x, y, z, hx, hy, hz, (h x (by linarith [hx.1])).2.2.1 ex, (h y (by linarith [hy.1])).2.2.1 ey,
    (h z (by linarith [hz.1])).2.2.1 ez⟩

/-- The conjecture of our research note for given parameters: on `ε ≥ 0` the difference of the two curves after `T` steps has at most
one sign change. In symbols: no three levels `0 ≤ a < b < c` have differences with alternating strict signs. -/
def AtMostOneSignChange (T K : ℕ) (h u : ℝ) (σ : ℝ≥0) : Prop :=
  ¬ ∃ a b c : ℝ, 0 ≤ a ∧ a < b ∧ b < c ∧ hospitalStepsDiff T K h u σ a * hospitalStepsDiff T K h u σ b < 0 ∧
    hospitalStepsDiff T K h u σ b * hospitalStepsDiff T K h u σ c < 0

/-- **The conjecture of our research note is false**, already for two patients and two steps. -/
theorem not_forall_atMostOneSignChange :
    ¬ ∀ (T K : ℕ) (h u : ℝ) (σ : ℝ≥0), 0 < h → h < 1 → 0 < u → u ≤ 1 → σ ≠ 0 → AtMostOneSignChange T K h u σ := by
  intro H
  obtain ⟨a, b, c, -⟩ := hospitalStepsDiff_signs
  exact H 2 2 (1 / 2) 1 (1 / 100) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    ⟨2500, 7500, 22500, by norm_num, by norm_num, by norm_num, mul_neg_of_neg_of_pos a b, mul_neg_of_pos_of_neg b c⟩

end DPLean
