import DPLean.Lattice.Criterion
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# The sum of `n` discrete Gaussian numbers: the exact Gaussian-DP parameter

**The setting.** Let `X₁, …, Xₙ` be independent discrete Gaussian numbers on the integers with the scale `σ = 1 / a`
(`dgMass a`, `DPLean.DiscreteGaussian.Basic`). Their sum `S` is the noise of the distributed discrete Gaussian mechanism with
secure aggregation, before the modular reduction. `dgSumMass a n` is the mass function of `S`: the `n`-fold convolution of
`dgMass a`. `map_sum_pi_dgMeasure` proves that it is the law of the sum of `n` independent numbers. For `n ≥ 2` the law of `S`
is not a discrete Gaussian law. We compare `S` with one centred discrete Gaussian number `Y` with the scale `√n σ`, that is
`dgMass (a / √n)`. It has the same nominal variance parameter `n σ²` (the actual variances of `S` and `Y` can be different).

The levels, the cells (`latStep`) and the central cell `latMuStar p = 2 Φ⁻¹ ((1 + p 0) / 2)` are those of
`DPLean.Lattice.Criterion`. The sum does not satisfy condition C of that file for `n ≥ 2`. The reason is short. Let
`r(k) = P[S = k] exp ((a k)² / (2n))`. If each summand moves by `1`, then `k` moves by `n`, and this gives `r(k + n) = r(k)`. But
`r(1) < r(0)` (`dgSumMass_one_lt`). So the second difference of `log P[S = k]` is periodic and not constant; it cannot be
nondecreasing, and the law of `S` is not a discrete Gaussian law. This periodicity argument is not proved in Lean. The Lean proof shows
directly that the masses are log-concave, and it uses only the general reduction to cells for log-concave laws.

**The results**, for `n ≥ 2`:

* `dgMass_zero_lt_dgSumMass_zero`: `P[S = 0] > P[Y = 0]`, for each `σ > 0`.
* `exists_isLeast_gdp_dgSum`: the exact Gaussian-DP parameter of the pair `(S, S + 1)` exists, for each `σ > 0`. It is the length
  of a longest cell, and a finite threshold attains it (`IsLeast`).
* `gdp_dgSum_strict_separation`: let `μₙ` be the exact parameter of `(S, S + 1)` and `μ_Y` the exact parameter of `(Y, Y + 1)`. Then
  `μₙ ≥ 2 Φ⁻¹ ((1 + P[S = 0]) / 2) > μ_Y`, for each `σ > 0`. So the exact parameter of `Y` for the unit shift is strictly too small
  for `S` (`dgSum_not_gdp_of_envelope`).
* `symIndist_gdp_dgSum_one_iff`, `isLeast_gdp_dgSum_one`: for `σ ≥ √(1 + log n)` the central cell is exact: the pair `(S, S + 1)`
  satisfies `μ`-Gaussian differential privacy in both directions if and only if `μ ≥ 2 Φ⁻¹ ((1 + P[S = 0]) / 2)`. Each other cell is
  strictly shorter (`latStep_dgSum_lt`). `symIndist_gdp_sum_pi_iff` is the same statement for the sum of independent numbers.
* `latCurv_dgSumMass_nonpos`: the masses of the sum are log-concave. `dgStep_gap`: for one discrete Gaussian number with the scale
  `1 / h`, `h² ≤ 3/10`, the central cell is longer than the next cell by more than `h⁷ / 2000`.

By numbers (double precision, from a working script; not in Lean): for `n = 10` and `σ = 1/2`, `μ_Y ≈ 0.6434` and the
central cell of `S` is `≈ 0.7203`. For `n = 2` and `σ = 1` the two values are `≈ 0.72252` and `≈ 0.72260`.

**The proof.** *The central mass.* Write `P[S = k] = r(k) exp (-(a k)² / (2n))`, and let `M` be the bilateral Laplace transform of one
summand. For `s = a² k / n`, the `k`-th Fourier coefficient of `t ↦ exp (-n s² / (2a²)) M(s + 2π i t)ⁿ` is `r(k)`. By Poisson summation
the modulus of this normalized transform is at most `M(2π i t)ⁿ`. Integration gives `r(k) ≤ r(0)`, and the inequality is strict for
`k = 1` and `n ≥ 2`. *The attainment.* The ratio `P[S = k] / P[Y = k]` is between two positive constants that do not depend on `k`. So the
levels of the two laws get close to each other far from the centre, and the cells of `S` that are far from the centre are shorter than
the central cell. *The central cell for large `σ`.* For `σ ≥ √(1 + log n)`, Poisson summation shows that the absolute value of the
logarithm of this ratio is at most `5 (n - 1) exp (-π² σ²)`. So a cell on the right side of the centre becomes longer by at most
`5 (n - 1) exp (-π² σ²) / φ(0)`. This is strictly less than the scalar gap `h⁷ / 2000`, `h = 1 / (√n σ)`. The scalar gap has a
certificate with a polynomial with rational coefficients.

**Limits.** One coordinate, the shift by `1`, the same number `n` of independent noise contributions in both inputs, and no modular
reduction. The condition `σ ≥ √(1 + log n)` is sufficient. For `n = 2` and `n = 3` it is not necessary (the computer-assisted
analysis below, not in Lean). For `n ≥ 4` and smaller `σ` it is open if the central cell is always exact. For smaller `σ` the general results still
give the strict lower bound `2 Φ⁻¹ ((1 + P[S = 0]) / 2)` and a finite threshold that attains the exact parameter.

**Earlier work.** The comparison of the laws is partly known. Kairouz, Liu and Steinke (arXiv 2102.06387, Theorem 11 and Corollary 12)
bound the logarithm of the mass ratio for sums of discrete Gaussian numbers with scales at least `1/2`. Canonne, Kamath and Steinke
(arXiv 2004.00010, Lemma 6) give related bounds for moved theta sums. The strict inequality for the central mass follows from classical
identities for theta functions of lattices. We did not find an earlier public statement of the strict comparison of the exact
Gaussian-DP parameters. For two and three summands with the same scale, an earlier computer-assisted analysis of this project
(`reviews/codex_scan5_lattice_check.md`, Section 3.3; not in Lean) shows that the central cell is exact for each `σ > 0`. We did not
find an earlier published statement of the result for each `n ≥ 2` and `σ ≥ √(1 + log n)` in the sources that were examined.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### The law of the sum -/

/-- The mass function of the sum of `n` independent discrete Gaussian numbers with the scale `σ = 1 / a`: the `n`-fold
convolution of `dgMass a` on the integers. For `n = 0` it is the unit mass at `0`. -/
noncomputable def dgSumMass (a : ℝ) : ℕ → ℤ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => ∑' j : ℤ, dgSumMass a n j * dgMass a (k - j)

theorem dgSumMass_zero (a : ℝ) (k : ℤ) : dgSumMass a 0 k = if k = 0 then 1 else 0 := rfl

theorem dgSumMass_succ (a : ℝ) (n : ℕ) (k : ℤ) :
    dgSumMass a (n + 1) k = ∑' j : ℤ, dgSumMass a n j * dgMass a (k - j) := rfl

/-- One summand: the discrete Gaussian law. -/
theorem dgSumMass_one (a : ℝ) : dgSumMass a 1 = dgMass a := by
  funext k
  rw [dgSumMass_succ, tsum_eq_single 0]
  · simp [dgSumMass_zero]
  · intro j hj
    simp [dgSumMass_zero, hj]

theorem dgSumMass_two (a : ℝ) (k : ℤ) : dgSumMass a 2 k = ∑' j : ℤ, dgMass a j * dgMass a (k - j) := by
  rw [dgSumMass_succ, dgSumMass_one]

theorem dgSumMass_nonneg {a : ℝ} (ha : 0 < a) (n : ℕ) (k : ℤ) : 0 ≤ dgSumMass a n k := by
  induction n generalizing k with
  | zero => rw [dgSumMass_zero]; split_ifs <;> norm_num
  | succ n ih => exact tsum_nonneg fun j => mul_nonneg (ih j) (dgMass_pos ha _).le

/-- The convolution of two series on the integers. -/
private theorem hasSum_conv {f g : ℤ → ℂ} {F G : ℂ} (hf : HasSum f F) (hg : HasSum g G) :
    HasSum (fun k : ℤ => ∑' j : ℤ, f j * g (k - j)) (F * G) := by
  have hs : Summable fun x : ℤ × ℤ => f x.1 * g x.2 :=
    summable_mul_of_summable_norm hf.summable.norm hg.summable.norm
  have h := hf.mul hg hs
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun x => (x.2, x.1 - x.2)
      invFun := fun x => (x.1 + x.2, x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : HasSum (fun x : ℤ × ℤ => f x.2 * g (x.1 - x.2)) (F * G) :=
    (e.hasSum_iff (f := fun x : ℤ × ℤ => f x.1 * g x.2)).2 h
  exact h2.prod_fiberwise fun k => (h2.summable.prod_factor k).hasSum

/-- The bilateral Laplace transform of the masses of one summand. -/
private noncomputable def dgMgf (a : ℝ) (z : ℂ) : ℂ := ∑' k : ℤ, (dgMass a k : ℂ) * Complex.exp (z * k)

private theorem summable_dgMgf {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Summable fun k : ℤ => (dgMass a k : ℂ) * Complex.exp (z * k) := by
  -- compare with the discrete Gaussian weights of the half scale
  rw [← summable_norm_iff]
  have hb : 0 < a / 2 := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_dgWeight hb).mul_left (Real.exp (z.re ^ 2 / a ^ 2) / dgNorm a))
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (dgMass_pos ha k).le, dgMass,
    dgWeight, dgWeight, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (dgNorm_pos ha).le
  have h1 : (z * (k : ℂ)).re = z.re * k := by simp
  rw [h1]
  have h2 : z.re ^ 2 / a ^ 2 + -(a / 2 * k) ^ 2 / 2 - (-(a * k) ^ 2 / 2 + z.re * k)
      = (z.re / a - a * k / 2) ^ 2 + (a * k) ^ 2 / 8 := by
    field_simp
    ring
  nlinarith [sq_nonneg (z.re / a - a * k / 2), sq_nonneg (a * k)]

/-- The Laplace transform of the sum is the power of the Laplace transform of one summand. -/
private theorem hasSum_dgSum_exp {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℤ => (dgSumMass a n k : ℂ) * Complex.exp (z * k)) (dgMgf a z ^ n) := by
  induction n with
  | zero =>
    have h := hasSum_ite_eq (0 : ℤ) (1 : ℂ)
    rw [pow_zero]
    refine h.congr_fun fun k => ?_
    rw [dgSumMass_zero]
    by_cases hk : k = 0 <;> simp [hk]
  | succ n ih =>
    have h := hasSum_conv ih (summable_dgMgf ha z).hasSum
    rw [pow_succ]
    refine h.congr_fun fun k => ?_
    rw [dgSumMass_succ, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    have h1 : Complex.exp (z * k) = Complex.exp (z * j) * Complex.exp (z * ((k - j : ℤ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    push_cast
    ring

private theorem dgMgf_zero {a : ℝ} (ha : 0 < a) : dgMgf a 0 = 1 := by
  have h := hasSum_dgMass ha
  rw [← Complex.hasSum_ofReal] at h
  simpa [dgMgf] using h.tsum_eq

theorem hasSum_dgSumMass {a : ℝ} (ha : 0 < a) (n : ℕ) : HasSum (dgSumMass a n) 1 := by
  have h := hasSum_dgSum_exp ha n 0
  rw [dgMgf_zero ha, one_pow] at h
  rw [← Complex.hasSum_ofReal]
  simpa using h

private theorem dgMass_le_one {a : ℝ} (ha : 0 < a) (k : ℤ) : dgMass a k ≤ 1 :=
  le_hasSum (hasSum_dgMass ha) k fun j _ => (dgMass_pos ha j).le

private theorem summable_step {a : ℝ} (ha : 0 < a) (n : ℕ) (e : ℤ → ℤ) (k : ℤ) :
    Summable fun j : ℤ => dgSumMass a n j * dgMass a (e j + k) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (dgSumMass_nonneg ha n j) (dgMass_pos ha _).le)
    (fun j => mul_le_of_le_one_right (dgSumMass_nonneg ha n j) (dgMass_le_one ha _))
    (hasSum_dgSumMass ha n).summable

private theorem summable_step' {a : ℝ} (ha : 0 < a) (n : ℕ) (k : ℤ) :
    Summable fun j : ℤ => dgSumMass a n j * dgMass a (k - j) := by
  simpa [sub_eq_add_neg, add_comm] using summable_step ha n (fun j => -j) k

/-- The sum of `n ≥ 1` discrete Gaussian numbers has a positive symmetric law on the integers. -/
theorem isSymmLatticeLaw_dgSumMass {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    IsSymmLatticeLaw (dgSumMass a n) := by
  have hneg : ∀ n k, dgSumMass a n (-k) = dgSumMass a n k := by
    intro n
    induction n with
    | zero => intro k; simp [dgSumMass_zero]
    | succ n ih =>
      intro k
      rw [dgSumMass_succ, dgSumMass_succ, ← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun j => ?_
      rw [Equiv.neg_apply, ih, ← dgMass_neg]
      congr 2
      ring
  refine ⟨?_, hneg n, hasSum_dgSumMass ha n⟩
  induction n, hn using Nat.le_induction with
  | base => rw [dgSumMass_one]; exact dgMass_pos ha
  | succ n _ ih =>
    intro k
    exact (summable_step' ha n k).tsum_pos
      (fun j => mul_nonneg (ih j).le (dgMass_pos ha _).le) 0 (mul_pos (ih 0) (dgMass_pos ha _))

/-- **`dgSumMass a n` is the law of the sum of `n` independent discrete Gaussian numbers.** -/
theorem map_sum_pi_dgMeasure {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (Measure.pi fun _ : Fin n => dgMeasure a).map (fun x => ∑ i, x i) = latMeasure (dgSumMass a n) := by
  have := isProbabilityMeasure_dgMeasure ha
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.map_dirac' (measurable_of_countable _)]
    ext S hS
    rw [latMeasure, Measure.sum_apply _ hS, tsum_eq_single 0]
    · simp [dgSumMass_zero]
    · intro k hk
      simp [dgSumMass_zero, hk]
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => dgMeasure a) 0
    have hsum : (fun x : Fin (n + 1) → ℤ => ∑ i, x i) =
        (fun y : ℤ × ℤ => y.1 + y.2) ∘ (Prod.map id fun x : Fin n → ℤ => ∑ i, x i)
          ∘ MeasurableEquiv.piFinSuccAbove (fun _ => ℤ) 0 := by
      funext x
      simp [Fin.sum_univ_succ, Fin.tail]
    have hm : Measurable fun x : Fin n → ℤ => ∑ i, x i := by fun_prop
    rw [hsum, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hmp.map_eq,
      ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, ih]
    have : IsProbabilityMeasure (latMeasure (dgSumMass a n)) := by
      rw [← ih]
      exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine Measure.ext_of_singleton fun k => ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton k),
      Measure.prod_apply_symm ((measurable_of_countable _) (measurableSet_singleton k))]
    have h1 : ∀ j : ℤ, dgMeasure a ((fun x => (x, j)) ⁻¹' ((fun y : ℤ × ℤ => y.1 + y.2) ⁻¹' {k}))
        = ENNReal.ofReal (dgMass a (k - j)) := by
      intro j
      rw [← dgMeasure_singleton ha]
      congr 1
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      omega
    simp only [h1]
    rw [latMeasure, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac]
    rw [latMeasure_singleton (isSymmLatticeLaw_dgSumMass ha (Nat.succ_pos n)), dgSumMass_succ,
      ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (dgSumMass_nonneg ha n j) (dgMass_pos ha _).le) (summable_step' ha n k)]
    refine tsum_congr fun j => ?_
    rw [ENNReal.ofReal_mul (dgSumMass_nonneg ha n j), smul_eq_mul]

/-! ### The sum is log-concave -/

/-- **The likelihood ratio of the sum and its shift by `1` is monotone** (without division). The proof is the usual
symmetrization of the double sum. -/
private theorem dgSumMass_ratio {a : ℝ} (ha : 0 < a) (n : ℕ) {j k : ℤ} (hjk : j ≤ k) :
    dgSumMass a n (j - 1) * dgSumMass a n k ≤ dgSumMass a n (k - 1) * dgSumMass a n j := by
  induction n generalizing j k with
  | zero =>
    simp only [dgSumMass_zero]
    split_ifs <;> first | omega | norm_num
  | succ n ih =>
    set q := dgSumMass a n
    set w := dgMass a
    have hq0 : ∀ i, 0 ≤ q i := dgSumMass_nonneg ha n
    have s1 (i : ℤ) : HasSum (fun z => q z * w (i - z)) (dgSumMass a (n + 1) i) :=
      (summable_step' ha n i).hasSum
    have s2 (i : ℤ) : HasSum (fun z => q (z - 1) * w (i - z)) (dgSumMass a (n + 1) (i - 1)) := by
      have h := (Equiv.subRight (1 : ℤ)).hasSum_iff.2 (s1 (i - 1))
      refine h.congr_fun fun z => ?_
      simp only [Function.comp, Equiv.subRight_apply]
      congr 2
      ring
    have pr {f g : ℤ → ℝ} {F G : ℝ} (hf : HasSum f F) (hg : HasSum g G) :
        HasSum (fun x : ℤ × ℤ => f x.1 * g x.2) (F * G) :=
      hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)
    have hD := (pr (s1 j) (s2 k)).sub (pr (s2 j) (s1 k))
    have hD' := (Equiv.prodComm ℤ ℤ).hasSum_iff.2 hD
    have hw {z z' : ℤ} (hz : z ≤ z') : w (j - z') * w (k - z) ≤ w (j - z) * w (k - z') := by
      simp only [w, dgMass, dgWeight]
      rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_)
        (mul_pos (dgNorm_pos ha) (dgNorm_pos ha)).le
      have h1 : (0 : ℝ) ≤ (k - j) * (z' - z) :=
        mul_nonneg (sub_nonneg.2 (Int.cast_le.2 hjk)) (sub_nonneg.2 (Int.cast_le.2 hz))
      have h2 := mul_nonneg (sq_nonneg a) h1
      push_cast
      nlinarith
    have hnn := (hD.add hD').nonneg fun x => by
      obtain ⟨z, z'⟩ := x
      simp only [Function.comp, Equiv.prodComm_apply, Prod.swap_prod_mk]
      have e : q z * w (j - z) * (q (z' - 1) * w (k - z')) - q (z - 1) * w (j - z) * (q z' * w (k - z'))
          + (q z' * w (j - z') * (q (z - 1) * w (k - z)) - q (z' - 1) * w (j - z') * (q z * w (k - z)))
          = (w (j - z) * w (k - z') - w (j - z') * w (k - z))
            * (q (z' - 1) * q z - q (z - 1) * q z') := by ring
      rw [e]
      rcases le_total z z' with h | h
      · exact mul_nonneg (sub_nonneg.2 (hw h)) (sub_nonneg.2 (ih h))
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hw h]) (by linarith [ih h])
    linarith

/-- **The sum of discrete Gaussian numbers has log-concave masses.** -/
theorem latCurv_dgSumMass_nonpos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    latCurv (dgSumMass a n) j ≤ 0 := by
  have hp := (isSymmLatticeLaw_dgSumMass ha hn).pos
  have h := dgSumMass_ratio ha n (show j ≤ j + 1 by omega)
  rw [add_sub_cancel_right] at h
  have h1 := Real.log_le_log (mul_pos (hp _) (hp _)) h
  rw [Real.log_mul (hp _).ne' (hp _).ne', Real.log_mul (hp _).ne' (hp _).ne'] at h1
  rw [latCurv]
  linarith

/-! ### Poisson summation for the Laplace transform of one summand -/

private theorem summable_theta {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Summable fun m : ℤ => Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * (m - t) ^ 2) := by
  -- a value of the Laplace transform for the scale `2π / b`
  have hc : 0 < 2 * Real.pi / b := by positivity
  have h := (summable_dgMgf hc (((2 * Real.pi / b) ^ 2 * t : ℝ) : ℂ)).norm.mul_left
    (dgNorm (2 * Real.pi / b) * Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * t ^ 2))
  refine h.congr fun m => ?_
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (dgMass_pos hc m).le, dgMass, dgWeight]
  have h1 : (((2 * Real.pi / b) ^ 2 * t : ℝ) * (m : ℂ)).re = (2 * Real.pi / b) ^ 2 * t * m := by
    rw [Complex.re_ofReal_mul]; simp
  rw [h1]
  have hN := (dgNorm_pos hc).ne'
  have h2 : Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * (m - t) ^ 2) =
      Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * t ^ 2) * (Real.exp (-(2 * Real.pi / b * m) ^ 2 / 2)
        * Real.exp ((2 * Real.pi / b) ^ 2 * t * m)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h2]
  field_simp

/-- The constant `√(2π) / (b θ)`. -/
private noncomputable def poisC (b : ℝ) : ℝ := √(2 * Real.pi) / (b * dgNorm b)

private theorem poisC_pos {b : ℝ} (hb : 0 < b) : 0 < poisC b := by
  have := dgNorm_pos hb
  have := Real.pi_pos
  unfold poisC
  positivity

/-- The Laplace transform at `s + 2π i t`, after Poisson summation. -/
private theorem dgMgf_eq {b : ℝ} (hb : 0 < b) (s t : ℝ) :
    dgMgf b (s + 2 * Real.pi * t * Complex.I) =
      ((poisC b * Real.exp (s ^ 2 / (2 * b ^ 2)) : ℝ) : ℂ) *
        ∑' m : ℤ, ((Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * (m - t) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((-(2 * Real.pi * (m - t) * s / b ^ 2) : ℝ) : ℂ) * Complex.I) := by
  have hπ := Real.pi_pos
  have hN := dgNorm_pos hb
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = b ^ 2 / (2 * Real.pi) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have h := Complex.tsum_exp_neg_quadratic (a := (α : ℂ)) (by simpa using hα0)
    ((s + 2 * Real.pi * t * Complex.I) / (2 * Real.pi))
  have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hαc : (α : ℂ) = (b : ℂ) ^ 2 / (2 * Real.pi) := by rw [hα]; push_cast; ring
  have hN' : (dgNorm b : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  -- the left side
  have hL : dgMgf b (s + 2 * Real.pi * t * Complex.I) = (dgNorm b : ℂ)⁻¹ * ∑' n : ℤ,
      Complex.exp (-Real.pi * α * n ^ 2 +
        2 * Real.pi * ((s + 2 * Real.pi * t * Complex.I) / (2 * Real.pi)) * n) := by
    rw [dgMgf, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [dgMass, dgWeight, Complex.ofReal_div, Complex.ofReal_exp, div_mul_eq_mul_div, ← Complex.exp_add,
      div_eq_inv_mul]
    congr 2
    rw [hαc]
    push_cast
    field_simp
  have hroot : (1 : ℂ) / (α : ℂ) ^ (1 / 2 : ℂ) = ((√(2 * Real.pi) / b : ℝ) : ℂ) := by
    have h1 : (α : ℂ) ^ (1 / 2 : ℂ) = ((√α : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hα0.le]
      norm_num
    have h2 : √α = b / √(2 * Real.pi) := by rw [hα, Real.sqrt_div (sq_nonneg b), Real.sqrt_sq hb.le]
    rw [h1, h2]
    push_cast
    rw [one_div, inv_div]
  rw [hL, h, hroot, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have e : -(Real.pi : ℂ) / α * (m + Complex.I * ((s + 2 * Real.pi * t * Complex.I) / (2 * Real.pi))) ^ 2 =
      ((s ^ 2 / (2 * b ^ 2) : ℝ) : ℂ) + ((-(2 * Real.pi ^ 2 / b ^ 2) * (m - t) ^ 2 : ℝ) : ℂ)
        + ((-(2 * Real.pi * (m - t) * s / b ^ 2) : ℝ) : ℂ) * Complex.I := by
    have e1 : (m : ℂ) + Complex.I * ((s + 2 * Real.pi * t * Complex.I) / (2 * Real.pi))
        = (m - t) + s / (2 * Real.pi) * Complex.I := by
      field_simp
      linear_combination (2 * Real.pi * t : ℂ) * Complex.I_sq
    rw [e1, hαc]
    push_cast
    field_simp
    linear_combination (-(s : ℂ) ^ 2) * Complex.I_sq
  rw [e, Complex.exp_add, Complex.exp_add, poisC]
  push_cast
  field_simp

private theorem norm_dgMgf_le {b : ℝ} (hb : 0 < b) (s t : ℝ) :
    ‖dgMgf b (s + 2 * Real.pi * t * Complex.I)‖ ≤ poisC b * Real.exp (s ^ 2 / (2 * b ^ 2)) *
      ∑' m : ℤ, Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * (m - t) ^ 2) := by
  have hC := poisC_pos hb
  rw [dgMgf_eq hb, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h (m : ℤ) : ‖((Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * (m - t) ^ 2) : ℝ) : ℂ) *
      Complex.exp (((-(2 * Real.pi * (m - t) * s / b ^ 2) : ℝ) : ℂ) * Complex.I)‖ =
      Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * (m - t) ^ 2) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr h)
  exact (summable_theta hb t).congr fun m => (h m).symm

private theorem dgMgf_imag {b : ℝ} (hb : 0 < b) (t : ℝ) :
    dgMgf b (2 * Real.pi * t * Complex.I) =
      ((poisC b * ∑' m : ℤ, Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * (m - t) ^ 2) : ℝ) : ℂ) := by
  have h := dgMgf_eq hb 0 t
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  simpa using h

/-- The sum of the values of a Gaussian function on a moved grid. -/
private noncomputable def gridSum (b x : ℝ) : ℝ := ∑' i : ℤ, Real.exp (-(b * (i - x)) ^ 2 / 2)

private theorem gridSum_term (b x : ℝ) (i : ℤ) : Real.exp (-(b * (i - x)) ^ 2 / 2) =
    Real.exp (-(b * x) ^ 2 / 2) * (dgWeight b i * Real.exp (b ^ 2 * x * i)) := by
  rw [dgWeight, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem summable_grid {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Summable fun i : ℤ => Real.exp (-(b * (i - x)) ^ 2 / 2) := by
  have h := (summable_dgMgf hb ((b ^ 2 * x : ℝ) : ℂ)).norm.mul_left (Real.exp (-(b * x) ^ 2 / 2) * dgNorm b)
  refine h.congr fun i => ?_
  rw [gridSum_term, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (dgMass_pos hb i).le,
    Complex.re_ofReal_mul, Complex.intCast_re, dgMass]
  have := (dgNorm_pos hb).ne'
  field_simp

private theorem gridSum_zero (b : ℝ) : gridSum b 0 = dgNorm b := by
  simp [gridSum, dgNorm, dgWeight]

private theorem summable_cos {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Summable fun m : ℤ => Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * m ^ 2) * Real.cos (2 * Real.pi * m * x) := by
  have h := summable_theta hb 0
  simp only [sub_zero] at h
  refine Summable.of_norm_bounded h fun m => ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- **Poisson summation**: the grid sum as a cosine series with positive coefficients. -/
private theorem gridSum_eq {b : ℝ} (hb : 0 < b) (x : ℝ) : gridSum b x =
    √(2 * Real.pi) / b * ∑' m : ℤ, Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * m ^ 2) * Real.cos (2 * Real.pi * m * x) := by
  have hN := (dgNorm_pos hb).ne'
  have h := congrArg Complex.re (dgMgf_eq hb (b ^ 2 * x) 0)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, sub_zero, Complex.re_ofReal_mul] at h
  have h1 : (dgMgf b ((b ^ 2 * x : ℝ) : ℂ)).re = ∑' k : ℤ, dgMass b k * Real.exp (b ^ 2 * x * k) := by
    rw [dgMgf, ← Complex.ofReal_re (∑' k : ℤ, dgMass b k * Real.exp (b ^ 2 * x * k)), Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun k => ?_
    push_cast
    ring
  have hs := summable_theta hb 0
  simp only [sub_zero] at hs
  rw [h1, Complex.re_tsum (Summable.of_norm (hs.congr fun m => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]))] at h
  have h2 : gridSum b x = Real.exp (-(b * x) ^ 2 / 2) * dgNorm b *
      ∑' k : ℤ, dgMass b k * Real.exp (b ^ 2 * x * k) := by
    rw [gridSum, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [gridSum_term, dgMass]
    field_simp
  have h3 : Real.exp (-(b * x) ^ 2 / 2) * Real.exp ((b ^ 2 * x) ^ 2 / (2 * b ^ 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1
    field_simp
    ring
  have h4 : ∀ m : ℤ, (((Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * m ^ 2) : ℝ) : ℂ) *
      Complex.exp (((-(2 * Real.pi * m * (b ^ 2 * x) / b ^ 2) : ℝ) : ℂ) * Complex.I)).re =
      Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * m ^ 2) * Real.cos (2 * Real.pi * m * x) := fun m => by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    congr 2
    field_simp
  simp only [h4] at h
  rw [h2, h, poisC]
  calc _ = (Real.exp (-(b * x) ^ 2 / 2) * Real.exp ((b ^ 2 * x) ^ 2 / (2 * b ^ 2))) * (dgNorm b *
        (√(2 * Real.pi) / (b * dgNorm b))) * ∑' m : ℤ, Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * m ^ 2) *
          Real.cos (2 * Real.pi * m * x) := by ring
    _ = _ := by rw [h3, one_mul]; congr 1; field_simp

private theorem gridSum_le {b : ℝ} (hb : 0 < b) (x : ℝ) : gridSum b x ≤ dgNorm b := by
  rw [← gridSum_zero, gridSum_eq hb, gridSum_eq hb]
  refine mul_le_mul_of_nonneg_left ((summable_cos hb x).tsum_le_tsum (fun m => ?_) (summable_cos hb 0))
    (by positivity)
  rw [mul_zero, Real.cos_zero]
  exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le

private theorem gridSum_lt {b : ℝ} (hb : 0 < b) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : gridSum b x < dgNorm b := by
  have hπ := Real.pi_pos
  rw [← gridSum_zero, gridSum_eq hb, gridSum_eq hb]
  refine mul_lt_mul_of_pos_left (Summable.tsum_lt_tsum (i := 1) (fun m => ?_) ?_ (summable_cos hb x)
    (summable_cos hb 0)) (by positivity)
  · rw [mul_zero, Real.cos_zero]
    exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
  · rw [mul_zero, Real.cos_zero]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_) (Real.exp_pos _)
    rw [Int.cast_one, mul_one] at h
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h
    nlinarith

private theorem gridSum_ge {b : ℝ} (hb : 0 < b) (x : ℝ) : Real.exp (-b ^ 2 / 2) ≤ gridSum b x := by
  refine le_trans ?_ ((summable_grid hb x).le_tsum ⌊x⌋ fun _ _ => (Real.exp_pos _).le)
  refine Real.exp_le_exp.2 ?_
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 : ((⌊x⌋ : ℝ) - x) ^ 2 ≤ 1 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
  rw [mul_pow]
  linarith

/-! ### The strict inequality for the central mass -/

/-- The Fourier coefficients of the power of the Laplace transform on the line `Re z = s` are `P[S = m] exp (s m)`. -/
private theorem dgSumMass_eq_integral {a : ℝ} (ha : 0 < a) (n : ℕ) (s : ℝ) (m : ℤ) :
    ((dgSumMass a n m * Real.exp (s * m) : ℝ) : ℂ) = ∫ t in (0 : ℝ)..1,
      dgMgf a (s + 2 * Real.pi * t * Complex.I) ^ n * Complex.exp (-(2 * Real.pi * m * t : ℝ) * Complex.I) := by
  have hsum := (hasSum_dgSum_exp ha n (s : ℂ)).summable.norm
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
    (F := fun (k : ℤ) (t : ℝ) => ((dgSumMass a n k * Real.exp (s * k) : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * (k - m) * Complex.I) * t))
    (f := fun t : ℝ => dgMgf a (s + 2 * Real.pi * t * Complex.I) ^ n *
      Complex.exp (-(2 * Real.pi * m * t : ℝ) * Complex.I))
    (fun k _ => ‖(dgSumMass a n k : ℂ) * Complex.exp (s * k)‖)
    (fun k => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun k => ae_of_all _ fun t _ => by
      have e : (2 * Real.pi * (k - m) * Complex.I) * (t : ℂ) =
          ((2 * Real.pi * (k - m) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one]
      push_cast
      exact le_rfl)
    (ae_of_all _ fun _ _ => hsum)
    (by simp)
    (ae_of_all _ fun t _ => by
      have h := (hasSum_dgSum_exp ha n (s + 2 * Real.pi * t * Complex.I)).mul_right
        (Complex.exp (-(2 * Real.pi * m * t : ℝ) * Complex.I))
      refine h.congr_fun fun k => ?_
      push_cast
      rw [mul_assoc (dgSumMass a n k : ℂ), mul_assoc (dgSumMass a n k : ℂ), ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring)
  rw [← key.tsum_eq, tsum_eq_single m]
  · simp
  · intro k hk
    have hc : (2 * Real.pi * (k - m) * Complex.I : ℂ) ≠ 0 := by
      have h1 : (k : ℂ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hk)
      have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [h1, h2]
    have h1 : Complex.exp (2 * Real.pi * (k - m) * Complex.I) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨k - m, by push_cast; ring⟩
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    simp [h1]

private theorem continuous_dgMgf_line {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Continuous fun t : ℝ => dgMgf a (s + 2 * Real.pi * t * Complex.I) := by
  unfold dgMgf
  refine continuous_tsum (fun k => by fun_prop) (summable_dgMgf ha (s : ℂ)).norm fun k t => ?_
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  refine le_of_eq ?_
  congr 2
  simp

/-- The bound for the Laplace transform on a vertical line, against its values on the imaginary axis. -/
private theorem norm_dgMgf_le' {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    ‖dgMgf a (s + 2 * Real.pi * t * Complex.I)‖ ≤
      Real.exp (s ^ 2 / (2 * a ^ 2)) * ‖dgMgf a (2 * Real.pi * t * Complex.I)‖ := by
  have hC := poisC_pos ha
  have h0 : 0 ≤ ∑' m : ℤ, Real.exp (-(2 * Real.pi ^ 2 / a ^ 2) * (m - t) ^ 2) :=
    tsum_nonneg fun m => (Real.exp_pos _).le
  refine (norm_dgMgf_le ha s t).trans_eq ?_
  rw [dgMgf_imag ha, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

private theorem dgSumMass_zero_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    dgSumMass a n 0 = ∫ t in (0 : ℝ)..1, ‖dgMgf a (2 * Real.pi * t * Complex.I)‖ ^ n := by
  have h := dgSumMass_eq_integral ha n 0 0
  rw [← Complex.ofReal_inj, ← intervalIntegral.integral_ofReal]
  simp only [Int.cast_zero, mul_zero, Real.exp_zero, mul_one, zero_mul, Complex.ofReal_zero, neg_zero,
    Complex.exp_zero, zero_add] at h
  rw [h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hC := poisC_pos ha
  have h0 : 0 ≤ ∑' m : ℤ, Real.exp (-(2 * Real.pi ^ 2 / a ^ 2) * (m - t) ^ 2) :=
    tsum_nonneg fun m => (Real.exp_pos _).le
  simp only [dgMgf_imag ha, Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity)]
  push_cast
  rfl

private theorem norm_dgSum_le_integral {a : ℝ} (ha : 0 < a) (n : ℕ) (s : ℝ) (m : ℤ) :
    dgSumMass a n m * Real.exp (s * m) ≤
      ∫ t in (0 : ℝ)..1, ‖dgMgf a (s + 2 * Real.pi * t * Complex.I)‖ ^ n := by
  have h := congrArg norm (dgSumMass_eq_integral ha n s m)
  rw [Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (dgSumMass_nonneg ha n m) (Real.exp_pos _).le)] at h
  rw [h]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : (-(2 * Real.pi * m * t : ℝ) : ℂ) = ((-(2 * Real.pi * m * t) : ℝ) : ℂ) := by push_cast; ring
  simp only [norm_mul, norm_pow, e, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem exp_tilt {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    Real.exp ((a ^ 2 * k / n) ^ 2 / (2 * a ^ 2)) ^ n = Real.exp ((a * k) ^ 2 / (2 * n)) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

private theorem tilt_exp {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    Real.exp (a ^ 2 * k / n * k) = Real.exp ((a * k) ^ 2 / (2 * n)) * Real.exp ((a * k) ^ 2 / (2 * n)) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **The central multiplier is the largest one**: `P[S = k] ≤ P[S = 0] exp (-(a k)² / (2n))`. -/
theorem dgSumMass_le {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    dgSumMass a n k * Real.exp ((a * k) ^ 2 / (2 * n)) ≤ dgSumMass a n 0 := by
  have h := norm_dgSum_le_integral ha n (a ^ 2 * k / n) k
  have h2 : ∫ t in (0 : ℝ)..1, ‖dgMgf a ((a ^ 2 * k / n : ℝ) + 2 * Real.pi * t * Complex.I)‖ ^ n ≤
      ∫ t in (0 : ℝ)..1, Real.exp ((a * k) ^ 2 / (2 * n)) * ‖dgMgf a (2 * Real.pi * t * Complex.I)‖ ^ n := by
    have c0 := continuous_dgMgf_line ha 0
    simp only [Complex.ofReal_zero, zero_add] at c0
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_dgMgf_line ha _).norm.pow n).intervalIntegrable _ _)
      ((continuous_const.mul (c0.norm.pow n)).intervalIntegrable _ _) fun t _ => ?_
    rw [← exp_tilt ha hn, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_dgMgf_le' ha _ t) n
  rw [intervalIntegral.integral_const_mul, ← dgSumMass_zero_eq ha] at h2
  have h3 := h.trans h2
  rw [tilt_exp hn, ← mul_assoc, mul_comm] at h3
  exact le_of_mul_le_mul_left h3 (Real.exp_pos _)

/-- The inequality is strict at `k = 1` for `n ≥ 2`. -/
theorem dgSumMass_one_lt {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) :
    dgSumMass a n 1 * Real.exp (a ^ 2 / (2 * n)) < dgSumMass a n 0 := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := norm_dgSum_le_integral ha n (a ^ 2 * (1 : ℤ) / n) 1
  have h2 : ∫ t in (0 : ℝ)..1, ‖dgMgf a ((a ^ 2 * (1 : ℤ) / n : ℝ) + 2 * Real.pi * t * Complex.I)‖ ^ n <
      ∫ t in (0 : ℝ)..1, Real.exp ((a * (1 : ℤ)) ^ 2 / (2 * n)) *
        ‖dgMgf a (2 * Real.pi * t * Complex.I)‖ ^ n := by
    have c0 := continuous_dgMgf_line ha 0
    simp only [Complex.ofReal_zero, zero_add] at c0
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      ((continuous_dgMgf_line ha _).norm.pow n).continuousOn
      (continuous_const.mul (c0.norm.pow n)).continuousOn (fun t _ => ?_) ⟨0, by simp, ?_⟩
    · rw [← exp_tilt ha hn1, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_dgMgf_le' ha _ t) n
    · rw [← exp_tilt ha hn1, ← mul_pow]
      refine pow_lt_pow_left₀ ?_ (norm_nonneg _) (by omega)
      -- at `t = 0` the two sides are grid sums
      have hx : gridSum a (1 / n) < dgNorm a :=
        gridSum_lt ha (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
      have hN := dgNorm_pos ha
      have e (x : ℝ) : ‖dgMgf a ((a ^ 2 * x : ℝ) : ℂ)‖ =
          Real.exp ((a ^ 2 * x) ^ 2 / (2 * a ^ 2)) * (gridSum a x / dgNorm a) := by
        have e1 : dgMgf a ((a ^ 2 * x : ℝ) : ℂ) =
            ((∑' k : ℤ, dgMass a k * Real.exp (a ^ 2 * x * k) : ℝ) : ℂ) := by
          rw [dgMgf, Complex.ofReal_tsum]
          refine tsum_congr fun k => ?_
          push_cast
          ring
        rw [e1, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun k =>
          mul_nonneg (dgMass_pos ha k).le (Real.exp_pos _).le), gridSum, ← tsum_div_const, ← tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [gridSum_term, dgMass]
        have h3 : Real.exp ((a ^ 2 * x) ^ 2 / (2 * a ^ 2)) * Real.exp (-(a * x) ^ 2 / 2) = 1 := by
          rw [← Real.exp_add, ← Real.exp_zero]
          congr 1
          field_simp
          ring
        calc _ = 1 * (dgWeight a k * Real.exp (a ^ 2 * x * k) / dgNorm a) := by ring
          _ = _ := by rw [← h3]; ring
      have e0 := e 0
      rw [gridSum_zero, div_self hN.ne'] at e0
      simp only [mul_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, Real.exp_zero, mul_one] at e0
      have e1 : (a ^ 2 * ((1 : ℤ) : ℝ) / n : ℝ) = a ^ 2 * (1 / n) := by push_cast; ring
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
      rw [e1, e, e0, mul_one]
      exact mul_lt_of_lt_one_right (Real.exp_pos _) ((div_lt_one hN).2 hx)
  rw [intervalIntegral.integral_const_mul, ← dgSumMass_zero_eq ha] at h2
  have h3 := h.trans_lt h2
  rw [tilt_exp hn1, ← mul_assoc, mul_comm] at h3
  have h4 := lt_of_mul_lt_mul_left h3 (Real.exp_pos _).le
  simpa using h4

/-- The scale of the discrete Gaussian law with the same exponential envelope: `√n σ`, so `a / √n`. -/
private theorem dgWeight_env (a : ℝ) (n : ℕ) (k : ℤ) :
    dgWeight (a / √n) k = Real.exp (-((a * k) ^ 2 / (2 * n))) := by
  rw [dgWeight]
  congr 1
  rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← neg_div, div_div, neg_div]
  ring

/-- **The strict inequality for the central mass** (`n ≥ 2`): the sum of `n` discrete Gaussian numbers with the scale `σ` has a
larger mass at `0` than one discrete Gaussian number with the scale `√n σ`. -/
theorem dgMass_zero_lt_dgSumMass_zero {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) :
    dgMass (a / √n) 0 < dgSumMass a n 0 := by
  have hn1 : 1 ≤ n := by omega
  have hb : 0 < a / √n := div_pos ha (Real.sqrt_pos.2 (by exact_mod_cast hn1))
  have hs := (summable_dgWeight hb).hasSum.mul_left (dgSumMass a n 0)
  have hle (k : ℤ) : dgSumMass a n k ≤ dgSumMass a n 0 * dgWeight (a / √n) k := by
    rw [dgWeight_env, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact dgSumMass_le ha hn1 k
  have hlt : dgSumMass a n 1 < dgSumMass a n 0 * dgWeight (a / √n) 1 := by
    rw [dgWeight_env, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    simpa using dgSumMass_one_lt ha hn
  have h := hasSum_lt hle hlt (hasSum_dgSumMass ha n) hs
  have hw : dgWeight (a / √n) 0 = 1 := by simp [dgWeight]
  rw [dgMass, hw, div_lt_iff₀ (dgNorm_pos hb)]
  exact h

/-! ### The sum against its discrete Gaussian envelope -/

/-- The scale parameter of the grid sum that occurs when one more summand is added. -/
private noncomputable def stepScale (a : ℝ) (n : ℕ) : ℝ := a * √((n + 1) / n)

private theorem stepScale_sq (a : ℝ) (n : ℕ) : stepScale a n ^ 2 = a ^ 2 * ((n + 1) / n) := by
  rw [stepScale, mul_pow, Real.sq_sqrt (by positivity)]

private theorem stepScale_bounds {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    a ≤ stepScale a n ∧ stepScale a n ^ 2 ≤ 2 * a ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (1 : ℝ) ≤ (n + 1) / n := by rw [le_div_iff₀ h0]; linarith
  have h2 : ((n : ℝ) + 1) / n ≤ 2 := by rw [div_le_iff₀ h0]; linarith
  refine ⟨?_, ?_⟩
  · exact le_mul_of_one_le_right ha.le (Real.one_le_sqrt.2 h1)
  · rw [stepScale_sq]
    nlinarith [sq_nonneg a]

/-- To complete the square in the convolution. -/
private theorem weight_mul_weight {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (k j : ℤ) :
    dgWeight (a / √n) j * dgWeight a (k - j) =
      dgWeight (a / √(n + 1 : ℕ)) k *
        Real.exp (-(stepScale a n * (j - (n * k / (n + 1) : ℝ))) ^ 2 / 2) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [dgWeight_env, dgWeight_env, dgWeight, ← Real.exp_add, ← Real.exp_add, mul_pow (stepScale a n), stepScale_sq]
  congr 1
  push_cast
  field_simp
  ring

/-- **The envelope.** If each grid sum has at least the part `1 / κ` of its largest value, then the masses of the sum of `n`
discrete Gaussian numbers agree with a multiple of the envelope up to the factor `κ ^ (n - 1)`. -/
private theorem dgSumMass_env {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (H : ∀ n : ℕ, 1 ≤ n → ∀ x, dgNorm (stepScale a n) ≤ κ * gridSum (stepScale a n) x) {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℝ, 0 < m ∧ ∀ k, m * dgWeight (a / √n) k ≤ dgSumMass a n k ∧
      dgSumMass a n k ≤ κ ^ (n - 1) * m * dgWeight (a / √n) k := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨(dgNorm a)⁻¹, inv_pos.2 (dgNorm_pos ha), fun k => ?_⟩
    rw [dgSumMass_one, dgMass, Nat.cast_one, Real.sqrt_one, div_one, div_eq_inv_mul]
    simp
  | succ n hn ih =>
    obtain ⟨m, hm, ih⟩ := ih
    have hN := dgNorm_pos ha
    have hb : 0 < stepScale a n := ha.trans_le (stepScale_bounds ha hn).1
    have hNb := dgNorm_pos hb
    refine ⟨m * dgNorm (stepScale a n) / (κ * dgNorm a), by positivity, fun k => ?_⟩
    set E := dgWeight (a / √(n + 1 : ℕ)) k
    have hE : 0 < E := dgWeight_pos _ _
    set T := gridSum (stepScale a n) (n * k / (n + 1)) with hT
    -- the convolution of the envelope with one summand
    have hsum : HasSum (fun j : ℤ => dgWeight (a / √n) j * dgMass a (k - j)) (E * T / dgNorm a) := by
      have h := ((summable_grid hb (n * k / (n + 1))).hasSum.mul_left E).div_const (dgNorm a)
      refine h.congr_fun fun j => ?_
      rw [← weight_mul_weight hn, dgMass, mul_div_assoc]
    have hp := (summable_step' ha n k).hasSum
    rw [← dgSumMass_succ] at hp
    have hlo := hasSum_le (fun j => by
      have := mul_le_mul_of_nonneg_right (ih j).1 (dgMass_pos ha (k - j)).le
      rwa [mul_assoc] at this) (hsum.mul_left m) hp
    have hhi := hasSum_le (fun j => by
      have := mul_le_mul_of_nonneg_right (ih j).2 (dgMass_pos ha (k - j)).le
      rwa [mul_assoc _ (dgWeight _ _)] at this) hp (hsum.mul_left (κ ^ (n - 1) * m))
    have h1 : dgNorm (stepScale a n) ≤ κ * T := H n hn _
    have h2 : T ≤ dgNorm (stepScale a n) := gridSum_le hb _
    constructor
    · refine le_trans ?_ hlo
      calc _ = m * E / (κ * dgNorm a) * dgNorm (stepScale a n) := by ring
        _ ≤ m * E / (κ * dgNorm a) * (κ * T) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    · refine hhi.trans ?_
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [Nat.add_sub_cancel]
      calc _ = κ ^ r * m * E / dgNorm a * T := by ring
        _ ≤ κ ^ r * m * E / dgNorm a * dgNorm (stepScale a (r + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [pow_succ]; field_simp

/-- After normalization: the two laws agree up to the factor `κ ^ (n - 1)`. -/
private theorem dgSumMass_ratio_bound {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (H : ∀ n : ℕ, 1 ≤ n → ∀ x, dgNorm (stepScale a n) ≤ κ * gridSum (stepScale a n) x) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k, dgSumMass a n k ≤ κ ^ (n - 1) * dgMass (a / √n) k) ∧
      ∀ k, dgMass (a / √n) k ≤ κ ^ (n - 1) * dgSumMass a n k := by
  obtain ⟨m, hm, h⟩ := dgSumMass_env ha hκ H hn
  have hb : 0 < a / √n := div_pos ha (Real.sqrt_pos.2 (by exact_mod_cast hn))
  have hN := dgNorm_pos hb
  have hs := (summable_dgWeight hb).hasSum
  have h1 : m * dgNorm (a / √n) ≤ 1 := hasSum_le (fun k => (h k).1) (hs.mul_left m) (hasSum_dgSumMass ha n)
  have h2 : 1 ≤ κ ^ (n - 1) * m * dgNorm (a / √n) :=
    hasSum_le (fun k => (h k).2) (hasSum_dgSumMass ha n) (hs.mul_left _)
  have hK : 0 < κ ^ (n - 1) := by positivity
  refine ⟨fun k => (h k).2.trans ?_, fun k => ?_⟩
  · have hq := dgMass_pos hb k
    have e : dgWeight (a / √n) k = dgMass (a / √n) k * dgNorm (a / √n) := by rw [dgMass, div_mul_cancel₀ _ hN.ne']
    rw [e]
    calc _ = κ ^ (n - 1) * dgMass (a / √n) k * (m * dgNorm (a / √n)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h1
  · have hw := dgWeight_pos (a / √n) k
    rw [dgMass, div_le_iff₀ hN]
    calc dgWeight (a / √n) k ≤ dgWeight (a / √n) k * (κ ^ (n - 1) * m * dgNorm (a / √n)) :=
          le_mul_of_one_le_right hw.le h2
      _ = κ ^ (n - 1) * (m * dgWeight (a / √n) k) * dgNorm (a / √n) := by ring
      _ ≤ _ := by
        have := (h k).1
        gcongr

/-! ### From a bound for the masses to a bound for the levels -/

private theorem Phi_zero' : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

/-- If a function has a limit `0` at infinity and does not increase, then it is not negative. -/
private theorem nonneg_of_antitoneOn {f : ℝ → ℝ} {c : ℝ} (hf : AntitoneOn f (Ici c)) (hlim : Tendsto f atTop (𝓝 0))
    {t : ℝ} (ht : c ≤ t) : 0 ≤ f t :=
  le_of_tendsto hlim ((eventually_ge_atTop t).mono fun _ hs => hf ht (ht.trans hs) hs)

private theorem tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have h : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [h, ← mul_zero (√(2 * Real.pi))⁻¹]
  refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
  have h2 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
  refine (tendsto_neg_atTop_atBot.comp h2).congr fun y => ?_
  simp [neg_div]

private theorem tendsto_Phi_neg_atTop : Tendsto (fun t => Phi (-t)) atTop (𝓝 0) :=
  tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot

private theorem hasDerivAt_Phi_neg (t : ℝ) : HasDerivAt (fun t => Phi (-t)) (-phi t) t := by
  refine ((hasDerivAt_Phi (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
  rw [phi_neg]
  ring

private theorem hasDerivAt_hazard (c t : ℝ) :
    HasDerivAt (fun t => phi t - c * Phi (-t)) ((c - t) * phi t) t := by
  refine ((hasDerivAt_phi t).sub ((hasDerivAt_Phi_neg t).const_mul c)).congr_deriv ?_
  ring

private theorem hazard_nonneg_of_le {c t : ℝ} (ht : c ≤ t) : c * Phi (-t) ≤ phi t := by
  have hd := hasDerivAt_hazard c
  have hf : AntitoneOn (fun t => phi t - c * Phi (-t)) (Ici c) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici c) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (mem_Ioi.1 ht).le) (phi_pos t).le
  have hlim : Tendsto (fun t => phi t - c * Phi (-t)) atTop (𝓝 0) := by
    simpa using tendsto_phi_atTop.sub (tendsto_Phi_neg_atTop.const_mul c)
  linarith [nonneg_of_antitoneOn hf hlim ht]

/-- The hazard rate `φ(t) / Φ(-t)` is at least `2 φ(0)` for `t ≥ 0`. -/
private theorem hazard_zero {t : ℝ} (ht : 0 ≤ t) : 2 * phi 0 * Phi (-t) ≤ phi t := by
  rcases le_total (2 * phi 0) t with h | h
  · exact hazard_nonneg_of_le h
  · have hd := hasDerivAt_hazard (2 * phi 0)
    have hf : MonotoneOn (fun t => phi t - 2 * phi 0 * Phi (-t)) (Icc 0 (2 * phi 0)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      exact mul_nonneg (sub_nonneg.2 ht.2.le) (phi_pos t).le
    have h1 := hf ⟨le_rfl, ht.trans h⟩ ⟨ht, h⟩ ht
    simp only [neg_zero, Phi_zero'] at h1
    linarith

private theorem le_add_log {x y c K : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (H : ∀ t, y ≤ t → c * Phi (-t) ≤ phi t)
    (h : Phi (-y) ≤ K * Phi (-x)) : x ≤ y + Real.log K / c := by
  have hK0 : 0 < K := by linarith
  rcases le_total x y with hxy | hxy
  · have := div_nonneg (Real.log_nonneg hK) hc.le
    linarith
  have hd (t : ℝ) : HasDerivAt (fun t => Real.log (Phi (-t)) + c * t) (-phi t / Phi (-t) + c) t := by
    refine (((hasDerivAt_Phi_neg t).log (Phi_pos _).ne').add ((hasDerivAt_id t).const_mul c)).congr_deriv ?_
    ring
  have hf : AntitoneOn (fun t => Real.log (Phi (-t)) + c * t) (Ici y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici y) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv, neg_div]
    have := (le_div_iff₀ (Phi_pos (-t))).2 (H t (mem_Ioi.1 ht).le)
    linarith
  have h1 := hf self_mem_Ici (mem_Ici.2 hxy) hxy
  have h2 := Real.log_le_log (Phi_pos _) h
  rw [Real.log_mul hK0.ne' (Phi_pos _).ne'] at h2
  simp only at h1
  have h3 : c * (x - y) ≤ Real.log K := by linarith
  have h4 := (le_div_iff₀' hc).2 h3
  linarith

private theorem summable_latCut' {p : ℤ → ℝ} (hL : IsSymmLatticeLaw p) (j : ℤ) :
    Summable fun k : ℤ => if k ≤ j then p k else 0 := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hL.hasSum.summable <;>
  · have := (hL.pos k).le
    split_ifs <;> simp [this]

/-- The upper tails of the two laws. -/
private theorem Phi_neg_latLevel_le {p q : ℤ → ℝ} (hp : IsSymmLatticeLaw p) (hq : IsSymmLatticeLaw q) {K : ℝ}
    (h : ∀ k, p k ≤ K * q k) (j : ℤ) : Phi (-latLevel p j) ≤ K * Phi (-latLevel q j) := by
  rw [← latLevel_neg hp, ← latLevel_neg hq, Phi_latLevel hp, Phi_latLevel hq, latCDF, latCDF, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_latCut' hp _) ((summable_latCut' hq _).mul_left K)
  split_ifs
  · exact h k
  · simp

private theorem latLevel_nonneg {p : ℤ → ℝ} (hp : IsSymmLatticeLaw p) {j : ℤ} (hj : 0 ≤ j) : 0 ≤ latLevel p j := by
  have h1 := (latLevel_strictMono hp).monotone hj
  have h2 := latStep_pos hp 0
  rw [latStep_zero hp, latMuStar, ← latCDF_zero hp, ← latLevel] at h2
  linarith

private theorem abs_latLevel_sub_le {p q : ℤ → ℝ} (hp : IsSymmLatticeLaw p) (hq : IsSymmLatticeLaw q) {K c : ℝ}
    (hK : 1 ≤ K) (h1 : ∀ k, p k ≤ K * q k) (h2 : ∀ k, q k ≤ K * p k) (hc : 0 < c) {j : ℤ}
    (hcp : ∀ t, latLevel p j ≤ t → c * Phi (-t) ≤ phi t) (hcq : ∀ t, latLevel q j ≤ t → c * Phi (-t) ≤ phi t) :
    |latLevel p j - latLevel q j| ≤ Real.log K / c := by
  have e1 := le_add_log hc hK hcp (Phi_neg_latLevel_le hp hq h1 j)
  have e2 := le_add_log hc hK hcq (Phi_neg_latLevel_le hq hp h2 j)
  rw [abs_le]
  constructor <;> linarith

/-- The cells of the two laws, for a cell on the right side of the centre. -/
private theorem latStep_le_add {p q : ℤ → ℝ} (hp : IsSymmLatticeLaw p) (hq : IsSymmLatticeLaw q) {K : ℝ}
    (hK : 1 ≤ K) (h1 : ∀ k, p k ≤ K * q k) (h2 : ∀ k, q k ≤ K * p k) {j : ℤ} (hj : 1 ≤ j) :
    latStep p j ≤ latStep q j + Real.log K / phi 0 := by
  have hφ := phi_pos 0
  have key {i : ℤ} (hi : 0 ≤ i) := abs_latLevel_sub_le hp hq hK h1 h2 (c := 2 * phi 0) (by positivity) (j := i)
    (fun t ht => hazard_zero ((latLevel_nonneg hp hi).trans ht))
    (fun t ht => hazard_zero ((latLevel_nonneg hq hi).trans ht))
  have k1 := (abs_le.1 (key (show 0 ≤ j by omega))).2
  have k2 := (abs_le.1 (key (show 0 ≤ j - 1 by omega))).1
  have e : Real.log K / phi 0 = Real.log K / (2 * phi 0) + Real.log K / (2 * phi 0) := by field_simp; ring
  rw [latStep, latStep, e]
  linarith

/-! ### The exact parameter of the sum, and the strict separation -/

private theorem isSymm_dgMass {b : ℝ} (hb : 0 < b) : IsSymmLatticeLaw (dgMass b) :=
  ⟨dgMass_pos hb, dgMass_neg b, hasSum_dgMass hb⟩

/-- A bound for the ratio of the grid sums that holds for each `σ`. -/
private theorem crude_grid {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    dgNorm (stepScale a n) ≤ (dgNorm a * Real.exp (a ^ 2)) * gridSum (stepScale a n) x := by
  obtain ⟨h1, h2⟩ := stepScale_bounds ha hn
  have hb := ha.trans_le h1
  have hN := dgNorm_pos ha
  have h3 : dgNorm (stepScale a n) ≤ dgNorm a := by
    refine (summable_dgWeight hb).tsum_le_tsum (fun k => Real.exp_le_exp.2 ?_) (summable_dgWeight ha)
    have : a ^ 2 ≤ stepScale a n ^ 2 := pow_le_pow_left₀ ha.le h1 2
    have := mul_le_mul_of_nonneg_right this (sq_nonneg (k : ℝ))
    rw [mul_pow, mul_pow]
    linarith
  have h4 := gridSum_ge hb x
  have h5 : 1 ≤ Real.exp (a ^ 2) * gridSum (stepScale a n) x := by
    calc (1 : ℝ) = Real.exp (a ^ 2) * Real.exp (-a ^ 2) := by rw [← Real.exp_add]; simp
      _ ≤ Real.exp (a ^ 2) * Real.exp (-stepScale a n ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  calc _ ≤ dgNorm a * 1 := by rw [mul_one]; exact h3
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h5 hN.le

/-- **The reduction to cells** for the sum: the unit shift satisfies `μ`-Gaussian differential privacy in both directions if and
only if each cell has a length of at most `μ`. -/
theorem symIndist_gdp_dgSum_iff {a μ : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    SymIndist (Curve.gdp μ) (latMeasure (dgSumMass a n)) (latShift (dgSumMass a n) 1) ↔
      ∀ j : ℤ, latStep (dgSumMass a n) j ≤ μ := by
  have hL := isSymmLatticeLaw_dgSumMass ha hn
  have hv := latCurv_dgSumMass_nonpos ha hn
  constructor
  · intro h
    have hμ : latMuStar (dgSumMass a n) ≤ μ := by
      by_contra! hlt
      exact not_indist_gdp_latShift_one hL hlt h.1
    have := (indist_gdp_latShift_iff (D := 1) hL hv ((latMuStar_pos hL).le.trans hμ) le_rfl).1 (by simpa using h.1)
    simpa [latStep] using this
  · intro h
    have hμ : 0 ≤ μ := (latStep_pos hL 0).le.trans (h 0)
    have h' : ∀ j : ℤ, latLevel (dgSumMass a n) j - latLevel (dgSumMass a n) (j - (1 : ℕ)) ≤ μ := by
      simpa [latStep] using h
    have h1 := (indist_gdp_latShift_iff (D := 1) hL hv hμ le_rfl).2 h'
    have h2 := (indist_gdp_latShift_iff' (D := 1) hL hv hμ le_rfl).2 h'
    exact ⟨by simpa using h1, by simpa using h2⟩

/-- **The central cell of the sum is strictly longer** than the exact parameter of one discrete Gaussian number with the scale
`√n σ`. -/
theorem dgMuStar_lt_latMuStar_dgSum {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) :
    dgMuStar (a / √n) < latMuStar (dgSumMass a n) := by
  have hn1 : 1 ≤ n := by omega
  have hb : 0 < a / √n := div_pos ha (Real.sqrt_pos.2 (by exact_mod_cast hn1))
  have hL := isSymmLatticeLaw_dgSumMass ha hn1
  have hq := isSymm_dgMass hb
  have h := dgMass_zero_lt_dgSumMass_zero ha hn
  have h1 : latLevel (dgMass (a / √n)) 0 < latLevel (dgSumMass a n) 0 := by
    rw [← Phi_strictMono.lt_iff_lt, Phi_latLevel hq, Phi_latLevel hL, latCDF_zero hq, latCDF_zero hL]
    linarith
  rw [latLevel, latLevel, latCDF_zero hq, latCDF_zero hL] at h1
  rw [dgMuStar, latMuStar]
  linarith

/-- Far from the centre the cells of the sum are shorter than its central cell. -/
private theorem eventually_latStep_lt {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → latStep (dgSumMass a n) j < latMuStar (dgSumMass a n) := by
  have hn1 : 1 ≤ n := by omega
  set b := a / √n with hbdef
  have hb : 0 < b := div_pos ha (Real.sqrt_pos.2 (by exact_mod_cast hn1))
  have hp := isSymmLatticeLaw_dgSumMass ha hn1
  have hq := isSymm_dgMass hb
  have hlt := dgMuStar_lt_latMuStar_dgSum ha hn
  have hκ : 1 ≤ dgNorm a * Real.exp (a ^ 2) := by
    have h1 : 1 ≤ dgNorm a := by
      have := (summable_dgWeight ha).le_tsum 0 fun k _ => (dgWeight_pos a k).le
      simpa [dgWeight, dgNorm] using this
    exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (sq_nonneg a))
  obtain ⟨h1, h2⟩ := dgSumMass_ratio_bound ha (by linarith) (crude_grid ha) hn1
  set K := (dgNorm a * Real.exp (a ^ 2)) ^ (n - 1)
  have hK : 1 ≤ K := one_le_pow₀ hκ
  have hlog := Real.log_nonneg hK
  have hφ := phi_pos 0
  -- the levels of the two laws go to infinity
  have hlevq (j : ℕ) : j * b ≤ latLevel (dgMass b) j := by
    induction j with
    | zero => simpa using latLevel_nonneg hq le_rfl
    | succ j ih =>
      have h3 : b < latLevel (dgMass b) (j + 1) - latLevel (dgMass b) (j + 1 - 1) := lt_dgStep hb (j + 1)
      rw [add_sub_cancel_right] at h3
      push_cast
      linarith
  have hlevp (j : ℕ) : j * b - Real.log K / (2 * phi 0) ≤ latLevel (dgSumMass a n) j := by
    have h3 := abs_latLevel_sub_le hp hq hK h1 h2 (c := 2 * phi 0) (by positivity) (j := j)
      (fun t ht => hazard_zero ((latLevel_nonneg hp (by positivity)).trans ht))
      (fun t ht => hazard_zero ((latLevel_nonneg hq (by positivity)).trans ht))
    linarith [(abs_le.1 h3).1, hlevq j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = latMuStar (dgSumMass a n) - dgMuStar b := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (Real.log K + 1) / δ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcK : 2 * (Real.log K / c) < δ := by
    rw [hc]
    have : 2 * (Real.log K / (2 * (Real.log K + 1) / δ)) = δ * (Real.log K / (Real.log K + 1)) := by
      field_simp
    rw [this]
    exact mul_lt_of_lt_one_right hδ0 ((div_lt_one (by linarith)).2 (by linarith))
  obtain ⟨J, hJ⟩ := exists_nat_gt ((c + Real.log K / (2 * phi 0)) / b)
  rw [div_lt_iff₀ hb] at hJ
  have hbig (i : ℕ) (hi : J ≤ i) :
      |latLevel (dgSumMass a n) i - latLevel (dgMass b) i| ≤ Real.log K / c := by
    have h3 : (J : ℝ) * b ≤ i * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hb.le
    have h4 : 0 ≤ Real.log K / (2 * phi 0) := by positivity
    refine abs_latLevel_sub_le hp hq hK h1 h2 hc0 (fun t ht => hazard_nonneg_of_le ?_)
      (fun t ht => hazard_nonneg_of_le ?_)
    · linarith [hlevp i]
    · linarith [hlevq i]
  refine ⟨J + 1, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  have k1 := (abs_le.1 (hbig (i + 1) (by omega))).2
  have k2 := (abs_le.1 (hbig i (by omega))).1
  have k3 : latLevel (dgMass b) (i + 1) - latLevel (dgMass b) (i + 1 - 1) ≤ dgMuStar b :=
    dgStep_le_dgMuStar hb (i + 1)
  push_cast at k1 ⊢
  rw [latStep]
  rw [add_sub_cancel_right] at k3 ⊢
  linarith

/-- **The exact parameter of the sum exists, and a finite threshold attains it.** For `n ≥ 2` there is an integer `j₀ ≥ 0` such
that the cell of `j₀` is a longest cell; its length is the least `μ` for which the unit shift satisfies `μ`-Gaussian differential
privacy in both directions. -/
theorem exists_isLeast_gdp_dgSum {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) :
    ∃ j₀ : ℕ, (∀ j : ℤ, latStep (dgSumMass a n) j ≤ latStep (dgSumMass a n) j₀) ∧
      IsLeast {μ : ℝ | SymIndist (Curve.gdp μ) (latMeasure (dgSumMass a n)) (latShift (dgSumMass a n) 1)}
        (latStep (dgSumMass a n) j₀) := by
  have hn1 : 1 ≤ n := by omega
  have hp := isSymmLatticeLaw_dgSumMass ha hn1
  obtain ⟨J, hJ⟩ := eventually_latStep_lt ha hn
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.range (J + 1)) (fun j : ℕ => latStep (dgSumMass a n) j)
    ⟨0, by simp⟩
  have key (j : ℕ) : latStep (dgSumMass a n) j ≤ latStep (dgSumMass a n) j₀ := by
    rcases lt_or_ge j (J + 1) with h | h
    · exact hj₀ j (Finset.mem_range.2 h)
    · have h1 := hj₀ 0 (by simp)
      rw [Nat.cast_zero, latStep_zero hp] at h1
      exact (hJ j (by omega)).le.trans h1
  have hall (j : ℤ) : latStep (dgSumMass a n) j ≤ latStep (dgSumMass a n) j₀ := by
    obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · exact key i
    · rw [latStep_neg hp]; exact key i
  exact ⟨j₀, hall, (symIndist_gdp_dgSum_iff ha hn1).2 hall, fun μ hμ => (symIndist_gdp_dgSum_iff ha hn1).1 hμ j₀⟩

/-- **The strict separation.** Let `n ≥ 2`. Let `μₙ` be the exact Gaussian-DP parameter of the unit shift for the sum of `n`
discrete Gaussian numbers with the scale `σ = 1 / a`, and let `μ_Y` be the exact parameter for one discrete Gaussian number with
the scale `√n σ`. Then `μₙ ≥ 2 Φ⁻¹ ((1 + P[S = 0]) / 2) > μ_Y`. -/
theorem gdp_dgSum_strict_separation {a μn μY : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n)
    (h1 : IsLeast {μ : ℝ | SymIndist (Curve.gdp μ) (latMeasure (dgSumMass a n)) (latShift (dgSumMass a n) 1)} μn)
    (h2 : IsLeast {μ : ℝ | SymIndist (Curve.gdp μ) (dgMeasure (a / √n)) (dgShift (a / √n) 1)} μY) :
    2 * probit ((1 + dgSumMass a n 0) / 2) ≤ μn ∧ μY < 2 * probit ((1 + dgSumMass a n 0) / 2) := by
  have hn1 : 1 ≤ n := by omega
  have hb : 0 < a / √n := div_pos ha (Real.sqrt_pos.2 (by exact_mod_cast hn1))
  have hp := isSymmLatticeLaw_dgSumMass ha hn1
  refine ⟨?_, ?_⟩
  · have := (symIndist_gdp_dgSum_iff ha hn1).1 h1.1 0
    rwa [latStep_zero hp] at this
  · exact (h2.2 ((symIndist_gdp_dgShift_one_iff hb).2 le_rfl)).trans_lt (dgMuStar_lt_latMuStar_dgSum ha hn)

/-- The discrete Gaussian law with the scale `√n σ` and its unit shift satisfy `dgMuStar (a / √n)`-Gaussian differential privacy;
the sum of `n` discrete Gaussian numbers with the scale `σ` and its unit shift do not. -/
theorem dgSum_not_gdp_of_envelope {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) :
    SymIndist (Curve.gdp (dgMuStar (a / √n))) (dgMeasure (a / √n)) (dgShift (a / √n) 1) ∧
      ¬ Indist (Curve.gdp (dgMuStar (a / √n))) (latMeasure (dgSumMass a n)) (latShift (dgSumMass a n) 1) := by
  have hn1 : 1 ≤ n := by omega
  have hb : 0 < a / √n := div_pos ha (Real.sqrt_pos.2 (by exact_mod_cast hn1))
  exact ⟨(symIndist_gdp_dgShift_one_iff hb).2 le_rfl,
    not_indist_gdp_latShift_one (isSymmLatticeLaw_dgSumMass ha hn1) (dgMuStar_lt_latMuStar_dgSum ha hn)⟩

/-! ### A certified gap between the central cell and the next cell of the discrete Gaussian law -/

/-- A function with the value `0` at `0` and a nonnegative derivative on `[0, ∞)` is nonnegative there. -/
private theorem nonneg_of_deriv {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (h : ∀ t, 0 ≤ t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hf : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact h t (mem_Ioi.1 ht).le
  exact h0 ▸ hf self_mem_Ici (mem_Ici.2 ht) ht

/-- The alternating Taylor bounds for `exp (-v)`, `v ≥ 0`. -/
private theorem exp_neg_taylor {v : ℝ} (hv : 0 ≤ v) :
    1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 - v ^ 5 / 120 ≤ Real.exp (-v) ∧
      Real.exp (-v) ≤ 1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 := by
  have he (t : ℝ) : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hp (n : ℕ) (c t : ℝ) : HasDerivAt (fun t : ℝ => t ^ (n + 1) / c) ((n + 1 : ℕ) * t ^ n / c) t := by
    simpa using (hasDerivAt_pow (n + 1) t).div_const c
  have h1 (t : ℝ) (_ : 0 ≤ t) : 0 ≤ Real.exp (-t) - (1 - t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) := by
    refine nonneg_of_deriv (f := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (fun t => ?_) (by simp) h1 ht
    refine ((((hasDerivAt_id t).const_sub 1).add (hp 1 2 t)).sub (he t)).congr_deriv ?_
    push_cast
    ring
  have h3 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) := by
    refine nonneg_of_deriv (f := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (fun t => ?_)
      (by simp) h2 ht
    refine ((he t).sub ((((hasDerivAt_id t).const_sub 1).add (hp 1 2 t)).sub (hp 2 6 t))).congr_deriv ?_
    push_cast
    ring
  have h4 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) := by
    refine nonneg_of_deriv (f := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (fun t => ?_) (by simp) h3 ht
    refine ((((((hasDerivAt_id t).const_sub 1).add (hp 1 2 t)).sub (hp 2 6 t)).add (hp 3 24 t)).sub
      (he t)).congr_deriv ?_
    push_cast
    ring
  have h5 (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) := by
    refine nonneg_of_deriv
      (f := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
      (fun t => ?_) (by simp) h4 ht
    refine ((he t).sub (((((hasDerivAt_id t).const_sub 1).add (hp 1 2 t)).sub (hp 2 6 t)).add
      (hp 3 24 t) |>.sub (hp 4 120 t))).congr_deriv ?_
    push_cast
    ring
  exact ⟨by linarith [h5 v hv], by linarith [h4 v hv]⟩

/-- `J y = ∫₀^y exp (-t² / 8) dt`, written with the normal distribution function. -/
private noncomputable def gapJ (y : ℝ) : ℝ := √(2 * Real.pi) * (2 * Phi (y / 2) - 1)

private theorem hasDerivAt_gapJ (y : ℝ) : HasDerivAt gapJ (Real.exp (-(y ^ 2 / 8))) y := by
  have h := ((((hasDerivAt_Phi (y / 2)).comp y ((hasDerivAt_id y).div_const 2)).const_mul 2).sub_const 1).const_mul
    √(2 * Real.pi)
  refine h.congr_deriv ?_
  have h0 : √(2 * Real.pi) ≠ 0 := by have := Real.pi_pos; positivity
  rw [phi_eq, show -(y / 2) ^ 2 / 2 = -(y ^ 2 / 8) by ring]
  field_simp

private theorem gapJ_zero : gapJ 0 = 0 := by
  rw [gapJ, zero_div, Phi_zero']
  ring

private theorem gapJ_strictMono : StrictMono gapJ := by
  refine strictMono_of_deriv_pos fun y => ?_
  rw [(hasDerivAt_gapJ y).deriv]
  exact Real.exp_pos _

private theorem gapJ_sub_le {x y : ℝ} (h : x ≤ y) : gapJ y - gapJ x ≤ y - x := by
  have hm : Monotone fun t => t - gapJ t := by
    refine monotone_of_deriv_nonneg (fun t => ((hasDerivAt_id t).sub (hasDerivAt_gapJ t)).differentiableAt)
      fun t => ?_
    have hd := ((hasDerivAt_id t).sub (hasDerivAt_gapJ t)).deriv
    have e : (fun t => t - gapJ t) = id - gapJ := rfl
    rw [e, hd]
    have : Real.exp (-(t ^ 2 / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    linarith
  have := hm h
  simp only at this
  linarith

/-- The Taylor lower bound for `J`. -/
private theorem gapJ_ge {w : ℝ} (hw : 0 ≤ w) :
    w - w ^ 3 / 24 + w ^ 5 / 640 - w ^ 7 / 21504 + w ^ 9 / 884736 - w ^ 11 / 43253760 ≤ gapJ w := by
  have hp (n : ℕ) (c t : ℝ) : HasDerivAt (fun t : ℝ => t ^ (n + 1) / c) ((n + 1 : ℕ) * t ^ n / c) t := by
    simpa using (hasDerivAt_pow (n + 1) t).div_const c
  have h := nonneg_of_deriv (f := fun w => gapJ w -
      (w - w ^ 3 / 24 + w ^ 5 / 640 - w ^ 7 / 21504 + w ^ 9 / 884736 - w ^ 11 / 43253760))
    (fun t => (hasDerivAt_gapJ t).sub (((((hasDerivAt_id t).sub (hp 2 24 t)).add (hp 4 640 t)).sub
      (hp 6 21504 t)).add (hp 8 884736 t) |>.sub (hp 10 43253760 t))) (by simp [gapJ_zero])
    (fun t _ => by
      have h := (exp_neg_taylor (v := t ^ 2 / 8) (by positivity)).1
      push_cast
      linarith) hw
  linarith

/-- The first terms of the power series of the inverse function of `J`. -/
private noncomputable def gapP (x : ℝ) : ℝ := x + x ^ 3 / 24 + 7 * x ^ 5 / 1920 + 127 * x ^ 7 / 322560

private theorem gapJ_gapP_le {x : ℝ} (hx : 0 ≤ x) : gapJ (gapP x) ≤ x := by
  have hdP (t : ℝ) : HasDerivAt gapP (1 + t ^ 2 / 8 + 7 * t ^ 4 / 384 + 127 * t ^ 6 / 46080) t := by
    have hp (n : ℕ) (c : ℝ) : HasDerivAt (fun t : ℝ => c * t ^ (n + 1)) (c * ((n + 1 : ℕ) * t ^ n)) t := by
      simpa using (hasDerivAt_pow (n + 1) t).const_mul c
    have h := (((hasDerivAt_id t).add (hp 2 (1 / 24))).add (hp 4 (7 / 1920))).add (hp 6 (127 / 322560))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [gapP, Pi.add_apply, id]
      ring
    · push_cast
      ring
  have h := nonneg_of_deriv (f := fun x => x - gapJ (gapP x))
    (fun t => (hasDerivAt_id t).sub ((hasDerivAt_gapJ (gapP t)).comp t (hdP t)))
    (by simp [gapP, gapJ_zero]) (fun t ht => by
      -- `P' ≤ 1 + v + v² / 2 + v³ / 6 ≤ exp v` with `v = P² / 8`
      have hv : 0 ≤ gapP t ^ 2 / 8 := by positivity
      have h1 : 1 + gapP t ^ 2 / 8 + (gapP t ^ 2 / 8) ^ 2 / 2 + (gapP t ^ 2 / 8) ^ 3 / 6 ≤
          Real.exp (gapP t ^ 2 / 8) := by
        have := Real.sum_le_exp_of_nonneg hv 4
        simpa [Finset.sum_range_succ, Nat.factorial] using this
      have hP : t + t ^ 3 / 24 + 7 * t ^ 5 / 1920 ≤ gapP t := by
        rw [gapP]; linarith [show 0 ≤ 127 * t ^ 7 / 322560 by positivity]
      have hP2 : t ^ 2 + t ^ 4 / 12 + 13 * t ^ 6 / 1440 ≤ gapP t ^ 2 := by
        have h2 := pow_le_pow_left₀ (by positivity) hP 2
        have h3 : (t + t ^ 3 / 24 + 7 * t ^ 5 / 1920) ^ 2 = t ^ 2 + t ^ 4 / 12 + 13 * t ^ 6 / 1440
          + (7 * t ^ 8 / 23040 + 49 * t ^ 10 / 3686400) := by ring
        have h4 : 0 ≤ 7 * t ^ 8 / 23040 + 49 * t ^ 10 / 3686400 := by positivity
        linarith
      have h5 : 1 + t ^ 2 / 8 + 7 * t ^ 4 / 384 + 127 * t ^ 6 / 46080 ≤ Real.exp (gapP t ^ 2 / 8) := by
        refine le_trans ?_ h1
        have h6 : t ^ 2 / 8 + t ^ 4 / 96 + 13 * t ^ 6 / 11520 ≤ gapP t ^ 2 / 8 := by linarith
        have h7 := pow_le_pow_left₀ (by positivity) h6 2
        have h8 := pow_le_pow_left₀ (by positivity) h6 3
        have h9 : 0 ≤ (t ^ 2 / 8 + t ^ 4 / 96 + 13 * t ^ 6 / 11520) ^ 2 / 2
            + (t ^ 2 / 8 + t ^ 4 / 96 + 13 * t ^ 6 / 11520) ^ 3 / 6
            - (t ^ 4 / 128 + t ^ 6 / 768 + t ^ 6 / 3072) := by
          have : (t ^ 2 / 8 + t ^ 4 / 96 + 13 * t ^ 6 / 11520) ^ 2 / 2
            + (t ^ 2 / 8 + t ^ 4 / 96 + 13 * t ^ 6 / 11520) ^ 3 / 6
            - (t ^ 4 / 128 + t ^ 6 / 768 + t ^ 6 / 3072) =
            (t ^ 4 / 96 + 13 * t ^ 6 / 11520) ^ 2 / 2 + t ^ 2 / 8 * (13 * t ^ 6 / 11520)
            + (3 * (t ^ 2 / 8) ^ 2 * (t ^ 4 / 96 + 13 * t ^ 6 / 11520)
              + 3 * (t ^ 2 / 8) * (t ^ 4 / 96 + 13 * t ^ 6 / 11520) ^ 2
              + (t ^ 4 / 96 + 13 * t ^ 6 / 11520) ^ 3) / 6 := by ring
          rw [this]
          positivity
        linarith
      rw [Real.exp_neg, sub_nonneg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      exact h5) hx
  linarith

/-- The polynomial certificate. All coefficients after the first one are negative. -/
private theorem gap_poly {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 3 / 10) : (159 : ℝ) / 100000 ≤
    1 / 480
      - 5321 / 3440640 * z ^ 1
      - 14499 / 252313600 * z ^ 2
      - 310193 / 440401920 * z ^ 3
      - 76665277 / 308281344000 * z ^ 4
      - 1109399597 / 14797504512000 * z ^ 5
      - 586342843 / 33822867456000 * z ^ 6
      - 498398089019 / 149158845480960000 * z ^ 7
      - 606459113903 / 1060685123420160000 * z ^ 8
      - 2049288285249 / 23570780520448000000 * z ^ 9
      - 4071249887567 / 339419239494451200000 * z ^ 10
      - 173526436082021 / 114044864470135603200000 * z ^ 11
      - 487202229806731 / 2737076747283254476800000 * z ^ 12
      - 186607965514723 / 9634510150437055758336000 * z ^ 13
      - 181084692330314021 / 91965778708717350420480000000 * z ^ 14
      - 275680216101765941 / 1471452459339477606727680000000 * z ^ 15
      - 394410672822960601 / 23543239349431641707642880000000 * z ^ 16
      - 5310007777882746319 / 3766918295909062673222860800000000 * z ^ 17
      - 17670287019604136353 / 158210568428180632275360153600000000 * z ^ 18
      - 1267822455209136112387 / 151882145691053406984345747456000000000 * z ^ 19
      - 51051262024413158219 / 86789797537744803991054712832000000000 * z ^ 20
      - 55816530187966791274417 / 1428907226661430452908724792066048000000000 * z ^ 21
      - 199629044084761591108177 / 81651841523510311594784273832345600000000000 * z ^ 22
      - 1492044689470240433083 / 10368487812509245916798003026329600000000000 * z ^ 23
      - 93269035191710500258337 / 11731203353581889665862883424075776000000000000 * z ^ 24
      - 1204494365642450059135831 / 2926402000202609567557068374151266304000000000000 * z ^ 25
      - 279071138450949691104563 / 14046729600972525924273928195926078259200000000000 * z ^ 26
      - 100071822613687674743297 / 112373836807780207394191425567408626073600000000000 * z ^ 27
      - 3133122121305681779715223 / 84954620626681836790008717728960921311641600000000000 * z ^ 28
      - 58539803301673023472427 / 41952899074904610760498132211832553734144000000000000 * z ^ 29
      - 1503736349470220086003 / 31464674306178458070373599158874415300608000000000000 * z ^ 30
      - 3530515191064663410697 / 2416486986714505579804692415401555095086694400000000000 * z ^ 31
      - 20842686316783235989261 / 541293085024049249876251101049948341299419545600000000000 * z ^ 32
      - 11027070342465857489021 / 12991034040577181997030026425198760191186069094400000000000 * z ^ 33
      - 1091533853073393531649 / 74234480231869611411600151001135772521063251968000000000000 * z ^ 34
      - 138624799340320978519423 / 960297236279465293220459553350692353332474227458048000000000000 * z ^ 35 := by
  have hk (k : ℕ) : z ^ k ≤ (3 / 10) ^ k := pow_le_pow_left₀ h0 h1 k
  have p1 := hk 1
  have p2 := hk 2
  have p3 := hk 3
  have p4 := hk 4
  have p5 := hk 5
  have p6 := hk 6
  have p7 := hk 7
  have p8 := hk 8
  have p9 := hk 9
  have p10 := hk 10
  have p11 := hk 11
  have p12 := hk 12
  have p13 := hk 13
  have p14 := hk 14
  have p15 := hk 15
  have p16 := hk 16
  have p17 := hk 17
  have p18 := hk 18
  have p19 := hk 19
  have p20 := hk 20
  have p21 := hk 21
  have p22 := hk 22
  have p23 := hk 23
  have p24 := hk 24
  have p25 := hk 25
  have p26 := hk 26
  have p27 := hk 27
  have p28 := hk 28
  have p29 := hk 29
  have p30 := hk 30
  have p31 := hk 31
  have p32 := hk 32
  have p33 := hk 33
  have p34 := hk 34
  have p35 := hk 35
  norm_num at *
  linarith

private theorem gapJ_three_gapP {x : ℝ} (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ 3 / 10) :
    x * (1 + 2 * Real.exp (-(x ^ 2 / 2))) + 159 / 100000 * x ^ 7 ≤ gapJ (3 * gapP x) := by
  have hP : 0 ≤ 3 * gapP x := by rw [gapP]; positivity
  refine le_trans ?_ (gapJ_ge hP)
  have h1 := mul_le_mul_of_nonneg_left (exp_neg_taylor (v := x ^ 2 / 2) (by positivity)).2
    (show 0 ≤ 2 * x by linarith)
  have h2 := mul_le_mul_of_nonneg_left (gap_poly (sq_nonneg x) hx2) (show 0 ≤ x ^ 7 by positivity)
  have e : 3 * gapP x - (3 * gapP x) ^ 3 / 24 + (3 * gapP x) ^ 5 / 640 - (3 * gapP x) ^ 7 / 21504
      + (3 * gapP x) ^ 9 / 884736 - (3 * gapP x) ^ 11 / 43253760
      - (x + 2 * x * (1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6 + (x ^ 2 / 2) ^ 4 / 24)) =
      x ^ 7 * (1 / 480
      - 5321 / 3440640 * (x ^ 2) ^ 1
      - 14499 / 252313600 * (x ^ 2) ^ 2
      - 310193 / 440401920 * (x ^ 2) ^ 3
      - 76665277 / 308281344000 * (x ^ 2) ^ 4
      - 1109399597 / 14797504512000 * (x ^ 2) ^ 5
      - 586342843 / 33822867456000 * (x ^ 2) ^ 6
      - 498398089019 / 149158845480960000 * (x ^ 2) ^ 7
      - 606459113903 / 1060685123420160000 * (x ^ 2) ^ 8
      - 2049288285249 / 23570780520448000000 * (x ^ 2) ^ 9
      - 4071249887567 / 339419239494451200000 * (x ^ 2) ^ 10
      - 173526436082021 / 114044864470135603200000 * (x ^ 2) ^ 11
      - 487202229806731 / 2737076747283254476800000 * (x ^ 2) ^ 12
      - 186607965514723 / 9634510150437055758336000 * (x ^ 2) ^ 13
      - 181084692330314021 / 91965778708717350420480000000 * (x ^ 2) ^ 14
      - 275680216101765941 / 1471452459339477606727680000000 * (x ^ 2) ^ 15
      - 394410672822960601 / 23543239349431641707642880000000 * (x ^ 2) ^ 16
      - 5310007777882746319 / 3766918295909062673222860800000000 * (x ^ 2) ^ 17
      - 17670287019604136353 / 158210568428180632275360153600000000 * (x ^ 2) ^ 18
      - 1267822455209136112387 / 151882145691053406984345747456000000000 * (x ^ 2) ^ 19
      - 51051262024413158219 / 86789797537744803991054712832000000000 * (x ^ 2) ^ 20
      - 55816530187966791274417 / 1428907226661430452908724792066048000000000 * (x ^ 2) ^ 21
      - 199629044084761591108177 / 81651841523510311594784273832345600000000000 * (x ^ 2) ^ 22
      - 1492044689470240433083 / 10368487812509245916798003026329600000000000 * (x ^ 2) ^ 23
      - 93269035191710500258337 / 11731203353581889665862883424075776000000000000 * (x ^ 2) ^ 24
      - 1204494365642450059135831 / 2926402000202609567557068374151266304000000000000 * (x ^ 2) ^ 25
      - 279071138450949691104563 / 14046729600972525924273928195926078259200000000000 * (x ^ 2) ^ 26
      - 100071822613687674743297 / 112373836807780207394191425567408626073600000000000 * (x ^ 2) ^ 27
      - 3133122121305681779715223 / 84954620626681836790008717728960921311641600000000000 * (x ^ 2) ^ 28
      - 58539803301673023472427 / 41952899074904610760498132211832553734144000000000000 * (x ^ 2) ^ 29
      - 1503736349470220086003 / 31464674306178458070373599158874415300608000000000000 * (x ^ 2) ^ 30
      - 3530515191064663410697 / 2416486986714505579804692415401555095086694400000000000 * (x ^ 2) ^ 31
      - 20842686316783235989261 / 541293085024049249876251101049948341299419545600000000000 * (x ^ 2) ^ 32
      - 11027070342465857489021 / 12991034040577181997030026425198760191186069094400000000000 * (x ^ 2) ^ 33
      - 1091533853073393531649 / 74234480231869611411600151001135772521063251968000000000000 * (x ^ 2) ^ 34
      - 138624799340320978519423 / 960297236279465293220459553350692353332474227458048000000000000 * (x ^ 2) ^ 35) := by
    rw [gapP]
    ring
  linarith

private theorem dgMass_zero_le {b : ℝ} (hb : 0 < b) : √(2 * Real.pi) * dgMass b 0 ≤ b := by
  have hN := dgNorm_pos hb
  have h1 : √(2 * Real.pi) / b ≤ dgNorm b := by
    rw [← gridSum_zero, gridSum_eq hb]
    refine le_mul_of_one_le_right (by positivity) ?_
    have := (summable_cos hb 0).le_tsum 0 fun m _ => by
      rw [mul_zero, Real.cos_zero, mul_one]; exact (Real.exp_pos _).le
    simpa using this
  have hw : dgWeight b 0 = 1 := by simp [dgWeight]
  rw [dgMass, hw, mul_one_div, div_le_iff₀ hN]
  rwa [div_le_iff₀' hb] at h1

/-- **The scalar gap**: for `h² ≤ 3/10` the central cell of the discrete Gaussian law with the scale `1 / h` is longer than the next
cell by more than `h ^ 7 / 2000`. -/
theorem dgStep_gap {h : ℝ} (h0 : 0 < h) (h1 : h ^ 2 ≤ 3 / 10) :
    h ^ 7 / 2000 < dgStep h 0 - dgStep h 1 := by
  have hπ := Real.pi_pos
  have hs : 0 < √(2 * Real.pi) := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = √(2 * Real.pi) * dgMass h 0 := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact mul_pos hs (dgMass_pos h0 0)
  have hxh : x ≤ h := by rw [hx]; exact dgMass_zero_le h0
  have hx2 : x ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hx0.le hxh 2
  -- the two levels in terms of `J`
  have j0 : gapJ (2 * dgLevel h 0) = x := by
    rw [gapJ, mul_div_cancel_left₀ _ two_ne_zero, Phi_dgLevel h0, dgCDF_zero h0, hx]
    ring
  have j1 : gapJ (2 * dgLevel h 1) ≤ x * (1 + 2 * Real.exp (-(x ^ 2 / 2))) := by
    have e1 : dgCDF h 1 = (1 + dgMass h 0) / 2 + dgMass h 0 * Real.exp (-(h ^ 2 / 2)) := by
      have e2 := dgCDF_sub h0 1
      have e3 := dgMass_mul_exp h0 0 1
      rw [show (1 : ℤ) - 1 = 0 by norm_num, dgCDF_zero h0] at e2
      rw [zero_add] at e3
      have e4 : -(h ^ 2) * (2 * ((0 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) ^ 2) / 2 = -(h ^ 2 / 2) := by
        push_cast; ring
      rw [e4] at e3
      linarith
    have e5 : gapJ (2 * dgLevel h 1) = x * (1 + 2 * Real.exp (-(h ^ 2 / 2))) := by
      rw [gapJ, mul_div_cancel_left₀ _ two_ne_zero, Phi_dgLevel h0, e1, hx]
      ring
    rw [e5]
    have : Real.exp (-(h ^ 2 / 2)) ≤ Real.exp (-(x ^ 2 / 2)) := Real.exp_le_exp.2 (by linarith)
    gcongr
  -- the lower bound for the central level
  have hP : gapP x ≤ 2 * dgLevel h 0 := gapJ_strictMono.le_iff_le.1 (by rw [j0]; exact gapJ_gapP_le hx0.le)
  have h3 := gapJ_three_gapP hx0.le (hx2.trans h1)
  have h4 := gapJ_strictMono.monotone (show 3 * gapP x ≤ 3 * (2 * dgLevel h 0) by linarith)
  have hx7 : 0 < x ^ 7 := by positivity
  have h5 : 2 * dgLevel h 1 ≤ 3 * (2 * dgLevel h 0) := gapJ_strictMono.le_iff_le.1 (by linarith)
  have h6 := gapJ_sub_le h5
  -- `x` is near `h`
  have h7 : h * (79 / 80) ≤ x := by
    have h8 := dgMass_zero_gt h0
    have h9 : gapJ h < x := by
      rw [gapJ, hx]
      refine mul_lt_mul_of_pos_left ?_ hs
      rw [Phi_neg] at h8
      linarith
    have h10 := gapJ_ge h0.le
    have a1 : h ^ 3 ≤ h * (3 / 10) := by
      have := mul_le_mul_of_nonneg_left h1 h0.le
      linarith [show h * h ^ 2 = h ^ 3 by ring]
    have a2 : h ^ 7 ≤ h ^ 5 * (3 / 10) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ h ^ 5 by positivity)
      linarith [show h ^ 5 * h ^ 2 = h ^ 7 by ring]
    have a3 : h ^ 11 ≤ h ^ 9 * (3 / 10) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ h ^ 9 by positivity)
      linarith [show h ^ 9 * h ^ 2 = h ^ 11 by ring]
    have a4 : 0 < h ^ 5 := by positivity
    have a5 : 0 < h ^ 9 := by positivity
    linarith
  have h8 := pow_le_pow_left₀ (by positivity) h7 7
  rw [mul_pow] at h8
  have h9 : 0 < h ^ 7 := by positivity
  have e0 : dgStep h 0 = 2 * dgLevel h 0 := by
    rw [dgStep_zero h0, dgMuStar, dgLevel, dgCDF_zero h0]
  have e1 : dgStep h 1 = dgLevel h 1 - dgLevel h 0 := by rw [dgStep, sub_self]
  rw [e0, e1]
  norm_num at h8
  linarith

/-! ### The central cell of the sum is the longest cell for `σ ≥ √(1 + log n)` -/

/-- The sharp bound for the ratio of the grid sums, from Poisson summation. -/
private theorem sharp_grid {a u : ℝ} (ha : 0 < a) (hu : u = Real.exp (-(Real.pi ^ 2 / a ^ 2))) (hu1 : u ≤ 1 / 15)
    (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    dgNorm (stepScale a n) ≤ Real.exp (5 * u) * gridSum (stepScale a n) x := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := stepScale_bounds ha hn
  set b := stepScale a n
  have hb : 0 < b := ha.trans_le h1
  have hu0 : 0 < u := hu ▸ Real.exp_pos _
  have hu1' : u < 1 := by linarith
  have s0 := summable_cos hb 0
  simp only [mul_zero, Real.cos_zero, mul_one] at s0
  set c : ℤ → ℝ := fun m => Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * m ^ 2) with hc
  -- the coefficients are below a two-sided geometric series
  have hgeo : HasSum (fun m : ℤ => u ^ m.natAbs) ((1 - u)⁻¹ + u * (1 - u)⁻¹) := by
    have g := hasSum_geometric_of_lt_one hu0.le hu1'
    refine HasSum.of_nat_of_neg_add_one (by simpa using g) ?_
    refine (g.mul_left u).congr_fun fun k => ?_
    rw [show (-((k : ℤ) + 1)).natAbs = k + 1 by omega, pow_succ']
  have hle (m : ℤ) : c m ≤ u ^ m.natAbs := by
    rw [hc, hu, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have k1 : ((m.natAbs : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg m <;>
      · simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_sq]
        exact_mod_cast Nat.le_self_pow two_ne_zero i
    have k2 : Real.pi ^ 2 / a ^ 2 ≤ 2 * Real.pi ^ 2 / b ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg Real.pi)]
    have k3 := mul_le_mul k2 k1 (Nat.cast_nonneg _) (by positivity)
    linarith
  have hθ : ∑' m, c m ≤ (1 + u) / (1 - u) := by
    refine (hasSum_le hle s0.hasSum hgeo).trans_eq ?_
    field_simp
  -- the cosine series is at least `2 - θ`
  have hcos : 2 - ∑' m, c m ≤ ∑' m : ℤ, c m * Real.cos (2 * Real.pi * m * x) := by
    have k := ((summable_cos hb x).add s0).le_tsum 0 fun m _ => by
      have k1 := Real.neg_one_le_cos (2 * Real.pi * m * x)
      have k2 : 0 < c m := Real.exp_pos _
      have k3 := mul_le_mul_of_nonneg_left k1 k2.le
      change 0 ≤ c m * Real.cos (2 * Real.pi * m * x) + c m
      linarith
    rw [(summable_cos hb x).tsum_add s0] at k
    have k0 : Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * ((0 : ℤ) : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * x) + Real.exp (-(2 * Real.pi ^ 2 / b ^ 2) * ((0 : ℤ) : ℝ) ^ 2) = 2 := by
      simp; norm_num
    rw [k0] at k
    linarith
  have hfin : ∑' m, c m ≤ Real.exp (5 * u) * (2 - ∑' m, c m) := by
    have k1 : 1 + 5 * u ≤ Real.exp (5 * u) := by linarith [Real.add_one_le_exp (5 * u)]
    have k2 : (1 - 3 * u) / (1 - u) ≤ 2 - ∑' m, c m := by
      have : (1 - 3 * u) / (1 - u) = 2 - (1 + u) / (1 - u) := by
        have : 1 - u ≠ 0 := by linarith
        field_simp
        ring
      rw [this]
      linarith
    have k3 : (1 + u) / (1 - u) ≤ (1 + 5 * u) * ((1 - 3 * u) / (1 - u)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
    have k4 : 0 ≤ (1 - 3 * u) / (1 - u) := div_nonneg (by linarith) (by linarith)
    exact hθ.trans (k3.trans (mul_le_mul k1 k2 k4 (Real.exp_pos _).le))
  have e0 : dgNorm b = √(2 * Real.pi) / b * ∑' m, c m := by
    rw [← gridSum_zero, gridSum_eq hb]
    simp only [mul_zero, Real.cos_zero, mul_one, hc]
  rw [e0, gridSum_eq hb]
  have hC : 0 ≤ √(2 * Real.pi) / b := by positivity
  calc _ ≤ √(2 * Real.pi) / b * (Real.exp (5 * u) * ∑' m : ℤ, c m * Real.cos (2 * Real.pi * m * x)) :=
        mul_le_mul_of_nonneg_left (hfin.trans (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le)) hC
    _ = _ := by ring

/-- The comparison of the modulation with the scalar gap. -/
private theorem modulation_lt_gap {σ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hσ : √(1 + Real.log n) ≤ σ) :
    (σ⁻¹ / √n) ^ 2 ≤ 3 / 10 ∧ Real.exp (-(Real.pi ^ 2 / σ⁻¹ ^ 2)) ≤ 1 / 15 ∧
      5 * (n - 1) * Real.exp (-(Real.pi ^ 2 / σ⁻¹ ^ 2)) / phi 0 < (σ⁻¹ / √n) ^ 7 / 2000 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 : 0.693 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos hn'
  have hs1 : 1 + Real.log n ≤ σ ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 1 + Real.log n by linarith)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hσ 2
  have hσ0 : 0 < σ := (Real.sqrt_pos.2 (by linarith)).trans_le hσ
  obtain ⟨s, hs⟩ : ∃ s, s = σ ^ 2 := ⟨_, rfl⟩
  rw [← hs] at hs1
  have hs2 : 1.693 < s := by linarith
  have hπ2 : 9.8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
  have eu : Real.pi ^ 2 / σ⁻¹ ^ 2 = Real.pi ^ 2 * s := by rw [hs]; field_simp
  rw [eu]
  have hbig : (26000 : ℝ) < Real.exp 11 := by
    have h1 : (2.7 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 11
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1 ⊢
    linarith
  have hh2 : (σ⁻¹ / √n) ^ 2 = 1 / (n * s) := by
    rw [div_pow, Real.sq_sqrt hn0.le, hs]
    field_simp
  have hh0 : 0 < σ⁻¹ / √n := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hh2, div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : Real.exp (-(Real.pi ^ 2 * s)) ≤ Real.exp (-11) := Real.exp_le_exp.2 (by nlinarith)
    refine h1.trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · -- `h ≥ exp (-(s - 1))`
    have hns : (n : ℝ) ≤ Real.exp (s - 1) := by
      rw [← Real.exp_log hn0]
      exact Real.exp_le_exp.2 (by linarith)
    have hss : s ≤ Real.exp (s - 1) := by linarith [Real.add_one_le_exp (s - 1)]
    have hh : Real.exp (-(s - 1)) ≤ σ⁻¹ / √n := by
      refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le hh0.le two_ne_zero).1 ?_
      rw [hh2, le_div_iff₀ (by positivity)]
      calc Real.exp (-(s - 1)) ^ 2 * (n * s) ≤ Real.exp (-(s - 1)) ^ 2 * (Real.exp (s - 1) * Real.exp (s - 1)) := by
            gcongr
        _ = 1 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
            congr 1
            push_cast
            ring
    have hh7 := pow_le_pow_left₀ (Real.exp_pos _).le hh 7
    have hφ : 5 / phi 0 ≤ 13 := by
      rw [phi_eq, div_le_iff₀ (by positivity)]
      have h1 : √(2 * Real.pi) ≤ 2.6 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Real.pi_lt_d2]⟩
      have h2 : (2.6 : ℝ)⁻¹ ≤ (√(2 * Real.pi))⁻¹ := inv_anti₀ (by positivity) h1
      norm_num at h2 ⊢
      linarith
    set u := Real.exp (-(Real.pi ^ 2 * s)) with hu
    have hu0 : 0 < u := Real.exp_pos _
    have h3 : 5 * ((n : ℝ) - 1) * u / phi 0 ≤ 13 * (Real.exp (s - 1) * u) := by
      calc _ = 5 / phi 0 * (((n : ℝ) - 1) * u) := by ring
        _ ≤ 13 * (Real.exp (s - 1) * u) := by
          refine mul_le_mul hφ (mul_le_mul_of_nonneg_right (by linarith) hu0.le)
            (mul_nonneg (by linarith) hu0.le) (by norm_num)
    have h4 : Real.exp (s - 1) * u * Real.exp 11 ≤ Real.exp (-(s - 1)) ^ 7 := by
      rw [hu, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith
    have h5 : 0 < Real.exp (s - 1) * u := by positivity
    have h6 : Real.exp (s - 1) * u * 26000 < Real.exp (s - 1) * u * Real.exp 11 :=
      mul_lt_mul_of_pos_left hbig h5
    linarith

/-- **Each noncentral cell of the sum is strictly shorter than the central cell**, for `σ ≥ √(1 + log n)`. -/
theorem latStep_dgSum_lt {σ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hσ : √(1 + Real.log n) ≤ σ) {j : ℤ} (hj : j ≠ 0) :
    latStep (dgSumMass σ⁻¹ n) j < latMuStar (dgSumMass σ⁻¹ n) := by
  have hn1 : 1 ≤ n := by omega
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hσ0 : 0 < σ := (Real.sqrt_pos.2 (by linarith)).trans_le hσ
  have ha : 0 < σ⁻¹ := inv_pos.2 hσ0
  have hb : 0 < σ⁻¹ / √n := div_pos ha (Real.sqrt_pos.2 (by exact_mod_cast hn1))
  have hp := isSymmLatticeLaw_dgSumMass ha hn1
  have hq := isSymm_dgMass hb
  obtain ⟨m1, m2, m3⟩ := modulation_lt_gap hn hσ
  obtain ⟨r1, r2⟩ := dgSumMass_ratio_bound ha (Real.exp_pos _) (sharp_grid ha rfl m2) hn1
  set u := Real.exp (-(Real.pi ^ 2 / σ⁻¹ ^ 2)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hK : 1 ≤ Real.exp (5 * u) ^ (n - 1) := one_le_pow₀ (Real.one_le_exp (by positivity))
  have hlogK : Real.log (Real.exp (5 * u) ^ (n - 1)) = 5 * (n - 1) * u := by
    rw [Real.log_pow, Real.log_exp, Nat.cast_sub hn1, Nat.cast_one]
    ring
  have hlt := dgMuStar_lt_latMuStar_dgSum ha hn
  have hgap := dgStep_gap hb m1
  rw [dgStep_zero hb] at hgap
  have hanti (i : ℕ) : dgStep (σ⁻¹ / √n) (i + 1) ≤ dgStep (σ⁻¹ / √n) 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      exact (dgStep_succ_lt hb (by positivity)).le.trans ih
  have key (i : ℕ) : latStep (dgSumMass σ⁻¹ n) (i + 1) < latMuStar (dgSumMass σ⁻¹ n) := by
    have h1 := latStep_le_add hp hq hK r1 r2 (show (1 : ℤ) ≤ i + 1 by omega)
    rw [hlogK] at h1
    have h2 : latStep (dgMass (σ⁻¹ / √n)) (i + 1) ≤ dgStep (σ⁻¹ / √n) 1 := hanti i
    linarith
  obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by simpa using hj)
    exact_mod_cast key m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by simpa using hj)
    rw [latStep_neg hp]
    exact_mod_cast key m

/-- **The exact Gaussian-DP parameter of the sum for `σ ≥ √(1 + log n)`.** Let `S` be the sum of `n ≥ 2` independent discrete
Gaussian numbers with the scale `σ`. The pair `(S, S + 1)` satisfies `μ`-Gaussian differential privacy in both directions if and
only if `μ ≥ 2 Φ⁻¹ ((1 + P[S = 0]) / 2)`. -/
theorem symIndist_gdp_dgSum_one_iff {σ μ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hσ : √(1 + Real.log n) ≤ σ) :
    SymIndist (Curve.gdp μ) (latMeasure (dgSumMass σ⁻¹ n)) (latShift (dgSumMass σ⁻¹ n) 1) ↔
      2 * probit ((1 + dgSumMass σ⁻¹ n 0) / 2) ≤ μ := by
  have hn1 : 1 ≤ n := by omega
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have ha : 0 < σ⁻¹ := inv_pos.2 ((Real.sqrt_pos.2 (by linarith)).trans_le hσ)
  have hp := isSymmLatticeLaw_dgSumMass ha hn1
  rw [symIndist_gdp_dgSum_iff ha hn1]
  change _ ↔ latMuStar (dgSumMass σ⁻¹ n) ≤ μ
  refine ⟨fun h => latStep_zero hp ▸ h 0, fun h j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · rwa [latStep_zero hp]
  · exact (latStep_dgSum_lt hn hσ hj).le.trans h

/-- The same as a least element: the exact parameter is attained, by the threshold at the centre. -/
theorem isLeast_gdp_dgSum_one {σ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hσ : √(1 + Real.log n) ≤ σ) :
    IsLeast {μ : ℝ | SymIndist (Curve.gdp μ) (latMeasure (dgSumMass σ⁻¹ n)) (latShift (dgSumMass σ⁻¹ n) 1)}
      (2 * probit ((1 + dgSumMass σ⁻¹ n 0) / 2)) :=
  ⟨(symIndist_gdp_dgSum_one_iff hn hσ).2 le_rfl, fun _ hμ => (symIndist_gdp_dgSum_one_iff hn hσ).1 hμ⟩

/-- The exact parameter, written for the sum of `n` independent numbers with the law `dgMeasure σ⁻¹` and for the same sum plus `1`. -/
theorem symIndist_gdp_sum_pi_iff {σ μ : ℝ} {n : ℕ} (hn : 2 ≤ n) (hσ : √(1 + Real.log n) ≤ σ) :
    SymIndist (Curve.gdp μ) ((Measure.pi fun _ : Fin n => dgMeasure σ⁻¹).map fun x => ∑ i, x i)
        ((Measure.pi fun _ : Fin n => dgMeasure σ⁻¹).map fun x => ∑ i, x i + 1) ↔
      2 * probit ((1 + dgSumMass σ⁻¹ n 0) / 2) ≤ μ := by
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have ha : 0 < σ⁻¹ := inv_pos.2 ((Real.sqrt_pos.2 (by linarith)).trans_le hσ)
  have h : (Measure.pi fun _ : Fin n => dgMeasure σ⁻¹).map (fun x => ∑ i, x i + 1) = latShift (dgSumMass σ⁻¹ n) 1 := by
    rw [latShift, ← map_sum_pi_dgMeasure ha, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h, map_sum_pi_dgMeasure ha]
  exact symIndist_gdp_dgSum_one_iff hn hσ

end DPLean
