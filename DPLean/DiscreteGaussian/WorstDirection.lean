import DPLean.DiscreteGaussian.Vector
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# The worst direction for the discrete Gaussian mechanism with an `ℓ₂` sensitivity

**The setting.** A query returns a vector of `d` integers. The mechanism adds an independent discrete Gaussian number with the
parameter `σ` to each coordinate (`a = h = 1 / σ` in the library). Two neighbouring inputs change the query by an integer vector
`D` with `‖D‖₂ ≤ Δ`, where `Δ ≥ 1` is an integer. The question is: which `D` is the worst, and what is the exact worst parameter of
Gaussian differential privacy (GDP)? Let `μ(n) = dgMuShift (1 / σ) n` be the exact parameter of one coordinate with the shift `n`
(`DPLean.DiscreteGaussian.Shift`), and `μ* = μ(1)`.

**The results.** If `σ` is large enough, the worst direction is one coordinate that changes by `Δ`, and the exact worst value is
`μ(Δ)`.

* `dgWorst_symIndist`: for `σ ≥ Δ √(1 + (log Δ) / 9)`, each shift `D` with `‖D‖₂ ≤ Δ` is `μ(Δ)`-GDP in both directions, in each
  dimension.
* `dgWorst_isLeast`: in this range, `μ(Δ)` is the smallest parameter that is valid for all these shifts.
* `dgWorst_exists_lt`: in this range, each shift in the ball that is not `± Δ` in one coordinate has a strictly smaller parameter.
* `dgWorst_isLeast_two`, `dgWorst_isLeast_three`: the exact worst value for `Δ = 2` and each `σ ≥ 1`, and for `Δ = 3` and each
  `σ ≥ 3 / 2`.
* `dgWorst_isLeast_of_two_mul`: the range `σ ≥ 2 Δ √(1 + log Δ)`, which is a part of the range above.

For `Δ = 1` the value `μ(1) = μ*` is exact for each `σ > 0` (`symIndist_gdp_dgVecShift_of_norm_le`,
`symIndist_gdp_dgVecShift_single_iff` in `DPLean.DiscreteGaussian.Vector`).

**The practical meaning.** Take integer-valued clipped gradients or counts with the `ℓ₂` sensitivity `Δ`, and enough noise. Then
the accountant can use the scalar value `μ(Δ)` in place of the bound `Δ μ*`. The value `μ(Δ)` is exact for the full sensitivity ball;
a given query attains it if it can produce a shift of `± Δ` in one coordinate. For `Δ ≥ 2` the value `μ(Δ)` is
strictly smaller than `Δ μ*` (`dgMuShift_lt_mul`). The gain is small in this range: by numbers, 0.08 % for `Δ = 2`, `σ = 1`,
and 0.007 % for `Δ = 3`, `σ = 1.5`. The main content is that the value is exact.

**The proof.** The composition bound `√(∑ μ(|D i|)²)` of `DPLean.DiscreteGaussian.Vector` is not sufficient: for `Δ²` coordinates
that change by `1` it is `Δ μ*`, and this is larger than `μ(Δ)`. The proof uses blocks of two coordinates.

1. Two coordinates (`dgWorst_symIndist_pair`). Let the shift be `c (A, B)` with coprime `A, B`, and `n = A² + B²`. In the
   coordinates `Y = A x + B y` and `t` (a unimodular change), the law is a scalar discrete Gaussian law of `Y` with the parameter
   `√n σ`, times a theta sum that depends on `Y`, times a law of `t` that is the same for both inputs. By Poisson summation in one
   dimension the theta sum is constant up to a factor near `1` (`abs_theta_sub_one_le`). Such a factor changes each normal level
   by a small amount only (`indist_gdp_of_le_smul_dgWorst`). So the block has nearly the parameter of the scalar pair with the
   noise `√n σ` and the shift `c n`.
2. Upper bound (`dgMuStar_le_add_cube`): `μ* ≤ h + h³ / 20` with `h = 1 / σ ≤ 1`. With `√n σ` in place of `σ` the cubic term of a
   block is at most half as large. So a block has a parameter of at most `‖(D i, D j)‖ h (1 + 0.028 h²)`.
3. Lower bound (`mul_add_cube_lt_dgMuShift`): `Δ h (1 + h² / 28) < μ(Δ)`. The proof compares each mass with the increase of
   `Φ(t) + (h² / 28) t φ(t)` on the interval of the length `h` around the integer.
4. The coordinates that change are put in blocks of two, by induction. If their number is odd, one block of three has two
   coordinates and the smallest coordinate alone. The composition theorem of Gaussian DP gives the parameter
   `‖D‖ h (1 + h² / 28)` for each `D` with two or more coordinates that change. This is smaller than `μ(Δ)`.

**Limits.** One release; independent coordinates with one `σ`; integer shifts; an integer `Δ`. The values of `σ` below the stated
ranges are not in this file. The statement is not true for all `σ`. For `Δ = 2` and `d ≥ 4`, the referee report
(`reviews/codex_scan6_decode_check.md`) has certificates that the worst direction changes between `σ = 0.27446220` (the vector with
four unit entries is worse than `2 e₁`) and `σ = 0.27446221` (the axis is worse); it leaves open whether there is only one change.
The report also gives the final worst direction for small noise in a sufficiently large dimension, and certificates for some
intermediate values of `σ`. A complete classification for intermediate `σ` is open. Also open here: a `Δ` that is not an integer, and the exact value for a general `D` with two
or more coordinates that change (the file gives upper bounds only). Sums of discrete Gaussian numbers, modular arithmetic and
sampling are not covered. The constants of the ranges are not optimal.

**Earlier work.** Canonne, Kamath and Steinke (arXiv 2004.00010, Theorem 15) give the exact privacy-loss variable for integer vector
shifts; the paper also uses Poisson summation for translated theta sums. Kairouz, Liu and Steinke (arXiv 2102.06387, Theorem 11 and
Corollary 12) compare sums of discrete Gaussian numbers with one discrete Gaussian number. arXiv 2606.29835 (Propositions 3.3 and
3.4) gives exact privacy profiles and testing curves of composed discrete Gaussian mechanisms. The reduction to the scalar product
`D · X` is known. In a search on 24 December 2026 we did not find a statement about the worst integer direction for an `ℓ₂`
sensitivity. That search did not check the works that cite these papers.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### The translated theta sum -/

/-- The translated theta sum `∑ₜ exp (-α (t + θ)² / 2)` over the integers. -/
noncomputable def dgWorstTheta (α θ : ℝ) : ℝ := ∑' t : ℤ, Real.exp (-α * (t + θ) ^ 2 / 2)

/-- Poisson summation: the normalized theta sum is near `1`, for each translation `θ`. -/
private theorem abs_theta_sub_one_le {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    |√(α / (2 * Real.pi)) * dgWorstTheta α θ - 1| ≤
      2 * Real.exp (-(2 * Real.pi ^ 2 / α)) / (1 - Real.exp (-(2 * Real.pi ^ 2 / α))) := by
  have hπ := Real.pi_pos
  set q := Real.exp (-(2 * Real.pi ^ 2 / α)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    have : 0 < 2 * Real.pi ^ 2 / α := by positivity
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * Real.pi / α := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  set f : ℤ → ℂ := fun n => Complex.exp (-Real.pi * (a : ℂ) * n ^ 2 + 2 * Real.pi * (-(Complex.I * θ)) * n) with hf
  have key : (∑' n : ℤ, f n) = ((√(α / (2 * Real.pi)) * dgWorstTheta α θ : ℝ) : ℂ) := by
    have h := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha0) (-(Complex.I * θ))
    rw [hf, h, dgWorstTheta, Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow ha0.le,
        ← Complex.ofReal_one, ← Complex.ofReal_div, ← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, ha, inv_div]
    · refine tsum_congr fun n => ?_
      rw [Complex.ofReal_exp]
      congr 1
      have h2 : (n : ℂ) + Complex.I * -(Complex.I * θ) = n + θ := by
        linear_combination (-(θ : ℂ)) * Complex.I_mul_I
      have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
      have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      rw [h2, ha]
      push_cast
      field_simp
  have hnorm (n : ℤ) : ‖f n‖ = q ^ (n.natAbs ^ 2) := by
    rw [hf, Complex.norm_exp, hq, ← Real.exp_nat_mul]
    congr 1
    have e : (-(Real.pi : ℂ) * a * n ^ 2 + 2 * Real.pi * (-(Complex.I * θ)) * n) =
        ((-Real.pi * a * n ^ 2 : ℝ) : ℂ) + ((-(2 * Real.pi * θ * n) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
      push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [this, ha]
    field_simp
  have hle (n : ℕ) : q ^ ((n + 1) ^ 2) ≤ q * q ^ n := by
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
  have hg : HasSum (fun n : ℕ => q * q ^ n) (q * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
  have b1 (n : ℕ) : ‖f (n + 1 : ℕ)‖ ≤ q * q ^ n := by
    rw [hnorm, Int.natAbs_natCast]; exact hle n
  have b2 (n : ℕ) : ‖f (-(n + 1 : ℕ))‖ ≤ q * q ^ n := by
    rw [hnorm, Int.natAbs_neg, Int.natAbs_natCast]; exact hle n
  have s1 : Summable fun n : ℕ => f (n + 1 : ℕ) := Summable.of_norm_bounded hg.summable b1
  have s2 : Summable fun n : ℕ => f (-(n + 1 : ℕ)) := Summable.of_norm_bounded hg.summable b2
  have s0 : Summable fun n : ℕ => f n := (summable_nat_add_iff 1).1 s1
  have hsplit : (∑' n : ℤ, f n) = 1 + ∑' n : ℕ, f (n + 1 : ℕ) + ∑' n : ℕ, f (-(n + 1 : ℕ)) := by
    have h := tsum_of_nat_of_neg_add_one (f := f) s0 (by simpa using s2)
    have h0 : f 0 = 1 := by simp [hf]
    rw [h, s0.tsum_eq_zero_add]
    simp only [Nat.cast_zero, h0, Nat.cast_add, Nat.cast_one]
  have hfin : ‖(((√(α / (2 * Real.pi)) * dgWorstTheta α θ - 1 : ℝ)) : ℂ)‖ ≤ 2 * q / (1 - q) := by
    rw [Complex.ofReal_sub, ← key, hsplit, Complex.ofReal_one,
      show ∀ x y : ℂ, 1 + x + y - 1 = x + y by intro x y; ring]
    refine (norm_add_le _ _).trans ?_
    have t1 := tsum_of_norm_bounded hg b1
    have t2 := tsum_of_norm_bounded hg b2
    calc _ ≤ q * (1 - q)⁻¹ + q * (1 - q)⁻¹ := add_le_add t1 t2
      _ = _ := by ring
  rwa [Complex.norm_real, Real.norm_eq_abs] at hfin

/-- For `θ = 0` the normalized theta sum is at least `1`. -/
private theorem theta_zero_ge {α : ℝ} (hα : 0 < α) : 1 ≤ √(α / (2 * Real.pi)) * dgWorstTheta α 0 := by
  have hπ := Real.pi_pos
  have ha0 : 0 < 2 * Real.pi / α := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq ha0
  have e : √(α / (2 * Real.pi)) * dgWorstTheta α 0 = ∑' n : ℤ, Real.exp (-Real.pi * (2 * Real.pi / α) * (n : ℝ) ^ 2) := by
    rw [h, dgWorstTheta, ← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
    congr 1
    refine tsum_congr fun n => ?_
    congr 1
    field_simp
    ring
  rw [e]
  have hs : Summable fun n : ℤ => Real.exp (-Real.pi * (2 * Real.pi / α) * (n : ℝ) ^ 2) := by
    have h2 := summable_dgWeight (a := √(2 * Real.pi * (2 * Real.pi / α))) (by positivity)
    refine h2.congr fun n => ?_
    rw [dgWeight, mul_pow, Real.sq_sqrt (by positivity)]
    congr 1
    ring
  refine le_trans ?_ (hs.le_tsum 0 fun n _ => (Real.exp_pos _).le)
  simp

/-- The sum of the weights is a theta sum. -/
theorem dgNorm_eq_dgWorstTheta (a : ℝ) : dgNorm a = dgWorstTheta (a ^ 2) 0 := by
  rw [dgNorm, dgWorstTheta]
  refine tsum_congr fun n => ?_
  rw [dgWeight]
  congr 1
  ring

/-! ### From a bound of the densities to a bound of the levels -/

private theorem Phi_zero : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

/-- The Mills bound `Φ(x) ≤ √(π/2) φ(x)` for `x ≤ 0`. -/
private theorem Phi_le_mul_phi {x : ℝ} (hx : x ≤ 0) : Phi x ≤ √(Real.pi / 2) * phi x := by
  have hπ := Real.pi_pos
  set C := √(Real.pi / 2) with hC
  have hC0 : 0 < C := by positivity
  have hd (t : ℝ) : HasDerivAt (fun t => C * phi t - Phi t) (phi t * (-t * C - 1)) t := by
    refine (((hasDerivAt_phi t).const_mul C).sub (hasDerivAt_Phi t)).congr_deriv ?_
    ring
  have hc : Continuous fun t => C * phi t - Phi t := (continuous_const.mul continuous_phi).sub continuous_Phi
  have h0 : C * phi 0 - Phi 0 = 0 := by
    rw [Phi_zero, phi_eq, hC]
    have : √(Real.pi / 2) * (√(2 * Real.pi))⁻¹ = 1 / 2 := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), show Real.pi / 2 * (2 * Real.pi)⁻¹ = (1 / 2) ^ 2 by
        field_simp, Real.sqrt_sq (by norm_num)]
    rw [← mul_assoc, this]
    norm_num
  suffices 0 ≤ C * phi x - Phi x by linarith
  by_cases h : -(1 / C) ≤ x
  · have anti : AntitoneOn (fun t => C * phi t - Phi t) (Icc (-(1 / C)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (phi_pos t).le ?_
      have := mul_lt_mul_of_pos_right ht.1 hC0
      rw [neg_mul, one_div, inv_mul_cancel₀ hC0.ne'] at this
      linarith
    have := anti ⟨h, hx⟩ ⟨by have : 0 < 1 / C := by positivity
                             linarith, le_rfl⟩ hx
    simp only [h0] at this
    exact this
  · have mono : MonotoneOn (fun t => C * phi t - Phi t) (Iic (-(1 / C))) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic _) hc.continuousOn
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Iic] at ht
      rw [(hd t).deriv]
      refine mul_nonneg (phi_pos t).le ?_
      have := mul_lt_mul_of_pos_right (mem_Iio.1 ht) hC0
      rw [neg_mul, one_div, inv_mul_cancel₀ hC0.ne'] at this
      linarith
    have hlow (y : ℝ) (hy : y ≤ x) : -Phi y ≤ C * phi x - Phi x := by
      have h1 := mono (mem_Iic.2 (hy.trans (not_le.1 h).le)) (mem_Iic.2 (not_le.1 h).le) hy
      have h2 := mul_pos hC0 (phi_pos y)
      simp only at h1
      linarith
    have hlim : Tendsto (fun y => -Phi y) atBot (𝓝 0) := by simpa using tendsto_Phi_atBot.neg
    exact le_of_tendsto hlim ((eventually_le_atBot x).mono hlow)

private theorem phi_le_phi {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) : phi y ≤ phi x := by
  rw [phi_eq, phi_eq]
  have := Real.exp_le_exp.2 (show -y ^ 2 / 2 ≤ -x ^ 2 / 2 by linarith)
  gcongr

private theorem mul_le_Phi_sub {x y m : ℝ} (hxy : x ≤ y) (hm : ∀ t ∈ Icc x y, m ≤ phi t) :
    m * (y - x) ≤ Phi y - Phi x :=
  (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv continuous_Phi.continuousOn
    (fun t _ => (hasDerivAt_Phi t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hasDerivAt_Phi t).deriv]; exact hm t (interior_subset ht))
    x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy

/-- If both tails at the levels `x` and `y` differ by a factor of at most `R`, the levels are close. -/
private theorem level_le {R x y : ℝ} (hR : 1 ≤ R) (h1 : Phi y ≤ R * Phi x) (h2 : Phi (-x) ≤ R * Phi (-y)) :
    y ≤ x + √(Real.pi / 2) * (R - 1) := by
  have hC0 : 0 < √(Real.pi / 2) := by have := Real.pi_pos; positivity
  have key : ∀ x y : ℝ, x ≤ y → x + y ≤ 0 → Phi y ≤ R * Phi x → y ≤ x + √(Real.pi / 2) * (R - 1) := by
    intro x y hxy hs h
    have m := mul_le_Phi_sub hxy (m := phi x) fun t ht => phi_le_phi (by nlinarith [ht.1, ht.2])
    have mi := Phi_le_mul_phi (x := x) (by linarith)
    have : phi x * (y - x) ≤ phi x * (√(Real.pi / 2) * (R - 1)) := by
      calc _ ≤ (R - 1) * Phi x := by linarith
        _ ≤ (R - 1) * (√(Real.pi / 2) * phi x) := mul_le_mul_of_nonneg_left mi (by linarith)
        _ = _ := by ring
    linarith [le_of_mul_le_mul_left this (phi_pos x)]
  by_cases hxy : x ≤ y
  · by_cases hs : x + y ≤ 0
    · exact key x y hxy hs h1
    · have := key (-y) (-x) (by linarith) (by linarith) h2
      linarith
  · have := mul_nonneg hC0.le (sub_nonneg.2 hR)
    linarith

/-- The same for two laws whose densities differ by a factor of at most `R`, and for each event. -/
private theorem level_le_measure {Ω : Type*} [MeasurableSpace Ω] {P P' : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {R : ℝ} (hR : 1 ≤ R) (h : P ≤ ENNReal.ofReal R • P') {S : Set Ω}
    (hS : MeasurableSet S) {x y : ℝ} (hy : P S = Curve.stdNormalCDF y) (hx : P' S = Curve.stdNormalCDF x)
    (h' : P' ≤ ENNReal.ofReal R • P) :
    y ≤ x + √(Real.pi / 2) * (R - 1) := by
  have hR0 : 0 ≤ R := by linarith
  have conv {u v : ℝ} (h : ENNReal.ofReal (Phi u) ≤ ENNReal.ofReal R * ENNReal.ofReal (Phi v)) :
      Phi u ≤ R * Phi v := by
    rw [← ENNReal.ofReal_mul hR0] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR0 (Phi_pos v).le)).1 h
  refine level_le hR (conv ?_) (conv ?_)
  · have := h S
    rwa [Measure.smul_apply, smul_eq_mul, hy, hx, ← ofReal_Phi, ← ofReal_Phi] at this
  · have := h' Sᶜ
    rwa [Measure.smul_apply, smul_eq_mul, prob_compl_eq_one_sub hS, prob_compl_eq_one_sub hS, hy, hx,
      ← Curve.stdNormalCDF_neg, ← Curve.stdNormalCDF_neg, ← ofReal_Phi, ← ofReal_Phi] at this

/-- **The transfer.** If the densities of `P, P'` and of `Q, Q'` differ by a factor of at most `R`, then a GDP bound for
`(P', Q')` gives a GDP bound for `(P, Q)`. The parameter increases by at most `2 √(π/2) (R - 1)`. -/
theorem indist_gdp_of_le_smul_dgWorst {Ω : Type*} [MeasurableSpace Ω] {P Q P' Q' : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] {R μ : ℝ} (hR : 1 ≤ R)
    (h1 : P ≤ ENNReal.ofReal R • P') (h2 : P' ≤ ENNReal.ofReal R • P)
    (h3 : Q ≤ ENNReal.ofReal R • Q') (h4 : Q' ≤ ENNReal.ofReal R • Q) (h : Indist (Curve.gdp μ) P' Q') :
    Indist (Curve.gdp (μ + 2 * (√(Real.pi / 2) * (R - 1)))) P Q := by
  intro S hS
  have zero {A B : Measure Ω} (hAB : A ≤ ENNReal.ofReal R • B) {T : Set Ω} (hB : B T = 0) : A T = 0 := by
    have := hAB T
    rw [Measure.smul_apply, hB, smul_zero] at this
    exact le_antisymm this bot_le
  have one {A B : Measure Ω} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
      (hAB : A ≤ ENNReal.ofReal R • B) (hB : B S = 1) : A S = 1 :=
    (prob_compl_eq_zero_iff hS).1 (zero hAB ((prob_compl_eq_zero_iff hS).2 hB))
  by_cases hP1 : P S = 1
  · rw [hP1, Curve.gdp_apply_one]; exact prob_le_one
  by_cases hQ0 : Q S = 0
  · rw [hQ0]; exact bot_le
  have hP'1 : P' S ≠ 1 := fun e => hP1 (one h1 e)
  have hQ'0 : Q' S ≠ 0 := fun e => hQ0 (zero h3 e)
  have hP'0 : P' S ≠ 0 := fun e => hQ'0 (by
    have := h hS
    rw [e, Curve.gdp_apply_zero] at this
    exact le_antisymm this bot_le)
  have hP0 : P S ≠ 0 := fun e => hP'0 (zero h2 e)
  obtain ⟨x', hx'⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 hP'0) (lt_of_le_of_ne prob_le_one hP'1)
  obtain ⟨x, hx⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 hP0) (lt_of_le_of_ne prob_le_one hP1)
  have hQ'1 : Q' S ≠ 1 := fun e => by
    have := h hS
    rw [e, ← hx', Curve.gdp_stdNormalCDF] at this
    exact absurd this (not_le.2 (Curve.stdNormalCDF_lt_one _))
  have hQ1 : Q S ≠ 1 := fun e => hQ'1 (one h4 e)
  obtain ⟨y', hy'⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 hQ'0) (lt_of_le_of_ne prob_le_one hQ'1)
  obtain ⟨y, hy⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 hQ0) (lt_of_le_of_ne prob_le_one hQ1)
  have a1 := level_le_measure hR h2 hS hx'.symm hx.symm h1
  have a2 := level_le_measure hR h3 hS hy.symm hy'.symm h4
  have a3 := h hS
  rw [← hx', ← hy', Curve.gdp_stdNormalCDF, Curve.stdNormalCDF_le_iff] at a3
  rw [← hx, ← hy, Curve.gdp_stdNormalCDF, Curve.stdNormalCDF_le_iff]
  linarith

/-! ### Two coordinates: the change of coordinates and the transfer -/

private theorem le_smul_of_singleton {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {A B : Measure Ω} {c : ℝ≥0∞} (h : ∀ z, A {z} ≤ c * B {z}) : A ≤ c • B := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [← Measure.sum_smul_dirac A, ← Measure.sum_smul_dirac B, Measure.smul_apply, Measure.sum_apply _ hS,
    Measure.sum_apply _ hS, smul_eq_mul, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_left (h z) _

private theorem summable_theta {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    Summable fun t : ℤ => Real.exp (-α * (t + θ) ^ 2 / 2) := by
  have h := (summable_dgWeight (a := √(α / 2)) (by positivity)).mul_left (Real.exp (α * θ ^ 2 / 2))
  refine Summable.of_nonneg_of_le (fun t => (Real.exp_pos _).le) (fun t => ?_) h
  rw [dgWeight, ← Real.exp_add, Real.exp_le_exp, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_nonneg hα.le (sq_nonneg ((t : ℝ) + 2 * θ))]

private theorem theta_pos {α : ℝ} (hα : 0 < α) (θ : ℝ) : 0 < dgWorstTheta α θ :=
  (summable_theta hα θ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

private theorem theta_add_int (α θ : ℝ) (k : ℤ) : dgWorstTheta α (θ + k) = dgWorstTheta α θ := by
  rw [dgWorstTheta, dgWorstTheta, ← (Equiv.addRight k).tsum_eq fun t : ℤ => Real.exp (-α * (t + θ) ^ 2 / 2)]
  refine tsum_congr fun t => ?_
  simp only [Equiv.coe_addRight]
  push_cast
  congr 3
  ring

/-- The mass of `t` in the law on a fibre. -/
private noncomputable def fibreMass (α θ : ℝ) (t : ℤ) : ℝ := Real.exp (-α * (t + θ) ^ 2 / 2) / dgWorstTheta α θ

/-- The law on a fibre. -/
private noncomputable def fibreLaw (α θ : ℝ) : Measure ℤ :=
  Measure.sum fun t : ℤ => ENNReal.ofReal (fibreMass α θ t) • Measure.dirac t

private theorem fibreLaw_singleton (α θ : ℝ) (t : ℤ) : fibreLaw α θ {t} = ENNReal.ofReal (fibreMass α θ t) := by
  rw [fibreLaw, Measure.sum_apply _ (measurableSet_singleton t), tsum_eq_single t]
  · simp
  · intro b hb
    simp [hb]

private theorem isProbabilityMeasure_fibreLaw {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    IsProbabilityMeasure (fibreLaw α θ) := by
  refine ⟨?_⟩
  have h := (summable_theta hα θ).hasSum.div_const (dgWorstTheta α θ)
  rw [← dgWorstTheta, div_self (theta_pos hα θ).ne'] at h
  rw [fibreLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  change ∑' t : ℤ, ENNReal.ofReal (Real.exp (-α * (t + θ) ^ 2 / 2) / dgWorstTheta α θ) = 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => div_nonneg (Real.exp_pos _).le (theta_pos hα θ).le) h.summable]
  rw [h.tsum_eq, ENNReal.ofReal_one]

/-- The change of coordinates `(x, y) ↦ (A x + B y, p y - r x)`, for `p A + r B = 1`. -/
private def pairEquiv (A B p r : ℤ) (h : p * A + r * B = 1) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (A * z.1 + B * z.2, -r * z.1 + p * z.2)
  invFun z := (p * z.1 - B * z.2, r * z.1 + A * z.2)
  left_inv z := by
    ext
    · simp only; linear_combination z.1 * h
    · simp only; linear_combination z.2 * h
  right_inv z := by
    ext
    · simp only; linear_combination z.1 * h
    · simp only; linear_combination z.2 * h

/-- **Two coordinates, with an explicit error.** The shift is `c (A, B)` with coprime `A, B`, and `n = A² + B²`. The pair is
nearly the scalar pair with the noise parameter `√n σ` and the shift `c n`. `U` is a bound for the ripple of the theta sums. -/
theorem dgWorst_symIndist_pair {a : ℝ} (ha : 0 < a) {A B : ℤ} (hAB : IsCoprime A B) {n c : ℕ} (hn : (n : ℤ) = A ^ 2 + B ^ 2)
    (hn1 : 1 ≤ n) (hc : 1 ≤ c) {U : ℝ} (hU0 : 0 ≤ U) (hU1 : U < 1)
    (hU : ∀ θ, |√(a ^ 2 * n / (2 * Real.pi)) * dgWorstTheta (a ^ 2 * n) θ - 1| ≤ U) :
    SymIndist (Curve.gdp (dgMuShift (a / √n) (c * n) + 2 * (√(Real.pi / 2) * ((1 + U) / (1 - U) - 1))))
      ((dgMeasure a).prod (dgMeasure a))
      (((dgMeasure a).prod (dgMeasure a)).map fun z => z + ((c : ℤ) * A, (c : ℤ) * B)) := by
  have hπ := Real.pi_pos
  obtain ⟨p, r, hpr⟩ := hAB
  have hnR : (n : ℝ) = (A : ℝ) ^ 2 + (B : ℝ) ^ 2 := by exact_mod_cast hn
  have hprR : (p : ℝ) * A + r * B = 1 := by exact_mod_cast hpr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨α, hα⟩ : ∃ α, α = a ^ 2 * n := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  rw [← hα] at hU
  obtain ⟨b, hb⟩ : ∃ b, b = a / √n := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb2 : b ^ 2 = a ^ 2 / n := by rw [hb, div_pow, Real.sq_sqrt hn0.le]
  rw [← hb]
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = r * A - p * B := ⟨_, rfl⟩
  have hsR : (s : ℝ) = r * A - p * B := by exact_mod_cast hs
  have := isProbabilityMeasure_dgMeasure ha
  have := isProbabilityMeasure_dgMeasure hb0
  have := isProbabilityMeasure_dgShift hb0 ((c * n : ℕ) : ℤ)
  -- the kernel of the fibre laws
  let K : Kernel ℤ ℤ := Kernel.ofFunOfCountable fun Y => fibreLaw α (s * Y / n)
  have hK (Y : ℤ) : K Y = fibreLaw α (s * Y / n) := rfl
  have : IsMarkovKernel K := ⟨fun Y => isProbabilityMeasure_fibreLaw hα0 _⟩
  let e := pairEquiv A B p r hpr
  have he : Measurable e := measurable_of_countable _
  have hes : Measurable e.symm := measurable_of_countable _
  set P := (dgMeasure a).prod (dgMeasure a) with hP
  set P' := dgMeasure b ⊗ₘ K with hP'
  let τ : ℤ × ℤ → ℤ × ℤ := fun z => (z.1 + (c * n : ℕ), z.2 - c * s)
  have hτ : Measurable τ := measurable_of_countable _
  have : IsProbabilityMeasure (P.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  -- the masses
  have sing (ρ : Measure ℤ) [SFinite ρ] (Y t : ℤ) : (ρ ⊗ₘ K) {(Y, t)} = ρ {Y} * ENNReal.ofReal (fibreMass α (s * Y / n) t) := by
    rw [← singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_singleton, hK, fibreLaw_singleton, mul_comm]
  have wt (Y t : ℤ) : dgWeight a (p * Y - B * t) * dgWeight a (r * Y + A * t) =
      dgWeight b Y * Real.exp (-α * (t + s * Y / n) ^ 2 / 2) := by
    rw [dgWeight, dgWeight, dgWeight, ← Real.exp_add, ← Real.exp_add, mul_pow b, hb2, hα]
    have id0 : (n : ℝ) * ((p * Y - B * t) ^ 2 + (r * Y + A * t) ^ 2) = Y ^ 2 + (n * t + s * Y) ^ 2 := by
      rw [hsR, hnR]
      linear_combination (Y : ℝ) ^ 2 * (p * A + r * B + 1) * hprR
    have id1 : ((p : ℝ) * Y - B * t) ^ 2 + (r * Y + A * t) ^ 2 = Y ^ 2 / n + n * (t + s * Y / n) ^ 2 := by
      field_simp
      linarith [id0]
    congr 1
    push_cast
    linear_combination (-(a ^ 2) / 2) * id1
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = √(α / (2 * Real.pi)) := ⟨_, rfl⟩
  have hc00 : 0 < c0 := by rw [hc0]; positivity
  rw [← hc0] at hU
  obtain ⟨L, hL⟩ : ∃ L, L = dgNorm b / (dgNorm a ^ 2 * c0) := ⟨_, rfl⟩
  have na := dgNorm_pos ha
  have nb := dgNorm_pos hb0
  have hL0 : 0 < L := by rw [hL]; positivity
  have mass (z : ℤ × ℤ) : (P.map e) {z} = ENNReal.ofReal (L * (c0 * dgWorstTheta α (s * z.1 / n))) * P' {z} := by
    obtain ⟨Y, t⟩ := z
    have pre : e ⁻¹' {(Y, t)} = {p * Y - B * t} ×ˢ {r * Y + A * t} := by
      rw [singleton_prod_singleton]
      ext w
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, ← Equiv.eq_symm_apply]
      rfl
    have tp := theta_pos hα0 (s * Y / n)
    rw [Measure.map_apply he (measurableSet_singleton _), pre, hP, Measure.prod_prod, dgMeasure_singleton ha,
      dgMeasure_singleton ha, hP', sing, dgMeasure_singleton hb0, ← ENNReal.ofReal_mul (dgMass_pos ha _).le,
      ← ENNReal.ofReal_mul (dgMass_pos hb0 _).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [dgMass, dgMass, div_mul_div_comm, wt, dgMass, fibreMass, hL]
    field_simp
  have bd (θ : ℝ) := abs_le.1 (hU θ)
  have h1U : 0 < 1 - U := by linarith
  have le1 : P.map e ≤ ENNReal.ofReal (L * (1 + U)) • P' := le_smul_of_singleton fun z => by
    rw [mass]
    gcongr
    linarith [(bd (s * z.1 / n)).2]
  have le2 : P' ≤ ENNReal.ofReal (1 / (L * (1 - U))) • P.map e := le_smul_of_singleton fun z => by
    rw [mass, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left' ?_
    rw [ENNReal.one_le_ofReal, div_mul_eq_mul_div, one_mul, one_le_div (by positivity)]
    gcongr
    linarith [(bd (s * z.1 / n)).1]
  have n1 : 1 ≤ L * (1 + U) := by
    have := le1 univ
    rwa [Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one, ENNReal.one_le_ofReal] at this
  have n2 : L * (1 - U) ≤ 1 := by
    have := le2 univ
    rwa [Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one, ENNReal.one_le_ofReal,
      one_le_div (by positivity)] at this
  obtain ⟨R, hR⟩ : ∃ R, R = (1 + U) / (1 - U) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR, one_le_div h1U]; linarith
  have r1 : L * (1 + U) ≤ R := by
    rw [hR, le_div_iff₀ h1U]
    nlinarith
  have r2 : 1 / (L * (1 - U)) ≤ R := by
    rw [hR, div_le_div_iff₀ (by positivity) h1U]
    nlinarith
  have sm {c d : ℝ} (hcd : c ≤ d) (ρ : Measure (ℤ × ℤ)) : ENNReal.ofReal c • ρ ≤ ENNReal.ofReal d • ρ :=
    Measure.le_iff.2 fun S _ => by
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      gcongr
  have L1 := le1.trans (sm r1 _)
  have L2 := le2.trans (sm r2 _)
  -- the shifted laws
  have hQ' : P'.map τ = dgShift b ((c * n : ℕ) : ℤ) ⊗ₘ K := by
    refine Measure.ext_of_singleton fun z => ?_
    obtain ⟨Y, t⟩ := z
    have pre : τ ⁻¹' {(Y, t)} = {(Y - (c * n : ℕ), t + c * s)} := by
      ext w
      simp only [τ, mem_preimage, mem_singleton_iff, Prod.ext_iff]
      omega
    have pre2 : (fun x : ℤ => x + ((c * n : ℕ) : ℤ)) ⁻¹' {Y} = {Y - (c * n : ℕ)} := by
      ext w
      simp only [mem_preimage, mem_singleton_iff]
      omega
    rw [Measure.map_apply hτ (measurableSet_singleton _), pre, hP', sing, sing, dgShift,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), pre2]
    congr 2
    have ht : (s : ℝ) * ((Y - (c * n : ℕ) : ℤ) : ℝ) / n = s * Y / n + ((-(c * s) : ℤ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [fibreMass, fibreMass, ht, theta_add_int]
    push_cast
    congr 4
    ring
  have hQ : (P.map fun z => z + ((c : ℤ) * A, (c : ℤ) * B)).map e = (P.map e).map τ := by
    rw [Measure.map_map he (measurable_of_countable _), Measure.map_map hτ he]
    congr 1
    funext z
    simp only [Function.comp, e, τ, pairEquiv, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
    constructor
    · push_cast; rw [hn]; ring
    · rw [hs]; ring
  have : IsProbabilityMeasure ((P.map e).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).2 inferInstance
  have L3 : (P.map e).map τ ≤ ENNReal.ofReal R • P'.map τ := by
    rw [← Measure.map_smul]
    · exact Measure.map_mono L1 hτ
    · exact hτ.aemeasurable
  have L4 : P'.map τ ≤ ENNReal.ofReal R • (P.map e).map τ := by
    rw [← Measure.map_smul]
    · exact Measure.map_mono L2 hτ
    · exact hτ.aemeasurable
  rw [hQ'] at L3 L4
  -- the scalar pair
  have hcn : 1 ≤ c * n := Nat.mul_pos hc hn1
  have hm0 : 0 ≤ dgMuShift b (c * n) :=
    le_trans (by positivity) (mul_lt_dgMuShift hb0 hcn).le
  have hsc := (symIndist_gdp_dgShift_iff_dgMuShift hb0 hm0 (D := ((c * n : ℕ) : ℤ)) (by omega)).2 (by rw [Int.natAbs_natCast])
  have refl0 (Y : ℤ) : Indist (Curve.gdp 0) (K Y) (K Y) := by rw [Curve.gdp_zero]; exact Indist.refl _
  have hs0 : √(dgMuShift b (c * n) ^ 2 + 0 ^ 2) = dgMuShift b (c * n) := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hm0]
  have c1 := (gdp_composes (dgMuShift b (c * n)) 0).comp _ _ K K hsc.1 refl0
  have c2 := (gdp_composes (dgMuShift b (c * n)) 0).comp _ _ K K hsc.2 refl0
  rw [hs0] at c1 c2
  have f1 := indist_gdp_of_le_smul_dgWorst hR1 L1 L2 L3 L4 c1
  have f2 := indist_gdp_of_le_smul_dgWorst hR1 L3 L4 L1 L2 c2
  have f : SymIndist (Curve.gdp (dgMuShift b (c * n) + 2 * (√(Real.pi / 2) * (R - 1)))) (P.map e)
      ((P.map fun z => z + ((c : ℤ) * A, (c : ℤ) * B)).map e) := by
    rw [hQ]
    exact ⟨f1, f2⟩
  have g := f.map hes
  rw [Measure.map_map hes he, Measure.map_map hes he, Equiv.symm_comp_self, Measure.map_id, Measure.map_id] at g
  rw [← hR]
  exact g

/-! ### The normal law on symmetric intervals -/

/-- If `F' ≤ G'` on `[0, s]`, then `F s - F 0 ≤ G s - G 0`. -/
private theorem sub_le_of_deriv_le {F G F' G' : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hF : ∀ t, HasDerivAt F (F' t) t)
    (hG : ∀ t, HasDerivAt G (G' t) t) (h : ∀ t ∈ Icc 0 s, F' t ≤ G' t) : F s - F 0 ≤ G s - G 0 := by
  have mono : MonotoneOn (fun t => G t - F t) (Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => ((hG t).sub (hF t)).continuousAt.continuousWithinAt)
      (fun t _ => ((hG t).sub (hF t)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have e := ((hG t).sub (hF t)).deriv
    change 0 ≤ deriv (G - F) t
    rw [e]
    exact sub_nonneg.2 (h t (interior_subset ht))
  have := mono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  simp only at this
  linarith

private theorem phi_eq_zero_mul (t : ℝ) : phi t = phi 0 * Real.exp (-t ^ 2 / 2) := by
  rw [phi_eq, phi_eq]; simp

/-- `Φ(x) - 1/2` is at least `φ(0) (x - x³/6)`. -/
private theorem Phi_sub_half_ge {x : ℝ} (hx : 0 ≤ x) : phi 0 * (x - x ^ 3 / 6) ≤ Phi x - Phi 0 := by
  have hG (t : ℝ) : HasDerivAt (fun t : ℝ => phi 0 * (t - t ^ 3 / 6)) (phi 0 * (1 - t ^ 2 / 2)) t := by
    refine (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).const_mul (phi 0)).congr_deriv ?_
    push_cast; ring
  have := sub_le_of_deriv_le hx hG hasDerivAt_Phi fun t _ => by
    rw [phi_eq_zero_mul t]
    have := Real.add_one_le_exp (-t ^ 2 / 2)
    exact mul_le_mul_of_nonneg_left (by linarith) (phi_pos 0).le
  simpa using this

/-- The auxiliary function `Φ(t) + ℓ t φ(t)`. Its derivative is `φ(t) (1 + ℓ (1 - t²))`. -/
private noncomputable def psi (ℓ t : ℝ) : ℝ := Phi t + ℓ * (t * phi t)

private theorem hasDerivAt_psi (ℓ t : ℝ) : HasDerivAt (psi ℓ) (phi t * (1 + ℓ * (1 - t ^ 2))) t := by
  refine ((hasDerivAt_Phi t).add (((hasDerivAt_id' t).mul (hasDerivAt_phi t)).const_mul ℓ)).congr_deriv ?_
  ring

/-- A polynomial upper bound for the increase of `psi` on the interval `[x - s, x + s]`. -/
private theorem psi_sub_le {ℓ x s : ℝ} (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hx : x ^ 2 ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    psi ℓ (x + s) - psi ℓ (x - s) ≤ phi x * (2 * ((1 + ℓ * (1 - x ^ 2)) * (s - (1 - x ^ 2) * s ^ 3 / 6 + (1 - x ^ 2) ^ 2 * s ^ 5 / 40)
      + ℓ * (2 * x ^ 2 - 1) * (s ^ 3 / 3 - (1 - x ^ 2) * s ^ 5 / 10 + (1 - x ^ 2) ^ 2 * s ^ 7 / 56))) := by
  set b := 1 - x ^ 2 with hb
  have hb0 : 0 ≤ b := by linarith
  have hF (t : ℝ) : HasDerivAt (fun t => psi ℓ (x + t) - psi ℓ (x - t))
      (phi (x + t) * (1 + ℓ * (1 - (x + t) ^ 2)) + phi (x - t) * (1 + ℓ * (1 - (x - t) ^ 2))) t := by
    have h1 := (hasDerivAt_psi ℓ (x + t)).comp_const_add x t
    have h2 := (hasDerivAt_psi ℓ (x - t)).comp_const_sub x t
    exact (h1.sub h2).congr_deriv (by ring)
  have hG (t : ℝ) : HasDerivAt (fun s => phi x * (2 * ((1 + ℓ * b) * (s - b * s ^ 3 / 6 + b ^ 2 * s ^ 5 / 40)
      + ℓ * (2 * x ^ 2 - 1) * (s ^ 3 / 3 - b * s ^ 5 / 10 + b ^ 2 * s ^ 7 / 56))))
      (phi x * (2 * ((1 + ℓ * b + ℓ * (2 * x ^ 2 - 1) * t ^ 2) * (1 - b * t ^ 2 / 2 + b ^ 2 * t ^ 4 / 8)))) t := by
    have p (k : ℕ) := hasDerivAt_pow k t
    have := ((((((hasDerivAt_id' t).sub (((p 3).const_mul b).div_const 6)).add (((p 5).const_mul (b ^ 2)).div_const 40)).const_mul
      (1 + ℓ * b)).add (((((p 3).div_const 3).sub (((p 5).const_mul b).div_const 10)).add
        (((p 7).const_mul (b ^ 2)).div_const 56)).const_mul (ℓ * (2 * x ^ 2 - 1)))).const_mul 2).const_mul (phi x)
    refine this.congr_deriv ?_
    push_cast
    ring
  have h := sub_le_of_deriv_le hs hF hG fun t ht => ?_
  · simpa using h
  obtain ⟨ht0, ht1⟩ := ht
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hx2 := sq_nonneg x
  have e1 : phi (x + t) = phi x * (Real.exp (-t ^ 2 / 2) * Real.exp (-(x * t))) := by
    rw [phi_eq, phi_eq, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have e2 : phi (x - t) = phi x * (Real.exp (-t ^ 2 / 2) * Real.exp (x * t)) := by
    rw [phi_eq, phi_eq, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have e3 : phi (x + t) * (1 + ℓ * (1 - (x + t) ^ 2)) + phi (x - t) * (1 + ℓ * (1 - (x - t) ^ 2)) =
      phi x * (2 * (Real.exp (-t ^ 2 / 2) * (Real.cosh (x * t) * (1 + ℓ * (b - t ^ 2)) + 2 * ℓ * ((x * t) * Real.sinh (x * t))))) := by
    rw [e1, e2, Real.cosh_eq, Real.sinh_eq, hb]; ring
  rw [e3]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (phi_pos x).le
  have c1 : (x * t) * Real.sinh (x * t) ≤ (x * t) ^ 2 * Real.cosh (x * t) := by
    have key : ∀ u : ℝ, 0 ≤ u → u * Real.sinh u ≤ u ^ 2 * Real.cosh u := fun u hu => by
      have hd (t : ℝ) : HasDerivAt (fun t => t * Real.cosh t) (Real.cosh t + t * Real.sinh t) t := by
        refine ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).congr_deriv ?_
        ring
      have := sub_le_of_deriv_le hu Real.hasDerivAt_sinh hd fun t ht =>
        le_add_of_nonneg_right (mul_nonneg ht.1 (Real.sinh_nonneg_iff.2 ht.1))
      simp only [Real.sinh_zero, sub_zero, zero_mul] at this
      nlinarith
    rcases le_total 0 (x * t) with h | h
    · exact key _ h
    · have := key (-(x * t)) (by linarith)
      rw [Real.sinh_neg, Real.cosh_neg] at this
      linarith
  have c2 := Real.cosh_le_exp_half_sq (x * t)
  have cp := Real.cosh_pos (x * t)
  have br : 0 ≤ 1 + ℓ * b + ℓ * (2 * x ^ 2 - 1) * t ^ 2 := by nlinarith [mul_nonneg hℓ hb0, mul_nonneg hℓ (sq_nonneg t), mul_nonneg (mul_nonneg hℓ hx2) (sq_nonneg t)]
  have q : Real.exp (-t ^ 2 / 2) * Real.exp ((x * t) ^ 2 / 2) ≤ 1 - b * t ^ 2 / 2 + b ^ 2 * t ^ 4 / 8 := by
    rw [← Real.exp_add, show -t ^ 2 / 2 + (x * t) ^ 2 / 2 = -(b * t ^ 2 / 2) by rw [hb]; ring]
    have h0 : 0 ≤ b * t ^ 2 / 2 := by positivity
    have := Real.quadratic_le_exp_of_nonneg h0
    rw [Real.exp_neg]
    have h1 : b * t ^ 2 / 2 ≤ 1 := by nlinarith
    set v := b * t ^ 2 / 2 with hv
    have e : 1 - b * t ^ 2 / 2 + b ^ 2 * t ^ 4 / 8 = 1 - v + v ^ 2 / 2 := by rw [hv]; ring
    rw [e]
    have pos : 0 < 1 - v + v ^ 2 / 2 := by nlinarith
    rw [inv_le_comm₀ (Real.exp_pos _) pos]
    refine le_trans ?_ this
    rw [inv_le_comm₀ pos (by positivity), ← one_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (v ^ 2)]
  calc _ ≤ Real.exp (-t ^ 2 / 2) * (Real.cosh (x * t) * (1 + ℓ * b + ℓ * (2 * x ^ 2 - 1) * t ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_left c1 (mul_nonneg zero_le_two hℓ)
        linear_combination this
    _ ≤ Real.exp (-t ^ 2 / 2) * (Real.exp ((x * t) ^ 2 / 2) * (1 + ℓ * b + ℓ * (2 * x ^ 2 - 1) * t ^ 2)) := by gcongr
    _ = (1 + ℓ * b + ℓ * (2 * x ^ 2 - 1) * t ^ 2) * (Real.exp (-t ^ 2 / 2) * Real.exp ((x * t) ^ 2 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left q br

/-! ### Upper and lower bounds for the scalar parameters -/

/-- A bound for `exp (-(2 π² / h²))`. -/
private theorem exp_neg_le_sq {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    2 * Real.exp (-(2 * Real.pi ^ 2 / h ^ 2)) / (1 - Real.exp (-(2 * Real.pi ^ 2 / h ^ 2))) ≤ h ^ 2 / 2700 := by
  have hπ := Real.pi_gt_d2
  set q := Real.exp (-(2 * Real.pi ^ 2 / h ^ 2)) with hq
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  have z : 19 / h ^ 2 ≤ 2 * Real.pi ^ 2 / h ^ 2 := by gcongr; nlinarith
  have q1 : q ≤ h ^ 2 / 5430 := by
    have a1 := Real.pow_div_factorial_le_exp (19 / h ^ 2) (by positivity) 4
    have a2 : Real.exp (19 / h ^ 2) ≤ Real.exp (2 * Real.pi ^ 2 / h ^ 2) := Real.exp_le_exp.2 z
    rw [hq, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans ?_ (a1.trans a2)
    rw [inv_div, div_pow, show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial], div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (h ^ 2) ^ 4 ≤ h ^ 2 := by
      calc (h ^ 2) ^ 4 ≤ (h ^ 2) ^ 1 := pow_le_pow_of_le_one (by positivity) hh2 (by norm_num)
        _ = _ := pow_one _
    nlinarith
  have q0 : 0 < q := Real.exp_pos _
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The mass of `k` is `κ φ(k h)`, where `κ` is at most `h` and nearly `h`. -/
private theorem exists_mass {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    ∃ κ : ℝ, κ ≤ h ∧ h * (1 - h ^ 2 / 2700) ≤ κ ∧ ∀ k : ℤ, dgMass h k = κ * phi (k * h) := by
  have hπ := Real.pi_pos
  have hN := dgNorm_pos hh
  have s2 : 0 < √(2 * Real.pi) := by positivity
  have e : √(h ^ 2 / (2 * Real.pi)) * dgWorstTheta (h ^ 2) 0 = h * dgNorm h / √(2 * Real.pi) := by
    rw [← dgNorm_eq_dgWorstTheta, Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]; ring
  have l := theta_zero_ge (α := h ^ 2) (by positivity)
  have u := (abs_le.1 ((abs_theta_sub_one_le (α := h ^ 2) (by positivity) 0).trans (exp_neg_le_sq hh h1))).2
  rw [e] at l u
  refine ⟨√(2 * Real.pi) / dgNorm h, ?_, ?_, fun k => ?_⟩
  · rw [div_le_iff₀ hN]
    rwa [one_le_div s2] at l
  · rw [le_div_iff₀ hN]
    have u' : h * dgNorm h ≤ (1 + h ^ 2 / 2700) * √(2 * Real.pi) := by
      rw [← div_le_iff₀ s2]; linarith
    have hp : 0 ≤ 1 - h ^ 2 / 2700 := by nlinarith
    calc h * (1 - h ^ 2 / 2700) * dgNorm h = (1 - h ^ 2 / 2700) * (h * dgNorm h) := by ring
      _ ≤ (1 - h ^ 2 / 2700) * ((1 + h ^ 2 / 2700) * √(2 * Real.pi)) := by gcongr
      _ = √(2 * Real.pi) - (h ^ 2 / 2700) ^ 2 * √(2 * Real.pi) := by ring
      _ ≤ _ := by have : 0 ≤ (h ^ 2 / 2700) ^ 2 * √(2 * Real.pi) := by positivity
                  linarith
  · rw [dgMass, dgWeight, phi_eq]
    field_simp

/-- **Upper bound:** `μ* ≤ h + h³ / 20` for `h = 1 / σ ≤ 1`. -/
theorem dgMuStar_le_add_cube {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : dgMuStar h ≤ h + h ^ 3 / 20 := by
  obtain ⟨κ, k1, -, k3⟩ := exists_mass hh h1
  have h0 := Phi_dgLevel hh 0
  rw [dgCDF_zero hh, k3 0, Int.cast_zero, zero_mul] at h0
  have e : dgMuStar h = 2 * dgLevel h 0 := by rw [dgMuStar, dgLevel, dgCDF_zero hh]
  have hy : 0 ≤ (h + h ^ 3 / 20) / 2 := by positivity
  suffices dgLevel h 0 ≤ (h + h ^ 3 / 20) / 2 by rw [e]; linarith
  rw [← Phi_strictMono.le_iff_le, h0]
  have a := Phi_sub_half_ge hy
  rw [Phi_zero] at a
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  have p3 : (1 + h ^ 2 / 20) ^ 3 ≤ 6 / 5 := by
    calc (1 + h ^ 2 / 20) ^ 3 ≤ (1 + 1 / 20) ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  have p : h / 2 ≤ (h + h ^ 3 / 20) / 2 - ((h + h ^ 3 / 20) / 2) ^ 3 / 6 := by
    have := mul_le_mul_of_nonneg_left p3 (show 0 ≤ h ^ 3 / 48 by positivity)
    linear_combination this
  have p' := mul_le_mul_of_nonneg_left p (phi_pos 0).le
  have := mul_le_mul_of_nonneg_right k1 (phi_pos 0).le
  linarith

/-- The mass of a cell is larger than the increase of `psi` on the interval of the length `h` around its centre. -/
private theorem cell_lt {h x : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hx : x ^ 2 ≤ 1 / 2) :
    psi (h ^ 2 / 28) (x + h / 2) - psi (h ^ 2 / 28) (x - h / 2) < phi x * (h * (1 - h ^ 2 / 2700)) := by
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  refine (psi_sub_le (by positivity) (by linarith) (by linarith) (by positivity) (by linarith)).trans_lt
    (mul_lt_mul_of_pos_left ?_ (phi_pos x))
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - x ^ 2 := ⟨_, rfl⟩
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg x]
  have hb2 : 1 / 2 ≤ b := by linarith
  rw [← hb, show 2 * x ^ 2 - 1 = 1 - 2 * b by rw [hb]; ring]
  obtain ⟨H, hH⟩ : ∃ H, H = h ^ 2 := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH]; positivity
  rw [← hH] at hh2
  obtain ⟨z, hz⟩ : ∃ z, z = b * H := ⟨_, rfl⟩
  have z0 : H / 2 ≤ z := by rw [hz]; nlinarith
  have z1 : z ≤ 1 := by rw [hz]; nlinarith
  have t2 : 0 ≤ H / 28 * (2 * b - 1) * (H / 12 * (1 - z * 3 / 40)) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) (by linarith))
  have t2' : 0 ≤ H / 28 * (2 * b - 1) * (H * z ^ 2 / 3584) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have t1 : (1 + z / 28) * (1 - z / 24 + z ^ 2 / 640) < 1 - H / 2700 := by
    nlinarith [mul_nonneg (show 0 ≤ z by linarith) (sub_nonneg.2 z1), pow_nonneg (show 0 ≤ z by linarith) 3,
      mul_nonneg (sq_nonneg z) (sub_nonneg.2 z1)]
  have key : (1 + z / 28) * (1 - z / 24 + z ^ 2 / 640) - H / 28 * (2 * b - 1) * (H / 12 * (1 - z * 3 / 40))
     - H / 28 * (2 * b - 1) * (H * z ^ 2 / 3584) < 1 - H / 2700 := by linarith
  have := mul_lt_mul_of_pos_left key hh
  rw [hz, hH] at this
  rw [hH] at *
  refine lt_of_eq_of_lt ?_ this
  ring

private theorem psi_half (ℓ y : ℝ) : psi ℓ y - 1 / 2 = (psi ℓ y - psi ℓ (-y)) / 2 := by
  rw [psi, psi, Phi_neg, phi_neg]; ring

private theorem dgCDF_zero_gt {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : psi (h ^ 2 / 28) (h / 2) < dgCDF h 0 := by
  obtain ⟨κ, -, k2, k3⟩ := exists_mass hh h1
  rw [dgCDF_zero hh, k3 0, Int.cast_zero, zero_mul]
  have c := cell_lt hh h1 (x := 0) (by norm_num)
  rw [zero_add, zero_sub] at c
  have := psi_half (h ^ 2 / 28) (h / 2)
  have := mul_le_mul_of_nonneg_left k2 (phi_pos 0).le
  linarith

private theorem dgCDF_gt {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : ∀ r : ℕ, (r * h) ^ 2 ≤ 1 / 2 →
    psi (h ^ 2 / 28) ((r + 1 / 2) * h) < dgCDF h r
  | 0, _ => by
    have := dgCDF_zero_gt hh h1
    rw [Nat.cast_zero, zero_add, one_div_mul_eq_div]
    exact_mod_cast this
  | r + 1, hr => by
    obtain ⟨κ, -, k2, k3⟩ := exists_mass hh h1
    have ih := dgCDF_gt hh h1 r (le_trans (by gcongr; linarith) hr)
    have c := cell_lt hh h1 hr
    have s := dgCDF_sub hh ((r + 1 : ℕ) : ℤ)
    rw [k3, show ((r + 1 : ℕ) : ℤ) - 1 = r by push_cast; ring] at s
    have := mul_le_mul_of_nonneg_left k2 (phi_pos ((r + 1 : ℕ) * h)).le
    push_cast at *
    rw [show ((r : ℝ) + 1) * h - h / 2 = (r + 1 / 2) * h by ring] at c
    rw [show ((r : ℝ) + 1 + 1 / 2) * h = (r + 1) * h + h / 2 by ring]
    linarith

/-- The polynomial bound for the central cell. -/
private theorem poly_centre {H : ℝ} (H0 : 1 / 2 < H) (H1 : H ≤ 1) :
    (1 + H / 28) * (1 - H / 24 + H ^ 2 / 640) - H / 28 * (H / 12 - H ^ 2 / 160 + H ^ 3 / 3584) ≤ 1 - 29 / 5000 * H := by
  have p : 0 < H := by linarith
  nlinarith [pow_pos p 2, pow_pos p 3, pow_pos p 4, mul_nonneg p.le (sub_nonneg.2 H1),
    mul_nonneg (sq_nonneg H) (sub_nonneg.2 H1)]

/-- The polynomial bound for the next cell. -/
private theorem poly_next {H z : ℝ} (H0 : 1 / 2 < H) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    (1 + z / 28) * (1 - z / 24 + z ^ 2 / 640) + H ^ 2 * (2 * H - 1) / 336 -
      H / 28 * (2 * H - 1) * (H * z / 160 - H * z ^ 2 / 3584) ≤ 1 + H ^ 2 * (2 * H - 1) / 336 := by
  have u1 : (1 + z / 28) * (1 - z / 24 + z ^ 2 / 640) ≤ 1 := by
    nlinarith [mul_nonneg z0 (sub_nonneg.2 z1), pow_nonneg z0 3, mul_nonneg (sq_nonneg z) (sub_nonneg.2 z1)]
  have u3 : 0 ≤ H * z * (1 / 160 - z / 3584) := mul_nonneg (mul_nonneg (by linarith) z0) (by linarith)
  have u2 : 0 ≤ H / 28 * (2 * H - 1) * (H * z * (1 / 160 - z / 3584)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) u3
  have e : H * z / 160 - H * z ^ 2 / 3584 = H * z * (1 / 160 - z / 3584) := by ring
  rw [e]
  linarith

/-- The gain of the central cell is larger than the loss of the next cell. -/
private theorem poly_gain {H : ℝ} (H0 : 1 / 2 < H) (H1 : H ≤ 1) :
    (1 - H / 2 + H ^ 2 / 8) * (H ^ 2 * (2 * H - 1) / 336 + H / 2700) < (29 / 5000 * H - H / 2700) / 2 := by
  have b1 := mul_nonneg (show 0 ≤ H by linarith) (show 0 ≤ 2 * H - 1 by linarith)
  have a : 1 - H / 2 + H ^ 2 / 8 ≤ 15 / 16 - 5 / 16 * H := by nlinarith
  have b0 : 0 ≤ H * (2 * H - 1) / 336 + 1 / 2700 := by positivity
  have c : (15 / 16 - 5 / 16 * H) * (H * (2 * H - 1) / 336 + 1 / 2700) < (29 / 5000 - 1 / 2700) / 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * H - 1 by linarith) (sub_nonneg.2 H1), mul_nonneg b1 (sub_nonneg.2 H1)]
  have := mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right a b0).trans_lt c) (show 0 < H by linarith)
  linarith

/-- The second cut for `h ≤ 1`. -/
private theorem dgCDF_one_gt {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    psi (h ^ 2 / 28) ((1 + 1 / 2) * h) < dgCDF h 1 := by
  by_cases hs : h ^ 2 ≤ 1 / 2
  · simpa using dgCDF_gt hh h1 1 (by simpa using hs)
  obtain ⟨κ, -, k2, k3⟩ := exists_mass hh h1
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  have s := dgCDF_sub hh 1
  rw [k3, sub_self, dgCDF_zero hh, k3 0, Int.cast_zero, zero_mul, Int.cast_one, one_mul] at s
  have c0 := psi_sub_le (ℓ := h ^ 2 / 28) (x := 0) (s := h / 2) (by positivity) (by linarith) (by norm_num)
    (by positivity) (by linarith)
  have c1 := psi_sub_le (ℓ := h ^ 2 / 28) (x := h) (s := h / 2) (by positivity) (by linarith) hh2
    (by positivity) (by linarith)
  rw [zero_add, zero_sub] at c0
  rw [show h - h / 2 = h / 2 by ring] at c1
  have hf := psi_half (h ^ 2 / 28) (h / 2)
  rw [show (1 + 1 / 2) * h = h + h / 2 by ring]
  obtain ⟨H, hH⟩ : ∃ H, H = h ^ 2 := ⟨_, rfl⟩
  have H0 : 1 / 2 < H := by rw [hH]; linarith
  have H1 : H ≤ 1 := by rw [hH]; linarith
  have P0 := mul_le_mul_of_nonneg_left (poly_centre H0 H1) hh.le
  have P1 := mul_le_mul_of_nonneg_left (poly_next (z := (1 - H) * H) H0
    (mul_nonneg (by linarith) (by linarith)) (by nlinarith)) hh.le
  have ph : phi h ≤ phi 0 * (1 - H / 2 + H ^ 2 / 8) := by
    rw [phi_eq_zero_mul h]
    refine mul_le_mul_of_nonneg_left ?_ (phi_pos 0).le
    rw [show -h ^ 2 / 2 = -(H / 2) by rw [hH]; ring, Real.exp_neg]
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ H / 2 by linarith)
    rw [inv_le_comm₀ (Real.exp_pos _) (by nlinarith)]
    refine le_trans ?_ this
    rw [inv_le_comm₀ (by nlinarith) (by positivity), ← one_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (H ^ 2)]
  have fin : phi h * (H ^ 2 * (2 * H - 1) / 336 + H / 2700) < phi 0 * ((29 / 5000 * H - H / 2700) / 2) := by
    have n0 : 0 ≤ H ^ 2 * (2 * H - 1) / 336 + H / 2700 := by
      have := mul_nonneg (sq_nonneg H) (show 0 ≤ 2 * H - 1 by linarith)
      positivity
    refine (mul_le_mul_of_nonneg_right ph n0).trans_lt ?_
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (poly_gain H0 H1) (phi_pos 0)
  have fin' := mul_lt_mul_of_pos_left fin hh
  have c0' : psi (h ^ 2 / 28) (h / 2) - psi (h ^ 2 / 28) (-(h / 2)) ≤ phi 0 * (h * (1 - 29 / 5000 * H)) := by
    refine c0.trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ P0) (phi_pos 0).le)
    rw [hH]; ring
  have c1' : psi (h ^ 2 / 28) (h + h / 2) - psi (h ^ 2 / 28) (h / 2) ≤
      phi h * (h * (1 + H ^ 2 * (2 * H - 1) / 336)) := by
    refine c1.trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ P1) (phi_pos h).le)
    rw [hH]; ring
  clear c0 c1 P0 P1 ph fin k3
  have m0 := mul_le_mul_of_nonneg_left k2 (phi_pos 0).le
  have m1 := mul_le_mul_of_nonneg_left k2 (phi_pos h).le
  rw [← hH] at m0 m1
  generalize psi (h ^ 2 / 28) (h / 2) = A at *
  generalize psi (h ^ 2 / 28) (-(h / 2)) = B at *
  generalize psi (h ^ 2 / 28) (h + h / 2) = C at *
  generalize dgCDF h 1 = D at *
  linarith

/-- From the distribution function to the level. -/
private theorem dgLevel_gt {h y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) {j : ℤ} (hj : psi (h ^ 2 / 28) y < dgCDF h j) :
    y * (1 + h ^ 2 / 28) < dgLevel h j := by
  rw [← Phi_strictMono.lt_iff_lt, Phi_dgLevel hh]
  refine lt_of_le_of_lt ?_ hj
  have hy2 : y ≤ y * (1 + h ^ 2 / 28) := by nlinarith [mul_nonneg hy (sq_nonneg h)]
  have := (convex_Icc y (y * (1 + h ^ 2 / 28))).image_sub_le_mul_sub_of_deriv_le continuous_Phi.continuousOn
    (fun t _ => (hasDerivAt_Phi t).differentiableAt.differentiableWithinAt)
    (C := phi y) (fun t ht => by
      rw [(hasDerivAt_Phi t).deriv]
      have := (interior_subset ht).1
      exact phi_le_phi (by nlinarith))
    y ⟨le_rfl, hy2⟩ _ ⟨hy2, le_rfl⟩ hy2
  rw [psi]
  linarith

/-- **Lower bound:** `n h (1 + h² / 28) < μ(n)`, if `n = 2` or `⌊n/2⌋ h ≤ 1 / √2`. -/
theorem mul_add_cube_lt_dgMuShift {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hr : n = 2 ∨ (((n / 2 : ℕ) : ℝ) * h) ^ 2 ≤ 1 / 2) : n * h * (1 + h ^ 2 / 28) < dgMuShift h n := by
  obtain rfl | hr := hr
  · have a := dgLevel_gt hh (by positivity) (j := 1) (dgCDF_one_gt hh h1)
    have b := dgLevel_gt hh (by positivity) (j := 0) (dgCDF_zero_gt hh h1)
    have e := dgMuShift_even hh 1
    norm_num at e
    rw [e]
    push_cast
    linarith
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)] at hr
    have a := dgLevel_gt hh (by positivity) (dgCDF_gt hh h1 (m + 1) hr)
    have b := dgLevel_gt hh (by positivity) (dgCDF_gt hh h1 m (le_trans (by gcongr; linarith) hr))
    rw [dgMuShift_even hh, show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring]
    push_cast at *
    linarith
  · rw [show (2 * r + 1) / 2 = r by omega] at hr
    have a := dgLevel_gt hh (by positivity) (dgCDF_gt hh h1 r hr)
    rw [dgMuShift_odd hh]
    push_cast at *
    linarith

/-! ### The constants -/

/-- The size of the transfer error for a small ripple. -/
private theorem error_le {q X : ℝ} (hq0 : 0 < q) (hX : X ≤ 2) (hq : 3400 * q ≤ X) :
    2 * q / (1 - q) < 1 ∧
    2 * (√(Real.pi / 2) * ((1 + 2 * q / (1 - q)) / (1 - 2 * q / (1 - q)) - 1)) ≤ 3 / 1000 * X := by
  have q1 : q ≤ 1 / 1700 := by linarith
  have hs : √(Real.pi / 2) ≤ 63 / 50 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2
    norm_num
    linarith
  have e : (1 + 2 * q / (1 - q)) / (1 - 2 * q / (1 - q)) - 1 = 4 * q / (1 - 3 * q) := by
    have h1 : 1 - q ≠ 0 := by linarith
    have h2 : 1 - 3 * q ≠ 0 := by linarith
    have h3 : 1 - 2 * q / (1 - q) = (1 - 3 * q) / (1 - q) := by field_simp; ring
    have h4 : 1 + 2 * q / (1 - q) = (1 + q) / (1 - q) := by field_simp; ring
    rw [h3, h4, div_div_div_cancel_right₀ h1, div_sub_one h2]
    congr 1
    ring
  refine ⟨by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  rw [e]
  have h1 : 4 * q / (1 - 3 * q) ≤ 401 / 100 * q := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h0 : 0 ≤ 4 * q / (1 - 3 * q) := div_nonneg (by linarith) (by linarith)
  have := mul_le_mul hs h1 h0 (by norm_num)
  linarith

/-- The arithmetic condition for one block of two coordinates (`h = 1 / σ`, `n = A² + B²`): the ripple `exp (-2 π² σ² / n)` is
small in comparison with `√n h³`. -/
def dgWorstCond (h : ℝ) (n : ℕ) : Prop := 3400 * Real.exp (-(2 * Real.pi ^ 2 / (h ^ 2 * n))) ≤ √n * h ^ 3

/-- The condition as a statement about `w = 1 / (h² n) = σ² / n`. -/
private theorem cond_of {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : w = 1 / (h ^ 2 * n))
    (H : (3400 * n) ^ 2 * w ^ 3 ≤ Real.exp (39 * w)) : dgWorstCond h n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw0 : 0 < w := by rw [hw]; positivity
  have hπ := Real.pi_gt_d2
  have e1 : 2 * Real.pi ^ 2 / (h ^ 2 * n) = 2 * Real.pi ^ 2 * w := by rw [hw]; ring
  rw [dgWorstCond, e1]
  refine le_of_sq_le_sq ?_ (by positivity)
  have e2 : (√n * h ^ 3) ^ 2 = 1 / (n ^ 2 * w ^ 3) := by
    rw [mul_pow, Real.sq_sqrt hn0.le, hw]; field_simp
  rw [e2, mul_pow, ← Real.exp_nat_mul, le_div_iff₀ (by positivity)]
  have e3 : Real.exp (39 * w) ≤ Real.exp (4 * Real.pi ^ 2 * w) := Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by nlinarith) hw0.le)
  have e4 : Real.exp (((2 : ℕ) : ℝ) * -(2 * Real.pi ^ 2 * w)) * Real.exp (4 * Real.pi ^ 2 * w) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; push_cast; ring
  calc _ = Real.exp (((2 : ℕ) : ℝ) * -(2 * Real.pi ^ 2 * w)) * ((3400 * n) ^ 2 * w ^ 3) := by ring
    _ ≤ Real.exp (((2 : ℕ) : ℝ) * -(2 * Real.pi ^ 2 * w)) * Real.exp (4 * Real.pi ^ 2 * w) := by
        gcongr; exact H.trans e3
    _ = 1 := e4

/-- `w³` grows more slowly than the exponential. -/
private theorem growth {w0 w C : ℝ} (h0 : 0 < w0) (h3 : 3 / w0 ≤ 39) (hw : w0 ≤ w)
    (H : C * w0 ^ 3 ≤ Real.exp (39 * w0)) : C * w ^ 3 ≤ Real.exp (39 * w) := by
  have a : w / w0 ≤ Real.exp (w / w0 - 1) := by linarith [Real.add_one_le_exp (w / w0 - 1)]
  have b : (w / w0) ^ 3 ≤ Real.exp (39 * (w - w0)) := by
    calc (w / w0) ^ 3 ≤ Real.exp (w / w0 - 1) ^ 3 := by have : 0 ≤ w / w0 := div_nonneg (by linarith) h0.le
                                                        gcongr
      _ = Real.exp (3 / w0 * (w - w0)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h3 (by linarith))
  have c : 0 ≤ w / w0 := div_nonneg (by linarith) h0.le
  calc C * w ^ 3 = C * w0 ^ 3 * (w / w0) ^ 3 := by field_simp
    _ ≤ Real.exp (39 * w0) * Real.exp (39 * (w - w0)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem exp_nat_ge (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

/-- `n = 2`, `h ≤ 1`. -/
private theorem cond_two {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : dgWorstCond h 2 := by
  refine cond_of hh (by norm_num) rfl (growth (w0 := 1 / 2) (by norm_num) (by norm_num) ?_ ?_)
  · have : h ^ 2 ≤ 1 := by nlinarith
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · have := exp_nat_ge 19
    have h2 : Real.exp ((19 : ℕ) : ℝ) ≤ Real.exp (39 * (1 / 2)) := Real.exp_le_exp.2 (by norm_num)
    refine le_trans ?_ (this.trans h2)
    norm_num

/-- `n = 5`, `h ≤ 2 / 3`. -/
private theorem cond_five {h : ℝ} (hh : 0 < h) (h1 : h ≤ 2 / 3) : dgWorstCond h 5 := by
  refine cond_of hh (by norm_num) rfl (growth (w0 := 9 / 20) (by norm_num) (by norm_num) ?_ ?_)
  · have : h ^ 2 ≤ 4 / 9 := by nlinarith
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · have a := exp_nat_ge 35
    have h2 : Real.exp ((35 : ℕ) : ℝ) ≤ Real.exp (39 * (9 / 20)) ^ 2 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by norm_num)
    refine le_of_sq_le_sq (le_trans ?_ (a.trans h2)) (Real.exp_pos _).le
    norm_num

/-- The condition in the general range. -/
private theorem cond_general {h : ℝ} (hh : 0 < h) {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hnD : n ≤ D ^ 2)
    (hσ : D * √(1 + Real.log D / 9) ≤ 1 / h) : dgWorstCond h n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hl : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  have hnD' : (n : ℝ) ≤ D ^ 2 := by exact_mod_cast hnD
  refine cond_of hh hn rfl ?_
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / (h ^ 2 * n) := ⟨_, rfl⟩
  rw [← hw]
  have w1 : 1 + Real.log D / 9 ≤ w := by
    have := pow_le_pow_left₀ (by positivity) hσ 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at this
    rw [hw, le_div_iff₀ (by positivity)]
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)] at this
    refine le_trans ?_ this
    calc (1 + Real.log D / 9) * (h ^ 2 * n) ≤ (1 + Real.log D / 9) * (h ^ 2 * D ^ 2) := by gcongr
      _ = _ := by ring
  have a : w ≤ Real.exp (w - 1) := by linarith [Real.add_one_le_exp (w - 1)]
  have b : (D : ℝ) ≤ Real.exp (9 * (w - 1)) := by
    rw [← Real.log_le_iff_le_exp hD0]; linarith
  have w0 : 0 ≤ w := by linarith
  have c : (3400 : ℝ) ^ 2 ≤ Real.exp 39 := by
    refine le_trans ?_ (exp_nat_ge 39 |>.trans (by norm_num))
    norm_num
  calc (3400 * (n : ℝ)) ^ 2 * w ^ 3 ≤ (3400 * (D : ℝ) ^ 2) ^ 2 * w ^ 3 := by gcongr
    _ = 3400 ^ 2 * (D : ℝ) ^ 4 * w ^ 3 := by ring
    _ ≤ Real.exp 39 * Real.exp (9 * (w - 1)) ^ 4 * Real.exp (w - 1) ^ 3 := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring

/-! ### One block of two coordinates, and the product with the rest -/

private theorem muShift_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) : 0 ≤ dgMuShift h n := by
  have : dgMuShift h 0 = 0 := by simp [dgMuShift]
  rw [← this]
  exact (dgMuShift_strictMono hh).monotone n.zero_le

/-- `dgMuShift h n ≤ n (h + h³/20)`. -/
private theorem dgMuShift_le {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (n : ℕ) : dgMuShift h n ≤ n * (h + h ^ 3 / 20) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dgMuStar_le_add_cube hh h1) n.cast_nonneg)
  rcases n with _ | _ | n
  · simp [dgMuShift]
  · simp [dgMuShift_one hh]
  · exact (dgMuShift_lt_mul hh (by omega)).le

/-- **Two coordinates that change.** The pair is `‖(u, v)‖ h (1 + 0.028 h²)`-GDP. -/
theorem dgWorst_symIndist_pair_of_cond {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hm : √((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * h ≤ 2)
    (hcond : ∀ n : ℕ, 2 ≤ n → (∃ c A B : ℤ, u = c * A ∧ v = c * B ∧ IsCoprime A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ (n : ℤ) = A ^ 2 + B ^ 2) →
      dgWorstCond h n) :
    SymIndist (Curve.gdp (√((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * h * (1 + 7 / 250 * h ^ 2)))
      ((dgMeasure h).prod (dgMeasure h)) (((dgMeasure h).prod (dgMeasure h)).map fun z => z + (u, v)) := by
  obtain ⟨A, B, hAB, eA, eB⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left v hu)
  obtain ⟨c, hc⟩ : ∃ c, c = Int.gcd u v := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := hc ▸ Int.gcd_pos_of_ne_zero_left v hu
  rw [← hc, mul_comm] at eA eB
  have hA : A ≠ 0 := by rintro rfl; exact hu (by simp [eA])
  have hB : B ≠ 0 := by rintro rfl; exact hv (by simp [eB])
  have hAB' : IsCoprime A B := Int.isCoprime_iff_gcd_eq_one.2 hAB
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = A ^ 2 + B ^ 2 := ⟨(A ^ 2 + B ^ 2).toNat, Int.toNat_of_nonneg (by positivity)⟩
  have hn2 : 2 ≤ n := by
    have := Int.one_le_abs hA
    have := Int.one_le_abs hB
    have := sq_abs A
    have := sq_abs B
    zify
    nlinarith
  have hC := hcond n hn2 ⟨c, A, B, eA, eB, hAB', hA, hB, hn⟩
  have hnR : (n : ℝ) = (A : ℝ) ^ 2 + (B : ℝ) ^ 2 := by exact_mod_cast hn
  obtain ⟨w, hw⟩ : ∃ w, w = √(n : ℝ) := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw2 : w ^ 2 = n := by rw [hw, Real.sq_sqrt hn0.le]
  have hw2' : 2 ≤ w ^ 2 := by rw [hw2]; exact_mod_cast hn2
  have hw1 : 1 ≤ w := by nlinarith
  have hc1' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have norm : √((u : ℝ) ^ 2 + (v : ℝ) ^ 2) = c * w := by
    rw [hw, eA, eB]
    push_cast
    rw [show ((c : ℝ) * A) ^ 2 + ((c : ℝ) * B) ^ 2 = c ^ 2 * n by rw [hnR]; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [norm] at hm ⊢
  rw [dgWorstCond, ← hw] at hC
  set q := Real.exp (-(2 * Real.pi ^ 2 / (h ^ 2 * n))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hwh : w * h ≤ 2 := by
    refine le_trans ?_ hm
    have : 0 ≤ w * h := by positivity
    nlinarith
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  have hX : w * h ^ 3 ≤ 2 := by
    have : w * h * h ^ 2 ≤ w * h * 1 := by gcongr
    linarith
  obtain ⟨E1, E2⟩ := error_le hq0 hX hC
  have q1 : q < 1 := by
    have : 3400 * q ≤ 2 := hC.trans hX
    linarith
  have P := dgWorst_symIndist_pair hh hAB' hn (by omega) hc1 (U := 2 * q / (1 - q))
    (div_nonneg (by linarith) (by linarith)) E1 fun θ => abs_theta_sub_one_le (by positivity) θ
  rw [eA, eB]
  refine P.mono (Curve.gdp_mono ?_)
  rw [← hw]
  have hhw : h / w ≤ 1 := by rw [div_le_one hw0]; linarith
  have S := dgMuShift_le (div_pos hh hw0) hhw (c * n)
  have S' : ((c * n : ℕ) : ℝ) * (h / w + (h / w) ^ 3 / 20) ≤ c * w * h + c * w * h ^ 3 / 40 := by
    have e : ((c * n : ℕ) : ℝ) * (h / w + (h / w) ^ 3 / 20) = c * w * h + c * h ^ 3 / (20 * w) := by
      push_cast
      rw [← hw2]
      field_simp
    rw [e]
    have : c * h ^ 3 / (20 * w) ≤ c * w * h ^ 3 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left hw2' (show 0 ≤ 20 * (c * h ^ 3) by positivity)
      linarith
    linarith
  have T : w * h ^ 3 ≤ c * (w * h ^ 3) := le_mul_of_one_le_left (by positivity) hc1'
  linarith

/-- The product of two pairs. -/
private theorem symIndist_gdp_prod {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P Q : Measure Ω} {P' Q' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] {μ ν : ℝ}
    (h : SymIndist (Curve.gdp μ) P Q) (h' : SymIndist (Curve.gdp ν) P' Q') :
    SymIndist (Curve.gdp √(μ ^ 2 + ν ^ 2)) (P.prod P') (Q.prod Q') := by
  have c1 := (gdp_composes μ ν).comp P Q (Kernel.const Ω P') (Kernel.const Ω Q') h.1
    fun ω => by simpa only [Kernel.const_apply] using h'.1
  have c2 := (gdp_composes μ ν).comp Q P (Kernel.const Ω Q') (Kernel.const Ω P') h.2
    fun ω => by simpa only [Kernel.const_apply] using h'.2
  rw [Measure.compProd_const, Measure.compProd_const] at c1 c2
  exact ⟨c1, c2⟩

private theorem isProbabilityMeasure_dgVec {a : ℝ} (ha : 0 < a) (d : ℕ) : IsProbabilityMeasure (dgVec a d) := by
  have := isProbabilityMeasure_dgMeasure ha
  rw [dgVec]; infer_instance

private theorem isProbabilityMeasure_dgVecShift {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) :
    IsProbabilityMeasure (dgVecShift a D) := by
  have := isProbabilityMeasure_dgVec ha d
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 this

/-- Put a pair in the coordinates `i, j` of a vector. -/
private def glue {d : ℕ} (i j : Fin d) (z : (ℤ × ℤ) × (Fin d → ℤ)) : Fin d → ℤ :=
  fun k => if k = i then z.1.1 else if k = j then z.1.2 else z.2 k

private theorem map_glue {d : ℕ} {i j : Fin d} (hij : i ≠ j) (ρ : Fin d → Measure ℤ) (ρ' : Fin d → Measure ℤ)
    [∀ k, IsProbabilityMeasure (ρ k)] [∀ k, IsProbabilityMeasure (ρ' k)] (h : ∀ k, k ≠ i → k ≠ j → ρ' k = ρ k) :
    (((ρ i).prod (ρ j)).prod (Measure.pi ρ')).map (glue i j) = Measure.pi ρ := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  have pre : glue i j ⁻¹' (univ.pi S) = (S i ×ˢ S j) ×ˢ (univ.pi fun k => if k = i ∨ k = j then univ else S k) := by
    ext z
    simp only [glue, mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro hz
      refine ⟨⟨by simpa using hz i, by simpa [hij.symm] using hz j⟩, fun k => ?_⟩
      by_cases hk : k = i ∨ k = j
      · simp [hk]
      · have := hz k
        rw [not_or] at hk
        simpa [hk.1, hk.2] using this
    · rintro ⟨⟨h1, h2⟩, h3⟩ k
      by_cases hi : k = i
      · subst hi; simpa using h1
      by_cases hj : k = j
      · subst hj; simpa [hi] using h2
      · simpa [hi, hj] using h3 k
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete), pre, Measure.prod_prod,
    Measure.prod_prod, Measure.pi_pi]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ρ k (S k)) (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj,
    ← Finset.mul_prod_erase Finset.univ (fun k => ρ' k _) (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun k => ρ' k _) hj]
  simp only [true_or, or_true, ite_true, measure_univ, one_mul]
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hk
  rw [ite_eq_right (by tauto), h k hk.2.1 hk.1]

/-- **One block of two coordinates and the rest.** -/
private theorem symIndist_block {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j) {μ ν : ℝ}
    (h1 : SymIndist (Curve.gdp μ) ((dgMeasure a).prod (dgMeasure a))
      (((dgMeasure a).prod (dgMeasure a)).map fun z => z + (D i, D j)))
    (h2 : SymIndist (Curve.gdp ν) (dgVec a d) (dgVecShift a fun k => if k = i ∨ k = j then 0 else D k)) :
    SymIndist (Curve.gdp √(μ ^ 2 + ν ^ 2)) (dgVec a d) (dgVecShift a D) := by
  have := isProbabilityMeasure_dgMeasure ha
  have (n : ℤ) := isProbabilityMeasure_dgShift ha n
  have := isProbabilityMeasure_dgVec ha d
  have := isProbabilityMeasure_dgVecShift ha fun k => if k = i ∨ k = j then 0 else D k
  have e : ((dgMeasure a).prod (dgMeasure a)).map (fun z => z + (D i, D j)) = (dgShift a (D i)).prod (dgShift a (D j)) := by
    rw [dgShift, dgShift, Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  rw [e] at h1
  have h := (symIndist_gdp_prod h1 h2).map (measurable_of_countable (glue i j))
  rw [dgVec, map_glue hij (fun _ => dgMeasure a) (fun _ => dgMeasure a) (fun _ _ _ => rfl), dgVecShift_eq_pi ha,
    map_glue hij (fun k => dgShift a (D k)) _ (fun k hi hj => by simp [hi, hj]), ← dgVec, ← dgVecShift_eq_pi ha] at h
  exact h

/-! ### The induction on the number of coordinates that change -/

/-- The square of the norm splits into the block `i, j` and the rest. -/
private theorem sum_split {d : ℕ} (D : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j) :
    ∑ k, (D k : ℝ) ^ 2 = ((D i : ℝ) ^ 2 + (D j : ℝ) ^ 2) +
      ∑ k, (((if k = i ∨ k = j then 0 else D k : ℤ)) : ℝ) ^ 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ (fun k => (D k : ℝ) ^ 2) (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj,
    ← Finset.add_sum_erase Finset.univ (fun k => (((if k = i ∨ k = j then 0 else D k : ℤ)) : ℝ) ^ 2) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => (((if k = i ∨ k = j then 0 else D k : ℤ)) : ℝ) ^ 2) hj]
  have : ∑ k ∈ (Finset.univ.erase i).erase j, (((if k = i ∨ k = j then 0 else D k : ℤ)) : ℝ) ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (D k : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [ite_eq_right (by tauto)]
  rw [this]
  simp
  ring

/-- The numbers for a block of two coordinates and one smaller coordinate. -/
private theorem three_le {h P X : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hX : 0 ≤ X) (hXP : 2 * X ≤ P) :
    √((√P * h * (1 + 7 / 250 * h ^ 2)) ^ 2 + (√X * (h + h ^ 3 / 20)) ^ 2) ≤ √(P + X) * h * (1 + h ^ 2 / 28) := by
  rw [Real.sqrt_le_left (by positivity)]
  have e1 : (√P * h * (1 + 7 / 250 * h ^ 2)) ^ 2 = h ^ 2 * (P * (1 + 7 / 250 * h ^ 2) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have e2 : (√X * (h + h ^ 3 / 20)) ^ 2 = h ^ 2 * (X * (1 + h ^ 2 / 20) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hX]; ring
  have e3 : (√(P + X) * h * (1 + h ^ 2 / 28)) ^ 2 = h ^ 2 * ((P + X) * (1 + h ^ 2 / 28) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [e1, e2, e3, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  obtain ⟨H, hH⟩ : ∃ H, H = h ^ 2 := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have H1 : H ≤ 1 := by rw [hH]; nlinarith
  rw [← hH]
  have a : 0 ≤ (1 + H / 20) ^ 2 - (1 + H / 28) ^ 2 := by nlinarith [mul_nonneg H0 H0]
  have b : (1 + H / 20) ^ 2 - (1 + H / 28) ^ 2 ≤ 2 * ((1 + H / 28) ^ 2 - (1 + 7 / 250 * H) ^ 2) := by
    nlinarith [mul_nonneg H0 (sub_nonneg.2 H1)]
  have c := mul_le_mul_of_nonneg_left b (show 0 ≤ P / 2 by linarith)
  have e := mul_le_mul_of_nonneg_right (show X ≤ P / 2 by linarith) a
  linarith

/-- The arithmetic condition for all blocks of a vector with the norm at most `Δ`. -/
private def BlockCond (h : ℝ) (Δ : ℕ) : Prop := ∀ (n : ℕ) (c A B : ℤ), c ≠ 0 → A ≠ 0 → B ≠ 0 → IsCoprime A B →
  (n : ℤ) = A ^ 2 + B ^ 2 → c ^ 2 * n ≤ (Δ : ℤ) ^ 2 → dgWorstCond h n

private theorem block_of_cond {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {Δ : ℕ} (hΔ : Δ * h ≤ 2) (hc : BlockCond h Δ) {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ^ 2 + v ^ 2 ≤ (Δ : ℤ) ^ 2) :
    SymIndist (Curve.gdp (√((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * h * (1 + 7 / 250 * h ^ 2)))
      ((dgMeasure h).prod (dgMeasure h)) (((dgMeasure h).prod (dgMeasure h)).map fun z => z + (u, v)) := by
  refine dgWorst_symIndist_pair_of_cond hh h1 hu hv ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hh.le) hΔ
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast huv
  · rintro n - ⟨c, A, B, rfl, rfl, hAB, hA, hB, hn⟩
    refine hc n c A B (left_ne_zero_of_mul hu) hA hB hAB hn (le_of_eq_of_le ?_ huv)
    rw [hn]; ring

/-- Two coordinates and at most one smaller coordinate. -/
private theorem symIndist_few {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {Δ : ℕ} (hΔ : Δ * h ≤ 2) (hc : BlockCond h Δ) {d : ℕ}
    (D : Fin d → ℤ) (hD : ∑ k, (D k : ℝ) ^ 2 ≤ Δ ^ 2) {i j k : Fin d} (hij : i ≠ j) (hi : D i ≠ 0) (hj : D j ≠ 0) {x : ℤ}
    (hx : (fun k => if k = i ∨ k = j then 0 else D k) = Pi.single k x) (hx2 : 2 * (x : ℝ) ^ 2 ≤ (D i : ℝ) ^ 2 + (D j : ℝ) ^ 2) :
    SymIndist (Curve.gdp (√(∑ k, (D k : ℝ) ^ 2) * h * (1 + h ^ 2 / 28))) (dgVec h d) (dgVecShift h D) := by
  have s := sum_split D hij
  have sx : ∑ l, (((if l = i ∨ l = j then 0 else D l : ℤ)) : ℝ) ^ 2 = (x : ℝ) ^ 2 := by
    have (l : Fin d) : (if l = i ∨ l = j then 0 else D l) = (Pi.single k x : Fin d → ℤ) l := congrFun hx l
    simp_rw [this]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  have b := block_of_cond hh h1 hΔ hc hi hj (by
    have : (D i : ℝ) ^ 2 + (D j : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 2 := by
      have := sq_nonneg (x : ℝ)
      linarith
    exact_mod_cast this)
  have r := (symIndist_gdp_dgVecShift hh fun l => if l = i ∨ l = j then 0 else D l).mono (Curve.gdp_mono
    ((dgMuVec_le hh _).trans (mul_le_mul_of_nonneg_left (dgMuStar_le_add_cube hh h1) (Real.sqrt_nonneg _))))
  rw [sx] at s r
  refine (symIndist_block hh D hij b r).mono (Curve.gdp_mono ?_)
  rw [s]
  exact three_le hh h1 (sq_nonneg _) hx2

/-- **Two or more coordinates that change.** -/
private theorem symIndist_many {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {Δ : ℕ} (hΔ : Δ * h ≤ 2) (hc : BlockCond h Δ) {d : ℕ} (m : ℕ) :
    ∀ D : Fin d → ℤ, (Finset.univ.filter fun k => D k ≠ 0).card = m → 2 ≤ m → ∑ k, (D k : ℝ) ^ 2 ≤ Δ ^ 2 →
      SymIndist (Curve.gdp (√(∑ k, (D k : ℝ) ^ 2) * h * (1 + h ^ 2 / 28))) (dgVec h d) (dgVecShift h D) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hm h2 hD
    have mem (k : Fin d) : k ∈ (Finset.univ.filter fun k => D k ≠ 0) ↔ D k ≠ 0 := by simp
    obtain rfl | rfl | h4 : m = 2 ∨ m = 3 ∨ 4 ≤ m := by omega
    · obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.1 hm
      have hi : D i ≠ 0 := (mem i).1 (by rw [hs]; simp)
      have hj : D j ≠ 0 := (mem j).1 (by rw [hs]; simp)
      refine symIndist_few hh h1 hΔ hc D hD (k := i) (x := 0) hij hi hj ?_ (by
        have := sq_nonneg (D i : ℝ)
        have := sq_nonneg (D j : ℝ)
        push_cast; linarith)
      funext l
      rw [Pi.single_zero, Pi.zero_apply]
      split_ifs with hl
      · rfl
      · by_contra h0
        have := (mem l).2 h0
        rw [hs] at this
        simp at this
        exact hl this
    · obtain ⟨i, j, k, hij, hik, hjk, hs, ki, kj⟩ : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          (Finset.univ.filter fun k => D k ≠ 0) = {i, j, k} ∧ (D k : ℝ) ^ 2 ≤ (D i : ℝ) ^ 2 ∧ (D k : ℝ) ^ 2 ≤ (D j : ℝ) ^ 2 := by
        obtain ⟨i, j, k, hij, hik, hjk, hs⟩ := Finset.card_eq_three.1 hm
        rcases le_total ((D k : ℝ) ^ 2) ((D i : ℝ) ^ 2) with a | a <;>
        rcases le_total ((D k : ℝ) ^ 2) ((D j : ℝ) ^ 2) with b | b <;>
        rcases le_total ((D i : ℝ) ^ 2) ((D j : ℝ) ^ 2) with c | c
        · exact ⟨i, j, k, hij, hik, hjk, hs, a, b⟩
        · exact ⟨i, j, k, hij, hik, hjk, hs, a, b⟩
        · exact ⟨i, k, j, hik, hij, hjk.symm, by rw [hs]; ext; simp; tauto, b.trans a, b⟩
        · exact ⟨i, k, j, hik, hij, hjk.symm, by rw [hs]; ext; simp; tauto, c, b⟩
        · exact ⟨j, k, i, hjk, hij.symm, hik.symm, by rw [hs]; ext; simp; tauto, c, a⟩
        · exact ⟨j, k, i, hjk, hij.symm, hik.symm, by rw [hs]; ext; simp; tauto, a.trans b, a⟩
        · exact ⟨j, k, i, hjk, hij.symm, hik.symm, by rw [hs]; ext; simp; tauto, c, a⟩
        · exact ⟨i, k, j, hik, hij, hjk.symm, by rw [hs]; ext; simp; tauto, c, b⟩
      have hi : D i ≠ 0 := (mem i).1 (by rw [hs]; simp)
      have hj : D j ≠ 0 := (mem j).1 (by rw [hs]; simp)
      refine symIndist_few hh h1 hΔ hc D hD (k := k) (x := D k) hij hi hj ?_ (by linarith)
      funext l
      by_cases hl : l = i ∨ l = j
      · have : l ≠ k := by rintro rfl; rcases hl with e | e; exacts [hik e.symm, hjk e.symm]
        simp [hl, this]
      · by_cases hk : l = k
        · subst hk; simp [hl]
        · have h0 : D l = 0 := by
            by_contra h0
            have := (mem l).2 h0
            rw [hs] at this
            simp at this
            tauto
          simp [hl, hk, h0]
    · obtain ⟨i, hi', j, hj', hij⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.filter fun k => D k ≠ 0).card by omega)
      have hi := (mem i).1 hi'
      have hj := (mem j).1 hj'
      have s := sum_split D hij
      have p1 := sq_nonneg (D i : ℝ)
      have p2 := sq_nonneg (D j : ℝ)
      have p3 : 0 ≤ ∑ k, (((if k = i ∨ k = j then 0 else D k : ℤ)) : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcard : (Finset.univ.filter fun k => (if k = i ∨ k = j then 0 else D k) ≠ 0).card = m - 2 := by
        have : (Finset.univ.filter fun k => (if k = i ∨ k = j then 0 else D k) ≠ 0) =
            ((Finset.univ.filter fun k => D k ≠ 0).erase i).erase j := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases a : l = i <;> by_cases b : l = j <;> simp [a, b]
        rw [this, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, hj'⟩), Finset.card_erase_of_mem hi', hm]
        omega
      have r := ih (m - 2) (by omega) (fun k => if k = i ∨ k = j then 0 else D k) hcard (by omega) (by linarith)
      have b := block_of_cond hh h1 hΔ hc hi hj (by
        have : (D i : ℝ) ^ 2 + (D j : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 2 := by linarith
        exact_mod_cast this)
      refine (symIndist_block hh D hij b r).mono (Curve.gdp_mono ?_)
      rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by linarith), Real.sq_sqrt p3, Real.sq_sqrt (by linarith), s]
      have : (1 + 7 / 250 * h ^ 2) ^ 2 ≤ (1 + h ^ 2 / 28) ^ 2 := by
        have := sq_nonneg h
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ ((D i : ℝ) ^ 2 + (D j : ℝ) ^ 2) * h ^ 2 by positivity)
      linarith

/-- The conditions on `h = 1 / σ` and `Δ` that the proof uses. -/
private structure Range (h : ℝ) (Δ : ℕ) : Prop where
  pos : 0 < h
  le_one : h ≤ 1
  one_le : 1 ≤ Δ
  mul_le : Δ * h ≤ 2
  low : Δ * h * (1 + h ^ 2 / 28) < dgMuShift h Δ
  block : BlockCond h Δ

private theorem eq_single_of_natAbs {Δ d : ℕ} {D : Fin d → ℤ} (hD : ∑ k, (D k) ^ 2 ≤ (Δ : ℤ) ^ 2) {i : Fin d}
    (hi : (D i).natAbs = Δ) : D = Pi.single i (D i) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  rw [Pi.single_eq_of_ne hk]
  have h1 : D i ^ 2 + D k ^ 2 ≤ ∑ k, (D k) ^ 2 := by
    rw [← Finset.sum_pair (f := fun k => D k ^ 2) (Ne.symm hk)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 : D i ^ 2 = (Δ : ℤ) ^ 2 := by rw [← hi, Int.natAbs_sq]
  have h3 : D k ^ 2 ≤ 0 := by linarith
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))

/-- A direction that is not `± Δ e i` has a strictly smaller parameter. -/
private theorem exists_lt {h : ℝ} {Δ : ℕ} (R : Range h Δ) {d : ℕ} (D : Fin d → ℤ) (hD : ∑ k, (D k) ^ 2 ≤ (Δ : ℤ) ^ 2)
    (hne : ∀ i, (D i).natAbs ≠ Δ) :
    ∃ μ, 0 ≤ μ ∧ μ < dgMuShift h Δ ∧ SymIndist (Curve.gdp μ) (dgVec h d) (dgVecShift h D) := by
  have hh := R.pos
  have hDR : ∑ k, (D k : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 2 := by exact_mod_cast hD
  by_cases h2 : 2 ≤ (Finset.univ.filter fun k => D k ≠ 0).card
  · refine ⟨_, by positivity, lt_of_le_of_lt ?_ R.low, symIndist_many hh R.le_one R.mul_le R.block _ D rfl h2 hDR⟩
    have : √(∑ k, (D k : ℝ) ^ 2) ≤ Δ := Real.sqrt_le_iff.2 ⟨Δ.cast_nonneg, hDR⟩
    gcongr
  by_cases h0 : ∃ i, D i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    have e : D = Pi.single i (D i) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      rw [Pi.single_eq_of_ne hk]
      by_contra hk0
      exact h2 (Finset.one_lt_card.2 ⟨k, by simpa using hk0, i, by simpa using hi, hk⟩)
    have hlt : (D i).natAbs < Δ := by
      refine lt_of_le_of_ne ?_ (hne i)
      have a : D i ^ 2 ≤ (Δ : ℤ) ^ 2 :=
        (Finset.single_le_sum (f := fun k => D k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hD
      have b := sq_le_sq.1 a
      rw [Nat.abs_cast, Int.abs_eq_natAbs] at b
      omega
    refine ⟨dgMuShift h (D i).natAbs, muShift_nonneg hh _, dgMuShift_strictMono hh hlt, ?_⟩
    rw [e, Pi.single_eq_same]
    exact (symIndist_gdp_dgVecShift_single_iff hh (muShift_nonneg hh _) i hi).2 le_rfl
  · push Not at h0
    refine ⟨0, le_rfl, lt_of_le_of_lt (by have := hh.le; positivity) R.low, ?_⟩
    refine (symIndist_gdp_dgVecShift hh D).mono (Curve.gdp_mono ((dgMuVec_le hh D).trans (le_of_eq ?_)))
    simp [h0]

private theorem gdp_of_range {h : ℝ} {Δ : ℕ} (R : Range h Δ) {d : ℕ} (D : Fin d → ℤ) (hD : ∑ k, (D k) ^ 2 ≤ (Δ : ℤ) ^ 2) :
    SymIndist (Curve.gdp (dgMuShift h Δ)) (dgVec h d) (dgVecShift h D) := by
  by_cases hne : ∀ i, (D i).natAbs ≠ Δ
  · obtain ⟨μ, -, h2, h3⟩ := exists_lt R D hD hne
    exact h3.mono (Curve.gdp_mono h2.le)
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have h0 : D i ≠ 0 := by
      have := R.one_le
      intro h0
      rw [h0] at hi
      simp at hi
      omega
    rw [eq_single_of_natAbs hD hi]
    exact (symIndist_gdp_dgVecShift_single_iff R.pos (muShift_nonneg R.pos _) i h0).2 (by rw [hi])

private theorem isLeast_of_range {h : ℝ} {Δ : ℕ} (R : Range h Δ) {d : ℕ} (hd : 0 < d) :
    IsLeast {μ : ℝ | 0 ≤ μ ∧ ∀ D : Fin d → ℤ, ∑ i, (D i) ^ 2 ≤ (Δ : ℤ) ^ 2 →
      SymIndist (Curve.gdp μ) (dgVec h d) (dgVecShift h D)} (dgMuShift h Δ) := by
  refine ⟨⟨muShift_nonneg R.pos _, fun D hD => gdp_of_range R D hD⟩, fun μ hμ => ?_⟩
  have hΔ := R.one_le
  have := hμ.2 (Pi.single ⟨0, hd⟩ (Δ : ℤ)) (by
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro l _ hl; simp [hl]
    · simp)
  simpa using (symIndist_gdp_dgVecShift_single_iff R.pos hμ.1 _ (by omega)).1 this

private theorem range_general {σ : ℝ} {Δ : ℕ} (hΔ : 1 ≤ Δ) (hσ : Δ * √(1 + Real.log Δ / 9) ≤ σ) : Range (1 / σ) Δ := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hl : 0 ≤ Real.log Δ := Real.log_nonneg hΔ1
  have s1 : 1 ≤ √(1 + Real.log Δ / 9) := Real.one_le_sqrt.2 (by linarith)
  have hs : (Δ : ℝ) ≤ σ := le_trans (le_mul_of_one_le_right (by linarith) s1) hσ
  have hσ0 : 0 < σ := by linarith
  have hh : 0 < 1 / σ := by positivity
  have h1 : 1 / σ ≤ 1 := by rw [div_le_one hσ0]; linarith
  have hm : Δ * (1 / σ) ≤ 1 := by rw [mul_one_div, div_le_one hσ0]; exact hs
  refine ⟨hh, h1, hΔ, by linarith, mul_add_cube_lt_dgMuShift hh h1 hΔ (Or.inr ?_), fun n c A B hc hA hB _ hn hcn => ?_⟩
  · have a : ((Δ / 2 : ℕ) : ℝ) ≤ Δ / 2 := Nat.cast_div_le
    have b : ((Δ / 2 : ℕ) : ℝ) * (1 / σ) ≤ 1 / 2 := by
      calc _ ≤ (Δ : ℝ) / 2 * (1 / σ) := by gcongr
        _ ≤ _ := by linarith
    calc _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) b 2
      _ ≤ _ := by norm_num
  · have c1 : 0 < c ^ 2 := by positivity
    have a1 : 0 < A ^ 2 := by positivity
    have b1 : 0 < B ^ 2 := by positivity
    refine cond_general hh hΔ (by zify; linarith) (by zify; nlinarith) (by rwa [one_div_one_div])

private theorem range_two {σ : ℝ} (hσ : 1 ≤ σ) : Range (1 / σ) 2 := by
  have hh : 0 < 1 / σ := by positivity
  have h1 : 1 / σ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine ⟨hh, h1, by norm_num, by push_cast; linarith, mul_add_cube_lt_dgMuShift hh h1 (by norm_num) (Or.inl rfl),
    fun n c A B hc hA hB _ hn hcn => ?_⟩
  have c1 : 0 < c ^ 2 := by positivity
  have a1 : 0 < A ^ 2 := by positivity
  have b1 : 0 < B ^ 2 := by positivity
  have n4 : A ^ 2 + B ^ 2 ≤ 4 := by push_cast at hcn; nlinarith
  have : -1 ≤ A := by nlinarith
  have : A ≤ 1 := by nlinarith
  have : -1 ≤ B := by nlinarith
  have : B ≤ 1 := by nlinarith
  have : n = 2 := by
    interval_cases A <;> interval_cases B <;> omega
  subst this
  exact cond_two hh h1

private theorem range_three {σ : ℝ} (hσ : 3 / 2 ≤ σ) : Range (1 / σ) 3 := by
  have hσ0 : 0 < σ := by linarith
  have hh : 0 < 1 / σ := by positivity
  have h1 : 1 / σ ≤ 2 / 3 := by rw [div_le_iff₀ hσ0]; linarith
  refine ⟨hh, by linarith, by norm_num, by push_cast; linarith, mul_add_cube_lt_dgMuShift hh (by linarith) (by norm_num) (Or.inr ?_),
    fun n c A B hc hA hB hAB hn hcn => ?_⟩
  · norm_num only [Nat.cast_one, one_mul]
    nlinarith
  have c1 : 0 < c ^ 2 := by positivity
  have a1 : 0 < A ^ 2 := by positivity
  have b1 : 0 < B ^ 2 := by positivity
  have n9 : A ^ 2 + B ^ 2 ≤ 9 := by push_cast at hcn; nlinarith
  have : -2 ≤ A := by nlinarith
  have : A ≤ 2 := by nlinarith
  have : -2 ≤ B := by nlinarith
  have : B ≤ 2 := by nlinarith
  rw [Int.isCoprime_iff_gcd_eq_one] at hAB
  have : n = 2 ∨ n = 5 := by
    interval_cases A <;> interval_cases B <;> first | omega | simp_all
  rcases this with rfl | rfl
  · exact cond_two hh (by linarith)
  · exact cond_five hh h1

/-! ### The theorems -/

/-- **The upper bound.** Let `Δ ≥ 1` be an integer and `σ ≥ Δ √(1 + (log Δ) / 9)`. For each integer shift `D` with `‖D‖₂ ≤ Δ`, in
each dimension, the pair `(X, X + D)` is `μ(Δ)`-GDP in both directions. `μ(Δ) = dgMuShift (1 / σ) Δ` is the scalar value. -/
theorem dgWorst_symIndist {σ : ℝ} {Δ : ℕ} (hΔ : 1 ≤ Δ) (hσ : Δ * √(1 + Real.log Δ / 9) ≤ σ) {d : ℕ}
    (D : Fin d → ℤ) (hD : ∑ i, (D i) ^ 2 ≤ (Δ : ℤ) ^ 2) :
    SymIndist (Curve.gdp (dgMuShift (1 / σ) Δ)) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D) :=
  gdp_of_range (range_general hΔ hσ) D hD

/-- **The exact worst value.** In the same range, `μ(Δ)` is the smallest GDP parameter that is valid for all integer shifts `D`
with `‖D‖₂ ≤ Δ`. The shift by `Δ` in one coordinate attains it. -/
theorem dgWorst_isLeast {σ : ℝ} {Δ : ℕ} (hΔ : 1 ≤ Δ) (hσ : Δ * √(1 + Real.log Δ / 9) ≤ σ) {d : ℕ} (hd : 0 < d) :
    IsLeast {μ : ℝ | 0 ≤ μ ∧ ∀ D : Fin d → ℤ, ∑ i, (D i) ^ 2 ≤ (Δ : ℤ) ^ 2 →
      SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D)} (dgMuShift (1 / σ) Δ) :=
  isLeast_of_range (range_general hΔ hσ) hd

/-- **The axis directions are the only worst directions.** Each other shift in the ball has a strictly smaller parameter. -/
theorem dgWorst_exists_lt {σ : ℝ} {Δ : ℕ} (hΔ : 1 ≤ Δ) (hσ : Δ * √(1 + Real.log Δ / 9) ≤ σ) {d : ℕ}
    (D : Fin d → ℤ) (hD : ∑ i, (D i) ^ 2 ≤ (Δ : ℤ) ^ 2)
    (hne : ∀ i, D ≠ Pi.single i (Δ : ℤ) ∧ D ≠ Pi.single i (-(Δ : ℤ))) :
    ∃ μ, 0 ≤ μ ∧ μ < dgMuShift (1 / σ) Δ ∧ SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D) := by
  refine exists_lt (range_general hΔ hσ) D hD fun i hi => ?_
  have e := eq_single_of_natAbs hD hi
  rcases Int.natAbs_eq_iff.1 hi with h | h <;> rw [h] at e
  exacts [(hne i).1 e, (hne i).2 e]

/-- The same in the smaller range `σ ≥ 2 Δ √(1 + log Δ)`. -/
theorem dgWorst_isLeast_of_two_mul {σ : ℝ} {Δ : ℕ} (hΔ : 1 ≤ Δ) (hσ : 2 * Δ * √(1 + Real.log Δ) ≤ σ) {d : ℕ} (hd : 0 < d) :
    IsLeast {μ : ℝ | 0 ≤ μ ∧ ∀ D : Fin d → ℤ, ∑ i, (D i) ^ 2 ≤ (Δ : ℤ) ^ 2 →
      SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D)} (dgMuShift (1 / σ) Δ) := by
  refine dgWorst_isLeast hΔ (le_trans ?_ hσ) hd
  have hl : 0 ≤ Real.log Δ := Real.log_nonneg (by exact_mod_cast hΔ)
  have : √(1 + Real.log Δ / 9) ≤ √(1 + Real.log Δ) := Real.sqrt_le_sqrt (by linarith)
  calc Δ * √(1 + Real.log Δ / 9) ≤ Δ * √(1 + Real.log Δ) := by gcongr
    _ ≤ 2 * Δ * √(1 + Real.log Δ) := by
      have : 0 ≤ Δ * √(1 + Real.log Δ) := by positivity
      linarith

/-- **Sensitivity `2`:** for each `σ ≥ 1` the exact worst value is `μ(2)`. -/
theorem dgWorst_isLeast_two {σ : ℝ} (hσ : 1 ≤ σ) {d : ℕ} (hd : 0 < d) :
    IsLeast {μ : ℝ | 0 ≤ μ ∧ ∀ D : Fin d → ℤ, ∑ i, (D i) ^ 2 ≤ 2 ^ 2 →
      SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D)} (dgMuShift (1 / σ) 2) :=
  isLeast_of_range (range_two hσ) hd

/-- **Sensitivity `3`:** for each `σ ≥ 3 / 2` the exact worst value is `μ(3)`. -/
theorem dgWorst_isLeast_three {σ : ℝ} (hσ : 3 / 2 ≤ σ) {d : ℕ} (hd : 0 < d) :
    IsLeast {μ : ℝ | 0 ≤ μ ∧ ∀ D : Fin d → ℤ, ∑ i, (D i) ^ 2 ≤ 3 ^ 2 →
      SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D)} (dgMuShift (1 / σ) 3) :=
  isLeast_of_range (range_three hσ) hd

end DPLean
