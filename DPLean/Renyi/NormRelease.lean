import DPLean.Renyi.Basic
import DPLean.Core.GaussianMulti
import DPLean.Correlated.SamplerOrder

/-!
# Release of the norm of a Gaussian vector: the local Rényi multiplier holds globally exactly up to order 2

For every dimension `d ≥ 2`, the exact local Rényi multiplier for the release of the norm is a bound for all pairs of mean vectors
exactly at the orders `1 < α ≤ 2`. This answers one precise reading of an open question in a published paper. It does not show a failure
of a printed theorem.

## The setting

Source: Pierquin, Bellet, Tommasi, Boussard, "Privacy Amplification Persists under Unlimited Synthetic Data Release",
arXiv 2602.04895v2 (27 November 2026, NeurIPS 2026). A linear model has a Gaussian output `V = v + N`, where `v` is a `d × k` matrix and
`N` has independent standard normal entries. The paper releases `Z V`, where `Z` has independent standard normal entries and is
independent of `V`. For a number of synthetic records that grows without limit, Proposition 4.2 of the paper identifies the limit of the
Rényi divergence with that of the release of `Vᵀ V`. The release of `V` itself has Rényi divergence `α Δ² / 2`, where `Δ = ‖v - w‖` is
the Frobenius norm. The divergence for `Vᵀ V` is at most this value.

Modelling choices of this file:
* `k = 1` (one column) and noise scale `1`. Then `Vᵀ V = ‖v + N‖²`.
* The file uses the norm `‖v + N‖` and not its square. The square is a one-to-one map on `[0, ∞)`, so the Rényi divergence is the same.
  This last remark is not a Lean theorem here.
* `normLaw v` is the law of `‖v + N‖`, with `N` from `isoGaussian` (scale `1`). `R = max ‖v‖ ‖w‖`.
* `RenyiLE α ε P Q` says `D_α (P ‖ Q) ≤ ε`, through the moment of the density ratio.

What the paper has: for `d ≥ 2` and a fixed order `α > 1`, Theorem 5.2 bounds the amplification factor by
`2 R² / (2 R² + d - 1) + o(1)` for `Δ → 0`. Theorem 5.3 gives a global bound with the square root of this multiplier. Section 7 asks whether the paper's comparison criterion (Proposition 3.2) "can be
improved to recover the local rates globally".

The reading that this file settles: is the EXACT local multiplier a bound for all pairs `v`, `w`, that is,
`D_α (P_v ‖ P_w) ≤ (α Δ² / 2) * 2 R² / (2 R² + d - 1)`? The printed question is broader: it is about an improvement of a criterion, and
a bound with the rate `1 / d` and another constant is also of interest. The file does not settle the broader question. It is about
one-column parameters and about the multiplier without the `o(1)` term.
Theorems 5.1, 5.2 and 5.3 of the paper stay valid.

## The results

* `renyiLE_normLaw_iff`: for each `d ≥ 2` and `α > 1`, the exact local multiplier is a bound for all `v`, `w` if and only if `α ≤ 2`.
* `renyiLE_normLaw`: the positive part, `1 < α ≤ 2`, all `v`, `w`.
* `renyiLE_normLaw_of_norm_le`: if `‖v‖ ≤ ‖w‖`, the bound for `D_α (P_v ‖ P_w)` holds for each order `α > 1`.
* `exists_not_renyiLE_normLaw`: for each `α > 2`, `d ≥ 2` and each direction there are finite norms `a > b > 0` that violate the bound.
* `not_renyiLE_normLaw3_of_two_lt`: for `d = 3`, `α > 2` and each `b ≥ 2 α³ / ((α - 1) (α - 2))`, the parallel mean vectors
  `(b + 1) e₁` and `b e₁` (so `Δ = 1`) violate it, in the direction from the larger norm to the smaller norm.
* `not_renyiLE_normLaw3`, `not_renyiLE_normLaw_three_two`: the example `d = 3`, `α = 4`, `v = 3 e₁`, `w = 2 e₁`. The bound is `9 / 5`.
  The fourth moment is above `e⁶ * 16 / 27 > e^(27 / 5)` (`moment_three_two`, `exp_lt_moment_bound`). The numerical value of the
  divergence is `1.825583988...` (a script, not a Lean theorem).
* `normLaw_three`: for `d = 3` and a mean vector of norm `a > 0` the law of the norm has the density
  `(r / a) (φ(r - a) - φ(r + a))` on `r > 0`, where `φ` is the standard normal density. This identification is
  proved here, and with it the normalisation (`normLaw3_isProbabilityMeasure`, `integral_normDensity`).
* `momentLower_lt`: a strict lower bound in closed form for the moment, `d = 3`, all `a > b > 0`, `α > 1`.

## The proof

*Dimension 3, lower bound.* For each `r > 0`, `x ↦ log (1 - e^(-2 r x))` is strictly concave on `x > 0`, and `α a = m + (α - 1) b` with `m = α a - (α - 1) b`. So
`p_a^α p_b^(1 - α)` is above a constant times `p_m`, and `p_m` has integral one.

*Each dimension, orders above 2.* Hölder's inequality with the test function `e^((α - 1)(a - b) r)` bounds the moment from below by two
exponential moments of the norm. For `a = (1 + x) t`, `b = t` and `t → ∞` both have a limit after normalisation (a shift of the normal
law and dominated convergence; no density of the norm is necessary). The limit violates the bound for small `x`, because
`log (1 + α x) - α log (1 + x) + α (α - 1) x² / (2 (1 + x)²) = α (α - 1) (α - 2) x³ / 3 + O(x⁴)`.

*Orders at most 2.* For a bounded measurable function `L` of the norm, put `x(s) = α a - (α - 1) b - (α - 1)(a - b) s` and
`φ(s) = log (E e^(s L(‖x(s) e₁ + N‖))) / s`. Then `x(1) = a` and `x(α / (α - 1)) = b`. The rotation invariance permits the
replacement of the score in `φ'` by a quadratic function of `N`; Jensen's inequality then bounds `φ'` from below by an explicit function.
The integral over `s` gives the bound for all these functions `L`, and duality gives the bound for the moment. The condition `α ≤ 2` is used
only for `‖w‖ < ‖v‖`, in the last polynomial inequality.

## Limits

* One column (`k = 1`) only. The theorems do not cover Gram matrices with `k ≥ 2`.
* The proof for `d ≥ 2`, `α > 2` gives no explicit norms, except for `d = 3`.
* The bound at orders at most 2 is not strict in the Lean statements. The review has a paper proof of strictness for `d ≥ 2`,
  `1 < α ≤ 2` and two different norms (`reviews/codex_scan8_fresh_check.md`, Section 1.6). It is not in Lean.
* The review of this question also has these findings, with paper proofs. They are NOT in Lean: the positive part for Gram matrices with
  each `k`; a global bound of size `O(1 / d)` for fixed `R`, `Δ` and `α > 1`; an example which shows that the hypotheses of the general
  criterion alone permit a square-root dependence; the limit of the amplification factor for `α → ∞` with fixed norms of two parallel
  mean vectors. So the failure above order 2 does not exclude a global `O(1 / d)` bound with another constant.

## Earlier work

The local bound and the weaker global bound are in the source paper. The review read one work that cites it, "Privacy and Release Size in
Synthetic Data: Optimal Disclosure Power" (arXiv 2612.18601v1, 9 December 2026), and found no order threshold there. We did not find the
threshold at order 2, the counterexample or the global bound for `1 < α ≤ 2` in the sources that we searched.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open private pi_gaussianReal_eq_withDensity from DPLean.Correlated.SamplerOrder

namespace DPLean

/-! ### The explicit law in dimension 3 -/

/-- The density `p_a(r) = 1_{r > 0} (r / a) (φ(r - a) - φ(r + a))`, where `φ` is the standard normal density. For `a > 0` this is the
density of `‖a e₁ + N‖` in dimension 3 (`normLaw_three`). -/
noncomputable def normDensity (a r : ℝ) : ℝ :=
  if 0 < r then r / a * (gaussianPDFReal 0 1 (r - a) - gaussianPDFReal 0 1 (r + a)) else 0

/-- The probability measure `P_a` on the real line with density `normDensity a` (for `a > 0`). -/
noncomputable def normLaw3 (a : ℝ) : Measure ℝ :=
  volume.withDensity fun r => ENNReal.ofReal (normDensity a r)

private lemma measurable_normDensity (a : ℝ) : Measurable (normDensity a) := by
  unfold normDensity
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma normDensity_of_pos (a : ℝ) {r : ℝ} (hr : 0 < r) : normDensity a r =
    r / a * (√(2 * Real.pi))⁻¹ * Real.exp (-(r - a) ^ 2 / 2) * (1 - Real.exp (-(2 * r * a))) := by
  have h : Real.exp (-(r + a) ^ 2 / 2) =
      Real.exp (-(r - a) ^ 2 / 2) * Real.exp (-(2 * r * a)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [normDensity, hr, ite_true, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, h]
  ring

private lemma normDensity_of_nonpos (a : ℝ) {r : ℝ} (hr : ¬ 0 < r) : normDensity a r = 0 := by
  simp [normDensity, hr]

private lemma one_sub_exp_pos {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    0 < 1 - Real.exp (-(2 * r * a)) := by
  have : Real.exp (-(2 * r * a)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by have := mul_pos hr ha; linarith)
  linarith

private lemma normDensity_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : 0 < normDensity a r := by
  rw [normDensity_of_pos a hr]
  have := one_sub_exp_pos hr ha
  positivity

private lemma normDensity_nonneg {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 ≤ normDensity a r := by
  by_cases hr : 0 < r
  · exact (normDensity_pos ha hr).le
  · rw [normDensity_of_nonpos a hr]

/-- Concavity of `x ↦ log (1 - e^(-2 r x))`, in multiplicative form. -/
private lemma concave_factor {α b m r : ℝ} (hα : 1 < α) (hb : 0 < b) (hm : 0 < m) (hbm : b ≠ m)
    (hr : 0 < r) {a : ℝ} (ha : α * a = m + (α - 1) * b) :
    (1 - Real.exp (-(2 * r * m))) * (1 - Real.exp (-(2 * r * b))) ^ (α - 1) <
      (1 - Real.exp (-(2 * r * a))) ^ α := by
  have hα0 : 0 < α := by linarith
  have h1 := one_sub_exp_pos hr hm
  have h2 := one_sub_exp_pos hr hb
  have hw : 1 / α + (α - 1) / α = 1 := by field_simp; ring
  have hc := strictConvexOn_exp.2 (Set.mem_univ (-(2 * r * m))) (Set.mem_univ (-(2 * r * b)))
    (by intro h; apply hbm; have : r * m = r * b := by linarith
        exact (mul_left_cancel₀ hr.ne' this).symm)
    (by positivity : 0 < 1 / α) (div_pos (by linarith) hα0) hw
  have ha' : 1 / α * -(2 * r * m) + (α - 1) / α * -(2 * r * b) = -(2 * r * a) := by
    field_simp; linear_combination ha
  simp only [smul_eq_mul] at hc
  rw [ha'] at hc
  have hg := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / α)
    (div_pos (by linarith) hα0).le h1.le h2.le hw
  have hlt : (1 - Real.exp (-(2 * r * m))) ^ (1 / α) *
      (1 - Real.exp (-(2 * r * b))) ^ ((α - 1) / α) < 1 - Real.exp (-(2 * r * a)) := by
    refine hg.trans_lt ?_
    have : 1 / α * (1 - Real.exp (-(2 * r * m))) + (α - 1) / α * (1 - Real.exp (-(2 * r * b))) =
        1 - (1 / α * Real.exp (-(2 * r * m)) + (α - 1) / α * Real.exp (-(2 * r * b))) := by
      linear_combination hw
    linarith
  have := Real.rpow_lt_rpow (by positivity) hlt hα0
  rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le,
    one_div_mul_cancel hα0.ne', div_mul_cancel₀ _ hα0.ne', Real.rpow_one] at this

/-- The constant of the lower bound for the Rényi moment in dimension 3:
`e^(α (α - 1) (a - b)² / 2) * m b^(α - 1) / a^α` with `m = α a - (α - 1) b`. -/
noncomputable def momentLower (α a b : ℝ) : ℝ :=
  Real.exp (α * (α - 1) * (a - b) ^ 2 / 2) * ((α * a - (α - 1) * b) * b ^ (α - 1) / a ^ α)

/-- The pointwise inequality `p_a^α p_b^(1 - α) > momentLower α a b * p_m` with `m = α a - (α - 1) b`. -/
private lemma pointwise_lower {α a b r : ℝ} (hα : 1 < α) (hb : 0 < b) (hab : b < a) (hr : 0 < r) :
    momentLower α a b * normDensity (α * a - (α - 1) * b) r <
      (normDensity a r / normDensity b r) ^ α * normDensity b r := by
  have ha : 0 < a := hb.trans hab
  set m := α * a - (α - 1) * b with hm
  have hm0 : b < m := by rw [hm]; nlinarith
  have hm1 : 0 < m := hb.trans hm0
  have hc := concave_factor hα hb hm1 hm0.ne hr (a := a) (by rw [hm]; ring)
  have h1 := one_sub_exp_pos hr hm1
  have h2 := one_sub_exp_pos hr hb
  have h3 := one_sub_exp_pos hr ha
  have hpb := normDensity_pos hb hr
  have hpa := normDensity_pos ha hr
  set K : ℝ := r * (√(2 * Real.pi))⁻¹ with hK
  have hK0 : 0 < K := by positivity
  have e : (normDensity a r / normDensity b r) ^ α * normDensity b r =
      momentLower α a b * (K / m * Real.exp (-(r - m) ^ 2 / 2)) *
        ((1 - Real.exp (-(2 * r * a))) ^ α / (1 - Real.exp (-(2 * r * b))) ^ (α - 1)) := by
    have hl : Real.exp (Real.log (normDensity a r) * α - Real.log (normDensity b r) * (α - 1)) =
        (normDensity a r / normDensity b r) ^ α * normDensity b r := by
      rw [Real.div_rpow hpa.le hpb.le, Real.rpow_def_of_pos hpa, Real.rpow_def_of_pos hpb, div_eq_mul_inv,
        ← Real.exp_neg]
      conv_rhs => rw [← Real.exp_add]; arg 2; rw [← Real.exp_log hpb]
      rw [← Real.exp_add]; congr 1; ring
    rw [← hl, momentLower, Real.rpow_def_of_pos h3, Real.rpow_def_of_pos h2, Real.rpow_def_of_pos ha,
      Real.rpow_def_of_pos hb, ← hm]
    have la : Real.log (normDensity a r) = Real.log K - Real.log a + -(r - a) ^ 2 / 2 +
        Real.log (1 - Real.exp (-(2 * r * a))) := by
      rw [normDensity_of_pos a hr, show r / a * (√(2 * Real.pi))⁻¹ = K / a by rw [hK]; ring,
        Real.log_mul (by positivity) h3.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_div hK0.ne' ha.ne', Real.log_exp]
    have lb : Real.log (normDensity b r) = Real.log K - Real.log b + -(r - b) ^ 2 / 2 +
        Real.log (1 - Real.exp (-(2 * r * b))) := by
      rw [normDensity_of_pos b hr, show r / b * (√(2 * Real.pi))⁻¹ = K / b by rw [hK]; ring,
        Real.log_mul (by positivity) h2.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_div hK0.ne' hb.ne', Real.log_exp]
    rw [la, lb]
    have hsplit : ∀ A B C D E F G : ℝ, Real.exp A * (m * Real.exp B / Real.exp C) *
        (K / m * Real.exp D) * (Real.exp E / Real.exp F) =
        Real.exp (A + B - C + Real.log K + D + E - F) := by
      intro A B C D E F G
      rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_log hK0]
      field_simp
    rw [hsplit _ _ _ _ _ _ 0]
    congr 1
    rw [hm]; ring
  rw [e, normDensity_of_pos m hr, show r / m * (√(2 * Real.pi))⁻¹ = K / m by rw [hK]; ring, ← mul_assoc]
  have hML : 0 < momentLower α a b := by unfold momentLower; rw [← hm]; positivity
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [lt_div_iff₀ (by positivity)]
  exact hc


/-! ### The law of the norm of a shifted normal vector -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The law of the norm `‖w + N‖`, where `N` is a standard normal vector. -/
noncomputable def normLaw (w : E) : Measure ℝ := (isoGaussian E 1).map fun z => ‖w + z‖

instance normLaw_isProbabilityMeasure (w : E) : IsProbabilityMeasure (normLaw w) := by
  unfold normLaw
  infer_instance

omit [BorelSpace E] in
private lemma isoGaussian_one : isoGaussian E 1 = stdGaussian E := by
  simp [isoGaussian]

/-- The radial integral over the plane, with the norm `√(X² + y² + z²)` as the new variable. -/
private lemma lintegral_plane {g : ℝ → ℝ≥0∞} (hg : Measurable g) (X : ℝ) :
    ∫⁻ p : ℝ × ℝ, g √(X ^ 2 + (p.1 ^ 2 + p.2 ^ 2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫⁻ r in Set.Ioi |X|, ENNReal.ofReal (r * Real.exp (-(r ^ 2 - X ^ 2) / 2)) * g r := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity (measurable_gaussianPDF _ _)
    (measurable_gaussianPDF _ _), ← Measure.volume_eq_prod,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_comp_polarCoord_symm]
  have h1 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      ((fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) *
        fun p : ℝ × ℝ => g √(X ^ 2 + (p.1 ^ 2 + p.2 ^ 2))) (polarCoord.symm p) =
      ENNReal.ofReal (p.1 * ((2 * Real.pi)⁻¹ * Real.exp (-p.1 ^ 2 / 2))) * g √(X ^ 2 + p.1 ^ 2) *
        1 := by
    intro p hp
    have hp1 : 0 < p.1 := by simpa [polarCoord_target] using hp.1
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
    simp only [polarCoord_symm_apply, Pi.mul_apply, smul_eq_mul, mul_one, hsq]
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← mul_assoc,
      ← ENNReal.ofReal_mul hp1.le]
    congr 3
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [← this, show -p.1 ^ 2 / 2 = -(p.1 * Real.cos p.2) ^ 2 / 2 + -(p.1 * Real.sin p.2) ^ 2 / 2 by
      linear_combination hsq / 2, Real.exp_add]
    ring
  rw [setLIntegral_congr_fun (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo)
    h1, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (x * ((2 * Real.pi)⁻¹ * Real.exp (-x ^ 2 / 2))) *
      g √(X ^ 2 + x ^ 2)) (g := fun _ => 1) (by fun_prop) (by fun_prop)]
  have h2 : Set.Ioi (0 : ℝ) = (fun r => √(r ^ 2 - X ^ 2)) '' Set.Ioi |X| := by
    ext ρ
    simp only [Set.mem_Ioi, Set.mem_image]
    constructor
    · intro hρ
      refine ⟨√(ρ ^ 2 + X ^ 2), ?_, ?_⟩
      · rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have := pow_pos hρ 2; linarith)
      · rw [Real.sq_sqrt (by positivity), add_sub_cancel_right, Real.sqrt_sq hρ.le]
    · rintro ⟨r, hr, rfl⟩
      exact Real.sqrt_pos.2 (by have := sq_lt_sq' (by linarith [abs_nonneg X]) hr; rw [sq_abs] at this; linarith)
  have hpos : ∀ r ∈ Set.Ioi |X|, 0 < r ^ 2 - X ^ 2 := fun r hr => by
    have := sq_lt_sq' (by linarith [abs_nonneg X, Set.mem_Ioi.1 hr]) (Set.mem_Ioi.1 hr)
    rw [sq_abs] at this; linarith
  have h3 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi |X|) (f := fun r => √(r ^ 2 - X ^ 2))
    (f' := fun r => r / √(r ^ 2 - X ^ 2)) measurableSet_Ioi (fun r hr => by
      have := ((hasDerivAt_pow 2 r).sub_const (X ^ 2)).sqrt (hpos r hr).ne'
      convert! this.hasDerivWithinAt using 1
      simp; ring) (fun r hr s hs h => by
        have h' : r ^ 2 = s ^ 2 := by
          have := congrArg (· ^ 2) h
          simp only [Real.sq_sqrt (hpos r hr).le, Real.sq_sqrt (hpos s hs).le] at this
          linarith
        exact (pow_left_inj₀ ((abs_nonneg X).trans (Set.mem_Ioi.1 hr).le)
          ((abs_nonneg X).trans (Set.mem_Ioi.1 hs).le) two_ne_zero).1 h')
    (fun x : ℝ => ENNReal.ofReal (x * ((2 * Real.pi)⁻¹ * Real.exp (-x ^ 2 / 2))) * g √(X ^ 2 + x ^ 2))
  rw [h2, h3]
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := (abs_nonneg X).trans_lt hr
  have hs := hpos r hr
  have hs' := Real.sqrt_pos.2 hs
  rw [Real.sq_sqrt hs.le, add_sub_cancel, Real.sqrt_sq hr0.le, abs_of_pos (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have := Real.pi_pos
  field_simp
  ring

/-- The integral over the first coordinate gives the density. -/
private lemma lintegral_exp_window {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ X in Set.Ioo (-r) r, ENNReal.ofReal (r * Real.exp (-(r ^ 2 - X ^ 2) / 2)) * gaussianPDF a 1 X =
      ENNReal.ofReal (normDensity a r) := by
  have h : ∀ X, ENNReal.ofReal (r * Real.exp (-(r ^ 2 - X ^ 2) / 2)) * gaussianPDF a 1 X =
      ENNReal.ofReal (r * (√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 + a ^ 2) / 2) * Real.exp (a * X)) := by
    intro X
    rw [gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    have : Real.exp (-(r ^ 2 - X ^ 2) / 2) * Real.exp (-(X - a) ^ 2 / 2) =
        Real.exp (-(r ^ 2 + a ^ 2) / 2) * Real.exp (a * X) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination r * (√(2 * Real.pi))⁻¹ * this
  simp_rw [h]
  have hcont : Continuous fun X : ℝ =>
    r * (√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 + a ^ 2) / 2) * Real.exp (a * X) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc (a := -r) (b := r)).mono_set Set.Ioo_subset_Icc_self)
    (ae_of_all _ fun X => by positivity), integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have : ∫ X in (-r)..r, Real.exp (a * X) = (Real.exp (a * r) - Real.exp (-(a * r))) / a := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) ha.ne', integral_exp]
    simp; ring
  rw [this, normDensity_of_pos a hr]
  congr 1
  have e1 : Real.exp (-(r - a) ^ 2 / 2) = Real.exp (-(r ^ 2 + a ^ 2) / 2) * Real.exp (a * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(a * r)) = Real.exp (a * r) * Real.exp (-(2 * r * a)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  ring

/-- **The law of the norm in dimension 3.** For `a > 0` the norm of a standard normal vector in `ℝ³`, shifted by `a e₁`, has the density
`normDensity a`. -/
theorem normLaw_three {a : ℝ} (ha : 0 < a) :
    normLaw (EuclideanSpace.single (0 : Fin 3) a) = normLaw3 a := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [normLaw, isoGaussian_one, lintegral_map hg (by fun_prop), ← map_pi_eq_stdGaussian,
    lintegral_map (by fun_prop) (by fun_prop)]
  have hsum : ∀ z : Fin 3 → ℝ, ‖EuclideanSpace.single (0 : Fin 3) a + WithLp.toLp 2 z‖ =
      √((a + z 0) ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) := fun z => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [add_assoc]
  simp_rw [hsum]
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gaussianReal 0 1) 0).symm).lintegral_comp
    (by fun_prop), lintegral_prod _ (by fun_prop)]
  have hin : ∀ x : ℝ, ∫⁻ y : Fin 2 → ℝ, g √((a + (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      (x, y) 0) ^ 2 + ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (x, y) 1 ^ 2 +
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (x, y) 2 ^ 2))
        ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∫⁻ r in Set.Ioi |a + x|, ENNReal.ofReal (r * Real.exp (-(r ^ 2 - (a + x) ^ 2) / 2)) * g r := by
    intro x
    rw [← lintegral_plane hg, ← (measurePreserving_finTwoArrow (gaussianReal 0 1)).lintegral_comp (by fun_prop)]
    rfl
  rw [lintegral_congr hin]
  have hsh : gaussianReal a 1 = (gaussianReal 0 1).map (a + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => {p : ℝ × ℝ | |p.1| < p.2}.indicator
    (fun p => ENNReal.ofReal (p.2 * Real.exp (-(p.2 ^ 2 - p.1 ^ 2) / 2)) * g p.2) p
  have hF : Measurable F := Measurable.indicator (by fun_prop)
    (measurableSet_lt (by fun_prop) (by fun_prop))
  have h4 : ∀ x, ∫⁻ r in Set.Ioi |a + x|, ENNReal.ofReal (r * Real.exp (-(r ^ 2 - (a + x) ^ 2) / 2)) * g r =
      ∫⁻ r, F (a + x, r) := fun x => by
    rw [← lintegral_indicator measurableSet_Ioi]; rfl
  rw [lintegral_congr h4, ← lintegral_map (f := fun X => ∫⁻ r, F (X, r)) hF.lintegral_prod_right' (by fun_prop),
    ← hsh, lintegral_lintegral_swap hF.aemeasurable, normLaw3,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_normDensity a).ennreal_ofReal hg]
  refine lintegral_congr fun r => ?_
  rw [Pi.mul_apply]
  by_cases hr : 0 < r
  · rw [← lintegral_exp_window ha hr, gaussianReal_of_var_ne_zero _ one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
      ← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun X => ?_
    by_cases hX : |X| < r
    · rw [Set.indicator_of_mem (show X ∈ Set.Ioo (-r) r from abs_lt.1 hX), Pi.mul_apply]
      simp only [F]
      rw [Set.indicator_of_mem (show (X, r) ∈ {p : ℝ × ℝ | |p.1| < p.2} from hX)]; ring
    · rw [Set.indicator_of_notMem (show X ∉ Set.Ioo (-r) r from fun h => hX (abs_lt.2 h)), Pi.mul_apply]
      simp only [F]
      rw [Set.indicator_of_notMem (show (X, r) ∉ {p : ℝ × ℝ | |p.1| < p.2} from hX), mul_zero]
  · rw [normDensity_of_nonpos a hr, ENNReal.ofReal_zero, zero_mul]
    refine (lintegral_congr fun X => ?_).trans lintegral_zero
    exact Set.indicator_of_notMem (show (X, r) ∉ {p : ℝ × ℝ | |p.1| < p.2} from
      fun h => hr ((abs_nonneg X).trans_lt h)) _

/-- For `a > 0`, `normLaw3 a` is a probability measure. -/
theorem normLaw3_isProbabilityMeasure {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (normLaw3 a) := by
  rw [← normLaw_three ha]; infer_instance

/-- The normalisation: the density has integral one. -/
theorem integral_normDensity {a : ℝ} (ha : 0 < a) : ∫ r, normDensity a r = 1 := by
  have := normLaw3_isProbabilityMeasure ha
  have h : normLaw3 a Set.univ = 1 := measure_univ
  rw [normLaw3, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (normDensity_nonneg ha))
    (measurable_normDensity a).aestronglyMeasurable, h, ENNReal.toReal_one]

/-- The Rényi moment as an integral of the densities. -/
private lemma normLaw3_moment {α a b : ℝ} (hα : 1 < α) (ha : 0 < a) (hb : 0 < b) :
    normLaw3 a ≪ normLaw3 b ∧ ∫⁻ r, (normLaw3 a).rnDeriv (normLaw3 b) r ^ α ∂(normLaw3 b) =
      ∫⁻ r in Set.Ioi 0, ENNReal.ofReal ((normDensity a r / normDensity b r) ^ α * normDensity b r) := by
  have := normLaw3_isProbabilityMeasure ha
  have := normLaw3_isProbabilityMeasure hb
  have hm : Measurable fun r => ENNReal.ofReal (normDensity a r / normDensity b r) :=
    ((measurable_normDensity a).div (measurable_normDensity b)).ennreal_ofReal
  have hw : normLaw3 a = (normLaw3 b).withDensity
      fun r => ENNReal.ofReal (normDensity a r / normDensity b r) := by
    rw [normLaw3, normLaw3, ← withDensity_mul _ (measurable_normDensity b).ennreal_ofReal hm]
    congr 1
    ext r
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (normDensity_nonneg hb r)]
    by_cases hr : 0 < r
    · rw [mul_div_cancel₀ _ (normDensity_pos hb hr).ne']
    · simp [normDensity_of_nonpos _ hr]
  refine ⟨by rw [hw]; exact withDensity_absolutelyContinuous _ _, ?_⟩
  have hd : (normLaw3 a).rnDeriv (normLaw3 b) =ᵐ[normLaw3 b]
      fun r => ENNReal.ofReal (normDensity a r / normDensity b r) := by
    conv_lhs => rw [hw]
    exact Measure.rnDeriv_withDensity _ hm
  rw [lintegral_congr_ae (hd.mono fun r hr => by rw [hr])]
  conv_lhs => rw [normLaw3]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_normDensity b).ennreal_ofReal (by fun_prop),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hr), Pi.mul_apply, ENNReal.ofReal_rpow_of_nonneg
      (div_nonneg (normDensity_nonneg ha r) (normDensity_nonneg hb r)) (by linarith),
      ← ENNReal.ofReal_mul (normDensity_nonneg hb r), mul_comm]
  · rw [Set.indicator_of_notMem (by simpa using hr), Pi.mul_apply, normDensity_of_nonpos b hr]; simp

/-- **A lower bound for the Rényi moment in dimension 3**, for all `a > b > 0` and `α > 1`, in closed form. The inequality is strict. -/
theorem momentLower_lt {α a b : ℝ} (hα : 1 < α) (hb : 0 < b) (hab : b < a) :
    ENNReal.ofReal (momentLower α a b) <
      ∫⁻ r, (normLaw3 a).rnDeriv (normLaw3 b) r ^ α ∂(normLaw3 b) := by
  have hm1 : 0 < α * a - (α - 1) * b := by nlinarith
  have hML : 0 < momentLower α a b := by
    have := hb.trans hab
    unfold momentLower; positivity
  have := normLaw3_isProbabilityMeasure hm1
  rw [(normLaw3_moment hα (hb.trans hab) hb).2]
  have h1 : ENNReal.ofReal (momentLower α a b) = ∫⁻ r in Set.Ioi 0,
      ENNReal.ofReal (momentLower α a b * normDensity (α * a - (α - 1) * b) r) := by
    have h : normLaw3 (α * a - (α - 1) * b) Set.univ = 1 := measure_univ
    rw [normLaw3, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    simp_rw [ENNReal.ofReal_mul hML.le]
    rw [lintegral_const_mul _ (measurable_normDensity _).ennreal_ofReal]
    nth_rewrite 1 [← mul_one (ENNReal.ofReal (momentLower α a b)), ← h]
    congr 1
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hr)]
    · rw [Set.indicator_of_notMem (by simpa using hr), normDensity_of_nonpos _ hr, ENNReal.ofReal_zero]
  have hfin := h1 ▸ (ENNReal.ofReal_ne_top (r := momentLower α a b))
  nth_rewrite 1 [h1]
  refine setLIntegral_strict_mono measurableSet_Ioi (by simp) ?_ hfin (ae_of_all _ fun r hr => ?_)
  · have := measurable_normDensity a
    have := measurable_normDensity b
    fun_prop
  · have h := pointwise_lower hα hb hab hr
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ?_).2 h
    exact mul_nonneg hML.le (normDensity_nonneg hm1 r)

/-- The fourth moment of the density ratio for the norms 3 and 2 is above `e⁶ * 16 / 27`. -/
theorem moment_three_two :
    ENNReal.ofReal (Real.exp 6 * (16 / 27)) <
      ∫⁻ r, (normLaw3 3).rnDeriv (normLaw3 2) r ^ (4 : ℝ) ∂(normLaw3 2) := by
  have h := momentLower_lt (α := 4) (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have e : momentLower 4 3 2 = Real.exp 6 * (16 / 27) := by
    rw [momentLower, show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  rwa [e] at h

/-- The bound `e⁶ * 16 / 27` is above `e^(27 / 5)`, the value that the multiplier permits. -/
theorem exp_lt_moment_bound : Real.exp (27 / 5) < Real.exp 6 * (16 / 27) := by
  have h1 : (89 / 50 : ℝ) ≤ Real.exp (3 / 5) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 3 / 5) (by norm_num)
    norm_num at this ⊢; linarith
  have h2 : Real.exp 6 = Real.exp (27 / 5) * Real.exp (3 / 5) := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos (27 / 5)]

/-- **The counterexample at order 4.** The exact local multiplier gives `9 / 5` for the norms 3 and 2 with `Δ = 1` in dimension 3
at order 4 (`localBound_three_two`). The Rényi divergence is larger. -/
theorem not_renyiLE_normLaw3 : ¬ RenyiLE 4 (9 / 5) (normLaw3 3) (normLaw3 2) := by
  intro h
  have h1 := moment_three_two.trans_le h.2
  rw [show ((4 : ℝ) - 1) * (9 / 5) = 27 / 5 by norm_num] at h1
  exact absurd h1 (not_lt.2 (ENNReal.ofReal_le_ofReal exp_lt_moment_bound.le))

/-- The value of the local multiplier bound for `d = 3`, `α = 4`, `a = 3`, `b = 2`. -/
theorem localBound_three_two :
    (4 : ℝ) * (3 - 2) ^ 2 / 2 * (2 * 3 ^ 2 / (2 * 3 ^ 2 + (3 - 1))) = 9 / 5 := by norm_num

/-- The same counterexample for the norm of a normal vector in `ℝ³` with mean `3 e₁` or `2 e₁`. -/
theorem not_renyiLE_normLaw_three_two :
    ¬ RenyiLE 4 (9 / 5) (normLaw (EuclideanSpace.single (0 : Fin 3) (3 : ℝ)))
      (normLaw (EuclideanSpace.single (0 : Fin 3) (2 : ℝ))) := by
  rw [normLaw_three (by norm_num), normLaw_three (by norm_num)]
  exact not_renyiLE_normLaw3

/-! ### Gaussian integrals in dimension `n + 1` -/

section General
variable {n : ℕ}

/-- The space `ℝ^(n + 1)`. -/
local notation "𝔼" n => EuclideanSpace ℝ (Fin (n + 1))

private lemma integral_std (F : (𝔼 n) → ℝ) :
    ∫ z, F z ∂(stdGaussian (𝔼 n)) = ∫ y, F (WithLp.toLp 2 y) ∂(Measure.pi fun _ => gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian]
  exact integral_map_equiv (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)) F

private lemma integrable_std {F : (𝔼 n) → ℝ} :
    Integrable F (stdGaussian (𝔼 n)) ↔
      Integrable (fun y => F (WithLp.toLp 2 y)) (Measure.pi fun _ => gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian]
  exact integrable_map_equiv (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)) F

/-- The shift along the first axis. -/
private lemma map_shift (a : ℝ) :
    (stdGaussian (𝔼 n)).map (fun z => EuclideanSpace.single 0 a + z) =
      (stdGaussian (𝔼 n)).withDensity fun z => ENNReal.ofReal (Real.exp (a * z 0 - a ^ 2 / 2)) := by
  have h := pi_gaussianReal_eq_withDensity (Function.update (0 : Fin (n + 1) → ℝ) 0 a)
  have h1 : Measure.pi (fun c => gaussianReal (Function.update (0 : Fin (n + 1) → ℝ) 0 a c) 1) =
      (Measure.pi fun _ => gaussianReal 0 1).map
        fun y => Function.update (0 : Fin (n + 1) → ℝ) 0 a + y := by
    have := Measure.pi_map_pi (μ := fun _ : Fin (n + 1) => gaussianReal 0 1)
      (f := fun c x => Function.update (0 : Fin (n + 1) → ℝ) 0 a c + x) (fun c => by fun_prop)
    rw [show (fun y => Function.update (0 : Fin (n + 1) → ℝ) 0 a + y) =
      fun y : Fin (n + 1) → ℝ => fun c => Function.update (0 : Fin (n + 1) → ℝ) 0 a c + y c from rfl, this]
    congr 1; ext1 c
    rw [gaussianReal_map_const_add, zero_add]
  have h2 : ∀ y : Fin (n + 1) → ℝ, ∏ c, stepRatio (Function.update (0 : Fin (n + 1) → ℝ) 0 a c) (y c) =
      Real.exp (a * y 0 - a ^ 2 / 2) := fun y => by
    rw [Fin.prod_univ_succ]
    simp [stepRatio, Fin.succ_ne_zero]
  simp_rw [h2] at h
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    ← map_pi_eq_stdGaussian, lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop)]
  have h3 : ∫⁻ y, g (WithLp.toLp 2 y) ∂(Measure.pi fun c =>
      gaussianReal (Function.update (0 : Fin (n + 1) → ℝ) 0 a c) 1) =
      ∫⁻ y, g (WithLp.toLp 2 y) ∂(Measure.pi fun c =>
      gaussianReal (Function.update (0 : Fin (n + 1) → ℝ) 0 a c) 1) := rfl
  conv_lhs at h3 => rw [h1]
  conv_rhs at h3 => rw [h]
  rw [lintegral_map (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at h3
  convert! h3 using 3 with y

private lemma integral_shift (a : ℝ) (F : (𝔼 n) → ℝ) :
    ∫ z, F (EuclideanSpace.single 0 a + z) ∂(stdGaussian (𝔼 n)) =
      ∫ z, Real.exp (a * z 0 - a ^ 2 / 2) * F z ∂(stdGaussian (𝔼 n)) := by
  have h := integral_map_equiv (μ := stdGaussian (𝔼 n))
    (MeasurableEquiv.addLeft (EuclideanSpace.single 0 a : 𝔼 n)) F
  have h' : (stdGaussian (𝔼 n)).map (MeasurableEquiv.addLeft (EuclideanSpace.single 0 a : 𝔼 n)) =
    _ := map_shift a
  rw [h', integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)] at h
  rw [show ∫ z, F (EuclideanSpace.single 0 a + z) ∂(stdGaussian (𝔼 n)) = _ from h.symm]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma integrable_exp_sq {θ : ℝ} (hθ : θ < 1) :
    Integrable (fun x : ℝ => Real.exp (θ / 2 * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (θ / 2 * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - θ))⁻¹ := by
  have hb : 0 < (1 - θ) / 2 := by linarith
  have he : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (θ / 2 * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-((1 - θ) / 2) * x ^ 2) := fun x => by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp_rw [toReal_gaussianPDF, mul_comm _ (gaussianPDFReal _ _ _), he]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, he]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    have := Real.pi_pos
    have : 1 - θ ≠ 0 := by linarith
    field_simp

/-- The Gaussian integral of the exponential of a linear form in the first coordinate and a quadratic form in the others. -/
private lemma integral_exp_quad (b : ℝ) {θ : ℝ} (hθ : θ < 1) :
    Integrable (fun z : 𝔼 n => Real.exp (b * z 0 + θ / 2 * ∑ j : Fin n, z j.succ ^ 2)) (stdGaussian (𝔼 n)) ∧
      ∫ z : 𝔼 n, Real.exp (b * z 0 + θ / 2 * ∑ j : Fin n, z j.succ ^ 2) ∂(stdGaussian (𝔼 n)) =
        Real.exp (b ^ 2 / 2) * (√(1 - θ))⁻¹ ^ n := by
  let g : Fin (n + 1) → ℝ → ℝ := Fin.cons (fun x => Real.exp (b * x)) fun _ x => Real.exp (θ / 2 * x ^ 2)
  have he : ∀ y : Fin (n + 1) → ℝ, Real.exp (b * y 0 + θ / 2 * ∑ j : Fin n, y j.succ ^ 2) = ∏ i, g i (y i) := by
    intro y
    rw [Fin.prod_univ_succ, Real.exp_add, Finset.mul_sum, Real.exp_sum]
    simp [g]
  have hg : ∀ i, Integrable (g i) (gaussianReal 0 1) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [g] using integrable_exp_mul_gaussianReal b
    · simpa [g] using (integrable_exp_sq hθ).1
  constructor
  · rw [integrable_std]
    simp_rw [he]
    exact Integrable.fintype_prod hg
  · rw [integral_std]
    simp_rw [he]
    rw [integral_fintype_prod_eq_prod, Fin.prod_univ_succ]
    have h0 : ∫ x, Real.exp (b * x) ∂(gaussianReal 0 1) = Real.exp (b ^ 2 / 2) := by
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) b
      simpa [mgf] using this
    simp [g, h0, (integrable_exp_sq hθ).2]

private lemma integrable_exp_norm_sq {θ : ℝ} (hθ : θ < 1) :
    Integrable (fun z : 𝔼 n => Real.exp (θ / 2 * ‖z‖ ^ 2)) (stdGaussian (𝔼 n)) := by
  rw [integrable_std]
  have he : ∀ y : Fin (n + 1) → ℝ, Real.exp (θ / 2 * ‖(WithLp.toLp 2 y : 𝔼 n)‖ ^ 2) =
      ∏ i, Real.exp (θ / 2 * y i ^ 2) := by
    intro y
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  exact Integrable.fintype_prod (f := fun _ x => Real.exp (θ / 2 * x ^ 2)) fun _ => (integrable_exp_sq hθ).1

private lemma integrable_exp_norm (l : ℝ) :
    Integrable (fun z : 𝔼 n => Real.exp (l * ‖z‖)) (stdGaussian (𝔼 n)) := by
  refine ((integrable_exp_norm_sq (n := n) (θ := 1 / 2) (by norm_num)).const_mul (Real.exp (l ^ 2))).mono'
    (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (l - ‖z‖ / 2)])

/-- Rotation invariance. -/
private lemma integral_rotate {w₁ w₂ : 𝔼 n} (h : ‖w₁‖ = ‖w₂‖) (F : ℝ → ℝ → ℝ) :
    ∫ z, F ‖z‖ (inner ℝ w₁ z) ∂(stdGaussian (𝔼 n)) = ∫ z, F ‖z‖ (inner ℝ w₂ z) ∂(stdGaussian (𝔼 n)) := by
  let U := Submodule.reflection (ℝ ∙ (w₁ - w₂))ᗮ
  have hU : U w₁ = w₂ := Submodule.reflection_sub h
  have h1 := stdGaussian_map U
  conv_rhs => rw [← h1]
  rw [show (stdGaussian (𝔼 n)).map U = (stdGaussian (𝔼 n)).map U.toHomeomorph.toMeasurableEquiv from rfl,
    integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change F ‖z‖ (inner ℝ w₁ z) = F ‖U z‖ (inner ℝ w₂ (U z))
  rw [← hU, U.inner_map_map, U.norm_map]

end General

/-- The law depends on the norm of the shift only. -/
theorem normLaw_eq_of_norm_eq {v w : E} (h : ‖v‖ = ‖w‖) : normLaw v = normLaw w := by
  let U := Submodule.reflection (ℝ ∙ (v - w))ᗮ
  have hU : U v = w := Submodule.reflection_sub h
  rw [normLaw, normLaw, isoGaussian_one]
  conv_rhs => rw [← stdGaussian_map U, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  change ‖v + z‖ = ‖w + U z‖
  rw [← hU, ← map_add, U.norm_map]

/-! ### Orders above 2 -/

private lemma log_one_add_ge {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 ≤ Real.log (1 + y) := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun x => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)) (x ^ 4 / (1 + x)) x := by
    intro x hx
    have hx' : 0 < 1 + x := by linarith [Set.mem_Ici.1 hx]
    have h1 := ((hasDerivAt_id x).const_add 1).log hx'.ne'
    have h2 := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 4)
    convert! h1.sub h2 using 1
    simp; field_simp; ring
  have hm : MonotoneOn (fun x => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x (interior_subset hx)).deriv]
    have : 0 ≤ x := interior_subset hx
    positivity
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp at this
  linarith

private lemma log_one_add_le {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun x => (x - x ^ 2 / 2 + x ^ 3 / 3) - Real.log (1 + x)) (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx' : 0 < 1 + x := by linarith [Set.mem_Ici.1 hx]
    have h1 := ((hasDerivAt_id x).const_add 1).log hx'.ne'
    have h2 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)
    convert! h2.sub h1 using 1
    simp; field_simp; ring
  have hm : MonotoneOn (fun x => (x - x ^ 2 / 2 + x ^ 3 / 3) - Real.log (1 + x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x (interior_subset hx)).deriv]
    have : 0 ≤ x := interior_subset hx
    positivity
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp at this
  linarith

/-- The scalar inequality behind the threshold `α = 2`. -/
private lemma excess_pos {α x : ℝ} (hα : 2 < α) (hx : 0 < x)
    (hx1 : x * (2 * α ^ 3) ≤ (α - 1) * (α - 2)) :
    0 < Real.log (1 + α * x) - α * Real.log (1 + x) +
      α * (α - 1) / 2 * (x ^ 2 / ((1 + x) ^ 2 + x ^ 2)) := by
  have h1 := log_one_add_ge (y := α * x) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (log_one_add_le hx.le) (by linarith : 0 ≤ α)
  have hA : 0 < α * (α - 1) / 2 := by nlinarith
  have h3 : x ^ 2 * (1 - 2 * x - 2 * x ^ 2) ≤ x ^ 2 / ((1 + x) ^ 2 + x ^ 2) := by
    rw [le_div_iff₀ (by positivity), mul_assoc]
    refine mul_le_of_le_one_right (sq_nonneg x) ?_
    nlinarith [pow_pos hx 2, pow_pos hx 3, pow_pos hx 4]
  have h4 := mul_le_mul_of_nonneg_left h3 hA.le
  -- the cubic term wins
  have h5 : 0 < (α - 1) * (α - 2) / 3 - x * (α ^ 3 / 4 + (α - 1)) := by
    have hc : α ^ 3 / 4 + (α - 1) < 2 * α ^ 3 / 3 := by nlinarith [sq_nonneg (α - 2), pow_pos (by linarith : 0 < α) 3]
    have : x * (α ^ 3 / 4 + (α - 1)) < x * (2 * α ^ 3 / 3) := mul_lt_mul_of_pos_left hc hx
    nlinarith
  have h6 : 0 < α * x ^ 3 * ((α - 1) * (α - 2) / 3 - x * (α ^ 3 / 4 + (α - 1))) := by
    have : 0 < α := by linarith
    positivity
  nlinarith

/-- **Failure for each order above 2 in dimension 3, with explicit norms.** For each `α > 2` and each
`b ≥ 2 α³ / ((α - 1) (α - 2))`, the exact local multiplier with `Δ = 1` fails for the norms `b + 1` and `b`, in this order. -/
theorem not_renyiLE_normLaw3_of_two_lt {α b : ℝ} (hα : 2 < α)
    (hb : 2 * α ^ 3 / ((α - 1) * (α - 2)) ≤ b) :
    ¬ RenyiLE α (α * ((b + 1) - b) ^ 2 / 2 * (2 * (b + 1) ^ 2 / (2 * (b + 1) ^ 2 + (3 - 1))))
      (normLaw3 (b + 1)) (normLaw3 b) := by
  intro h
  have hA : 0 < (α - 1) * (α - 2) := mul_pos (by linarith) (by linarith)
  have hα0 : 0 < α := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h1 := (momentLower_lt (by linarith : 1 < α) hb0 (by linarith : b < b + 1)).trans_le h.2
  rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)] at h1
  have hm : 0 < α * (b + 1) - (α - 1) * b := by nlinarith
  have h2 := Real.log_lt_log (by unfold momentLower; positivity) h1
  rw [momentLower, Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_div (by positivity) (by positivity), Real.log_mul hm.ne' (by positivity),
    Real.log_rpow hb0, Real.log_rpow (by positivity)] at h2
  have h3 := excess_pos (x := 1 / b) hα (by positivity) (by
    rw [div_le_iff₀ hA] at hb
    rw [one_div, inv_mul_le_iff₀ hb0]; exact hb)
  have e1 : 1 + α * (1 / b) = (α * (b + 1) - (α - 1) * b) / b := by field_simp; ring
  have e2 : 1 + 1 / b = (b + 1) / b := by field_simp
  rw [e1, e2, Real.log_div hm.ne' hb0.ne', Real.log_div (by positivity) hb0.ne'] at h3
  have e3 : (1 / b) ^ 2 / (((b + 1) / b) ^ 2 + (1 / b) ^ 2) = 1 / ((b + 1) ^ 2 + 1) := by
    field_simp
  have e4 : 2 * (b + 1) ^ 2 / (2 * (b + 1) ^ 2 + (3 - 1)) = 1 - 1 / ((b + 1) ^ 2 + 1) := by
    field_simp; ring
  rw [e3] at h3
  rw [e4] at h2
  nlinarith

/-- Hölder's inequality: a lower bound for the Rényi moment from one test function. -/
private lemma RenyiLE.test {Ω : Type*} [MeasurableSpace Ω] {α ε : ℝ} (hα : 1 < α) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : RenyiLE α ε P Q) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂P) ^ α ≤
      ENNReal.ofReal (Real.exp ((α - 1) * ε)) * (∫⁻ x, f x ^ (α / (α - 1)) ∂Q) ^ (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hpq : α.HolderConjugate (α / (α - 1)) := Real.HolderConjugate.conjExponent hα
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hpq (Measure.measurable_rnDeriv P Q).aemeasurable
    hf.aemeasurable
  rw [show ∫⁻ x, (P.rnDeriv Q * f) x ∂Q = ∫⁻ x, f x ∂P from lintegral_rnDeriv_mul h.1 hf.aemeasurable] at h1
  calc _ ≤ ((∫⁻ x, P.rnDeriv Q x ^ α ∂Q) ^ (1 / α) * (∫⁻ x, f x ^ (α / (α - 1)) ∂Q) ^ (1 / (α / (α - 1)))) ^ α :=
        ENNReal.rpow_le_rpow h1 hα0.le
    _ = (∫⁻ x, P.rnDeriv Q x ^ α ∂Q) * (∫⁻ x, f x ^ (α / (α - 1)) ∂Q) ^ (α - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
        congr 2
        field_simp
    _ ≤ _ := by gcongr; exact h.2

section General
variable {n : ℕ}
local notation "𝔼" n => EuclideanSpace ℝ (Fin (n + 1))

private lemma integrable_exp_norm_shift (l : ℝ) (w : 𝔼 n) :
    Integrable (fun z : 𝔼 n => Real.exp (l * ‖w + z‖)) (stdGaussian (𝔼 n)) := by
  refine ((integrable_exp_norm (n := n) |l|).const_mul (Real.exp (|l| * ‖w‖))).mono'
    (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  calc l * ‖w + z‖ ≤ |l| * ‖w + z‖ := mul_le_mul_of_nonneg_right (le_abs_self l) (norm_nonneg _)
    _ ≤ |l| * (‖w‖ + ‖z‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg l)
    _ = _ := by ring

/-- The exponential moment of the norm, after the natural shift. -/
private lemma expMoment_shift (b s : ℝ) :
    ∫ z : 𝔼 n, Real.exp (s * ‖EuclideanSpace.single 0 b + z‖) ∂(stdGaussian (𝔼 n)) =
      Real.exp (s * b + s ^ 2 / 2) * ∫ z : 𝔼 n,
        Real.exp (s * (‖EuclideanSpace.single 0 (b + s) + z‖ - (b + s) - z 0)) ∂(stdGaussian (𝔼 n)) := by
  have h := integral_shift (n := n) s fun z =>
    Real.exp (s * ‖EuclideanSpace.single 0 b + z‖ - (s * z 0 - s ^ 2 / 2))
  have e1 : ∀ z : 𝔼 n, Real.exp (s * z 0 - s ^ 2 / 2) *
      Real.exp (s * ‖EuclideanSpace.single 0 b + z‖ - (s * z 0 - s ^ 2 / 2)) =
      Real.exp (s * ‖EuclideanSpace.single 0 b + z‖) := fun z => by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [e1] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e2 : (EuclideanSpace.single 0 b + (EuclideanSpace.single 0 s + z) : 𝔼 n) =
      EuclideanSpace.single 0 (b + s) + z := by
    rw [← add_assoc]; congr 1; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  simp only [e2, ← Real.exp_add]
  congr 1
  simp; ring

private lemma norm_shift_sq (m : ℝ) (z : 𝔼 n) :
    ‖EuclideanSpace.single 0 m + z‖ ^ 2 = (m + z 0) ^ 2 + ∑ j : Fin n, z j.succ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp

/-- **The limit of the exponential moments** (dominated convergence). -/
private lemma tendsto_expMoment {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    Filter.Tendsto (fun t : ℝ => ∫ z : 𝔼 n, Real.exp ((σ * t) *
      (‖EuclideanSpace.single 0 (β * t + σ * t) + z‖ - (β * t + σ * t) - z 0)) ∂(stdGaussian (𝔼 n)))
      Filter.atTop (nhds ((√(1 - σ / (β + σ)))⁻¹ ^ n)) := by
  set θ := σ / (β + σ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by positivity)]; linarith
  have hlim := (integral_exp_quad (n := n) 0 hθ1).2
  simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, one_mul] at hlim
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => Real.exp (θ / 2 * ‖z‖ ^ 2))
    (.of_forall fun t => by fun_prop) ?_ (integrable_exp_norm_sq hθ1) (ae_of_all _ fun z => ?_)
  · filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    set M := β * t + σ * t with hM
    have hM0 : 0 < M := by positivity
    have h1 := norm_shift_sq (n := n) M z
    have h2 : ‖z‖ ^ 2 = z 0 ^ 2 + ∑ j : Fin n, z j.succ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have h3 : ‖EuclideanSpace.single 0 M + z‖ - M - z 0 ≤ ‖z‖ ^ 2 / (2 * M) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖EuclideanSpace.single 0 M + z‖ - M)]
    calc _ ≤ σ * t * (‖z‖ ^ 2 / (2 * M)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [hθ, hM]; field_simp
  · refine (Real.continuous_exp.tendsto _).comp ?_
    set S := ∑ j : Fin n, z j.succ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
    -- rationalise the difference of the square root
    have hinv : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
    have hG : Filter.Tendsto (fun t : ℝ => σ * S / (√((β + σ + z 0 * t⁻¹) ^ 2 + S * t⁻¹ ^ 2) + (β + σ + z 0 * t⁻¹)))
        Filter.atTop (nhds (θ / 2 * S)) := by
      have hc : ContinuousAt (fun y : ℝ => σ * S / (√((β + σ + z 0 * y) ^ 2 + S * y ^ 2) + (β + σ + z 0 * y))) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        have : 0 < β + σ := by positivity
        simp only [mul_zero, add_zero]
        positivity
      have := hc.tendsto.comp hinv
      convert! this using 2
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [Real.sqrt_sq (by positivity), hθ]
      field_simp; ring
    refine hG.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop (|z 0| / (β + σ))] with t ht ht2
    rw [div_lt_iff₀ (by positivity)] at ht2
    have hpos : 0 < β + σ + z 0 * t⁻¹ := by
      have : 0 < (t * (β + σ) + z 0) * t⁻¹ := mul_pos (by linarith [neg_abs_le (z 0)]) (by positivity)
      have e : (t * (β + σ) + z 0) * t⁻¹ = β + σ + z 0 * t⁻¹ := by field_simp
      rwa [e] at this
    have hn : ‖EuclideanSpace.single 0 (β * t + σ * t) + z‖ =
        t * √((β + σ + z 0 * t⁻¹) ^ 2 + S * t⁻¹ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_shift_sq, ← hS]
      rw [show ∀ Y : ℝ, t * √Y = √(t ^ 2 * Y) from fun Y => by
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]]
      congr 1
      field_simp
    have hq := Real.sq_sqrt (by positivity : 0 ≤ (β + σ + z 0 * t⁻¹) ^ 2 + S * t⁻¹ ^ 2)
    rw [hn]
    set R := √((β + σ + z 0 * t⁻¹) ^ 2 + S * t⁻¹ ^ 2)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    rw [div_eq_iff (by positivity)]
    have e : β * t + σ * t = t * (β + σ + z 0 * t⁻¹) - z 0 := by field_simp; ring
    rw [e]
    have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    linear_combination (-σ * t ^ 2) * hq - σ * S * (t * t⁻¹ + 1) * ht'

private lemma exp_move {P Q R X Y : ℝ} (h : Real.exp P * X ≤ Real.exp Q * (Real.exp R * Y)) :
    X ≤ Real.exp (Q + R - P) * Y := by
  rw [Real.exp_sub, Real.exp_add, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- **Failure for each order above 2 in each dimension `n + 1 ≥ 2`.** -/
private theorem exists_not_renyiLE_aux (hn : 0 < n) {α : ℝ} (hα : 2 < α) :
    ∃ a b : ℝ, 0 < b ∧ b < a ∧ ¬ RenyiLE α (α * (a - b) ^ 2 / 2 * (2 * a ^ 2 / (2 * a ^ 2 + n)))
      (normLaw (EuclideanSpace.single 0 a : 𝔼 n)) (normLaw (EuclideanSpace.single 0 b : 𝔼 n)) := by
  by_contra hcon
  push Not at hcon
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx, hx1⟩ : ∃ x : ℝ, 0 < x ∧ x * (2 * α ^ 3) ≤ (α - 1) * (α - 2) :=
    ⟨(α - 1) * (α - 2) / (2 * α ^ 3), div_pos (mul_pos hα1 (by linarith)) (by positivity),
      by rw [div_mul_cancel₀ _ (by positivity)]⟩
  let A : ℝ → ℝ := fun t => ∫ z : 𝔼 n, Real.exp (((α - 1) * x * t) *
    (‖EuclideanSpace.single 0 ((1 + x) * t + (α - 1) * x * t) + z‖ - ((1 + x) * t + (α - 1) * x * t) - z 0))
      ∂(stdGaussian (𝔼 n))
  let B : ℝ → ℝ := fun t => ∫ z : 𝔼 n, Real.exp ((α * x * t) *
    (‖EuclideanSpace.single 0 (1 * t + α * x * t) + z‖ - (1 * t + α * x * t) - z 0)) ∂(stdGaussian (𝔼 n))
  have hA : Filter.Tendsto A Filter.atTop _ :=
    tendsto_expMoment (n := n) (β := 1 + x) (σ := (α - 1) * x) (by positivity) (by positivity)
  have hB : Filter.Tendsto B Filter.atTop _ :=
    tendsto_expMoment (n := n) (β := 1) (σ := α * x) (by positivity) (by positivity)
  have eA : 1 - (α - 1) * x / (1 + x + (α - 1) * x) = (1 + x) / (1 + α * x) := by
    have : 1 + x + (α - 1) * x = 1 + α * x := by ring
    rw [this]; field_simp; ring
  have eB : 1 - α * x / (1 + α * x) = 1 / (1 + α * x) := by field_simp; ring
  rw [eA] at hA
  rw [eB] at hB
  -- the inequality for each `t`
  have key : ∀ t : ℝ, 0 < t → A t ^ α ≤
      Real.exp (-(α * (α - 1) * x ^ 2 * n / 2 / (2 * (1 + x) ^ 2 + n * t⁻¹ ^ 2))) * B t ^ (α - 1) := by
    intro t ht
    have h := RenyiLE.test (by linarith) (hcon ((1 + x) * t) t ht (by nlinarith [mul_pos hx ht]))
      (f := fun r => ENNReal.ofReal (Real.exp ((α - 1) * x * t * r))) (by fun_prop)
    have hA0 : 0 ≤ A t := integral_nonneg fun z => (Real.exp_pos _).le
    have hB0 : 0 ≤ B t := integral_nonneg fun z => (Real.exp_pos _).le
    have h1 : ∀ s b : ℝ, ∫⁻ r, ENNReal.ofReal (Real.exp (s * r)) ∂(normLaw (EuclideanSpace.single 0 b : 𝔼 n)) =
        ENNReal.ofReal (∫ z : 𝔼 n, Real.exp (s * ‖EuclideanSpace.single 0 b + z‖) ∂(stdGaussian (𝔼 n))) := by
      intro s b
      rw [normLaw, isoGaussian_one, lintegral_map (by fun_prop) (by fun_prop),
        ofReal_integral_eq_lintegral_ofReal (integrable_exp_norm_shift s _) (ae_of_all _ fun z => (Real.exp_pos _).le)]
    have h2 : ∀ r : ℝ, ENNReal.ofReal (Real.exp ((α - 1) * x * t * r)) ^ (α / (α - 1)) =
        ENNReal.ofReal (Real.exp (α * x * t * r)) := fun r => by
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; field_simp
    simp_rw [h2] at h
    rw [h1, h1, expMoment_shift, expMoment_shift] at h
    have hBt : ∫ z : 𝔼 n, Real.exp (α * x * t * (‖EuclideanSpace.single 0 (t + α * x * t) + z‖ -
        (t + α * x * t) - z 0)) ∂(stdGaussian (𝔼 n)) = B t := by simp only [B, one_mul]
    rw [hBt] at h
    change ENNReal.ofReal (_ * A t) ^ α ≤ _ at h
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hα1.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity),
      Real.mul_rpow (Real.exp_pos _).le hA0, Real.mul_rpow (Real.exp_pos _).le hB0, ← Real.exp_mul,
      ← Real.exp_mul] at h
    refine (exp_move h).trans (le_of_eq ?_)
    congr 2
    field_simp
    ring
  have hE : Filter.Tendsto (fun t : ℝ => Real.exp (-(α * (α - 1) * x ^ 2 * n / 2 / (2 * (1 + x) ^ 2 + n * t⁻¹ ^ 2))))
      Filter.atTop (nhds (Real.exp (-(α * (α - 1) * x ^ 2 * n / 2 / (2 * (1 + x) ^ 2))))) := by
    have hc : ContinuousAt (fun y : ℝ => Real.exp (-(α * (α - 1) * x ^ 2 * n / 2 / (2 * (1 + x) ^ 2 + n * y ^ 2)))) 0 := by
      refine Real.continuous_exp.continuousAt.comp (ContinuousAt.neg (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
      positivity
    have := hc.tendsto.comp tendsto_inv_atTop_zero
    convert! this using 2
    simp
  have hlim := le_of_tendsto_of_tendsto (hA.rpow_const (.inr hα0.le)) (hE.mul (hB.rpow_const (.inr hα1.le)))
    ((Filter.eventually_gt_atTop 0).mono key)
  have hlog := Real.log_le_log (by positivity) hlim
  rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_rpow (by positivity), Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div one_ne_zero (by positivity), Real.log_one] at hlog
  have hex := excess_pos hα hx hx1
  have hmono : x ^ 2 / ((1 + x) ^ 2 + x ^ 2) ≤ x ^ 2 / (1 + x) ^ 2 := by gcongr; nlinarith [sq_nonneg x]
  have hex2 : 0 < Real.log (1 + α * x) - α * Real.log (1 + x) + α * (α - 1) / 2 * (x ^ 2 / (1 + x) ^ 2) :=
    hex.trans_le (by gcongr)
  have hfin := mul_pos (by positivity : (0 : ℝ) < n / 2) hex2
  have e5 : α * (α - 1) * x ^ 2 * n / 2 / (2 * (1 + x) ^ 2) = n / 2 * (α * (α - 1) / 2 * (x ^ 2 / (1 + x) ^ 2)) := by
    field_simp
  rw [e5] at hlog
  nlinarith

end General

/-! ### Orders at most 2: the scalar bounds -/

private lemma deriv_identity {c x w A E K : ℝ} (hE : E ≠ 0) (hK : K ≠ 0) (h1 : E = c + x ^ 2 + x * w)
    (h2 : K = A ^ 2 + c) :
    w * c * (E - K) ^ 2 / (E * K ^ 2) + w ^ 2 * c ^ 2 * x / E ^ 3 =
      ((2 : ℕ) : ℝ) * w ^ (2 - 1) * (A ^ 2 / K / 2) + c / K ^ 2 * (x ^ 2 * (((2 : ℕ) : ℝ) * w ^ (2 - 1)) / 2 +
        x * (((3 : ℕ) : ℝ) * w ^ (3 - 1)) / 3 - A ^ 2 * (((2 : ℕ) : ℝ) * w ^ (2 - 1)) / 2) -
      (((2 : ℕ) : ℝ) * (w - c * (w / E)) ^ (2 - 1) * (1 - c * ((1 * E - w * x) / E ^ 2)) / 2 +
        c * (- -(x / E) - x * ((1 * E - w * x) / E ^ 2))) := by
  have h3 : A ^ 2 = K - c := by linarith
  rw [h3]
  push_cast
  field_simp
  rw [h1]
  ring

private lemma scalar_pos {c x v A : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hv : 0 ≤ v) (hA : 0 < A) :
    x * (v / (c + x ^ 2 + x * v)) < 1 ∧
    (v - c * (v / (c + x ^ 2 + x * v))) ^ 2 / 2 + c * (-Real.log (1 - x * (v / (c + x ^ 2 + x * v))) -
      x * (v / (c + x ^ 2 + x * v))) ≤
      v ^ 2 * (A ^ 2 / (A ^ 2 + c) / 2) + c / (c + A ^ 2) ^ 2 *
        (x ^ 2 * v ^ 2 / 2 + x * v ^ 3 / 3 - A ^ 2 * v ^ 2 / 2) := by
  have hE : ∀ w : ℝ, 0 ≤ w → 0 < c + x ^ 2 + x * w := fun w hw => by positivity
  have hD0 : 0 < c + x ^ 2 := by positivity
  have hK : 0 < A ^ 2 + c := by positivity
  have hlog : ∀ w : ℝ, 0 ≤ w → 1 - x * (w / (c + x ^ 2 + x * w)) = (c + x ^ 2) / (c + x ^ 2 + x * w) := by
    intro w hw
    have := (hE w hw).ne'
    field_simp; ring
  constructor
  · rw [← sub_pos, hlog v hv]; exact div_pos hD0 (hE v hv)
  rw [hlog v hv, Real.log_div hD0.ne' (hE v hv).ne']
  let f : ℝ → ℝ := fun w => w ^ 2 * (A ^ 2 / (A ^ 2 + c) / 2) + c / (c + A ^ 2) ^ 2 *
        (x ^ 2 * w ^ 2 / 2 + x * w ^ 3 / 3 - A ^ 2 * w ^ 2 / 2) -
      ((w - c * (w / (c + x ^ 2 + x * w))) ^ 2 / 2 + c * (-(Real.log (c + x ^ 2) - Real.log (c + x ^ 2 + x * w)) -
        x * (w / (c + x ^ 2 + x * w))))
  have hd : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt f (w * c * ((c + x ^ 2 + x * w) - (A ^ 2 + c)) ^ 2 /
      ((c + x ^ 2 + x * w) * (A ^ 2 + c) ^ 2) + w ^ 2 * c ^ 2 * x / (c + x ^ 2 + x * w) ^ 3) w := by
    intro w hw
    have hEw := hE w hw
    have h1 : HasDerivAt (fun w => c + x ^ 2 + x * w) x w := by
      simpa using ((hasDerivAt_id w).const_mul x).const_add (c + x ^ 2)
    have h2 := (hasDerivAt_id w).div h1 hEw.ne'
    have h3 := ((((hasDerivAt_id w).sub (h2.const_mul c)).pow 2).div_const 2).add
      ((((h1.log hEw.ne').const_sub (Real.log (c + x ^ 2))).neg.sub (h2.const_mul x)).const_mul c)
    have h4 := ((hasDerivAt_pow 2 w).mul_const (A ^ 2 / (A ^ 2 + c) / 2)).add
      (((((hasDerivAt_pow 2 w).const_mul (x ^ 2)).div_const 2).add
        (((hasDerivAt_pow 3 w).const_mul x).div_const 3)).sub
        (((hasDerivAt_pow 2 w).const_mul (A ^ 2)).div_const 2) |>.const_mul (c / (c + A ^ 2) ^ 2))
    convert! h4.sub h3 using 1
    have hK' : c + A ^ 2 = A ^ 2 + c := add_comm _ _
    simp only [id, hK']
    exact deriv_identity hEw.ne' hK.ne' rfl rfl
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun w hw => (hd w hw).continuousAt.continuousWithinAt)
      (fun w hw => (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt) fun w hw => ?_
    rw [(hd w (interior_subset hw)).deriv]
    have hw0 : 0 ≤ w := interior_subset hw
    have := hE w hw0
    positivity
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hv) hv
  simp only [f] at this
  simp at this
  linarith

private lemma scalar_neg {c x v R : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hv : v ≤ 0) (hR : x ≤ R) :
    x * (v / (x ^ 2 + c)) < 1 ∧
    (v - c * (v / (x ^ 2 + c))) ^ 2 / 2 + c * (-Real.log (1 - x * (v / (x ^ 2 + c))) -
      x * (v / (x ^ 2 + c))) ≤ v ^ 2 * (R ^ 2 / (R ^ 2 + c) / 2) := by
  have hD : 0 < x ^ 2 + c := by positivity
  have hR0 : 0 < R := hx.trans_le hR
  set y := -(x * (v / (x ^ 2 + c))) with hy
  have hy0 : 0 ≤ y := by
    rw [hy, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos hx.le (div_nonpos_of_nonpos_of_nonneg hv hD.le)
  refine ⟨by linarith, ?_⟩
  have h1 : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hy0)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hy0 3]
  rw [show 1 - x * (v / (x ^ 2 + c)) = 1 + y by rw [hy]; ring]
  have h2 : (v - c * (v / (x ^ 2 + c))) ^ 2 / 2 + c * (y ^ 2 / 2) = v ^ 2 * (x ^ 2 / (x ^ 2 + c) / 2) := by
    rw [hy]; field_simp; ring
  have h3 : x ^ 2 / (x ^ 2 + c) ≤ R ^ 2 / (R ^ 2 + c) := by
    rw [div_le_div_iff₀ hD (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hR 2) hc]
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg v)
  have h5 := mul_le_mul_of_nonneg_left h1 hc
  nlinarith

/-! ### Orders at most 2: the interpolation -/

section General
variable {n : ℕ}
local notation "𝔼" n => EuclideanSpace ℝ (Fin (n + 1))

private lemma abs_coord_le (z : 𝔼 n) (i : Fin (n + 1)) : |z i| ≤ ‖z‖ := by
  simpa using PiLp.norm_apply_le z i

private lemma integrable_of_le {F : (𝔼 n) → ℝ} (hF : Measurable F) (C l : ℝ)
    (h : ∀ z, |F z| ≤ Real.exp (C + l * ‖z‖)) : Integrable F (stdGaussian (𝔼 n)) := by
  refine ((integrable_exp_norm (n := n) l).const_mul (Real.exp C)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [← Real.exp_add]; exact h z

/-- The weight `e^(g(|z|) + x z₀)`. -/
private noncomputable def wt (g : ℝ → ℝ) (x : ℝ) (z : 𝔼 n) : ℝ := Real.exp (g ‖z‖ + x * z 0)

private lemma measurable_wt {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) : Measurable (wt (n := n) g x) := by
  unfold wt; fun_prop

private lemma wt_exp_le {g : ℝ → ℝ} {C : ℝ} (hC : ∀ r, |g r| ≤ C) (x : ℝ) (y : ℝ) (z : 𝔼 n) :
    Real.exp (y * ‖z‖) * wt g x z ≤ Real.exp (C + (y + |x|) * ‖z‖) := by
  rw [wt, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := (abs_le.1 (hC ‖z‖)).2
  have h2 : x * z 0 ≤ |x| * ‖z‖ := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_coord_le z 0) (abs_nonneg x))
  linarith

private lemma integrable_mul_wt {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ r, |g r| ≤ C) (x : ℝ)
    {F : (𝔼 n) → ℝ} (hF : Measurable F) (D l : ℝ) (h : ∀ z, |F z| ≤ Real.exp (D + l * ‖z‖)) :
    Integrable (fun z => F z * wt g x z) (stdGaussian (𝔼 n)) := by
  refine integrable_of_le (hF.mul (measurable_wt hg x)) (D + C) (l + |x|) fun z => ?_
  have hw : 0 < wt g x z := Real.exp_pos _
  rw [abs_mul, abs_of_pos hw]
  refine (mul_le_mul_of_nonneg_right (h z) hw.le).trans ?_
  rw [Real.exp_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (wt_exp_le hC x l z) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

/-- The standard normal law with the weight `wt g x`. -/
private noncomputable def wtMeasure (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : Measure (𝔼 n) :=
  (stdGaussian (𝔼 n)).withDensity fun z => ENNReal.ofReal (wt g x z)

private lemma integral_wtMeasure {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) (F : (𝔼 n) → ℝ) :
    ∫ z, F z ∂(wtMeasure n g x) = ∫ z, F z * wt g x z ∂(stdGaussian (𝔼 n)) := by
  rw [wtMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_wt hg x).ennreal_ofReal (by simp)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show 0 ≤ wt g x z from (Real.exp_pos _).le), mul_comm]

private lemma integrableExpSet_wt {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ r, |g r| ≤ C) (x : ℝ)
    {X : (𝔼 n) → ℝ} (hX : Measurable X) (D l : ℝ) (h : ∀ z, |X z| ≤ D + l * ‖z‖) :
    interior (integrableExpSet X (wtMeasure n g x)) = Set.univ := by
  rw [interior_eq_univ]
  refine Set.eq_univ_of_forall fun t => ?_
  change Integrable _ _
  rw [wtMeasure, integrable_withDensity_iff (measurable_wt hg x).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have : ∀ z : 𝔼 n, (ENNReal.ofReal (wt g x z)).toReal = wt g x z := fun z =>
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  simp_rw [this]
  refine integrable_mul_wt hg hC x (by fun_prop) (|t| * D) (|t| * l) fun z => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  calc _ ≤ |t| * (D + l * ‖z‖) := mul_le_mul_of_nonneg_left (h z) (abs_nonneg t)
    _ = _ := by ring

/-- **The rotation identity**: `x E[f(|X|) z_j²] = E[f(|X|) z₀]` under the weight. -/
private lemma rotation_identity {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ r, |g r| ≤ C) {x : ℝ}
    (hx : 0 < x) (j : Fin n) :
    x * ∫ z : 𝔼 n, z j.succ ^ 2 * wt g x z ∂(stdGaussian (𝔼 n)) =
      ∫ z : 𝔼 n, z 0 * wt g x z ∂(stdGaussian (𝔼 n)) := by
  set μ := wtMeasure n g x with hμ
  have hint : ∀ i : Fin (n + 1), ∀ t, t ∈ interior (integrableExpSet (fun z : 𝔼 n => z i) μ) := fun i t => by
    rw [integrableExpSet_wt hg hC x (by fun_prop) 0 1 (fun z => by simpa using abs_coord_le z i)]
    trivial
  -- the two moment generating functions
  have hrot : ∀ y : ℝ, mgf (fun z : 𝔼 n => z j.succ) μ y = mgf (fun z : 𝔼 n => z 0) μ (√(x ^ 2 + y ^ 2) - x) := by
    intro y
    rw [mgf, mgf, integral_wtMeasure hg, integral_wtMeasure hg]
    have hn : ‖(EuclideanSpace.single 0 x + EuclideanSpace.single j.succ y : 𝔼 n)‖ =
        ‖(EuclideanSpace.single 0 √(x ^ 2 + y ^ 2) : 𝔼 n)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_succ, Fin.sum_univ_succ]
      have : ∀ k : Fin n, (EuclideanSpace.single 0 x + EuclideanSpace.single j.succ y : 𝔼 n) k.succ ^ 2 =
          if k = j then y ^ 2 else 0 := fun k => by
        by_cases hk : k = j <;> simp [hk]
      simp_rw [this]
      simp [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2), (Fin.succ_ne_zero j).symm]
    have h := integral_rotate hn fun r t => Real.exp (g r + t)
    convert! h using 1
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [wt, ← Real.exp_add, inner_add_left, EuclideanSpace.inner_single_left]
      congr 1; simp; ring
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [wt, ← Real.exp_add, EuclideanSpace.inner_single_left]
      congr 1; simp; ring
  set k : ℝ → ℝ := fun t => ∫ z : 𝔼 n, z 0 * Real.exp (t * z 0) ∂μ with hk
  have hroot : ∀ y : ℝ, HasDerivAt (fun y => √(x ^ 2 + y ^ 2) - x) (y / √(x ^ 2 + y ^ 2)) y := fun y => by
    have := (((hasDerivAt_pow 2 y).const_add (x ^ 2)).sqrt (by positivity)).sub_const x
    convert! this using 1
    simp; ring
  have hfirst : (fun y : ℝ => ∫ z : 𝔼 n, z j.succ * Real.exp (y * z j.succ) ∂μ) =
      fun y => k (√(x ^ 2 + y ^ 2) - x) * (y / √(x ^ 2 + y ^ 2)) := by
    ext y
    have h1 := hasDerivAt_mgf (hint j.succ y)
    have h2 := (hasDerivAt_mgf (hint 0 (√(x ^ 2 + y ^ 2) - x))).comp y (hroot y)
    rw [show mgf (fun z : 𝔼 n => z j.succ) μ = mgf (fun z : 𝔼 n => z 0) μ ∘ fun y => √(x ^ 2 + y ^ 2) - x from
      funext hrot] at h1
    exact h1.unique h2
  have hd1 := hasDerivAt_integral_pow_mul_exp_real (hint j.succ 0) 1
  have hd2 := hasDerivAt_integral_pow_mul_exp_real (hint 0 (√(x ^ 2 + 0 ^ 2) - x)) 1
  simp only [pow_one] at hd1 hd2
  have hd3 := (show HasDerivAt k _ (√(x ^ 2 + 0 ^ 2) - x) from hd2).comp (0 : ℝ) (hroot 0)
  have hquot := (hasDerivAt_id (0 : ℝ)).div ((hroot 0).add_const x) (by simp [Real.sqrt_sq hx.le, hx.ne'])
  have hd4 := hd3.mul hquot
  have hd5 := hd4.congr_of_eventuallyEq (f₁ := fun y : ℝ => ∫ z : 𝔼 n, z j.succ * Real.exp (y * z j.succ) ∂μ)
    (.of_forall fun y => (congrFun hfirst y).trans (by simp))
  have := hd1.unique hd5
  simp [hk, Real.sqrt_sq hx.le] at this
  rw [← integral_wtMeasure hg x (fun z => z j.succ ^ 2), ← integral_wtMeasure hg x (fun z => z 0), ← hμ, this]
  field_simp

/-- **The key inequality** (Jensen, and the replacement of the score by a quadratic function). -/
private lemma key_inequality {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ r, |g r| ≤ C) {x : ℝ}
    (hx : 0 < x) (v : ℝ) {τ : ℝ} (hτ : x * τ < 1) :
    v * ((∫ z : 𝔼 n, z 0 * wt g x z ∂(stdGaussian (𝔼 n))) / (∫ z : 𝔼 n, wt g x z ∂(stdGaussian (𝔼 n))) - x) -
        (∫ z : 𝔼 n, g ‖z‖ * wt g x z ∂(stdGaussian (𝔼 n))) / (∫ z : 𝔼 n, wt g x z ∂(stdGaussian (𝔼 n))) +
        (Real.log (∫ z : 𝔼 n, wt g x z ∂(stdGaussian (𝔼 n))) - x ^ 2 / 2) ≤
      (v - n / 2 * τ) ^ 2 / 2 + n / 2 * (-Real.log (1 - x * τ) - x * τ) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have iW : Integrable (wt (n := n) g x) (stdGaussian (𝔼 n)) := by
    simpa using integrable_mul_wt (n := n) hg hC x (F := fun _ => 1) measurable_const 0 0 (by simp)
  have i0 : Integrable (fun z : 𝔼 n => z 0 * wt g x z) (stdGaussian (𝔼 n)) :=
    integrable_mul_wt hg hC x (by fun_prop) 0 1 fun z => by
      have := Real.add_one_le_exp ‖z‖
      have := abs_coord_le z 0
      rw [zero_add, one_mul]; linarith
  have ij : ∀ j : Fin n, Integrable (fun z : 𝔼 n => z j.succ ^ 2 * wt g x z) (stdGaussian (𝔼 n)) := fun j =>
    integrable_mul_wt hg hC x (by fun_prop) 0 2 fun z => by
      have h1 := Real.add_one_le_exp ‖z‖
      have h2 : |z j.succ| ≤ Real.exp ‖z‖ := (abs_coord_le z _).trans (by linarith)
      rw [zero_add, abs_pow, two_mul, Real.exp_add, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have iL : Integrable (fun z : 𝔼 n => g ‖z‖ * wt g x z) (stdGaussian (𝔼 n)) :=
    integrable_mul_wt hg hC x (by fun_prop) C 0 fun z => by
      have := Real.add_one_le_exp C
      rw [zero_mul, add_zero]; linarith [hC ‖z‖]
  set Z := ∫ z : 𝔼 n, wt g x z ∂(stdGaussian (𝔼 n)) with hZ
  set I0 := ∫ z : 𝔼 n, z 0 * wt g x z ∂(stdGaussian (𝔼 n)) with hI0
  set IL := ∫ z : 𝔼 n, g ‖z‖ * wt g x z ∂(stdGaussian (𝔼 n)) with hIL
  have hZ0 : 0 < Z := integral_exp_pos iW
  let T : (𝔼 n) → ℝ := fun z =>
    (v - n / 2 * τ) * (z 0 - x) + x * τ / 2 * (∑ j : Fin n, z j.succ ^ 2 - n) - g ‖z‖
  -- the mean of `T`
  have eT : ∀ z : 𝔼 n, T z * wt g x z = (v - n / 2 * τ) * (z 0 * wt g x z) - (v - n / 2 * τ) * x * wt g x z +
      x * τ / 2 * (∑ j : Fin n, z j.succ ^ 2 * wt g x z) - x * τ / 2 * n * wt g x z - g ‖z‖ * wt g x z := by
    intro z; simp only [T]; rw [← Finset.sum_mul]; ring
  have iS : Integrable (fun z : 𝔼 n => ∑ j : Fin n, z j.succ ^ 2 * wt g x z) (stdGaussian (𝔼 n)) :=
    integrable_finsetSum _ fun j _ => ij j
  have j1 : Integrable (fun z : 𝔼 n => (v - n / 2 * τ) * (z 0 * wt g x z) - (v - n / 2 * τ) * x * wt g x z)
      (stdGaussian (𝔼 n)) := (i0.const_mul _).sub (iW.const_mul _)
  have j2 : Integrable (fun z : 𝔼 n => (v - n / 2 * τ) * (z 0 * wt g x z) - (v - n / 2 * τ) * x * wt g x z +
      x * τ / 2 * (∑ j : Fin n, z j.succ ^ 2 * wt g x z)) (stdGaussian (𝔼 n)) := j1.add (iS.const_mul _)
  have j3 : Integrable (fun z : 𝔼 n => (v - n / 2 * τ) * (z 0 * wt g x z) - (v - n / 2 * τ) * x * wt g x z +
      x * τ / 2 * (∑ j : Fin n, z j.succ ^ 2 * wt g x z) - x * τ / 2 * n * wt g x z) (stdGaussian (𝔼 n)) :=
    j2.sub (iW.const_mul _)
  have iT : Integrable (fun z : 𝔼 n => T z * wt g x z) (stdGaussian (𝔼 n)) := by
    simp_rw [eT]
    exact j3.sub iL
  have hT : ∫ z : 𝔼 n, T z * wt g x z ∂(stdGaussian (𝔼 n)) = v * (I0 - x * Z) - IL := by
    simp_rw [eT]
    rw [integral_sub j3 iL, integral_sub j2 (iW.const_mul _), integral_add j1 (iS.const_mul _),
      integral_sub (i0.const_mul _) (iW.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun j _ => ij j]
    have h : ∑ j : Fin n, ∫ z : 𝔼 n, z j.succ ^ 2 * wt g x z ∂(stdGaussian (𝔼 n)) = n * (I0 / x) := by
      rw [Finset.sum_congr rfl fun j _ => show _ = I0 / x by
        rw [eq_div_iff hx.ne', mul_comm]; exact rotation_identity hg hC hx j]
      simp
    rw [h, ← hZ, ← hI0, ← hIL]
    field_simp
    ring
  -- the exponential moment of `T`
  have eE : ∀ z : 𝔼 n, Real.exp (T z) * wt g x z = Real.exp (-(v - n / 2 * τ) * x - x * τ / 2 * n) *
      Real.exp (((v - n / 2 * τ) + x) * z 0 + x * τ / 2 * ∑ j : Fin n, z j.succ ^ 2) := by
    intro z
    simp only [T, wt, ← Real.exp_add]; congr 1; ring
  have iE : Integrable (fun z : 𝔼 n => Real.exp (T z) * wt g x z) (stdGaussian (𝔼 n)) := by
    simp_rw [eE]; exact (integral_exp_quad _ hτ).1.const_mul _
  have h1 : 0 < 1 - x * τ := by linarith
  have hE : ∫ z : 𝔼 n, Real.exp (T z) * wt g x z ∂(stdGaussian (𝔼 n)) =
      Real.exp ((v - n / 2 * τ) ^ 2 / 2 + n / 2 * (-Real.log (1 - x * τ) - x * τ) + x ^ 2 / 2) := by
    simp_rw [eE]
    rw [integral_const_mul, (integral_exp_quad _ hτ).2]
    have : (√(1 - x * τ))⁻¹ ^ n = Real.exp (n / 2 * -Real.log (1 - x * τ)) := by
      rw [← Real.exp_log (by positivity : 0 < (√(1 - x * τ))⁻¹ ^ n), Real.log_pow, Real.log_inv,
        Real.log_sqrt h1.le]
      congr 1; ring
    rw [this, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- Jensen's inequality through the tangent line
  set c := (v * (I0 - x * Z) - IL) / Z with hc
  have hJ : Real.exp c * Z ≤ ∫ z : 𝔼 n, Real.exp (T z) * wt g x z ∂(stdGaussian (𝔼 n)) := by
    have h2 : ∫ z : 𝔼 n, (Real.exp c * (1 - c) * wt g x z + Real.exp c * (T z * wt g x z)) ∂(stdGaussian (𝔼 n)) =
        Real.exp c * Z := by
      rw [integral_add (iW.const_mul _) (iT.const_mul _), integral_const_mul, integral_const_mul, hT, ← hZ]
      have : v * (I0 - x * Z) - IL = c * Z := by rw [hc]; field_simp
      rw [this]; ring
    rw [← h2]
    refine integral_mono ((iW.const_mul _).add (iT.const_mul _)) iE fun z => ?_
    have h3 := Real.add_one_le_exp (T z - c)
    have h4 : Real.exp (T z) = Real.exp c * Real.exp (T z - c) := by rw [← Real.exp_add]; congr 1; ring
    have h5 : 0 < Real.exp c * wt g x z := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    simp only [h4]
    nlinarith
  rw [hE] at hJ
  have hl := Real.log_le_log (by positivity) hJ
  rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp, Real.log_exp] at hl
  have e : v * (I0 / Z - x) - IL / Z = c := by rw [hc]; field_simp
  rw [e]; linarith

/-- The logarithm of the interpolated norm, times `s`. -/
private noncomputable def interp (n : ℕ) (L : ℝ → ℝ) (m κ s : ℝ) : ℝ :=
  Real.log (∫ z : 𝔼 n, wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n))) - (m - κ * s) ^ 2 / 2

private lemma hasDerivAt_interp {L : ℝ → ℝ} (hL : Measurable L) {C : ℝ} (hC : ∀ r, |L r| ≤ C) (m κ s : ℝ) :
    HasDerivAt (interp n L m κ)
      ((∫ z : 𝔼 n, (L ‖z‖ - κ * z 0) * wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n))) /
        (∫ z : 𝔼 n, wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n))) + κ * (m - κ * s)) s := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let X : (𝔼 n) → ℝ := fun z => L ‖z‖ - κ * z 0
  have hX : Measurable X := by fun_prop
  have hs : s ∈ interior (integrableExpSet X (wtMeasure n 0 m)) := by
    rw [integrableExpSet_wt (C := 0) measurable_zero (by simp) m hX C |κ| fun z => ?_]
    · trivial
    · refine (abs_sub _ _).trans (add_le_add (hC _) ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_coord_le z 0) (abs_nonneg κ)
  have hw : ∀ (t : ℝ) (z : 𝔼 n), Real.exp (t * X z) * wt 0 m z = wt (fun r => t * L r) (m - κ * t) z := by
    intro t z
    simp only [wt, X, ← Real.exp_add, Pi.zero_apply]; congr 1; ring
  have hmgf : ∀ t, mgf X (wtMeasure n 0 m) t =
      ∫ z : 𝔼 n, wt (fun r => t * L r) (m - κ * t) z ∂(stdGaussian (𝔼 n)) := fun t => by
    rw [mgf, integral_wtMeasure measurable_zero]; simp_rw [hw]
  have h1 := hasDerivAt_mgf hs
  rw [integral_wtMeasure measurable_zero] at h1
  simp_rw [mul_assoc, hw] at h1
  have hpos : 0 < mgf X (wtMeasure n 0 m) s := by
    rw [hmgf]
    refine integral_exp_pos ?_
    have := integrable_mul_wt (n := n) (hL.const_mul s) (C := |s| * C)
      (fun r => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC r) (abs_nonneg s)) (m - κ * s)
      (F := fun _ => 1) measurable_const 0 0 (by simp)
    simpa [wt] using this
  have h2 := h1.log hpos.ne'
  have h3 : HasDerivAt (fun s : ℝ => (m - κ * s) ^ 2 / 2) (-(κ * (m - κ * s))) s := by
    have := ((((hasDerivAt_id s).const_mul κ).const_sub m).pow 2).div_const 2
    convert! this using 1
    simp; ring
  have h4 := h2.sub h3
  rw [hmgf, sub_neg_eq_add] at h4
  convert! h4 using 1
  ext t
  simp only [interp, Pi.sub_apply, hmgf]

/-- The interpolation between the two norms. -/
private lemma interp_le {L : ℝ → ℝ} (hL : Measurable L) {C : ℝ} (hC : ∀ r, |L r| ≤ C) {m κ q : ℝ} (hq : 1 < q)
    (hx : ∀ s ∈ Set.Ioo 1 q, 0 < m - κ * s) {p P : ℝ → ℝ} (hP : ∀ s, HasDerivAt P (p s) s)
    (hp : ∀ s ∈ Set.Ioo 1 q, ∃ τ, (m - κ * s) * τ < 1 ∧ (κ * s - n / 2 * τ) ^ 2 / 2 +
      n / 2 * (-Real.log (1 - (m - κ * s) * τ) - (m - κ * s) * τ) ≤ (κ * s) ^ 2 * p s) :
    interp n L m κ 1 ≤ interp n L m κ q / q + κ ^ 2 * (P q - P 1) := by
  have hd : ∀ s : ℝ, 0 < s → HasDerivAt (fun s => interp n L m κ s / s + κ ^ 2 * P s) _ s := fun s hs =>
    ((hasDerivAt_interp (n := n) hL hC m κ s).div (hasDerivAt_id s) hs.ne').add ((hP s).const_mul (κ ^ 2))
  have hm : MonotoneOn (fun s => interp n L m κ s / s + κ ^ 2 * P s) (Set.Icc 1 q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 q)
      (fun s hs => (hd s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have hs0 : 0 < s := by linarith [hs.1]
    rw [(hd s hs0).deriv]
    obtain ⟨τ, hτ, hJ⟩ := hp s hs
    have hCs : ∀ r, |s * L r| ≤ |s| * C := fun r => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC r) (abs_nonneg s)
    have hk := (key_inequality (n := n) (hL.const_mul s) hCs (hx s hs) (κ * s) hτ).trans hJ
    have iL : Integrable (fun z : 𝔼 n => L ‖z‖ * wt (fun r => s * L r) (m - κ * s) z) (stdGaussian (𝔼 n)) :=
      integrable_mul_wt (hL.const_mul s) hCs _ (by fun_prop) C 0 fun z => by
        have := Real.add_one_le_exp C
        rw [zero_mul, add_zero]; linarith [hC ‖z‖]
    have i0 : Integrable (fun z : 𝔼 n => z 0 * wt (fun r => s * L r) (m - κ * s) z) (stdGaussian (𝔼 n)) :=
      integrable_mul_wt (hL.const_mul s) hCs _ (by fun_prop) 0 1 fun z => by
        have := Real.add_one_le_exp ‖z‖
        have := abs_coord_le z 0
        rw [zero_add, one_mul]; linarith
    have e1 : ∫ z : 𝔼 n, (L ‖z‖ - κ * z 0) * wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n)) =
        ∫ z : 𝔼 n, L ‖z‖ * wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n)) -
          κ * ∫ z : 𝔼 n, z 0 * wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n)) := by
      simp_rw [sub_mul, mul_assoc]
      rw [integral_sub iL (i0.const_mul κ), integral_const_mul]
    have e2 : ∫ z : 𝔼 n, s * L ‖z‖ * wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n)) =
        s * ∫ z : 𝔼 n, L ‖z‖ * wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n)) := by
      simp_rw [mul_assoc]; rw [integral_const_mul]
    rw [e2] at hk
    rw [e1]
    simp only [id, interp, mul_one]
    set Z := ∫ z : 𝔼 n, wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n))
    set I0 := ∫ z : 𝔼 n, z 0 * wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n))
    set IL := ∫ z : 𝔼 n, L ‖z‖ * wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n))
    rw [div_add' _ _ _ (by positivity)]
    refine div_nonneg ?_ (by positivity)
    rw [sub_div]
    rw [mul_div_assoc] at hk
    linear_combination hk + κ * s * mul_div_assoc' κ I0 Z * 0
  have := hm (Set.left_mem_Icc.2 hq.le) (Set.right_mem_Icc.2 hq.le) hq.le
  simp only [div_one] at this
  linarith

private lemma interp_eq {L : ℝ → ℝ} (hL : Measurable L) {C : ℝ} (hC : ∀ r, |L r| ≤ C) (m κ s : ℝ) :
    interp n L m κ s =
      Real.log (∫ r, Real.exp (s * L r) ∂(normLaw (EuclideanSpace.single 0 (m - κ * s) : 𝔼 n))) := by
  rw [normLaw, isoGaussian_one, integral_map (by fun_prop) (by fun_prop),
    integral_shift (m - κ * s) fun z : 𝔼 n => Real.exp (s * L ‖z‖)]
  have e : ∀ z : 𝔼 n, Real.exp ((m - κ * s) * z 0 - (m - κ * s) ^ 2 / 2) * Real.exp (s * L ‖z‖) =
      Real.exp (-((m - κ * s) ^ 2 / 2)) * wt (fun r => s * L r) (m - κ * s) z := fun z => by
    simp only [wt, ← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_const_mul, interp]
  have h : 0 < ∫ z : 𝔼 n, wt (fun r => s * L r) (m - κ * s) z ∂(stdGaussian (𝔼 n)) := by
    refine integral_exp_pos ?_
    have := integrable_mul_wt (n := n) (hL.const_mul s) (C := |s| * C)
      (fun r => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC r) (abs_nonneg s)) (m - κ * s)
      (F := fun _ => 1) measurable_const 0 0 (by simp)
    simpa [wt] using this
  rw [Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp]; ring

/-- The bound for the test functions `e^L`, for all norms `a ≠ b`. The order is at most 2 if `b < a`. -/
private lemma test_bound {α a b : ℝ} (hα : 1 < α) (hα2 : b < a → α ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    {L : ℝ → ℝ} (hL : Measurable L) {C : ℝ} (hC : ∀ r, |L r| ≤ C) :
    Real.log (∫ r, Real.exp (L r) ∂(normLaw (EuclideanSpace.single 0 a : 𝔼 n))) ≤
      Real.log (∫ r, Real.exp (α / (α - 1) * L r) ∂(normLaw (EuclideanSpace.single 0 b : 𝔼 n))) / (α / (α - 1)) +
        (α - 1) / α * (α * (a - b) ^ 2 / 2 * (2 * max a b ^ 2 / (2 * max a b ^ 2 + n))) := by
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hn : (0 : ℝ) ≤ n / 2 := by positivity
  set κ := (α - 1) * (a - b) with hκ
  set m := α * a - (α - 1) * b with hm
  set q := α / (α - 1) with hq
  have hq1 : 1 < q := by rw [hq, one_lt_div hα1]; linarith
  have hκ0 : κ ≠ 0 := mul_ne_zero hα1.ne' (sub_ne_zero.2 hab)
  have hκq : κ * q = α * (a - b) := by rw [hκ, hq]; field_simp
  have x1 : m - κ * 1 = a := by rw [hm, hκ]; ring
  have xq : m - κ * q = b := by rw [hκq, hm]; ring
  have h1 := interp_eq (n := n) hL hC m κ 1
  have h2 := interp_eq (n := n) hL hC m κ q
  rw [x1] at h1
  rw [xq] at h2
  simp only [one_mul] at h1
  rw [← h1, ← h2]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · -- the direction `a < b`
    have hκn : κ < 0 := mul_neg_of_pos_of_neg hα1 (by linarith)
    refine (interp_le (n := n) hL hC hq1 (fun s hs => ?_) (p := fun _ => b ^ 2 / (b ^ 2 + n / 2) / 2)
      (P := fun s => s * (b ^ 2 / (b ^ 2 + n / 2) / 2)) (fun s => by simpa using (hasDerivAt_id s).mul_const _)
      fun s hs => ?_).trans (add_le_add_right (le_of_eq ?_) _)
    · nlinarith [mul_lt_mul_of_neg_left hs.1 hκn]
    · have hx0 : 0 < m - κ * s := by nlinarith [mul_lt_mul_of_neg_left hs.1 hκn]
      have hxb : m - κ * s ≤ b := by nlinarith [mul_lt_mul_of_neg_left hs.2 hκn]
      have hv : κ * s ≤ 0 := by nlinarith [hs.1]
      exact ⟨_, scalar_neg hn hx0 hv hxb⟩
    · rw [max_eq_right hlt.le]
      have hb0 : 0 < b := by linarith
      have e : κ ^ 2 * (q - 1) = (α - 1) * (a - b) ^ 2 := by rw [hκ, hq]; field_simp; ring
      have e2 : 2 * b ^ 2 / (2 * b ^ 2 + n) = b ^ 2 / (b ^ 2 + n / 2) := by field_simp
      rw [e2, ← sub_mul, ← mul_assoc, e]; field_simp
  · -- the direction `b < a`
    have hκp : 0 < κ := mul_pos hα1 (by linarith)
    have ha0 : 0 < a := by linarith
    set B := (n / 2 : ℝ) / (n / 2 + a ^ 2) ^ 2 with hB
    have hB0 : 0 ≤ B := by positivity
    refine (interp_le (n := n) hL hC hq1 (fun s hs => ?_)
      (p := fun s => a ^ 2 / (a ^ 2 + n / 2) / 2 + B * ((m - κ * s) ^ 2 / 6 + m * (m - κ * s) / 3 - a ^ 2 / 2))
      (P := fun s => s * (a ^ 2 / (a ^ 2 + n / 2) / 2) + B * (-(m - κ * s) ^ 3 / (18 * κ) -
        m * (m - κ * s) ^ 2 / (6 * κ) - s * (a ^ 2 / 2))) (fun s => ?_)
      fun s hs => ?_).trans (add_le_add_right ?_ _)
    · nlinarith [mul_lt_mul_of_pos_left hs.2 hκp]
    · have hx := ((hasDerivAt_id s).const_mul κ).const_sub m
      have := ((hasDerivAt_id s).mul_const (a ^ 2 / (a ^ 2 + n / 2) / 2)).add
        (((((hx.pow 3).neg.div_const (18 * κ)).sub (((hx.pow 2).const_mul m).div_const (6 * κ))).sub
          ((hasDerivAt_id s).mul_const (a ^ 2 / 2))).const_mul B)
      convert! this using 1
      simp only [id]
      push_cast
      field_simp
      ring
    · have hx0 : 0 < m - κ * s := by nlinarith [mul_lt_mul_of_pos_left hs.2 hκp]
      have hv : 0 ≤ κ * s := by nlinarith [hs.1]
      obtain ⟨h3, h4⟩ := scalar_pos hn hx0 hv ha0
      exact ⟨_, h3, h4.trans (le_of_eq (by rw [← hB]; ring))⟩
    · rw [max_eq_left hgt.le]
      simp only [x1, xq]
      have e : κ ^ 2 * (q - 1) = (α - 1) * (a - b) ^ 2 := by rw [hκ, hq]; field_simp; ring
      have e2 : 2 * a ^ 2 / (2 * a ^ 2 + n) = a ^ 2 / (a ^ 2 + n / 2) := by field_simp
      have hQ : (a ^ 3 - b ^ 3) / 18 + m * (a ^ 2 - b ^ 2) / 6 - (a - b) * a ^ 2 / 2 ≤ 0 := by
        have h5 : (a ^ 2 + a * b + b ^ 2) / 18 + m * (a + b) / 6 - a ^ 2 / 2 ≤ 0 := by
          have : m ≤ 2 * a - b := by rw [hm]; nlinarith [hα2 hgt]
          nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ a + b), sq_nonneg (a - b)]
        nlinarith [mul_nonneg (by linarith : 0 ≤ a - b) (neg_nonneg.2 h5)]
      have e3 : κ ^ 2 * (q * (a ^ 2 / (a ^ 2 + n / 2) / 2) + B * (-b ^ 3 / (18 * κ) - m * b ^ 2 / (6 * κ) -
          q * (a ^ 2 / 2)) - (1 * (a ^ 2 / (a ^ 2 + n / 2) / 2) + B * (-a ^ 3 / (18 * κ) - m * a ^ 2 / (6 * κ) -
          1 * (a ^ 2 / 2)))) = κ ^ 2 * (q - 1) * (a ^ 2 / (a ^ 2 + n / 2) / 2) +
          κ * B * ((a ^ 3 - b ^ 3) / 18 + m * (a ^ 2 - b ^ 2) / 6) - B * (κ ^ 2 * (q - 1)) * (a ^ 2 / 2) := by
        field_simp; ring
      rw [e3, e, e2]
      have e4 : (α - 1) * (a - b) ^ 2 = κ * (a - b) := by rw [hκ]; ring
      have h6 := mul_nonneg (mul_nonneg hκp.le hB0) (neg_nonneg.2 hQ)
      have e5 : (α - 1) / α * (α * (a - b) ^ 2 / 2 * (a ^ 2 / (a ^ 2 + n / 2))) =
          (α - 1) * (a - b) ^ 2 * (a ^ 2 / (a ^ 2 + n / 2) / 2) := by field_simp
      rw [e5, e4]
      have h7 : κ * B * ((a ^ 3 - b ^ 3) / 18 + m * (a ^ 2 - b ^ 2) / 6) - B * (κ * (a - b)) * (a ^ 2 / 2) =
          -(κ * B * -((a ^ 3 - b ^ 3) / 18 + m * (a ^ 2 - b ^ 2) / 6 - (a - b) * a ^ 2 / 2)) := by ring
      linarith

end General

/-! ### From test functions to the Rényi moment -/

/-- The converse of Hölder's inequality: a bound for all test functions `e^L`, with `L` bounded, gives a bound for the moment. -/
private lemma renyiLE_of_test {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {α ε : ℝ} (hα : 1 < α) (h : ∀ L : ℝ → ℝ, Measurable L → (∃ C, ∀ r, |L r| ≤ C) →
      Real.log (∫ r, Real.exp (L r) ∂P) ≤ Real.log (∫ r, Real.exp (α / (α - 1) * L r) ∂Q) / (α / (α - 1)) +
        (α - 1) / α * ε) : RenyiLE α ε P Q := by
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  set q := α / (α - 1) with hq
  have hq1 : 1 < q := by rw [hq, one_lt_div hα1]; linarith
  have hq0 : 0 < q := by linarith
  set K := ENNReal.ofReal (Real.exp ((α - 1) / α * ε)) with hK
  have hKtop : K ≠ ∞ := ENNReal.ofReal_ne_top
  -- bounded functions that are bounded away from zero
  have step1 : ∀ (f : ℝ → ℝ) (δ N : ℝ), Measurable f → 0 < δ → (∀ r, δ ≤ f r) → (∀ r, f r ≤ N) →
      ∫⁻ r, ENNReal.ofReal (f r) ∂P ≤ (∫⁻ r, ENNReal.ofReal (f r) ^ q ∂Q) ^ (1 / q) * K := by
    intro f δ N hf hδ h1 h2
    have hf0 : ∀ r, 0 < f r := fun r => hδ.trans_le (h1 r)
    have hb := h (fun r => Real.log (f r)) (by fun_prop) ⟨max |Real.log δ| |Real.log N|, fun r => by
      have h3 := Real.log_le_log hδ (h1 r)
      have h4 := Real.log_le_log (hf0 r) (h2 r)
      exact abs_le_max_abs_abs h3 h4⟩
    simp_rw [Real.exp_log (hf0 _)] at hb
    have e : ∀ r, Real.exp (q * Real.log (f r)) = f r ^ q := fun r => by
      rw [Real.rpow_def_of_pos (hf0 r), mul_comm]
    simp_rw [e] at hb
    have hN : 0 < N := (hf0 0).trans_le (h2 0)
    have iP : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable N
      (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hf0 r).le]; exact h2 r)
    have iQ : Integrable (fun r => f r ^ q) Q := Integrable.of_bound (hf.pow_const q).aestronglyMeasurable (N ^ q)
      (ae_of_all _ fun r => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 r).le q)]
        exact Real.rpow_le_rpow (hf0 r).le (h2 r) hq0.le)
    have pP : 0 < ∫ r, f r ∂P := hδ.trans_le (by
      have := integral_mono (integrable_const δ) iP h1
      simpa using this)
    have pQ : 0 < ∫ r, f r ^ q ∂Q := (Real.rpow_pos_of_pos hδ q).trans_le (by
      have := integral_mono (integrable_const (δ ^ q)) iQ fun r => Real.rpow_le_rpow hδ.le (h1 r) hq0.le
      simpa using this)
    have hr : ∫ r, f r ∂P ≤ (∫ r, f r ^ q ∂Q) ^ (1 / q) * Real.exp ((α - 1) / α * ε) := by
      rw [← Real.exp_log pP, Real.rpow_def_of_pos pQ, ← Real.exp_add]
      refine Real.exp_le_exp.2 (hb.trans (le_of_eq ?_))
      ring
    simp_rw [ENNReal.ofReal_rpow_of_pos (hf0 _)]
    rw [← ofReal_integral_eq_lintegral_ofReal iP (ae_of_all _ fun r => (hf0 r).le),
      ← ofReal_integral_eq_lintegral_ofReal iQ (ae_of_all _ fun r => Real.rpow_nonneg (hf0 r).le q),
      ENNReal.ofReal_rpow_of_pos pQ, hK, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hr
  -- bounded nonnegative functions
  have step2 : ∀ (f : ℝ → ℝ) (N : ℝ), Measurable f → (∀ r, 0 ≤ f r) → (∀ r, f r ≤ N) →
      ∫⁻ r, ENNReal.ofReal (f r) ∂P ≤ (∫⁻ r, ENNReal.ofReal (f r) ^ q ∂Q) ^ (1 / q) * K := by
    intro f N hf h1 h2
    have h3 : ∀ δ : ℝ, 0 < δ → ∫⁻ r, ENNReal.ofReal (f r) ∂P ≤
        ((∫⁻ r, ENNReal.ofReal (f r) ^ q ∂Q) ^ (1 / q) + ENNReal.ofReal δ) * K := by
      intro δ hδ
      calc ∫⁻ r, ENNReal.ofReal (f r) ∂P ≤ ∫⁻ r, ENNReal.ofReal (f r + δ) ∂P :=
            lintegral_mono fun r => ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ (∫⁻ r, ENNReal.ofReal (f r + δ) ^ q ∂Q) ^ (1 / q) * K :=
            step1 _ δ (N + δ) (by fun_prop) hδ (fun r => by linarith [h1 r]) fun r => by linarith [h2 r]
        _ ≤ _ := by
            refine mul_le_mul_left ?_ K
            have := ENNReal.lintegral_Lp_add_le (μ := Q) (p := q) (f := fun r => ENNReal.ofReal (f r))
              (g := fun _ => ENNReal.ofReal δ) (by fun_prop) (by fun_prop) hq1.le
            simp only [Pi.add_apply, lintegral_const, measure_univ, mul_one] at this
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at this
            simp_rw [ENNReal.ofReal_add (h1 _) hδ.le]
            exact this
    have hlim : Filter.Tendsto (fun δ : ℝ => ((∫⁻ r, ENNReal.ofReal (f r) ^ q ∂Q) ^ (1 / q) + ENNReal.ofReal δ) * K)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (((∫⁻ r, ENNReal.ofReal (f r) ^ q ∂Q) ^ (1 / q) + ENNReal.ofReal 0) * K)) :=
      ENNReal.Tendsto.mul_const (tendsto_const_nhds.add
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)) (.inr hKtop)
    rw [ENNReal.ofReal_zero, add_zero] at hlim
    exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with δ hδ using h3 δ hδ)
  -- truncation of the density
  set g := P.rnDeriv Q with hg
  have hgm : Measurable g := Measure.measurable_rnDeriv P Q
  have step3 : ∀ N : ℕ, ∫⁻ r, min (g r) N ^ α ∂Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
    intro N
    set A := ∫⁻ r, min (g r) N ^ α ∂Q with hA
    have hfin : ∀ r, min (g r) (N : ℝ≥0∞) ≠ ∞ := fun r => ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
    have hAtop : A ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := (N : ℝ≥0∞) ^ α) (ENNReal.rpow_ne_top_of_nonneg hα0.le (ENNReal.natCast_ne_top N)) ?_
      calc A ≤ ∫⁻ _, (N : ℝ≥0∞) ^ α ∂Q := lintegral_mono fun r => ENNReal.rpow_le_rpow (min_le_right _ _) hα0.le
        _ = _ := by simp
    have h1 := step2 (fun r => (min (g r) (N : ℝ≥0∞) ^ (α - 1)).toReal) (((N : ℝ≥0∞) ^ (α - 1)).toReal)
      (by fun_prop) (fun r => ENNReal.toReal_nonneg) fun r =>
        ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hα1.le (ENNReal.natCast_ne_top N))
          (ENNReal.rpow_le_rpow (min_le_right _ _) hα1.le)
    simp_rw [ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hα1.le (hfin _)), ← ENNReal.rpow_mul] at h1
    rw [show (α - 1) * q = α by rw [hq]; field_simp, ← hA] at h1
    have h2 : A ≤ ∫⁻ r, min (g r) (N : ℝ≥0∞) ^ (α - 1) ∂P := by
      rw [← lintegral_rnDeriv_mul hPQ (by fun_prop)]
      refine lintegral_mono fun r => ?_
      calc min (g r) (N : ℝ≥0∞) ^ α = min (g r) (N : ℝ≥0∞) * min (g r) (N : ℝ≥0∞) ^ (α - 1) := by
            have := ENNReal.rpow_add_of_nonneg (x := min (g r) (N : ℝ≥0∞)) 1 (α - 1) zero_le_one hα1.le
            rwa [ENNReal.rpow_one, add_sub_cancel] at this
        _ ≤ _ := by gcongr; exact min_le_left _ _
    have h3 := ENNReal.rpow_le_rpow (h2.trans h1) hα0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ← ENNReal.rpow_mul, show 1 / q * α = α - 1 by rw [hq]; field_simp,
      hK, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      show (α - 1) / α * ε * α = (α - 1) * ε by field_simp] at h3
    rcases eq_or_ne A 0 with h0 | h0
    · rw [h0]; exact zero_le
    · have h4 : A ^ α = A ^ (α - 1) * A := by
        conv_rhs => rw [← ENNReal.rpow_one A, ← ENNReal.rpow_mul, one_mul]
        rw [← ENNReal.rpow_add _ _ h0 hAtop]; congr 1; ring
      rw [h4] at h3
      exact (ENNReal.mul_le_mul_iff_right (by simp [ENNReal.rpow_eq_zero_iff, h0, hAtop])
        (ENNReal.rpow_ne_top_of_nonneg hα1.le hAtop)).1 h3
  refine ⟨hPQ, ?_⟩
  have hmono := lintegral_tendsto_of_tendsto_of_monotone (μ := Q) (f := fun (N : ℕ) r => min (g r) (N : ℝ≥0∞) ^ α)
    (F := fun r => g r ^ α) (fun N => by fun_prop)
    (ae_of_all _ fun r N M hNM => ENNReal.rpow_le_rpow (min_le_min_left _ (by exact_mod_cast hNM)) hα0.le) (by
      filter_upwards [Measure.rnDeriv_lt_top P Q] with r hr
      obtain ⟨N₀, hN₀⟩ := ENNReal.exists_nat_gt hr.ne
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      rw [min_eq_left]
      exact hN₀.le.trans (by exact_mod_cast hN))
  exact le_of_tendsto' hmono step3

section General
variable {n : ℕ}
local notation "𝔼" n => EuclideanSpace ℝ (Fin (n + 1))

private lemma normLaw_ac (a b : ℝ) :
    normLaw (EuclideanSpace.single 0 a : 𝔼 n) ≪ normLaw (EuclideanSpace.single 0 b : 𝔼 n) := by
  have h : ∀ c : ℝ, normLaw (EuclideanSpace.single 0 c : 𝔼 n) =
      ((stdGaussian (𝔼 n)).withDensity fun z => ENNReal.ofReal (Real.exp (c * z 0 - c ^ 2 / 2))).map norm := by
    intro c
    rw [← map_shift, Measure.map_map (by fun_prop) (by fun_prop), normLaw, isoGaussian_one]; rfl
  rw [h, h]
  refine Measure.AbsolutelyContinuous.map ?_ (by fun_prop)
  exact (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun z => by simp [Real.exp_pos]))

/-- The bound for two shifts along the first axis. -/
private theorem renyiLE_axis {α a b : ℝ} (hα : 1 < α) (hα2 : b < a → α ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    RenyiLE α (α * (a - b) ^ 2 / 2 * (2 * max a b ^ 2 / (2 * max a b ^ 2 + n)))
      (normLaw (EuclideanSpace.single 0 a : 𝔼 n)) (normLaw (EuclideanSpace.single 0 b : 𝔼 n)) := by
  rcases eq_or_ne a b with rfl | hab
  · refine ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
    rw [lintegral_congr_ae ((Measure.rnDeriv_self _).mono fun r hr => by rw [hr])]
    simp
  · exact renyiLE_of_test (normLaw_ac a b) hα fun L hL ⟨C, hC⟩ => test_bound hα hα2 ha hb hab hL hC

end General

/-! ### The main theorems in each dimension -/

/-- **The local multiplier as a global bound, one direction at a time.** The bound holds for `D_α (P_v ‖ P_w)` if `‖v‖ ≤ ‖w‖`
(each order `α > 1`), and also if `‖w‖ < ‖v‖` and `1 < α ≤ 2`. -/
theorem renyiLE_normLaw_of_imp {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α)
    (v w : EuclideanSpace ℝ (Fin d)) (hα2 : ‖w‖ < ‖v‖ → α ≤ 2) :
    RenyiLE α (α * ‖v - w‖ ^ 2 / 2 * (2 * max ‖v‖ ‖w‖ ^ 2 / (2 * max ‖v‖ ‖w‖ ^ 2 + (d - 1))))
      (normLaw v) (normLaw w) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hv : normLaw v = normLaw (EuclideanSpace.single 0 ‖v‖ : EuclideanSpace ℝ (Fin (n + 1))) :=
    normLaw_eq_of_norm_eq (by simp)
  have hw : normLaw w = normLaw (EuclideanSpace.single 0 ‖w‖ : EuclideanSpace ℝ (Fin (n + 1))) :=
    normLaw_eq_of_norm_eq (by simp)
  rw [hv, hw]
  refine (renyiLE_axis hα hα2 (norm_nonneg v) (norm_nonneg w)).mono hα ?_
  have h1 : (‖v‖ - ‖w‖) ^ 2 ≤ ‖v - w‖ ^ 2 := sq_le_sq' (by
    have := norm_sub_norm_le w v; rw [norm_sub_rev] at this; linarith) (norm_sub_norm_le v w)
  have h2 : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [h2]
  gcongr

/-- **Orders at most 2: the exact local multiplier holds globally.** For `1 < α ≤ 2`, each dimension `d ≥ 1` and all mean vectors
`v`, `w`, the release of the norm has Rényi divergence at most `(α Δ² / 2) * 2 R² / (2 R² + d - 1)`, with `Δ = ‖v - w‖` and
`R = max ‖v‖ ‖w‖`. (For `d = 1` the multiplier is `1` if `R > 0`, and the statement has no amplification. If both mean vectors are zero,
the divergence and the bound are zero.) -/
theorem renyiLE_normLaw {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) (v w : EuclideanSpace ℝ (Fin d)) :
    RenyiLE α (α * ‖v - w‖ ^ 2 / 2 * (2 * max ‖v‖ ‖w‖ ^ 2 / (2 * max ‖v‖ ‖w‖ ^ 2 + (d - 1))))
      (normLaw v) (normLaw w) :=
  renyiLE_normLaw_of_imp hd hα v w fun _ => hα2

/-- **The direction from the smaller norm to the larger norm.** If `‖v‖ ≤ ‖w‖`, the bound holds for each order `α > 1`. -/
theorem renyiLE_normLaw_of_norm_le {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α) {v w : EuclideanSpace ℝ (Fin d)}
    (hvw : ‖v‖ ≤ ‖w‖) :
    RenyiLE α (α * ‖v - w‖ ^ 2 / 2 * (2 * max ‖v‖ ‖w‖ ^ 2 / (2 * max ‖v‖ ‖w‖ ^ 2 + (d - 1))))
      (normLaw v) (normLaw w) :=
  renyiLE_normLaw_of_imp hd hα v w fun h => absurd h (not_lt.2 hvw)

/-- **Orders above 2: the exact local multiplier fails, in each dimension `d ≥ 2`.** For each `α > 2` and each unit vector `u` there are
finite norms `a > b > 0` such that the bound fails for the mean vectors `a u` and `b u`. The proof is a limit argument and gives no
values for `a` and `b`; for `d = 3` see `not_renyiLE_normLaw3_of_two_lt`. -/
theorem exists_not_renyiLE_normLaw {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 2 < α)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ a b : ℝ, 0 < b ∧ b < a ∧
      ¬ RenyiLE α (α * (a - b) ^ 2 / 2 * (2 * a ^ 2 / (2 * a ^ 2 + (d - 1)))) (normLaw (a • u)) (normLaw (b • u)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨a, b, hb, hab, h⟩ := exists_not_renyiLE_aux (n := n) (by omega) hα
  refine ⟨a, b, hb, hab, ?_⟩
  have e : ∀ c : ℝ, normLaw (c • u) = normLaw (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin (n + 1))) :=
    fun c => normLaw_eq_of_norm_eq (by simp [norm_smul, hu])
  have h2 : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rwa [e, e, h2]

/-- **The threshold is the order 2, in each dimension `d ≥ 2`.** The exact local multiplier is a bound for all pairs of mean vectors if
and only if `α ≤ 2`. -/
theorem renyiLE_normLaw_iff {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 1 < α) :
    (∀ v w : EuclideanSpace ℝ (Fin d),
      RenyiLE α (α * ‖v - w‖ ^ 2 / 2 * (2 * max ‖v‖ ‖w‖ ^ 2 / (2 * max ‖v‖ ‖w‖ ^ 2 + (d - 1))))
        (normLaw v) (normLaw w)) ↔ α ≤ 2 := by
  refine ⟨fun h => ?_, fun h => renyiLE_normLaw (by omega) hα h⟩
  by_contra hlt
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  obtain ⟨a, b, hb, hab, hn⟩ := exists_not_renyiLE_normLaw hd (not_le.1 hlt) hu
  apply hn
  have := h (a • u) (b • u)
  rwa [← sub_smul, norm_smul, norm_smul, norm_smul, hu, mul_one, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_pos hb, abs_of_pos (hb.trans hab), max_eq_left hab.le] at this

end DPLean
