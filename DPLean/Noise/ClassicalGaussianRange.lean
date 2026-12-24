import DPLean.Core.GaussianTight
import DPLean.OneDirection.ImpliedGDP
import DPLean.Sampling.ClientFirstBound

/-!
# The exact range of the classical calibration of the Gaussian mechanism

## The setting

Let `Δ > 0`, `ε > 0` and `0 < δ < 1`. The textbook calibration of the Gaussian mechanism for a query with the sensitivity `Δ` is
`σ = Δ √(2 log (1.25/δ)) / ε`. The textbook statement has the hypothesis `ε < 1`, and it stays valid. This file is not about a failure
of a printed theorem. It gives the exact range of the budgets `ε > 0` for which the same formula gives `(ε, δ)`-DP.

The constant `1.25` is a parameter `c ≥ 1` here. With `z = √(2 log (c/δ))` the noise scale is `σ = Δ z / ε`. Let
`F_z(ε) = Φ(ε/(2z) - z) - e^ε Φ(-ε/(2z) - z)`. For a sensitivity bound `Δ`, the mechanism is `(ε, F_z(ε))`-DP. If an adjacent pair
reaches the distance `Δ`, then `F_z(ε)` is the least `δ` at the budget `ε`.

* `calibProfile z ε` is `F_z(ε)`. `ofReal_calibProfile`: it is the library value `deltaGauss ε (ε / z)`.
* `classicalZ c δ`, `classicalSigma c Δ ε δ`: the factor `z` and the noise scale. `classicalMech`: the mechanism `f + N(0, σ² I)`.
* `calibRatio ε z = h(ε, z) = e^{z²/2} F_z(ε)` and `classicalConst ε = c_*(ε)`, the supremum of `h(ε, z)` over `z > 0`.
* `classicalThreshold c = E_*(c)`: the uniform threshold of the constant `c`.

## The results

One `δ`:

* `calibProfile_strictMonoOn`, `tendsto_calibProfile_zero`, `tendsto_calibProfile_atTop`: `F_z` is strictly increasing on `[0, ∞)`, with
  the limits `0` and `1`.
* `calibProfile_interval`, `classical_interval`: for each `c ≥ 1` and each `δ` in `(0, 1)` the budgets `ε > 0` that satisfy the exact
  condition `F_z(ε) ≤ δ` form an interval `(0, E(δ)]`. `classicalMech_interval`: this is the exact set of the valid budgets for every
  query with an attained sensitivity `Δ > 0`.
* `calibProfile_delta5`, `deltaGauss_classical_delta5`: for the target `δ = 10⁻⁵` the least `δ` is below `10⁻⁵` at `ε = 8` and above
  `2 · 10⁻⁵` at `ε = 10`. For the mechanism: `classicalMech_valid_eight` and `classicalMech_fails_ten`.

All `δ` in `(0, 1)`:

* `classicalConst_spec`: for `ε > 0` the supremum `c_*(ε)` is attained at exactly one `z > 0`. `classical_forall_delta_iff`: the constant
  `c ≥ 1` is valid at the budget `ε > 0` for all `δ` if and only if `c_*(ε) ≤ c`. For `c = 1` no budget `ε > 0` is valid for all `δ`,
  because `c_*(ε) > 1` (`classicalConst_bounds`).
* `classical_uniform_iff` (each `c > 1`), `classicalMech_uniform_iff` (`c = 5/4`, attained sensitivity): the calibration is valid for all
  `δ` in `(0, 1)` if and only if `ε ≤ E_*`. The next two items also have the hypothesis `c > 1`.
* `classicalThreshold_equations`: `(E_*, z_*)` is the only pair of positive numbers with `h = B = c`, where
  `B(ε, z) = ε / (√(2π) z³) · exp (ε/2 - ε²/(8z²))` (`calibBound`).
* `classicalThreshold_worst_delta`: at `E_*` exactly one `δ_*` in `(0, 1)` gives equality. So the threshold is attained.
* `classicalThreshold_enclosure`: for `c = 5/4`, `3.78686019316 < E_* < 3.78686019317`. `classicalMech_valid` is the sufficient part, for
  `ε ≤ 3.78686019316` (the lower decimal bound).

The constant for `ε ≤ 1`:

* `classicalConst_one`: `1.01 < c_*(1) < 1.0101`. `classical_const_10101`, `classicalMech_valid_10101`: the constant `1.0101` in place of
  `1.25` is valid for all `0 < ε ≤ 1` and all `δ` in `(0, 1)`. `classical_const_101_fails`: at `ε = 1` the constant `1.01` fails the
  exact condition for some `δ` in `(0, 1)`. This is a statement about the profile. With `classicalMech_dp_iff` it gives a failure of the
  mechanism if the sensitivity is attained.

## The proof

For `z > 0` and `ε > 0` the derivative of `F_z` in `ε` is `e^ε (φ(t)/z - Φ(-t))` with `t = z + ε/(2z) > z`. The upper Mills inequality `Φ(-t) < φ(t)/t`
(`Phi_neg_lt_mills`) makes it positive. For the maximum in `z`: `∂h/∂z = z (h - B)` (`hasDerivAt_calibRatio`). The function
`K = e^{-z²/2} (h - B)` decreases up to `ε/√12` and then increases, with the limits `1` and `0`. So `K` has one zero, `h` increases before
it and decreases after it. The function `c_*` is continuous and strictly increasing on `ε > 0`. Its limit at `0` is `1` and it is not
bounded above. So each `c > 1` has exactly one threshold.

The numbers at `δ = 10⁻⁵` use the two Mills inequalities and rational bounds of `exp`. The threshold and `c_*(1)` use the alternating
series of `Φ` with `40` and `41` terms (`Phi_series_alternating`), Taylor bounds of `exp`, and `20` digits of `π`. One point `z` with
`h(E, z) > c` gives `c_*(E) > c`. One point `z < E/√12` with `h(E, z) < B(E, z) < c` gives `c_*(E) < c`.

## Limits

* Each statement that the mechanism is **not** private has the explicit hypothesis that an adjacent pair reaches the sensitivity `Δ`.
  For a loose bound `Δ` only the sufficient direction is true. The report also treats a sensitivity that is a supremum which is not
  attained; this file does not.
* `E_*` is the threshold for all `δ` together. For one small `δ` the range is larger. A numerical computation (not a theorem of this
  file) gives `E(10⁻⁵) ≈ 8.41977`, the ratios `F_z(8) / 10⁻⁵ ≈ 0.79706` and `F_z(10) / 10⁻⁵ ≈ 2.26537`, and `δ_* ≈ 0.89623`.
* The limits of `E(δ)` for `δ → 0` and `δ → 1` are not formalised.
* The exact calibration takes the least `σ > 0` with `deltaGauss ε (Δ/σ) ≤ δ`. It applies to every budget `ε > 0`, so it needs no such
  range. This file has no practical evaluation of the two calibrations.

## Earlier work

From the referee report `reviews/codex_scan8_fresh_check.md`, Section 2.7, and the later review
`reviews/codex_scan8_lean_audit_b8.md`, Section 3.6. The citation search is incomplete.

* Balle and Wang, arXiv 1805.06530: Theorem 1 is the classical guarantee for `ε, δ` in `(0, 1)`, and Theorem 8 is the exact Gaussian
  privacy criterion. Section 2.3 discusses the limitation of the classical scaling for large budgets.
* The limitation for large `ε` is known. Zhao et al., arXiv 1911.12060, Theorem 1 and Remark 2: for each fixed `δ` the formula fails above
  some budget, with four numerical upper thresholds. Vinterbo, arXiv 2012.10523, Section 4: the failure region of the classical scale,
  from the exact Gaussian criterion.
* The interval property for one `δ` follows easily from the exact criterion and the Mills inequality.
* We did not find the exact uniform threshold, the uniqueness of the worst `δ`, or the optimal constant `c_*(1)` in the sources that we
  searched. We also did not find the sufficient constant `1.0101` for `0 < ε ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### Part A: the Mills inequalities -/

private lemma phi_exp_mul (m z : ℝ) : Real.exp (2 * z * m) * phi (m + z) = phi (m - z) := by
  rw [phi_eq, phi_eq, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma phi_le_one (x : ℝ) : phi x ≤ 1 := by
  rw [phi_eq]
  have h1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    linarith [Real.pi_gt_three]
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

private lemma tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have h : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [h, ← mul_zero (√(2 * Real.pi))⁻¹]
  refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
  have h2 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  refine (tendsto_neg_atTop_atBot.comp (h2.atTop_div_const (r := 2) (by norm_num))).congr fun y => ?_
  simp [neg_div]

private lemma tendsto_Phi_neg_atTop : Tendsto (fun t => Phi (-t)) atTop (𝓝 0) :=
  tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot

private lemma hasDerivAt_Phi_neg (t : ℝ) : HasDerivAt (fun t => Phi (-t)) (-phi t) t := by
  refine ((hasDerivAt_Phi (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
  rw [phi_neg]; ring

/-- A function with a negative derivative on `(a, ∞)` and the limit `0` is positive. -/
private lemma pos_of_deriv_neg {f f' : ℝ → ℝ} {a : ℝ} (hd : ∀ t, a < t → HasDerivAt f (f' t) t)
    (hneg : ∀ t, a < t → f' t < 0) (hlim : Tendsto f atTop (𝓝 0)) {t : ℝ} (ht : a < t) : 0 < f t := by
  have hanti : StrictAntiOn f (Ioi a) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi a) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]; exact hneg x hx
  have h1 : f (t + 1) < f t := hanti ht (mem_Ioi.2 (by linarith : a < t + 1)) (by linarith)
  have h2 : 0 ≤ f (t + 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (t + 1)] with y hy
    exact hanti.antitoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hy
  linarith

/-- **The upper Mills inequality**: `Φ(-t) < φ(t) / t` for `t > 0`. -/
theorem Phi_neg_lt_mills {t : ℝ} (ht : 0 < t) : Phi (-t) < phi t / t := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => phi t / t - Phi (-t)) (-(phi t / t ^ 2)) t := fun t ht => by
    refine (((hasDerivAt_phi t).div (hasDerivAt_id t) ht.ne').sub (hasDerivAt_Phi_neg t)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hlim : Tendsto (fun t => phi t / t - Phi (-t)) atTop (𝓝 0) := by
    simpa using (tendsto_phi_atTop.div_atTop tendsto_id).sub tendsto_Phi_neg_atTop
  have := pos_of_deriv_neg hd (fun t ht => by have := phi_pos t; simp only [neg_lt_zero]; positivity) hlim ht
  linarith

/-- **The lower Mills inequality**: `t φ(t) / (1 + t²) < Φ(-t)`. -/
theorem mills_lt_Phi_neg {t : ℝ} (ht : 0 < t) : t / (1 + t ^ 2) * phi t < Phi (-t) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => Phi (-t) - t / (1 + t ^ 2) * phi t) (-(2 * phi t / (1 + t ^ 2) ^ 2)) t :=
    fun t ht => by
    have h0 : (1 + t ^ 2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    refine ((hasDerivAt_Phi_neg t).sub (((hasDerivAt_id t).div h1 h0).mul (hasDerivAt_phi t))).congr_deriv ?_
    simp only [id, Pi.div_apply]
    field_simp
    ring
  have hlim : Tendsto (fun t => Phi (-t) - t / (1 + t ^ 2) * phi t) atTop (𝓝 0) := by
    have h : Tendsto (fun t => t / (1 + t ^ 2) * phi t) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_phi_atTop
      · filter_upwards [eventually_ge_atTop 0] with t ht
        have := phi_pos t; positivity
      · filter_upwards [eventually_ge_atTop 0] with t ht
        refine mul_le_of_le_one_left (phi_pos t).le ((div_le_one (by positivity)).2 ?_)
        nlinarith [sq_nonneg (t - 1)]
    simpa using tendsto_Phi_neg_atTop.sub h
  have := pos_of_deriv_neg hd (fun t ht => by have := phi_pos t; simp only [neg_lt_zero]; positivity) hlim ht
  linarith

/-! ### Part B: the profile of the classical calibration -/

/-- The profile `F_z(e) = Φ(e/(2z) - z) - e^e Φ(-e/(2z) - z)`. If the noise scale is `σ = Δ z / e`, then `F_z(e)` is the least `δ`
of the Gaussian mechanism at the budget `e` (`ofReal_calibProfile`). -/
noncomputable def calibProfile (z e : ℝ) : ℝ := Phi (e / (2 * z) - z) - Real.exp e * Phi (-e / (2 * z) - z)

/-- `F_z(e)` is the library value `deltaGauss e (Δ / σ)` for `Δ / σ = e / z`. -/
theorem ofReal_calibProfile {z e : ℝ} (hz : 0 < z) (he : 0 < e) : ENNReal.ofReal (calibProfile z e) = deltaGauss e (e / z) := by
  rw [← ofReal_gaussCall (div_pos he hz), gaussCall_eq (div_pos he hz), calibProfile]
  have h1 : -e / (e / z) + e / z / 2 = e / (2 * z) - z := by field_simp; ring
  have h2 : -e / (e / z) - e / z / 2 = -e / (2 * z) - z := by field_simp; ring
  rw [h1, h2]

private lemma phi_shift {z : ℝ} (hz : 0 < z) (e : ℝ) : Real.exp e * phi (-e / (2 * z) - z) = phi (e / (2 * z) - z) := by
  rw [← phi_exp_mul (e / (2 * z)) z, ← phi_neg (-e / (2 * z) - z)]
  congr 2
  · field_simp
  · ring

private lemma neg_arg (z e : ℝ) : -e / (2 * z) - z = -(z + e / (2 * z)) := by ring

/-- The derivative in the budget. -/
private lemma hasDerivAt_calib_e {z : ℝ} (hz : 0 < z) (e : ℝ) :
    HasDerivAt (calibProfile z) (phi (e / (2 * z) - z) / z - Real.exp e * Phi (-e / (2 * z) - z)) e := by
  have h1 : HasDerivAt (fun e : ℝ => e / (2 * z) - z) (1 / (2 * z)) e := ((hasDerivAt_id e).div_const _).sub_const _
  have h2 : HasDerivAt (fun e : ℝ => -e / (2 * z) - z) (-1 / (2 * z)) e := ((hasDerivAt_neg e).div_const _).sub_const _
  refine (((hasDerivAt_Phi _).comp e h1).sub ((Real.hasDerivAt_exp e).mul ((hasDerivAt_Phi _).comp e h2))).congr_deriv ?_
  rw [← phi_shift hz e]
  simp only [Function.comp]
  field_simp
  ring

/-- **The profile is strictly increasing in the budget** (also at `0`). -/
theorem calibProfile_strictMonoOn {z : ℝ} (hz : 0 < z) : StrictMonoOn (calibProfile z) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (hasDerivAt_calib_e hz x).continuousAt.continuousWithinAt)
    fun e he => ?_
  rw [interior_Ici] at he
  have he : 0 < e := he
  rw [(hasDerivAt_calib_e hz e).deriv, ← phi_shift hz e, neg_arg, phi_neg]
  set t := z + e / (2 * z) with ht
  have htz : z < t := by have : 0 < e / (2 * z) := by positivity
                         linarith
  have h1 := Phi_neg_lt_mills (hz.trans htz)
  have h2 : phi t / t < phi t / z := div_lt_div_of_pos_left (phi_pos t) hz htz
  have := mul_pos (Real.exp_pos e) (sub_pos.2 (h1.trans h2))
  calc 0 < _ := this
    _ = _ := by ring

theorem calibProfile_zero (z : ℝ) : calibProfile z 0 = 0 := by simp [calibProfile]

theorem calibProfile_pos {z e : ℝ} (hz : 0 < z) (he : 0 < e) : 0 < calibProfile z e := by
  rw [← calibProfile_zero z]; exact calibProfile_strictMonoOn hz (mem_Ici.2 le_rfl) (mem_Ici.2 he.le) he

theorem calibProfile_lt_one (z e : ℝ) : calibProfile z e < 1 := by
  have := mul_pos (Real.exp_pos e) (Phi_pos (-e / (2 * z) - z))
  have := Phi_lt_one (e / (2 * z) - z)
  unfold calibProfile; linarith

theorem continuous_calibProfile {z : ℝ} (hz : 0 < z) : Continuous (calibProfile z) :=
  continuous_iff_continuousAt.2 fun e => (hasDerivAt_calib_e hz e).continuousAt

/-- The limit of the profile at the budget `0` from the right is `0`. -/
theorem tendsto_calibProfile_zero {z : ℝ} (hz : 0 < z) : Tendsto (calibProfile z) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuous_calibProfile hz).tendsto 0
  rw [calibProfile_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The limit of the profile for a budget that goes to infinity is `1`. -/
theorem tendsto_calibProfile_atTop {z : ℝ} (hz : 0 < z) : Tendsto (calibProfile z) atTop (𝓝 1) := by
  have hu : Tendsto (fun e : ℝ => e / (2 * z) - z) atTop atTop :=
    tendsto_atTop_add_const_right _ (-z) (tendsto_id.atTop_div_const (by positivity))
  have h2 : Tendsto (fun e : ℝ => Real.exp e * Phi (-e / (2 * z) - z)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun e : ℝ => phi (e / (2 * z) - z) / z) atTop (𝓝 0) := by
      simpa using (tendsto_phi_atTop.comp hu).div_const z
    refine squeeze_zero' (Eventually.of_forall fun e => (mul_pos (Real.exp_pos e) (Phi_pos _)).le) ?_ h3
    filter_upwards [eventually_gt_atTop 0] with e he
    have htz : z < z + e / (2 * z) := by have : 0 < e / (2 * z) := by positivity
                                         linarith
    rw [← phi_shift hz e, neg_arg, phi_neg, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos e).le
    exact (Phi_neg_lt_mills (hz.trans htz)).le.trans (div_le_div_of_nonneg_left (phi_pos _).le hz htz.le)
  have h := (tendsto_Phi_atTop.comp hu).sub h2
  rw [sub_zero] at h
  exact h

/-- **The interval property for one `z`.** For each `δ` in `(0, 1)` there is exactly one budget `E > 0` with `F_z(E) = δ`, and the
condition `F_z(e) ≤ δ` is the condition `e ≤ E`. -/
theorem calibProfile_interval {z δ : ℝ} (hz : 0 < z) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃! E, 0 < E ∧ calibProfile z E = δ ∧ ∀ e, 0 < e → (calibProfile z e ≤ δ ↔ e ≤ E) := by
  obtain ⟨b, hb1, hb0⟩ := (((tendsto_calibProfile_atTop hz).eventually (lt_mem_nhds h1)).and (eventually_gt_atTop 0)).exists
  obtain ⟨E, hE, hEδ⟩ := intermediate_value_Icc hb0.le (continuous_calibProfile hz).continuousOn
    (show δ ∈ Icc (calibProfile z 0) (calibProfile z b) from ⟨by rw [calibProfile_zero]; exact h0.le, hb1.le⟩)
  have hE0 : 0 < E := by
    rcases hE.1.eq_or_lt with h | h
    · rw [← h, calibProfile_zero] at hEδ; exact absurd hEδ h0.ne
    · exact h
  refine ⟨E, ⟨hE0, hEδ, fun e he => ?_⟩, fun E' hE' => ?_⟩
  · rw [← hEδ]; exact (calibProfile_strictMonoOn hz).le_iff_le (mem_Ici.2 he.le) (mem_Ici.2 hE0.le)
  · exact (calibProfile_strictMonoOn hz).injOn (mem_Ici.2 hE'.1.le) (mem_Ici.2 hE0.le) (hE'.2.1.trans hEδ.symm)

/-! ### Part C: the calibration ratio and its unique maximum in `z` -/

/-- The ratio `h(e, z) = e^{z²/2} F_z(e)`. For `δ = c e^{-z²/2}` the condition `F_z(e) ≤ δ` is `h(e, z) ≤ c`. -/
noncomputable def calibRatio (e z : ℝ) : ℝ := Real.exp (z ^ 2 / 2) * calibProfile z e

/-- The function `B(e, z) = e / (√(2π) z³) · exp (e/2 - e²/(8 z²))`. The ratio `h(e, ·)` has the derivative `z (h - B)`. -/
noncomputable def calibBound (e z : ℝ) : ℝ :=
  e / (√(2 * Real.pi) * z ^ 3) * Real.exp (e / 2 - e ^ 2 / (8 * z ^ 2))

private lemma calibBound_eq {z : ℝ} (hz : 0 < z) (e : ℝ) :
    calibBound e z = Real.exp (z ^ 2 / 2) * (e / z ^ 3 * phi (e / (2 * z) - z)) := by
  rw [phi_eq, calibBound]
  have h : Real.exp (e / 2 - e ^ 2 / (8 * z ^ 2)) = Real.exp (z ^ 2 / 2) * Real.exp (-(e / (2 * z) - z) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [h]
  field_simp

/-- The difference `K(z) = e^{-z²/2} (h(e, z) - B(e, z))`. -/
private noncomputable def calibDiff (e z : ℝ) : ℝ := calibProfile z e - e / z ^ 3 * phi (e / (2 * z) - z)

private lemma ratio_sub_bound {z : ℝ} (hz : 0 < z) (e : ℝ) :
    calibRatio e z - calibBound e z = Real.exp (z ^ 2 / 2) * calibDiff e z := by
  rw [calibBound_eq hz, calibRatio, calibDiff]; ring

private lemma hasDerivAt_arg {z : ℝ} (hz : 0 < z) (e : ℝ) :
    HasDerivAt (fun z : ℝ => e / (2 * z)) (-(e / (2 * z ^ 2))) z := by
  refine ((hasDerivAt_const z e).div ((hasDerivAt_id z).const_mul 2) (by simp; positivity)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The derivative of the profile in `z`. -/
private lemma hasDerivAt_calib_z {z : ℝ} (hz : 0 < z) (e : ℝ) :
    HasDerivAt (fun z => calibProfile z e) (-(e / z ^ 2 * phi (e / (2 * z) - z))) z := by
  have h1 := (hasDerivAt_arg hz e).sub (hasDerivAt_id z)
  have h2 : HasDerivAt (fun z : ℝ => -e / (2 * z) - z) (e / (2 * z ^ 2) - 1) z := by
    refine ((hasDerivAt_arg hz (-e)).sub (hasDerivAt_id z)).congr_deriv ?_
    ring
  refine (((hasDerivAt_Phi _).comp z h1).sub (((hasDerivAt_Phi _).comp z h2).const_mul (Real.exp e))).congr_deriv ?_
  rw [← mul_assoc, phi_shift hz e]
  simp only [Pi.sub_apply, id]
  field_simp
  ring

/-- **The derivative identity** `∂h/∂z = z (h - B)`. -/
theorem hasDerivAt_calibRatio {z : ℝ} (hz : 0 < z) (e : ℝ) :
    HasDerivAt (calibRatio e) (z * (calibRatio e z - calibBound e z)) z := by
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) z z := by
    refine ((hasDerivAt_pow 2 z).div_const 2).congr_deriv ?_
    simp
  refine (h1.exp.mul (hasDerivAt_calib_z hz e)).congr_deriv ?_
  rw [calibBound_eq hz, calibRatio]
  field_simp
  ring

private lemma hasDerivAt_calibDiff {z : ℝ} (hz : 0 < z) (e : ℝ) :
    HasDerivAt (calibDiff e) (e * phi (e / (2 * z) - z) / (4 * z ^ 6) * (12 * z ^ 2 - e ^ 2)) z := by
  have h1 := (hasDerivAt_phi _).comp z ((hasDerivAt_arg hz e).sub (hasDerivAt_id z))
  have h3 : HasDerivAt (fun z : ℝ => e / z ^ 3) (-(3 * e / z ^ 4)) z := by
    refine ((hasDerivAt_const z e).div (hasDerivAt_pow 3 z) (by positivity)).congr_deriv ?_
    field_simp
    ring
  refine ((hasDerivAt_calib_z hz e).sub (h3.mul h1)).congr_deriv ?_
  simp only [Pi.sub_apply, id, Function.comp]
  field_simp
  ring

private lemma tendsto_calibDiff_atTop {e : ℝ} (he : 0 < e) : Tendsto (calibDiff e) atTop (𝓝 0) := by
  have hu : Tendsto (fun z : ℝ => e / (2 * z) - z) atTop atBot := by
    have h1 : Tendsto (fun z : ℝ => e / (2 * z)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa [sub_eq_add_neg] using h1.add_atBot tendsto_neg_atTop_atBot
  have h1 : Tendsto (fun z => calibProfile z e) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_Phi_atBot.comp hu)
    · filter_upwards [eventually_gt_atTop 0] with z hz using (calibProfile_pos hz he).le
    · refine Eventually.of_forall fun z => ?_
      have := mul_pos (Real.exp_pos e) (Phi_pos (-e / (2 * z) - z))
      simp only [calibProfile, Function.comp]; linarith
  have h2 : Tendsto (fun z : ℝ => e / z ^ 3 * phi (e / (2 * z) - z)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 3) (by norm_num)) : Tendsto (fun z : ℝ => e / z ^ 3) atTop (𝓝 0))
    · filter_upwards [eventually_gt_atTop 0] with z hz
      have := phi_pos (e / (2 * z) - z); positivity
    · filter_upwards [eventually_gt_atTop 0] with z hz
      exact mul_le_of_le_one_right (by positivity) (phi_le_one _)
  have h := h1.sub h2
  rw [sub_zero] at h
  exact h

/-- The limit of the profile for `z → 0` is `1`. -/
private lemma tendsto_calib_z_zero {e : ℝ} (he : 0 < e) : Tendsto (fun z => calibProfile z e) (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun z : ℝ => e / (2 * z)) (𝓝[>] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show 0 < e / 2 by positivity)
    refine this.congr fun z => ?_
    rw [← div_eq_mul_inv, div_div]
  have hz0 : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z : ℝ => Phi (e / (2 * z) - z)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_Phi_atTop.comp ?_
    simpa [sub_eq_add_neg] using hu.atTop_add hz0.neg
  have h2 : Tendsto (fun z : ℝ => Phi (-e / (2 * z) - z)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_Phi_neg_atTop.comp (hz0.add_atTop hu)).congr fun z => ?_
    rw [neg_arg]; rfl
  have := h1.sub (h2.const_mul (Real.exp e))
  simp only [mul_zero, sub_zero] at this
  exact this

private lemma tendsto_calibRatio_zero {e : ℝ} (he : 0 < e) : Tendsto (calibRatio e) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun z : ℝ => Real.exp (z ^ 2 / 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun z : ℝ => Real.exp (z ^ 2 / 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := h.mul (tendsto_calib_z_zero he)
  rw [one_mul] at h2
  exact h2

/-- Near `z = 0` the difference is positive. -/
private lemma exists_calibDiff_pos {e b : ℝ} (he : 0 < e) (hb : 0 < b) : ∃ a, 0 < a ∧ a < b ∧ 0 < calibDiff e a := by
  have hz0 : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  -- `e^{-x} ≤ 2/x²` gives a linear bound for the last term
  have h3 : Tendsto (fun z : ℝ => e / z ^ 3 * phi (e / (2 * z) - z)) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun z : ℝ => 128 * Real.exp (e / 2) / e ^ 3 * z) (𝓝[>] 0) (𝓝 0) := by
      simpa using hz0.const_mul (128 * Real.exp (e / 2) / e ^ 3)
    refine squeeze_zero' ?_ ?_ hlin
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz : 0 < z := hz
      have := phi_pos (e / (2 * z) - z); positivity
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz : 0 < z := hz
      set x := e ^ 2 / (8 * z ^ 2) with hx
      have hx0 : 0 < x := by positivity
      have hq := Real.quadratic_le_exp_of_nonneg hx0.le
      have h4 : Real.exp (-x) ≤ 2 / x ^ 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by positivity), inv_div]
        linarith
      have h5 : phi (e / (2 * z) - z) ≤ Real.exp (e / 2) * Real.exp (-x) := by
        have hk : (√(2 * Real.pi))⁻¹ ≤ 1 := by
          refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
          linarith [Real.pi_gt_three]
        rw [phi_eq, ← Real.exp_add]
        refine (mul_le_of_le_one_left (Real.exp_pos _).le hk).trans (Real.exp_le_exp.2 ?_)
        have : -(e / (2 * z) - z) ^ 2 / 2 = e / 2 + -x - z ^ 2 / 2 := by rw [hx]; field_simp; ring
        rw [this]; linarith [sq_nonneg z]
      calc e / z ^ 3 * phi (e / (2 * z) - z) ≤ e / z ^ 3 * (Real.exp (e / 2) * (2 / x ^ 2)) := by gcongr; exact h5.trans (by gcongr)
        _ = _ := by rw [hx]; field_simp; ring
  have h : Tendsto (calibDiff e) (𝓝[>] 0) (𝓝 1) := by
    have := (tendsto_calib_z_zero he).sub h3
    rw [sub_zero] at this
    exact this
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨a, ha, hab⟩ := ((h.eventually (lt_mem_nhds zero_lt_one)).and hev).exists
  exact ⟨a, hab.1, hab.2, ha⟩

/-- The sign of the difference: positive, then zero at one point `z₁ < e / √12`, then negative. -/
private lemma exists_peak {e : ℝ} (he : 0 < e) : ∃ z₁, 0 < z₁ ∧ z₁ < e / √12 ∧ calibDiff e z₁ = 0 ∧
    (∀ z, 0 < z → z < z₁ → 0 < calibDiff e z) ∧ ∀ z, z₁ < z → calibDiff e z < 0 := by
  set z₀ := e / √12 with hz₀
  have hs : (√12 : ℝ) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < z₀ := by positivity
  have hsq : 12 * z₀ ^ 2 = e ^ 2 := by rw [hz₀, div_pow, hs]; ring
  have hc : ∀ z, 0 < z → ContinuousAt (calibDiff e) z := fun z hz => (hasDerivAt_calibDiff hz e).continuousAt
  have hanti : StrictAntiOn (calibDiff e) (Ioc 0 z₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 z₀) (fun x hx => (hc x hx.1).continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    rw [(hasDerivAt_calibDiff hx0 e).deriv]
    have := phi_pos (e / (2 * x) - x)
    exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [hx.2, hx.1])
  have hmono : StrictMonoOn (calibDiff e) (Ici z₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici z₀) (fun x hx => (hc x (h0.trans_le hx)).continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx1 : z₀ < x := hx
    have hx0 : 0 < x := h0.trans hx1
    rw [(hasDerivAt_calibDiff hx0 e).deriv]
    have := phi_pos (e / (2 * x) - x)
    exact mul_pos (by positivity) (by nlinarith)
  have hneg : ∀ z, z₀ ≤ z → calibDiff e z < 0 := fun z hz => by
    have h1 : calibDiff e z < calibDiff e (z + 1) := hmono hz (mem_Ici.2 (by linarith)) (by linarith)
    have h2 : calibDiff e (z + 1) ≤ 0 := by
      refine ge_of_tendsto (tendsto_calibDiff_atTop he) ?_
      filter_upwards [eventually_ge_atTop (z + 1)] with y hy
      exact hmono.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hy
    linarith
  obtain ⟨a, ha0, hab, ha⟩ := exists_calibDiff_pos he h0
  obtain ⟨z₁, hz₁, hz₁0⟩ := intermediate_value_Icc' hab.le (f := calibDiff e)
    (fun x hx => (hc x (ha0.trans_le hx.1)).continuousWithinAt) (show (0 : ℝ) ∈ Icc _ _ from ⟨(hneg z₀ le_rfl).le, ha.le⟩)
  have h1 : 0 < z₁ := ha0.trans_le hz₁.1
  have h2 : z₁ < z₀ := lt_of_le_of_ne hz₁.2 fun h => (hneg z₀ le_rfl).ne (h ▸ hz₁0)
  refine ⟨z₁, h1, h2, hz₁0, fun z hz hzz => ?_, fun z hz => ?_⟩
  · rw [← hz₁0]; exact hanti ⟨hz, (hzz.trans h2).le⟩ ⟨h1, h2.le⟩ hzz
  · rcases le_total z₀ z with h | h
    · exact hneg z h
    · rw [← hz₁0]; exact hanti ⟨h1, h2.le⟩ ⟨h1.trans hz, h⟩ hz

/-- The least constant for the budget `e`: the supremum of `h(e, z)` over `z > 0`. It is attained (`classicalConst_spec`). -/
noncomputable def classicalConst (e : ℝ) : ℝ := sSup (calibRatio e '' Ioi 0)

/-- **The unique maximum.** For `e > 0` there is `z₁` with `0 < z₁ < e / √12` and `h(e, z₁) = B(e, z₁) = c_*(e)`, and each other
`z > 0` has a strictly smaller ratio. So the supremum `c_*(e)` is attained at exactly one point. -/
theorem classicalConst_spec {e : ℝ} (he : 0 < e) : ∃ z₁, 0 < z₁ ∧ z₁ < e / √12 ∧ calibRatio e z₁ = classicalConst e ∧
    calibBound e z₁ = classicalConst e ∧ ∀ z, 0 < z → z ≠ z₁ → calibRatio e z < classicalConst e := by
  obtain ⟨z₁, h0, h1, hK, hpos, hneg⟩ := exists_peak he
  have hd : ∀ z, 0 < z → HasDerivAt (calibRatio e) (z * (Real.exp (z ^ 2 / 2) * calibDiff e z)) z := fun z hz => by
    rw [← ratio_sub_bound hz]; exact hasDerivAt_calibRatio hz e
  have hmono : StrictMonoOn (calibRatio e) (Ioc 0 z₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 z₁) (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hd x hx.1).deriv]
    exact mul_pos hx.1 (mul_pos (Real.exp_pos _) (hpos x hx.1 hx.2))
  have hanti : StrictAntiOn (calibRatio e) (Ici z₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici z₁) (fun x hx => (hd x (h0.trans_le hx)).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := h0.trans hx
    rw [(hd x hx0).deriv]
    exact mul_neg_of_pos_of_neg hx0 (mul_neg_of_pos_of_neg (Real.exp_pos _) (hneg x hx))
  have hlt : ∀ z, 0 < z → z ≠ z₁ → calibRatio e z < calibRatio e z₁ := fun z hz hne => by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmono ⟨hz, h.le⟩ ⟨h0, le_rfl⟩ h
    · exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
  have hmax : IsGreatest (calibRatio e '' Ioi 0) (calibRatio e z₁) := by
    refine ⟨⟨z₁, h0, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rcases eq_or_ne z z₁ with rfl | h
    · exact le_rfl
    · exact (hlt z hz h).le
  have hc : calibRatio e z₁ = classicalConst e := hmax.csSup_eq.symm
  refine ⟨z₁, h0, h1, hc, ?_, fun z hz hne => hc ▸ hlt z hz hne⟩
  have := ratio_sub_bound h0 e
  rw [hK, mul_zero] at this
  linarith

theorem calibRatio_le_classicalConst {e z : ℝ} (he : 0 < e) (hz : 0 < z) : calibRatio e z ≤ classicalConst e := by
  obtain ⟨z₁, -, -, h1, -, h2⟩ := classicalConst_spec he
  rcases eq_or_ne z z₁ with rfl | h
  · exact h1.le
  · exact (h2 z hz h).le

/-- A solution of `h = B` below `e / √12` is the maximum point. -/
private lemma eq_classicalConst_of_ratio_eq_bound {e z : ℝ} (he : 0 < e) (hz : 0 < z) (h : calibRatio e z = calibBound e z) :
    calibRatio e z = classicalConst e := by
  obtain ⟨z₁, h0, h1, hK, hpos, hneg⟩ := exists_peak he
  obtain ⟨z₂, h20, -, h2, h2B, -⟩ := classicalConst_spec he
  have hz' : ∀ y, 0 < y → calibRatio e y = calibBound e y → y = z₁ := fun y hy hyB => by
    have hD : calibDiff e y = 0 := by
      have := ratio_sub_bound hy e
      rw [hyB, sub_self] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (Real.exp_pos _).ne'
    rcases lt_trichotomy y z₁ with h | h | h
    · exact absurd hD (hpos y hy h).ne'
    · exact h
    · exact absurd hD (hneg y h).ne
  rw [hz' z hz h, ← hz' z₂ h20 (h2.trans h2B.symm), h2]

/-! ### Part D: the least constant as a function of the budget, and the threshold -/

private lemma calibRatio_strictMono {z e₁ e₂ : ℝ} (hz : 0 < z) (h1 : 0 ≤ e₁) (h : e₁ < e₂) :
    calibRatio e₁ z < calibRatio e₂ z :=
  mul_lt_mul_of_pos_left (calibProfile_strictMonoOn hz (mem_Ici.2 h1) (mem_Ici.2 (h1.trans h.le)) h) (Real.exp_pos _)

/-- The least constant is strictly increasing in the budget. -/
theorem classicalConst_strictMonoOn : StrictMonoOn classicalConst (Ioi 0) := by
  intro e₁ h1 e₂ h2 h
  obtain ⟨z, hz, -, hc, -, -⟩ := classicalConst_spec h1
  rw [← hc]
  exact (calibRatio_strictMono hz (le_of_lt h1) h).trans_le (calibRatio_le_classicalConst h2 hz)

/-- `1 < c_*(e) < e^{e²/24}`. So no constant `c ≤ 1` is sufficient for a positive budget, and `c_*(e) → 1` for `e → 0`. -/
theorem classicalConst_bounds {e : ℝ} (he : 0 < e) : 1 < classicalConst e ∧ classicalConst e < Real.exp (e ^ 2 / 24) := by
  obtain ⟨z₁, h0, h1, hK, hpos, hneg⟩ := exists_peak he
  obtain ⟨z, hz, hz1, hc, -, -⟩ := classicalConst_spec he
  constructor
  · -- `h` increases on `(0, z₁)` and has the limit `1` at `0`; use `h(z₁) > h(z₁/2) ≥ 1`
    have hd : ∀ z, 0 < z → HasDerivAt (calibRatio e) (z * (Real.exp (z ^ 2 / 2) * calibDiff e z)) z := fun z hz => by
      rw [← ratio_sub_bound hz]; exact hasDerivAt_calibRatio hz e
    have hmono : StrictMonoOn (calibRatio e) (Ioo 0 z₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 z₁) (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Ioo] at hx
      rw [(hd x hx.1).deriv]
      exact mul_pos hx.1 (mul_pos (Real.exp_pos _) (hpos x hx.1 hx.2))
    have hlim := tendsto_calibRatio_zero he
    have h2 : 1 ≤ calibRatio e (z₁ / 2) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (show 0 < z₁ / 2 by positivity)] with y hy
      exact hmono.monotoneOn ⟨hy.1, by linarith [hy.2]⟩ ⟨by linarith, by linarith⟩ hy.2.le
    have h3 : calibRatio e (z₁ / 2) < calibRatio e (3 * z₁ / 4) :=
      hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    exact (h2.trans_lt h3).trans_le (calibRatio_le_classicalConst he (by linarith))
  · rw [← hc, calibRatio]
    refine (mul_lt_of_lt_one_right (Real.exp_pos _) (calibProfile_lt_one z e)).trans_le (Real.exp_le_exp.2 ?_)
    have hs : (√12 : ℝ) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
    have : z ^ 2 ≤ e ^ 2 / 12 := by rw [← hs, ← div_pow]; gcongr
    linarith

/-- For one `z` the ratio grows at most linearly in the budget, with a slope that does not depend on `z`. -/
private lemma calibRatio_sub_le {a b e₁ e₂ z : ℝ} (ha : 0 < a) (hz : 0 < z) (h1 : a ≤ e₁) (h : e₁ ≤ e₂) (h2 : e₂ ≤ b) :
    calibRatio e₂ z - calibRatio e₁ z ≤ 3 * Real.exp (b / 2) / a * (e₂ - e₁) := by
  have hd : ∀ e, HasDerivAt (fun e => calibRatio e z)
      (Real.exp (z ^ 2 / 2) * (phi (e / (2 * z) - z) / z - Real.exp e * Phi (-e / (2 * z) - z))) e := fun e =>
    (hasDerivAt_calib_e hz e).const_mul _
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (f := fun e => calibRatio e z)
    (fun e _ => (hd e).continuousAt.continuousWithinAt) (fun e _ => (hd e).differentiableAt.differentiableWithinAt)
    (fun e he => ?_) e₁ ⟨h1, h.trans h2⟩ e₂ ⟨h1.trans h, h2⟩ h
  rw [interior_Icc] at he
  have he0 : 0 < e := ha.trans he.1
  rw [(hd e).deriv]
  have hP := mul_pos (Real.exp_pos e) (Phi_pos (-e / (2 * z) - z))
  -- `e^{z²/2} φ(u) / z = B(e, z) z² / e`
  set s := e / (3 * z) with hs
  have hs0 : 0 < s := by positivity
  have hx : Real.exp (-(e ^ 2 / (8 * z ^ 2))) ≤ 3 * z / e := by
    have h3 : s ≤ Real.exp (e ^ 2 / (8 * z ^ 2)) := by
      have h4 := Real.add_one_le_exp (e ^ 2 / (8 * z ^ 2))
      have h5 : e ^ 2 / (8 * z ^ 2) = 9 / 8 * s ^ 2 := by rw [hs]; field_simp; norm_num
      rw [h5] at h4 ⊢
      nlinarith [sq_nonneg (s - 1 / 2)]
    rw [Real.exp_neg, ← inv_div e (3 * z)]
    exact inv_anti₀ hs0 h3
  have hk : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    linarith [Real.pi_gt_three]
  have hphi : Real.exp (z ^ 2 / 2) * phi (e / (2 * z) - z) ≤ Real.exp (e / 2) * (3 * z / e) := by
    have h6 : Real.exp (z ^ 2 / 2) * phi (e / (2 * z) - z)
        = (√(2 * Real.pi))⁻¹ * (Real.exp (e / 2) * Real.exp (-(e ^ 2 / (8 * z ^ 2)))) := by
      rw [phi_eq, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
      congr 2
      field_simp; ring
    rw [h6]
    refine (mul_le_of_le_one_left (by positivity) hk).trans ?_
    gcongr
  calc Real.exp (z ^ 2 / 2) * (phi (e / (2 * z) - z) / z - Real.exp e * Phi (-e / (2 * z) - z))
      ≤ Real.exp (z ^ 2 / 2) * phi (e / (2 * z) - z) / z := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (e / 2) * (3 * z / e) / z := by gcongr
    _ = 3 * Real.exp (e / 2) / e := by field_simp
    _ ≤ 3 * Real.exp (b / 2) / a := by gcongr <;> linarith [he.1, he.2]

theorem continuousOn_classicalConst : ContinuousOn classicalConst (Ioi 0) := by
  -- the function is locally Lipschitz
  have key : ∀ {a b e₁ e₂ : ℝ}, 0 < a → a ≤ e₁ → e₁ ≤ e₂ → e₂ ≤ b →
      |classicalConst e₂ - classicalConst e₁| ≤ 3 * Real.exp (b / 2) / a * |e₂ - e₁| := fun {a b e₁ e₂} ha h1 h h2 => by
    have h10 : 0 < e₁ := ha.trans_le h1
    have h20 : 0 < e₂ := h10.trans_le h
    rw [abs_of_nonneg (sub_nonneg.2 (classicalConst_strictMonoOn.monotoneOn h10 h20 h)), abs_of_nonneg (sub_nonneg.2 h)]
    obtain ⟨z, hz, -, hc, -, -⟩ := classicalConst_spec h20
    have := calibRatio_sub_le ha hz h1 h h2
    have := calibRatio_le_classicalConst h10 hz
    linarith
  intro x hx
  have hx : 0 < x := hx
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
  set C := 3 * Real.exp (2 * x / 2) / (x / 2) with hC
  have hC0 : 0 < C := by positivity
  filter_upwards [Ioo_mem_nhds (show x / 2 < x by linarith) (show x < 2 * x by linarith),
    Metric.ball_mem_nhds x (div_pos hε hC0)] with y hy hyx
  rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hC0, mul_comm] at hyx
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hyx
  rcases le_total x y with h | h
  · exact key (by positivity) (by linarith) h hy.2.le
  · rw [abs_sub_comm, abs_sub_comm y x]; exact key (by positivity) hy.1.le h (by linarith)

/-- Each constant `c > 1` is the least constant of exactly one budget. -/
theorem existsUnique_classicalConst_eq {c : ℝ} (hc : 1 < c) : ∃! E, 0 < E ∧ classicalConst E = c := by
  have hlog : 0 < Real.log c := Real.log_pos hc
  -- a small budget
  obtain ⟨a, ha0, ha⟩ : ∃ a, 0 < a ∧ classicalConst a < c := by
    refine ⟨√(24 * Real.log c), by positivity, (classicalConst_bounds (by positivity)).2.trans_le ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by norm_num), Real.exp_log (by linarith)]
  -- a large budget
  obtain ⟨b, hb0, hb⟩ : ∃ b, 0 < b ∧ c < classicalConst b := by
    set z := √(2 * Real.log (2 * c)) with hz
    have hl2 : 0 < Real.log (2 * c) := Real.log_pos (by linarith)
    have hz0 : 0 < z := by positivity
    have hez : Real.exp (z ^ 2 / 2) = 2 * c := by
      rw [hz, Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by norm_num), Real.exp_log (by linarith)]
    obtain ⟨b, hb1, hb0⟩ := (((tendsto_calibProfile_atTop hz0).eventually
      (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).and (eventually_gt_atTop 0)).exists
    refine ⟨b, hb0, lt_of_lt_of_le ?_ (calibRatio_le_classicalConst hb0 hz0)⟩
    rw [calibRatio, hez]
    nlinarith
  have hab : a ≤ b := (classicalConst_strictMonoOn.le_iff_le ha0 hb0).1 (ha.trans hb).le
  obtain ⟨E, hE, hEc⟩ := intermediate_value_Icc hab
    (continuousOn_classicalConst.mono fun x hx => ha0.trans_le hx.1) (show c ∈ Icc _ _ from ⟨ha.le, hb.le⟩)
  have hE0 : 0 < E := ha0.trans_le hE.1
  exact ⟨E, ⟨hE0, hEc⟩, fun E' hE' => classicalConst_strictMonoOn.injOn hE'.1 hE0 (hE'.2.trans hEc.symm)⟩

/-! ### Part E: the calibration `σ = Δ √(2 log (c/δ)) / ε` -/

/-- The factor `z = √(2 log (c/δ))` of the classical calibration with the constant `c`. The textbook constant is `c = 5/4`. -/
noncomputable def classicalZ (c δ : ℝ) : ℝ := √(2 * Real.log (c / δ))

/-- The noise scale of the classical calibration: `σ = Δ √(2 log (c/δ)) / ε`. -/
noncomputable def classicalSigma (c Δ ε δ : ℝ) : ℝ := Δ * classicalZ c δ / ε

theorem classicalZ_pos {c δ : ℝ} (h0 : 0 < δ) (h1 : δ < c) : 0 < classicalZ c δ := by
  have := Real.log_pos ((one_lt_div h0).2 h1)
  unfold classicalZ; positivity

theorem classicalSigma_pos {c Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (h0 : 0 < δ) (h1 : δ < c) : 0 < classicalSigma c Δ ε δ :=
  div_pos (mul_pos hΔ (classicalZ_pos h0 h1)) hε

private lemma exp_classicalZ {c δ : ℝ} (h0 : 0 < δ) (h1 : δ < c) : Real.exp (classicalZ c δ ^ 2 / 2) = c / δ := by
  have := Real.log_pos ((one_lt_div h0).2 h1)
  rw [classicalZ, Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by norm_num), Real.exp_log (div_pos (h0.trans h1) h0)]

private lemma classicalZ_exp {c z : ℝ} (hc : 0 < c) (hz : 0 < z) : classicalZ c (c * Real.exp (-(z ^ 2 / 2))) = z := by
  have : c / (c * Real.exp (-(z ^ 2 / 2))) = Real.exp (z ^ 2 / 2) := by rw [Real.exp_neg]; field_simp
  rw [classicalZ, this, Real.log_exp, mul_div_cancel₀ _ (by norm_num), Real.sqrt_sq hz.le]

/-- The condition for one `δ`, with the ratio. -/
private lemma profile_le_iff_ratio_le {c δ e : ℝ} (h0 : 0 < δ) (h1 : δ < c) :
    calibProfile (classicalZ c δ) e ≤ δ ↔ calibRatio e (classicalZ c δ) ≤ c := by
  rw [calibRatio, exp_classicalZ h0 h1, div_mul_eq_mul_div, div_le_iff₀ h0, mul_le_mul_iff_right₀ (h0.trans h1)]

/-- **Uniform validity.** The calibration with the constant `c ≥ 1` satisfies the exact Gaussian condition at the budget `e` for all
`δ` in `(0, 1)` if and only if `c_*(e) ≤ c`. -/
theorem classical_forall_delta_iff {c e : ℝ} (hc : 1 ≤ c) (he : 0 < e) :
    (∀ δ, 0 < δ → δ < 1 → calibProfile (classicalZ c δ) e ≤ δ) ↔ classicalConst e ≤ c := by
  have hc0 : 0 < c := by linarith
  constructor
  · intro h
    obtain ⟨z, hz, -, hzc, -, -⟩ := classicalConst_spec he
    by_contra hcon
    rw [not_le, ← hzc, calibRatio] at hcon
    have hlt : c * Real.exp (-(z ^ 2 / 2)) < calibProfile z e := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_comm]; exact hcon
    have := h _ (by positivity) (hlt.trans (calibProfile_lt_one z e))
    rw [classicalZ_exp hc0 hz] at this
    exact absurd this (not_le.2 hlt)
  · intro h δ h0 h1
    exact (profile_le_iff_ratio_le h0 (h1.trans_le hc)).2
      ((calibRatio_le_classicalConst he (classicalZ_pos h0 (h1.trans_le hc))).trans h)

/-- **The interval property.** For `0 < δ < 1` and `c ≥ 1` there is exactly one budget `E > 0` such that the least `δ` of the
calibration at `E` is `δ`, and the calibration satisfies the exact condition at the budget `e > 0` if and only if `e ≤ E`. -/
theorem classical_interval {c δ : ℝ} (hc : 1 ≤ c) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃! E, 0 < E ∧ calibProfile (classicalZ c δ) E = δ ∧ ∀ e, 0 < e → (calibProfile (classicalZ c δ) e ≤ δ ↔ e ≤ E) :=
  calibProfile_interval (classicalZ_pos h0 (h1.trans_le hc)) h0 h1

section Mechanism

variable {D : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian mechanism `f + N(0, σ² I)` with the classical noise scale `σ = Δ √(2 log (c/δ)) / ε`. -/
noncomputable def classicalMech {c Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (h0 : 0 < δ) (h1 : δ < c) (f : D → E) : D → Measure E :=
  (ShiftNoise.ofGDP (isoGaussian E (classicalSigma c Δ ε δ)) (classicalSigma c Δ ε δ) (classicalSigma_pos hΔ hε h0 h1)
    (isoGaussian_isGDPNoise (classicalSigma_pos hΔ hε h0 h1))).mech f

private lemma deltaGauss_classical {c Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (h0 : 0 < δ) (h1 : δ < c) :
    deltaGauss ε (Δ / classicalSigma c Δ ε δ) = ENNReal.ofReal (calibProfile (classicalZ c δ) ε) := by
  have hz := classicalZ_pos h0 h1
  rw [ofReal_calibProfile hz hε, classicalSigma]
  congr 1
  field_simp

/-- **Sufficient condition for the mechanism.** Only the sensitivity bound is necessary here. -/
theorem classicalMech_dp {c Δ ε δ δ' : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (h0 : 0 < δ) (h1 : δ < c) {Adj : D → D → Prop} {f : D → E}
    (hf : Sens Adj Δ f) (h : calibProfile (classicalZ c δ) ε ≤ δ') :
    DP Adj (Curve.approx ε (ENNReal.ofReal δ')) (classicalMech (c := c) hΔ hε h0 h1 f) := by
  refine (gaussian_mechanism_approx (classicalSigma_pos hΔ hε h0 h1) hΔ hf hε.le).mono (Curve.approx_mono le_rfl ?_)
  rw [deltaGauss_classical hΔ hε h0 h1]
  exact ENNReal.ofReal_le_ofReal h

/-- **Exact condition for the mechanism.** If an adjacent pair reaches the sensitivity `Δ`, the mechanism with the classical noise scale
for `(ε, δ)` is `(ε, δ')`-DP if and only if `F_z(ε) ≤ δ'` with `z = √(2 log (c/δ))`. -/
theorem classicalMech_dp_iff {c Δ ε δ δ' : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (h0 : 0 < δ) (h1 : δ < c) (h' : 0 ≤ δ')
    {Adj : D → D → Prop} {f : D → E} (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) :
    DP Adj (Curve.approx ε (ENNReal.ofReal δ')) (classicalMech (c := c) hΔ hε h0 h1 f) ↔
      calibProfile (classicalZ c δ) ε ≤ δ' := by
  rw [← ENNReal.ofReal_le_ofReal_iff h', ← deltaGauss_classical hΔ hε h0 h1]
  exact gaussian_mechanism_approx_iff _ hΔ hf hatt hε.le

/-- **The interval property for the mechanism.** For `0 < δ < 1` and `c ≥ 1` there is one budget `E₀ > 0` with this property: for each
query with an attained sensitivity `Δ > 0`, the classical calibration for `(ε, δ)` gives `(ε, δ)`-DP if and only if `ε ≤ E₀`. The budget
`E₀` depends only on `c` and `δ`. -/
theorem classicalMech_interval {c δ : ℝ} (hc : 1 ≤ c) (h0 : 0 < δ) (h1 : δ < 1) {Adj : D → D → Prop} {f : D → E} {Δ : ℝ}
    (hΔ : 0 < Δ) (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) :
    ∃! E₀, 0 < E₀ ∧ ∀ ε, ∀ hε : 0 < ε,
      (DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (classicalMech (c := c) hΔ hε h0 (h1.trans_le hc) f) ↔ ε ≤ E₀) := by
  obtain ⟨E₀, ⟨hE, -, h⟩, -⟩ := classical_interval hc h0 h1
  have key : ∀ ε, ∀ hε : 0 < ε,
      (DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (classicalMech (c := c) hΔ hε h0 (h1.trans_le hc) f) ↔ ε ≤ E₀) :=
    fun ε hε => (classicalMech_dp_iff hΔ hε h0 _ h0.le hf hatt).trans (h ε hε)
  refine ⟨E₀, ⟨hE, key⟩, fun E' hE' => le_antisymm ?_ ?_⟩
  · exact (key E' hE'.1).1 ((hE'.2 E' hE'.1).2 le_rfl)
  · exact (hE'.2 E₀ hE).1 ((key E₀ hE).2 le_rfl)

/-- **Uniform validity for the mechanism.** With an attained sensitivity, the calibration with the constant `c ≥ 1` gives `(ε, δ)`-DP for
all `δ` in `(0, 1)` if and only if `c_*(ε) ≤ c`. -/
theorem classicalMech_forall_delta_iff {c Δ ε : ℝ} (hc : 1 ≤ c) (hΔ : 0 < Δ) (hε : 0 < ε) {Adj : D → D → Prop} {f : D → E}
    (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) :
    (∀ δ, ∀ h0 : 0 < δ, ∀ h1 : δ < 1,
      DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (classicalMech (c := c) hΔ hε h0 (h1.trans_le hc) f)) ↔ classicalConst ε ≤ c := by
  rw [← classical_forall_delta_iff hc hε]
  exact forall_congr' fun δ => forall_congr' fun h0 => forall_congr' fun h1 =>
    classicalMech_dp_iff hΔ hε h0 (h1.trans_le hc) h0.le hf hatt

end Mechanism

/-! ### Part F: the threshold of a constant -/

/-- The uniform threshold of the constant `c`: the supremum of the budgets `e > 0` with `c_*(e) ≤ c`. For `c > 1` it is attained and it is
the only budget with `c_*(e) = c` (`classicalThreshold_spec`). -/
noncomputable def classicalThreshold (c : ℝ) : ℝ := sSup {e | 0 < e ∧ classicalConst e ≤ c}

theorem classicalThreshold_spec {c : ℝ} (hc : 1 < c) : 0 < classicalThreshold c ∧ classicalConst (classicalThreshold c) = c := by
  obtain ⟨E, ⟨hE, hEc⟩, -⟩ := existsUnique_classicalConst_eq hc
  have h : IsGreatest {e | 0 < e ∧ classicalConst e ≤ c} E :=
    ⟨⟨hE, hEc.le⟩, fun e he => (classicalConst_strictMonoOn.le_iff_le he.1 hE).1 (he.2.trans hEc.ge)⟩
  rw [classicalThreshold, h.csSup_eq]
  exact ⟨hE, hEc⟩

theorem classicalConst_le_iff {c e : ℝ} (hc : 1 < c) (he : 0 < e) : classicalConst e ≤ c ↔ e ≤ classicalThreshold c := by
  obtain ⟨h0, h1⟩ := classicalThreshold_spec hc
  conv_lhs => rw [← h1]
  exact classicalConst_strictMonoOn.le_iff_le he h0

/-- **The uniform threshold.** The calibration with the constant `c > 1` satisfies the exact condition at the budget `e` for all `δ` in
`(0, 1)` if and only if `e ≤ E_*`. The threshold `E_*` is included. -/
theorem classical_uniform_iff {c e : ℝ} (hc : 1 < c) (he : 0 < e) :
    (∀ δ, 0 < δ → δ < 1 → calibProfile (classicalZ c δ) e ≤ δ) ↔ e ≤ classicalThreshold c :=
  (classical_forall_delta_iff hc.le he).trans (classicalConst_le_iff hc he)

/-- **The equations of the threshold.** There is exactly one pair `(E, z)` of positive numbers with `h(E, z) = B(E, z) = c`. Its first
component is the uniform threshold, and `z < E / √12`. -/
theorem classicalThreshold_equations {c : ℝ} (hc : 1 < c) : ∃ z, 0 < z ∧ z < classicalThreshold c / √12 ∧
    calibRatio (classicalThreshold c) z = c ∧ calibBound (classicalThreshold c) z = c ∧
    ∀ E' z', 0 < E' → 0 < z' → calibRatio E' z' = c → calibBound E' z' = c → E' = classicalThreshold c ∧ z' = z := by
  obtain ⟨h0, h1⟩ := classicalThreshold_spec hc
  obtain ⟨z, hz, hz1, h2, h3, h4⟩ := classicalConst_spec h0
  refine ⟨z, hz, hz1, h2.trans h1, h3.trans h1, fun E' z' hE' hz' hh hB => ?_⟩
  have h5 := eq_classicalConst_of_ratio_eq_bound hE' hz' (hh.trans hB.symm)
  have h6 : E' = classicalThreshold c := classicalConst_strictMonoOn.injOn hE' h0 (h5.symm.trans (hh.trans h1.symm))
  refine ⟨h6, ?_⟩
  by_contra hne
  have := h4 z' hz' hne
  rw [← h6, hh, h6, h1] at this
  exact lt_irrefl _ this

/-- **The worst `δ` is attained and unique.** At the threshold there is one `δ_*` strictly inside `(0, 1)` for which the least `δ` of the
calibration is equal to the target. For each other `δ` in `(0, 1)` it is strictly below the target. -/
theorem classicalThreshold_worst_delta {c : ℝ} (hc : 1 < c) : ∃ δ₀, 0 < δ₀ ∧ δ₀ < 1 ∧
    calibProfile (classicalZ c δ₀) (classicalThreshold c) = δ₀ ∧
    ∀ δ, 0 < δ → δ < 1 → δ ≠ δ₀ → calibProfile (classicalZ c δ) (classicalThreshold c) < δ := by
  have hc0 : 0 < c := by linarith
  obtain ⟨h0, h1⟩ := classicalThreshold_spec hc
  obtain ⟨z, hz, -, h2, -, h4⟩ := classicalConst_spec h0
  rw [h1] at h2 h4
  have heq : calibProfile z (classicalThreshold c) = c * Real.exp (-(z ^ 2 / 2)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne', mul_comm]; exact h2
  have hzz := classicalZ_exp hc0 hz
  refine ⟨c * Real.exp (-(z ^ 2 / 2)), by positivity, heq ▸ calibProfile_lt_one _ _, by rw [hzz, heq], fun δ hδ hδ1 hne => ?_⟩
  have hδc : δ < c := hδ1.trans hc
  have h5 := h4 _ (classicalZ_pos hδ hδc) (fun h => hne ?_)
  · rw [calibRatio, exp_classicalZ hδ hδc, div_mul_eq_mul_div, div_lt_iff₀ hδ] at h5
    exact lt_of_mul_lt_mul_left h5 hc0.le
  · rw [← h, Real.exp_neg, exp_classicalZ hδ hδc]; field_simp

/-! ### Part G: certified numbers -/

private lemma le_exp_of {x y b : ℝ} (k n : ℕ) (hy : 0 ≤ y) (hx : k * y ≤ x)
    (h : b ≤ (∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ)) ^ k) : b ≤ Real.exp x := by
  refine h.trans (le_trans ?_ (Real.exp_le_exp.2 hx))
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => by positivity) (Real.sum_le_exp_of_nonneg hy n) k

private lemma exp_le_of {x y b : ℝ} (k n : ℕ) (hn : 0 < n) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hx : x ≤ k * y)
    (h : (∑ i ∈ Finset.range n, y ^ i / (i.factorial : ℝ) + y ^ n * (n + 1) / (n.factorial * n)) ^ k ≤ b) : Real.exp x ≤ b := by
  refine (Real.exp_le_exp.2 hx).trans (le_trans ?_ h)
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_bound' hy hy1 hn) k

private lemma kappa_bounds : 0.39894228040143267793 ≤ (√(2 * Real.pi))⁻¹ ∧ (√(2 * Real.pi))⁻¹ ≤ 0.39894228040143267795 := by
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

private lemma Phi_between {x a b : ℝ} (hx : 0 ≤ x) (h1 : (a - 1 / 2) / 0.39894228040143267793 ≤ gaussSeries 40 x)
    (h2 : gaussSeries 41 x ≤ (b - 1 / 2) / 0.39894228040143267795) (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : a ≤ Phi x ∧ Phi x ≤ b := by
  have hκ := kappa_bounds
  have hκ0 : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have e1 := Phi_series_alternating 40 hx
  have e2 := Phi_series_alternating 41 hx
  rw [show ((-1 : ℝ)) ^ 40 = 1 by norm_num, one_mul] at e1
  rw [show ((-1 : ℝ)) ^ 41 = -1 by norm_num] at e2
  constructor
  · have : a - 1 / 2 ≤ (√(2 * Real.pi))⁻¹ * gaussSeries 40 x := by
      calc a - 1 / 2 = 0.39894228040143267793 * ((a - 1 / 2) / 0.39894228040143267793) := by field_simp
        _ ≤ (√(2 * Real.pi))⁻¹ * ((a - 1 / 2) / 0.39894228040143267793) :=
          mul_le_mul_of_nonneg_right hκ.1 (div_nonneg (by linarith) (by norm_num))
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hκ0.le
    linarith
  · have : (√(2 * Real.pi))⁻¹ * gaussSeries 41 x ≤ b - 1 / 2 := by
      calc _ ≤ (√(2 * Real.pi))⁻¹ * ((b - 1 / 2) / 0.39894228040143267795) := mul_le_mul_of_nonneg_left h2 hκ0.le
        _ ≤ 0.39894228040143267795 * ((b - 1 / 2) / 0.39894228040143267795) :=
          mul_le_mul_of_nonneg_right hκ.2 (div_nonneg (by linarith) (by norm_num))
        _ = _ := by field_simp
    linarith

private lemma calibRatio_two_mul {z m : ℝ} (hz : 0 < z) : calibRatio (2 * z * m) z
    = Real.exp (z ^ 2 / 2) * (Phi (m - z) - Real.exp (2 * z * m) * (1 - Phi (m + z))) := by
  have h1 : 2 * z * m / (2 * z) = m := by field_simp
  rw [calibRatio, calibProfile, neg_arg, h1, Phi_neg, add_comm z m]

/-- Certificate for a lower bound of the least constant, from one point `z`. -/
private lemma lt_classicalConst_of {z m a b p q c : ℝ} (hz : 0 < z) (hm : 0 < m) (hb0 : 0 ≤ b)
    (ha : a ≤ Real.exp (z ^ 2 / 2)) (hb : Real.exp (2 * z * m) ≤ b) (hp : p ≤ Phi (m - z)) (hq : q ≤ Phi (m + z))
    (hpos : 0 ≤ p - b * (1 - q)) (hc : c < a * (p - b * (1 - q))) : c < classicalConst (2 * z * m) := by
  refine hc.trans_le (le_trans ?_ (calibRatio_le_classicalConst (by positivity) hz))
  rw [calibRatio_two_mul hz]
  have h1 := Phi_lt_one (m + z)
  have h2 : Real.exp (2 * z * m) * (1 - Phi (m + z)) ≤ b * (1 - q) := mul_le_mul hb (by linarith) (by linarith) hb0
  exact mul_le_mul ha (by linarith) hpos (Real.exp_pos _).le

private lemma calibBound_mono {e z₁ z₂ : ℝ} (he : 0 < e) (h1 : 0 < z₁) (h : z₁ ≤ z₂) (h2 : 12 * z₂ ^ 2 ≤ e ^ 2) :
    calibBound e z₁ ≤ calibBound e z₂ := by
  have hd : ∀ z, 0 < z → HasDerivAt (calibBound e) (calibBound e z * ((e ^ 2 - 12 * z ^ 2) / (4 * z ^ 3))) z := fun z hz => by
    have hp : 0 < √(2 * Real.pi) := by positivity
    have d1 : HasDerivAt (fun z : ℝ => e / (√(2 * Real.pi) * z ^ 3)) (-(3 * e / (√(2 * Real.pi) * z ^ 4))) z := by
      refine ((hasDerivAt_const z e).div ((hasDerivAt_pow 3 z).const_mul _) (by positivity)).congr_deriv ?_
      field_simp
      ring
    have d2 : HasDerivAt (fun z : ℝ => e / 2 - e ^ 2 / (8 * z ^ 2)) (e ^ 2 / (4 * z ^ 3)) z := by
      refine (((hasDerivAt_const z (e ^ 2)).div ((hasDerivAt_pow 2 z).const_mul 8) (by positivity)).const_sub (e / 2)).congr_deriv ?_
      field_simp
      ring
    refine (d1.mul d2.exp).congr_deriv ?_
    rw [calibBound]
    field_simp
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc z₁ z₂) (fun x hx => (hd x (h1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (h1.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  have hx' := interior_subset hx
  have hx0 : 0 < x := h1.trans_le hx'.1
  rw [(hd x hx0).deriv]
  refine mul_nonneg (by unfold calibBound; positivity) (div_nonneg ?_ (by positivity))
  nlinarith [hx'.2, hx'.1]

/-- Certificate for an upper bound of the least constant: a point `z` below `e / √12` with `h(e, z) < B(e, z) < c`. -/
private lemma classicalConst_lt_of {z m a b p q r s t c : ℝ} (hz : 0 < z) (hm : 0 < m) (hm3 : 3 ≤ m ^ 2)
    (hs0 : 0 < s) (ha : Real.exp (z ^ 2 / 2) ≤ a) (hb : b ≤ Real.exp (2 * z * m)) (hp : Phi (m - z) ≤ p) (hq : Phi (m + z) ≤ q)
    (hq1 : q ≤ 1) (hs : s ≤ Real.exp (m ^ 2 / 2 - z * m)) (ht : Real.exp (m ^ 2 / 2 - z * m) ≤ t)
    (hr0 : 0 ≤ p - b * (1 - q)) (hr : a * (p - b * (1 - q)) ≤ r) (h1 : r < 0.39894228040143267793 * (2 * m / z ^ 2) / t)
    (h2 : 0.39894228040143267795 * (2 * m / z ^ 2) / s < c) : classicalConst (2 * z * m) < c := by
  have he : 0 < 2 * z * m := by positivity
  have hκ := kappa_bounds
  have hB : calibBound (2 * z * m) z = (√(2 * Real.pi))⁻¹ * (2 * m / z ^ 2) / Real.exp (m ^ 2 / 2 - z * m) := by
    have : 2 * z * m / 2 - (2 * z * m) ^ 2 / (8 * z ^ 2) = -(m ^ 2 / 2 - z * m) := by field_simp; ring
    rw [calibBound, this, Real.exp_neg]
    field_simp
  have hBl : r < calibBound (2 * z * m) z := by
    rw [hB]
    refine h1.trans_le ?_
    have := hκ.1
    gcongr
  have hBu : calibBound (2 * z * m) z < c := by
    rw [hB]
    refine lt_of_le_of_lt ?_ h2
    have := hκ.2
    gcongr
  have hh : calibRatio (2 * z * m) z ≤ r := by
    rw [calibRatio_two_mul hz]
    refine le_trans ?_ hr
    have h3 : b * (1 - q) ≤ Real.exp (2 * z * m) * (1 - Phi (m + z)) :=
      mul_le_mul hb (by linarith) (by linarith) (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right ha hr0)
  -- so `h < B` at `z`, and the maximum point is on the left of `z`
  obtain ⟨z₁, h0, -, hK, hpos, hneg⟩ := exists_peak he
  obtain ⟨z₂, h20, -, h22, h2B, -⟩ := classicalConst_spec he
  have hD : calibDiff (2 * z * m) z < 0 := by
    have := ratio_sub_bound hz (2 * z * m)
    by_contra hcon
    have := mul_nonneg (Real.exp_pos (z ^ 2 / 2)).le (not_lt.1 hcon)
    linarith
  have hle : z₂ ≤ z := by
    by_contra hcon
    have hD2 : calibDiff (2 * z * m) z₂ = 0 := by
      have := ratio_sub_bound h20 (2 * z * m)
      rw [h22, h2B, sub_self] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (Real.exp_pos _).ne'
    have h4 : z₁ ≤ z := by
      by_contra h5
      exact absurd (hpos z hz (not_le.1 h5)) (not_lt.2 hD.le)
    exact absurd hD2 (hneg z₂ (h4.trans_lt (not_le.1 hcon))).ne
  rw [← h2B]
  refine lt_of_le_of_lt (calibBound_mono he h20 hle ?_) hBu
  nlinarith [mul_le_mul_of_nonneg_left hm3 (sq_nonneg z)]

/-- `c_*(3.7868601931602) < 5/4` (the budget has more digits). -/
private lemma cert_threshold_lower : classicalConst (2 * 0.81571746340937902 * 2.3211837204836891952) < 5 / 4 := by
  have h1 := Phi_between (x := 2.3211837204836891952 - 0.81571746340937902) (a := 0.93389787713118) (b := 0.93389787713118335) (by norm_num)
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
  have h2 := Phi_between (x := 2.3211837204836891952 + 0.81571746340937902) (a := 0.99914628168424) (b := 0.99914628168424394) (by norm_num)
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
  have h3 : Real.exp (0.81571746340937902 ^ 2 / 2) ≤ 1.39472531636810536 :=
    exp_le_of (y := 0.81571746340937902 ^ 2 / 2) 1 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h4 : 44.117661647916822 ≤ Real.exp (2 * 0.81571746340937902 * 2.3211837204836891952) :=
    le_exp_of (y := 0.9467150482900499999603) 4 22 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h5 : 2.22669146443146726 ≤ Real.exp (2.3211837204836891952 ^ 2 / 2 - 0.81571746340937902 * 2.3211837204836891952) :=
    le_exp_of (y := 0.8005168355391506856344) 1 22 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h6 : Real.exp (2.3211837204836891952 ^ 2 / 2 - 0.81571746340937902 * 2.3211837204836891952) ≤ 2.22669146443146727 :=
    exp_le_of (y := 0.8005168355391506856345) 1 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact classicalConst_lt_of (r := 1.24999999999992) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3 h4 h1.2 h2.2
    (by norm_num) h5 h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `5/4 < c_*(3.78686019316949)` (the budget has more digits). -/
private lemma cert_threshold_upper : 5 / 4 < classicalConst (2 * 0.8157174634 * 2.32118372051607) := by
  have h1 := Phi_between (x := 2.32118372051607 - 0.8157174634) (a := 0.93389787713654) (b := 0.9338978771366) (by norm_num)
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
  have h2 := Phi_between (x := 2.32118372051607 + 0.8157174634) (a := 0.99914628168430) (b := 0.9991462816844) (by norm_num)
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
  have h3 : 1.39472531635743 ≤ Real.exp (0.8157174634 ^ 2 / 2) :=
    le_exp_of (y := 0.8157174634 ^ 2 / 2) 1 22 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h4 : Real.exp (2 * 0.8157174634 * 2.32118372051607) ≤ 44.1176616483266 :=
    exp_le_of (y := 0.9467150482923715796685) 4 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact lt_classicalConst_of (by norm_num) (by norm_num) (by norm_num) h3 h4 h1.1 h2.1 (by norm_num) (by norm_num)

/-- `c_*(1.00000000876) < 1.0101` (the budget has more digits). -/
private lemma cert_one_upper : classicalConst (2 * 0.1558214 * 3.2088019) < 1.0101 := by
  have h1 := Phi_between (x := 3.2088019 - 0.1558214) (a := 0.998867) (b := 0.9988670967) (by norm_num)
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
  have h2 := Phi_between (x := 3.2088019 + 0.1558214) (a := 0.999616) (b := 0.9996167589) (by norm_num)
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
  have h3 : Real.exp (0.1558214 ^ 2 / 2) ≤ 1.0122141452 :=
    exp_le_of (y := 0.1558214 ^ 2 / 2) 1 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h4 : 2.7182818522 ≤ Real.exp (2 * 0.1558214 * 3.2088019) :=
    le_exp_of (y := 0.2500000021903300000000) 4 22 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h5 : 104.3974 ≤ Real.exp (3.2088019 ^ 2 / 2 - 0.1558214 * 3.2088019) :=
    le_exp_of (y := 0.9296409624682290000000) 5 22 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h6 : Real.exp (3.2088019 ^ 2 / 2 - 0.1558214 * 3.2088019) ≤ 104.3975 :=
    exp_le_of (y := 0.9296409624682290000000) 5 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact classicalConst_lt_of (r := 1.01002) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3 h4 h1.2 h2.2
    (by norm_num) h5 h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `1.01 < c_*(0.999999974)` (the budget has more digits). -/
private lemma cert_one_lower : 1.01 < classicalConst (2 * 0.15583 * 3.2086247) := by
  have h1 := Phi_between (x := 3.2086247 - 0.15583) (a := 0.9988663) (b := 0.9988664) (by norm_num)
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
  have h2 := Phi_between (x := 3.2086247 + 0.15583) (a := 0.9996165) (b := 0.9996166) (by norm_num)
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
  have h3 : 1.0122155 ≤ Real.exp (0.15583 ^ 2 / 2) :=
    le_exp_of (y := 0.15583 ^ 2 / 2) 1 22 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h4 : Real.exp (2 * 0.15583 * 3.2086247) ≤ 2.7182818 :=
    exp_le_of (y := 0.2499999935005000000000) 4 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact lt_classicalConst_of (by norm_num) (by norm_num) (by norm_num) h3 h4 h1.1 h2.1 (by norm_num) (by norm_num)

/-- **The certified threshold of the textbook constant.** `3.78686019316 < E_* < 3.78686019317`. -/
theorem classicalThreshold_enclosure :
    3.78686019316 < classicalThreshold (5 / 4) ∧ classicalThreshold (5 / 4) < 3.78686019317 := by
  obtain ⟨h0, h1⟩ := classicalThreshold_spec (show (1 : ℝ) < 5 / 4 by norm_num)
  constructor
  · refine lt_trans (by norm_num) ((classicalConst_strictMonoOn.lt_iff_lt (mem_Ioi.2 (by norm_num)) h0).1
      (cert_threshold_lower.trans_eq h1.symm))
  · exact ((classicalConst_strictMonoOn.lt_iff_lt h0 (mem_Ioi.2 (by norm_num))).1
      (h1.trans_lt cert_threshold_upper)).trans (by norm_num)

/-- **The least constant for the budget `1`.** `1.01 < c_*(1) < 1.0101`. -/
theorem classicalConst_one : 1.01 < classicalConst 1 ∧ classicalConst 1 < 1.0101 := by
  constructor
  · exact cert_one_lower.trans (classicalConst_strictMonoOn (mem_Ioi.2 (by norm_num)) (mem_Ioi.2 one_pos) (by norm_num))
  · exact (classicalConst_strictMonoOn (mem_Ioi.2 one_pos) (mem_Ioi.2 (by norm_num)) (by norm_num)).trans cert_one_upper

/-- **The constant `1.0101` is sufficient for `ε ≤ 1`**: the exact condition is true for all `δ` in `(0, 1)`. -/
theorem classical_const_10101 {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (h0 : 0 < δ) (h1 : δ < 1) :
    calibProfile (classicalZ 1.0101 δ) ε ≤ δ :=
  (classical_forall_delta_iff (by norm_num) hε).2
    ((classicalConst_strictMonoOn.monotoneOn hε (mem_Ioi.2 one_pos) hε1).trans classicalConst_one.2.le) δ h0 h1

/-- **The constant `1.01` is not sufficient for `ε = 1`**: there is a `δ` in `(0, 1)` for which the exact condition fails. -/
theorem classical_const_101_fails : ∃ δ, 0 < δ ∧ δ < 1 ∧ δ < calibProfile (classicalZ 1.01 δ) 1 := by
  by_contra h
  push Not at h
  exact absurd ((classical_forall_delta_iff (by norm_num) one_pos).1 h) (not_le.2 classicalConst_one.1)

/-! ### Part H: the target `δ = 10⁻⁵` -/

private lemma z5_bounds : 4.844 < √(2 * Real.log 125000) ∧ √(2 * Real.log 125000) < 4.845 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    have : 4.844 ^ 2 / 2 < Real.log 125000 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_of_le_of_lt (exp_le_of (y := 0.977681) (b := 124950) 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    have : Real.log 125000 < 4.845 ^ 2 / 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      exact lt_of_lt_of_le (by norm_num) (le_exp_of (y := 0.978084) (b := 125010) 12 12 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    linarith

private lemma phi_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : phi y ≤ phi x := by
  rw [phi_eq, phi_eq]
  gcongr

private lemma phi_4018 : phi 4.018 < 0.000125 := by
  have h : 3200 ≤ Real.exp (4.018 ^ 2 / 2) := le_exp_of (y := 0.8969) 9 12 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [phi_eq, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  have := kappa_bounds.2
  norm_num at this h ⊢
  linarith

private lemma phi_3814 : 0.000275 < phi 3.814 := by
  have h : Real.exp (3.814 ^ 2 / 2) ≤ 1445 := exp_le_of (y := 0.90917) 8 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [phi_eq, neg_div, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
  have := kappa_bounds.1
  norm_num at this h ⊢
  linarith

/-- The two-sided bounds of the profile from the Mills inequalities, with `u = z - e/(2z)` and `v = z + e/(2z)`. -/
private lemma calibProfile_mills {z e : ℝ} (hz : 0 < z) (he : 0 < e) (hu : 0 < z - e / (2 * z)) :
    phi (z - e / (2 * z)) * ((z - e / (2 * z)) / (1 + (z - e / (2 * z)) ^ 2) - 1 / (z + e / (2 * z))) < calibProfile z e ∧
    calibProfile z e < phi (z - e / (2 * z)) *
      (1 / (z - e / (2 * z)) - (z + e / (2 * z)) / (1 + (z + e / (2 * z)) ^ 2)) := by
  have hE : Real.exp e * phi (z + e / (2 * z)) = phi (z - e / (2 * z)) := by
    have := phi_shift hz e
    rwa [neg_arg, phi_neg, ← neg_sub z (e / (2 * z)), phi_neg] at this
  have hP : calibProfile z e = Phi (-(z - e / (2 * z))) - Real.exp e * Phi (-(z + e / (2 * z))) := by
    rw [calibProfile, neg_arg, neg_sub]
  set u := z - e / (2 * z)
  set v := z + e / (2 * z)
  have hv : 0 < v := by positivity
  have a1 := Phi_neg_lt_mills hu
  have a2 := mills_lt_Phi_neg hu
  have b1 := mul_lt_mul_of_pos_left (Phi_neg_lt_mills hv) (Real.exp_pos e)
  have b2 := mul_lt_mul_of_pos_left (mills_lt_Phi_neg hv) (Real.exp_pos e)
  rw [← mul_div_assoc, hE] at b1
  rw [mul_left_comm, hE] at b2
  rw [hP]
  constructor
  · calc _ = u / (1 + u ^ 2) * phi u - phi u / v := by ring
      _ < _ := by linarith
  · calc _ < phi u / u - v / (1 + v ^ 2) * phi u := by linarith
      _ = _ := by ring

/-- `t / (1 + t²)` decreases for `t ≥ 1`. -/
private lemma div_one_add_sq_anti {s t : ℝ} (hs : 1 ≤ s) (h : s ≤ t) : t / (1 + t ^ 2) ≤ s / (1 + s ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ s * t - 1 by nlinarith)]

/-- **The classical calibration at `δ = 10⁻⁵`.** With `z = √(2 log 125000)`, that is, `z = √(2 log (1.25/δ))`: `F_z(8) < 10⁻⁵` and
`F_z(10) > 2 · 10⁻⁵`. -/
theorem calibProfile_delta5 : calibProfile (√(2 * Real.log 125000)) 8 < 1 / 100000 ∧
    2 / 100000 < calibProfile (√(2 * Real.log 125000)) 10 := by
  obtain ⟨h1, h2⟩ := z5_bounds
  set z := √(2 * Real.log 125000)
  have hz : 0 < z := by linarith
  constructor
  · have e1 : 8 / (2 * z) < 0.826 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hu : 4.018 < z - 8 / (2 * z) := by linarith
    have hv : z + 8 / (2 * z) < 5.671 := by linarith
    have hv1 : 1 ≤ z + 8 / (2 * z) := by have : 0 < 8 / (2 * z) := by positivity
                                         linarith
    refine (calibProfile_mills hz (by norm_num) (by linarith)).2.trans ?_
    have a1 := (phi_anti (by norm_num) hu.le).trans phi_4018.le
    have a2 := div_one_add_sq_anti hv1 hv.le
    have a3 : 1 / (z - 8 / (2 * z)) ≤ 1 / 4.018 := one_div_le_one_div_of_le (by norm_num) hu.le
    calc _ ≤ phi (z - 8 / (2 * z)) * (1 / 4.018 - 5.671 / (1 + 5.671 ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (phi_pos _).le
      _ ≤ 0.000125 * (1 / 4.018 - 5.671 / (1 + 5.671 ^ 2)) := mul_le_mul_of_nonneg_right a1 (by norm_num)
      _ < _ := by norm_num
  · have e1 : 1.031 < 10 / (2 * z) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have e2 : 10 / (2 * z) < 1.033 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hu : z - 10 / (2 * z) < 3.814 := by linarith
    have hu1 : 1 ≤ z - 10 / (2 * z) := by linarith
    have hv : 5.875 < z + 10 / (2 * z) := by linarith
    refine lt_trans ?_ (calibProfile_mills hz (by norm_num) (by linarith)).1
    have a1 := phi_3814.le.trans (phi_anti (by linarith) hu.le)
    have a2 := div_one_add_sq_anti hu1 hu.le
    have a3 : 1 / (z + 10 / (2 * z)) ≤ 1 / 5.875 := one_div_le_one_div_of_le (by norm_num) hv.le
    calc _ < (0.000275 : ℝ) * (3.814 / (1 + 3.814 ^ 2) - 1 / 5.875) := by norm_num
      _ ≤ phi (z - 10 / (2 * z)) * (3.814 / (1 + 3.814 ^ 2) - 1 / 5.875) := mul_le_mul_of_nonneg_right a1 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (phi_pos _).le

private lemma classicalZ_delta5 : classicalZ (5 / 4) (1 / 100000) = √(2 * Real.log 125000) := by
  rw [classicalZ]; norm_num

/-- The numbers for `δ = 10⁻⁵` with the library function `deltaGauss` and the classical noise scale `σ = Δ √(2 log (1.25/δ)) / ε`. At
`ε = 8` the least `δ` is below `10⁻⁵`. At `ε = 10` it is above `2 · 10⁻⁵`. -/
theorem deltaGauss_classical_delta5 {Δ : ℝ} (hΔ : 0 < Δ) :
    deltaGauss 8 (Δ / classicalSigma (5 / 4) Δ 8 (1 / 100000)) < ENNReal.ofReal (1 / 100000) ∧
    ENNReal.ofReal (2 / 100000) < deltaGauss 10 (Δ / classicalSigma (5 / 4) Δ 10 (1 / 100000)) := by
  rw [deltaGauss_classical hΔ (by norm_num) (by norm_num) (by norm_num),
    deltaGauss_classical hΔ (by norm_num) (by norm_num) (by norm_num), classicalZ_delta5]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 calibProfile_delta5.1,
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) calibProfile_delta5.2)).2 calibProfile_delta5.2⟩

section MechanismNumbers

variable {D : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Adj : D → D → Prop} {f : D → E} {Δ : ℝ}

/-- **Valid at `ε = 8`, `δ = 10⁻⁵`.** The Gaussian mechanism with the classical noise scale is `(8, 10⁻⁵)`-DP. -/
theorem classicalMech_valid_eight (hΔ : 0 < Δ) (hf : Sens Adj Δ f) :
    DP Adj (Curve.approx 8 (ENNReal.ofReal (1 / 100000)))
      (classicalMech (c := 5 / 4) (ε := 8) (δ := 1 / 100000) hΔ (by norm_num) (by norm_num) (by norm_num) f) :=
  classicalMech_dp hΔ _ _ _ hf (by rw [classicalZ_delta5]; exact calibProfile_delta5.1.le)

/-- **Not valid at `ε = 10`, `δ = 10⁻⁵`.** If an adjacent pair reaches the sensitivity, the Gaussian mechanism with the classical noise
scale for `(10, 10⁻⁵)` is not `(10, δ')`-DP for any `δ' ≤ 2 · 10⁻⁵`. In particular it is not `(10, 10⁻⁵)`-DP. -/
theorem classicalMech_fails_ten (hΔ : 0 < Δ) (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) {δ' : ℝ}
    (h0 : 0 ≤ δ') (h' : δ' ≤ 2 / 100000) :
    ¬ DP Adj (Curve.approx 10 (ENNReal.ofReal δ'))
      (classicalMech (c := 5 / 4) (ε := 10) (δ := 1 / 100000) hΔ (by norm_num) (by norm_num) (by norm_num) f) := by
  rw [classicalMech_dp_iff hΔ _ _ _ h0 hf hatt, classicalZ_delta5, not_le]
  exact h'.trans_lt calibProfile_delta5.2

/-- **Uniform validity of the textbook calibration.** For `0 < ε ≤ 3.78686019316` and each `δ` in `(0, 1)` the Gaussian mechanism with
`σ = Δ √(2 log (1.25/δ)) / ε` is `(ε, δ)`-DP. The textbook range `ε < 1` is a part of this. -/
theorem classicalMech_valid {ε δ : ℝ} (hΔ : 0 < Δ) (hf : Sens Adj Δ f) (hε : 0 < ε) (hε1 : ε ≤ 3.78686019316) (h0 : 0 < δ)
    (h1 : δ < 1) : DP Adj (Curve.approx ε (ENNReal.ofReal δ))
      (classicalMech (c := 5 / 4) hΔ hε h0 (h1.trans (by norm_num)) f) :=
  classicalMech_dp hΔ hε h0 _ hf
    ((classical_uniform_iff (by norm_num) hε).2 (hε1.trans classicalThreshold_enclosure.1.le) δ h0 h1)

/-- **The exact uniform range of the textbook calibration.** With an attained sensitivity, the mechanism with
`σ = Δ √(2 log (1.25/δ)) / ε` is `(ε, δ)`-DP for all `δ` in `(0, 1)` if and only if `ε ≤ E_*`, where
`3.78686019316 < E_* < 3.78686019317` (`classicalThreshold_enclosure`). -/
theorem classicalMech_uniform_iff {ε : ℝ} (hΔ : 0 < Δ) (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ)
    (hε : 0 < ε) : (∀ δ, ∀ h0 : 0 < δ, ∀ h1 : δ < 1, DP Adj (Curve.approx ε (ENNReal.ofReal δ))
      (classicalMech (c := 5 / 4) hΔ hε h0 (h1.trans_le (by norm_num)) f)) ↔ ε ≤ classicalThreshold (5 / 4) :=
  (classicalMech_forall_delta_iff (by norm_num) hΔ hε hf hatt).trans (classicalConst_le_iff (by norm_num) hε)

/-- **The smaller constant for `ε ≤ 1`.** For `0 < ε ≤ 1` and each `δ` in `(0, 1)` the Gaussian mechanism with
`σ = Δ √(2 log (1.0101/δ)) / ε` is `(ε, δ)`-DP. -/
theorem classicalMech_valid_10101 {ε δ : ℝ} (hΔ : 0 < Δ) (hf : Sens Adj Δ f) (hε : 0 < ε) (hε1 : ε ≤ 1) (h0 : 0 < δ) (h1 : δ < 1) :
    DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (classicalMech (c := 1.0101) hΔ hε h0 (h1.trans (by norm_num)) f) :=
  classicalMech_dp hΔ hε h0 _ hf (classical_const_10101 hε hε1 h0 h1)

end MechanismNumbers

end DPLean
