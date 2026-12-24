import DPLean.DiscreteGaussian.VectorStrict
import DPLean.DiscreteGaussian.WorstDirection
import Mathlib.Probability.Moments.SubGaussian

/-!
# The worst direction for the discrete Gaussian mechanism with the `ℓ₂` sensitivity `2`, for each noise level

**The setting.** A query returns a vector of `d` integers. The mechanism adds an independent discrete Gaussian number with the
parameter `σ > 0` to each coordinate (`a = 1 / σ` in the library). Two neighbouring inputs change the query by an integer vector `D`
with `‖D‖₂ ≤ 2`. The question is: which `D` is the worst, that is, which `D` has the largest exact parameter of Gaussian
differential privacy (GDP)? Let `μ(n) = dgMuShift (1 / σ) n` be the exact parameter of one coordinate with the shift `n`.
Up to signs and the order of the coordinates, the nonzero candidates are `(1)`, `(1, 1)`, `(1, 1, 1)`, `(1, 1, 1, 1)` and `(2)`.

**The results.** There is no condition on `σ > 0`.

* `dgWorst_isLeast_two_of_dim_le_three`: in the dimensions `1`, `2` and `3`, `μ(2)` is the smallest parameter that is valid for all
  integer shifts `D` with `‖D‖₂ ≤ 2`. The axis `2 e i` attains it. `isWorstShiftTwo_axis_of_dim_le_three` says the same with the
  predicate `IsWorstShiftTwo`.
* `dgWorst_two_exists_lt_of_dim_le_three`: in these dimensions the axis vectors `± 2 e i` are the only worst shifts. Each other shift
  in the ball has a valid parameter that is strictly smaller than `μ(2)`.
* `exists_lt_dgMuShift_two_of_sq_le_three`: in each dimension, a shift with `‖D‖₂² ≤ 3` has a valid parameter `0 ≤ μ < μ(2)`. The theorem
  does not give the least parameter of the shift.
* `dgWorst_two_forall_iff`: the exact reduction in each dimension `d ≥ 1`, for `μ ≥ 0`. `μ` is valid for the full ball if and only if
  `μ ≥ μ(2)` and `μ` is valid for each shift with exactly four nonzero entries, each `± 1`.
* `dgWorst_two_axis_or_four`: for `d ≥ 4`, at least one of `(2, 0, …, 0)` and `(1, 1, 1, 1, 0, …, 0)` is a worst shift
  (`IsWorstShiftTwo`: each `μ ≥ 0` that is valid for this shift is valid in the full ball). A tie is permitted. The theorem does not
  give a least parameter for the vector with four unit entries.
* `sqrt_three_mul_dgMuStar_lt`: the scalar inequality `√3 μ(1) < μ(2)` for `σ ≥ 4 / 9`.

The earlier theorem `dgWorst_isLeast_two` (`DPLean.DiscreteGaussian.WorstDirection`) proves that the axis is optimal in each positive
dimension when `σ ≥ 1`. This file proves it for each `σ > 0` in the dimensions one to three, and it strictly excludes all other shifts in
the ball there. The dimension one was known; the dimensions `2` and `3` are the new part.

**The scalar inequality is not sufficient for small noise.** The composition theorem gives the upper bound `√3 μ(1)` for the
parameter of `(1, 1, 1)`. This bound is not the exact parameter. By numbers (50 digits, grid `σ = 0.05, 0.055, …, 0.995` and
`1, 1.05, …, 5`), the inequality `√3 μ(1) ≤ μ(2)` fails at each grid point `σ ≤ 0.35` and holds at each larger grid point. So for small noise the proof
uses the exact testing problem of `(1, 1, 1)`, not the composition bound.

**The proof.** Let `q = exp (-a² / 2)`, let `Z` be the sum of the weights, and let `g j` be the normal level of the cut after `j`.
Then `μ(1) = 2 g 0` and `μ(2) = g 0 + g 1`, and the library gives `g 1 - g 0 > a`.

1. Large and intermediate noise, `a ≤ 2.25`. It is sufficient that `g 0 < 0.683 a`, because `(2 √3 - 2) · 0.683 < 1`. For `a ≤ 2` this
   follows from `Z ≥ √(2 π) / a` (Poisson summation) and the concavity of `Φ` on the positive half-line. For `2 ≤ a ≤ 2.25` it follows
   from `Z ≥ 1 + 2 q` and an upper bound for the Mills ratio.
2. Small noise, `a ≥ 2.25`, two unit entries: `√2 μ(1) < μ(2)` follows from `g 0 ≤ 1.2 a`.
3. Small noise, three unit entries. The likelihood ratio is an increasing function of `S = ⟨D, X⟩`. So it is sufficient to compare the
   tests `m ≤ S` with the Gaussian curve (`symIndist_of_windows`). By symmetry `m ≥ 2` is sufficient. The atoms near the diagonal give
   lower bounds of the tails of `S`. A sub-Gaussian bound gives upper bounds; here the translated theta sum is largest without a
   translation. The test `m = 2` needs a table with four ranges of `a`. The test `m = 3` is compared with `g 0 + g 1` term by term.
   The tests `m ≥ 4` have windows of at most `2.31 a`, and `μ(2) ≥ 2.33 a`.

**Limits.** One release; independent coordinates with one `σ`; integer shifts; the sensitivity `2` only. For `d ≥ 4` this file gives no
general comparison of the two remaining candidates. For `σ ≥ 1` the earlier theorem `dgWorst_isLeast_two` shows that the axis attains the
worst value; for `0 < σ < 1` the comparison is not proved in Lean.
By numbers, the four unit entries are worse at `σ = 0.265` and the axis is worse at
`σ = 0.28`. An earlier interval calculation (`reviews/codex_scan6_decode_check.md`, Section 17.2) places a change of direction between
`σ = 0.27446220` and `0.27446221`. This change is not proved in Lean. That it is the only change is supported by numbers only. The file
gives no formula for the exact parameter of `(1, 1)`, `(1, 1, 1)` or `(1, 1, 1, 1)`.

**Earlier work.** Canonne, Kamath and Steinke (arXiv 2004.00010, Theorem 15) give the privacy loss of the multivariate discrete Gaussian;
this supports the reduction to the scalar product `⟨D, X⟩`. Chen, Pandey and Awan (arXiv 2611.01218, Section 4) discuss a direct GDP
analysis of this mechanism. We did not find an earlier statement that the axis is strictly the worst for the sensitivity `2` in the
dimensions `2` and `3` for each `σ > 0`. After the shorter shifts are excluded, the reduction for `d ≥ 4` follows from the list of the
integer vectors in the ball and from the symmetry under signed permutations. The mathematics follows the referee report
(`reviews/codex_scan8_train_check.md`, Section 10).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### Bounds for the normal tail -/

private theorem sqrt_two_pi_bounds : 2.506 < √(2 * Real.pi) ∧ √(2 * Real.pi) < 2.507 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith), (Real.sqrt_lt' (by norm_num)).2 (by linarith)⟩

private theorem phi_mul_sqrt (x : ℝ) : phi x * √(2 * Real.pi) = Real.exp (-x ^ 2 / 2) := by
  have := sqrt_two_pi_bounds.1
  rw [phi_eq]
  field_simp

private theorem phi_le_one (x : ℝ) : phi x ≤ 1 := by
  have h1 := phi_mul_sqrt x
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  nlinarith [sqrt_two_pi_bounds.1, phi_pos x]

private theorem tail_nonneg {f f' : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (f' x) x) (h' : ∀ x, 0 < x → f' x ≤ 0)
    (hl : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) : 0 ≤ f x := by
  have ha : AntitoneOn f (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun y hy => (h y hy).continuousAt.continuousWithinAt)
      (fun y hy => ?_) fun y hy => ?_
    · rw [interior_Ioi] at hy; exact (h y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hy; rw [(h y hy).deriv]; exact h' y hy
  exact le_of_tendsto hl ((eventually_ge_atTop x).mono fun y hy => ha hx (hx.trans_le hy) hy)

private theorem tendsto_phi_mul {r : ℝ → ℝ} (h0 : ∀ x, 0 < x → 0 ≤ r x) (h1 : ∀ x, 0 < x → r x ≤ x⁻¹) :
    Tendsto (fun x => phi x * r x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_nonneg (phi_pos x).le (h0 x hx)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (mul_le_of_le_one_left (h0 x hx) (phi_le_one x)).trans (h1 x hx)

private theorem tendsto_Phi_neg : Tendsto (fun x => Phi (-x)) atTop (𝓝 0) :=
  tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot

private theorem hasDerivAt_Phi_neg (x : ℝ) : HasDerivAt (fun x => Phi (-x)) (-phi x) x := by
  have h := (hasDerivAt_Phi (-x)).comp x (hasDerivAt_neg x)
  rw [phi_neg] at h
  simpa [Function.comp_def] using h

/-- A lower bound for the normal tail (Mills ratio). -/
private theorem mills_lower {x : ℝ} (hx : 0 < x) : phi x * (x / (1 + x ^ 2)) ≤ Phi (-x) := by
  have h := tail_nonneg (f := fun x => Phi (-x) - phi x * (x / (1 + x ^ 2)))
    (f' := fun x => -phi x - (-x * phi x * (x / (1 + x ^ 2)) + phi x * ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2)))
    (fun x _ => ?_) (fun x hx => ?_) ?_ hx
  · linarith
  · have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).const_add 1
    exact (hasDerivAt_Phi_neg x).sub ((hasDerivAt_phi x).mul ((hasDerivAt_id' x).div h1 (by positivity)))
  · have e : -phi x - (-x * phi x * (x / (1 + x ^ 2)) + phi x * ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2))
        = -(phi x * (2 / (1 + x ^ 2) ^ 2)) := by field_simp; ring
    rw [e]
    have := phi_pos x
    exact neg_nonpos.2 (by positivity)
  · simpa using tendsto_Phi_neg.sub (tendsto_phi_mul (r := fun x => x / (1 + x ^ 2)) (fun x hx => by positivity)
      fun x hx => by rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith)

/-- An upper bound for the normal tail (Mills ratio). -/
private theorem mills_upper {x : ℝ} (hx : 0 < x) : Phi (-x) ≤ phi x * ((x ^ 2 + 2) / (x ^ 3 + 3 * x)) := by
  have h := tail_nonneg (f := fun x => phi x * ((x ^ 2 + 2) / (x ^ 3 + 3 * x)) - Phi (-x))
    (f' := fun x => (-x * phi x * ((x ^ 2 + 2) / (x ^ 3 + 3 * x)) +
      phi x * ((2 * x * (x ^ 3 + 3 * x) - (x ^ 2 + 2) * (3 * x ^ 2 + 3)) / (x ^ 3 + 3 * x) ^ 2)) - -phi x)
    (fun x hx => ?_) (fun x hx => ?_) ?_ hx
  · linarith
  · have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).add_const 2
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3 + 3 * x) (3 * x ^ 2 + 3) x := by
      have h : HasDerivAt (fun x : ℝ => x ^ 3 + 3 * x) _ x := (hasDerivAt_pow 3 x).add ((hasDerivAt_id' x).const_mul 3)
      exact h.congr_deriv (by norm_num)
    exact ((hasDerivAt_phi x).mul (h1.div h2 (by positivity))).sub (hasDerivAt_Phi_neg x)
  · have e : (-x * phi x * ((x ^ 2 + 2) / (x ^ 3 + 3 * x)) +
      phi x * ((2 * x * (x ^ 3 + 3 * x) - (x ^ 2 + 2) * (3 * x ^ 2 + 3)) / (x ^ 3 + 3 * x) ^ 2)) - -phi x
        = -(phi x * (6 / (x ^ 3 + 3 * x) ^ 2)) := by field_simp; ring
    rw [e]
    have := phi_pos x
    exact neg_nonpos.2 (by positivity)
  · simpa using (tendsto_phi_mul (r := fun x => (x ^ 2 + 2) / (x ^ 3 + 3 * x)) (fun x hx => by positivity)
      fun x hx => by rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith).sub tendsto_Phi_neg

private theorem mills_upper' {x : ℝ} (hx : 0 < x) : Phi (-x) ≤ phi x / x := by
  refine (mills_upper hx).trans ?_
  rw [div_eq_mul_inv (phi x)]
  refine mul_le_mul_of_nonneg_left ?_ (phi_pos x).le
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

private theorem Phi_zero' : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

/-- The normal tail is at least its tangent at `0`. -/
private theorem half_sub_le_Phi_neg {x : ℝ} (hx : 0 ≤ x) : 1 / 2 - 0.4 * x ≤ Phi (-x) := by
  have hm : MonotoneOn (fun x => Phi (-x) + 0.4 * x) (Ici 0) := by
    have hd (y : ℝ) : HasDerivAt (fun x => Phi (-x) + 0.4 * x) (-phi y + 0.4 * 1) y :=
      (hasDerivAt_Phi_neg y).add ((hasDerivAt_id' y).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(hd y).deriv]
    have h1 := phi_mul_sqrt y
    have h2 : Real.exp (-y ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
    nlinarith [sqrt_two_pi_bounds.1, phi_pos y]
  have h := hm self_mem_Ici (mem_Ici.2 hx) hx
  simp only [neg_zero, mul_zero, add_zero, Phi_zero'] at h
  linarith

/-- For `0 < a ≤ 2` the function `Φ (0.683 a) - 1 / 2` is above the line through its value at `a = 2`. -/
private theorem half_add_lt_Phi {a : ℝ} (ha : 0 < a) (h2 : a ≤ 2) : 1 / 2 + a / (2 * √(2 * Real.pi)) < Phi (0.683 * a) := by
  obtain ⟨s1, s2⟩ := sqrt_two_pi_bounds
  have hc : ConcaveOn ℝ (Ici 0) Phi := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_Phi.continuousOn
      (fun y _ => (hasDerivAt_Phi y).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hasDerivAt_Phi x).deriv, (hasDerivAt_Phi y).deriv, phi_eq, phi_eq]
    have hx' : 0 < x := hx
    gcongr
  have h := hc.2 (show (0 : ℝ) ∈ Ici 0 by simp) (show (1.366 : ℝ) ∈ Ici 0 by rw [mem_Ici]; norm_num)
    (show 0 ≤ 1 - a / 2 by linarith) (show 0 ≤ a / 2 by positivity) (by ring)
  simp only [smul_eq_mul, Phi_zero', mul_zero, zero_add] at h
  rw [show a / 2 * 1.366 = 0.683 * a by ring] at h
  have h3 := mills_upper (x := 1.366) (by norm_num)
  rw [Phi_neg] at h3
  have h4 := phi_mul_sqrt 1.366
  have h5 : Real.exp (-1.366 ^ 2 / 2) ≤ 0.3935 := by
    have : Real.exp (-1.366 ^ 2 / 2) = (Real.exp (1.366 ^ 2 / 2))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [this, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h6 : phi 1.366 ≤ 0.1571 := by nlinarith [phi_pos 1.366]
  have h7 : 0.9085 ≤ Phi 1.366 := by
    norm_num at h3 h6 ⊢
    linarith
  have h8 : a / (2 * √(2 * Real.pi)) ≤ a / (2 * 2.506) := by gcongr
  have h9 : a / (2 * 2.506) < a / 2 * 0.4085 := by rw [div_lt_iff₀ (by norm_num)]; nlinarith
  nlinarith

/-! ### The normalizing sum and the scalar tails -/

private theorem norm_ge_poisson {a : ℝ} (ha : 0 < a) : √(2 * Real.pi) / a ≤ dgNorm a := by
  have hπ := Real.pi_pos
  have hA : 0 < a ^ 2 / (2 * Real.pi) := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq hA
  have e1 : (∑' n : ℤ, Real.exp (-Real.pi * (a ^ 2 / (2 * Real.pi)) * (n : ℝ) ^ 2)) = dgNorm a := by
    refine tsum_congr fun n => ?_
    rw [dgWeight]
    congr 1
    field_simp
  have e2 : (1 : ℝ) / (a ^ 2 / (2 * Real.pi)) ^ (1 / 2 : ℝ) = √(2 * Real.pi) / a := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le, one_div_div]
  rw [e1, e2] at h
  rw [h]
  refine le_mul_of_one_le_right (by positivity) ?_
  have hB : 0 < (2 * Real.pi / a ^ 2) * √(2 * Real.pi) ^ 0 := by positivity
  have hs : Summable fun n : ℤ => Real.exp (-Real.pi / (a ^ 2 / (2 * Real.pi)) * (n : ℝ) ^ 2) := by
    have := summable_dgWeight (show 0 < 2 * Real.pi / a by positivity)
    refine this.congr fun n => ?_
    rw [dgWeight]
    congr 1
    field_simp
  refine le_trans ?_ (hs.le_tsum 0 fun n _ => (Real.exp_pos _).le)
  simp

/-- The translated theta sum is largest without a translation. -/
private theorem dgTheta_le_dgNorm {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∑' k : ℤ, Real.exp (-(a * (k + θ)) ^ 2 / 2) ≤ dgNorm a := by
  have hπ := Real.pi_pos
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * Real.pi / a ^ 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  set f : ℝ → ℤ → ℂ := fun θ n =>
    Complex.exp (-Real.pi * (b : ℂ) * n ^ 2 + 2 * Real.pi * (-(Complex.I * θ)) * n) with hf
  have key (θ : ℝ) : (∑' n : ℤ, f θ n) = ((a / √(2 * Real.pi) * ∑' k : ℤ, Real.exp (-(a * (k + θ)) ^ 2 / 2) : ℝ) : ℂ) := by
    have h := Complex.tsum_exp_neg_quadratic (a := (b : ℂ)) (by simpa using hb0) (-(Complex.I * θ))
    rw [hf]
    simp only
    rw [h, Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hb0.le,
        ← Complex.ofReal_one, ← Complex.ofReal_div, ← Real.sqrt_eq_rpow, hb, Real.sqrt_div (by positivity),
        Real.sqrt_sq ha.le, one_div_div]
    · refine tsum_congr fun n => ?_
      rw [Complex.ofReal_exp]
      congr 1
      have h2 : (n : ℂ) + Complex.I * -(Complex.I * θ) = n + θ := by
        linear_combination (-(θ : ℂ)) * Complex.I_mul_I
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      rw [h2, hb]
      push_cast
      field_simp
  have hn (n : ℤ) : ‖f θ n‖ = ‖f 0 n‖ := by
    have e (θ : ℝ) : ‖f θ n‖ = Real.exp (-Real.pi * b * n ^ 2) := by
      rw [hf, Complex.norm_exp]
      congr 1
      have e : (-(Real.pi : ℂ) * b * n ^ 2 + 2 * Real.pi * (-(Complex.I * θ)) * n) =
          ((-Real.pi * b * n ^ 2 : ℝ) : ℂ) + ((-(2 * Real.pi * θ * n) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    rw [e, e]
  have h0 (n : ℤ) : f 0 n = ((‖f 0 n‖ : ℝ) : ℂ) := by
    rw [hf, Complex.norm_exp]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, zero_mul, add_zero]
    rw [Complex.ofReal_exp]
    congr 1
    have : (-(Real.pi : ℂ) * b * n ^ 2) = ((-Real.pi * b * n ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have hs : Summable fun n => ‖f 0 n‖ := by
    refine (summable_dgWeight (show 0 < 2 * Real.pi / a by positivity)).congr fun n => ?_
    rw [hf, Complex.norm_exp, dgWeight]
    congr 1
    have : (-(Real.pi : ℂ) * b * n ^ 2 + 2 * Real.pi * (-(Complex.I * ((0 : ℝ) : ℂ))) * n) =
      ((-Real.pi * b * n ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re, hb]
    field_simp
  have hle : ‖∑' n : ℤ, f θ n‖ ≤ ∑' n, ‖f 0 n‖ := by
    have := norm_tsum_le_tsum_norm (f := f θ) (hs.congr fun n => (hn n).symm)
    simpa only [hn] using this
  have hz : ((∑' n, ‖f 0 n‖ : ℝ) : ℂ) = ((a / √(2 * Real.pi) * dgNorm a : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, ← tsum_congr h0, key]
    simp only [add_zero, dgNorm, dgWeight]
  rw [Complex.ofReal_inj.1 hz, key, Complex.norm_real] at hle
  exact le_of_mul_le_mul_left ((le_abs_self _).trans hle) (by positivity)

private theorem weight_eq (a : ℝ) (k : ℤ) : dgWeight a k = Real.exp (-a ^ 2 / 2) ^ (k.natAbs ^ 2) := by
  have : ((k.natAbs ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [dgWeight, ← Real.exp_nat_mul, this]
  congr 1
  ring

private theorem norm_bounds {a : ℝ} (ha : 0 < a) {q : ℝ} (hq : q = Real.exp (-a ^ 2 / 2)) :
    1 + 2 * q ≤ dgNorm a ∧ dgNorm a ≤ 1 + 2 * q + 2 * (q ^ 4 / (1 - q)) := by
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; have := pow_pos ha 2; linarith
  have w (k : ℤ) : dgWeight a k = q ^ (k.natAbs ^ 2) := by rw [weight_eq, hq]
  have hs := summable_dgWeight ha
  constructor
  · refine le_trans (le_of_eq ?_) (hs.sum_le_tsum {0, 1, -1} fun k _ => (dgWeight_pos a k).le)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, w, w, w]
    norm_num
    ring
  · have hs1 : Summable fun n : ℕ => dgWeight a n := hs.comp_injective Nat.cast_injective
    have hg : HasSum (fun n : ℕ => q ^ 4 * q ^ n) (q ^ 4 * (1 - q)⁻¹) := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left _
    have b1 : ∑' n : ℕ, dgWeight a ((n + 2 : ℕ) : ℤ) ≤ q ^ 4 * (1 - q)⁻¹ := by
      refine hasSum_le (fun n => ?_) ((summable_nat_add_iff 2).2 hs1).hasSum hg
      rw [w, Int.natAbs_natCast, ← pow_add]
      exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
    have b2 : ∑' n : ℕ, dgWeight a ((n + 1 : ℕ) : ℤ) ≤ q + q ^ 4 * (1 - q)⁻¹ := by
      rw [((summable_nat_add_iff 1).2 hs1).tsum_eq_zero_add]
      refine add_le_add (le_of_eq ?_) b1
      rw [w]; norm_num
    have hs2 : Summable fun n : ℕ => dgWeight a (-((n : ℤ) + 1)) := by
      refine ((summable_nat_add_iff 1).2 hs1).congr fun n => ?_
      rw [dgWeight_neg]; push_cast; rfl
    rw [dgNorm, tsum_of_nat_of_neg_add_one hs1 hs2, hs1.tsum_eq_zero_add]
    have e : ∑' n : ℕ, dgWeight a (-((n : ℤ) + 1)) = ∑' n : ℕ, dgWeight a ((n + 1 : ℕ) : ℤ) :=
      tsum_congr fun n => by rw [dgWeight_neg]; push_cast; rfl
    have e0 : dgWeight a ((0 : ℕ) : ℤ) = 1 := by rw [w]; norm_num
    rw [e, e0, div_eq_mul_inv]
    linarith

private theorem mass_zero (a : ℝ) : dgMass a 0 = 1 / dgNorm a := by simp [dgMass, dgWeight]

/-- The scalar tail at `1`. -/
private theorem Phi_neg_level_zero {a : ℝ} (ha : 0 < a) : Phi (-dgLevel a 0) = (1 - 1 / dgNorm a) / 2 := by
  rw [Phi_neg, Phi_dgLevel ha, dgCDF_zero ha, mass_zero]
  ring

/-- The scalar tail at `2`. -/
private theorem Phi_neg_level_one {a : ℝ} (ha : 0 < a) :
    Phi (-dgLevel a 1) = (1 - (1 + 2 * Real.exp (-a ^ 2 / 2)) / dgNorm a) / 2 := by
  have h := dgCDF_sub ha 1
  have h0 := dgCDF_zero ha
  rw [sub_self, h0, mass_zero] at h
  have hw : dgWeight a 1 = Real.exp (-a ^ 2 / 2) := by rw [weight_eq]; norm_num
  rw [dgMass, hw] at h
  rw [Phi_neg, Phi_dgLevel ha, eq_add_of_sub_eq h]
  ring

private theorem tail_one_le {a : ℝ} (ha : 0 < a) {q : ℝ} (hq : q = Real.exp (-a ^ 2 / 2)) (h : q ≤ 1 / 2) :
    Phi (-dgLevel a 0) ≤ q := by
  obtain ⟨h1, h2⟩ := norm_bounds ha hq
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have h3 : q ^ 4 / (1 - q) ≤ 2 * q ^ 4 := by rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hq0 4]
  have h5 : q ^ 2 ≤ 1 / 4 := by nlinarith
  have h4 : 2 * q ^ 4 ≤ q ^ 2 / 2 := by nlinarith [pow_pos hq0 2]
  rw [Phi_neg_level_zero ha, one_sub_div (by linarith), div_div, div_le_iff₀ (by linarith)]
  nlinarith

private theorem tail_two_le {a : ℝ} (ha : 0 < a) {q : ℝ} (hq : q = Real.exp (-a ^ 2 / 2)) (h : q ≤ 1 / 2) :
    Phi (-dgLevel a 1) ≤ q ^ 4 := by
  obtain ⟨h1, h2⟩ := norm_bounds ha hq
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have h3 : q ^ 4 / (1 - q) ≤ q ^ 4 * (1 + 2 * q) := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 ≤ (1 + 2 * q) * (1 - q) := by nlinarith
    nlinarith [pow_pos hq0 4]
  have h5 : q ^ 4 * (1 + 2 * q) ≤ q ^ 4 * dgNorm a := by gcongr
  rw [Phi_neg_level_one ha, ← hq, one_sub_div (by linarith), div_div, div_le_iff₀ (by linarith)]
  nlinarith

/-! ### Numerical bounds for the exponential function -/

private theorem exp_neg_le_of {t Q : ℝ} (ht : 0 ≤ t) (hQ : 0 < Q)
    (h : Q⁻¹ ≤ ∑ i ∈ Finset.range 14, t ^ i / (i.factorial : ℝ)) : Real.exp (-t) ≤ Q := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hQ]
  exact h.trans (Real.sum_le_exp_of_nonneg ht 14)

private theorem exp_le_of {t E : ℝ} (m : ℕ) (hm : 0 < m) (h0 : 0 ≤ t) (h1 : t ≤ m)
    (h : (∑ i ∈ Finset.range 8, (t / m) ^ i / (i.factorial : ℝ) + (t / m) ^ 8 * (8 + 1) / (Nat.factorial 8 * 8)) ^ m ≤ E) :
    Real.exp t ≤ E := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb := Real.exp_bound' (x := t / m) (by positivity) ((div_le_one hm').2 h1) (n := 8) (by norm_num)
  have e : Real.exp t = Real.exp (t / m) ^ m := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [e]
  refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (hb.trans (le_of_eq ?_)) m) h
  norm_num

/-! ### Large and intermediate noise -/

private theorem mills_ratio_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y ^ 2 + 2) / (y ^ 3 + 3 * y) ≤ (x ^ 2 + 2) / (x ^ 3 + 3 * x) := by
  have hy : 0 < y := hx.trans_le hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ (y - x) * (x ^ 2 * y ^ 2 - x * y + 2 * y ^ 2 + 2 * x ^ 2 + 6) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x - y), sq_nonneg (x * y), sq_nonneg (x + y)])
  nlinarith

private theorem level_step {a a₁ a₂ Q E : ℝ} (h1 : 0 < a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂)
    (hQ : Real.exp (-(a₁ ^ 2 / 2)) ≤ Q) (hE : Real.exp (0.26676 * a₂ ^ 2) ≤ E)
    (h : E * (((0.683 * a₁) ^ 2 + 2) / ((0.683 * a₁) ^ 3 + 3 * (0.683 * a₁))) * (1 + 2 * Q) < 2.506) :
    dgLevel a 0 < 0.683 * a := by
  have ha : 0 < a := h1.trans_le ha1
  obtain ⟨n1, -⟩ := norm_bounds ha rfl
  obtain ⟨s1, s2⟩ := sqrt_two_pi_bounds
  set q := Real.exp (-a ^ 2 / 2) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hqQ : q ≤ Q := le_trans (Real.exp_le_exp.2 (by nlinarith)) hQ
  rw [← neg_lt_neg_iff, ← Phi_strictMono.lt_iff_lt, Phi_neg_level_zero ha]
  have hx1 : 0 < 0.683 * a₁ := by positivity
  have hx : 0 < 0.683 * a := by positivity
  have hr := mills_ratio_anti hx1 (show 0.683 * a₁ ≤ 0.683 * a by linarith)
  set R := ((0.683 * a₁) ^ 2 + 2) / ((0.683 * a₁) ^ 3 + 3 * (0.683 * a₁))
  have hR : 0 < R := by positivity
  have hm := (mills_upper hx).trans (mul_le_mul_of_nonneg_left hr (phi_pos _).le)
  have hp : phi (0.683 * a) * √(2 * Real.pi) ≤ q * E := by
    rw [phi_mul_sqrt]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hE hq0.le)
    rw [hq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hp' : phi (0.683 * a) * R * (1 + 2 * q) < q := by
    have hp0 := phi_pos (0.683 * a)
    have a1 : phi (0.683 * a) * R * (1 + 2 * q) * 2.506 ≤ phi (0.683 * a) * √(2 * Real.pi) * (R * (1 + 2 * Q)) := by
      calc _ = phi (0.683 * a) * 2.506 * (R * (1 + 2 * q)) := by ring
        _ ≤ _ := by gcongr
    have a2 : phi (0.683 * a) * √(2 * Real.pi) * (R * (1 + 2 * Q)) ≤ q * E * (R * (1 + 2 * Q)) := by
      have : 0 < Q := hq0.trans_le hqQ
      gcongr
    have a3 : q * E * (R * (1 + 2 * Q)) < q * 2.506 := by
      calc _ = q * (E * R * (1 + 2 * Q)) := by ring
        _ < _ := by gcongr
    linarith
  have hz : 1 / dgNorm a ≤ 1 / (1 + 2 * q) := by gcongr
  have hz' : q / (1 + 2 * q) = (1 - 1 / (1 + 2 * q)) / 2 := by field_simp; ring
  have := (lt_div_iff₀ (show 0 < 1 + 2 * q by positivity)).2 hp'
  linarith

/-- For `a ≤ 2.25` the first level is smaller than `0.683 a`. -/
private theorem level_zero_lt {a : ℝ} (ha : 0 < a) (h : a ≤ 2.25) : dgLevel a 0 < 0.683 * a := by
  rcases le_total a 2 with h2 | h2
  · have h1 := half_add_lt_Phi ha h2
    have hs := sqrt_two_pi_bounds.1
    rw [← Phi_strictMono.lt_iff_lt, Phi_dgLevel ha, dgCDF_zero ha, mass_zero]
    refine lt_of_le_of_lt ?_ h1
    have : 1 / dgNorm a ≤ 1 / (√(2 * Real.pi) / a) := by
      have := norm_ge_poisson ha
      gcongr
    rw [one_div_div] at this
    have e : a / (2 * √(2 * Real.pi)) = a / √(2 * Real.pi) / 2 := by field_simp
    rw [e]
    linarith
  rcases le_total a 2.12 with h3 | h3
  · refine level_step (Q := 0.1354) (E := 3.318) (by norm_num) h2 h3 (exp_neg_le_of (by norm_num) (by norm_num) ?_)
      (exp_le_of 2 (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  rcases le_total a 2.2 with h4 | h4
  · refine level_step (Q := 0.1058) (E := 3.638) (by norm_num) h3 h4 (exp_neg_le_of (by norm_num) (by norm_num) ?_)
      (exp_le_of 2 (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine level_step (Q := 0.089) (E := 3.861) (by norm_num) h4 h (exp_neg_le_of (by norm_num) (by norm_num) ?_)
      (exp_le_of 2 (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem level_add_lt {a : ℝ} (ha : 0 < a) : 2 * dgLevel a 0 + a < dgMuShift a 2 := by
  have h := lt_dgStep ha 1
  have e := dgMuShift_even ha 1
  norm_num at e
  rw [dgStep, sub_self] at h
  linarith

/-- **The scalar inequality for large and intermediate noise**, `σ ≥ 4 / 9`. -/
theorem sqrt_three_mul_dgMuStar_lt {a : ℝ} (ha : 0 < a) (h : a ≤ 2.25) : √3 * dgMuStar a < dgMuShift a 2 := by
  have h1 := level_zero_lt ha h
  have h2 := level_add_lt ha
  have h3 : dgMuStar a = 2 * dgLevel a 0 := by
    have := dgMuShift_odd ha 0
    rw [← dgMuShift_one ha]; simpa using this
  have h4 : √3 < 1.73206 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h5 : 0 < dgLevel a 0 := by have := ha.trans (lt_dgMuStar ha); linarith
  rw [h3]
  nlinarith

/-! ### Small noise: the scalar bounds -/

private theorem tail_ge {a l b N E : ℝ} (hl : 0 < l) (hla : l ≤ a) (hb : 0 < b) (hE0 : 0 < E)
    (hE : E ≤ Real.exp ((N - b ^ 2) * l ^ 2 / 2)) (hN : 1 ≤ (N - b ^ 2) * l ^ 2)
    (hF : 2.507 * (1 + (b * l) ^ 2) ≤ b * l * E) : Real.exp (-(N * a ^ 2 / 2)) ≤ Phi (-(b * a)) := by
  have ha : 0 < a := hl.trans_le hla
  obtain ⟨s1, s2⟩ := sqrt_two_pi_bounds
  obtain ⟨c, hc⟩ : ∃ c, c = (N - b ^ 2) / 2 := ⟨_, rfl⟩
  have hc1 : 1 ≤ 2 * c * l ^ 2 := by rw [hc]; linarith
  refine le_trans ?_ (mills_lower (show 0 < b * a by positivity))
  have hp := phi_mul_sqrt (b * a)
  have e1 : Real.exp (-(N * a ^ 2 / 2)) * Real.exp (c * a ^ 2) = phi (b * a) * √(2 * Real.pi) := by
    rw [hp, ← Real.exp_add, hc]; congr 1; ring
  have e2 : E * (a / l) ≤ Real.exp (c * a ^ 2) := by
    have h1 : c * a ^ 2 = (N - b ^ 2) * l ^ 2 / 2 + c * (a ^ 2 - l ^ 2) := by rw [hc]; ring
    rw [h1, Real.exp_add]
    refine mul_le_mul hE (le_trans ?_ (Real.add_one_le_exp _)) (by positivity) (Real.exp_pos _).le
    rw [div_le_iff₀ hl]
    have hc0 : 0 < c := by by_contra! h; nlinarith [pow_pos hl 2]
    have h2 : 1 ≤ c * (a + l) * l := by nlinarith [mul_pos hc0 hl]
    nlinarith [mul_nonneg (sub_nonneg.2 hla) (sub_nonneg.2 h2)]
  have e3 : 2.507 ≤ E * (a / l) * (b * a / (1 + (b * a) ^ 2)) := by
    have : E * (a / l) * (b * a / (1 + (b * a) ^ 2)) = E * b * a ^ 2 / (l * (1 + (b * a) ^ 2)) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    have h1 : l ^ 2 * (1 + (b * a) ^ 2) ≤ a ^ 2 * (1 + (b * l) ^ 2) := by nlinarith
    have h2 : 2.507 * (l ^ 2 * (1 + (b * a) ^ 2)) ≤ a ^ 2 * (b * l * E) := by
      calc _ ≤ 2.507 * (a ^ 2 * (1 + (b * l) ^ 2)) := by gcongr
        _ = a ^ 2 * (2.507 * (1 + (b * l) ^ 2)) := by ring
        _ ≤ _ := by gcongr
    have h3 : (2.507 * (l * (1 + (b * a) ^ 2))) * l ≤ (E * b * a ^ 2) * l := by linarith
    exact le_of_mul_le_mul_right h3 hl
  set M := b * a / (1 + (b * a) ^ 2)
  have hM : 0 < M := by positivity
  have e4 : √(2 * Real.pi) ≤ Real.exp (c * a ^ 2) * M := by
    have := mul_le_mul_of_nonneg_right e2 hM.le
    linarith
  have hX := Real.exp_pos (-(N * a ^ 2 / 2))
  have h5 : Real.exp (-(N * a ^ 2 / 2)) * √(2 * Real.pi) ≤ phi (b * a) * M * √(2 * Real.pi) := by
    calc _ ≤ Real.exp (-(N * a ^ 2 / 2)) * (Real.exp (c * a ^ 2) * M) := by gcongr
      _ = Real.exp (-(N * a ^ 2 / 2)) * Real.exp (c * a ^ 2) * M := by ring
      _ = _ := by rw [e1]; ring
  exact le_of_mul_le_mul_right h5 (by linarith)

private theorem cube_le {a l Q z : ℝ} (hl : 0 < l) (hla : l ≤ a) (hQ : Real.exp (-(l ^ 2 / 2)) ≤ Q) (hQ1 : Q < 1)
    (hz : (1 + 2 * Q + 2 * (Q ^ 4 / (1 - Q))) ^ 3 ≤ z) : dgNorm a ^ 3 ≤ z ∧ Real.exp (-a ^ 2 / 2) ≤ Q := by
  have hq : Real.exp (-a ^ 2 / 2) ≤ Q := le_trans (Real.exp_le_exp.2 (by nlinarith)) hQ
  refine ⟨le_trans (pow_le_pow_left₀ (dgNorm_pos (hl.trans_le hla)).le ?_ 3) hz, hq⟩
  refine (norm_bounds (hl.trans_le hla) rfl).2.trans ?_
  have := Real.exp_pos (-a ^ 2 / 2)
  have : 0 < 1 - Q := by linarith
  gcongr

/-- The level of the test `2 ≤ S`, on a bounded interval. -/
private theorem centre_test {a l u b z El Eu : ℝ} (hl : 0 < l) (hla : l ≤ a) (hau : a ≤ u) (hlu : l < u) (hb : 0 < b)
    (hz : dgNorm a ^ 3 ≤ z) (hEl : Real.exp ((1 - b ^ 2 / 2) * l ^ 2) ≤ El) (hEu : Real.exp ((1 - b ^ 2 / 2) * u ^ 2) ≤ Eu)
    (h1 : El * z ≤ 7.518 * b * l) (h2 : Eu * z ≤ 7.518 * b * u) :
    Phi (-(b * a)) ≤ 3 * Real.exp (-a ^ 2 / 2) ^ 2 / dgNorm a ^ 3 := by
  have ha : 0 < a := hl.trans_le hla
  have hZ := pow_pos (dgNorm_pos ha) 3
  have hz0 : 0 < z := hZ.trans_le hz
  have s1 := sqrt_two_pi_bounds.1
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - b ^ 2 / 2 := ⟨_, rfl⟩
  rw [← hc] at hEl hEu
  -- convexity in `a²`
  have key : Real.exp (c * a ^ 2) * z ≤ 7.518 * b * a := by
    have hul : 0 < u ^ 2 - l ^ 2 := by nlinarith
    have p1 : 0 ≤ (u ^ 2 - a ^ 2) := by nlinarith
    have p2 : 0 ≤ (a ^ 2 - l ^ 2) := by nlinarith
    have hx := convexOn_exp.2 (mem_univ (c * l ^ 2)) (mem_univ (c * u ^ 2)) (div_nonneg p1 hul.le) (div_nonneg p2 hul.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at hx
    have e : (u ^ 2 - a ^ 2) / (u ^ 2 - l ^ 2) * (c * l ^ 2) + (a ^ 2 - l ^ 2) / (u ^ 2 - l ^ 2) * (c * u ^ 2) = c * a ^ 2 := by
      field_simp; ring
    rw [e] at hx
    have hy : (u ^ 2 - a ^ 2) / (u ^ 2 - l ^ 2) * l + (a ^ 2 - l ^ 2) / (u ^ 2 - l ^ 2) * u ≤ a := by
      have : (u ^ 2 - a ^ 2) / (u ^ 2 - l ^ 2) * l + (a ^ 2 - l ^ 2) / (u ^ 2 - l ^ 2) * u
          = ((u ^ 2 - a ^ 2) * l + (a ^ 2 - l ^ 2) * u) / (u ^ 2 - l ^ 2) := by field_simp
      rw [this, div_le_iff₀ hul]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hla) (sub_nonneg.2 hau)) (sub_nonneg.2 hlu.le)]
    set α := (u ^ 2 - a ^ 2) / (u ^ 2 - l ^ 2) with hα
    set β := (a ^ 2 - l ^ 2) / (u ^ 2 - l ^ 2) with hβ
    have hα0 : 0 ≤ α := div_nonneg p1 hul.le
    have hβ0 : 0 ≤ β := div_nonneg p2 hul.le
    calc _ ≤ (α * Real.exp (c * l ^ 2) + β * Real.exp (c * u ^ 2)) * z := by gcongr
      _ ≤ (α * El + β * Eu) * z := by gcongr
      _ = α * (El * z) + β * (Eu * z) := by ring
      _ ≤ α * (7.518 * b * l) + β * (7.518 * b * u) := by gcongr
      _ = 7.518 * b * (α * l + β * u) := by ring
      _ ≤ _ := by gcongr
  refine (mills_upper' (show 0 < b * a by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) hZ]
  have hp := phi_mul_sqrt (b * a)
  have e : Real.exp (-(b * a) ^ 2 / 2) = Real.exp (-a ^ 2 / 2) ^ 2 * Real.exp (c * a ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hc]; congr 1; push_cast; ring
  have hq := pow_pos (Real.exp_pos (-a ^ 2 / 2)) 2
  set q2 := Real.exp (-a ^ 2 / 2) ^ 2
  have hp0 := phi_pos (b * a)
  have : phi (b * a) * dgNorm a ^ 3 * 2.506 ≤ 3 * q2 * (b * a) * 2.506 := by
    calc _ = phi (b * a) * 2.506 * dgNorm a ^ 3 := by ring
      _ ≤ phi (b * a) * √(2 * Real.pi) * z := by gcongr
      _ = q2 * (Real.exp (c * a ^ 2) * z) := by rw [hp, e]; ring
      _ ≤ q2 * (7.518 * b * a) := by gcongr
      _ = _ := by ring
  linarith

private theorem le_level_zero {a b : ℝ} (ha : 0 < a) (hq : Real.exp (-a ^ 2 / 2) ≤ 1 / 2)
    (h : Real.exp (-(1 * a ^ 2 / 2)) ≤ Phi (-(b * a))) : b * a ≤ dgLevel a 0 := by
  have h1 := (tail_one_le ha rfl hq).trans (le_trans (le_of_eq (by ring_nf)) h)
  linarith [Phi_strictMono.le_iff_le.1 h1]

private theorem le_level_one {a b : ℝ} (ha : 0 < a) (hq : Real.exp (-a ^ 2 / 2) ≤ 1 / 2)
    (h : Real.exp (-(4 * a ^ 2 / 2)) ≤ Phi (-(b * a))) : b * a ≤ dgLevel a 1 := by
  have e : Real.exp (-a ^ 2 / 2) ^ 4 = Real.exp (-(4 * a ^ 2 / 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 := (tail_two_le ha rfl hq).trans (e.le.trans h)
  linarith [Phi_strictMono.le_iff_le.1 h1]

private theorem muShift_two {a : ℝ} (ha : 0 < a) : dgMuShift a 2 = dgLevel a 0 + dgLevel a 1 := by
  have e := dgMuShift_even ha 1
  norm_num at e
  rw [e, add_comm]

/-- One row of the table: the axis is above `2 b a`, and the test `2 ≤ S` is below `b a`. -/
private theorem row_lower {a l b₀ b₁ E₀ E₁ : ℝ} (hl : 0 < l) (hla : l ≤ a) (hq : Real.exp (-a ^ 2 / 2) ≤ 1 / 2)
    (h0 : 0 < b₀) (h1 : 0 < b₁) (p0 : 0 < E₀) (p1 : 0 < E₁)
    (e0 : E₀ ≤ Real.exp ((1 - b₀ ^ 2) * l ^ 2 / 2)) (e1 : E₁ ≤ Real.exp ((4 - b₁ ^ 2) * l ^ 2 / 2))
    (c0 : 1 ≤ (1 - b₀ ^ 2) * l ^ 2) (c1 : 1 ≤ (4 - b₁ ^ 2) * l ^ 2)
    (f0 : 2.507 * (1 + (b₀ * l) ^ 2) ≤ b₀ * l * E₀) (f1 : 2.507 * (1 + (b₁ * l) ^ 2) ≤ b₁ * l * E₁) :
    (b₀ + b₁) * a ≤ dgMuShift a 2 := by
  have ha := hl.trans_le hla
  have := le_level_zero ha hq (tail_ge hl hla h0 p0 e0 c0 f0)
  have := le_level_one ha hq (tail_ge hl hla h1 p1 e1 c1 f1)
  rw [muShift_two ha]
  linarith

private theorem exp_ge_of {t E : ℝ} (ht : 0 ≤ t) (h : E ≤ ∑ i ∈ Finset.range 12, t ^ i / (i.factorial : ℝ)) :
    E ≤ Real.exp t := h.trans (Real.sum_le_exp_of_nonneg ht 12)

private theorem small_noise {a : ℝ} (h : 2.25 ≤ a) :
    dgNorm a ^ 3 ≤ 1.56 ∧ Real.exp (-a ^ 2 / 2) ≤ 0.0797 := by
  refine cube_le (l := 2.25) (by norm_num) h (exp_neg_le_of (by norm_num) (by norm_num) ?_) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- For `a ≥ 2.25` the axis is at least `2.33 a`. -/
private theorem axis_ge {a : ℝ} (h : 2.25 ≤ a) : 2.33 * a ≤ dgMuShift a 2 := by
  have hq := (small_noise h).2
  have := row_lower (l := 2.25) (b₀ := 0.58) (b₁ := 1.75) (E₀ := 5.362) (E₁ := 10.72) (by norm_num) h (by linarith) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

/-- The test `2 ≤ S`. -/
private theorem centre_level {a : ℝ} (h : 2.25 ≤ a) :
    ∃ b : ℝ, 0 < b ∧ 2 * (b * a) < dgMuShift a 2 ∧ Phi (-(b * a)) ≤ 3 * Real.exp (-a ^ 2 / 2) ^ 2 / dgNorm a ^ 3 := by
  have ha : 0 < a := by linarith
  have hq := (small_noise h).2
  rcases le_total a 2.8 with h1 | h1
  · refine ⟨1.16, by norm_num, by linarith [axis_ge h], ?_⟩
    refine centre_test (l := 2.25) (u := 2.8) (z := 1.56) (El := 5.3) (Eu := 13.1) (by norm_num) h h1 (by norm_num) (by norm_num)
      (small_noise h).1 (exp_le_of 3 (by norm_num) (by norm_num) (by norm_num) ?_)
      (exp_le_of 3 (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num) (by norm_num) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  rcases le_total a 4.2 with h2 | h2
  · refine ⟨1.265, by norm_num, ?_, ?_⟩
    · have := row_lower (l := 2.8) (b₀ := 0.72) (b₁ := 1.82) (E₀ := 6.6) (E₁ := 14.7) (by norm_num) h1 (by linarith) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
        (exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢
      linarith
    · have hz := cube_le (l := 2.8) (Q := 0.0199) (z := 1.125) (by norm_num) h1
        (exp_neg_le_of (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num) (by norm_num)
      refine centre_test (l := 2.8) (u := 4.2) (z := 1.125) (El := 4.9) (Eu := 34.1) (by norm_num) h1 h2 (by norm_num) (by norm_num)
        hz.1 (exp_le_of 4 (by norm_num) (by norm_num) (by norm_num) ?_)
        (exp_le_of 4 (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num) (by norm_num) <;>
        norm_num [Finset.sum_range_succ, Nat.factorial]
  rcases le_total a 5.5 with h3 | h3
  · refine ⟨1.37, by norm_num, ?_, ?_⟩
    · have := row_lower (l := 4.2) (b₀ := 0.85) (b₁ := 1.9) (E₀ := 11.5) (E₁ := 30) (by norm_num) h2 (by linarith) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
        (exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢
      linarith
    · refine centre_test (l := 4.2) (u := 5.5) (z := 1.56) (El := 3) (Eu := 6.5) (by norm_num) h2 h3 (by norm_num) (by norm_num)
        (small_noise h).1 (exp_le_of 2 (by norm_num) (by norm_num) (by norm_num) ?_)
        (exp_le_of 2 (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num) (by norm_num) <;>
        norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine ⟨1.42, by norm_num, ?_, ?_⟩
    · have := row_lower (l := 5.5) (b₀ := 0.91) (b₁ := 1.94) (E₀ := 13.3) (E₁ := 30) (by norm_num) h3 (by linarith) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
        (exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢
      linarith
    · have e (x : ℝ) : Real.exp ((1 - 1.42 ^ 2 / 2) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
      exact centre_test (l := 5.5) (u := a + 1) (z := 1.56) (El := 1) (Eu := 1) (by norm_num) h3 (by linarith) (by linarith)
        (by norm_num) (small_noise h).1 (e _) (e _) (by norm_num) (by linarith)

/-- `μ(1, 1) < μ(2)`, by composition. -/
private theorem sqrt_two_mul_lt {a : ℝ} (h : 2.25 ≤ a) : √2 * dgMuStar a < dgMuShift a 2 := by
  have ha : 0 < a := by linarith
  obtain ⟨n1, -⟩ := norm_bounds ha rfl
  have hq := (small_noise h).2
  have s1 := sqrt_two_pi_bounds.1
  have h1 : dgLevel a 0 ≤ 1.2 * a := by
    rw [← neg_le_neg_iff, ← Phi_strictMono.le_iff_le, Phi_neg_level_zero ha]
    refine (mills_upper' (show 0 < 1.2 * a by positivity)).trans ?_
    have hp := phi_mul_sqrt (1.2 * a)
    have hp1 : Real.exp (-(1.2 * a) ^ 2 / 2) ≤ Real.exp (-a ^ 2 / 2) := Real.exp_le_exp.2 (by nlinarith)
    set q := Real.exp (-a ^ 2 / 2)
    have hq0 : 0 < q := Real.exp_pos _
    have hp2 : phi (1.2 * a) ≤ q / 2 := by nlinarith [phi_pos (1.2 * a)]
    have h3 : 1 / dgNorm a ≤ 1 / (1 + 2 * q) := by gcongr
    have h4 : 1 / (1 + 2 * q) ≤ 1 - q := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h5 : phi (1.2 * a) / (1.2 * a) ≤ phi (1.2 * a) := div_le_self (phi_pos _).le (by linarith)
    linarith
  have h2 := level_add_lt ha
  have h3 : dgMuStar a = 2 * dgLevel a 0 := by
    have := dgMuShift_odd ha 0
    rw [← dgMuShift_one ha]; simpa using this
  have h4 : √2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h5 : 0 < dgLevel a 0 := by have := ha.trans (lt_dgMuStar ha); linarith
  rw [h3]
  nlinarith

/-- The Chernoff bound of the tail at `1`, in normal levels. -/
private theorem chernoff_one {a : ℝ} (h : 4 ≤ a) : Real.exp (-(a ^ 2 / 6)) ≤ Phi (-(0.14 * a)) := by
  have := tail_ge (N := 1 / 3) (b := 0.14) (E := 12) (by norm_num) h (by norm_num) (by norm_num)
    (exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num) (by norm_num)
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

private theorem chernoff_far {a : ℝ} (h : 2.25 ≤ a) {m : ℝ} (hm : 2 ≤ m) :
    Real.exp (-(a ^ 2 * m ^ 2 / 6)) ≤ Phi (-((m - 0.75) / √3 * a)) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have hs1 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hs2 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb : 0 < (m - 0.75) / √3 := div_pos (by linarith) hs
  have hb2 : ((m - 0.75) / √3) ^ 2 = (m - 0.75) ^ 2 / 3 := by rw [div_pow, h3]
  have hN : (m ^ 2 / 3 - ((m - 0.75) / √3) ^ 2) = 0.5 * m - 0.1875 := by rw [hb2]; ring
  have := tail_ge (N := m ^ 2 / 3) (b := (m - 0.75) / √3) (l := 2.25) (E := 7.38 * (1.2656 * m - 1.4747)) (by norm_num) h hb
    (by linarith) ?_ ?_ ?_
  · refine le_trans (le_of_eq ?_) this
    congr 1; ring
  · rw [hN]
    have e : (0.5 * m - 0.1875) * 2.25 ^ 2 / 2 = 2 + ((0.5 * m - 0.1875) * 2.25 ^ 2 / 2 - 2) := by ring
    rw [e, Real.exp_add]
    have e2 : 7.38 ≤ Real.exp 2 := exp_ge_of (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have e3 := Real.add_one_le_exp ((0.5 * m - 0.1875) * 2.25 ^ 2 / 2 - 2)
    refine mul_le_mul e2 (le_trans ?_ e3) (by linarith) (Real.exp_pos _).le
    nlinarith
  · rw [hN]; nlinarith
  · -- the variable `y = 2.25 (m - 0.75) / √3`
    have hy : (m - 0.75) / √3 * 2.25 = 2.25 / √3 * (m - 0.75) := by ring
    have k1 : 1.2989 ≤ 2.25 / √3 := by rw [le_div_iff₀ hs]; nlinarith
    have k2 : 2.25 / √3 ≤ 1.2992 := by rw [div_le_iff₀ hs]; nlinarith
    rw [hy]
    have y1 : 1.2989 * (m - 0.75) ≤ 2.25 / √3 * (m - 0.75) := by gcongr; linarith
    have y2 : 2.25 / √3 * (m - 0.75) ≤ 1.2992 * (m - 0.75) := by gcongr; linarith
    set y := 2.25 / √3 * (m - 0.75)
    have y3 : 1.6236 ≤ y := by linarith
    have y4 : 2.507 * (1 + y ^ 2) ≤ y * (3.4582 * y) := by nlinarith
    exact y4.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

/-- A point mass bounds the normal level of a far tail. -/
private theorem far_level {a x : ℝ} (h : 2.25 ≤ a) (hx : 1 ≤ x) :
    Phi (-x) ≤ Real.exp (-x ^ 2 / 2) / dgNorm a ^ 3 := by
  have hz := (small_noise h).1
  have hZ := pow_pos (dgNorm_pos (show 0 < a by linarith)) 3
  have s1 := sqrt_two_pi_bounds.1
  refine (mills_upper' (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by linarith) hZ, ← phi_mul_sqrt]
  have hp := phi_pos x
  calc phi x * dgNorm a ^ 3 ≤ phi x * (√(2 * Real.pi) * 1) := by gcongr; linarith
    _ ≤ phi x * (√(2 * Real.pi) * x) := by gcongr
    _ = _ := by ring

/-! ### The sum statistic of the vector pair -/

/-- The linear statistic `⟨D, x⟩`. -/
private def stat {d : ℕ} (D x : Fin d → ℤ) : ℤ := ∑ i, D i * x i

/-- The upper tail `P (k ≤ ⟨D, X⟩)`. -/
private noncomputable def statTail (a : ℝ) {d : ℕ} (D : Fin d → ℤ) (k : ℤ) : ℝ := (dgVec a d).real {x | k ≤ stat D x}

private theorem prob_dgVec {a : ℝ} (ha : 0 < a) (d : ℕ) : IsProbabilityMeasure (dgVec a d) := by
  have := isProbabilityMeasure_dgMeasure ha
  rw [dgVec]; infer_instance

private theorem prob_dgVecShift {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) : IsProbabilityMeasure (dgVecShift a D) := by
  have := prob_dgVec ha d
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 this

private theorem dgShift_single {a : ℝ} (ha : 0 < a) (n k : ℤ) : dgShift a n {k} = ENNReal.ofReal (dgMass a (k - n)) := by
  have h : (fun x : ℤ => x + n) ⁻¹' {k} = {k - n} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [dgShift, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete), h, dgMeasure_singleton ha]

/-- The likelihood ratio is a monotone function of the statistic. -/
private theorem shift_eq_withDensity {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) {n : ℤ} (hn : ∑ i, D i ^ 2 = n) :
    dgVecShift a D = (dgVec a d).withDensity fun x => ENNReal.ofReal (Real.exp (a ^ 2 * stat D x - a ^ 2 * n / 2)) := by
  have := isProbabilityMeasure_dgMeasure ha
  have (i : Fin d) := isProbabilityMeasure_dgShift ha (D i)
  refine Measure.ext_of_singleton fun x => ?_
  rw [withDensity_apply _ (MeasurableSet.of_discrete), Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac, dgVecShift_eq_pi ha, dgVec, Measure.pi_singleton, Measure.pi_singleton, smul_eq_mul]
  simp_rw [dgShift_single ha, dgMeasure_singleton ha]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (dgMass_pos ha _).le,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ => (dgMass_pos ha _).le,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (dgMass_pos ha _).le)]
  congr 1
  have h (i : Fin d) : dgMass a (x i - D i) =
      dgMass a (x i) * Real.exp (a ^ 2 * ((D i : ℝ) * x i) - a ^ 2 * (D i : ℝ) ^ 2 / 2) := by
    rw [sub_eq_add_neg, dgMass_mul_exp ha]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib, stat, ← hn]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]

private theorem stat_best {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) {n : ℤ} (hn : ∑ i, D i ^ 2 = n) (c : ℝ)
    (S : Set (Fin d → ℤ)) :
    (dgVecShift a D).real S - Real.exp (a ^ 2 * c - a ^ 2 * n / 2) * (dgVec a d).real S
      ≤ (dgVecShift a D).real {x | c < stat D x}
        - Real.exp (a ^ 2 * c - a ^ 2 * n / 2) * (dgVec a d).real {x | c < stat D x} := by
  have := prob_dgVec ha d
  have := prob_dgVecShift ha D
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  set C := {x : Fin d → ℤ | c < stat D x} with hC
  have h1 : dgVecShift a D (S \ C) ≤ ENNReal.ofReal (Real.exp (a ^ 2 * c - a ^ 2 * n / 2)) * dgVec a d (S \ C) := by
    rw [shift_eq_withDensity ha D hn, withDensity_apply _ (MeasurableSet.of_discrete), ← setLIntegral_const]
    refine setLIntegral_mono (measurable_of_countable _) fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h : (stat D x : ℝ) ≤ c := not_lt.1 hx.2
    linarith [mul_le_mul_of_nonneg_left h ha2]
  have h2 : ENNReal.ofReal (Real.exp (a ^ 2 * c - a ^ 2 * n / 2)) * dgVec a d (C \ S) ≤ dgVecShift a D (C \ S) := by
    rw [shift_eq_withDensity ha D hn, withDensity_apply _ (MeasurableSet.of_discrete), ← setLIntegral_const]
    refine setLIntegral_mono (measurable_of_countable _) fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h : c < (stat D x : ℝ) := hx.1
    linarith [mul_le_mul_of_nonneg_left h.le ha2]
  set t := Real.exp (a ^ 2 * c - a ^ 2 * n / 2) with ht
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  have h1' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
  have h2' := ENNReal.toReal_mono (measure_ne_top _ _) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0] at h1' h2'
  simp only [← measureReal_def] at h1' h2'
  have e (μ : Measure (Fin d → ℤ)) [IsProbabilityMeasure μ] (A B : Set (Fin d → ℤ)) :
      μ.real A = μ.real (A ∩ B) + μ.real (A \ B) := (measureReal_inter_add_sdiff (MeasurableSet.of_discrete)).symm
  rw [e _ S C, e (dgVec a d) S C, e _ C S, e (dgVec a d) C S, inter_comm C S]
  linarith

private theorem gauss_tangent {B : ℝ} (hB : 0 < B) (z w : ℝ) :
    Phi (w + B) - Real.exp (-B * z - B ^ 2 / 2) * Phi w ≤ Phi (z + B) - Real.exp (-B * z - B ^ 2 / 2) * Phi z := by
  set t := Real.exp (-B * z - B ^ 2 / 2) with ht
  have hd (x : ℝ) : HasDerivAt (fun x => Phi (x + B) - t * Phi x)
      (phi x * (Real.exp (-B * x - B ^ 2 / 2) - t)) x := by
    have h1 := ((hasDerivAt_Phi (x + B)).comp_add_const x B).sub ((hasDerivAt_Phi x).const_mul t)
    refine h1.congr_deriv ?_
    rw [phi_eq, phi_eq, mul_sub, mul_assoc, ← Real.exp_add]
    rw [show -x ^ 2 / 2 + (-B * x - B ^ 2 / 2) = -(x + B) ^ 2 / 2 by ring]
    ring
  have hdiff : Differentiable ℝ fun x => Phi (x + B) - t * Phi x := fun x => (hd x).differentiableAt
  rcases le_total w z with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Iic z) hdiff.continuous.continuousOn hdiff.differentiableOn (fun x hx => ?_)
      (mem_Iic.2 h) self_mem_Iic h
    rw [(hd x).deriv]
    rw [interior_Iic] at hx
    refine mul_nonneg (phi_pos x).le (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
    nlinarith [Set.mem_Iio.1 hx]
  · refine antitoneOn_of_deriv_nonpos (convex_Ici z) hdiff.continuous.continuousOn hdiff.differentiableOn (fun x hx => ?_)
      self_mem_Ici (mem_Ici.2 h) h
    rw [(hd x).deriv]
    rw [interior_Ici] at hx
    refine mul_nonpos_of_nonneg_of_nonpos (phi_pos x).le (sub_nonpos.2 (Real.exp_le_exp.2 ?_))
    nlinarith [Set.mem_Ioi.1 hx]

private theorem shift_tail {a : ℝ} {d : ℕ} (D : Fin d → ℤ) {n : ℤ} (hn : ∑ i, D i ^ 2 = n) (k : ℤ) :
    (dgVecShift a D).real {x | k ≤ stat D x} = statTail a D (k - n) := by
  rw [dgVecShift, map_measureReal_apply (measurable_of_countable _) (MeasurableSet.of_discrete), statTail]
  congr 1
  ext x
  have : stat D (x + D) = stat D x + n := by
    rw [stat, stat, ← hn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  simp only [mem_preimage, mem_ofPred_eq, this]
  omega

/-- The reflection `x ↦ D - x` exchanges the two laws. -/
private theorem reflect {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) :
    (dgVec a d).map (fun x => D - x) = dgVecShift a D ∧ (dgVecShift a D).map (fun x => D - x) = dgVec a d := by
  have h1 : (dgVec a d).map (fun x => D - x) = dgVecShift a D := by
    have := isProbabilityMeasure_dgMeasure ha
    have (i : Fin d) : IsProbabilityMeasure ((dgMeasure a).map fun x => D i - x) := by
      rw [(dgMeasure_map_sub ha (D i)).1]; exact isProbabilityMeasure_dgShift ha (D i)
    rw [dgVecShift_eq_pi ha]
    have h := Measure.pi_map_pi (μ := fun _ : Fin d => dgMeasure a) (f := fun i x => D i - x)
      fun i => (measurable_of_countable _).aemeasurable
    simp_rw [(dgMeasure_map_sub ha _).1] at h
    exact h
  refine ⟨h1, ?_⟩
  rw [← h1, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have : ((fun x : Fin d → ℤ => D - x) ∘ fun x => D - x) = id := by funext x; simp
  rw [this, Measure.map_id]

/-- **Sufficiency.** If each threshold test of the statistic is below the Gaussian curve, then the vector pair is `μ`-GDP. -/
private theorem symIndist_of_windows {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) {d : ℕ} (D : Fin d → ℤ) {n : ℤ}
    (hn : ∑ i, D i ^ 2 = n)
    (h : ∀ k : ℤ, ∃ x y : ℝ, Phi (-x) ≤ statTail a D k ∧ statTail a D (k - n) ≤ Phi (-y) ∧ x - y ≤ μ) :
    SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a D) := by
  have := prob_dgVec ha d
  have := prob_dgVecShift ha D
  have h1 : Indist (Curve.gdp μ) (dgVec a d) (dgVecShift a D) := by
    intro A hA
    rcases eq_or_ne (dgVec a d A) 0 with h0 | h0
    · have : dgVecShift a D ≪ dgVec a d := by
        rw [shift_eq_withDensity ha D hn]; exact withDensity_absolutelyContinuous _ _
      rw [this h0]
      exact zero_le
    rcases eq_or_ne (dgVec a d A) 1 with h2 | h2
    · rw [h2, Curve.gdp_apply_one]; exact prob_le_one
    obtain ⟨w, hw⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0) (lt_of_le_of_ne prob_le_one h2)
    rw [← hw, Curve.gdp_stdNormalCDF, ← ofReal_Phi]
    have hp : (dgVec a d).real A = Phi w := by
      rw [measureReal_def, ← hw, ← ofReal_Phi, ENNReal.toReal_ofReal (Phi_pos _).le]
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Phi_pos _).le, ← measureReal_def]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (-μ * w - μ ^ 2 / 2 + a ^ 2 * n / 2) / a ^ 2 := ⟨_, rfl⟩
    have hc' : a ^ 2 * c - a ^ 2 * n / 2 = -μ * w - μ ^ 2 / 2 := by rw [hc]; field_simp; ring
    have hs := stat_best ha D hn c A
    rw [hc', hp] at hs
    have hset : {x : Fin d → ℤ | c < stat D x} = {x | ⌊c⌋ + 1 ≤ stat D x} := by
      ext x; simp only [mem_ofPred_eq, Int.add_one_le_iff, Int.floor_lt]
    rw [hset, shift_tail D hn, ← statTail] at hs
    obtain ⟨x, y, hx, hy, hxy⟩ := h (⌊c⌋ + 1)
    have ht := gauss_tangent hμ w (-x)
    have hm : Phi (-y) ≤ Phi (-x + μ) := Phi_strictMono.monotone (by linarith)
    have := mul_le_mul_of_nonneg_left hx (Real.exp_pos (-μ * w - μ ^ 2 / 2)).le
    linarith
  refine ⟨h1, ?_⟩
  obtain ⟨r1, r2⟩ := reflect ha D
  have h2 := h1.map (f := fun x => D - x) (measurable_of_countable _)
  rwa [r1, r2] at h2

private theorem statTail_symm {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (k : ℤ) :
    statTail a D (1 - k) = 1 - statTail a D k := by
  have := prob_dgVec ha d
  have h0 : (dgVec a d).map (fun x => 0 - x) = dgVec a d := by
    rw [(reflect ha (0 : Fin d → ℤ)).1, dgVecShift]
    simp
  have e : statTail a D (1 - k) = (dgVec a d).real {x | k ≤ stat D x}ᶜ := by
    rw [statTail]
    nth_rewrite 1 [← h0]
    rw [map_measureReal_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
    congr 1
    ext x
    have : stat D (0 - x) = -stat D x := by simp [stat]
    simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, this]
    omega
  rw [e, probReal_compl_eq_one_sub (MeasurableSet.of_discrete), statTail]

/-! ### Sub-Gaussian tails -/

private theorem subgaussian_scalar {a : ℝ} (ha : 0 < a) :
    HasSubgaussianMGF (fun x : ℤ => (x : ℝ)) ⟨1 / a ^ 2, by positivity⟩ (dgMeasure a) := by
  have hZ := dgNorm_pos ha
  have key (t : ℝ) : ∫⁻ x : ℤ, ENNReal.ofReal (Real.exp (t * x)) ∂dgMeasure a
      ≤ ENNReal.ofReal (Real.exp (1 / a ^ 2 * t ^ 2 / 2)) := by
    have h (k : ℤ) : dgMass a k * Real.exp (t * k)
        = Real.exp (1 / a ^ 2 * t ^ 2 / 2) / dgNorm a * Real.exp (-(a * (k - t / a ^ 2)) ^ 2 / 2) := by
      rw [dgMass, dgWeight, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
      congr 2
      field_simp
      ring
    have hs := (summable_dgTheta ha (t / a ^ 2)).mul_left (Real.exp (1 / a ^ 2 * t ^ 2 / 2) / dgNorm a)
    rw [dgMeasure, lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.ofReal_mul (dgMass_pos ha _).le, h]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal ?_
    have := dgTheta_le_dgNorm ha (-(t / a ^ 2))
    simp only [← sub_eq_add_neg] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hZ]
    gcongr
  have hm (t : ℝ) : AEStronglyMeasurable (fun x : ℤ => Real.exp (t * x)) (dgMeasure a) :=
    (measurable_of_countable _).aestronglyMeasurable
  refine ⟨fun t => ⟨hm t, ?_⟩, fun t => ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact (key t).trans_lt ENNReal.ofReal_lt_top
  · rw [mgf, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le) (hm t)]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (key t)

private theorem statTail_le {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (hn : ∑ i, D i ^ 2 = 3) {m : ℤ} (hm : 0 ≤ m) :
    statTail a D m ≤ Real.exp (-(a ^ 2 * m ^ 2 / 6)) := by
  have := isProbabilityMeasure_dgMeasure ha
  have hind : iIndepFun (fun (i : Fin d) (x : Fin d → ℤ) => (D i : ℝ) * (x i : ℝ)) (dgVec a d) :=
    iIndepFun_pi (μ := fun _ : Fin d => dgMeasure a) (X := fun i (x : ℤ) => (D i : ℝ) * (x : ℝ))
      fun i => (measurable_of_countable _).aemeasurable
  obtain ⟨c, hc⟩ : ∃ c : Fin d → ℝ≥0, ∀ i, (c i : ℝ) = (D i : ℝ) ^ 2 * (1 / a ^ 2) :=
    ⟨fun i => ⟨(D i : ℝ) ^ 2 * (1 / a ^ 2), by positivity⟩, fun i => rfl⟩
  have hsub (i : Fin d) : HasSubgaussianMGF (fun x : Fin d → ℤ => (D i : ℝ) * (x i : ℝ)) (c i) (dgVec a d) := by
    refine HasSubgaussianMGF.of_map (Y := fun x : Fin d → ℤ => x i) (X := fun x : ℤ => (D i : ℝ) * (x : ℝ))
      (measurable_pi_apply i).aemeasurable ?_
    have e := (measurePreserving_eval (fun _ : Fin d => dgMeasure a) i).map_eq
    unfold Function.eval at e
    rw [dgVec, e]
    have h := (subgaussian_scalar ha).const_mul (D i : ℝ)
    have hce : c i = ⟨(D i : ℝ) ^ 2, sq_nonneg _⟩ * ⟨1 / a ^ 2, by positivity⟩ := NNReal.eq (hc i)
    rwa [hce]
  have h := (HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) fun i _ => hsub i).measure_ge_le
    (ε := (m : ℝ)) (by exact_mod_cast hm)
  have hD : ∑ i, (D i : ℝ) ^ 2 = 3 := by exact_mod_cast hn
  have e : {x : Fin d → ℤ | (m : ℝ) ≤ ∑ i, (D i : ℝ) * (x i : ℝ)} = {x | m ≤ stat D x} := by
    ext x
    simp only [mem_ofPred_eq, stat]
    rw [← Int.cast_le (R := ℝ)]
    push_cast
    rfl
  rw [e] at h
  rw [statTail]
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun i _ => hc i, ← Finset.sum_mul, hD]
  field_simp
  ring

/-! ### Three unit coordinates -/

private theorem unit_cases {z : ℤ} (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have h1 : (z - 1) * (z + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h | h
  · left; omega
  · right; omega

/-- `D` has the entries `± 1` at the three different places `i, j, k` and `0` elsewhere. -/
private structure IsTriple {d : ℕ} (D : Fin d → ℤ) (i j k : Fin d) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  sqi : D i ^ 2 = 1
  sqj : D j ^ 2 = 1
  sqk : D k ^ 2 = 1
  zero : ∀ l, l ≠ i → l ≠ j → l ≠ k → D l = 0

private theorem IsTriple.sum {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (h : IsTriple D i j k) (f : Fin d → ℤ)
    (hf : ∀ l, D l = 0 → f l = 0) : ∑ l, f l = f i + f j + f k := by
  have hs : ∑ l ∈ ({i, j, k} : Finset (Fin d)), f l = ∑ l, f l := by
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => hf l ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact h.zero l hl.1 hl.2.1 hl.2.2
  rw [← hs, Finset.sum_insert (by simp [h.ij, h.ik]), Finset.sum_insert (by simp [h.jk]), Finset.sum_singleton, add_assoc]

/-- The atom of three signed coordinates. -/
private def atomSet {d : ℕ} (D : Fin d → ℤ) (i j k : Fin d) (u v w : ℤ) : Set (Fin d → ℤ) :=
  {x | D i * x i = u ∧ D j * x j = v ∧ D k * x k = w}

private theorem atom_eq {a : ℝ} (ha : 0 < a) {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (h : IsTriple D i j k) (u v w : ℤ) :
    (dgVec a d).real (atomSet D i j k u v w)
      = Real.exp (-a ^ 2 / 2) ^ (u.natAbs ^ 2 + v.natAbs ^ 2 + w.natAbs ^ 2) / dgNorm a ^ 3 := by
  have := isProbabilityMeasure_dgMeasure ha
  have hind : iIndepFun (fun (l : Fin d) (x : Fin d → ℤ) => D l * x l) (dgVec a d) :=
    iIndepFun_pi (μ := fun _ : Fin d => dgMeasure a) (X := fun l (x : ℤ) => D l * x)
      fun i => (measurable_of_countable _).aemeasurable
  have h1 := hind.measure_inter_preimage_eq_mul ({i, j, k} : Finset (Fin d))
    (sets := fun l => if l = i then {u} else if l = j then {v} else {w}) fun l _ => MeasurableSet.of_discrete
  have e : (⋂ l ∈ ({i, j, k} : Finset (Fin d)), (fun x : Fin d → ℤ => D l * x l) ⁻¹'
      (if l = i then {u} else if l = j then {v} else {w})) = atomSet D i j k u v w := by
    ext x
    simp [atomSet, h.ij.symm, h.ik.symm, h.jk.symm]
  have hf (l : Fin d) (hl : D l ^ 2 = 1) (z : ℤ) : dgVec a d ((fun x : Fin d → ℤ => D l * x l) ⁻¹' {z}) =
      ENNReal.ofReal (Real.exp (-a ^ 2 / 2) ^ (z.natAbs ^ 2) / dgNorm a) := by
    have e1 : (fun x : Fin d → ℤ => D l * x l) ⁻¹' {z} = (fun x : Fin d → ℤ => x l) ⁻¹' {D l * z} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hx; rw [← hx, ← mul_assoc, ← sq, hl, one_mul]
      · intro hx; rw [hx, ← mul_assoc, ← sq, hl, one_mul]
    have e2 := (measurePreserving_eval (fun _ : Fin d => dgMeasure a) l).map_eq
    unfold Function.eval at e2
    rw [e1, ← Measure.map_apply (measurable_pi_apply l) (MeasurableSet.of_discrete), dgVec, e2, dgMeasure_singleton ha, dgMass]
    congr 2
    rw [weight_eq, Int.natAbs_mul]
    rcases unit_cases hl with h0 | h0 <;> simp [h0]
  rw [e, Finset.prod_insert (by simp [h.ij, h.ik]), Finset.prod_insert (by simp [h.jk]), Finset.prod_singleton] at h1
  simp only [ite_true, h.ij.symm, h.ik.symm, h.jk.symm, ite_false] at h1
  rw [hf i h.sqi, hf j h.sqj, hf k h.sqk] at h1
  have hZ := dgNorm_pos ha
  have hq := Real.exp_pos (-a ^ 2 / 2)
  rw [measureReal_def, h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity), pow_add, pow_add]
  field_simp

private theorem atom_subset {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (h : IsTriple D i j k) {u v w m : ℤ} (hm : m ≤ u + v + w) :
    atomSet D i j k u v w ⊆ {x | m ≤ stat D x} := by
  rintro x ⟨h1, h2, h3⟩
  rw [mem_ofPred_eq, stat, h.sum (fun l => D l * x l) fun l hl => by simp [hl], h1, h2, h3]
  exact hm

private theorem tail_ge_atom {a : ℝ} (ha : 0 < a) {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (h : IsTriple D i j k)
    {u v w m : ℤ} (hm : m ≤ u + v + w) :
    Real.exp (-a ^ 2 / 2) ^ (u.natAbs ^ 2 + v.natAbs ^ 2 + w.natAbs ^ 2) / dgNorm a ^ 3 ≤ statTail a D m := by
  have := prob_dgVec ha d
  rw [← atom_eq ha h, statTail]
  exact measureReal_mono (atom_subset h hm)

/-- Three permutations of one atom. -/
private theorem tail_ge_three {a : ℝ} (ha : 0 < a) {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (h : IsTriple D i j k)
    {u v m : ℤ} (huv : u ≠ v) (hm : m ≤ u + v + v) :
    3 * Real.exp (-a ^ 2 / 2) ^ (u.natAbs ^ 2 + v.natAbs ^ 2 + v.natAbs ^ 2) / dgNorm a ^ 3 ≤ statTail a D m := by
  have := prob_dgVec ha d
  have d1 : Disjoint (atomSet D i j k u v v) (atomSet D i j k v u v) :=
    Set.disjoint_left.2 fun x h1 h2 => huv (h1.1.symm.trans h2.1)
  have d2 : Disjoint (atomSet D i j k u v v ∪ atomSet D i j k v u v) (atomSet D i j k v v u) := by
    refine Set.disjoint_left.2 fun x h1 h2 => ?_
    rcases h1 with h1 | h1
    · exact huv (h1.1.symm.trans h2.1)
    · exact huv (h1.2.1.symm.trans h2.2.1)
  have hs : atomSet D i j k u v v ∪ atomSet D i j k v u v ∪ atomSet D i j k v v u ⊆ {x | m ≤ stat D x} :=
    union_subset (union_subset (atom_subset h hm) (atom_subset h (by linarith))) (atom_subset h (by linarith))
  refine le_trans (le_of_eq ?_) (measureReal_mono (μ := dgVec a d) hs)
  rw [measureReal_union d2 (MeasurableSet.of_discrete), measureReal_union d1 (MeasurableSet.of_discrete), atom_eq ha h,
    atom_eq ha h, atom_eq ha h, show v.natAbs ^ 2 + u.natAbs ^ 2 + v.natAbs ^ 2 = u.natAbs ^ 2 + v.natAbs ^ 2 + v.natAbs ^ 2 by ring,
    show v.natAbs ^ 2 + v.natAbs ^ 2 + u.natAbs ^ 2 = u.natAbs ^ 2 + v.natAbs ^ 2 + v.natAbs ^ 2 by ring]
  ring

/-- The tail at `1`, from above. -/
private theorem tail_one_le_half {a : ℝ} (ha : 0 < a) {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (h : IsTriple D i j k) :
    statTail a D 1 ≤ (1 - 1 / dgNorm a ^ 3) / 2 := by
  have := prob_dgVec ha d
  have h1 := statTail_symm ha D 1
  have h2 := atom_eq ha h 0 0 0
  have hs : {x | 1 ≤ stat D x} ∪ atomSet D i j k 0 0 0 ⊆ {x : Fin d → ℤ | 0 ≤ stat D x} := by
    refine union_subset (fun x hx => ?_) (atom_subset h (by norm_num))
    have : 1 ≤ stat D x := hx
    exact (by omega : 0 ≤ stat D x)
  have hd : Disjoint {x | 1 ≤ stat D x} (atomSet D i j k 0 0 0) := by
    refine Set.disjoint_left.2 fun x h1 ⟨h2, h3, h4⟩ => ?_
    have h5 : 1 ≤ stat D x := h1
    rw [stat, h.sum (fun l => D l * x l) fun l hl => by simp [hl], h2, h3, h4] at h5
    omega
  have h3 := measureReal_mono (μ := dgVec a d) hs
  rw [measureReal_union hd (MeasurableSet.of_discrete), h2] at h3
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, pow_zero] at h3
  rw [sub_self] at h1
  rw [← statTail, ← statTail, h1] at h3
  linarith

/-- The atom nearest to the diagonal. -/
private theorem tail_ge_even {a : ℝ} (ha : 0 < a) {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (h : IsTriple D i j k)
    {m : ℤ} (hm : 0 ≤ m) : Real.exp (-(a * √((m ^ 2 + 2) / 3)) ^ 2 / 2) / dgNorm a ^ 3 ≤ statTail a D m := by
  have hZ := pow_pos (dgNorm_pos ha) 3
  have key (u v w : ℕ) (h1 : (u + v + w : ℤ) = m) (h2 : 3 * (u ^ 2 + v ^ 2 + w ^ 2) ≤ m ^ 2 + 2) :
      Real.exp (-(a * √((m ^ 2 + 2) / 3)) ^ 2 / 2) / dgNorm a ^ 3 ≤ statTail a D m := by
    refine le_trans ?_ (tail_ge_atom ha h (u := u) (v := v) (w := w) h1.ge)
    simp only [Int.natAbs_natCast]
    rw [← Real.exp_nat_mul]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hZ.le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h3 : (3 * (u ^ 2 + v ^ 2 + w ^ 2) : ℝ) ≤ (m : ℝ) ^ 2 + 2 := by exact_mod_cast h2
    push_cast
    nlinarith [sq_nonneg a]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨r, hr | hr | hr⟩ : ∃ r : ℕ, n = 3 * r ∨ n = 3 * r + 1 ∨ n = 3 * r + 2 := ⟨n / 3, by omega⟩
  · subst hr; exact key r r r (by push_cast; ring) (by push_cast; nlinarith)
  · subst hr; exact key (r + 1) r r (by push_cast; ring) (by push_cast; nlinarith)
  · subst hr; exact key (r + 1) (r + 1) r (by push_cast; ring) (by push_cast; nlinarith)

/-- The windows of the tests `m ≤ S` with `m ≥ 5`. -/
private theorem far_window {a : ℝ} (h : 2.25 ≤ a) {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (hD : IsTriple D i j k)
    (hn : ∑ i, D i ^ 2 = 3) {m : ℤ} (hm5 : 5 ≤ m) :
    ∃ x y : ℝ, Phi (-x) ≤ statTail a D m ∧ statTail a D (m - 3) ≤ Phi (-y) ∧ x - y ≤ 2.31 * a := by
  have ha : 0 < a := by linarith
  have s0 : 0 < √3 := by positivity
  have s2 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm5
  have g1 : √(((m : ℝ) ^ 2 + 2) / 3) ≤ (m + 0.2) / √3 := by
    rw [Real.sqrt_div (by positivity)]
    gcongr
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have g2 : 1 ≤ √(((m : ℝ) ^ 2 + 2) / 3) := Real.one_le_sqrt.2 (by nlinarith)
  have b1 := (far_level h (show 1 ≤ a * √(((m : ℝ) ^ 2 + 2) / 3) by nlinarith)).trans
    (tail_ge_even ha hD (show 0 ≤ m by omega))
  have b2 := statTail_le ha D hn (show 0 ≤ m - 3 by omega)
  have b3 := chernoff_far h (m := ((m - 3 : ℤ) : ℝ)) (by push_cast; linarith)
  refine ⟨a * √(((m : ℝ) ^ 2 + 2) / 3), (((m - 3 : ℤ) : ℝ) - 0.75) / √3 * a, b1, b2.trans b3,
    ?_⟩
  have : a * √(((m : ℝ) ^ 2 + 2) / 3) ≤ a * ((m + 0.2) / √3) := by gcongr
  have e : a * ((m + 0.2) / √3) - (((m - 3 : ℤ) : ℝ) - 0.75) / √3 * a = 3.95 / √3 * a := by push_cast; ring
  have e2 : 3.95 / √3 ≤ 2.31 := by rw [div_le_iff₀ s0]; linarith
  nlinarith

/-- All tests `m ≤ S` with `m ≥ 2` have windows below one number `μ < μ(2)`. -/
private theorem triple_window {a : ℝ} (h : 2.25 ≤ a) {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (hD : IsTriple D i j k)
    (hn : ∑ i, D i ^ 2 = 3) :
    ∃ μ, 0 < μ ∧ μ < dgMuShift a 2 ∧ ∀ m : ℤ, 2 ≤ m →
      ∃ x y : ℝ, Phi (-x) ≤ statTail a D m ∧ statTail a D (m - 3) ≤ Phi (-y) ∧ x - y ≤ μ := by
  have ha : 0 < a := by linarith
  have hZ0 := dgNorm_pos ha
  have hZ := pow_pos hZ0 3
  obtain ⟨hz, hq⟩ := small_noise h
  obtain ⟨n1, n2⟩ := norm_bounds ha rfl
  obtain ⟨b, hb0, hb1, hb2⟩ := centre_level h
  have hax := axis_ge h
  have hq0 := Real.exp_pos (-a ^ 2 / 2)
  have t1 := tail_one_le ha rfl (by linarith)
  have t2 := tail_two_le ha rfl (by linarith)
  have z0 := Phi_neg_level_zero ha
  set q := Real.exp (-a ^ 2 / 2) with hqdef
  have hZ1 : 1 ≤ dgNorm a := by linarith
  have hZ3 : 1 ≤ dgNorm a ^ 3 := one_le_pow₀ hZ1
  -- the level of the test `3 ≤ S`
  have a3 : q ^ 3 / dgNorm a ^ 3 ≤ statTail a D 3 := by simpa using tail_ge_atom ha hD (u := 1) (v := 1) (w := 1) (m := 3) (by norm_num)
  obtain ⟨x3, hx3⟩ : ∃ x, Phi (-x) = q ^ 3 / dgNorm a ^ 3 := by
    have h1 : q ^ 3 / dgNorm a ^ 3 < 1 := by
      rw [div_lt_one hZ]
      have : q ^ 3 < 1 := pow_lt_one₀ hq0.le (by linarith) (by norm_num)
      linarith
    exact ⟨-probit (q ^ 3 / dgNorm a ^ 3), by rw [neg_neg, Phi_probit (by positivity) h1]⟩
  have hx3' : x3 < dgLevel a 1 := by
    rw [← neg_lt_neg_iff, ← Phi_strictMono.lt_iff_lt, hx3]
    refine t2.trans_lt ?_
    rw [lt_div_iff₀ hZ]
    have : q * dgNorm a ^ 3 < 1 := by nlinarith
    calc q ^ 4 * dgNorm a ^ 3 = q ^ 3 * (q * dgNorm a ^ 3) := by ring
      _ < q ^ 3 * 1 := by gcongr
      _ = _ := by ring
  -- the level of the test `1 ≤ S`
  have a1 : Phi (-dgLevel a 0) ≤ statTail a D 1 := by
    have h1 : 3 * q / dgNorm a ^ 3 ≤ statTail a D 1 := by
      simpa using tail_ge_three ha hD (u := 1) (v := 0) (m := 1) (by norm_num) (by norm_num)
    refine t1.trans (le_trans ?_ h1)
    rw [le_div_iff₀ hZ]
    nlinarith
  have a2 : 3 * q ^ 2 / dgNorm a ^ 3 ≤ statTail a D 2 := by
    simpa using tail_ge_three ha hD (u := 0) (v := 1) (m := 2) (by norm_num) (by norm_num)
  have mu2 := muShift_two ha
  refine ⟨max (2 * (b * a)) (max (x3 + dgLevel a 0) (2.31 * a)), lt_max_of_lt_left (by positivity),
    max_lt hb1 (max_lt (by linarith) (by linarith)), fun m hm => ?_⟩
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √3 := by positivity
  have s1 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have s2 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain rfl | rfl | rfl | hm5 : m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m := by omega
  · refine ⟨b * a, -(b * a), hb2.trans a2, ?_, (by linarith : _ ≤ 2 * (b * a)).trans (le_max_left _ _)⟩
    have e := statTail_symm ha D 2
    norm_num at e ⊢
    rw [e]
    have := hb2.trans a2
    rw [Phi_neg] at this
    linarith
  · refine ⟨x3, -dgLevel a 0, hx3.le.trans a3, ?_,
      (by linarith : _ ≤ x3 + dgLevel a 0).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    have e := statTail_symm ha D 1
    norm_num at e ⊢
    rw [e]
    rw [Phi_neg] at a1
    linarith
  · have h6 : √(((4 : ℤ) ^ 2 + 2 : ℝ) / 3) = √6 := by norm_num
    have g1 : √6 < 2.4495 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have g2 : 2 < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have f := tail_ge_even ha hD (m := 4) (by norm_num)
    rw [h6] at f
    refine ⟨a * √6, 0.14 * a, (far_level h (by nlinarith)).trans f, ?_,
      (by nlinarith : _ ≤ 2.31 * a).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    rw [show (4 : ℤ) - 3 = 1 by norm_num]
    rcases le_total a 4 with h4 | h4
    · refine (tail_one_le_half ha hD).trans (le_trans ?_ (half_sub_le_Phi_neg (by positivity)))
      have : 1 / 1.56 ≤ 1 / dgNorm a ^ 3 := by gcongr
      norm_num at this ⊢
      linarith
    · refine (statTail_le ha D hn (by norm_num)).trans (le_trans (le_of_eq ?_) (chernoff_one h4))
      norm_num
  · obtain ⟨x, y, h1, h2, h3⟩ := far_window h hD hn hm5
    exact ⟨x, y, h1, h2, h3.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- **Three unit coordinates, small noise.** The pair has a parameter that is strictly smaller than the axis value. -/
private theorem triple_lt {a : ℝ} (h : 2.25 ≤ a) {d : ℕ} {D : Fin d → ℤ} {i j k : Fin d} (hD : IsTriple D i j k) :
    ∃ μ, 0 ≤ μ ∧ μ < dgMuShift a 2 ∧ SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a D) := by
  have ha : 0 < a := by linarith
  have hn : ∑ i, D i ^ 2 = 3 := by
    rw [hD.sum (fun l => D l ^ 2) fun l hl => by simp [hl], hD.sqi, hD.sqj, hD.sqk]; norm_num
  obtain ⟨μ, h0, h1, h2⟩ := triple_window h hD hn
  refine ⟨μ, h0.le, h1, symIndist_of_windows ha h0 D hn fun m => ?_⟩
  rcases le_or_gt 2 m with hm | hm
  · exact h2 m hm
  · obtain ⟨x, y, hx, hy, hxy⟩ := h2 (4 - m) (by omega)
    refine ⟨-y, -x, ?_, ?_, by linarith⟩
    · have e := statTail_symm ha D m
      rw [show 4 - m - 3 = 1 - m by ring, e, Phi_neg] at hy
      rw [neg_neg]; linarith
    · have e := statTail_symm ha D (m - 3)
      rw [show 4 - m = 1 - (m - 3) by ring, e, Phi_neg] at hx
      rw [neg_neg]; linarith

/-! ### The theorems -/

private theorem nonneg_two {a : ℝ} (ha : 0 < a) : 0 ≤ dgMuShift a 2 := by
  have := level_add_lt ha
  have h1 := lt_dgMuStar ha
  have h3 : dgMuStar a = 2 * dgLevel a 0 := by
    have := dgMuShift_odd ha 0
    rw [← dgMuShift_one ha]; simpa using this
  linarith

private theorem natAbs_le_two {d : ℕ} {D : Fin d → ℤ} (hD : ∑ i, D i ^ 2 ≤ 2 ^ 2) (i : Fin d) : (D i).natAbs ≤ 2 := by
  have h := (Finset.single_le_sum (f := fun k => D k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hD
  have h1 : D i ≤ 2 := by nlinarith
  have h2 : -2 ≤ D i := by nlinarith
  omega

/-- A vector of the ball with an entry `± 2` is an axis vector. -/
private theorem eq_axis {d : ℕ} {D : Fin d → ℤ} (hD : ∑ i, D i ^ 2 ≤ 2 ^ 2) {i : Fin d} (hi : (D i).natAbs = 2) :
    D = Pi.single i (D i) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  rw [Pi.single_eq_of_ne hk]
  have h1 : D i ^ 2 + D k ^ 2 ≤ ∑ k, D k ^ 2 := by
    rw [← Finset.sum_pair (f := fun k => D k ^ 2) (Ne.symm hk)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 : D i ^ 2 = 2 ^ 2 := by rw [← Int.natAbs_sq, hi]; norm_num
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))

/-- **At most three unit entries.** Let `D` be an integer vector with `‖D‖₂² ≤ 3`. For each `σ > 0`, in each dimension, the pair
`(X, X + D)` has a Gaussian-DP parameter that is strictly smaller than `μ(2)`, the exact parameter of the axis `2 e i`. -/
theorem exists_lt_dgMuShift_two_of_sq_le_three {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (D : Fin d → ℤ) (hD : ∑ i, D i ^ 2 ≤ 3) :
    ∃ μ, 0 ≤ μ ∧ μ < dgMuShift (1 / σ) 2 ∧ SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D) := by
  obtain ⟨a, haσ⟩ : ∃ a, a = 1 / σ := ⟨_, rfl⟩
  have ha : 0 < a := by rw [haσ]; positivity
  rw [← haσ]
  have hs := ha.trans (lt_dgMuStar ha)
  have comp (c : ℝ) (h1 : (∑ i, (D i : ℝ) ^ 2) ≤ c) (h2 : √c * dgMuStar a < dgMuShift a 2) :
      ∃ μ, 0 ≤ μ ∧ μ < dgMuShift a 2 ∧ SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a D) :=
    ⟨dgMuVec a D, Real.sqrt_nonneg _, ((dgMuVec_le ha D).trans (by gcongr)).trans_lt h2, symIndist_gdp_dgVecShift ha D⟩
  have hDR : (∑ i, (D i : ℝ) ^ 2) ≤ 3 := by exact_mod_cast hD
  rcases le_total a 2.25 with h | h
  · exact comp 3 hDR (sqrt_three_mul_dgMuStar_lt ha h)
  by_cases h2 : ∑ i, D i ^ 2 ≤ 2
  · exact comp 2 (by exact_mod_cast h2) (sqrt_two_mul_lt h)
  -- exactly three entries `± 1`
  have h3 : ∑ i, D i ^ 2 = 3 := by omega
  have hle (i : Fin d) : D i ≠ 0 → D i ^ 2 = 1 := by
    intro h0
    have h4 := (Finset.single_le_sum (f := fun k => D k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hD
    have h5 : 0 < D i ^ 2 := by positivity
    have h6 : D i ≤ 1 := by nlinarith
    have h7 : -1 ≤ D i := by nlinarith
    rcases (by omega : D i = 1 ∨ D i = -1) with h | h <;> rw [h] <;> norm_num
  have hc : (Finset.univ.filter fun i => D i ≠ 0).card = 3 := by
    have e : ∑ i, D i ^ 2 = ∑ i, if D i ≠ 0 then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : D i = 0
      · simp [h0]
      · simp [h0, hle i h0]
    rw [h3, Finset.sum_boole] at e
    exact_mod_cast e.symm
  obtain ⟨i, j, k, hij, hik, hjk, he⟩ := Finset.card_eq_three.1 hc
  have hm (l : Fin d) : D l ≠ 0 ↔ l = i ∨ l = j ∨ l = k := by
    have : l ∈ Finset.univ.filter (fun i => D i ≠ 0) ↔ l ∈ ({i, j, k} : Finset (Fin d)) := by rw [he]
    simpa using this
  refine triple_lt h (i := i) (j := j) (k := k) ⟨hij, hik, hjk, hle i ((hm i).2 (by simp)), hle j ((hm j).2 (by simp)),
    hle k ((hm k).2 (by simp)), fun l h1 h2 h3 => ?_⟩
  by_contra h0
  rcases (hm l).1 h0 with h | h | h
  exacts [h1 h, h2 h, h3 h]

/-- **Strictness.** For each `σ > 0`, in each dimension: a shift `D` with `‖D‖₂ ≤ 2` that is not an axis vector `± 2 e i` and that
does not have four entries `± 1` has a Gaussian-DP parameter that is strictly smaller than `μ(2)`. -/
theorem dgWorst_two_exists_lt {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (D : Fin d → ℤ) (hD : ∑ i, D i ^ 2 ≤ 2 ^ 2)
    (hax : ∀ i, D ≠ Pi.single i 2 ∧ D ≠ Pi.single i (-2))
    (hfour : ¬ ((∀ i, (D i).natAbs ≤ 1) ∧ (Finset.univ.filter fun i => D i ≠ 0).card = 4)) :
    ∃ μ, 0 ≤ μ ∧ μ < dgMuShift (1 / σ) 2 ∧ SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D) := by
  have h1 (i : Fin d) : (D i).natAbs ≤ 1 := by
    have h2 := natAbs_le_two hD i
    by_contra h3
    have h4 : (D i).natAbs = 2 := by omega
    have e := eq_axis hD h4
    rcases (by omega : D i = 2 ∨ D i = -2) with h | h <;> rw [h] at e
    exacts [(hax i).1 e, (hax i).2 e]
  refine exists_lt_dgMuShift_two_of_sq_le_three hσ D ?_
  have e : ∑ i, D i ^ 2 = ((Finset.univ.filter fun i => D i ≠ 0).card : ℤ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := h1 i
    rcases (by omega : D i = 0 ∨ D i = 1 ∨ D i = -1) with h | h | h <;> simp [h]
  have hc : (Finset.univ.filter fun i => D i ≠ 0).card ≠ 4 := fun h => hfour ⟨h1, h⟩
  rw [e] at hD ⊢
  have hD' := hD.trans (show (2 : ℤ) ^ 2 ≤ 4 by norm_num)
  omega

private theorem axis_symIndist {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) {i : Fin d} {z : ℤ} (hz : z.natAbs = 2)
    (e : D = Pi.single i z) : SymIndist (Curve.gdp (dgMuShift a 2)) (dgVec a d) (dgVecShift a D) := by
  rw [e]
  exact (symIndist_gdp_dgVecShift_single_iff ha (nonneg_two ha) i (by omega)).2 (by rw [hz])

/-- **The exact classification in each dimension.** Let `μ ≥ 0` and `d ≥ 1`. The parameter `μ` is valid for all integer shifts `D`
with `‖D‖₂ ≤ 2` if and only if `μ ≥ μ(2)` and `μ` is valid for all shifts with four entries `± 1` (and zeros elsewhere). So only
these two types of shifts can be the worst. For `d ≤ 3` the second type does not exist. -/
theorem dgWorst_two_forall_iff {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (hd : 0 < d) {μ : ℝ} (hμ : 0 ≤ μ) :
    (∀ D : Fin d → ℤ, ∑ i, D i ^ 2 ≤ 2 ^ 2 → SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D)) ↔
      dgMuShift (1 / σ) 2 ≤ μ ∧ ∀ D : Fin d → ℤ, (∀ i, (D i).natAbs ≤ 1) → (Finset.univ.filter fun i => D i ≠ 0).card = 4 →
        SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D) := by
  have ha : 0 < 1 / σ := by positivity
  constructor
  · refine fun h => ⟨?_, fun D h1 h4 => h D ?_⟩
    · have := h (Pi.single ⟨0, hd⟩ 2) (by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp
        · intro l _ hl; simp [hl]
        · simp)
      simpa using (symIndist_gdp_dgVecShift_single_iff ha hμ _ (by norm_num)).1 this
    · have e : ∑ i, D i ^ 2 = ((Finset.univ.filter fun i => D i ≠ 0).card : ℤ) := by
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := h1 i
        rcases (by omega : D i = 0 ∨ D i = 1 ∨ D i = -1) with h | h | h <;> simp [h]
      rw [e, h4]; norm_num
  · rintro ⟨h1, h2⟩ D hD
    by_cases h4 : (∀ i, (D i).natAbs ≤ 1) ∧ (Finset.univ.filter fun i => D i ≠ 0).card = 4
    · exact h2 D h4.1 h4.2
    by_cases hax : ∀ i, D ≠ Pi.single i 2 ∧ D ≠ Pi.single i (-2)
    · obtain ⟨ν, -, h5, h6⟩ := dgWorst_two_exists_lt hσ D hD hax h4
      exact h6.mono (Curve.gdp_mono (h5.le.trans h1))
    · push Not at hax
      obtain ⟨i, hi⟩ := hax
      refine SymIndist.mono ?_ (Curve.gdp_mono h1)
      by_cases h5 : D = Pi.single i 2
      · exact axis_symIndist ha D (by norm_num) h5
      · exact axis_symIndist ha D (by norm_num) (hi h5)

/-- **Dimensions one, two and three.** For each `σ > 0`, `μ(2) = dgMuShift (1 / σ) 2` is the smallest GDP parameter that is valid for
all integer shifts `D` with `‖D‖₂ ≤ 2`. The axis shift `2 e i` attains it. -/
theorem dgWorst_isLeast_two_of_dim_le_three {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3) :
    IsLeast {μ : ℝ | 0 ≤ μ ∧ ∀ D : Fin d → ℤ, ∑ i, (D i) ^ 2 ≤ 2 ^ 2 →
      SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D)} (dgMuShift (1 / σ) 2) := by
  have ha : 0 < 1 / σ := by positivity
  refine ⟨⟨nonneg_two ha, (dgWorst_two_forall_iff hσ hd (nonneg_two ha)).2 ⟨le_rfl, fun D _ h4 => ?_⟩⟩,
    fun μ hμ => ((dgWorst_two_forall_iff hσ hd hμ.1).1 hμ.2).1⟩
  have := (Finset.univ.filter fun i => D i ≠ 0).card_le_univ
  rw [h4, Fintype.card_fin] at this
  omega

/-- **Dimensions one, two and three: the axis vectors are the only worst shifts.** -/
theorem dgWorst_two_exists_lt_of_dim_le_three {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (hd3 : d ≤ 3) (D : Fin d → ℤ)
    (hD : ∑ i, D i ^ 2 ≤ 2 ^ 2) (hax : ∀ i, D ≠ Pi.single i 2 ∧ D ≠ Pi.single i (-2)) :
    ∃ μ, 0 ≤ μ ∧ μ < dgMuShift (1 / σ) 2 ∧ SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D) := by
  refine dgWorst_two_exists_lt hσ D hD hax fun h => ?_
  have := (Finset.univ.filter fun i => D i ≠ 0).card_le_univ
  rw [h.2, Fintype.card_fin] at this
  omega

/-! ### Dimension four and above -/

/-- A signed permutation of the coordinates. -/
private theorem symIndist_signed_perm {a : ℝ} (ha : 0 < a) {d : ℕ} (e : Equiv.Perm (Fin d)) (s : Fin d → ℤ) (hs : ∀ i, s i ^ 2 = 1)
    {D D' : Fin d → ℤ} (h : ∀ i, D' i = s i * D (e i)) {c : Curve} (hD : SymIndist c (dgVec a d) (dgVecShift a D)) :
    SymIndist c (dgVec a d) (dgVecShift a D') := by
  set f : (Fin d → ℤ) → Fin d → ℤ := fun x i => s i * x (e i) with hf
  have hs' (i : Fin d) : s i * s i = 1 := by rw [← sq, hs]
  have hP : (dgVec a d).map f = dgVec a d := by
    have := isProbabilityMeasure_dgMeasure ha
    refine Measure.ext_of_singleton fun y => ?_
    have e1 : f ⁻¹' {y} = {fun i => s (e.symm i) * y (e.symm i)} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, hf]
      constructor
      · rintro rfl
        funext i
        simp only [Equiv.apply_symm_apply]
        rw [← mul_assoc, hs', one_mul]
      · rintro rfl
        funext i
        simp only [Equiv.symm_apply_apply]
        rw [← mul_assoc, hs', one_mul]
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete), e1, dgVec, Measure.pi_singleton,
      Measure.pi_singleton, Equiv.prod_comp e.symm fun i => dgMeasure a {s i * y i}]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [dgMeasure_singleton ha, dgMeasure_singleton ha]
    rcases unit_cases (hs i) with h0 | h0 <;> simp [h0, dgMass_neg]
  have hQ : (dgVecShift a D).map f = dgVecShift a D' := by
    rw [dgVecShift, Measure.map_map (measurable_of_countable _) (measurable_of_countable _), dgVecShift]
    nth_rewrite 2 [← hP]
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    funext x i
    simp only [Function.comp_apply, hf, Pi.add_apply, h]
    ring
  have h1 := hD.map (f := f) (measurable_of_countable _)
  rwa [hP, hQ] at h1

/-- The vector `(1, 1, 1, 1, 0, …, 0)`. -/
def dgFourOnes (d : ℕ) : Fin d → ℤ := fun i => if (i : ℕ) < 4 then 1 else 0

/-- For a shift `u` in the ball (`‖u‖₂ ≤ 2`): `u` is a **worst shift** for the sensitivity `2`, that is, each Gaussian-DP parameter
`μ ≥ 0` that is valid for `u` is valid for each integer shift `D` with `‖D‖₂ ≤ 2`. The definition does not contain the condition
`‖u‖₂ ≤ 2`, and a longer shift can also satisfy it. The two candidates in `dgWorst_two_axis_or_four` and the axis in
`isWorstShiftTwo_axis_of_dim_le_three` have the norm `2`, so they are in the ball. -/
def IsWorstShiftTwo (σ : ℝ) {d : ℕ} (u : Fin d → ℤ) : Prop :=
  ∀ μ : ℝ, 0 ≤ μ → SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) u) →
    ∀ D : Fin d → ℤ, ∑ i, D i ^ 2 ≤ 2 ^ 2 → SymIndist (Curve.gdp μ) (dgVec (1 / σ) d) (dgVecShift (1 / σ) D)

/-- All shifts with four entries `± 1` have the same parameters as `(1, 1, 1, 1, 0, …, 0)`. -/
private theorem symIndist_four {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 4 ≤ d) {D : Fin d → ℤ} (h1 : ∀ i, (D i).natAbs ≤ 1)
    (h4 : (Finset.univ.filter fun i => D i ≠ 0).card = 4) {c : Curve}
    (h : SymIndist c (dgVec a d) (dgVecShift a (dgFourOnes d))) : SymIndist c (dgVec a d) (dgVecShift a D) := by
  classical
  have hc : (Finset.univ.filter fun i : Fin d => (i : ℕ) < 4).card = 4 := by
    rw [Fin.card_filter_val_lt, min_eq_right hd]
  have e1 : Fintype.card {i : Fin d // D i ≠ 0} = Fintype.card {i : Fin d // (i : ℕ) < 4} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, h4, hc]
  let e0 : {i : Fin d // D i ≠ 0} ≃ {i : Fin d // (i : ℕ) < 4} := Fintype.equivOfCardEq e1
  let e : Equiv.Perm (Fin d) := e0.extendSubtype
  have he (i : Fin d) : ((e i : Fin d) : ℕ) < 4 ↔ D i ≠ 0 := by
    constructor
    · intro h2 h3
      exact e0.extendSubtype_not_mem i (by simpa using h3) h2
    · exact fun h2 => e0.extendSubtype_mem i h2
  refine symIndist_signed_perm ha e (fun i => if D i = 0 then 1 else D i) (fun i => ?_) (D := dgFourOnes d) (fun i => ?_) h
  · have := h1 i
    rcases (by omega : D i = 0 ∨ D i = 1 ∨ D i = -1) with h | h | h <;> simp [h]
  · by_cases h0 : D i = 0
    · have : ¬ ((e i : Fin d) : ℕ) < 4 := fun h2 => (he i).1 h2 h0
      simp [dgFourOnes, h0, this]
    · simp [dgFourOnes, h0, (he i).2 h0]

/-- **Dimension four and above.** For each `σ > 0`, the axis `(2, 0, …, 0)` or the vector `(1, 1, 1, 1, 0, …, 0)` is a worst shift.
Both can hold. The theorem does not say which one holds; by numbers this depends on `σ`. -/
theorem dgWorst_two_axis_or_four {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (hd : 4 ≤ d) :
    IsWorstShiftTwo σ (Pi.single (⟨0, by omega⟩ : Fin d) 2) ∨ IsWorstShiftTwo σ (dgFourOnes d) := by
  have ha : 0 < 1 / σ := by positivity
  have hd0 : 0 < d := by omega
  by_cases h : ∃ ν, 0 ≤ ν ∧ ν < dgMuShift (1 / σ) 2 ∧
      SymIndist (Curve.gdp ν) (dgVec (1 / σ) d) (dgVecShift (1 / σ) (dgFourOnes d))
  · obtain ⟨ν, -, h1, h2⟩ := h
    refine Or.inl fun μ hμ hu => ?_
    have h3 : dgMuShift (1 / σ) 2 ≤ μ := by
      simpa using (symIndist_gdp_dgVecShift_single_iff ha hμ _ (by norm_num)).1 hu
    exact (dgWorst_two_forall_iff hσ hd0 hμ).2 ⟨h3, fun D h5 h6 =>
      (symIndist_four ha hd h5 h6 h2).mono (Curve.gdp_mono (h1.le.trans h3))⟩
  · push Not at h
    refine Or.inr fun μ hμ hu => (dgWorst_two_forall_iff hσ hd0 hμ).2 ⟨?_, fun D h5 h6 => symIndist_four ha hd h5 h6 hu⟩
    by_contra! h1
    exact h μ hμ h1 hu

/-- Dimensions one, two and three in the same words: the axis `2 e i` is a worst shift for each `σ > 0`. -/
theorem isWorstShiftTwo_axis_of_dim_le_three {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (hd3 : d ≤ 3) (i : Fin d) :
    IsWorstShiftTwo σ (Pi.single i 2) := by
  have ha : 0 < 1 / σ := by positivity
  intro μ hμ hu D hD
  have h3 : dgMuShift (1 / σ) 2 ≤ μ := by
    simpa using (symIndist_gdp_dgVecShift_single_iff ha hμ _ (by norm_num)).1 hu
  exact ((dgWorst_isLeast_two_of_dim_le_three hσ i.pos hd3).1.2 D hD).mono (Curve.gdp_mono h3)

end DPLean
