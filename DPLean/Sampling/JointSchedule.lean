import DPLean.Sampling.ConvexOrder

/-!
# The joint choice of the sampling rate and the noise in a schedule

The setting. DP-SGD runs for `T` steps with Poisson sampling and Gaussian noise. Step `t` has the sampling rate `q_t` in `(0, 1]` and
the noise multiplier `σ_t > 0`. The number of steps, the sum of the rates `∑ q_t = E`, and the Rényi order `α > 1` are fixed. The sum
of the one-step removal log-moments is at most `(α - 1) B` (an accountant constraint; this file does not connect it to a Rényi
guarantee of the whole mechanism). The aim is a small `∑ σ_t² / q_t²`. With a fixed size of the dataset and a fixed clipping bound, and
with a division by the expected batch size in each step, this number is proportional to the sum of the variances of the Gaussian noise
in one coordinate of the averaged gradients. All steps have the same weight in it.

The results.

* `constant_schedule_optimal`: for each real order `α > 1`, the constant schedule `q_t = E / T`, `σ_t = σ₀` is feasible for a suitable
  `σ₀`, uses the full budget, and is the only minimiser.
* `constant_schedule_le`: the same comparison for a given constant schedule, with the case of equality.
* `constant_schedule_logMoment_le`: the privacy form. With a fixed `∑ q_t` and a fixed `∑ σ_t² / q_t²`, the constant schedule has the
  smallest total log-moment.
* `strictConvexOn_logMoment`: the log-moment of one step is strictly convex in the pair `(q, σ² / q²)`.
* `exists_logMoment_tangent`: the plane that touches the log-moment from below. It has the slopes `k` and `-l` with `l > 0`. For the
  minimisation of the variance under the two constraints, the multipliers are `1 / l` (budget) and `-k / l` (sum of the rates).
* `exists_noise_eq`: each positive log-moment is reached by some noise multiplier.
* `stepMoment_two`, `constant_schedule_le_two`: the closed form at order two, and the comparison without an integral.

The proof. Hölder's inequality bounds the log-moment from below by a formula with one fixed test function, with equality at the
constant schedule. The Gaussian mean of the shifted test function is log-convex in the shift. So one supporting line reduces the claim to
a function of two real variables with an explicit second derivative on each segment.

Limits. The order `α` is fixed; there is no statement for a budget in `(ε, δ)` form. The moment is the one of the removal direction. The
result compares schedules by `∑ σ_t² / q_t²`, and not by the accuracy of training. It does not cover steps with different weights, a
clipping bound or a learning rate that changes, or the sampling variance of the gradients. If the sum of the squared signal-to-noise
ratios `∑ q_t² / σ_t²` is fixed instead, a numerical example at order two (not in this file) shows that a schedule that is not
constant can have a smaller total divergence. The number of steps is not free.

Earlier work. For a fixed sampling rate, the optimality of constant noise follows easily from known results. The joint choice of rate and noise is
the subject of this file.
-/

open MeasureTheory ProbabilityTheory

namespace DPLean

/-! ### The calculus lemma on one segment -/

/-- The polynomial inequality behind the convexity. It is the weighted Cauchy-Schwarz step. -/
private lemma sched_poly {q g B x y : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hg : 1 < g) (hB : g - 1 ≤ g * B)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    (q * (x * (g - 1) - g * B * (x + y))) ^ 2 <
      (1 - q + q * g) * (q * g * (B ^ 2 * (x + y) ^ 2 + 3 * B * y ^ 2)) := by
  obtain ⟨E, rfl⟩ : ∃ E, g = 1 + E := ⟨g - 1, by ring⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (1 + E) * B := ⟨_, rfl⟩
  have hE : 0 < E := by linarith
  rw [← hm] at hB
  have hEm : E ≤ m := by linarith
  have hm0 : 0 < m := hE.trans_le hEm
  have hB0 : 0 < B := by
    by_contra h
    have : (1 + E) * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h)
    linarith
  have h1 : q * (1 + E) ≤ 1 - q + q * (1 + E) := by linarith
  have h2 : q * (1 + E) * (q * (1 + E) * (B ^ 2 * (x + y) ^ 2 + 3 * B * y ^ 2)) ≤
      (1 - q + q * (1 + E)) * (q * (1 + E) * (B ^ 2 * (x + y) ^ 2 + 3 * B * y ^ 2)) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  refine lt_of_lt_of_le ?_ h2
  have e : q * (1 + E) * (q * (1 + E) * (B ^ 2 * (x + y) ^ 2 + 3 * B * y ^ 2)) =
      q ^ 2 * (m ^ 2 * (x + y) ^ 2 + 3 * (m * (1 + E)) * y ^ 2) := by rw [hm]; ring
  have e' : q * (x * (1 + E - 1) - (1 + E) * B * (x + y)) = q * (x * E - m * (x + y)) := by rw [hm]; ring
  rw [e, e', mul_pow]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have key : m ^ 2 * (x + y) ^ 2 + 3 * (m * (1 + E)) * y ^ 2 - (x * E - m * (x + y)) ^ 2 =
      E * (m - E) * x ^ 2 + m * E * (x + y) ^ 2 + m * (3 + 2 * E) * y ^ 2 := by ring
  have hpos : 0 < m * E * (x + y) ^ 2 + m * (3 + 2 * E) * y ^ 2 := by
    rcases eq_or_ne y 0 with rfl | hy
    · have hx : x ≠ 0 := by simpa using hxy
      have : 0 < m * E * (x + 0) ^ 2 := by rw [add_zero]; positivity
      linarith
    · have : 0 < m * (3 + 2 * E) * y ^ 2 := by positivity
      have : 0 ≤ m * E * (x + y) ^ 2 := by positivity
      linarith
  have : 0 ≤ E * (m - E) * x ^ 2 := mul_nonneg (mul_nonneg hE.le (by linarith)) (sq_nonneg _)
  linarith

/-- The signal `1 / (q √v)`. -/
private noncomputable def sig (q v : ℝ) : ℝ := 1 / (q * √v)

private lemma sig_pos {q v : ℝ} (hq : 0 < q) (hv : 0 < v) : 0 < sig q v := by
  unfold sig; have := Real.sqrt_pos.2 hv; positivity

private lemma hasDerivAt_sig {q₀ v₀ d e σ : ℝ} (hq : 0 < q₀ + σ * d) (hv : 0 < v₀ + σ * e) :
    HasDerivAt (fun σ => sig (q₀ + σ * d) (v₀ + σ * e))
      (-(sig (q₀ + σ * d) (v₀ + σ * e) * (d / (q₀ + σ * d) + e / (2 * (v₀ + σ * e))))) σ := by
  have h1 : HasDerivAt (fun σ => q₀ + σ * d) d σ := by
    simpa using ((hasDerivAt_id σ).mul_const d).const_add q₀
  have h2 : HasDerivAt (fun σ => v₀ + σ * e) e σ := by
    simpa using ((hasDerivAt_id σ).mul_const e).const_add v₀
  have hs := Real.sqrt_pos.2 hv
  have h3 := (h1.mul (h2.sqrt hv.ne')).inv (mul_pos hq hs).ne'
  have hsq := Real.sq_sqrt hv.le
  simp only [sig, one_div]
  refine h3.congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize hS : √(v₀ + σ * e) = S at *
  rw [← hsq]
  clear h1 h3
  generalize q₀ + σ * d = q at *
  field_simp

/-- The number `1 - q + q exp (b t - c)` at the signal `t = 1 / (q √v)`. -/
private noncomputable def segA (b c q v : ℝ) : ℝ := 1 - q + q * Real.exp (b * sig q v - c)

private lemma segA_pos {b c q v : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : 0 < segA b c q v := by
  have := mul_pos hq (Real.exp_pos (b * sig q v - c)); unfold segA; linarith

/-- The derivative of `segA` along a segment with the direction `(d, e)`. -/
private noncomputable def segN (b c d e q v : ℝ) : ℝ :=
  q * (d / q * (Real.exp (b * sig q v - c) - 1) -
    Real.exp (b * sig q v - c) * (b * sig q v) * (d / q + e / (2 * v)))

private lemma hasDerivAt_segA {b c q₀ v₀ d e σ : ℝ} (hq : 0 < q₀ + σ * d) (hv : 0 < v₀ + σ * e) :
    HasDerivAt (fun σ => segA b c (q₀ + σ * d) (v₀ + σ * e)) (segN b c d e (q₀ + σ * d) (v₀ + σ * e)) σ := by
  have h1 : HasDerivAt (fun σ => q₀ + σ * d) d σ := by
    simpa using ((hasDerivAt_id σ).mul_const d).const_add q₀
  have hg := (((hasDerivAt_sig hq hv).const_mul b).sub_const c).exp
  refine ((h1.const_sub 1).add (h1.mul hg)).congr_deriv ?_
  unfold segN
  clear h1 hg
  generalize q₀ + σ * d = q at *
  field_simp
  ring

private lemma hasDerivAt_segN {b c q₀ v₀ d e σ : ℝ} (hq : 0 < q₀ + σ * d) (hv : 0 < v₀ + σ * e) :
    HasDerivAt (fun σ => segN b c d e (q₀ + σ * d) (v₀ + σ * e))
      ((q₀ + σ * d) * Real.exp (b * sig (q₀ + σ * d) (v₀ + σ * e) - c) *
        ((b * sig (q₀ + σ * d) (v₀ + σ * e)) ^ 2 * (d / (q₀ + σ * d) + e / (2 * (v₀ + σ * e))) ^ 2 +
          3 * (b * sig (q₀ + σ * d) (v₀ + σ * e)) * (e / (2 * (v₀ + σ * e))) ^ 2)) σ := by
  have h1 : HasDerivAt (fun σ => q₀ + σ * d) d σ := by
    simpa using ((hasDerivAt_id σ).mul_const d).const_add q₀
  have h2 : HasDerivAt (fun σ => v₀ + σ * e) e σ := by
    simpa using ((hasDerivAt_id σ).mul_const e).const_add v₀
  have hT := (hasDerivAt_sig hq hv).const_mul b
  have hg := (hT.sub_const c).exp
  have hx := (hasDerivAt_const σ d).div h1 hq.ne'
  have hy := (hasDerivAt_const σ e).div (h2.const_mul 2) (by positivity)
  refine (h1.mul ((hx.mul (hg.sub_const 1)).sub ((hg.mul hT).mul (hx.add hy)))).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  generalize sig (q₀ + σ * d) (v₀ + σ * e) = t
  generalize Real.exp (b * t - c) = g
  generalize q₀ + σ * d = q at *
  generalize v₀ + σ * e = v at *
  field_simp
  ring

/-- The tangent inequality on a segment `[0, τ]` on which `b t > c` holds inside. -/
private lemma seg_tangent {b c q₀ v₀ d e τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hq : ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 < q₀ + σ * d ∧ q₀ + σ * d ≤ 1)
    (hv : ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 < v₀ + σ * e) (hde : d ≠ 0 ∨ e ≠ 0)
    (hpos : ∀ σ ∈ Set.Ico 0 τ, c < b * sig (q₀ + σ * d) (v₀ + σ * e)) :
    Real.log (segA b c q₀ v₀) + segN b c d e q₀ v₀ / segA b c q₀ v₀ * τ <
      Real.log (segA b c (q₀ + τ * d) (v₀ + τ * e)) := by
  set A := fun σ => segA b c (q₀ + σ * d) (v₀ + σ * e) with hA
  set N := fun σ => segN b c d e (q₀ + σ * d) (v₀ + σ * e) with hN
  have hsub : ∀ σ ∈ Set.Icc 0 τ, σ ∈ Set.Icc (0 : ℝ) 1 := fun σ h => ⟨h.1, h.2.trans hτ1⟩
  have hAp : ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 < A σ := fun σ h => segA_pos (hq σ h).1 (hq σ h).2
  have dA : ∀ σ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt A (N σ) σ := fun σ h => hasDerivAt_segA (hq σ h).1 (hv σ h)
  have dN := fun σ (h : σ ∈ Set.Icc (0 : ℝ) 1) => hasDerivAt_segN (b := b) (c := c) (hq σ h).1 (hv σ h)
  have dL : ∀ σ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun σ => Real.log (A σ)) (N σ / A σ) σ :=
    fun σ h => (dA σ h).log (hAp σ h).ne'
  have dR := fun σ (h : σ ∈ Set.Icc (0 : ℝ) 1) => (dN σ h).div (dA σ h) (hAp σ h).ne'
  have hmono : StrictMonoOn (fun σ => N σ / A σ) (Set.Icc 0 τ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 τ)
      (fun σ h => (dR σ (hsub σ h)).continuousAt.continuousWithinAt) fun σ h => ?_
    rw [interior_Icc] at h
    have h' := hsub σ (Set.Ioo_subset_Icc_self h)
    have := (dR σ h').deriv
    simp only [Pi.div_def] at this
    rw [this]
    refine div_pos ?_ (pow_pos (hAp σ h') 2)
    have hp := hpos σ ⟨h.1.le, h.2⟩
    obtain ⟨hq0, hq1⟩ := hq σ h'
    have hv0 := hv σ h'
    have hg : 1 < Real.exp (b * sig (q₀ + σ * d) (v₀ + σ * e) - c) := Real.one_lt_exp_iff.2 (by linarith)
    have hB : Real.exp (b * sig (q₀ + σ * d) (v₀ + σ * e) - c) - 1 ≤
        Real.exp (b * sig (q₀ + σ * d) (v₀ + σ * e) - c) * (b * sig (q₀ + σ * d) (v₀ + σ * e)) := by
      have h3 := Real.add_one_le_exp (-(b * sig (q₀ + σ * d) (v₀ + σ * e) - c))
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (b * sig (q₀ + σ * d) (v₀ + σ * e) - c)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
      nlinarith
    have := sched_poly (x := d / (q₀ + σ * d)) (y := e / (2 * (v₀ + σ * e))) hq0 hq1 hg hB
      (hde.imp (fun h => div_ne_zero h hq0.ne') fun h => div_ne_zero h (by positivity))
    simp only [hA, hN]
    unfold segN segA at *
    linarith
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun σ => Real.log (A σ)) (fun σ => N σ / A σ) hτ
    (fun σ h => (dL σ (hsub σ h)).continuousAt.continuousWithinAt)
    fun σ h => dL σ (hsub σ (Set.Ioo_subset_Icc_self h))
  have h := hmono (Set.left_mem_Icc.2 hτ.le) (Set.Ioo_subset_Icc_self hξ) hξ.1
  dsimp only at h
  rw [e, sub_zero, lt_div_iff₀ hτ] at h
  simp only [hA, hN, zero_mul, add_zero] at h
  linarith

/-- **The tangent plane.** `G` is positive for a positive signal and lies above the line `b t - c`, with equality at the signal of
`(q₀, v₀)`. Then `log (1 - q + q exp (G t))`, as a function of `(q, v)`, lies strictly above a plane that touches it at `(q₀, v₀)`. -/
private lemma tangent_of_line {G : ℝ → ℝ} {b c q₀ v₀ : ℝ} (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hv₀ : 0 < v₀)
    (hG : ∀ t, 0 < t → 0 < G t) (hc : 0 ≤ c) (hline : ∀ t, b * t - c ≤ G t)
    (h0 : G (sig q₀ v₀) = b * sig q₀ v₀ - c) :
    ∃ k l : ℝ, 0 < l ∧ ∀ q v : ℝ, 0 < q → q ≤ 1 → 0 < v → (q ≠ q₀ ∨ v ≠ v₀) →
      Real.log (1 - q₀ + q₀ * Real.exp (G (sig q₀ v₀))) + (k * (q - q₀) - l * (v - v₀)) <
        Real.log (1 - q + q * Real.exp (G (sig q v))) := by
  have ht₀ := sig_pos hq₀ hv₀
  have hb : 0 < b * sig q₀ v₀ := by have := hG _ ht₀; linarith
  have hA₀ : 0 < segA b c q₀ v₀ := segA_pos hq₀ hq₀1
  have eA : 1 - q₀ + q₀ * Real.exp (G (sig q₀ v₀)) = segA b c q₀ v₀ := by rw [h0, segA]
  refine ⟨(Real.exp (b * sig q₀ v₀ - c) - 1 - Real.exp (b * sig q₀ v₀ - c) * (b * sig q₀ v₀)) / segA b c q₀ v₀,
    q₀ * (Real.exp (b * sig q₀ v₀ - c) * (b * sig q₀ v₀)) / (2 * v₀) / segA b c q₀ v₀, by positivity,
    fun q v hq hq1 hv hne => ?_⟩
  rw [eA]
  set d := q - q₀ with hd
  set e := v - v₀ with he
  have hlin : (Real.exp (b * sig q₀ v₀ - c) - 1 - Real.exp (b * sig q₀ v₀ - c) * (b * sig q₀ v₀)) / segA b c q₀ v₀ * d -
      q₀ * (Real.exp (b * sig q₀ v₀ - c) * (b * sig q₀ v₀)) / (2 * v₀) / segA b c q₀ v₀ * e =
      segN b c d e q₀ v₀ / segA b c q₀ v₀ := by
    unfold segN; field_simp; ring
  rw [hlin]
  have hde : d ≠ 0 ∨ e ≠ 0 := hne.imp sub_ne_zero.2 sub_ne_zero.2
  have hQ : ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 < q₀ + σ * d ∧ q₀ + σ * d ≤ 1 := by
    rintro σ ⟨h1, h2⟩
    have e1 : q₀ + σ * d = (1 - σ) * q₀ + σ * q := by rw [hd]; ring
    rw [e1]
    constructor
    · rcases h1.eq_or_lt with rfl | h
      · simpa using hq₀
      · have := mul_pos h hq; have := mul_nonneg (sub_nonneg.2 h2) hq₀.le; linarith
    · nlinarith
  have hV : ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 < v₀ + σ * e := by
    rintro σ ⟨h1, h2⟩
    have e1 : v₀ + σ * e = (1 - σ) * v₀ + σ * v := by rw [he]; ring
    rw [e1]
    rcases h1.eq_or_lt with rfl | h
    · simpa using hv₀
    · have := mul_pos h hv; have := mul_nonneg (sub_nonneg.2 h2) hv₀.le; linarith
  have eq1 : q₀ + 1 * d = q := by rw [hd]; ring
  have ev1 : v₀ + 1 * e = v := by rw [he]; ring
  by_cases hall : ∀ σ ∈ Set.Icc (0 : ℝ) 1, c < b * sig (q₀ + σ * d) (v₀ + σ * e)
  · have h := seg_tangent hc one_pos le_rfl hQ hV hde fun σ h => hall σ (Set.Ico_subset_Icc_self h)
    rw [eq1, ev1, mul_one] at h
    refine h.trans_le (Real.log_le_log (segA_pos hq hq1) ?_)
    unfold segA
    have := hline (sig q v)
    gcongr
  · -- the first point at which the line is not positive
    push Not at hall
    set S := {σ ∈ Set.Icc (0 : ℝ) 1 | b * sig (q₀ + σ * d) (v₀ + σ * e) ≤ c} with hS
    have hcont : ContinuousOn (fun σ => b * sig (q₀ + σ * d) (v₀ + σ * e)) (Set.Icc 0 1) := fun σ h =>
      ((hasDerivAt_sig (hQ σ h).1 (hV σ h)).const_mul b).continuousAt.continuousWithinAt
    have hScl : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSne : S.Nonempty := by obtain ⟨σ, h1, h2⟩ := hall; exact ⟨σ, h1, h2⟩
    have hSb : BddBelow S := ⟨0, fun σ h => h.1.1⟩
    have hmem := hScl.csInf_mem hSne hSb
    set τ := sInf S with hτ
    have hlt : ∀ σ ∈ Set.Ico 0 τ, c < b * sig (q₀ + σ * d) (v₀ + σ * e) := fun σ h => by
      by_contra hcon
      exact absurd (csInf_le hSb (⟨⟨h.1, h.2.le.trans hmem.1.2⟩, not_lt.1 hcon⟩ : σ ∈ S)) (not_le.2 h.2)
    have hτ0 : 0 < τ := by
      rcases hmem.1.1.eq_or_lt with h | h
      · have h2 := hmem.2
        rw [← h] at h2
        simp only [zero_mul, add_zero] at h2
        have := hG _ ht₀; linarith
      · exact h
    have h := seg_tangent hc hτ0 hmem.1.2 hQ hV hde hlt
    have hle : Real.log (segA b c (q₀ + τ * d) (v₀ + τ * e)) ≤ 0 := by
      refine Real.log_nonpos (segA_pos (hQ τ hmem.1).1 (hQ τ hmem.1).2).le ?_
      have : Real.exp (b * sig (q₀ + τ * d) (v₀ + τ * e) - c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hmem.2])
      unfold segA
      nlinarith [(hQ τ hmem.1).1]
    have hpos : ∀ q' t : ℝ, 0 < q' → 0 < t → 0 < Real.log (1 - q' + q' * Real.exp (G t)) := fun q' t h1 h2 => by
      have := Real.one_lt_exp_iff.2 (hG t h2)
      exact Real.log_pos (by nlinarith)
    have p0 := hpos q₀ _ hq₀ ht₀
    rw [eA] at p0
    have p1 := hpos q _ hq (sig_pos hq hv)
    have hτ1 := hmem.1.2
    refine lt_trans ?_ p1
    have hneg : segN b c d e q₀ v₀ / segA b c q₀ v₀ < 0 := by
      by_contra hcon
      have := mul_nonneg (not_lt.1 hcon) hτ0.le
      linarith
    nlinarith

/-! ### Gaussian integrals -/

/-- The likelihood ratio of one Poisson step. -/
private noncomputable def lrat (q a z : ℝ) : ℝ := 1 - q + q * stepRatio a z

private lemma lrat_pos {q : ℝ} (a z : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) : 0 < lrat q a z := by
  have := mul_pos hq (Real.exp_pos (a * z - a ^ 2 / 2)); unfold lrat stepRatio; linarith

private lemma lrat_continuous (q a : ℝ) : Continuous (lrat q a) := by unfold lrat stepRatio; fun_prop

private lemma integrable_exp_lin (a k : ℝ) : Integrable (fun z => Real.exp (a * z + k)) (gaussianReal 0 1) := by
  simp only [Real.exp_add]; exact (integrable_exp_mul_gaussianReal a).mul_const _

private lemma lrat_rpow_le {q s : ℝ} (a z : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 ≤ s) :
    lrat q a z ^ s ≤ 1 + Real.exp (s * a * z - s * a ^ 2 / 2) := by
  have hv : 0 < stepRatio a z := Real.exp_pos _
  have e : stepRatio a z ^ s = Real.exp (s * a * z - s * a ^ 2 / 2) := by
    rw [stepRatio, ← Real.exp_mul]; congr 1; ring
  rw [← e]
  have h0 := (Real.rpow_pos_of_pos hv s).le
  have hp := lrat_pos a z hq hq1
  rcases le_total 1 (stepRatio a z) with h | h
  · have : lrat q a z ^ s ≤ stepRatio a z ^ s :=
      Real.rpow_le_rpow hp.le (by unfold lrat; nlinarith) hs
    linarith
  · have : lrat q a z ^ s ≤ 1 := Real.rpow_le_one hp.le (by unfold lrat; nlinarith) hs
    linarith

private lemma integrable_lrat_rpow {q s : ℝ} (a u : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 ≤ s) :
    Integrable (fun z => lrat q a (z + u) ^ s) (gaussianReal 0 1) := by
  refine Integrable.mono' ((integrable_const 1).add (integrable_exp_lin (s * a) (s * a * u - s * a ^ 2 / 2)))
    (((lrat_continuous q a).comp (continuous_add_const u)).rpow_const
      fun _ => Or.inr hs).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (lrat_pos a _ hq hq1).le _)]
  refine (lrat_rpow_le a (z + u) hq hq1 hs).trans_eq ?_
  simp only [Pi.add_apply]; congr 2; ring

private lemma integral_pos_of_pos {f : ℝ → ℝ} (hf : ∀ z, 0 < f z) (hi : Integrable f (gaussianReal 0 1)) :
    0 < ∫ z, f z ∂(gaussianReal 0 1) := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (hf z).le) hi]
  have : Function.support f = Set.univ := Set.eq_univ_of_forall fun z => (hf z).ne'
  rw [this]; simp

/-- The Gaussian shift: the density `stepRatio u` moves the standard Gaussian by `u`. -/
private lemma integral_stepRatio_mul (F : ℝ → ℝ) (u : ℝ) :
    ∫ z, stepRatio u z * F z ∂(gaussianReal 0 1) = ∫ z, F (z + u) ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_add_right_eq_self (μ := volume) (fun x => gaussianPDFReal 0 1 x • (stepRatio u x * F x)) u]
  congr 1 with z
  have : gaussianPDFReal 0 1 (z + u) * stepRatio u (z + u) = gaussianPDFReal 0 1 z := by
    simp only [gaussianPDFReal, stepRatio]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  simp only [smul_eq_mul]
  rw [← this]; ring

/-- Hölder's inequality for two positive functions, with the weights `θ` and `1 - θ`. -/
private lemma holder_two {f g h : ℝ → ℝ} {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (hs : θ + θ' = 1)
    (hf : ∀ z, 0 < f z) (hg : ∀ z, 0 < g z) (hfi : Integrable f (gaussianReal 0 1))
    (hgi : Integrable g (gaussianReal 0 1)) (hh : ∀ z, 0 ≤ h z) (hle : ∀ z, h z ≤ f z ^ θ * g z ^ θ') :
    ∫ z, h z ∂(gaussianReal 0 1) ≤
      (∫ z, f z ∂(gaussianReal 0 1)) ^ θ * (∫ z, g z ∂(gaussianReal 0 1)) ^ θ' := by
  set I := ∫ z, f z ∂(gaussianReal 0 1) with hI
  set J := ∫ z, g z ∂(gaussianReal 0 1) with hJ
  have hI0 : 0 < I := integral_pos_of_pos hf hfi
  have hJ0 : 0 < J := integral_pos_of_pos hg hgi
  have hK : 0 < I ^ θ * J ^ θ' := mul_pos (Real.rpow_pos_of_pos hI0 _) (Real.rpow_pos_of_pos hJ0 _)
  have hpt : ∀ z, h z ≤ I ^ θ * J ^ θ' * (θ * (f z / I) + θ' * (g z / J)) := fun z => by
    have h1 := Real.geom_mean_le_arith_mean2_weighted hθ hθ' (div_pos (hf z) hI0).le (div_pos (hg z) hJ0).le hs
    rw [Real.div_rpow (hf z).le hI0.le, Real.div_rpow (hg z).le hJ0.le, div_mul_div_comm, div_le_iff₀ hK] at h1
    linarith [hle z]
  have hint : Integrable (fun z => I ^ θ * J ^ θ' * (θ * (f z / I) + θ' * (g z / J))) (gaussianReal 0 1) :=
    (((hfi.div_const I).const_mul θ).add ((hgi.div_const J).const_mul θ')).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ hh) hint (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_const_mul, integral_add ((hfi.div_const I).const_mul θ) ((hgi.div_const J).const_mul θ'),
    integral_const_mul, integral_const_mul, integral_div, integral_div, ← hI, ← hJ, div_self hI0.ne', div_self hJ0.ne',
    mul_one, mul_one, hs, mul_one]

/-- `lrat q a` is log-convex in the point `z`. -/
private lemma lrat_logConvex {q a : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (hs : θ + θ' = 1) (x y : ℝ) : lrat q a (θ * x + θ' * y) ≤ lrat q a x ^ θ * lrat q a y ^ θ' := by
  have hX := lrat_pos a x hq hq1
  have hY := lrat_pos a y hq hq1
  set X := lrat q a x with hXd
  set Y := lrat q a y with hYd
  have hK : 0 < X ^ θ * Y ^ θ' := mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hY _)
  have ex := Real.exp_pos (a * x - a ^ 2 / 2)
  have ey := Real.exp_pos (a * y - a ^ 2 / 2)
  have h1 := Real.geom_mean_le_arith_mean2_weighted hθ hθ' (div_pos one_pos hX).le (div_pos one_pos hY).le hs
  have h2 := Real.geom_mean_le_arith_mean2_weighted hθ hθ' (div_pos ex hX).le (div_pos ey hY).le hs
  rw [Real.div_rpow zero_le_one hX.le, Real.div_rpow zero_le_one hY.le, div_mul_div_comm, div_le_iff₀ hK,
    Real.one_rpow, Real.one_rpow, one_mul] at h1
  rw [Real.div_rpow ex.le hX.le, Real.div_rpow ey.le hY.le, div_mul_div_comm, div_le_iff₀ hK,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at h2
  have e : (a * x - a ^ 2 / 2) * θ + (a * y - a ^ 2 / 2) * θ' = a * (θ * x + θ' * y) - a ^ 2 / 2 := by
    linear_combination (-(a ^ 2 / 2)) * hs
  rw [e] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hq1)
  have h4 := mul_le_mul_of_nonneg_left h2 hq.le
  have h5 : (1 - q) * ((θ * (1 / X) + θ' * (1 / Y)) * (X ^ θ * Y ^ θ')) +
      q * ((θ * (Real.exp (a * x - a ^ 2 / 2) / X) + θ' * (Real.exp (a * y - a ^ 2 / 2) / Y)) * (X ^ θ * Y ^ θ')) =
      X ^ θ * Y ^ θ' := by
    have eX : 1 - q + q * Real.exp (a * x - a ^ 2 / 2) = X := rfl
    have eY : 1 - q + q * Real.exp (a * y - a ^ 2 / 2) = Y := rfl
    calc _ = (θ * ((1 - q + q * Real.exp (a * x - a ^ 2 / 2)) / X) +
          θ' * ((1 - q + q * Real.exp (a * y - a ^ 2 / 2)) / Y)) * (X ^ θ * Y ^ θ') := by ring
      _ = _ := by rw [eX, eY, div_self hX.ne', div_self hY.ne', mul_one, mul_one, hs, one_mul]
  have e6 : lrat q a (θ * x + θ' * y) = (1 - q) * 1 + q * Real.exp (a * (θ * x + θ' * y) - a ^ 2 / 2) := by
    rw [lrat, stepRatio, mul_one]
  rw [e6]
  linarith

/-- The mean of the power `s` of `lrat q a` under the Gaussian law with the mean `u`. -/
private noncomputable def shiftK (q a s u : ℝ) : ℝ := ∫ z, lrat q a (z + u) ^ s ∂(gaussianReal 0 1)

private lemma shiftK_pos {q a s : ℝ} (u : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 ≤ s) : 0 < shiftK q a s u :=
  integral_pos_of_pos (fun _ => Real.rpow_pos_of_pos (lrat_pos a _ hq hq1) _) (integrable_lrat_rpow a u hq hq1 hs)

private lemma log_shiftK_convex {q a s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 ≤ s) :
    ConvexOn ℝ Set.univ (fun u => Real.log (shiftK q a s u)) := by
  refine ⟨convex_univ, fun u _ v _ θ θ' hθ hθ' hsum => ?_⟩
  have hu := shiftK_pos (a := a) u hq hq1 hs
  have hv := shiftK_pos (a := a) v hq hq1 hs
  simp only [smul_eq_mul]
  rw [← Real.log_rpow hu, ← Real.log_rpow hv,
    ← Real.log_mul (Real.rpow_pos_of_pos hu _).ne' (Real.rpow_pos_of_pos hv _).ne']
  refine Real.log_le_log (shiftK_pos _ hq hq1 hs) ?_
  refine holder_two hθ hθ' hsum (fun z => Real.rpow_pos_of_pos (lrat_pos a _ hq hq1) _)
    (fun z => Real.rpow_pos_of_pos (lrat_pos a _ hq hq1) _) (integrable_lrat_rpow a u hq hq1 hs)
    (integrable_lrat_rpow a v hq hq1 hs) (fun z => Real.rpow_nonneg (lrat_pos a _ hq hq1).le _) fun z => ?_
  have hx := lrat_pos a (z + u) hq hq1
  have hy := lrat_pos a (z + v) hq hq1
  have h := lrat_logConvex (a := a) hq hq1 hθ hθ' hsum (z + u) (z + v)
  have e : θ * (z + u) + θ' * (z + v) = z + (θ * u + θ' * v) := by linear_combination z * hsum
  rw [e] at h
  calc _ ≤ (lrat q a (z + u) ^ θ * lrat q a (z + v) ^ θ') ^ s := Real.rpow_le_rpow (lrat_pos a _ hq hq1).le h hs
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hx.le,
        ← Real.rpow_mul hy.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le, mul_comm θ, mul_comm θ']

private lemma shiftK_strictMono {q a s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (ha : 0 < a) (hs : 0 < s) :
    StrictMono (shiftK q a s) := by
  intro u v huv
  rw [← sub_pos, shiftK, shiftK,
    ← integral_sub (integrable_lrat_rpow a v hq hq1 hs.le) (integrable_lrat_rpow a u hq hq1 hs.le)]
  refine integral_pos_of_pos (fun z => sub_pos.2 (Real.rpow_lt_rpow (lrat_pos a _ hq hq1).le ?_ hs))
    ((integrable_lrat_rpow a v hq hq1 hs.le).sub (integrable_lrat_rpow a u hq hq1 hs.le))
  unfold lrat stepRatio
  have : Real.exp (a * (z + u) - a ^ 2 / 2) < Real.exp (a * (z + v) - a ^ 2 / 2) := Real.exp_lt_exp.2 (by nlinarith)
  nlinarith

/-- A convex function on the line has a supporting line at each point. -/
private lemma exists_support {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : ℝ) :
    ∃ b, ∀ y, f x + b * (y - x) ≤ f y := by
  have hx : x ∈ interior (Set.univ : Set ℝ) := by simp
  refine ⟨derivWithin f (Set.Ioi x) x, fun y => ?_⟩
  rcases lt_trichotomy x y with h | rfl | h
  · have h1 := hf.rightDeriv_le_slope_of_mem_interior hx (Set.mem_univ y) h
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp
  · have h1 := (hf.slope_le_leftDeriv_of_mem_interior (Set.mem_univ y) hx h).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

private lemma stepMoment_eq_lrat (a p r : ℝ) :
    stepMoment a p r = ∫ z, lrat r a (z + 0) ^ p ∂(gaussianReal 0 1) := by simp [stepMoment, lrat]

private lemma stepMoment_pos {a p r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hp : 0 ≤ p) : 0 < stepMoment a p r := by
  rw [stepMoment_eq_lrat]; exact shiftK_pos 0 hr hr1 hp

/-- The mean of `lrat q t` times the test function. -/
private lemma integral_lrat_mul {q₀ t₀ s : ℝ} (q t : ℝ) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hs : 0 < s) :
    ∫ z, lrat q t z * lrat q₀ t₀ z ^ s ∂(gaussianReal 0 1) = (1 - q) * shiftK q₀ t₀ s 0 + q * shiftK q₀ t₀ s t := by
  have i0 : Integrable (fun z => lrat q₀ t₀ z ^ s) (gaussianReal 0 1) := by
    simpa using integrable_lrat_rpow t₀ 0 hq₀ hq₀1 hs.le
  have i1 : Integrable (fun z => stepRatio t z * lrat q₀ t₀ z ^ s) (gaussianReal 0 1) := by
    by_contra h
    have h1 := integral_undef h
    rw [integral_stepRatio_mul] at h1
    exact (shiftK_pos t hq₀ hq₀1 hs.le).ne' h1
  have e : ∀ z, lrat q t z * lrat q₀ t₀ z ^ s =
      (1 - q) * lrat q₀ t₀ z ^ s + q * (stepRatio t z * lrat q₀ t₀ z ^ s) := fun z => by rw [lrat]; ring
  simp only [e]
  rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, integral_stepRatio_mul]
  simp [shiftK]

/-- The dual bound (Hölder's inequality) with the test function `lrat q₀ t₀ ^ (α - 1)`. -/
private lemma dual_bound {q₀ t₀ q t α : ℝ} (hα : 1 < α) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) :
    α * Real.log (∫ z, lrat q t z * lrat q₀ t₀ z ^ (α - 1) ∂(gaussianReal 0 1)) ≤
      Real.log (stepMoment t α q) + (α - 1) * Real.log (stepMoment t₀ α q₀) := by
  have hα0 : 0 < α := by linarith
  have hM := stepMoment_pos (a := t) hq hq1 hα0.le
  have hM₀ := stepMoment_pos (a := t₀) hq₀ hq₀1 hα0.le
  have hI : 0 < ∫ z, lrat q t z * lrat q₀ t₀ z ^ (α - 1) ∂(gaussianReal 0 1) := by
    rw [integral_lrat_mul q t hq₀ hq₀1 (by linarith)]
    have h1 := mul_pos hq (shiftK_pos (a := t₀) t hq₀ hq₀1 (by linarith : 0 ≤ α - 1))
    have h2 := mul_nonneg (sub_nonneg.2 hq1) (shiftK_pos (a := t₀) 0 hq₀ hq₀1 (by linarith : 0 ≤ α - 1)).le
    linarith
  have h := holder_two (f := fun z => lrat q t z ^ α) (g := fun z => lrat q₀ t₀ z ^ α)
    (h := fun z => lrat q t z * lrat q₀ t₀ z ^ (α - 1)) (θ := 1 / α) (θ' := (α - 1) / α) (by positivity)
    (div_nonneg (by linarith) hα0.le) (by field_simp; ring) (fun z => Real.rpow_pos_of_pos (lrat_pos t z hq hq1) _)
    (fun z => Real.rpow_pos_of_pos (lrat_pos t₀ z hq₀ hq₀1) _)
    (by simpa using integrable_lrat_rpow t 0 hq hq1 hα0.le) (by simpa using integrable_lrat_rpow t₀ 0 hq₀ hq₀1 hα0.le)
    (fun z => mul_nonneg (lrat_pos t z hq hq1).le (Real.rpow_nonneg (lrat_pos t₀ z hq₀ hq₀1).le _)) fun z => by
      rw [← Real.rpow_mul (lrat_pos t z hq hq1).le, ← Real.rpow_mul (lrat_pos t₀ z hq₀ hq₀1).le,
        mul_div_cancel₀ _ hα0.ne', mul_div_cancel₀ _ hα0.ne', Real.rpow_one]
  have h' := Real.log_le_log hI h
  change _ ≤ Real.log (stepMoment t α q ^ (1 / α) * stepMoment t₀ α q₀ ^ ((α - 1) / α)) at h'
  rw [Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (Real.rpow_pos_of_pos hM₀ _).ne', Real.log_rpow hM,
    Real.log_rpow hM₀] at h'
  have h2 := mul_le_mul_of_nonneg_left h' hα0.le
  have e : α * (1 / α * Real.log (stepMoment t α q) + (α - 1) / α * Real.log (stepMoment t₀ α q₀)) =
      Real.log (stepMoment t α q) + (α - 1) * Real.log (stepMoment t₀ α q₀) := by field_simp
  rwa [e] at h2

/-! ### The tangent plane of the log-moment -/

/-- **Explicit multipliers.** In the coordinates `(q, v)` with `v = σ² / q²`, the signal is `1 / σ = 1 / (q √v)`. At each point
`(q₀, v₀)` the log-moment has a plane that touches it there and lies strictly below it at all other points. The slope in `v` is negative. -/
theorem exists_logMoment_tangent {α q₀ v₀ : ℝ} (hα : 1 < α) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hv₀ : 0 < v₀) :
    ∃ k l : ℝ, 0 < l ∧ ∀ q v : ℝ, 0 < q → q ≤ 1 → 0 < v → (q ≠ q₀ ∨ v ≠ v₀) →
      Real.log (stepMoment (1 / (q₀ * √v₀)) α q₀) + (k * (q - q₀) - l * (v - v₀)) <
        Real.log (stepMoment (1 / (q * √v)) α q) := by
  have hs : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have ht₀ : 0 < sig q₀ v₀ := sig_pos hq₀ hv₀
  set t₀ := sig q₀ v₀ with ht₀d
  set K := shiftK q₀ t₀ (α - 1) with hK
  have hKp : ∀ u, 0 < K u := fun u => shiftK_pos u hq₀ hq₀1 hs.le
  have hKm : StrictMono K := shiftK_strictMono hq₀ hq₀1 ht₀ hs
  set G : ℝ → ℝ := fun u => Real.log (K u) - Real.log (K 0) with hG
  have hexp : ∀ u, Real.exp (G u) = K u / K 0 := fun u => by
    simp only [hG]; rw [Real.exp_sub, Real.exp_log (hKp u), Real.exp_log (hKp 0)]
  obtain ⟨b, hb⟩ := exists_support (log_shiftK_convex (a := t₀) hq₀ hq₀1 hs.le) t₀
  have hb' : ∀ t, G t₀ + b * (t - t₀) ≤ G t := fun t => by
    have := hb t; simp only [hG, hK]; linarith
  have hc : 0 ≤ b * t₀ - G t₀ := by
    have := hb' 0
    have h0 : G 0 = 0 := by simp [hG]
    rw [h0] at this; linarith
  obtain ⟨k, l, hl, h⟩ := tangent_of_line (G := G) (b := b) (c := b * t₀ - G t₀) hq₀ hq₀1 hv₀
    (fun t ht => sub_pos.2 (Real.log_lt_log (hKp 0) (hKm ht))) hc (fun t => by linarith [hb' t]) (by ring)
  -- the integral against the test function
  have hint : ∀ q t : ℝ, ∫ z, lrat q t z * lrat q₀ t₀ z ^ (α - 1) ∂(gaussianReal 0 1) =
      K 0 * (1 - q + q * Real.exp (G t)) := fun q t => by
    rw [integral_lrat_mul q t hq₀ hq₀1 hs, hexp]
    have := (hKp 0).ne'
    field_simp
    rfl
  have hA : ∀ q t : ℝ, 0 < q → q ≤ 1 → 0 < 1 - q + q * Real.exp (G t) := fun q t h1 h2 => by
    have := mul_pos h1 (Real.exp_pos (G t)); linarith
  have hself : stepMoment t₀ α q₀ = K 0 * (1 - q₀ + q₀ * Real.exp (G t₀)) := by
    rw [← hint, stepMoment_eq_lrat]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hp := lrat_pos t₀ z hq₀ hq₀1
    dsimp only
    rw [add_zero, mul_comm, ← Real.rpow_add_one hp.ne', sub_add_cancel]
  refine ⟨α * k, α * l, mul_pos hα0 hl, fun q v hq hq1 hv hne => ?_⟩
  have h1 := mul_lt_mul_of_pos_left (h q v hq hq1 hv hne) hα0
  have h2 := dual_bound (t₀ := t₀) (t := sig q v) hα hq₀ hq₀1 hq hq1
  rw [hint, Real.log_mul (hKp 0).ne' (hA _ _ hq hq1).ne'] at h2
  have h3 := congrArg Real.log hself
  rw [Real.log_mul (hKp 0).ne' (hA _ _ hq₀ hq₀1).ne'] at h3
  change Real.log (stepMoment t₀ α q₀) + _ < Real.log (stepMoment (sig q v) α q)
  rw [h3] at h2 ⊢
  linarith

/-- **Joint convexity.** For each real order `α > 1` the log-moment of one step is strictly convex in the pair `(q, v)`,
where `v = σ² / q²`, on `0 < q ≤ 1` and `v > 0`. -/
theorem strictConvexOn_logMoment {α : ℝ} (hα : 1 < α) :
    StrictConvexOn ℝ {p : ℝ × ℝ | (0 < p.1 ∧ p.1 ≤ 1) ∧ 0 < p.2}
      (fun p => Real.log (stepMoment (1 / (p.1 * √p.2)) α p.1)) := by
  have hset : {p : ℝ × ℝ | (0 < p.1 ∧ p.1 ≤ 1) ∧ 0 < p.2} = Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) := by
    ext p; simp
  have hconv : Convex ℝ {p : ℝ × ℝ | (0 < p.1 ∧ p.1 ≤ 1) ∧ 0 < p.2} := by
    rw [hset]; exact (convex_Ioc 0 1).prod (convex_Ioi 0)
  refine ⟨hconv, fun x hx y hy hxy θ θ' hθ hθ' hsum => ?_⟩
  obtain ⟨⟨hm1, hm2⟩, hm3⟩ := hconv hx hy hθ.le hθ'.le hsum
  obtain ⟨k, l, -, h⟩ := exists_logMoment_tangent hα hm1 hm2 hm3
  set m := θ • x + θ' • y with hm
  have em1 : m.1 = θ * x.1 + θ' * y.1 := by simp [hm]
  have em2 : m.2 = θ * x.2 + θ' * y.2 := by simp [hm]
  have hne : ∀ p : ℝ × ℝ, p ≠ m → p.1 ≠ m.1 ∨ p.2 ≠ m.2 := fun p hp => by
    by_contra hcon
    push Not at hcon
    exact hp (Prod.ext hcon.1 hcon.2)
  have hxm : x ≠ m := fun e => hxy (by
    have h1 : θ' • x = θ' • y := by
      have : θ • x + θ' • x = θ • x + θ' • y := by rw [← add_smul, hsum, one_smul]; exact e
      exact add_left_cancel this
    exact smul_right_injective _ hθ'.ne' h1)
  have hym : y ≠ m := fun e => hxy (by
    have h1 : θ • x = θ • y := by
      have : θ • x + θ' • y = θ • y + θ' • y := by rw [← add_smul, hsum, one_smul]; exact e.symm
      exact add_right_cancel this
    exact smul_right_injective _ hθ.ne' h1)
  have h1 := mul_lt_mul_of_pos_left (h x.1 x.2 hx.1.1 hx.1.2 hx.2 (hne x hxm)) hθ
  have h2 := mul_lt_mul_of_pos_left (h y.1 y.2 hy.1.1 hy.1.2 hy.2 (hne y hym)) hθ'
  simp only [smul_eq_mul]
  have e : θ * (Real.log (stepMoment (1 / (m.1 * √m.2)) α m.1) + (k * (x.1 - m.1) - l * (x.2 - m.2))) +
      θ' * (Real.log (stepMoment (1 / (m.1 * √m.2)) α m.1) + (k * (y.1 - m.1) - l * (y.2 - m.2))) =
      Real.log (stepMoment (1 / (m.1 * √m.2)) α m.1) := by
    linear_combination (Real.log (stepMoment (1 / (m.1 * √m.2)) α m.1) - k * m.1 + l * m.2) * hsum -
      k * em1 + l * em2
  linarith

/-! ### Schedules -/

/-- The logarithm of the moment of order `α` of one step with the sampling rate `q` and the noise multiplier `σ`. The Rényi divergence
of order `α` of the step (removal direction) is this number divided by `α - 1`. -/
noncomputable def stepLogMoment (α q σ : ℝ) : ℝ := Real.log (stepMoment (1 / σ) α q)

/-- The feasible schedules with `T` steps: rates in `(0, 1]`, positive noise, a fixed sum `E` of the rates, and a sum of the one-step
removal log-moments of order `α` of at most `(α - 1) B`. -/
structure IsSchedule (α E B : ℝ) {T : ℕ} (q σ : Fin T → ℝ) : Prop where
  rate_pos : ∀ t, 0 < q t
  rate_le_one : ∀ t, q t ≤ 1
  noise_pos : ∀ t, 0 < σ t
  sum_rate : ∑ t, q t = E
  budget : ∑ t, stepLogMoment α (q t) (σ t) ≤ (α - 1) * B

/-- The variance proxy `∑ σ_t² / q_t²`. With a fixed dataset size and clipping bound, and a division by the expected batch size, it is
proportional to the sum of the per-coordinate variances of the Gaussian noise in the averaged gradients. -/
noncomputable def scheduleVariance {T : ℕ} (q σ : Fin T → ℝ) : ℝ := ∑ t, σ t ^ 2 / q t ^ 2

private lemma signal_eq {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) : 1 / (q * √(σ ^ 2 / q ^ 2)) = 1 / σ := by
  rw [← div_pow, Real.sqrt_sq (by positivity)]
  field_simp

/-- The supporting-plane inequality in `(q, v)`, written with `v = σ² / q²`. -/
private lemma exists_stepLogMoment_tangent {α q₀ σ₀ : ℝ} (hα : 1 < α) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hσ₀ : 0 < σ₀) :
    ∃ k l : ℝ, 0 < l ∧ ∀ q σ : ℝ, 0 < q → q ≤ 1 → 0 < σ →
      stepLogMoment α q₀ σ₀ + (k * (q - q₀) - l * (σ ^ 2 / q ^ 2 - σ₀ ^ 2 / q₀ ^ 2)) ≤ stepLogMoment α q σ ∧
      (stepLogMoment α q₀ σ₀ + (k * (q - q₀) - l * (σ ^ 2 / q ^ 2 - σ₀ ^ 2 / q₀ ^ 2)) = stepLogMoment α q σ →
        q = q₀ ∧ σ = σ₀) := by
  obtain ⟨k, l, hl, h⟩ := exists_logMoment_tangent hα hq₀ hq₀1 (v₀ := σ₀ ^ 2 / q₀ ^ 2) (by positivity)
  refine ⟨k, l, hl, fun q σ hq hq1 hσ => ?_⟩
  by_cases he : q = q₀ ∧ σ = σ₀
  · obtain ⟨rfl, rfl⟩ := he
    simp
  · have hne : q ≠ q₀ ∨ σ ^ 2 / q ^ 2 ≠ σ₀ ^ 2 / q₀ ^ 2 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨rfl, h2⟩ := hcon
      have h3 : σ ^ 2 = σ₀ ^ 2 := by field_simp at h2; exact h2
      exact he ⟨rfl, (pow_left_inj₀ hσ.le hσ₀.le two_ne_zero).1 h3⟩
    have h1 := h q (σ ^ 2 / q ^ 2) hq hq1 (by positivity) hne
    rw [signal_eq hq₀ hσ₀, signal_eq hq hσ] at h1
    exact ⟨h1.le, fun e => absurd e h1.ne⟩

/-- **The constant schedule has the smallest variance.** Let `q, σ` be a schedule with `T` steps, and let the constant
schedule with the mean rate `q₀ = (∑ q_t) / T` and the noise `σ₀` use at least the same total log-moment. Then
`T σ₀² / q₀² ≤ ∑ σ_t² / q_t²`. Equality holds only if the schedule is this constant schedule. -/
theorem constant_schedule_le {α : ℝ} (hα : 1 < α) {T : ℕ} {q σ : Fin T → ℝ} {q₀ σ₀ : ℝ}
    (hq : ∀ t, 0 < q t) (hq1 : ∀ t, q t ≤ 1) (hσ : ∀ t, 0 < σ t) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hσ₀ : 0 < σ₀)
    (hsum : ∑ t, q t = T * q₀) (hB : ∑ t, stepLogMoment α (q t) (σ t) ≤ T * stepLogMoment α q₀ σ₀) :
    T * (σ₀ ^ 2 / q₀ ^ 2) ≤ scheduleVariance q σ ∧
      (scheduleVariance q σ = T * (σ₀ ^ 2 / q₀ ^ 2) → ∀ t, q t = q₀ ∧ σ t = σ₀) := by
  obtain ⟨k, l, hl, h⟩ := exists_stepLogMoment_tangent hα hq₀ hq₀1 hσ₀
  have hlin : ∑ t, (stepLogMoment α q₀ σ₀ + (k * (q t - q₀) - l * (σ t ^ 2 / q t ^ 2 - σ₀ ^ 2 / q₀ ^ 2))) =
      T * stepLogMoment α q₀ σ₀ - l * (scheduleVariance q σ - T * (σ₀ ^ 2 / q₀ ^ 2)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, scheduleVariance,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hle : ∀ t ∈ Finset.univ, stepLogMoment α q₀ σ₀ +
      (k * (q t - q₀) - l * (σ t ^ 2 / q t ^ 2 - σ₀ ^ 2 / q₀ ^ 2)) ≤ stepLogMoment α (q t) (σ t) :=
    fun t _ => (h (q t) (σ t) (hq t) (hq1 t) (hσ t)).1
  have hs := Finset.sum_le_sum hle
  rw [hlin] at hs
  refine ⟨?_, fun he t => ?_⟩
  · have : 0 ≤ l * (scheduleVariance q σ - T * (σ₀ ^ 2 / q₀ ^ 2)) := by linarith
    linarith [(mul_nonneg_iff_of_pos_left hl).1 this]
  · rw [he, sub_self, mul_zero, sub_zero] at hlin hs
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (hlin.trans (le_antisymm hs hB))
    exact (h (q t) (σ t) (hq t) (hq1 t) (hσ t)).2 (heq t (Finset.mem_univ t))

/-- **The privacy form.** Among the schedules with the same sum of rates and the same variance proxy, the constant schedule has the
smallest total log-moment. Equality holds only if the schedule is constant. -/
theorem constant_schedule_logMoment_le {α : ℝ} (hα : 1 < α) {T : ℕ} {q σ : Fin T → ℝ} {q₀ σ₀ : ℝ}
    (hq : ∀ t, 0 < q t) (hq1 : ∀ t, q t ≤ 1) (hσ : ∀ t, 0 < σ t) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hσ₀ : 0 < σ₀)
    (hsum : ∑ t, q t = T * q₀) (hV : scheduleVariance q σ = T * (σ₀ ^ 2 / q₀ ^ 2)) :
    T * stepLogMoment α q₀ σ₀ ≤ ∑ t, stepLogMoment α (q t) (σ t) ∧
      (∑ t, stepLogMoment α (q t) (σ t) = T * stepLogMoment α q₀ σ₀ → ∀ t, q t = q₀ ∧ σ t = σ₀) := by
  refine ⟨?_, fun he => (constant_schedule_le hα hq hq1 hσ hq₀ hq₀1 hσ₀ hsum he.le).2 hV⟩
  by_contra hcon
  have hlt := not_le.1 hcon
  have hall := (constant_schedule_le hα hq hq1 hσ hq₀ hq₀1 hσ₀ hsum hlt.le).2 hV
  refine hlt.ne ?_
  simp [fun t => (hall t).1, fun t => (hall t).2]

/-! ### The optimal noise exists -/

private lemma integral_exp_lin (a k : ℝ) :
    ∫ z, Real.exp (a * z + k) ∂(gaussianReal 0 1) = Real.exp (a ^ 2 / 2 + k) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simp only [mgf, id] at h
  simp only [Real.exp_add]
  rw [integral_mul_const, h]
  congr 2; push_cast; ring

private lemma continuousOn_stepMoment_signal {q α : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ α) (A : ℝ) :
    ContinuousOn (fun a => stepMoment a α q) (Set.Icc 0 A) := by
  have hbd : Integrable (fun z : ℝ => 1 + Real.exp (α * A * |z|)) (gaussianReal 0 1) :=
    (integrable_const 1).add (integrable_exp_mul_abs (X := fun z : ℝ => z) (integrable_exp_mul_gaussianReal _)
      (integrable_exp_mul_gaussianReal _))
  refine MeasureTheory.continuousOn_of_dominated (F := fun a z => lrat q a z ^ α)
    (bound := fun z => 1 + Real.exp (α * A * |z|))
    (fun a _ => ((lrat_continuous q a).rpow_const fun _ => Or.inr hα).aestronglyMeasurable)
    (fun a ha => ae_of_all _ fun z => ?_) hbd (ae_of_all _ fun z => ?_)
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (lrat_pos a z hq hq1).le _)]
    refine (lrat_rpow_le a z hq hq1 hα).trans ?_
    gcongr
    have h1 : a * z ≤ A * |z| := (mul_le_mul_of_nonneg_left (le_abs_self z) ha.1).trans
      (mul_le_mul_of_nonneg_right ha.2 (abs_nonneg z))
    have h2 := mul_le_mul_of_nonneg_left h1 hα
    have h3 : 0 ≤ α * a ^ 2 / 2 := by positivity
    linarith
  · refine Continuous.continuousOn (Continuous.rpow_const ?_ fun _ => Or.inr hα)
    unfold lrat stepRatio; fun_prop

private lemma le_log_stepMoment {q α : ℝ} (a : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ α) :
    α * Real.log q + α * (α - 1) * a ^ 2 / 2 ≤ Real.log (stepMoment a α q) := by
  rw [Real.le_log_iff_exp_le (stepMoment_pos hq hq1 hα)]
  have h : ∫ z, Real.exp (α * a * z + (α * Real.log q - α * a ^ 2 / 2)) ∂(gaussianReal 0 1) ≤ stepMoment a α q := by
    refine integral_mono (integrable_exp_lin _ _) (by simpa [lrat] using integrable_lrat_rpow a 0 hq hq1 hα) fun z => ?_
    have e : Real.exp (α * a * z + (α * Real.log q - α * a ^ 2 / 2)) = (q * stepRatio a z) ^ α := by
      rw [stepRatio, Real.rpow_def_of_pos (mul_pos hq (Real.exp_pos _)), Real.log_mul hq.ne' (Real.exp_pos _).ne',
        Real.log_exp]
      congr 1; ring
    dsimp only
    rw [e]
    exact Real.rpow_le_rpow (mul_pos hq (Real.exp_pos _)).le (by linarith) hα
  rw [integral_exp_lin] at h
  refine le_of_eq_of_le ?_ h
  congr 1; ring

/-- For each rate and each positive target there is a noise multiplier with exactly this log-moment. -/
theorem exists_noise_eq {α q c : ℝ} (hα : 1 < α) (hq : 0 < q) (hq1 : q ≤ 1) (hc : 0 < c) :
    ∃ σ, 0 < σ ∧ stepLogMoment α q σ = c := by
  have hα0 : 0 < α := by linarith
  have hD : 0 < α * (α - 1) := mul_pos hα0 (by linarith)
  set R := 2 * (c - α * Real.log q) / (α * (α - 1)) with hR
  have hR0 : 0 ≤ R := by
    have := mul_nonneg hα0.le (neg_nonneg.2 (Real.log_nonpos hq.le hq1))
    exact div_nonneg (by linarith) hD.le
  have hcont : ContinuousOn (fun a => Real.log (stepMoment a α q)) (Set.Icc 0 √R) :=
    (continuousOn_stepMoment_signal hq hq1 hα0.le _).log fun a _ => (stepMoment_pos hq hq1 hα0.le).ne'
  have htop : c ≤ Real.log (stepMoment √R α q) := by
    refine le_trans (le_of_eq ?_) (le_log_stepMoment √R hq hq1 hα0.le)
    rw [Real.sq_sqrt hR0, hR]
    have := hD.ne'
    have h1 : α - 1 ≠ 0 := by linarith
    field_simp; ring
  obtain ⟨a, ha, hac⟩ := intermediate_value_Icc (Real.sqrt_nonneg R) hcont
    (show c ∈ Set.Icc _ _ from ⟨by simpa [stepMoment_zero_noise] using hc.le, htop⟩)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp only [stepMoment_zero_noise, Real.log_one] at hac
    exact hc.ne hac
  refine ⟨1 / a, one_div_pos.2 (lt_of_le_of_ne ha.1 ha0.symm), ?_⟩
  rw [stepLogMoment, one_div_one_div]
  exact hac

/-- **The optimal schedule is constant in the rate and in the noise.** Fix a real order `α > 1`, the number of steps `T ≥ 1`, the sum
of the rates `0 < E ≤ T` and the Rényi budget `B > 0`. There is a noise `σ₀` such that the constant schedule with the rate `E / T` and
the noise `σ₀` uses the full budget and has the smallest `∑ σ_t² / q_t²` among all feasible schedules. It is the only minimiser. -/
theorem constant_schedule_optimal {α E B : ℝ} (hα : 1 < α) {T : ℕ} (hT : 0 < T) (hE : 0 < E) (hET : E ≤ T) (hB : 0 < B) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ T * stepLogMoment α (E / T) σ₀ = (α - 1) * B ∧
      IsSchedule α E B (fun _ : Fin T => E / T) (fun _ => σ₀) ∧
      ∀ q σ : Fin T → ℝ, IsSchedule α E B q σ →
        scheduleVariance (fun _ : Fin T => E / T) (fun _ => σ₀) ≤ scheduleVariance q σ ∧
        (scheduleVariance q σ = scheduleVariance (fun _ : Fin T => E / T) (fun _ => σ₀) →
          q = (fun _ => E / T) ∧ σ = fun _ => σ₀) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hq₀ : 0 < E / T := div_pos hE hT'
  have hq₀1 : E / T ≤ 1 := (div_le_one hT').2 hET
  obtain ⟨σ₀, hσ₀, h₀⟩ := exists_noise_eq (c := (α - 1) * B / T) hα hq₀ hq₀1
    (div_pos (mul_pos (by linarith) hB) hT')
  have hfull : T * stepLogMoment α (E / T) σ₀ = (α - 1) * B := by rw [h₀]; field_simp
  have hvar : scheduleVariance (fun _ : Fin T => E / T) (fun _ => σ₀) = T * (σ₀ ^ 2 / (E / T) ^ 2) := by
    simp [scheduleVariance]
  refine ⟨σ₀, hσ₀, hfull, ⟨fun _ => hq₀, fun _ => hq₀1, fun _ => hσ₀, ?_, ?_⟩, fun q σ h => ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact hfull.le
  · rw [hvar]
    obtain ⟨h1, h2⟩ := constant_schedule_le hα h.rate_pos h.rate_le_one h.noise_pos hq₀ hq₀1 hσ₀
      (by rw [h.sum_rate]; field_simp) (h.budget.trans hfull.ge)
    exact ⟨h1, fun e => ⟨funext fun t => (h2 e t).1, funext fun t => (h2 e t).2⟩⟩

/-! ### Order two -/

/-- The closed form of the moment of order two. -/
theorem stepMoment_two (a q : ℝ) : stepMoment a 2 q = 1 + q ^ 2 * (Real.exp (a ^ 2) - 1) := by
  have e : ∀ z, (1 - q + q * stepRatio a z) ^ (2 : ℝ) = (1 - q) ^ 2 +
      (2 * (1 - q) * q * Real.exp (a * z + -(a ^ 2 / 2)) + q ^ 2 * Real.exp (2 * a * z + -(a ^ 2))) := fun z => by
    have h : Real.exp (2 * a * z + -(a ^ 2)) = stepRatio a z ^ 2 := by
      rw [stepRatio, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h, Real.rpow_two, ← sub_eq_add_neg, ← stepRatio]; ring
  unfold stepMoment
  simp only [e]
  have i1 := (integrable_exp_lin a (-(a ^ 2 / 2))).const_mul (2 * (1 - q) * q)
  have i2 := (integrable_exp_lin (2 * a) (-(a ^ 2))).const_mul (q ^ 2)
  have h1 : a ^ 2 / 2 + -(a ^ 2 / 2) = 0 := by ring
  have h2 : (2 * a) ^ 2 / 2 + -(a ^ 2) = a ^ 2 := by ring
  have i3 := i1.add i2
  simp only [Pi.add_def] at i3
  rw [integral_add (integrable_const _) i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_exp_lin, integral_exp_lin, h1, h2, Real.exp_zero]
  simp
  ring

/-- **Order two, in closed form.** The statement has no integral. -/
theorem constant_schedule_le_two {T : ℕ} {q σ : Fin T → ℝ} {q₀ σ₀ : ℝ}
    (hq : ∀ t, 0 < q t) (hq1 : ∀ t, q t ≤ 1) (hσ : ∀ t, 0 < σ t) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1) (hσ₀ : 0 < σ₀)
    (hsum : ∑ t, q t = T * q₀)
    (hB : ∑ t, Real.log (1 + q t ^ 2 * (Real.exp (1 / σ t ^ 2) - 1)) ≤
      T * Real.log (1 + q₀ ^ 2 * (Real.exp (1 / σ₀ ^ 2) - 1))) :
    T * (σ₀ ^ 2 / q₀ ^ 2) ≤ ∑ t, σ t ^ 2 / q t ^ 2 ∧
      (∑ t, σ t ^ 2 / q t ^ 2 = T * (σ₀ ^ 2 / q₀ ^ 2) → ∀ t, q t = q₀ ∧ σ t = σ₀) := by
  refine constant_schedule_le one_lt_two hq hq1 hσ hq₀ hq₀1 hσ₀ hsum ?_
  simpa only [stepLogMoment, stepMoment_two, one_div, inv_pow] using hB

end DPLean
