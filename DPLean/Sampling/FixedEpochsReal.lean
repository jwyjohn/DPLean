import DPLean.Sampling.FixedEpochs

/-!
# A fixed number of epochs: a real batch ratio

One step of Poisson-sampled Gaussian noise has the sampling rate `q` and the signal `a = 1 / σ`. `stepMoment a α q` is the moment
of the order `α` of its likelihood ratio (remove direction). For an order `α > 1` the Rényi divergence is
`log (stepMoment a α q) / (α - 1)`. Multiply the sampling rate by a real number `r ≥ 1`, divide the number of steps by `r`, and
multiply the variance of the noise by `r`. Then the sum of the Rényi divergences of the steps does not increase. Here the powers of
a one-step moment are the total moments of independent repetitions of the one-step experiment. This file does not formalise the
adaptive composition of a training run.

* `stepMoment_fixed_epochs_real`: for each real `r ≥ 1` with `r q ≤ 1` and each real order `α ≥ 1`, the moment with the rate `r q`
  and the signal `a / √r` is at most the real power `r` of the moment with the rate `q` and the signal `a`.
* `stepMoment_fixed_epochs_real_le_one`: the reversed inequality for `0 < r ≤ 1`.
* `stepMoment_pow_real_epochs`: the form for two natural numbers of steps `T₁`, `T₂` with `T₁ q₁ = T₂ q₂`. The ratio `T₁ / T₂` can
  be a fraction, for example `3 / 2`.

Limits. The first two theorems compare one step with a real power of one step, in the remove direction and at a fixed order. The
number of steps in practice is an integer, so only the third theorem speaks about two real training runs. At `α = 1` all moments
are `1`; this file has no Kullback–Leibler form. The theorems do not order the exact `(ε, δ)` curves.

Earlier work: the natural-ratio case is `DPLean.Sampling.FixedEpochs`. Its proof uses the convex order. The proof here is different.

The proof. Let `F = log M` be the logarithm of the moment as a function of the rate `q` and of `s = a ^ 2`. The derivative of
`F (r q, s / r) / r` in `r` is `-H / r ^ 2`, where `H = F + s F_s - q F_q` (`auxH`) at the point `(r q, s / r)`. A minimum principle
shows `H ≥ 0`. (1) The derivatives of the moment in the rate and in the signal are linear combinations of the moments of the orders
`α`, `α - 1`, `α - 2` (`stepMoment_deriv_rate`, `stepMoment_deriv_signal`; the second one uses Gaussian integration by parts).
(2) So `H` satisfies a parabolic equation with a source term (`aux_identity`). (3) At a point where the derivative of `H` in the
rate is zero, the source term is not negative (`numA_nonneg`, from a covariance inequality). (4) `H ≥ 0` on the boundary.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace DPLean

/-! ### Gaussian integration by parts -/

private lemma integrable_mul_pdf {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun y => f y * gaussianPDFReal 0 1 y) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  simpa only [toReal_gaussianPDF] using hf

private lemma hasDerivAt_pdf (y : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-(y * gaussianPDFReal 0 1 y)) y := by
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-y) y := by
    have := (((hasDerivAt_id y).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
    refine this.congr_deriv ?_
    simp only [id, NNReal.coe_one]
    norm_num
    ring
  have h2 := h.exp.const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  unfold gaussianPDFReal
  refine h2.congr_deriv ?_
  ring

/-- Gaussian integration by parts. -/
private lemma integral_id_mul_gaussian {h h' : ℝ → ℝ} (hd : ∀ y, HasDerivAt h (h' y) y)
    (h1 : Integrable h (gaussianReal 0 1)) (h2 : Integrable (fun y => y * h y) (gaussianReal 0 1))
    (h3 : Integrable h' (gaussianReal 0 1)) :
    ∫ y, y * h y ∂(gaussianReal 0 1) = ∫ y, h' y ∂(gaussianReal 0 1) := by
  have h4 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h) (u' := h') (v := gaussianPDFReal 0 1)
    (v' := fun y => -(y * gaussianPDFReal 0 1 y)) (fun y _ => hd y) (fun y _ => hasDerivAt_pdf y)
    ((integrable_mul_pdf h2).neg.congr (ae_of_all _ fun y => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    (integrable_mul_pdf h3) (integrable_mul_pdf h1)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  calc ∫ y, gaussianPDFReal 0 1 y * (y * h y) = -∫ y, h y * -(y * gaussianPDFReal 0 1 y) := by
        rw [← integral_neg]; congr 1; ext y; ring
    _ = ∫ y, gaussianPDFReal 0 1 y * h' y := by
        rw [h4, neg_neg]; congr 1; ext y; ring

/-! ### An envelope for the likelihood ratio -/

/-- The likelihood ratio of one step. -/
private noncomputable def base (q a z : ℝ) : ℝ := 1 - q + q * stepRatio a z

/-- An upper bound for `stepRatio a z` and its inverse, for all `|a| ≤ A`. -/
private noncomputable def env (A z : ℝ) : ℝ := Real.exp (A * |z| + A ^ 2 / 2)

private lemma env_pos (A z : ℝ) : 0 < env A z := Real.exp_pos _

private lemma one_le_env {A : ℝ} (hA : 0 ≤ A) (z : ℝ) : 1 ≤ env A z :=
  Real.one_le_exp (by positivity)

private lemma env_integrable (A k : ℝ) : Integrable (fun z => env A z ^ k) (gaussianReal 0 1) := by
  have h : (fun z => env A z ^ k) = fun z => Real.exp (A ^ 2 / 2 * k) * Real.exp (A * k * |z|) := by
    ext z; rw [env, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  rw [h]
  exact (integrable_exp_mul_abs (X := id) (integrable_exp_mul_gaussianReal _)
    (integrable_exp_mul_gaussianReal _)).const_mul _

private lemma ratio_pos (a z : ℝ) : 0 < stepRatio a z := Real.exp_pos _

private lemma ratio_le_env {a A : ℝ} (h : |a| ≤ A) (z : ℝ) : stepRatio a z ≤ env A z := by
  refine Real.exp_le_exp.2 ?_
  have h1 : a * z ≤ |a| * |z| := by rw [← abs_mul]; exact le_abs_self _
  nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg z), sq_nonneg a, sq_nonneg A]

private lemma inv_env_le_ratio {a A : ℝ} (h : |a| ≤ A) (z : ℝ) : (env A z)⁻¹ ≤ stepRatio a z := by
  rw [env, ← Real.exp_neg]
  refine Real.exp_le_exp.2 ?_
  have h1 : -(a * z) ≤ |a| * |z| := by rw [← abs_mul]; exact neg_le_abs _
  have h2 : a ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [neg_abs_le a]) ((le_abs_self a).trans h)
  nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg z)]

private lemma base_pos {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (a z : ℝ) : 0 < base q a z := by
  have hv := ratio_pos a z
  rcases hq.1.eq_or_lt with h | h
  · rw [base, ← h]; norm_num
  · have := mul_pos h hv
    rw [base]; linarith [hq.2]

private lemma base_rpow_le {q a A : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (h : |a| ≤ A) (t z : ℝ) :
    base q a z ^ t ≤ env A z ^ |t| := by
  have hA : 0 ≤ A := (abs_nonneg a).trans h
  have h1 := one_le_env hA z
  have h1' : (env A z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hu := ratio_le_env h z
  have hl := inv_env_le_ratio h z
  have hp := base_pos hq a z
  obtain ⟨hq0, hq1⟩ := hq
  have hU : base q a z ≤ env A z := by rw [base]; nlinarith
  have hL : (env A z)⁻¹ ≤ base q a z := by rw [base]; nlinarith
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact Real.rpow_le_rpow hp.le hU ht
  · rw [abs_of_nonpos ht, Real.rpow_neg (env_pos A z).le, ← Real.inv_rpow (env_pos A z).le]
    exact Real.rpow_le_rpow_of_nonpos (inv_pos.2 (env_pos A z)) hL ht

private lemma ratio_cont (a : ℝ) : Continuous (stepRatio a) := by unfold stepRatio; fun_prop

private lemma base_cont (q a : ℝ) : Continuous (base q a) := by
  have := ratio_cont a
  unfold base; fun_prop

private lemma base_rpow_cont {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (a t : ℝ) :
    Continuous fun z => base q a z ^ t :=
  (base_cont q a).rpow_const fun z => Or.inl (base_pos hq a z).ne'

private lemma base_meas (q a t : ℝ) : Measurable fun z => base q a z ^ t :=
  (base_cont q a).measurable.pow_const t

private lemma base_integrable {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (a t : ℝ) :
    Integrable (fun z => base q a z ^ t) (gaussianReal 0 1) :=
  (env_integrable |a| |t|).mono' (base_meas q a t).aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (base_pos hq a z).le t)]
    exact base_rpow_le hq le_rfl t z)

private lemma stepMoment_eq (q a t : ℝ) : stepMoment a t q = ∫ z, base q a z ^ t ∂(gaussianReal 0 1) := rfl

/-- The moment is continuous in the rate and the signal together. -/
private lemma stepMoment_cont (t : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ => stepMoment x.2 t x.1) (Set.Icc 0 1 ×ˢ Set.univ) := by
  intro x hx
  have hev : ∀ᶠ y : ℝ × ℝ in 𝓝[Set.Icc 0 1 ×ˢ Set.univ] x, y.1 ∈ Set.Icc (0 : ℝ) 1 ∧ |y.2| ≤ |x.2| + 1 := by
    have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, |y.2| < |x.2| + 1 :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with y hy hy'
    exact ⟨hy.1, hy'.le⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun z => env (|x.2| + 1) z ^ |t|)
    (Eventually.of_forall fun y => (base_meas y.1 y.2 t).aestronglyMeasurable) ?_ (env_integrable _ _)
    (ae_of_all _ fun z => ?_)
  · filter_upwards [hev] with y hy
    refine ae_of_all _ fun z => ?_
    have := base_rpow_le hy.1 hy.2 t z
    change ‖base y.1 y.2 z ^ t‖ ≤ _
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (base_pos hy.1 _ z).le t)]
  · have h : ContinuousAt (fun y : ℝ × ℝ => base y.1 y.2 z) x := by
      unfold base stepRatio; fun_prop
    exact (h.rpow_const (Or.inl (base_pos hx.1 _ z).ne')).continuousWithinAt

/-! ### The derivatives of the moment -/

private lemma icc_of_ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : q ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self hq

/-- The derivative in the rate. -/
private lemma stepMoment_deriv_rate (a t : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (stepMoment a t) (t / q * (stepMoment a t q - stepMoment a (t - 1) q)) q := by
  have hA := one_le_env (abs_nonneg a)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1) (x₀ := q)
    (s := Set.Ioo 0 1) (F := fun y z => base y a z ^ t)
    (F' := fun y z => (stepRatio a z - 1) * t * base y a z ^ (t - 1))
    (bound := fun z => |t| * env |a| z ^ (1 + |t - 1|)) (Ioo_mem_nhds hq.1 hq.2)
    (Eventually.of_forall fun y => (base_meas y a t).aestronglyMeasurable)
    (base_integrable (icc_of_ioo hq) a t)
    ((((ratio_cont a).measurable.sub_const 1).mul_const t).mul
      (base_meas q a (t - 1))).aestronglyMeasurable
    (ae_of_all _ fun z y hy => ?_) ((env_integrable _ _).const_mul _) (ae_of_all _ fun z y hy => ?_)).2
  · refine h.congr_deriv ?_
    rw [stepMoment_eq, stepMoment_eq, ← integral_sub (base_integrable (icc_of_ioo hq) a t)
      (base_integrable (icc_of_ioo hq) a (t - 1)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hp := base_pos (icc_of_ioo hq) a z
    have e : base q a z ^ t = base q a z ^ (t - 1) * base q a z := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    dsimp only
    rw [e]
    have hq0 := hq.1.ne'
    field_simp
    rw [base]; ring
  · have hb := base_rpow_le (icc_of_ioo hy) (le_refl |a|) (t - 1) z
    have hp := (Real.rpow_pos_of_pos (base_pos (icc_of_ioo hy) a z) (t - 1)).le
    have hX : |stepRatio a z - 1| ≤ env |a| z := by
      rw [abs_le]; constructor <;> linarith [ratio_pos a z, ratio_le_env (le_refl |a|) z, hA z]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.rpow_add (env_pos _ _), Real.rpow_one]
    calc |stepRatio a z - 1| * |t| * base y a z ^ (t - 1)
        ≤ env |a| z * |t| * env |a| z ^ |t - 1| :=
          mul_le_mul (mul_le_mul_of_nonneg_right hX (abs_nonneg t)) hb hp
            (mul_nonneg (env_pos _ _).le (abs_nonneg t))
      _ = _ := by ring
  · have hp := (base_pos (icc_of_ioo hy) a z).ne'
    have h0 : HasDerivAt (fun y : ℝ => base y a z) (-1 + 1 * stepRatio a z) y :=
      ((hasDerivAt_id y).const_sub 1).add ((hasDerivAt_id y).mul_const _)
    refine (h0.rpow_const (p := t) (Or.inl hp)).congr_deriv ?_
    ring

/-- A linear combination of four moments is one integral. -/
private lemma moment_comb (a t : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (c₀ c₁ c₂ c₃ : ℝ) :
    c₀ * stepMoment a t q + c₁ * stepMoment a (t - 1) q + c₂ * stepMoment a (t - 2) q
        + c₃ * stepMoment a (t - 3) q
      = ∫ z, (c₀ * base q a z ^ t + c₁ * base q a z ^ (t - 1) + c₂ * base q a z ^ (t - 2)
        + c₃ * base q a z ^ (t - 3)) ∂(gaussianReal 0 1) := by
  have i0 := (base_integrable hq a t).const_mul c₀
  have i1 := (base_integrable hq a (t - 1)).const_mul c₁
  have i2 := (base_integrable hq a (t - 2)).const_mul c₂
  have i3 := (base_integrable hq a (t - 3)).const_mul c₃
  have i01 : Integrable (fun z => c₀ * base q a z ^ t + c₁ * base q a z ^ (t - 1)) (gaussianReal 0 1) :=
    i0.add i1
  have i012 : Integrable (fun z => c₀ * base q a z ^ t + c₁ * base q a z ^ (t - 1)
      + c₂ * base q a z ^ (t - 2)) (gaussianReal 0 1) := i01.add i2
  rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1]
  simp only [integral_const_mul, stepMoment_eq]

private lemma moment_square_eq (a t : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    stepMoment a t q - 2 * (1 - q) * stepMoment a (t - 1) q + (1 - q) ^ 2 * stepMoment a (t - 2) q
      = ∫ z, (1 * base q a z ^ t + -(2 * (1 - q)) * base q a z ^ (t - 1)
        + (1 - q) ^ 2 * base q a z ^ (t - 2) + 0 * base q a z ^ (t - 3)) ∂(gaussianReal 0 1) := by
  rw [← moment_comb a t hq]; ring

private lemma abs_le_env {A : ℝ} (hA : 1 ≤ A) (z : ℝ) : |z| + A ≤ 2 * env A z := by
  have h := Real.add_one_le_exp (A * |z| + A ^ 2 / 2)
  rw [env]
  nlinarith [abs_nonneg z, sq_nonneg (A - 1)]

private lemma ratio_deriv_z (a z : ℝ) : HasDerivAt (stepRatio a) (a * stepRatio a z) z := by
  have h : HasDerivAt (fun z : ℝ => a * z - a ^ 2 / 2) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).sub_const (a ^ 2 / 2)
  exact h.exp.congr_deriv (mul_comm _ _)

private lemma ratio_deriv_a (a z : ℝ) : HasDerivAt (fun a => stepRatio a z) ((z - a) * stepRatio a z) a := by
  have h : HasDerivAt (fun a : ℝ => a * z - a ^ 2 / 2) (z - a) a := by
    refine (((hasDerivAt_id a).mul_const z).sub (((hasDerivAt_id a).pow 2).div_const 2)).congr_deriv ?_
    simp
  exact h.exp.congr_deriv (mul_comm _ _)

/-- The integral with one factor `stepRatio` and one factor `z`. -/
private lemma aux_bound {q a A : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (h : |a| ≤ A) (hA : 1 ≤ A) (t z : ℝ) :
    |(z - a) * (stepRatio a z * base q a z ^ t)| ≤ 2 * env A z ^ (2 + |t|) := by
  have hb := base_rpow_le hq h t z
  have hp := (Real.rpow_pos_of_pos (base_pos hq a z) t).le
  have hz : |z - a| ≤ 2 * env A z := (abs_sub _ _).trans ((add_le_add le_rfl h).trans (abs_le_env hA z))
  have he := env_pos A z
  rw [abs_mul, abs_of_nonneg (mul_nonneg (ratio_pos a z).le hp), Real.rpow_add he, Real.rpow_two]
  calc |z - a| * (stepRatio a z * base q a z ^ t)
      ≤ (2 * env A z) * (env A z * env A z ^ |t|) :=
        mul_le_mul hz (mul_le_mul (ratio_le_env h z) hb hp he.le) (mul_nonneg (ratio_pos a z).le hp) (by positivity)
    _ = _ := by ring

private lemma ratio_mul_integrable {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (a t : ℝ) (n : ℕ) :
    Integrable (fun z => stepRatio a z ^ n * base q a z ^ t) (gaussianReal 0 1) := by
  refine (env_integrable |a| (n + |t|)).mono'
    (((ratio_cont a).pow n).measurable.mul (base_meas q a t)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hp := (Real.rpow_pos_of_pos (base_pos hq a z) t).le
  have h0 := (ratio_pos a z).le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h0 n) hp), Real.rpow_add (env_pos _ _), Real.rpow_natCast]
  exact mul_le_mul (pow_le_pow_left₀ h0 (ratio_le_env le_rfl z) n) (base_rpow_le hq le_rfl t z) hp
    (pow_nonneg (env_pos _ _).le n)

/-- The derivative in the signal. -/
private lemma stepMoment_deriv_signal (a t : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun a => stepMoment a t q) (a * (t * (t - 1)) * (stepMoment a t q
      - 2 * (1 - q) * stepMoment a (t - 1) q + (1 - q) ^ 2 * stepMoment a (t - 2) q)) a := by
  set A := |a| + 1 with hAdef
  have hA : 1 ≤ A := by simp [hAdef]
  have hlt : ∀ y ∈ Set.Ioo (a - 1) (a + 1), |y| ≤ A := fun y hy => by
    have : |y - a| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    calc |y| = |a + (y - a)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hG := ratio_mul_integrable hq a
  have hI : Integrable (fun z => (z - a) * (stepRatio a z * base q a z ^ (t - 1))) (gaussianReal 0 1) :=
    ((env_integrable A (2 + |t - 1|)).const_mul 2).mono'
      ((measurable_id.sub_const a).mul ((ratio_cont a).measurable.mul
        (base_meas q a (t - 1)))).aestronglyMeasurable
      (ae_of_all _ fun z => aux_bound hq (by linarith) hA (t - 1) z)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1) (x₀ := a)
    (s := Set.Ioo (a - 1) (a + 1)) (F := fun y z => base q y z ^ t)
    (F' := fun y z => (t * q) * ((z - y) * (stepRatio y z * base q y z ^ (t - 1))))
    (bound := fun z => |t * q| * (2 * env A z ^ (2 + |t - 1|))) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y => (base_meas q y t).aestronglyMeasurable)
    (base_integrable hq a t) (hI.const_mul _).aestronglyMeasurable
    (ae_of_all _ fun z y hy => ?_) (((env_integrable _ _).const_mul _).const_mul _)
    (ae_of_all _ fun z y hy => ?_)).2
  · refine h.congr_deriv ?_
    -- integration by parts removes the factor `z`
    set g : ℝ → ℝ := fun z => stepRatio a z * base q a z ^ (t - 1) with hg
    have g1 : Integrable g (gaussianReal 0 1) := by simpa using hG (t - 1) 1
    have g2 : Integrable (fun z => z * g z) (gaussianReal 0 1) :=
      (hI.add (g1.const_mul a)).congr (ae_of_all _ fun z => by simp only [Pi.add_apply, hg]; ring)
    have hd : ∀ z, HasDerivAt g (a * g z + a * ((t - 1) * q) * (stepRatio a z ^ 2 * base q a z ^ (t - 2))) z := by
      intro z
      have hb : HasDerivAt (base q a) (q * (a * stepRatio a z)) z :=
        ((ratio_deriv_z a z).const_mul q).const_add (1 - q)
      refine ((ratio_deriv_z a z).mul (hb.rpow_const (p := t - 1)
        (Or.inl (base_pos hq a z).ne'))).congr_deriv ?_
      rw [show t - 1 - 1 = t - 2 by ring]
      simp only [hg]; ring
    have h22 := hG (t - 2) 2
    have hS := integral_id_mul_gaussian hd g1 g2 ((g1.const_mul a).add (h22.const_mul _))
    have e1 : ∫ z, (z - a) * g z ∂(gaussianReal 0 1)
        = a * ((t - 1) * q) * ∫ z, stepRatio a z ^ 2 * base q a z ^ (t - 2) ∂(gaussianReal 0 1) := by
      have : ∀ z, (z - a) * g z = z * g z - a * g z := fun z => by ring
      simp only [this]
      rw [integral_sub g2 (g1.const_mul a), hS, integral_add (g1.const_mul a) (h22.const_mul _),
        integral_const_mul (a * ((t - 1) * q))]
      ring
    have e2 : q ^ 2 * ∫ z, stepRatio a z ^ 2 * base q a z ^ (t - 2) ∂(gaussianReal 0 1)
        = stepMoment a t q - 2 * (1 - q) * stepMoment a (t - 1) q + (1 - q) ^ 2 * stepMoment a (t - 2) q := by
      rw [moment_square_eq a t hq, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have hp := (base_pos hq a z).ne'
      have f1 : base q a z ^ (t - 1) = base q a z ^ (t - 2) * base q a z := by
        rw [← Real.rpow_add_one hp]; congr 1; ring
      have f0 : base q a z ^ t = base q a z ^ (t - 2) * base q a z * base q a z := by
        rw [← f1, ← Real.rpow_add_one hp]; congr 1; ring
      dsimp only
      rw [f0, f1]
      simp only [base]; ring
    rw [integral_const_mul, e1, ← e2]
    ring
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (aux_bound hq (hlt y hy) hA (t - 1) z) (abs_nonneg _)
  · have hb : HasDerivAt (fun y => base q y z) (q * ((z - y) * stepRatio y z)) y :=
      ((ratio_deriv_a y z).const_mul q).const_add (1 - q)
    refine (hb.rpow_const (p := t) (Or.inl (base_pos hq y z).ne')).congr_deriv ?_
    ring

/-! ### Two inequalities for the moments -/

private lemma stepMoment_pos (a t : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 < stepMoment a t q := by
  have h : ∀ z, 0 < base q a z ^ t := fun z => Real.rpow_pos_of_pos (base_pos hq a z) t
  rw [stepMoment_eq, integral_pos_iff_support_of_nonneg (fun z => (h z).le) (base_integrable hq a t)]
  have : (Function.support fun z => base q a z ^ t) = Set.univ :=
    Set.eq_univ_of_forall fun z => (h z).ne'
  rw [this]; simp

private lemma stepMoment_order_one (a : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : stepMoment a 1 q = 1 := by
  have h := mixMoment_unit a 1
  have h1 : ∫ z, stepRatio a z ∂(gaussianReal 0 1) = 1 := by simpa [mixMoment, mixRatio] using h
  have i1 : Integrable (fun z => q * stepRatio a z) (gaussianReal 0 1) := by
    simpa using (ratio_mul_integrable hq a 0 1).const_mul q
  simp only [stepMoment, Real.rpow_one]
  rw [integral_add (integrable_const _) i1, integral_const_mul, h1]
  simp

/-- The moment does not decrease in the rate. -/
private lemma moment_sub_nonneg (a : ℝ) {t q : ℝ} (ht : 1 ≤ t) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    stepMoment a (t - 1) q ≤ stepMoment a t q := by
  have i1 := base_integrable hq a 1
  have h : ∫ z, (base q a z ^ (1 : ℝ) - 1) ∂(gaussianReal 0 1)
      ≤ ∫ z, (base q a z ^ t - base q a z ^ (t - 1)) ∂(gaussianReal 0 1) := by
    refine integral_mono (i1.sub (integrable_const 1))
      ((base_integrable hq a t).sub (base_integrable hq a (t - 1))) fun z => ?_
    have hp := base_pos hq a z
    have e : base q a z ^ t = base q a z ^ (t - 1) * base q a z := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    dsimp only
    rw [e, Real.rpow_one]
    rcases le_total 1 (base q a z) with h | h
    · nlinarith [Real.one_le_rpow h (by linarith : 0 ≤ t - 1)]
    · nlinarith [Real.rpow_le_one hp.le h (by linarith : 0 ≤ t - 1)]
  rw [integral_sub i1 (integrable_const 1), integral_sub (base_integrable hq a t)
    (base_integrable hq a (t - 1)), ← stepMoment_eq, ← stepMoment_eq, ← stepMoment_eq,
    stepMoment_order_one a hq] at h
  simp at h
  linarith

/-- The integral of the squared posterior weight, with one more negative power. -/
private lemma moment_square_nonneg (a t : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ stepMoment a t q - 2 * (1 - q) * stepMoment a (t - 1) q + (1 - q) ^ 2 * stepMoment a (t - 2) q := by
  rw [moment_square_eq a t hq]
  refine integral_nonneg fun z => ?_
  have hp := base_pos hq a z
  have f1 : base q a z ^ (t - 1) = base q a z ^ (t - 2) * base q a z := by
    rw [← Real.rpow_add_one hp.ne']; congr 1; ring
  have f0 : base q a z ^ t = base q a z ^ (t - 2) * base q a z * base q a z := by
    rw [← f1, ← Real.rpow_add_one hp.ne']; congr 1; ring
  simp only [Pi.zero_apply]
  rw [f0, f1]
  have := mul_nonneg (Real.rpow_pos_of_pos hp (t - 2)).le (sq_nonneg (base q a z - (1 - q)))
  nlinarith [this]

/-- Chebyshev's association inequality for the squared posterior weight and `1 - 1 / L`. -/
private lemma moment_cov_nonneg (a t : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (stepMoment a t q - 2 * (1 - q) * stepMoment a (t - 1) q + (1 - q) ^ 2 * stepMoment a (t - 2) q)
          * stepMoment a (t - 1) q
        - (stepMoment a (t - 1) q - 2 * (1 - q) * stepMoment a (t - 2) q
          + (1 - q) ^ 2 * stepMoment a (t - 3) q) * stepMoment a t q := by
  have m0 := stepMoment_pos a t hq
  have hp1 : 0 ≤ 1 - q := by linarith [hq.2]
  set y := stepMoment a (t - 1) q / stepMoment a t q with hy
  have hle : ∀ z, 1 - q ≤ base q a z := fun z => by
    rw [base]; linarith [mul_nonneg hq.1 (ratio_pos a z).le]
  have hy1 : (1 - q) * y ≤ 1 := by
    rw [hy, ← mul_div_assoc, div_le_one m0, stepMoment_eq, stepMoment_eq, ← integral_const_mul]
    refine integral_mono ((base_integrable hq a (t - 1)).const_mul _) (base_integrable hq a t) fun z => ?_
    have hp := base_pos hq a z
    have e : base q a z ^ t = base q a z ^ (t - 1) * base q a z := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    dsimp only
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left (hle z) (Real.rpow_pos_of_pos hp _).le
  have key : 0 ≤ ∫ z, ((2 * y ^ 2 - (1 - q) * y ^ 3) * base q a z ^ t
      + ((1 - q) * y ^ 2 - 4 * y) * base q a z ^ (t - 1) + (2 + (1 - q) * y) * base q a z ^ (t - 2)
      + (-(1 - q)) * base q a z ^ (t - 3)) ∂(gaussianReal 0 1) := by
    refine integral_nonneg fun z => ?_
    have hp := base_pos hq a z
    have f2 : base q a z ^ (t - 2) = base q a z ^ (t - 3) * base q a z := by
      rw [← Real.rpow_add_one hp.ne']; congr 1; ring
    have f1 : base q a z ^ (t - 1) = base q a z ^ (t - 3) * base q a z * base q a z := by
      rw [← f2, ← Real.rpow_add_one hp.ne']; congr 1; ring
    have f0 : base q a z ^ t = base q a z ^ (t - 3) * base q a z * base q a z * base q a z := by
      rw [← f1, ← Real.rpow_add_one hp.ne']; congr 1; ring
    simp only [Pi.zero_apply]
    rw [f0, f1, f2]
    have h2 : 0 ≤ (1 - (1 - q) * y) * base q a z + (base q a z - (1 - q)) :=
      add_nonneg (mul_nonneg (by linarith) hp.le) (by linarith [hle z])
    have := mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hp (t - 3)).le
      (sq_nonneg (y * base q a z - 1))) h2
    refine this.trans (le_of_eq ?_)
    ring
  rw [← moment_comb a t hq] at key
  have h3 := mul_nonneg (mul_nonneg hp1 m0.le) key
  refine h3.trans (le_of_eq ?_)
  rw [hy]
  field_simp
  ring

/-! ### The auxiliary function and its derivatives -/

/-- The moment of the order `α - k`. -/
private noncomputable def mo (α : ℝ) (k : ℕ) (q a : ℝ) : ℝ := stepMoment a (α - k) q

private lemma mo_dq (α : ℝ) (k : ℕ) (a : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => mo α k q a) ((α - k) / q * (mo α k q a - mo α (k + 1) q a)) q := by
  have h := stepMoment_deriv_rate a (α - k) hq
  rw [show α - (k : ℝ) - 1 = α - ((k + 1 : ℕ) : ℝ) by push_cast; ring] at h
  exact h

private lemma mo_da (α : ℝ) (k : ℕ) (a : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun a => mo α k q a) (a * ((α - k) * (α - k - 1)) * (mo α k q a
      - 2 * (1 - q) * mo α (k + 1) q a + (1 - q) ^ 2 * mo α (k + 2) q a)) a := by
  have h := stepMoment_deriv_signal a (α - k) hq
  rw [show stepMoment a (α - k - 1) q = mo α (k + 1) q a by
      rw [mo]; congr 1; push_cast; ring,
    show stepMoment a (α - k - 2) q = mo α (k + 2) q a by rw [mo]; congr 1; push_cast; ring] at h
  exact h

private lemma mo_pos (α : ℝ) (k : ℕ) (a : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 < mo α k q a :=
  stepMoment_pos a _ hq

private lemma mo_cont (α : ℝ) (k : ℕ) :
    ContinuousOn (fun x : ℝ × ℝ => mo α k x.1 x.2) (Set.Icc 0 1 ×ˢ Set.univ) := stepMoment_cont _

/-- With `M = mo α 0` and `s = a ^ 2`: this is `s * M_s - q * M_q`. -/
private noncomputable def auxP (α q a : ℝ) : ℝ :=
  a ^ 2 * (α * (α - 1) / 2 * (mo α 0 q a - 2 * (1 - q) * mo α 1 q a + (1 - q) ^ 2 * mo α 2 q a))
    - α * (mo α 0 q a - mo α 1 q a)

/-- With `F = log M`: this is `F + s * F_s - q * F_q`. The theorem follows if it is at least zero. -/
private noncomputable def auxH (α q a : ℝ) : ℝ := Real.log (mo α 0 q a) + auxP α q a / mo α 0 q a

/-- The derivative of `auxP` in the rate, as a function of the rate and four moments. -/
private noncomputable def dP (α a q m₀ m₁ m₂ m₃ : ℝ) : ℝ :=
  (a ^ 2 * (α * (α - 1) / 2) * (α * (m₀ - m₁) + 2 * q * m₁ - 2 * (1 - q) * (α - 1) * (m₁ - m₂)
      - 2 * (1 - q) * q * m₂ + (1 - q) ^ 2 * (α - 2) * (m₂ - m₃))
    - α * (α * (m₀ - m₁) - (α - 1) * (m₁ - m₂))) / q

/-- The numerator of the derivative of `auxH` in the rate. -/
private noncomputable def numT (α a q m₀ m₁ m₂ m₃ : ℝ) : ℝ :=
  (α / q * (m₀ - m₁) + dP α a q m₀ m₁ m₂ m₃) * m₀
    - (a ^ 2 * (α * (α - 1) / 2 * (m₀ - 2 * (1 - q) * m₁ + (1 - q) ^ 2 * m₂)) - α * (m₀ - m₁))
      * (α / q * (m₀ - m₁))

/-- The derivative of `dP`, multiplied by `q ^ 2`. -/
private noncomputable def ddP (α a q m₀ m₁ m₂ m₃ m₄ : ℝ) : ℝ :=
  a ^ 2 * (α * (α - 1) / 2) * (α * (α * (m₀ - m₁) - (α - 1) * (m₁ - m₂))
      + 2 * q * m₁ + 2 * q * ((α - 1) * (m₁ - m₂)) + 2 * q * (α - 1) * (m₁ - m₂)
      - 2 * (1 - q) * (α - 1) * ((α - 1) * (m₁ - m₂) - (α - 2) * (m₂ - m₃))
      - (2 - 4 * q) * q * m₂ - 2 * (1 - q) * q * ((α - 2) * (m₂ - m₃))
      - 2 * q * (1 - q) * (α - 2) * (m₂ - m₃)
      + (1 - q) ^ 2 * (α - 2) * ((α - 2) * (m₂ - m₃) - (α - 3) * (m₃ - m₄)))
    - α * (α * (α * (m₀ - m₁) - (α - 1) * (m₁ - m₂))
      - (α - 1) * ((α - 1) * (m₁ - m₂) - (α - 2) * (m₂ - m₃)))
    - q * dP α a q m₀ m₁ m₂ m₃

/-- The derivative of `numT` in the rate. -/
private noncomputable def dT (α a q m₀ m₁ m₂ m₃ m₄ : ℝ) : ℝ :=
  ((α * (α * (m₀ - m₁) - (α - 1) * (m₁ - m₂)) - α * (m₀ - m₁)) / q ^ 2
      + ddP α a q m₀ m₁ m₂ m₃ m₄ / q ^ 2) * m₀
    + (α / q * (m₀ - m₁)) ^ 2
    - (a ^ 2 * (α * (α - 1) / 2 * (m₀ - 2 * (1 - q) * m₁ + (1 - q) ^ 2 * m₂)) - α * (m₀ - m₁))
      * ((α * (α * (m₀ - m₁) - (α - 1) * (m₁ - m₂)) - α * (m₀ - m₁)) / q ^ 2)

/-- The numerator of the derivative of `auxH` in the signal. -/
private noncomputable def numA (α a q m₀ m₁ m₂ m₃ m₄ : ℝ) : ℝ :=
  (4 * a * (α * (α - 1) / 2 * (m₀ - 2 * (1 - q) * m₁ + (1 - q) ^ 2 * m₂))
      + a ^ 2 * (α * (α - 1) / 2 * (a * (α * (α - 1)) * (m₀ - 2 * (1 - q) * m₁ + (1 - q) ^ 2 * m₂)
        - 2 * (1 - q) * (a * ((α - 1) * (α - 2)) * (m₁ - 2 * (1 - q) * m₂ + (1 - q) ^ 2 * m₃))
        + (1 - q) ^ 2 * (a * ((α - 2) * (α - 3)) * (m₂ - 2 * (1 - q) * m₃ + (1 - q) ^ 2 * m₄))))
      - α * (a * (α * (α - 1)) * (m₀ - 2 * (1 - q) * m₁ + (1 - q) ^ 2 * m₂)
        - a * ((α - 1) * (α - 2)) * (m₁ - 2 * (1 - q) * m₂ + (1 - q) ^ 2 * m₃))) * m₀
    - (a ^ 2 * (α * (α - 1) / 2 * (m₀ - 2 * (1 - q) * m₁ + (1 - q) ^ 2 * m₂)) - α * (m₀ - m₁))
      * (a * (α * (α - 1)) * (m₀ - 2 * (1 - q) * m₁ + (1 - q) ^ 2 * m₂))

private lemma auxP_dq (α a : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => auxP α q a) (dP α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a)) q := by
  have h0 := mo_dq α 0 a hq
  have h1 := mo_dq α 1 a hq
  have h2 := mo_dq α 2 a hq
  have hp : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := (hasDerivAt_id q).const_sub 1
  have h := ((((h0.sub ((hp.const_mul 2).mul h1)).add ((hp.pow 2).mul h2)).const_mul
    (α * (α - 1) / 2)).const_mul (a ^ 2)).sub ((h0.sub h1).const_mul α)
  refine h.congr_deriv ?_
  have hq0 := hq.1.ne'
  simp only [dP, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, Nat.reduceAdd, Pi.pow_apply]
  field_simp
  ring

private lemma auxH_dq (α a : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => auxH α q a)
      (numT α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a) / mo α 0 q a ^ 2) q := by
  have h0 := mo_dq α 0 a hq
  have hm := (mo_pos α 0 a (icc_of_ioo hq)).ne'
  refine ((h0.log hm).add ((auxP_dq α a hq).div h0 hm)).congr_deriv ?_
  have hq0 := hq.1.ne'
  simp only [numT, auxP, Nat.cast_zero, zero_add, sub_zero]
  field_simp
  ring

private lemma numT_dq (α a : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => numT α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a))
      (dT α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a) (mo α 4 q a)) q := by
  have h0 := mo_dq α 0 a hq
  have h1 := mo_dq α 1 a hq
  have h2 := mo_dq α 2 a hq
  have h3 := mo_dq α 3 a hq
  have hq0 := hq.1.ne'
  have hi := hasDerivAt_id q
  have hp : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := hi.const_sub 1
  have hM : HasDerivAt (fun q => α / q * (mo α 0 q a - mo α 1 q a))
      ((α * (α * (mo α 0 q a - mo α 1 q a) - (α - 1) * (mo α 1 q a - mo α 2 q a))
        - α * (mo α 0 q a - mo α 1 q a)) / q ^ 2) q := by
    refine (((hasDerivAt_const q α).div hi hq0).mul (h0.sub h1)).congr_deriv ?_
    simp only [id, Nat.cast_zero, Nat.cast_one, zero_add, Nat.reduceAdd, Pi.sub_apply, Pi.div_apply]
    field_simp
    ring
  have hD : HasDerivAt (fun q => dP α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a))
      (ddP α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a) (mo α 4 q a) / q ^ 2) q := by
    have e := ((((((((h0.sub h1).const_mul α).add ((hi.const_mul 2).mul h1)).sub
      (((hp.const_mul 2).mul_const (α - 1)).mul (h1.sub h2))).sub
      (((hp.const_mul 2).mul hi).mul h2)).add
      (((hp.pow 2).mul_const (α - 2)).mul (h2.sub h3))).const_mul (a ^ 2 * (α * (α - 1) / 2))).sub
      ((((h0.sub h1).const_mul α).sub ((h1.sub h2).const_mul (α - 1))).const_mul α)).div hi hq0
    refine e.congr_deriv ?_
    simp only [ddP, dP, id, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, Nat.reduceAdd,
      Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  refine (((hM.add hD).mul h0).sub ((auxP_dq α a hq).mul hM)).congr_deriv ?_
  simp only [dT, auxP, Nat.cast_zero, zero_add, sub_zero, Pi.add_apply]
  ring

private lemma auxH_da (α a : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun a => auxH α q a)
      (numA α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a) (mo α 4 q a) / mo α 0 q a ^ 2) a := by
  have h0 := mo_da α 0 a hq
  have h1 := mo_da α 1 a hq
  have h2 := mo_da α 2 a hq
  have hm := (mo_pos α 0 a hq).ne'
  have hP := (((hasDerivAt_id a).pow 2).mul (((h0.sub (h1.const_mul (2 * (1 - q)))).add
    (h2.const_mul ((1 - q) ^ 2))).const_mul (α * (α - 1) / 2))).sub ((h0.sub h1).const_mul α)
  refine ((h0.log hm).add (hP.div h0 hm)).congr_deriv ?_
  simp only [numA, id, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, Nat.reduceAdd, sub_zero,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

/-- The equation for `auxH`, as an identity of rational functions. -/
private lemma aux_identity (α a m₀ m₁ m₂ m₃ m₄ : ℝ) {q : ℝ} (hq : q ≠ 0) :
    numA α a q m₀ m₁ m₂ m₃ m₄ = 2 * a * (q ^ 2 * (1 - q) ^ 2 / 2 * dT α a q m₀ m₁ m₂ m₃ m₄
      + (α - 1) * q ^ 2 * (1 - q) * numT α a q m₀ m₁ m₂ m₃
      + ((1 - q ^ 2) / 2 * (m₀ * (α * (α * (m₀ - m₁) - (α - 1) * (m₁ - m₂)) - α * (m₀ - m₁))
          - (α * (m₀ - m₁)) ^ 2)
        + q * (1 - q) * (α * (m₀ - m₁)) ^ 2 + (α - 1) * q ^ 2 * (α * (m₀ - m₁)) * m₀)) := by
  simp only [numA, dT, numT, ddP, dP]
  field_simp
  ring

/-- `numT` by the mixed derivative and the second derivative of the logarithm. -/
private lemma numT_eq (α a m₀ m₁ m₂ m₃ : ℝ) {q : ℝ} (hq : q ≠ 0) :
    q * numT α a q m₀ m₁ m₂ m₃ = a ^ 2 * (α * (α - 1) / 2) *
        (2 * (m₁ - 2 * (1 - q) * m₂ + (1 - q) ^ 2 * m₃) * m₀
          + α * ((m₀ - 2 * (1 - q) * m₁ + (1 - q) ^ 2 * m₂) * m₁
            - (m₁ - 2 * (1 - q) * m₂ + (1 - q) ^ 2 * m₃) * m₀))
      - (m₀ * (α * (α * (m₀ - m₁) - (α - 1) * (m₁ - m₂)) - α * (m₀ - m₁)) - (α * (m₀ - m₁)) ^ 2) := by
  simp only [numT, dP]
  field_simp
  ring

/-! ### The minimum principle -/

/-- The second derivative at a local minimum. -/
private lemma second_deriv_nonneg {f g : ℝ → ℝ} {d x : ℝ} (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y)
    (hg : HasDerivAt g d x) (hmin : IsLocalMin f x) : 0 ≤ d := by
  by_contra hd
  have e1 : deriv f =ᶠ[𝓝 x] g := hf.mono fun y hy => hy.deriv
  have e2 : deriv (deriv f) x = d := by rw [e1.deriv_eq, hg.deriv]
  have hmax := isLocalMax_of_deriv_deriv_neg (by rw [e2]; exact not_le.1 hd) hmin.deriv_eq_zero
    hf.self_of_nhds.continuousAt
  have hc : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmin, hmax] with y h1 h2 using le_antisymm h2 h1
  have e3 : deriv f =ᶠ[𝓝 x] fun _ => 0 := by
    have := hc.deriv
    simpa using this
  rw [e3.deriv_eq, deriv_const] at e2
  exact hd e2.le

/-- The derivative at the right end of an interval on which the end is a minimum. -/
private lemma deriv_nonpos_of_right_min {f : ℝ → ℝ} {d x : ℝ} (hx : 0 < x) (hf : HasDerivAt f d x)
    (hmin : ∀ y ∈ Set.Icc 0 x, f x ≤ f y) : d ≤ 0 := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Iio x) (by simp)).1 hf.hasDerivWithinAt
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT hx] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith [hmin y ⟨hy.1.le, hy.2.le⟩]) (by linarith [hy.2])

/-- At a critical point in the rate with a second derivative that is not negative, the derivative of
`auxH` in the signal is not negative. -/
private lemma numA_nonneg {α a q : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hT : numT α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a) = 0)
    (hdT : 0 ≤ dT α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a) (mo α 4 q a)) :
    0 ≤ numA α a q (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a) (mo α 4 q a) := by
  have hI := icc_of_ioo hq
  have m0 := mo_pos α 0 a hI
  have e0 : stepMoment a α q = mo α 0 q a := by simp [mo]
  have e1 : stepMoment a (α - 1) q = mo α 1 q a := by simp [mo]
  have e2 : stepMoment a (α - 2) q = mo α 2 q a := by simp [mo]
  have e2' : stepMoment a (α - 1 - 1) q = mo α 2 q a := by rw [← e2]; congr 1; ring
  have e3 : stepMoment a (α - 3) q = mo α 3 q a := by simp [mo]
  have e3' : stepMoment a (α - 1 - 2) q = mo α 3 q a := by rw [← e3]; congr 1; ring
  have h1 := moment_sub_nonneg a hα hI
  have h2 := moment_square_nonneg a (α - 1) hI
  have h3 := moment_cov_nonneg a α hI
  rw [e0, e1] at h1
  rw [e1, e2', e3'] at h2
  rw [e0, e1, e2, e3] at h3
  have hn := numT_eq α a (mo α 0 q a) (mo α 1 q a) (mo α 2 q a) (mo α 3 q a) hq.1.ne'
  rw [hT, mul_zero] at hn
  rw [aux_identity α a _ _ _ _ _ hq.1.ne', hT]
  have hα1 : 0 ≤ α - 1 := by linarith
  have hα0 : 0 ≤ α := by linarith
  have hq1 : 0 ≤ 1 - q := by linarith [hq.2]
  have hq0 := hq.1.le
  have hd : 0 ≤ mo α 0 q a - mo α 1 q a := by linarith
  have hL : 0 ≤ mo α 0 q a * (α * (α * (mo α 0 q a - mo α 1 q a) - (α - 1) * (mo α 1 q a - mo α 2 q a))
      - α * (mo α 0 q a - mo α 1 q a)) - (α * (mo α 0 q a - mo α 1 q a)) ^ 2 := by
    have : 0 ≤ a ^ 2 * (α * (α - 1) / 2) *
        (2 * (mo α 1 q a - 2 * (1 - q) * mo α 2 q a + (1 - q) ^ 2 * mo α 3 q a) * mo α 0 q a
          + α * ((mo α 0 q a - 2 * (1 - q) * mo α 1 q a + (1 - q) ^ 2 * mo α 2 q a) * mo α 1 q a
            - (mo α 1 q a - 2 * (1 - q) * mo α 2 q a + (1 - q) ^ 2 * mo α 3 q a) * mo α 0 q a)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (mul_nonneg two_pos.le h2) m0.le)
        (mul_nonneg hα0 h3))
    linarith
  have hq2 : 0 ≤ 1 - q ^ 2 := by nlinarith
  rw [mul_zero, add_zero]
  have t1 := mul_nonneg (by positivity : 0 ≤ q ^ 2 * (1 - q) ^ 2 / 2) hdT
  have t2 := mul_nonneg (by positivity : 0 ≤ (1 - q ^ 2) / 2) hL
  have t3 : 0 ≤ q * (1 - q) * (α * (mo α 0 q a - mo α 1 q a)) ^ 2 := by positivity
  have t4 : 0 ≤ (α - 1) * q ^ 2 * (α * (mo α 0 q a - mo α 1 q a)) * mo α 0 q a :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hα0 hd)) m0.le
  exact mul_nonneg (by positivity) (add_nonneg t1 (add_nonneg (add_nonneg t2 t3) t4))

private lemma auxH_zero_rate (α a : ℝ) : auxH α 0 a = 0 := by
  simp only [auxH, auxP, mo, stepMoment_zero, Real.log_one]; ring

private lemma auxH_zero_signal (α q : ℝ) : auxH α q 0 = 0 := by
  simp only [auxH, auxP, mo, stepMoment_zero_noise, Real.log_one]; ring

private lemma stepMoment_rate_one (a t : ℝ) : stepMoment a t 1 = Real.exp (a ^ 2 * (t ^ 2 - t) / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * a)
  simp only [mgf, id] at h
  have e : ∀ z, (1 - 1 + 1 * stepRatio a z) ^ t = Real.exp (-(t * a ^ 2 / 2)) * Real.exp (t * a * z) := fun z => by
    rw [sub_self, zero_add, one_mul, stepRatio, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  simp only [stepMoment, e]
  rw [integral_const_mul, h, ← Real.exp_add]
  congr 1; push_cast; ring

private lemma auxH_rate_one {α : ℝ} (hα : 0 ≤ α) (a : ℝ) : 0 ≤ auxH α 1 a := by
  have h0 : mo α 0 1 a = Real.exp (a ^ 2 * (α ^ 2 - α) / 2) := by simp [mo, stepMoment_rate_one]
  have h1 : mo α 1 1 a = Real.exp (a ^ 2 * (α ^ 2 - α) / 2) * Real.exp (-(a ^ 2 * (α - 1))) := by
    rw [mo, stepMoment_rate_one, ← Real.exp_add]; congr 1; push_cast; ring
  have e : auxH α 1 a = α * (a ^ 2 * (α - 1) - 1 + Real.exp (-(a ^ 2 * (α - 1)))) := by
    have := (Real.exp_pos (a ^ 2 * (α ^ 2 - α) / 2)).ne'
    rw [auxH, auxP, h0, h1, Real.log_exp]
    field_simp
    ring
  rw [e]
  exact mul_nonneg hα (by linarith [Real.add_one_le_exp (-(a ^ 2 * (α - 1)))])

/-- The minimum principle: `auxH` is not negative. -/
private lemma auxH_nonneg {α a q : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ auxH α q a := by
  rcases ha.eq_or_lt with rfl | ha
  · exact (auxH_zero_signal α q).ge
  by_contra hneg
  rw [not_le] at hneg
  -- a small linear term makes the minimum strict in the signal
  set δ := -auxH α q a / (2 * a) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hval : auxH α q a + δ * a < 0 := by
    have : δ * a = -auxH α q a / 2 := by rw [hδ]; field_simp
    linarith
  have hc : ContinuousOn (fun x : ℝ × ℝ => auxH α x.1 x.2 + δ * x.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 a) := by
    have hm : ∀ k, ContinuousOn (fun x : ℝ × ℝ => mo α k x.1 x.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 a) :=
      fun k => (mo_cont α k).mono (Set.prod_mono le_rfl (Set.subset_univ _))
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    have hne : ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 a, mo α 0 x.1 x.2 ≠ 0 :=
      fun x hx => (mo_pos α 0 x.2 hx.1).ne'
    unfold auxH auxP
    exact ((h0.log hne).add (ContinuousOn.div (by fun_prop) h0 hne)).add (by fun_prop)
  obtain ⟨⟨q₀, a₀⟩, hx, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(q, a), hq, ha.le, le_rfl⟩ hc
  have hlt : auxH α q₀ a₀ + δ * a₀ < 0 := (hmin (Set.mk_mem_prod hq ⟨ha.le, le_rfl⟩)).trans_lt hval
  obtain ⟨hq₀, ha₀⟩ := hx
  dsimp only at hq₀ ha₀
  have hδa : 0 ≤ δ * a₀ := mul_nonneg hδ0.le ha₀.1
  -- the minimum is not on the boundary
  have h1 : q₀ ≠ 0 := by rintro rfl; rw [auxH_zero_rate] at hlt; linarith
  have h2 : q₀ ≠ 1 := by rintro rfl; linarith [auxH_rate_one (by linarith : 0 ≤ α) a₀]
  have h3 : a₀ ≠ 0 := by rintro rfl; rw [auxH_zero_signal] at hlt; linarith
  have hqo : q₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hq₀.1 h1.symm, lt_of_le_of_ne hq₀.2 h2⟩
  have hao : 0 < a₀ := lt_of_le_of_ne ha₀.1 h3.symm
  have hloc : IsLocalMin (fun q => auxH α q a₀) q₀ := by
    filter_upwards [Ioo_mem_nhds hqo.1 hqo.2] with y hy
    have := hmin (Set.mk_mem_prod (icc_of_ioo hy) ha₀)
    simp only [Set.mem_ofPred_eq] at this
    linarith
  have m0 := mo_pos α 0 a₀ hq₀
  have hT : numT α a₀ q₀ (mo α 0 q₀ a₀) (mo α 1 q₀ a₀) (mo α 2 q₀ a₀) (mo α 3 q₀ a₀) = 0 := by
    have := hloc.hasDerivAt_eq_zero (auxH_dq α a₀ hqo)
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h (pow_ne_zero 2 m0.ne')
  have hdT : 0 ≤ dT α a₀ q₀ (mo α 0 q₀ a₀) (mo α 1 q₀ a₀) (mo α 2 q₀ a₀) (mo α 3 q₀ a₀) (mo α 4 q₀ a₀) := by
    have hD := (numT_dq α a₀ hqo).div ((mo_dq α 0 a₀ hqo).pow 2) (pow_ne_zero 2 m0.ne')
    have h := second_deriv_nonneg (f := fun q => auxH α q a₀)
      (by filter_upwards [Ioo_mem_nhds hqo.1 hqo.2] with y hy using auxH_dq α a₀ hy) hD hloc
    simp only [Pi.pow_apply] at h
    rw [hT, zero_mul, sub_zero] at h
    have h' := mul_nonneg h (by positivity : 0 ≤ (mo α 0 q₀ a₀ ^ 2) ^ 2)
    rw [div_mul_cancel₀ _ (by positivity)] at h'
    exact nonneg_of_mul_nonneg_left h' (pow_pos m0 2)
  have hA := numA_nonneg hα hao.le hqo hT hdT
  have hda := (auxH_da α a₀ hq₀).add ((hasDerivAt_id a₀).const_mul δ)
  have := deriv_nonpos_of_right_min hao hda fun y hy =>
    hmin (Set.mk_mem_prod hq₀ ⟨hy.1, hy.2.trans ha₀.2⟩)
  have : 0 ≤ numA α a₀ q₀ (mo α 0 q₀ a₀) (mo α 1 q₀ a₀) (mo α 2 q₀ a₀) (mo α 3 q₀ a₀) (mo α 4 q₀ a₀)
      / mo α 0 q₀ a₀ ^ 2 := by positivity
  linarith

/-! ### The path in the ratio -/

/-- The derivative of the moment along a curve in the plane of the rate and the signal. -/
private lemma mo_curve (α : ℝ) {u v : ℝ → ℝ} {u' v' x : ℝ} (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x)
    (hx : u x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => mo α 0 (u y) (v y))
      (u' * (α / u x * (mo α 0 (u x) (v x) - mo α 1 (u x) (v x)))
        + v' * (v x * (α * (α - 1)) * (mo α 0 (u x) (v x) - 2 * (1 - u x) * mo α 1 (u x) (v x)
          + (1 - u x) ^ 2 * mo α 2 (u x) (v x)))) x := by
  set D₁ : ℝ → ℝ → ℝ := fun q a => α / q * (mo α 0 q a - mo α 1 q a) with hD₁
  set D₂ : ℝ → ℝ → ℝ := fun q a => a * (α * (α - 1)) * (mo α 0 q a - 2 * (1 - q) * mo α 1 q a
    + (1 - q) ^ 2 * mo α 2 q a) with hD₂
  have hU : ∀ᶠ p : ℝ × ℝ in 𝓝 (u x, v x), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    continuous_fst.continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2)
  have hm : ∀ k, ContinuousAt (fun p : ℝ × ℝ => mo α k p.1 p.2) (u x, v x) := fun k =>
    (mo_cont α k).continuousAt (prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) univ_mem)
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have c1 : ContinuousAt (fun p : ℝ × ℝ => D₁ p.1 p.2) (u x, v x) :=
    (continuousAt_const.div continuousAt_fst hx.1.ne').mul (h0.sub h1)
  have c2 : ContinuousAt (fun p : ℝ × ℝ => D₂ p.1 p.2) (u x, v x) := by
    simp only [hD₂]; fun_prop
  have hS := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (u x, v x)) (f := fun q a => mo α 0 q a)
    (f₁ := fun q a => ContinuousLinearMap.toSpanSingleton ℝ (D₁ q a))
    (f₂ := fun q a => ContinuousLinearMap.toSpanSingleton ℝ (D₂ q a))
    (by
      filter_upwards [hU] with p hp
      have h := (mo_dq α 0 p.2 hp).hasFDerivAt
      simpa [hD₁, Function.HasUncurry.uncurry] using h)
    (by
      filter_upwards [hU] with p hp
      have h := (mo_da α 0 p.2 (icc_of_ioo hp)).hasFDerivAt
      simpa [hD₂, Function.HasUncurry.uncurry] using h)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp c1)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp c2)
  have h := hS.hasFDerivAt.comp_hasDerivAt x (hu.prodMk hv)
  refine h.congr_deriv ?_
  simp [Function.HasUncurry.uncurry, hD₁, hD₂]

/-- `r ↦ log (moment at the ratio r) / r` does not increase. -/
private lemma log_moment_div_antitone {a q α r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) (hq : 0 < q) (hrq : r * q ≤ 1)
    (hα : 1 ≤ α) :
    Real.log (mo α 0 (r * q) (a / √r)) / r ≤ Real.log (mo α 0 (1 * q) (a / √1)) / 1 := by
  have hmem : ∀ x ∈ Set.Icc 1 r, x * q ∈ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨mul_nonneg (by linarith [hx.1]) hq.le, (mul_le_mul_of_nonneg_right hx.2 hq.le).trans hrq⟩
  have hc : ContinuousOn (fun x => Real.log (mo α 0 (x * q) (a / √x)) / x) (Set.Icc 1 r) := by
    have hcurve : ContinuousOn (fun x : ℝ => (x * q, a / √x)) (Set.Icc 1 r) := by
      refine ContinuousOn.prodMk (by fun_prop) (continuousOn_const.div (by fun_prop) fun x hx => ?_)
      exact (Real.sqrt_pos.2 (by linarith [hx.1])).ne'
    have hm := (mo_cont α 0).comp hcurve fun x hx => ⟨hmem x hx, Set.mem_univ _⟩
    exact (ContinuousOn.log hm fun x hx => (mo_pos α 0 _ (hmem x hx)).ne').div continuousOn_id
      fun x hx => (lt_of_lt_of_le one_pos hx.1).ne'
  have hanti : AntitoneOn (fun x => Real.log (mo α 0 (x * q) (a / √x)) / x) (Set.Icc 1 r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 r) hc
      (f' := fun x => -(auxH α (x * q) (a / √x) / x ^ 2)) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hs : 0 < √x := Real.sqrt_pos.2 hx0
      have hxq : x * q ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨mul_pos hx0 hq, (mul_lt_mul_of_pos_right hx.2 hq).trans_le hrq⟩
      have hu : HasDerivAt (fun x : ℝ => x * q) q x := by simpa using (hasDerivAt_id x).mul_const q
      have hv : HasDerivAt (fun x : ℝ => a / √x) (-(a / √x) / (2 * x)) x := by
        refine ((hasDerivAt_const x a).div (Real.hasDerivAt_sqrt hx0.ne') hs.ne').congr_deriv ?_
        have e : x = √x ^ 2 := (Real.sq_sqrt hx0.le).symm
        rw [zero_mul, zero_sub]
        conv_rhs => rw [e]
        rw [Real.sqrt_sq hs.le]
        field_simp
      have hm := (mo_pos α 0 (a / √x) (icc_of_ioo hxq)).ne'
      refine (((mo_curve α hu hv hxq).log hm).div (hasDerivAt_id x) hx0.ne').congr_deriv ?_
        |>.hasDerivWithinAt
      simp only [auxH, auxP, id]
      generalize a / √x = b at *
      field_simp
      ring
    · rw [interior_Icc]
      intro x hx
      have hx' := Set.Ioo_subset_Icc_self hx
      have := auxH_nonneg hα (div_nonneg ha (Real.sqrt_nonneg x)) (hmem x hx')
      have : 0 ≤ auxH α (x * q) (a / √x) / x ^ 2 := by positivity
      linarith
  exact hanti ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr

/-! ### The theorems -/

/-- **A fixed number of epochs, real ratio.** One step with the sampling rate `r q` and the noise `√r σ` (signal `a / √r`) has a
Rényi moment that is at most the real power `r` of the Rényi moment of one step with the sampling rate `q` and the noise `σ`
(signal `a`). -/
theorem stepMoment_fixed_epochs_real {a q α : ℝ} {r : ℝ} (hr : 1 ≤ r) (hq : 0 ≤ q) (hrq : r * q ≤ 1) (hα : 1 ≤ α) :
    stepMoment (a / Real.sqrt r) α (r * q) ≤ stepMoment a α q ^ r := by
  have hr0 : 0 < r := by linarith
  rcases hq.eq_or_lt with rfl | hq'
  · rw [mul_zero, stepMoment_zero, stepMoment_zero, Real.one_rpow]
  have hq1 : q ≤ 1 := by nlinarith
  have h := log_moment_div_antitone (abs_nonneg a) hr hq' hrq hα
  have e0 : ∀ q a, mo α 0 q a = stepMoment a α q := fun q a => by simp [mo]
  have e1 : |a| / √r = |a / √r| := by rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg r)]
  rw [e0, e0, e1, stepMoment_abs, Real.sqrt_one, div_one, div_one, one_mul, stepMoment_abs,
    div_le_iff₀ hr0] at h
  have p1 := stepMoment_pos (a / √r) α ⟨by positivity, hrq⟩
  have p2 := stepMoment_pos a α ⟨hq, hq1⟩
  rw [Real.rpow_def_of_pos p2, ← Real.exp_log p1]
  exact Real.exp_le_exp.2 h

/-- **The reversed inequality for a ratio of at most one.** -/
theorem stepMoment_fixed_epochs_real_le_one {a q α : ℝ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hα : 1 ≤ α) : stepMoment a α q ^ r ≤ stepMoment (a / Real.sqrt r) α (r * q) := by
  have hs : √r ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
  have h := stepMoment_fixed_epochs_real (a := a / √r) (q := r * q) (α := α) (r := r⁻¹)
    ((one_le_inv₀ hr0).2 hr) (by positivity) (by rwa [inv_mul_cancel_left₀ hr0.ne']) hα
  have e : a / √r / √(r⁻¹) = a := by rw [Real.sqrt_inv]; field_simp
  rw [inv_mul_cancel_left₀ hr0.ne', e] at h
  have hn := stepMoment_nonneg (a / √r) α (r := r * q) ⟨by positivity, by nlinarith⟩
  calc stepMoment a α q ^ r ≤ (stepMoment (a / √r) α (r * q) ^ r⁻¹) ^ r :=
        Real.rpow_le_rpow (stepMoment_nonneg a α ⟨hq, hq1⟩) h hr0.le
    _ = _ := by rw [← Real.rpow_mul hn, inv_mul_cancel₀ hr0.ne', Real.rpow_one]

/-- **Two pairs of settings with the same number of epochs.** The numbers of steps `T₁` and `T₂` are natural numbers with
`T₁ q₁ = T₂ q₂`, and the squared signals satisfy `a₂ ^ 2 T₁ = a₁ ^ 2 T₂` (in terms of the noise: `σ₁ ^ 2 T₁ = σ₂ ^ 2 T₂`).
The total Rényi moment of the setting with the larger sampling rate is at most the total Rényi moment of the other setting. -/
theorem stepMoment_pow_real_epochs {a₁ a₂ q₁ q₂ α : ℝ} {T₁ T₂ : ℕ} (hT : 0 < T₂) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (hq₂ : q₂ ≤ 1) (hE : (T₁ : ℝ) * q₁ = T₂ * q₂) (hs : a₂ ^ 2 * T₁ = a₁ ^ 2 * T₂) (hα : 1 ≤ α) :
    stepMoment a₂ α q₂ ^ T₂ ≤ stepMoment a₁ α q₁ ^ T₁ := by
  have hT' : (0 : ℝ) < T₂ := by exact_mod_cast hT
  set r : ℝ := T₁ / T₂ with hr
  have e1 : r * q₁ = q₂ := by rw [hr, div_mul_eq_mul_div, hE]; field_simp
  have hr1 : 1 ≤ r := by
    by_contra hlt
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) hq₁]
  have hr0 : 0 < r := by linarith
  have e2 : |a₁ / √r| = |a₂| := by
    rw [← sq_eq_sq_iff_abs_eq_abs, div_pow, Real.sq_sqrt hr0.le, div_eq_iff hr0.ne', hr]
    field_simp
    linarith
  have h := stepMoment_fixed_epochs_real (a := a₁) hr1 hq₁.le (e1.le.trans hq₂) hα
  rw [← stepMoment_abs, e2, stepMoment_abs, e1] at h
  have hn := stepMoment_nonneg a₁ α (r := q₁) ⟨hq₁.le, hq.trans hq₂⟩
  calc stepMoment a₂ α q₂ ^ T₂ ≤ (stepMoment a₁ α q₁ ^ r) ^ T₂ :=
        pow_le_pow_left₀ (stepMoment_nonneg _ _ ⟨hq₁.le.trans hq, hq₂⟩) h T₂
    _ = stepMoment a₁ α q₁ ^ T₁ := by
        rw [← Real.rpow_natCast (_ ^ r), ← Real.rpow_mul hn, hr, div_mul_cancel₀ _ hT'.ne', Real.rpow_natCast]

end DPLean
