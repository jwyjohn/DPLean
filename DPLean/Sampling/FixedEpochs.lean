import DPLean.Sampling.ConvexOrder

/-!
# A fixed number of epochs: a larger batch with fewer steps

Compare two ways to train for the same number of epochs. The first way uses the sampling rate `q` and the noise `σ` for `r T`
steps. The second way uses the sampling rate `r q`, the noise `√r σ` and `T` steps. The steps of each way are independent
repetitions, `r ≥ 1` is an integer and `r q ≤ 1`. With the learning rate multiplied by `r`, the variance of the noise that the
steps add to the model directly is the same (this says nothing about the noise that later gradients carry).
`stepMoment_fixed_epochs`: the Rényi moment of one large step is at most the Rényi moment of `r` small steps, for each real order
`α ≥ 1`. So the second way is at least as private for each Rényi order `α > 1` (remove direction). At `α = 1` both moments are `1`;
this file has no Kullback–Leibler form.

The proof has two parts. (1) Convex order: a Bernoulli number with the mean `r q` is smaller than a binomial number with `r` trials
(`two_point_le_mixMoment`). (2) Data processing for the sum of `r` independent steps: `mixMoment_rotate_le`, by a rotation of two
independent standard normal numbers and Jensen's inequality.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Helper lemmas: growth and the binomial law -/

/-- Continuous with at most exponential growth. Such a function is integrable for the Gaussian law. -/
private def ExpGrowth (F : ℝ → ℝ) : Prop :=
  Continuous F ∧ ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ z, |F z| ≤ C * Real.exp (c * |z|)

private lemma ExpGrowth.integrable {F : ℝ → ℝ} (h : ExpGrowth F) : Integrable F (gaussianReal 0 1) := by
  obtain ⟨hF, C, c, _, _, hb⟩ := h
  have h1 : Integrable (fun z : ℝ => Real.exp (c * |z|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun z : ℝ => z) (integrable_exp_mul_gaussianReal c)
      (integrable_exp_mul_gaussianReal (-c))
  exact (h1.const_mul C).mono' hF.aestronglyMeasurable (ae_of_all _ hb)

private lemma ExpGrowth.const (k : ℝ) : ExpGrowth (fun _ => k) :=
  ⟨continuous_const, |k|, 0, abs_nonneg k, le_rfl, fun z => by simp⟩

private lemma ExpGrowth.add {F G : ℝ → ℝ} (hF : ExpGrowth F) (hG : ExpGrowth G) :
    ExpGrowth (fun z => F z + G z) := by
  obtain ⟨hF, C, c, hC, hc, hb⟩ := hF
  obtain ⟨hG, D, d, hD, hd, hb'⟩ := hG
  refine ⟨hF.add hG, C + D, c + d, by positivity, by positivity, fun z => ?_⟩
  have e1 : Real.exp (c * |z|) ≤ Real.exp ((c + d) * |z|) := by gcongr; linarith
  have e2 : Real.exp (d * |z|) ≤ Real.exp ((c + d) * |z|) := by gcongr; linarith
  calc |F z + G z| ≤ |F z| + |G z| := abs_add_le _ _
    _ ≤ C * Real.exp ((c + d) * |z|) + D * Real.exp ((c + d) * |z|) :=
        add_le_add ((hb z).trans (by gcongr)) ((hb' z).trans (by gcongr))
    _ = _ := by ring

private lemma ExpGrowth.mul {F G : ℝ → ℝ} (hF : ExpGrowth F) (hG : ExpGrowth G) :
    ExpGrowth (fun z => F z * G z) := by
  obtain ⟨hF, C, c, hC, hc, hb⟩ := hF
  obtain ⟨hG, D, d, hD, hd, hb'⟩ := hG
  refine ⟨hF.mul hG, C * D, c + d, by positivity, by positivity, fun z => ?_⟩
  calc |F z * G z| = |F z| * |G z| := abs_mul _ _
    _ ≤ (C * Real.exp (c * |z|)) * (D * Real.exp (d * |z|)) :=
        mul_le_mul (hb z) (hb' z) (abs_nonneg _) (by positivity)
    _ = _ := by rw [add_mul, Real.exp_add]; ring

omit [Fintype ι] in
private lemma ExpGrowth.sum {F : ι → ℝ → ℝ} (h : ∀ i, ExpGrowth (F i)) (s : Finset ι) :
    ExpGrowth (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ExpGrowth.const 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private lemma ExpGrowth.rpow {F : ℝ → ℝ} (h : ExpGrowth F) (h0 : ∀ z, 0 ≤ F z) {β : ℝ} (hβ : 0 ≤ β) :
    ExpGrowth (fun z => F z ^ β) := by
  obtain ⟨hF, C, c, hC, hc, hb⟩ := h
  refine ⟨hF.rpow_const fun _ => Or.inr hβ, C ^ β, c * β, by positivity, by positivity, fun z => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (h0 z) β)]
  calc F z ^ β ≤ (C * Real.exp (c * |z|)) ^ β :=
        Real.rpow_le_rpow (h0 z) ((le_abs_self _).trans (hb z)) hβ
    _ = _ := by
        rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring

private lemma ExpGrowth.affine {F : ℝ → ℝ} (h : ExpGrowth F) (u m : ℝ) :
    ExpGrowth (fun z => F (u + m * z)) := by
  obtain ⟨hF, C, c, hC, hc, hb⟩ := h
  refine ⟨by fun_prop, C * Real.exp (c * |u|), c * |m|, by positivity, by positivity,
    fun z => (hb _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← abs_mul, ← mul_add]
  gcongr
  exact abs_add_le _ _

private lemma stepRatio_growth (a : ℝ) : ExpGrowth (stepRatio a) := by
  refine ⟨by unfold stepRatio; fun_prop, 1, |a|, zero_le_one, abs_nonneg a, fun z => ?_⟩
  rw [stepRatio, abs_of_pos (Real.exp_pos _), one_mul, ← abs_mul]
  exact Real.exp_le_exp.2 (by nlinarith [le_abs_self (a * z), sq_nonneg a])

private lemma mixRatio_growth (w v : ι → ℝ) : ExpGrowth (mixRatio w v) :=
  ExpGrowth.sum (fun i => (ExpGrowth.const (w i)).mul (stepRatio_growth (v i))) univ

private lemma mixRatio_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) (z : ℝ) : 0 ≤ mixRatio w v z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le

/-- The binomial weights sum to `1`. -/
private lemma binomial_sum (K : ℕ) (p : ℝ) :
    ∑ j : Fin (K + 1), (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j))]
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ K)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using h

/-- The mean of the binomial law. -/
private lemma binomial_mean (K : ℕ) (p : ℝ) :
    ∑ j : Fin (K + 1), (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j) * ((j : ℕ) : ℝ) = K * p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * (j : ℝ))]
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ K)
  simp only [Polynomial.eval_finsetSum, bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at h
  rw [← h]; exact Finset.sum_congr rfl fun j _ => by ring

/-- One more trial (Pascal's rule), for the mean of a function `g` of the binomial number. -/
private lemma binomial_step (r : ℕ) (q : ℝ) (g : ℕ → ℝ) :
    ∑ j ∈ range (r + 1), (r.choose j : ℝ) * q ^ j * (1 - q) ^ (r - j) * (q * g (j + 1) + (1 - q) * g j)
      = ∑ k ∈ range (r + 2), ((r + 1).choose k : ℝ) * q ^ k * (1 - q) ^ (r + 1 - k) * g k := by
  have h : ∑ j ∈ range (r + 1), (r.choose j : ℝ) * q ^ j * (1 - q) ^ (r - j) * ((1 - q) * g j)
      = ∑ k ∈ range (r + 2), (r.choose k : ℝ) * q ^ k * (1 - q) ^ (r + 1 - k) * g k := by
    rw [Finset.sum_range_succ _ (r + 1), Nat.choose_succ_self]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), pow_succ]; ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h, Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ (r + 1), ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right]; push_cast; ring
  · simp

/-! ### Helper lemmas for the rotation -/

private lemma integral_stepRatio_eq_one (m : ℝ) : ∫ z, stepRatio m z ∂(gaussianReal 0 1) = 1 := by
  have h := mixMoment_unit m 1
  simpa [mixMoment, mixRatio] using h

/-- The product of two standard Gaussian laws does not change under a rotation. -/
private lemma measurePreserving_rotate {c d : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => (c * p.1 - d * p.2, d * p.1 + c * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine ⟨by fun_prop, ?_⟩
  have hn : ‖(⟨c, -d⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linarith
  have h1 := Complex.norm_mul_cos_arg (⟨c, -d⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨c, -d⟩ : ℂ)
  rw [hn, one_mul] at h1 h2
  have h := IsGaussian.map_rotation_eq_self (μ := gaussianReal 0 1) (by simp)
    (Complex.arg (⟨c, -d⟩ : ℂ))
  convert h using 2
  funext p
  simp only [ContinuousLinearMap.rotation_apply, h1, h2, smul_eq_mul]
  ext <;> simp
  ring

/-- One pair of shifts: integrate the second rotated coordinate. -/
private lemma stepRatio_rotate {c d : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) (u u' s t : ℝ) :
    stepRatio u (c * s + -d * t) * stepRatio u' (d * s + c * t)
      = stepRatio (c * u + d * u') s * stepRatio (c * u' - d * u) t := by
  simp only [stepRatio, ← Real.exp_add]
  congr 1
  linear_combination ((u ^ 2 + u' ^ 2) / 2) * hcd

private lemma mixRatio_rotate (w v : ι → ℝ) (w' v' : κ → ℝ) {c d : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) (s : ℝ) :
    mixRatio (fun x : ι × κ => w x.1 * w' x.2) (fun x : ι × κ => c * v x.1 + d * v' x.2) s
      = ∫ t, mixRatio w v (c * s + -d * t) * mixRatio w' v' (d * s + c * t) ∂(gaussianReal 0 1) := by
  have e : ∀ t, mixRatio w v (c * s + -d * t) * mixRatio w' v' (d * s + c * t)
      = ∑ x : ι × κ, w x.1 * w' x.2 * stepRatio (c * v x.1 + d * v' x.2) s
          * stepRatio (c * v' x.2 - d * v x.1) t := fun t => by
    rw [mixRatio, mixRatio, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linear_combination (w i * w' j) * stepRatio_rotate hcd (v i) (v' j) s t
  simp only [e]
  rw [integral_finsetSum _ fun x _ => (stepRatio_growth _).integrable.const_mul _]
  simp only [integral_const_mul, integral_stepRatio_eq_one, mul_one, mixRatio]

/-! ### The theorems -/

/-- **Data processing for a rotated sum.** `V` and `V'` are independent shifts (the weights of the pair are products; the probability
meaning needs weights with the sum `1`) and `c² + d² = 1`. The Rényi moment of the shift
`c V + d V'` (one observation with standard normal noise) is at most the product of the Rényi moments of `V` and `V'` (two
observations). -/
theorem mixMoment_rotate_le {w v : ι → ℝ} {w' v' : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ j, 0 ≤ w' j) {c d : ℝ}
    (hcd : c ^ 2 + d ^ 2 = 1) {α : ℝ} (hα : 1 ≤ α) :
    mixMoment (fun x : ι × κ => w x.1 * w' x.2) (fun x : ι × κ => c * v x.1 + d * v' x.2) α ≤
      mixMoment w v α * mixMoment w' v' α := by
  have hα0 : 0 ≤ α := by linarith
  have h0 := mixRatio_nonneg hw v
  have h0' := mixRatio_nonneg hw' v'
  have g1 := (mixRatio_growth w v).rpow h0 hα0
  have g2 := (mixRatio_growth w' v').rpow h0' hα0
  have hR := measurePreserving_rotate hcd
  have hI := g1.integrable.mul_prod g2.integrable
  have hIR := hR.integrable_comp_of_integrable hI
  simp only [Function.comp_def, sub_eq_add_neg, ← neg_mul] at hIR
  -- the product of the moments is a double integral in the rotated coordinates
  have key : mixMoment w v α * mixMoment w' v' α = ∫ s, ∫ t, mixRatio w v (c * s + -d * t) ^ α *
      mixRatio w' v' (d * s + c * t) ^ α ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
    rw [mixMoment, mixMoment, ← integral_prod_mul, ← hR.map_eq,
      integral_map hR.aemeasurable (by rw [hR.map_eq]; exact hI.aestronglyMeasurable)]
    simp only [sub_eq_add_neg, ← neg_mul]
    exact integral_prod _ hIR
  rw [key]
  have hw2 : ∀ x : ι × κ, 0 ≤ w x.1 * w' x.2 := fun x => mul_nonneg (hw _) (hw' _)
  refine integral_mono ((mixRatio_growth _ _).rpow (mixRatio_nonneg hw2 _) hα0).integrable
    hIR.integral_prod_left fun s => ?_
  -- Jensen's inequality for each `s`
  have hp : ∀ t, 0 ≤ mixRatio w v (c * s + -d * t) * mixRatio w' v' (d * s + c * t) :=
    fun t => mul_nonneg (h0 _) (h0' _)
  have hg := ((mixRatio_growth w v).affine (c * s) (-d)).mul ((mixRatio_growth w' v').affine (d * s) c)
  have hJ := (convexOn_rpow hα).map_integral_le (μ := gaussianReal 0 1)
    (continuousOn_id.rpow_const fun _ _ => Or.inr hα0) isClosed_Ici
    (ae_of_all _ fun t => hp t) hg.integrable (hg.rpow hp hα0).integrable
  simp only [mixRatio_rotate w v w' v' hcd]
  refine hJ.trans (le_of_eq ?_)
  exact integral_congr_ae (ae_of_all _ fun t => Real.mul_rpow (h0 _) (h0' _))

/-- The sum of `r` independent steps, divided by `√r`: its shift is `a / √r` times a binomial number, and its Rényi moment is at most
the `r`-th power of the Rényi moment of one step. This meaning needs `r ≥ 1`; for `r = 0` the statement is a trivial identity
(Lean reads a division by `0` as `0`). -/
theorem binomial_mixMoment_sqrt_le (r : ℕ) {a q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 1 ≤ α) :
    mixMoment (fun j : Fin (r + 1) => (r.choose j : ℝ) * q ^ (j : ℕ) * (1 - q) ^ (r - j))
      (fun j : Fin (r + 1) => a / Real.sqrt r * (j : ℕ)) α ≤ stepMoment a α q ^ r := by
  have h1q : 0 ≤ 1 - q := by linarith
  have hM := stepMoment_nonneg a α ⟨hq0, hq1⟩
  induction r with
  | zero => simp [mixMoment, mixRatio, stepRatio]
  | succ r ih =>
    have hs : (0 : ℝ) < r + 1 := by positivity
    have hs' : 0 < √((r : ℝ) + 1) := Real.sqrt_pos.2 hs
    have hcd : (√(r : ℝ) / √((r : ℝ) + 1)) ^ 2 + (1 / √((r : ℝ) + 1)) ^ 2 = 1 := by
      rw [div_pow, div_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (Nat.cast_nonneg r)]
      field_simp
    have h := mixMoment_rotate_le
      (w := fun j : Fin (r + 1) => (r.choose j : ℝ) * q ^ (j : ℕ) * (1 - q) ^ (r - j))
      (v := fun j : Fin (r + 1) => a / √(r : ℝ) * (j : ℕ))
      (w' := fun b : Bool => if b then q else 1 - q) (v' := fun b => if b then a else 0)
      (fun j => by positivity) (by rintro (_ | _) <;> simp <;> linarith) hcd hα
    rw [mixMoment_bool] at h
    rw [pow_succ]
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right ih hM))
    -- the two mixtures have the same likelihood ratio
    unfold mixMoment
    congr 1 with z
    congr 1
    set g : ℕ → ℝ := fun k => stepRatio (a / √((r : ℝ) + 1) * k) z with hg
    have hv : ∀ j : Fin (r + 1), √(r : ℝ) / √((r : ℝ) + 1) * (a / √(r : ℝ) * (j : ℕ))
        = a / √((r : ℝ) + 1) * (j : ℕ) := fun j => by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · have : 0 < √(r : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
        field_simp
    simp only [mixRatio, Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true,
      ite_false, hv]
    push_cast
    rw [Fin.sum_univ_eq_sum_range
        (fun k => ((r + 1).choose k : ℝ) * q ^ k * (1 - q) ^ (r + 1 - k) * g k) (r + 2),
      ← binomial_step, ← Fin.sum_univ_eq_sum_range (fun j => (r.choose j : ℝ) * q ^ j *
        (1 - q) ^ (r - j) * (q * g (j + 1) + (1 - q) * g j)) (r + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : a / √((r : ℝ) + 1) * (j : ℕ) + 1 / √((r : ℝ) + 1) * a
        = a / √((r : ℝ) + 1) * ((j : ℕ) + 1 : ℕ) := by push_cast; ring
    rw [e1, mul_zero, add_zero]
    simp only [hg]
    ring

/-- **A fixed number of epochs.** One step with the sampling rate `r q` and the noise `√r σ` (signal `a / √r`) has a Rényi moment
that is at most the Rényi moment of `r` steps with the sampling rate `q` and the noise `σ` (signal `a`). -/
theorem stepMoment_fixed_epochs {a q α : ℝ} {r : ℕ} (hr : 1 ≤ r) (hq : 0 ≤ q) (hrq : (r : ℝ) * q ≤ 1) (hα : 1 ≤ α) :
    stepMoment (a / Real.sqrt r) α (r * q) ≤ stepMoment a α q ^ r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq1 : q ≤ 1 := by nlinarith
  have h1q : 0 ≤ 1 - q := by linarith
  have h := two_point_le_mixMoment
    (w := fun j : Fin (r + 1) => (r.choose j : ℝ) * q ^ (j : ℕ) * (1 - q) ^ (r - j))
    (J := fun j => ((j : ℕ) : ℤ)) (fun j => by positivity) (binomial_sum r q) (n := 0) (θ := r * q)
    (a := a / √(r : ℝ)) (by positivity) hrq (by simpa using binomial_mean r q) hα
  refine le_trans ?_ (binomial_mixMoment_sqrt_le r hq hq1 hα)
  simpa [← mixMoment_bool] using h

/-- The same for `T` large steps against `r T` small steps. -/
theorem stepMoment_pow_fixed_epochs {a q α : ℝ} {r : ℕ} (hr : 1 ≤ r) (hq : 0 ≤ q) (hrq : (r : ℝ) * q ≤ 1) (hα : 1 ≤ α) (T : ℕ) :
    stepMoment (a / Real.sqrt r) α (r * q) ^ T ≤ stepMoment a α q ^ (r * T) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (stepMoment_nonneg _ _ ⟨by positivity, hrq⟩)
    (stepMoment_fixed_epochs hr hq hrq hα) T

end DPLean
