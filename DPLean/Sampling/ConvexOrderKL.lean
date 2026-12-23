import DPLean.Sampling.ConvexOrder

/-!
# The convex order behind the sampling comparisons, and the Kullback–Leibler forms

`DPLean.Sampling.ConvexOrder` states the sampling comparisons for the moments `mixMoment` (Rényi orders `α > 1`; at `α = 1` a moment
is `1`, so a moment comparison says nothing). This file states the convex-order facts themselves and the comparisons for
`mixEntropy`, the Kullback–Leibler divergence of the shifted mixture from the noise.

* `convexLE_rate`, `stepEntropy_le_of_rate_le`: a larger sampling rate at a fixed ratio of noise to rate.
* `convexLE_binomial`, `binomial_mixEntropy_le`: record-level sampling of the `K` records of a user with the noise `K σ` against
  user-level sampling with the noise `σ`.
* `mixEntropy_le_all_together`: all records of a user together is the worst sampler. (The other extreme, `two_point_le_mixMoment`,
  has no entropy form in this library.)
* `sq_div_two_le_mixEntropy`, `mixEntropy_unit`: the floor `(E V)² / 2`, attained by a constant shift.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

variable {ι : Type*} [Fintype ι]

/-- The Kullback–Leibler divergence of one sampled step from the noise: the shift is `a` with the probability `r`. -/
noncomputable def stepEntropy (a r : ℝ) : ℝ :=
  mixEntropy (fun b : Bool => if b then r else 1 - r) (fun b : Bool => if b then a else 0)

/-! ### Helper lemmas -/

/-- Jensen's inequality for two points, without a division. -/
private lemma convexOn_two_kl {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) {p q x y m : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p + q) (hm : (p + q) * m = p * x + q * y) : (p + q) * g m ≤ p * g x + q * g y := by
  have h := hg.2 (Set.mem_univ x) (Set.mem_univ y) (div_nonneg hp hpq.le) (div_nonneg hq hpq.le)
    (by field_simp)
  simp only [smul_eq_mul] at h
  have e : p / (p + q) * x + q / (p + q) * y = m := by field_simp; linarith
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hpq.le
  have e2 : (p + q) * (p / (p + q) * g x + q / (p + q) * g y) = p * g x + q * g y := by field_simp
  rwa [e2] at h2

/-- The binomial weights sum to `1`. -/
private lemma binomial_sum_kl (K : ℕ) (p : ℝ) :
    ∑ j : Fin (K + 1), (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j))]
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ K)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using h

/-- The mean of the binomial law. -/
private lemma binomial_mean_kl (K : ℕ) (p : ℝ) :
    ∑ j : Fin (K + 1), (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j) * ((j : ℕ) : ℝ) = K * p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * (j : ℝ))]
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ K)
  simp only [Polynomial.eval_finsetSum, bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at h
  rw [← h]; exact Finset.sum_congr rfl fun j _ => by ring

private lemma bool_weight_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (b : Bool) : 0 ≤ if b then r else 1 - r := by
  cases b <;> simp <;> linarith

private lemma bool_weight_sum (r : ℝ) : ∑ b : Bool, (if b then r else 1 - r) = 1 := by simp

/-- The mean of a count in `[0, k]`, divided by `k`, is a probability. -/
private lemma rate_mem {w J : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {k p : ℝ} (hk : 0 < k)
    (hJ : ∀ i, 0 ≤ J i ∧ J i ≤ k) (hmean : ∑ i, w i * J i = k * p) : 0 ≤ p ∧ p ≤ 1 := by
  constructor
  · have : 0 ≤ k * p := hmean ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hJ i).1
    exact nonneg_of_mul_nonneg_right this hk
  · have : k * p ≤ k * 1 := by
      rw [← hmean, ← hw1, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hw i, (hJ i).2]
    exact le_of_mul_le_mul_left this hk

/-- A count in `[0, k]` with the mean `k p` is smaller in the convex order than `k` times `Bernoulli(p)`. -/
private lemma convexLE_all_together {w J : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {k p : ℝ} (a : ℝ)
    (hk : 0 < k) (hJ : ∀ i, 0 ≤ J i ∧ J i ≤ k) (hmean : ∑ i, w i * J i = k * p) :
    ConvexLE w (fun i => a * J i) (fun b : Bool => if b then p else 1 - p)
      (fun b : Bool => if b then a * k else 0) := by
  intro f hf
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  refine le_of_mul_le_mul_left ?_ hk
  calc k * ∑ i, w i * f (a * J i)
      ≤ ∑ i, (w i * J i * f (a * k) + (k * w i - w i * J i) * f 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h := convexOn_two_kl hf (p := J i) (q := k - J i) (x := a * k) (y := 0) (m := a * J i)
          (hJ i).1 (by linarith [(hJ i).2]) (by linarith) (by ring)
        have := mul_le_mul_of_nonneg_left h (hw i)
        linarith
    _ = k * (p * f (a * k) + (1 - p) * f 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hmean, hw1]
        ring

/-- The Gaussian shift: the density `stepRatio u` moves the standard Gaussian by `u`. -/
private lemma integral_mul_stepRatio_kl (F : ℝ → ℝ) (u : ℝ) :
    ∫ z, F z * stepRatio u z ∂(gaussianReal 0 1) = ∫ z, F (z + u) ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_add_right_eq_self (μ := volume) (fun x => gaussianPDFReal 0 1 x • (F x * stepRatio u x)) u]
  congr 1 with z
  have : gaussianPDFReal 0 1 (z + u) * stepRatio u (z + u) = gaussianPDFReal 0 1 z := by
    simp only [gaussianPDFReal, stepRatio]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  simp only [smul_eq_mul]
  rw [← this]; ring

/-! ### The comparisons -/

/-- At a fixed ratio `c = σ / q`, the shift of the larger rate is smaller in the convex order. -/
theorem convexLE_rate {c q₁ q₂ : ℝ} (hc : 0 < c) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    ConvexLE (fun b : Bool => if b then q₂ else 1 - q₂) (fun b : Bool => if b then 1 / (c * q₂) else 0)
      (fun b : Bool => if b then q₁ else 1 - q₁) (fun b : Bool => if b then 1 / (c * q₁) else 0) := by
  have hq₂0 : 0 < q₂ := hq₁.trans_le hq
  intro f hf
  have h := convexOn_two_kl hf (p := q₁) (q := q₂ - q₁) (x := 1 / (c * q₁)) (y := 0) (m := 1 / (c * q₂))
    hq₁.le (by linarith) (by linarith) (by field_simp; ring)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  linarith

theorem stepEntropy_le_of_rate_le {c q₁ q₂ : ℝ} (hc : 0 < c) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    stepEntropy (1 / (c * q₂)) q₂ ≤ stepEntropy (1 / (c * q₁)) q₁ := by
  exact mixEntropy_le_of_convexLE (bool_weight_nonneg (hq₁.trans_le hq).le hq₂) (bool_weight_sum q₂)
    (bool_weight_nonneg hq₁.le (hq.trans hq₂)) (bool_weight_sum q₁) (convexLE_rate hc hq₁ hq hq₂)

/-- `Binomial(K, p) / K` is smaller in the convex order than `Bernoulli(p)`. -/
theorem convexLE_binomial (K : ℕ) (hK : 0 < K) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ) :
    ConvexLE (fun j : Fin (K + 1) => (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j))
      (fun j : Fin (K + 1) => a / K * (j : ℕ))
      (fun b : Bool => if b then p else 1 - p) (fun b : Bool => if b then a else 0) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1p : 0 ≤ 1 - p := by linarith
  have h := convexLE_all_together
    (w := fun j : Fin (K + 1) => (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j))
    (J := fun j => ((j : ℕ) : ℝ)) (fun j => by positivity) (binomial_sum_kl K p) (a / K) hK'
    (fun j => ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 j.2⟩) (binomial_mean_kl K p)
  rwa [div_mul_cancel₀ _ hK'.ne'] at h

theorem binomial_mixEntropy_le (K : ℕ) (hK : 0 < K) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ) :
    mixEntropy (fun j : Fin (K + 1) => (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j))
      (fun j : Fin (K + 1) => a / K * (j : ℕ)) ≤ stepEntropy a p := by
  have h1p : 0 ≤ 1 - p := by linarith
  exact mixEntropy_le_of_convexLE (fun j => by positivity) (binomial_sum_kl K p) (bool_weight_nonneg hp hp1)
    (bool_weight_sum p) (convexLE_binomial K hK hp hp1 a)

theorem mixEntropy_le_all_together {w J : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {k p a : ℝ} (hk : 0 < k)
    (hJ : ∀ i, 0 ≤ J i ∧ J i ≤ k) (hmean : ∑ i, w i * J i = k * p) :
    mixEntropy w (fun i => a * J i) ≤ stepEntropy (a * k) p := by
  obtain ⟨hp, hp1⟩ := rate_mem hw hw1 hk hJ hmean
  exact mixEntropy_le_of_convexLE hw hw1 (bool_weight_nonneg hp hp1) (bool_weight_sum p)
    (convexLE_all_together hw hw1 a hk hJ hmean)

theorem mixEntropy_unit (m : ℝ) : mixEntropy (fun _ : Unit => (1 : ℝ)) (fun _ => m) = m ^ 2 / 2 := by
  have e : ∀ z, mixRatio (fun _ : Unit => (1 : ℝ)) (fun _ => m) z
      * Real.log (mixRatio (fun _ : Unit => (1 : ℝ)) (fun _ => m) z) = (m * z - m ^ 2 / 2) * stepRatio m z := fun z => by
    simp only [mixRatio, Finset.univ_unique, Finset.sum_singleton, one_mul, stepRatio, Real.log_exp]
    ring
  have e2 : ∀ z : ℝ, m * (z + m) - m ^ 2 / 2 = m * z + m ^ 2 / 2 := fun z => by ring
  have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have h0 : ∫ z : ℝ, z ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  simp only [mixEntropy, e]
  rw [integral_mul_stepRatio_kl (fun z => m * z - m ^ 2 / 2) m]
  simp only [e2]
  rw [integral_add (hi.const_mul m) (integrable_const _), integral_const_mul, h0]
  simp

/-- The floor for the Kullback–Leibler divergence. -/
theorem sq_div_two_le_mixEntropy {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ i, w i * v i) ^ 2 / 2 ≤ mixEntropy w v := by
  rw [← mixEntropy_unit]
  exact mixEntropy_le_of_convexLE (fun _ => zero_le_one) (by simp) hw hw1 (convexLE_mean hw hw1)

end DPLean
