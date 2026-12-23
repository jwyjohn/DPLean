import DPLean.Allocation.CountBound
import DPLean.Allocation.LabelScalar
import DPLean.Allocation.OrderGeneral

/-!
# Rényi moments of uniform random allocation at lower orders

Let `T > 0`, `k ≤ T`, `q = k / T` and `v = T q (1 - q)`. Under the reference law the
step likelihood ratios are independent copies of a nonnegative random variable
with mean one and finite moment of order `p`. For `1 < p ≤ 2` and `p (p - 1) v ≥ 2`,
the remove moment of uniform allocation of k steps is at most the remove moment
of independent Bernoulli sampling at rate q. This holds for one epoch and for
any finite number of independent epochs. For independent Gaussian steps with
a common standardized shift, both directions are bounded by the Poisson remove
moment for every `p > 1` with `p (p - 1) v ≥ 2`.

Set `A = 1 - s + s ξ` and tilt each reference coordinate by `A ^ p / E[A ^ p]`.
Choose s so that `r = s ξ / A` has tilted mean q. Let C be the conditional
probability of exactly k successes in independent Bernoulli trials with the
observed probabilities r. Write `b(t) = Pr(Bin(T, t) = k)`. The allocation density
relative to the original reference law is `(∏ A) C / b(s)`. Under the tilted
product law, `W = C / b(q)` has mean one and second moment equal to the match
probability in `matchProb_le` divided by `b(q)`. Interpolation gives
`E[W ^ p] ≤ E[W ^ 2] ^ (p - 1)`. The final comparison uses `label_odds` and
`label_exponent`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### One step -/

section OneStep

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The change of the measure to a positive density `g / ∫ g`. -/
private lemma exists_tilted {g : Ω → ℝ} (hg : Measurable g) (hpos : ∀ x, 0 < g x) (hi : Integrable g μ) :
    0 < ∫ x, g x ∂μ ∧ ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧
      ∀ f : Ω → ℝ, ∫ x, f x ∂ν = (∫ x, g x ∂μ)⁻¹ * ∫ x, g x * f x ∂μ := by
  have hM : 0 < ∫ x, g x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hi]
    have h : Function.support g = Set.univ := by ext x; simp [(hpos x).ne']
    rw [h]; simp
  set M := ∫ x, g x ∂μ with hMd
  have hn : ∀ x, 0 ≤ M⁻¹ * g x := fun x => mul_nonneg (inv_nonneg.2 hM.le) (hpos x).le
  refine ⟨hM, μ.withDensity fun x => ENNReal.ofReal (M⁻¹ * g x), ⟨?_⟩, fun f => ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ hn), integral_const_mul,
      inv_mul_cancel₀ hM.ne', ENNReal.ofReal_one]
  · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hn x)]; ring

/-- The power of a mixture `1 - s + s ξ` is integrable. -/
private lemma integrable_mix_rpow {ξ : Ω → ℝ} (hm : Measurable ξ) (h0 : ∀ x, 0 ≤ ξ x) {p : ℝ} (hp1 : 1 < p)
    (hp : Integrable (fun x => ξ x ^ p) μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun x => (a + b * ξ x) ^ p) μ := by
  have hp0 : 0 < p := by linarith
  have h2 : MemLp ξ (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    simpa only [Real.norm_of_nonneg (h0 _)] using hp
  exact integrable_rpow_of_memLp (fun x => add_nonneg ha (mul_nonneg hb (h0 x))) hp0
    ((memLp_const a).add (h2.const_mul b))

/-- **The choice of the parameter.** The mean of the posterior probability of the label is `q`. -/
private lemma exists_tilt_point {ξ : Ω → ℝ} (hm : Measurable ξ) (h0 : ∀ x, 0 ≤ ξ x) (h1 : ∫ x, ξ x ∂μ = 1) {α : ℝ} (hα : 0 < α)
    (hp : Integrable (fun x => ξ x ^ (1 + α)) μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∫ x, s * ξ x * (1 - s + s * ξ x) ^ α ∂μ = q * ∫ x, (1 - s + s * ξ x) ^ (1 + α) ∂μ := by
  have hp1 : 1 < 1 + α := by linarith
  -- bounds for one point
  have hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ 1 - s + s * ξ x := fun s hs x =>
    add_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hs.1 (h0 x))
  have hA1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, (1 - s + s * ξ x) ^ (1 + α) ≤ (1 + 1 * ξ x) ^ (1 + α) := fun s hs x =>
    Real.rpow_le_rpow (hA s hs x) (by nlinarith [h0 x, hs.1, hs.2]) (by linarith)
  have hB0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ s * ξ x * (1 - s + s * ξ x) ^ α := fun s hs x =>
    mul_nonneg (mul_nonneg hs.1 (h0 x)) (Real.rpow_nonneg (hA s hs x) _)
  have hB1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, s * ξ x * (1 - s + s * ξ x) ^ α ≤ (1 - s + s * ξ x) ^ (1 + α) := fun s hs x => by
    rw [Real.rpow_one_add' (hA s hs x) (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) (Real.rpow_nonneg (hA s hs x) _)
  have hiA : ∀ s ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x => (1 - s + s * ξ x) ^ (1 + α)) μ := fun s hs =>
    integrable_mix_rpow hm h0 hp1 hp (sub_nonneg.2 hs.2) hs.1
  have hiB : ∀ s ∈ Set.Icc (0 : ℝ) 1, Integrable (fun x => s * ξ x * (1 - s + s * ξ x) ^ α) μ := fun s hs =>
    (hiA s hs).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hB0 s hs x)]; exact hB1 s hs x)
  set F : ℝ → ℝ := fun s => ∫ x, (s * ξ x * (1 - s + s * ξ x) ^ α - q * (1 - s + s * ξ x) ^ (1 + α)) ∂μ with hF
  have hFv : ∀ s ∈ Set.Icc (0 : ℝ) 1, F s
      = ∫ x, s * ξ x * (1 - s + s * ξ x) ^ α ∂μ - q * ∫ x, (1 - s + s * ξ x) ^ (1 + α) ∂μ := fun s hs => by
    rw [hF]; simp only
    rw [integral_sub (hiB s hs) ((hiA s hs).const_mul q), integral_const_mul]
  have hFc : ContinuousOn F (Set.Icc 0 1) := by
    refine continuousOn_of_dominated (bound := fun x => 2 * (1 + 1 * ξ x) ^ (1 + α)) (fun s _ => by fun_prop)
      (fun s hs => ae_of_all _ fun x => ?_) ((integrable_mix_rpow hm h0 hp1 hp zero_le_one zero_le_one).const_mul 2)
      (ae_of_all _ fun x => ?_)
    · have e1 := hB0 s hs x
      have e2 := hB1 s hs x
      have e3 := hA1 s hs x
      have e4 := Real.rpow_nonneg (hA s hs x) (1 + α)
      have e5 : q * (1 - s + s * ξ x) ^ (1 + α) ≤ 1 * (1 - s + s * ξ x) ^ (1 + α) := by gcongr
      have e6 := mul_nonneg hq0.le e4
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · have c1 : ContinuousOn (fun s : ℝ => 1 - s + s * ξ x) (Set.Icc 0 1) := by fun_prop
      exact (ContinuousOn.mul (by fun_prop) (c1.rpow_const fun _ _ => Or.inr hα.le)).sub
        (continuousOn_const.mul (c1.rpow_const fun _ _ => Or.inr (by linarith)))
  have hF0 : F 0 = -q := by
    rw [hFv 0 (by simp)]; simp
  have hF1 : 0 < F 1 := by
    have e1 : ∀ x, 1 * ξ x * (1 - 1 + 1 * ξ x) ^ α = ξ x ^ (1 + α) := fun x => by
      rw [Real.rpow_one_add' (h0 x) (by linarith)]; simp
    have e2 : ∀ x, (1 - 1 + 1 * ξ x) ^ (1 + α) = ξ x ^ (1 + α) := fun x => by simp
    rw [hFv 1 (by simp)]
    simp only [e1, e2]
    have e3 : 0 < ∫ x, ξ x ^ (1 + α) ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg fun x => Real.rpow_nonneg (h0 x) _) fun h => ?_
      have h2 := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (h0 x) _) hp).1 h.symm
      have h3 : ξ =ᵐ[μ] 0 := h2.mono fun x hx => (Real.rpow_eq_zero (h0 x) (by linarith)).1 hx
      rw [integral_congr_ae h3] at h1
      simp at h1
    nlinarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one hFc (show (0 : ℝ) ∈ Set.Icc (F 0) (F 1) from
    ⟨by rw [hF0]; linarith, hF1.le⟩)
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_, ?_⟩
  · rintro rfl; rw [hF0] at hs0; linarith
  · rintro rfl; linarith
  · have := hFv s hs; linarith

/-- **The data of one step** after the change of the measure. Here `r` is the posterior probability of the label, `q` is its mean, and `ρ` is
its normalized variance. -/
private lemma one_step {ξ : Ω → ℝ} (hm : Measurable ξ) (h0 : ∀ x, 0 ≤ ξ x) (h1 : ∫ x, ξ x ∂μ = 1) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hp : Integrable (fun x => ξ x ^ (1 + α)) μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (s ρ M : ℝ) (A r : Ω → ℝ), 0 < s ∧ s < 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 0 < M ∧ Measurable A ∧ Measurable r ∧ (∀ x, 0 < A x) ∧
      (∀ x, 0 ≤ r x) ∧ (∀ x, r x ≤ 1) ∧ (∀ x, A x * r x = s * ξ x) ∧ (∀ x, A x * (1 - r x) = 1 - s) ∧
      Integrable (fun x => A x ^ (1 + α)) μ ∧ ∫ x, A x ^ (1 + α) ∂μ = M ∧ ∫ x, A x ^ (1 + α) * r x ∂μ = M * q ∧
      ∫ x, A x ^ (1 + α) * r x ^ 2 ∂μ = M * (q ^ 2 + ρ * (q * (1 - q))) ∧
      (1 - ρ) ^ (-α) ≤ q * (1 - s) / ((1 - q) * s) ∧
      M * (q * (q / s) + (1 - q) * ((1 - q) / (1 - s))) ^ (1 + α) ≤ ∫ x, (1 - q + q * ξ x) ^ (1 + α) ∂μ := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_tilt_point hm h0 h1 hα hp hq0 hq1
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  have hq1' : 0 < 1 - q := sub_pos.2 hq1
  set A : Ω → ℝ := fun x => 1 - s + s * ξ x with hAd
  have hA : ∀ x, 0 < A x := fun x => add_pos_of_pos_of_nonneg hs1' (mul_nonneg hs0.le (h0 x))
  have hAm : Measurable A := by fun_prop
  set r : Ω → ℝ := fun x => s * ξ x / A x with hrd
  have hrm : Measurable r := by fun_prop
  have hAr : ∀ x, A x * r x = s * ξ x := fun x => mul_div_cancel₀ _ (hA x).ne'
  have hAr' : ∀ x, A x * (1 - r x) = 1 - s := fun x => by rw [mul_sub, hAr, hAd]; ring
  have hr0 : ∀ x, 0 ≤ r x := fun x => div_nonneg (mul_nonneg hs0.le (h0 x)) (hA x).le
  have hr1 : ∀ x, r x < 1 := fun x => by
    have := pos_of_mul_pos_right (show 0 < A x * (1 - r x) by rw [hAr']; exact hs1') (hA x).le
    linarith
  set g : Ω → ℝ := fun x => A x ^ (1 + α) with hgd
  have hg0 : ∀ x, 0 < g x := fun x => Real.rpow_pos_of_pos (hA x) _
  have hgm : Measurable g := by fun_prop
  have hgi : Integrable g μ := integrable_mix_rpow hm h0 (by linarith) hp hs1'.le hs0.le
  obtain ⟨hM, ν, hν, hνf⟩ := exists_tilted hgm hg0 hgi
  set M := ∫ x, g x ∂μ with hMd
  -- the mean of the label
  have hgr : ∀ x, g x * r x = s * ξ x * A x ^ α := fun x => by
    rw [hgd]; simp only
    rw [Real.rpow_one_add' (hA x).le (by linarith), mul_right_comm, hAr]
  have hEr : ∫ x, g x * r x ∂μ = M * q := by
    simp only [hgr]
    rw [mul_comm M q]; exact hs
  have hq : ∫ x, r x ∂ν = q := by
    rw [hνf, hEr, inv_mul_cancel_left₀ hM.ne']
  have hbd : ∀ f : Ω → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → Integrable (fun x => g x * f x) μ := fun f hf hf1 =>
    hgi.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg0 x)]
      exact mul_le_of_le_one_right (hg0 x).le (hf1 x))
  have hra : ∀ x, |r x| ≤ 1 := fun x => by rw [abs_of_nonneg (hr0 x)]; exact (hr1 x).le
  have hi1 := hbd r hrm hra
  have hi2 := hbd (fun x => r x ^ 2) (by fun_prop) fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hra x)
  -- the variance of the label
  have hρ := label_variance_mem hrm hr0 hr1 hq0 hq1 hq
  set ρ := (∫ x, (r x - q) ^ 2 ∂ν) / (q * (1 - q)) with hρd
  have hEr2 : ∫ x, g x * r x ^ 2 ∂μ = M * (q ^ 2 + ρ * (q * (1 - q))) := by
    have e1 : ∫ x, (r x - q) ^ 2 ∂ν = ρ * (q * (1 - q)) := by
      rw [hρd]; exact (div_mul_cancel₀ _ (mul_pos hq0 hq1').ne').symm
    have i3 : Integrable (fun x => g x * r x ^ 2 - 2 * q * (g x * r x)) μ := hi2.sub (hi1.const_mul _)
    have e2 : ∫ x, g x * (r x - q) ^ 2 ∂μ = ∫ x, g x * r x ^ 2 ∂μ - 2 * q * (M * q) + q ^ 2 * M := by
      rw [← hEr, hMd, ← integral_const_mul, ← integral_const_mul, ← integral_sub hi2 (hi1.const_mul _),
        ← integral_add i3 (hgi.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    rw [← e1, hνf, e2]
    field_simp
    ring
  -- the odds
  have hodds : s * ∫ x, (1 - r x) ^ (1 + α) ∂ν = (1 - s) * ∫ x, r x * (1 - r x) ^ α ∂ν := by
    have e1 : ∀ x, g x * (1 - r x) ^ (1 + α) = (1 - s) ^ (1 + α) := fun x => by
      rw [hgd]; simp only
      rw [← Real.mul_rpow (hA x).le (sub_nonneg.2 (hr1 x).le), hAr']
    have e2 : ∀ x, g x * (r x * (1 - r x) ^ α) = s * (1 - s) ^ α * ξ x := fun x => by
      rw [← mul_assoc, hgr, mul_assoc, ← Real.mul_rpow (hA x).le (sub_nonneg.2 (hr1 x).le), hAr']; ring
    rw [hνf, hνf]
    simp only [e1, e2]
    rw [integral_const_mul, h1, integral_const, Real.rpow_one_add' hs1'.le (by linarith)]
    simp
    ring
  refine ⟨s, ρ, M, A, r, hs0, hs1, hρ.1, hρ.2, hM, hAm, hrm, hA, hr0, fun x => (hr1 x).le, hAr, hAr', hgi, rfl, hEr, hEr2,
    label_odds hrm hr0 hr1 hq0 hq1 hq hα hα1 hs0 hs1 hodds, ?_⟩
  -- Poisson sampling
  set f : Ω → ℝ := fun x => q / s * r x + (1 - q) / (1 - s) * (1 - r x) with hfd
  have hfm : Measurable f := by fun_prop
  have hc1 : 0 ≤ q / s := by positivity
  have hc2 : 0 ≤ (1 - q) / (1 - s) := by positivity
  have hf0 : ∀ x, 0 ≤ f x := fun x =>
    add_nonneg (mul_nonneg hc1 (hr0 x)) (mul_nonneg hc2 (sub_nonneg.2 (hr1 x).le))
  have hf1 : ∀ x, f x ≤ q / s + (1 - q) / (1 - s) := fun x =>
    add_le_add (mul_le_of_le_one_right hc1 (hr1 x).le) (mul_le_of_le_one_right hc2 (by linarith [hr0 x]))
  have hri : Integrable r ν := Integrable.of_bound hrm.aestronglyMeasurable 1 (ae_of_all _ hra)
  have hfi : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable (q / s + (1 - q) / (1 - s))
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf0 x)]; exact hf1 x)
  have hfpi : Integrable (fun x => f x ^ (1 + α)) ν :=
    Integrable.of_bound (hfm.pow_const _).aestronglyMeasurable ((q / s + (1 - q) / (1 - s)) ^ (1 + α)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _)]
      exact Real.rpow_le_rpow (hf0 x) (hf1 x) (by linarith))
  have hfv : ∫ x, f x ∂ν = q * (q / s) + (1 - q) * ((1 - q) / (1 - s)) := by
    have i1 : Integrable (fun x => 1 - r x) ν := (integrable_const _).sub hri
    rw [hfd]; simp only
    rw [integral_add (hri.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub (integrable_const _) hri, hq]
    simp
    ring
  have hJ := (convexOn_rpow (p := 1 + α) (by linarith)).map_integral_le (μ := ν) (f := f)
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici (ae_of_all _ hf0) hfi hfpi
  rw [hfv, hνf] at hJ
  have e3 : ∀ x, g x * f x ^ (1 + α) = (1 - q + q * ξ x) ^ (1 + α) := fun x => by
    rw [hgd]; simp only
    rw [← Real.mul_rpow (hA x).le (hf0 x)]
    congr 1
    have : A x * f x = q / s * (A x * r x) + (1 - q) / (1 - s) * (A x * (1 - r x)) := by rw [hfd]; ring
    rw [this, hAr, hAr']
    field_simp
    ring
  simp only [e3] at hJ
  rwa [← div_eq_inv_mul, le_div_iff₀ hM, mul_comm] at hJ

end OneStep

/-! ### The number of the labels -/

/-- The sum over the pairs of sets of the size `k`: for a fixed set `S`, sort the sets `S'` by `#(S \ S')`. -/
private lemma sum_pair_card {k d : ℕ} (hT : Fintype.card ι = k + d) {S : Finset ι} (hS : #S = k) (a b c : ℝ) :
    ∑ S' ∈ powersetCard k (univ : Finset ι),
        ∏ i, (if i ∈ S then (if i ∈ S' then a else b) else (if i ∈ S' then b else c))
      = ∑ j ∈ range (k + 1), (k.choose j * (a ^ (k - j) * b ^ j)) * (d.choose j * (b ^ j * c ^ (d - j))) := by
  have hSc : #Sᶜ = d := by rw [card_compl, hT, hS]; omega
  set G : ℕ → ℝ := fun j => (a ^ (k - j) * b ^ j) * (b ^ j * c ^ (d - j)) with hG
  -- the product depends only on the sizes
  have h1 : ∀ S' ∈ powersetCard k (univ : Finset ι),
      ∏ i, (if i ∈ S then (if i ∈ S' then a else b) else (if i ∈ S' then b else c)) = G #(S \ S') := by
    intro S' hS'
    have hS'k : #S' = k := (mem_powersetCard.1 hS').2
    have hcc : #(S' \ S) = #(S \ S') := card_sdiff_comm (hS'k.trans hS.symm)
    have e1 : #(S ∩ S') = k - #(S \ S') := by
      have := card_sdiff_add_card_inter S S'; omega
    have e2 : #(Sᶜ ∩ S') = #(S \ S') := by
      rw [← hcc, sdiff_eq_inter_compl, inter_comm]
    have e3 : #(Sᶜ \ S') = d - #(S \ S') := by
      have := card_sdiff_add_card_inter Sᶜ S'; omega
    rw [← Finset.prod_mul_prod_compl S]
    have p1 : ∏ i ∈ S, (if i ∈ S then (if i ∈ S' then a else b) else (if i ∈ S' then b else c))
        = a ^ (k - #(S \ S')) * b ^ #(S \ S') := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_left hi, Finset.prod_ite, prod_const, prod_const, ← e1,
        filter_mem_eq_inter, ← sdiff_eq_filter]
    have p2 : ∏ i ∈ Sᶜ, (if i ∈ S then (if i ∈ S' then a else b) else (if i ∈ S' then b else c))
        = b ^ #(S \ S') * c ^ (d - #(S \ S')) := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_right (mem_compl.1 hi), Finset.prod_ite, prod_const, prod_const, ← e3, ← e2,
        filter_mem_eq_inter, ← sdiff_eq_filter]
    rw [p1, p2]
  rw [Finset.sum_congr rfl h1]
  -- the pair `(S \ S', S' \ S)` gives `S'`
  have h2 : ∑ S' ∈ powersetCard k (univ : Finset ι), G #(S \ S')
      = ∑ x ∈ (S.powerset ×ˢ Sᶜ.powerset).filter (fun x => #x.1 = #x.2), G #x.1 := by
    refine Finset.sum_bij' (fun S' _ => (S \ S', S' \ S)) (fun x _ => (S \ x.1) ∪ x.2) ?_ ?_ ?_ ?_ ?_
    · intro S' hS'
      have hS'k : #S' = k := (mem_powersetCard.1 hS').2
      simp only [mem_filter, mem_product, mem_powerset]
      refine ⟨⟨sdiff_subset, fun x hx => mem_compl.2 (mem_sdiff.1 hx).2⟩, card_sdiff_comm (hS.trans hS'k.symm)⟩
    · rintro ⟨U, V⟩ hx
      simp only [mem_filter, mem_product, mem_powerset] at hx
      obtain ⟨⟨hU, hV⟩, hUV⟩ := hx
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      have hd : Disjoint (S \ U) V := disjoint_left.2 fun x hx hx' => mem_compl.1 (hV hx') (mem_sdiff.1 hx).1
      have := card_sdiff_add_card_eq_card hU
      simp only
      rw [card_union_of_disjoint hd]; omega
    · intro S' _
      ext x; simp only [mem_union, mem_sdiff]; tauto
    · rintro ⟨U, V⟩ hx
      simp only [mem_filter, mem_product, mem_powerset] at hx
      obtain ⟨⟨hU, hV⟩, -⟩ := hx
      have hV' : ∀ x ∈ V, x ∉ S := fun x hx => mem_compl.1 (hV hx)
      refine Prod.ext ?_ ?_
      · ext x
        have := @hU x
        have := hV' x
        simp only [mem_union, mem_sdiff]; tauto
      · ext x
        have := hV' x
        simp only [mem_union, mem_sdiff]; tauto
    · intro S' _; rfl
  rw [h2, Finset.sum_filter, Finset.sum_product]
  have h3 : ∀ U ∈ S.powerset, ∑ V ∈ Sᶜ.powerset, (if #U = #V then G #U else 0) = (d.choose #U : ℝ) * G #U := by
    intro U _
    have := Finset.sum_powerset_apply_card (fun m => if #U = m then G #U else 0) (x := Sᶜ)
    rw [this, hSc]
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, mem_range, nsmul_eq_mul]
    split_ifs with h
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [Finset.sum_congr rfl h3, Finset.sum_powerset_apply_card (fun m => (d.choose m : ℝ) * G m), hS]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul, hG]; ring

/-- For a fixed first label set of size k, summing the pair weights over second
sets of size k gives the first set's weight times the binomial match polynomial. -/
private lemma sum_pair_eq_matchProb {k d : ℕ} (hT : Fintype.card ι = k + d) {S : Finset ι} (hS : #S = k) {q ρ : ℝ} :
    ∑ S' ∈ powersetCard k (univ : Finset ι),
        ∏ i, (if i ∈ S then (if i ∈ S' then q ^ 2 + ρ * (q * (1 - q)) else q * (1 - q) * (1 - ρ))
          else (if i ∈ S' then q * (1 - q) * (1 - ρ) else (1 - q) ^ 2 + ρ * (q * (1 - q))))
      = q ^ k * (1 - q) ^ d * matchProb k d ((1 - q) * (1 - ρ)) (q * (1 - ρ)) := by
  rw [sum_pair_card hT hS, matchProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  by_cases hjd : j ≤ d
  · have e1 : q ^ 2 + ρ * (q * (1 - q)) = q * (1 - (1 - q) * (1 - ρ)) := by ring
    have e2 : (1 - q) ^ 2 + ρ * (q * (1 - q)) = (1 - q) * (1 - q * (1 - ρ)) := by ring
    have e3 : (q * (1 - q) * (1 - ρ)) ^ j * (q * (1 - q) * (1 - ρ)) ^ j
        = (q ^ j * ((1 - q) * (1 - ρ)) ^ j) * ((1 - q) ^ j * (q * (1 - ρ)) ^ j) := by
      simp only [← mul_pow]; congr 1; ring
    have e4 : q ^ k = q ^ (k - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk]
    have e5 : (1 - q) ^ d = (1 - q) ^ (d - j) * (1 - q) ^ j := by rw [← pow_add, Nat.sub_add_cancel hjd]
    rw [e1, e2, mul_pow q, mul_pow (1 - q) (1 - q * (1 - ρ)), e4, e5]
    linear_combination ((k.choose j : ℝ) * (d.choose j) * q ^ (k - j) * (1 - (1 - q) * (1 - ρ)) ^ (k - j) * (1 - q) ^ (d - j)
      * (1 - q * (1 - ρ)) ^ (d - j)) * e3
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hjd)]; simp

/-! ### All steps -/

section AllSteps

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The probability that independent labels with the probabilities `r (z i)` have the sum `k`. -/
private noncomputable def countProb (k : ℕ) (r : Ω → ℝ) (z : ι → Ω) : ℝ :=
  ∑ S ∈ powersetCard k (univ : Finset ι), ∏ i, (if i ∈ S then r (z i) else 1 - r (z i))

omit [MeasurableSpace Ω] in
private lemma countProb_nonneg (k : ℕ) {r : Ω → ℝ} (h0 : ∀ x, 0 ≤ r x) (h1 : ∀ x, r x ≤ 1) (z : ι → Ω) : 0 ≤ countProb k r z :=
  Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => by
    split_ifs
    exacts [h0 _, sub_nonneg.2 (h1 _)]

omit [MeasurableSpace Ω] in
/-- The likelihood ratio of random allocation with the labels. -/
private lemma samplerLR_uniform_eq {k d : ℕ} (hT : Fintype.card ι = k + d) {ξ A r : Ω → ℝ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (h1 : ∀ x, A x * r x = s * ξ x) (h2 : ∀ x, A x * (1 - r x) = 1 - s) (z : ι → Ω) :
    samplerLR (uniformSampler ι k) (fun _ : ι => ξ) z
      = (((k + d).choose k : ℝ) * (s ^ k * (1 - s) ^ d))⁻¹ * ((∏ i, A (z i)) * countProb k r z) := by
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  rw [samplerLR, sum_uniformSampler_mul, hT, mul_inv, mul_assoc]
  refine congrArg (((k + d).choose k : ℝ)⁻¹ * ·) ?_
  rw [countProb, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSk : #S = k := (mem_powersetCard.1 hS).2
  have hSc : #Sᶜ = d := by rw [card_compl, hT, hSk]; omega
  have e1 : (∏ i, A (z i)) * ∏ i, (if i ∈ S then r (z i) else 1 - r (z i)) = (∏ i ∈ S, ξ (z i)) * (s ^ k * (1 - s) ^ d) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl S,
      Finset.prod_congr rfl fun i hi => show A (z i) * (if i ∈ S then r (z i) else 1 - r (z i)) = s * ξ (z i) by simp [hi, h1],
      Finset.prod_congr rfl fun i hi => show A (z i) * (if i ∈ S then r (z i) else 1 - r (z i)) = 1 - s by
        simp [mem_compl.1 hi, h2],
      Finset.prod_mul_distrib, prod_const, prod_const, hSk, hSc]
    ring
  rw [e1]
  field_simp

/-- A tangent bound for the power `x ^ (1 + α)`. -/
private lemma rpow_le_tangent {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) :
    x ^ (1 + α) ≤ w ^ α * ((1 - α) * x + α / w * x ^ 2) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hα1) hα0.le zero_le_one (div_nonneg hx hw.le) (by ring)
  rw [Real.one_rpow, one_mul, Real.div_rpow hx hw.le, div_le_iff₀ (Real.rpow_pos_of_pos hw _)] at h
  rw [Real.rpow_one_add' hx (by linarith)]
  calc x * x ^ α ≤ x * (((1 - α) * 1 + α * (x / w)) * w ^ α) := mul_le_mul_of_nonneg_left h hx
    _ = _ := by ring

/-- Integrability and a weighted moment bound for the conditional probability
of exactly k successful labels. Each coordinate has weight g with integral M. -/
private lemma count_moment_le {k d : ℕ} (hT : Fintype.card ι = k + d) (hk : 1 ≤ k) (hd : 1 ≤ d) {g r : Ω → ℝ} (hgm : Measurable g)
    (hrm : Measurable r) (hg0 : ∀ x, 0 < g x) (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) (hgi : Integrable g μ) {M ρ α : ℝ} (hM : 0 < M)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (h0 : ∫ x, g x ∂μ = M) (h1 : ∫ x, g x * r x ∂μ = M * ((k : ℝ) / (k + d)))
    (h2 : ∫ x, g x * r x ^ 2 ∂μ
      = M * (((k : ℝ) / (k + d)) ^ 2 + ρ * ((k : ℝ) / (k + d) * (1 - (k : ℝ) / (k + d))))) :
    Integrable (fun z : ι → Ω => (∏ i, g (z i)) * countProb k r z ^ (1 + α)) (Measure.pi fun _ : ι => μ) ∧
    ∫ z : ι → Ω, (∏ i, g (z i)) * countProb k r z ^ (1 + α) ∂(Measure.pi fun _ : ι => μ)
      ≤ M ^ (k + d) * (((k + d).choose k : ℝ) * ((k : ℝ) / (k + d)) ^ k * ((d : ℝ) / (k + d)) ^ d) ^ (1 + α)
          * Real.exp (α * (2 * (-Real.log (1 - ρ) - ρ))) := by
  set q : ℝ := (k : ℝ) / (k + d) with hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hqd : (d : ℝ) / (k + d) = 1 - q := by rw [hq]; field_simp; ring
  have hq0 : 0 < q := by positivity
  have hq1 : 0 < 1 - q := by rw [← hqd]; positivity
  rw [hqd]
  set P : ℝ := ((k + d).choose k : ℝ) * q ^ k * (1 - q) ^ d with hP
  have hC : (0 : ℝ) < (k + d).choose k := by exact_mod_cast Nat.choose_pos (Nat.le_add_right k d)
  have hP0 : 0 < P := by positivity
  set E : ℝ := Real.exp (2 * (-Real.log (1 - ρ) - ρ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the integrals of one step
  have hbd : ∀ f : Ω → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → Integrable (fun x => g x * f x) μ := fun f hf hf1 =>
    hgi.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg0 x)]
      exact mul_le_of_le_one_right (hg0 x).le (hf1 x))
  have hra : ∀ x, |r x| ≤ 1 := fun x => by rw [abs_of_nonneg (hr0 x)]; exact hr1 x
  have hra' : ∀ x, |1 - r x| ≤ 1 := fun x => by rw [abs_of_nonneg (sub_nonneg.2 (hr1 x))]; linarith [hr0 x]
  have hi1 := hbd r hrm hra
  have hi2 := hbd (fun x => r x ^ 2) (by fun_prop) fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hra x)
  -- the first factor
  set u : Finset ι → ι → Ω → ℝ := fun S i x => if i ∈ S then r x else 1 - r x with hu
  have hum : ∀ S i, Measurable (u S i) := fun S i => by
    rw [hu]; simp only
    split_ifs <;> fun_prop
  have hu1 : ∀ S i x, |u S i x| ≤ 1 := fun S i x => by
    rw [hu]; simp only
    split_ifs
    exacts [hra x, hra' x]
  have hI1 : ∀ S i, ∫ x, g x * u S i x ∂μ = M * (if i ∈ S then q else 1 - q) := fun S i => by
    rw [hu]; simp only
    split_ifs
    · exact h1
    · simp only [mul_sub, mul_one]
      rw [integral_sub hgi hi1, h0, h1]
  have hI2 : ∀ S S' i, ∫ x, g x * (u S i x * u S' i x) ∂μ
      = M * (if i ∈ S then (if i ∈ S' then q ^ 2 + ρ * (q * (1 - q)) else q * (1 - q) * (1 - ρ))
          else (if i ∈ S' then q * (1 - q) * (1 - ρ) else (1 - q) ^ 2 + ρ * (q * (1 - q)))) := fun S S' i => by
    have e1 : ∫ x, (g x * r x - g x * r x ^ 2) ∂μ = M * (q * (1 - q) * (1 - ρ)) := by
      rw [integral_sub hi1 hi2, h1, h2]; ring
    have i3 : Integrable (fun x => g x - 2 * (g x * r x)) μ := hgi.sub (hi1.const_mul 2)
    have e2 : ∫ x, (g x - 2 * (g x * r x) + g x * r x ^ 2) ∂μ = M * ((1 - q) ^ 2 + ρ * (q * (1 - q))) := by
      rw [integral_add i3 hi2, integral_sub hgi (hi1.const_mul 2), integral_const_mul, h0, h1, h2]; ring
    rw [hu]; simp only
    split_ifs
    · rw [← h2]; exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    · rw [← e1]; exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    · rw [← e1]; exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    · rw [← e2]; exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  -- the products
  have hG1 : ∀ z : ι → Ω, (∏ i, g (z i)) * countProb k r z
      = ∑ S ∈ powersetCard k (univ : Finset ι), ∏ i, g (z i) * u S i (z i) := fun z => by
    rw [countProb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => Finset.prod_mul_distrib.symm
  have hG2 : ∀ z : ι → Ω, (∏ i, g (z i)) * countProb k r z ^ 2
      = ∑ S ∈ powersetCard k (univ : Finset ι), ∑ S' ∈ powersetCard k (univ : Finset ι),
          ∏ i, g (z i) * (u S i (z i) * u S' i (z i)) := fun z => by
    rw [countProb, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S' _ => by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have j1 : ∀ S, Integrable (fun z : ι → Ω => ∏ i, g (z i) * u S i (z i)) (Measure.pi fun _ : ι => μ) := fun S =>
    Integrable.fintype_prod_dep (f := fun i x => g x * u S i x) fun i => hbd _ (hum S i) (hu1 S i)
  have j2 : ∀ S S', Integrable (fun z : ι → Ω => ∏ i, g (z i) * (u S i (z i) * u S' i (z i))) (Measure.pi fun _ : ι => μ) :=
    fun S S' => Integrable.fintype_prod_dep (f := fun i x => g x * (u S i x * u S' i x)) fun i =>
      hbd _ ((hum S i).mul (hum S' i)) fun x => by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hu1 S i x)).trans (hu1 S' i x)
  have J1 : Integrable (fun z : ι → Ω => (∏ i, g (z i)) * countProb k r z) (Measure.pi fun _ : ι => μ) := by
    simp only [hG1]; exact integrable_finsetSum _ fun S _ => j1 S
  have J2 : Integrable (fun z : ι → Ω => (∏ i, g (z i)) * countProb k r z ^ 2) (Measure.pi fun _ : ι => μ) := by
    simp only [hG2]; exact integrable_finsetSum _ fun S _ => integrable_finsetSum _ fun S' _ => j2 S S'
  have V1 : ∫ z : ι → Ω, (∏ i, g (z i)) * countProb k r z ∂(Measure.pi fun _ : ι => μ) = M ^ (k + d) * P := by
    simp only [hG1]
    rw [integral_finsetSum _ fun S _ => j1 S]
    have e : ∀ S ∈ powersetCard k (univ : Finset ι),
        ∫ z : ι → Ω, ∏ i, g (z i) * u S i (z i) ∂(Measure.pi fun _ : ι => μ) = M ^ (k + d) * (q ^ k * (1 - q) ^ d) := by
      intro S hS
      have hSk : #S = k := (mem_powersetCard.1 hS).2
      have hSc : #Sᶜ = d := by rw [card_compl, hT, hSk]; omega
      rw [integral_fintype_prod_eq_prod fun i x => g x * u S i x]
      simp only [hI1]
      rw [Finset.prod_mul_distrib, prod_const, card_univ, hT, ← Finset.prod_mul_prod_compl S,
        Finset.prod_congr rfl fun i hi => show (if i ∈ S then q else 1 - q) = q by simp [hi],
        Finset.prod_congr rfl fun i hi => show (if i ∈ S then q else 1 - q) = 1 - q by simp [mem_compl.1 hi],
        prod_const, prod_const, hSk, hSc]
    rw [Finset.sum_congr rfl e, sum_const, card_powersetCard, card_univ, hT, nsmul_eq_mul, hP]
    ring
  have V2 : ∫ z : ι → Ω, (∏ i, g (z i)) * countProb k r z ^ 2 ∂(Measure.pi fun _ : ι => μ) ≤ M ^ (k + d) * P * (P * E) := by
    have hm := matchProb_le hk hd hρ0 hρ1
    rw [hqd, ← hq, ← hP, ← hE] at hm
    simp only [hG2]
    rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun S' _ => j2 S S']
    have e : ∀ S ∈ powersetCard k (univ : Finset ι),
        ∫ z : ι → Ω, ∑ S' ∈ powersetCard k (univ : Finset ι), ∏ i, g (z i) * (u S i (z i) * u S' i (z i))
          ∂(Measure.pi fun _ : ι => μ)
        = M ^ (k + d) * (q ^ k * (1 - q) ^ d * matchProb k d ((1 - q) * (1 - ρ)) (q * (1 - ρ))) := by
      intro S hS
      rw [integral_finsetSum _ fun S' _ => j2 S S', ← sum_pair_eq_matchProb hT (mem_powersetCard.1 hS).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S' _ => ?_
      rw [integral_fintype_prod_eq_prod fun i x => g x * (u S i x * u S' i x)]
      simp only [hI2]
      rw [Finset.prod_mul_distrib, prod_const, card_univ, hT]
    rw [Finset.sum_congr rfl e, sum_const, card_powersetCard, card_univ, hT, nsmul_eq_mul]
    calc _ = M ^ (k + d) * P * matchProb k d ((1 - q) * (1 - ρ)) (q * (1 - ρ)) := by rw [hP]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  -- the power `1 + α`
  have hw : 0 < P * E := mul_pos hP0 hE0
  have hGp : ∀ z : ι → Ω, 0 ≤ ∏ i, g (z i) := fun z => Finset.prod_nonneg fun i _ => (hg0 _).le
  have hc0 := countProb_nonneg (ι := ι) k hr0 hr1
  have hpt : ∀ z : ι → Ω, (∏ i, g (z i)) * countProb k r z ^ (1 + α)
      ≤ (P * E) ^ α * (1 - α) * ((∏ i, g (z i)) * countProb k r z)
        + (P * E) ^ α * (α / (P * E)) * ((∏ i, g (z i)) * countProb k r z ^ 2) := fun z =>
    (mul_le_mul_of_nonneg_left (rpow_le_tangent hα0 hα1 (hc0 z) hw) (hGp z)).trans_eq (by ring)
  have hJ := (J1.const_mul ((P * E) ^ α * (1 - α))).add (J2.const_mul ((P * E) ^ α * (α / (P * E))))
  have hcm : Measurable (countProb (ι := ι) k r) := by
    unfold countProb
    exact Finset.measurable_sum _ fun S _ => Finset.measurable_prod _ fun i _ =>
      (hum S i).comp (measurable_pi_apply i)
  have hGm : Measurable fun z : ι → Ω => ∏ i, g (z i) :=
    Finset.measurable_prod _ fun i _ => hgm.comp (measurable_pi_apply i)
  have hI : Integrable (fun z : ι → Ω => (∏ i, g (z i)) * countProb k r z ^ (1 + α)) (Measure.pi fun _ : ι => μ) :=
    hJ.mono' (hGm.mul (hcm.pow_const _)).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hGp z) (Real.rpow_nonneg (hc0 z) _))]; exact hpt z)
  refine ⟨hI, (integral_mono hI hJ hpt).trans ?_⟩
  have e1 : (P * E) ^ α * P = P ^ (1 + α) * Real.exp (α * (2 * (-Real.log (1 - ρ) - ρ))) := by
    rw [Real.mul_rpow hP0.le hE0.le, Real.rpow_one_add' hP0.le (by linarith), hE, ← Real.exp_mul]
    ring_nf
  calc _ = (P * E) ^ α * (1 - α) * (M ^ (k + d) * P)
        + (P * E) ^ α * (α / (P * E)) * ∫ z : ι → Ω, (∏ i, g (z i)) * countProb k r z ^ 2 ∂(Measure.pi fun _ : ι => μ) := by
        rw [← V1, ← integral_const_mul, ← integral_const_mul, ← integral_add (J1.const_mul _) (J2.const_mul _)]
        rfl
    _ ≤ (P * E) ^ α * (1 - α) * (M ^ (k + d) * P) + (P * E) ^ α * (α / (P * E)) * (M ^ (k + d) * P * (P * E)) := by
        gcongr
    _ = M ^ (k + d) * ((P * E) ^ α * P) := by field_simp; ring
    _ = _ := by rw [e1]; ring

end AllSteps

/-- The likelihood ratio of Poisson sampling with one rate is a product. -/
private lemma samplerLR_poisson_eq {Ω : Type*} (q : ℝ) (ξ : Ω → ℝ) (z : ι → Ω) :
    samplerLR (poissonSampler fun _ : ι => q) (fun _ : ι => ξ) z = ∏ i, (1 - q + q * ξ (z i)) := by
  have h := Fintype.prod_add (fun i => q * ξ (z i)) fun _ : ι => 1 - q
  rw [samplerLR]
  calc _ = ∑ S : Finset ι, (∏ i ∈ S, q * ξ (z i)) * ∏ i ∈ Sᶜ, (1 - q) :=
        Finset.sum_congr rfl fun S _ => by rw [poissonSampler, Finset.prod_mul_distrib]; ring
    _ = _ := by rw [← h]; exact Finset.prod_congr rfl fun i _ => add_comm _ _

/-- The likelihood ratio of independent epochs is a product, for arbitrary noise. -/
private lemma samplerLR_block' {Ω : Type*} (π : Finset ι → ℝ) (ξ : Ω → ℝ) (x : κ × ι → Ω) :
    samplerLR (blockSampler fun _ : κ => π) (fun _ : κ × ι => ξ) x
      = ∏ e, samplerLR π (fun _ : ι => ξ) fun i => x (e, i) := by
  rw [samplerLR, sum_blockSampler_mul]
  have h1 : ∀ s : κ → Finset ι, ∏ y ∈ (epochEquiv κ ι).symm s, ξ (x y) = ∏ e, ∏ i ∈ s e, ξ (x (e, i)) := by
    intro s
    have h2 : (epochEquiv κ ι).symm s = univ.filter fun y : κ × ι => y.2 ∈ s y.1 := rfl
    rw [h2, Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun e _ => by simp
  simp only [h1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun e S => π S * ∏ i ∈ S, ξ (x (e, i))]
  rfl

/-- The moment of independent epochs is a power of the moment of one epoch, for arbitrary noise. -/
private lemma integral_block_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ}
    (hm : Measurable ξ) (h0 : ∀ x, 0 ≤ ξ x) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (p : ℝ) :
    ∫ z, samplerLR (blockSampler fun _ : κ => π) (fun _ : κ × ι => ξ) z ^ p ∂(Measure.pi fun _ : κ × ι => μ)
      = (∫ z, samplerLR π (fun _ : ι => ξ) z ^ p ∂(Measure.pi fun _ : ι => μ)) ^ Fintype.card κ := by
  have h := Measure.infinitePi_map_curry (fun (_ : κ) (_ : ι) => μ)
  simp only [Measure.infinitePi_eq_pi] at h
  have hg : Measurable fun z : ι → Ω => samplerLR π (fun _ : ι => ξ) z ^ p := by
    refine Measurable.pow_const ?_ p
    unfold samplerLR
    exact Finset.measurable_sum _ fun S _ => (Finset.measurable_prod _ fun i _ =>
      hm.comp (measurable_pi_apply i)).const_mul _
  have hn : ∀ z : ι → Ω, 0 ≤ samplerLR π (fun _ : ι => ξ) z := fun z =>
    Finset.sum_nonneg fun S _ => mul_nonneg (hπ S) (Finset.prod_nonneg fun _ _ => h0 _)
  have hm' : Measurable fun y : κ → ι → Ω => ∏ e, samplerLR π (fun _ : ι => ξ) (y e) ^ p :=
    Finset.measurable_prod _ fun e _ => hg.comp (measurable_pi_apply e)
  rw [← integral_fintype_prod_eq_pow (ι := κ) fun z => samplerLR π (fun _ : ι => ξ) z ^ p, ← h,
    integral_map (by fun_prop) hm'.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [samplerLR_block', ← Real.finsetProd_rpow _ _ fun e _ => hn _]
  rfl

/-! ### The main statements -/

/-- In one epoch, uniform allocation has remove moment at most that of Poisson
sampling at rate `k / T` when `1 < p ≤ 2` and `p (p - 1) k (T - k) / T ≥ 2`.
Under the reference product law the steps use the same measurable nonnegative
likelihood ratio ξ of mean one and finite moment of order p. -/
theorem uniform_rpow_le_of_large [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ}
    (hm : Measurable ξ) (h0 : ∀ x, 0 ≤ ξ x) (h1 : ∫ x, ξ x ∂μ = 1) {k : ℕ} (hk : k ≤ Fintype.card ι) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hp : Integrable (fun x => ξ x ^ p) μ)
    (hv : 2 ≤ p * (p - 1) * ((k : ℝ) * (Fintype.card ι - k) / Fintype.card ι)) :
    ∫ z, samplerLR (uniformSampler ι k) (fun _ : ι => ξ) z ^ p ∂(Measure.pi fun _ : ι => μ)
      ≤ ∫ z, samplerLR (poissonSampler fun _ : ι => (k : ℝ) / Fintype.card ι) (fun _ : ι => ξ) z ^ p ∂(Measure.pi fun _ : ι => μ) := by
  obtain ⟨α, rfl⟩ : ∃ α, p = 1 + α := ⟨p - 1, by ring⟩
  have hα0 : 0 < α := by linarith
  have hα1 : α ≤ 1 := by linarith
  -- the hypothesis `hv` excludes `k = 0` and `k = T`
  obtain ⟨d, hT⟩ := Nat.exists_eq_add_of_le hk
  have hTR : (Fintype.card ι : ℝ) = k + d := by rw [hT]; push_cast; ring
  rw [hTR] at hv ⊢
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · norm_num at hv
    · exact h
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · norm_num at hv
    · exact h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hqd : (d : ℝ) / (k + d) = 1 - (k : ℝ) / (k + d) := by field_simp; ring
  have hTq : ((k : ℝ) + d) * ((k : ℝ) / (k + d)) = k := by field_simp
  have hTd : ((k : ℝ) + d) * (1 - (k : ℝ) / (k + d)) = d := by rw [← hqd]; field_simp
  have hq0 : 0 < (k : ℝ) / (k + d) := by positivity
  have hq1 : 0 < 1 - (k : ℝ) / (k + d) := by rw [← hqd]; positivity
  obtain ⟨s, ρ, M, A, r, hs0, hs1, hρ0, hρ1, hM, hAm, hrm, hA, hr0, hr1, hAr, hAr', hgi, e0, e1, e2, hodds, hJ⟩ :=
    one_step hm h0 h1 hα0 hα1 hp hq0 (sub_pos.1 hq1)
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  -- random allocation
  have hU := (count_moment_le hT hk1 hd1 (hAm.pow_const (1 + α)) hrm (fun x => Real.rpow_pos_of_pos (hA x) _) hr0 hr1 hgi hM hρ0 hρ1
    hα0 hα1 e0 e1 e2).2
  rw [hqd] at hU
  have hexp := label_exponent hq0 (sub_pos.1 hq1) hα0 hα1 hρ0 hρ1 hs0 hs1 (add_pos hk0 hd0) hodds (hv.trans_eq (by
    rw [hTq]; field_simp; ring))
  set q : ℝ := (k : ℝ) / (k + d) with hq
  set X : ℝ := α * (2 * (-Real.log (1 - ρ) - ρ)) with hX
  set C : ℝ := ((k + d).choose k : ℝ) with hCd
  have hC : 0 < C := by rw [hCd]; exact_mod_cast Nat.choose_pos (Nat.le_add_right k d)
  set D : ℝ := q * (q / s) + (1 - q) * ((1 - q) / (1 - s)) with hD
  have hD0 : 0 < D := by positivity
  have hL : ∫ z, samplerLR (uniformSampler ι k) (fun _ : ι => ξ) z ^ (1 + α) ∂(Measure.pi fun _ : ι => μ)
      ≤ (C * (s ^ k * (1 - s) ^ d))⁻¹ ^ (1 + α) * (M ^ (k + d) * (C * q ^ k * (1 - q) ^ d) ^ (1 + α) * Real.exp X) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hU (by positivity))
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have g0 : 0 ≤ ∏ i, A (z i) := Finset.prod_nonneg fun i _ => (hA _).le
    simp only
    rw [samplerLR_uniform_eq hT hs0 hs1 hAr hAr' z, Real.mul_rpow (by positivity) (mul_nonneg g0 (countProb_nonneg k hr0 hr1 z)),
      Real.mul_rpow g0 (countProb_nonneg k hr0 hr1 z), Real.finsetProd_rpow _ _ fun i _ => (hA _).le]
  -- Poisson sampling
  have hR : (M * D ^ (1 + α)) ^ (k + d)
      ≤ ∫ z, samplerLR (poissonSampler fun _ : ι => q) (fun _ : ι => ξ) z ^ (1 + α) ∂(Measure.pi fun _ : ι => μ) := by
    refine (pow_le_pow_left₀ (by positivity) hJ (k + d)).trans_eq ?_
    rw [← hT, ← integral_fintype_prod_eq_pow (ι := ι) fun x => (1 - q + q * ξ x) ^ (1 + α)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [samplerLR_poisson_eq, Real.finsetProd_rpow _ _ fun i _ => add_nonneg hq1.le (mul_nonneg hq0.le (h0 _))]
  refine hL.trans (le_trans ?_ hR)
  -- the exponents
  have b1 : 0 < q / s := by positivity
  have b2 : 0 < (1 - q) / (1 - s) := by positivity
  have f1 : (C * (s ^ k * (1 - s) ^ d))⁻¹ ^ (1 + α) * (C * q ^ k * (1 - q) ^ d) ^ (1 + α)
      = Real.exp ((1 + α) * (k * Real.log (q / s) + d * Real.log ((1 - q) / (1 - s)))) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have : (C * (s ^ k * (1 - s) ^ d))⁻¹ * (C * q ^ k * (1 - q) ^ d) = (q / s) ^ k * ((1 - q) / (1 - s)) ^ d := by
      rw [div_pow q s, div_pow (1 - q) (1 - s)]; field_simp
    rw [this, Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      mul_comm (1 + α)]
  have f2 : (D ^ (1 + α)) ^ (k + d) = Real.exp ((1 + α) * (k + d) * Real.log D) := by
    rw [Real.rpow_def_of_pos hD0, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  calc _ = M ^ (k + d) * (((C * (s ^ k * (1 - s) ^ d))⁻¹ ^ (1 + α) * (C * q ^ k * (1 - q) ^ d) ^ (1 + α)) * Real.exp X) := by ring
    _ ≤ M ^ (k + d) * (D ^ (1 + α)) ^ (k + d) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [f1, f2, ← Real.exp_add, Real.exp_le_exp]
        have k1 : (k : ℝ) * Real.log (q / s) = (k + d) * q * Real.log (q / s) := by rw [hTq]
        have k2 : (d : ℝ) * Real.log ((1 - q) / (1 - s)) = (k + d) * (1 - q) * Real.log ((1 - q) / (1 - s)) := by rw [hTd]
        rw [k1, k2]
        linarith
    _ = _ := (mul_pow _ _ _).symm

/-- The remove moment comparison in `uniform_rpow_le_of_large` for any finite
number of independent epochs, with the same step law, k and T in every epoch. -/
theorem uniform_block_rpow_le_of_large [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ}
    (hm : Measurable ξ) (h0 : ∀ x, 0 ≤ ξ x) (h1 : ∫ x, ξ x ∂μ = 1) {k : ℕ} (hk : k ≤ Fintype.card ι) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hp : Integrable (fun x => ξ x ^ p) μ)
    (hv : 2 ≤ p * (p - 1) * ((k : ℝ) * (Fintype.card ι - k) / Fintype.card ι)) :
    ∫ z, samplerLR (blockSampler fun _ : κ => uniformSampler ι k) (fun _ : κ × ι => ξ) z ^ p ∂(Measure.pi fun _ : κ × ι => μ)
      ≤ ∫ z, samplerLR (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) (fun _ : κ × ι => ξ) z ^ p
          ∂(Measure.pi fun _ : κ × ι => μ) := by
  have hq0 : (0 : ℝ) ≤ (k : ℝ) / Fintype.card ι := by positivity
  have hq1 : (k : ℝ) / Fintype.card ι ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  have hπ := (isSampler_uniform hk).1
  rw [← blockSampler_poisson fun (_ : κ) (_ : ι) => (k : ℝ) / Fintype.card ι, integral_block_rpow hm h0 hπ,
    integral_block_rpow hm h0 (isSampler_poisson (fun _ => hq0) fun _ => hq1).1]
  refine pow_le_pow_left₀ (integral_nonneg fun z => Real.rpow_nonneg ?_ _) (uniform_rpow_le_of_large hm h0 h1 hk hp1 hp2 hp hv) _
  exact Finset.sum_nonneg fun S _ => mul_nonneg (hπ S) (Finset.prod_nonneg fun _ _ => h0 _)

/-- For independent Gaussian steps with common standardized shift a and any
finite number of independent epochs, both allocation directions are bounded
by the Poisson remove moment at rate `k / T` for every real `α > 1` satisfying
`α (α - 1) k (T - k) / T ≥ 2`. -/
theorem uniform_two_sided_of_large [Nonempty ι] {k : ℕ} (hk : k ≤ Fintype.card ι) (a : ℝ) {α : ℝ} (hα : 1 < α)
    (hv : 2 ≤ α * (α - 1) * ((k : ℝ) * (Fintype.card ι - k) / Fintype.card ι)) :
    max (samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a α)
        (samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a (1 - α))
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a α := by
  rcases le_or_gt (3 / 2) α with h | h
  · exact uniform_two_sided hk a h
  -- the moments of one step
  have hi : ∀ t : ℝ, Integrable (fun z => stepRatio a z ^ t) (gaussianReal 0 1) := fun t => by
    have e : ∀ z, stepRatio a z ^ t = Real.exp (-(t * a ^ 2 / 2)) * Real.exp (t * a * z) := fun z => by
      rw [stepRatio, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    simp only [e]
    exact (integrable_exp_mul_gaussianReal _).const_mul _
  have h1 : ∫ z, stepRatio a z ∂(gaussianReal 0 1) = 1 := by
    have e : ∀ z, stepRatio a z = Real.exp (-(a ^ 2 / 2)) * Real.exp (a * z) := fun z => by
      rw [stepRatio, ← Real.exp_add]; congr 1; ring
    have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
    simp only [mgf, id] at h2
    simp only [e]
    rw [integral_const_mul, h2, ← Real.exp_add]
    simp
  have h3 := uniform_block_rpow_le_of_large (κ := κ) (ι := ι) (μ := gaussianReal 0 1) (ξ := stepRatio a)
    (by unfold stepRatio; fun_prop) (fun z => (Real.exp_pos _).le) h1 hk hα (by linarith) (hi α) hv
  exact max_le h3 ((uniform_add_moment_le hk a hα.le).trans h3)

end DPLean
