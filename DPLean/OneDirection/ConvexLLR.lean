import DPLean.OneDirection.EhrhardPi
import DPLean.OneDirection.Compare

/-!
# A convex log-likelihood ratio gives one worst direction
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The multiplier `exp (δ g - δ²/2)` of one extra Gaussian step. -/
noncomputable def gstep (δ g : ℝ) : ℝ := Real.exp (δ * g - δ ^ 2 / 2)

lemma gstep_eq (δ g : ℝ) : gstep δ g = Real.exp (-(δ ^ 2 / 2)) * Real.exp (δ * g) := by
  rw [gstep, ← Real.exp_add]; congr 1; ring

lemma integrable_gstep (δ : ℝ) : Integrable (gstep δ) (gaussianReal 0 1) := by
  have h : gstep δ = fun g => Real.exp (-(δ ^ 2 / 2)) * Real.exp (δ * g) := by
    funext g; exact gstep_eq δ g
  rw [h]
  exact (integrable_exp_mul_gaussianReal δ).const_mul _

lemma integral_exp_mul_std (t : ℝ) :
    ∫ g, Real.exp (t * g) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using h

lemma integral_gstep (δ : ℝ) : ∫ g, gstep δ g ∂(gaussianReal 0 1) = 1 := by
  simp_rw [gstep_eq]
  rw [integral_const_mul, integral_exp_mul_std, ← Real.exp_add]
  simp

lemma gstep_sq (δ g : ℝ) :
    gstep δ g ^ 2 = Real.exp (-(δ ^ 2)) * Real.exp ((2 * δ) * g) := by
  rw [gstep, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

/-- The `L¹` distance of the multiplier from `1` is at most `3 δ / 2`. -/
lemma integral_abs_gstep_sub_one {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |gstep δ g - 1| ∂(gaussianReal 0 1) ≤ 3 / 2 * δ := by
  have hsq : Integrable (fun g => gstep δ g ^ 2) (gaussianReal 0 1) := by
    simp_rw [gstep_sq]
    exact (integrable_exp_mul_gaussianReal (2 * δ)).const_mul _
  have hsqv : ∫ g, gstep δ g ^ 2 ∂(gaussianReal 0 1) = Real.exp (δ ^ 2) := by
    simp_rw [gstep_sq]
    rw [integral_const_mul, integral_exp_mul_std, ← Real.exp_add]
    congr 1; ring
  have hb : ∀ g, |gstep δ g - 1|
      ≤ (2 * δ)⁻¹ * (gstep δ g ^ 2 - 2 * gstep δ g) + ((2 * δ)⁻¹ + δ / 2) := by
    intro g
    have h1 : 0 ≤ (|gstep δ g - 1| - δ) ^ 2 := sq_nonneg _
    have h2 : |gstep δ g - 1| ^ 2 = (gstep δ g - 1) ^ 2 := sq_abs _
    have h3 : (2 * δ)⁻¹ * (gstep δ g ^ 2 - 2 * gstep δ g) + ((2 * δ)⁻¹ + δ / 2)
        = (2 * δ)⁻¹ * ((gstep δ g - 1) ^ 2 + δ ^ 2) := by
      field_simp; ring
    rw [h3, ← h2, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hi : Integrable (fun g => gstep δ g ^ 2 - 2 * gstep δ g) (gaussianReal 0 1) :=
    hsq.sub ((integrable_gstep δ).const_mul 2)
  have hexp : Real.exp (δ ^ 2) - 1 ≤ 2 * δ ^ 2 := by
    have h0 : 0 ≤ δ ^ 2 := sq_nonneg δ
    have h := Real.abs_exp_sub_one_le (x := δ ^ 2)
      (by rw [abs_of_nonneg h0]; nlinarith)
    rw [abs_of_nonneg h0] at h
    exact (le_abs_self _).trans h
  calc ∫ g, |gstep δ g - 1| ∂(gaussianReal 0 1)
      ≤ ∫ g, ((2 * δ)⁻¹ * (gstep δ g ^ 2 - 2 * gstep δ g) + ((2 * δ)⁻¹ + δ / 2))
          ∂(gaussianReal 0 1) :=
        integral_mono (((integrable_gstep δ).sub (integrable_const 1)).abs)
          ((hi.const_mul _).add (integrable_const _)) hb
    _ = (2 * δ)⁻¹ * (Real.exp (δ ^ 2) - 1) + δ / 2 := by
        rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
          integral_sub hsq ((integrable_gstep δ).const_mul 2), integral_const_mul, hsqv,
          integral_gstep]
        simp
        ring
    _ ≤ (2 * δ)⁻¹ * (2 * δ ^ 2) + δ / 2 := by gcongr
    _ = 3 / 2 * δ := by field_simp; ring

/-- The payoff difference `J₀` is `(1 + c)`-Lipschitz in the likelihood ratio. -/
lemma payoff_lipschitz {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    (max (a - c) 0 - max (1 - c * a) 0) - (max (b - c) 0 - max (1 - c * b) 0)
      ≤ (1 + c) * |a - b| := by
  have h1 := (le_abs_self _).trans (abs_max_sub_max_le_abs (a - c) (b - c) 0)
  have h2 := (le_abs_self _).trans (abs_max_sub_max_le_abs (1 - c * b) (1 - c * a) 0)
  have e1 : a - c - (b - c) = a - b := by ring
  have e2 : |1 - c * b - (1 - c * a)| = c * |a - b| := by
    rw [show 1 - c * b - (1 - c * a) = c * (a - b) by ring, abs_mul, abs_of_nonneg hc]
  rw [e1] at h1
  rw [e2] at h2
  linarith

section Smooth

variable {ι : Type*} [Fintype ι] {ψ : (ι → ℝ) → ℝ} {Λ : ℝ≥0}

/-- The CDF of the law of `ψ x + δ g - δ²/2`, written with a probit mean. -/
lemma smoothed_cdf (hψ : Measurable ψ) {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    (((stdPi ι).prod (gaussianReal 0 1)).map
        (fun p : (ι → ℝ) × ℝ => ψ p.1 + (δ * p.2 - δ ^ 2 / 2))).real (Iic k)
      = Phi (probitMean (stdPi ι) (fun x => (k + δ ^ 2 / 2 - ψ x) / δ)) := by
  have hS : Measurable (fun p : (ι → ℝ) × ℝ => ψ p.1 + (δ * p.2 - δ ^ 2 / 2)) := by fun_prop
  have hh : Measurable (fun x => (k + δ ^ 2 / 2 - ψ x) / δ) := by fun_prop
  rw [Phi_probitMean hh, map_measureReal_apply hS measurableSet_Iic, measureReal_def,
    Measure.prod_apply (hS measurableSet_Iic),
    ← integral_toReal (measurable_measure_prodMk_left (hS measurableSet_Iic)).aemeasurable
      (ae_of_all _ fun x => measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Phi, measureReal_def]
  congr 2
  ext g
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hδ]
  constructor <;> intro h <;> linarith

/-- The smoothed comparison, for each `δ > 0`. -/
lemma smoothed_compare (hconv : ConvexOn ℝ univ ψ) (hlip : LipschitzWith Λ ψ)
    (hint : Integrable (fun x => Real.exp (ψ x)) (stdPi ι))
    (hnorm : ∫ x, Real.exp (ψ x) ∂(stdPi ι) = 1) {c : ℝ} (hc : 1 ≤ c) {δ : ℝ} (hδ : 0 < δ) :
    ∫ p : (ι → ℝ) × ℝ, max (1 - c * (Real.exp (ψ p.1) * gstep δ p.2)) 0
        ∂((stdPi ι).prod (gaussianReal 0 1))
      ≤ ∫ p : (ι → ℝ) × ℝ, max (Real.exp (ψ p.1) * gstep δ p.2 - c) 0
        ∂((stdPi ι).prod (gaussianReal 0 1)) := by
  have hψ : Measurable ψ := hlip.continuous.measurable
  set S : (ι → ℝ) × ℝ → ℝ := fun p => ψ p.1 + (δ * p.2 - δ ^ 2 / 2) with hSdef
  have hS : Measurable S := by fun_prop
  have hexpS : ∀ p, Real.exp (S p) = Real.exp (ψ p.1) * gstep δ p.2 := fun p => by
    rw [hSdef, gstep, ← Real.exp_add]
  have hprod := hint.mul_prod (integrable_gstep δ)
  have hi : Integrable (fun s => Real.exp s) (((stdPi ι).prod (gaussianReal 0 1)).map S) := by
    rw [integrable_map_measure Real.measurable_exp.aestronglyMeasurable hS.aemeasurable]
    exact hprod.congr (ae_of_all _ fun p => (hexpS p).symm)
  have hn : ∫ s, Real.exp s ∂(((stdPi ι).prod (gaussianReal 0 1)).map S) = 1 := by
    rw [integral_map hS.aemeasurable Real.measurable_exp.aestronglyMeasurable]
    simp_rw [hexpS]
    rw [integral_prod_mul (fun x => Real.exp (ψ x)) (gstep δ), hnorm, integral_gstep, one_mul]
  have key := compare_of_concave_probit (concaveOn_probitMean_gap hconv hlip hδ (δ ^ 2 / 2))
    (smoothed_cdf hψ hδ) hi hn hc
  rw [integral_map hS.aemeasurable (by fun_prop), integral_map hS.aemeasurable (by fun_prop)]
    at key
  simpa only [hexpS] using key

end Smooth

/-- **Theorem A.** The law of a convex function of a Gaussian vector is the law of a convex
function of one Gaussian (Ehrhard; Fernández-Unzueta, Melbourne and Palafox-Castillo, arXiv
2510.06676). The comparison of the two directions uses this fact. Let `ψ` be convex and Lipschitz with `∫ e^ψ dγ = 1` for the standard
Gaussian measure `γ`. Then for each `c ≥ 1`, `∫ (1 - c e^ψ)₊ dγ ≤ ∫ (e^ψ - c)₊ dγ`. -/
theorem convex_llr_one_direction {ι : Type*} [Fintype ι] {ψ : (ι → ℝ) → ℝ} {Λ : ℝ≥0}
    (hconv : ConvexOn ℝ univ ψ) (hlip : LipschitzWith Λ ψ)
    (hint : Integrable (fun x => Real.exp (ψ x)) (stdPi ι))
    (hnorm : ∫ x, Real.exp (ψ x) ∂(stdPi ι) = 1) {c : ℝ} (hc : 1 ≤ c) :
    ∫ x, max (1 - c * Real.exp (ψ x)) 0 ∂(stdPi ι)
      ≤ ∫ x, max (Real.exp (ψ x) - c) 0 ∂(stdPi ι) := by
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hU : ∀ {Ω : Type _} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {e : Ω → ℝ}, Integrable e μ → Integrable (fun x => max (e x - c) 0) μ :=
    fun he => (he.sub (integrable_const c)).pos_part
  have hD : ∀ {Ω : Type _} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {e : Ω → ℝ}, Integrable e μ → Integrable (fun x => max (1 - c * e x) 0) μ :=
    fun he => ((integrable_const 1).sub (he.const_mul c)).pos_part
  -- the error for each `δ ∈ (0, 1]`
  have main : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ x, max (1 - c * Real.exp (ψ x)) 0 ∂(stdPi ι)
        ≤ ∫ x, max (Real.exp (ψ x) - c) 0 ∂(stdPi ι) + (1 + c) * (3 / 2) * δ := by
    intro δ hδ hδ1
    set P := (stdPi ι).prod (gaussianReal 0 1)
    have hE : Integrable (fun p : (ι → ℝ) × ℝ => Real.exp (ψ p.1) * gstep δ p.2) P :=
      hint.mul_prod (integrable_gstep δ)
    have hE0 : Integrable (fun p : (ι → ℝ) × ℝ => Real.exp (ψ p.1)) P := hint.comp_fst _
    have hR : Integrable (fun p : (ι → ℝ) × ℝ => Real.exp (ψ p.1) * |gstep δ p.2 - 1|) P :=
      hint.mul_prod ((integrable_gstep δ).sub (integrable_const 1)).abs
    have hRv : ∫ p, Real.exp (ψ p.1) * |gstep δ p.2 - 1| ∂P ≤ 3 / 2 * δ := by
      rw [integral_prod_mul (fun x => Real.exp (ψ x)) (fun g => |gstep δ g - 1|), hnorm, one_mul]
      exact integral_abs_gstep_sub_one hδ hδ1
    have hsm := smoothed_compare hconv hlip hint hnorm hc hδ
    have hfst : ∀ f : (ι → ℝ) → ℝ, ∫ p, f p.1 ∂P = ∫ x, f x ∂(stdPi ι) := fun f => by
      rw [integral_fun_fst]; simp
    have hJ : Integrable (fun p : (ι → ℝ) × ℝ => max (Real.exp (ψ p.1) * gstep δ p.2 - c) 0
        - max (1 - c * (Real.exp (ψ p.1) * gstep δ p.2)) 0) P := (hU hE).sub (hD hE)
    have hJ0 : Integrable (fun p : (ι → ℝ) × ℝ => max (Real.exp (ψ p.1) - c) 0
        - max (1 - c * Real.exp (ψ p.1)) 0) P := (hU hE0).sub (hD hE0)
    have hle : ∫ p, ((max (Real.exp (ψ p.1) * gstep δ p.2 - c) 0
          - max (1 - c * (Real.exp (ψ p.1) * gstep δ p.2)) 0)
          - (max (Real.exp (ψ p.1) - c) 0 - max (1 - c * Real.exp (ψ p.1)) 0)) ∂P
        ≤ ∫ p, (1 + c) * (Real.exp (ψ p.1) * |gstep δ p.2 - 1|) ∂P := by
      refine integral_mono (hJ.sub hJ0)
        (hR.const_mul _) fun p => ?_
      refine (payoff_lipschitz hc0 _ _).trans (le_of_eq ?_)
      rw [show Real.exp (ψ p.1) * gstep δ p.2 - Real.exp (ψ p.1)
        = Real.exp (ψ p.1) * (gstep δ p.2 - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [integral_sub hJ hJ0, integral_sub (hU hE) (hD hE), integral_sub (hU hE0) (hD hE0),
      integral_const_mul,
      hfst (fun x => max (Real.exp (ψ x) - c) 0),
      hfst (fun x => max (1 - c * Real.exp (ψ x)) 0)] at hle
    have := mul_le_mul_of_nonneg_left hRv (by linarith : (0 : ℝ) ≤ 1 + c)
    linarith
  -- let `δ → 0`
  have hlim : Tendsto (fun δ : ℝ => ∫ x, max (Real.exp (ψ x) - c) 0 ∂(stdPi ι)
      + (1 + c) * (3 / 2) * δ) (𝓝[>] 0) (𝓝 (∫ x, max (Real.exp (ψ x) - c) 0 ∂(stdPi ι))) := by
    have : Continuous (fun δ : ℝ => ∫ x, max (Real.exp (ψ x) - c) 0 ∂(stdPi ι)
      + (1 + c) * (3 / 2) * δ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ using main δ hδ.1 hδ.2

end DPLean
