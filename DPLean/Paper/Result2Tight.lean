import DPLean.Paper.Result2Adaptive
import DPLean.Core.GaussianTight

/-!
# Result 2, adaptive DP-SGD: the bound is exact

`DPLean.Paper.prop2_dpsgd` shows that `T` steps of DP-SGD are `(B / σ)`-GDP, where `B`
bounds `sqrt (Σ_t W_u(t)²)` over the groups `u`. This file shows that the parameter
`sqrt (Σ_t W_u(t)²) / σ` cannot be made smaller in general.

The instance is a matched filter. Records, gradients and states are real numbers. The
gradient of a record is the record itself. Step `t` adds the noisy query times the weight
`c t = W_u(t)` of a fixed group `u` to the state. The first state is `0`. The data set
`D` has the value `C` on the records of group `u` and `0` elsewhere; `D'` is zero.

* `stdGaussian_real`, `isoGaussian_real`: the isotropic normal distribution on `ℝ`.
* `runStages_gaussianReal`: stages that add a constant and independent normal noise map
  a real normal distribution to a real normal distribution.
* `runStages_affine`: the law of the final state of an affine noisy pipeline.
* `dpsgd_gdp_lower`: on the instance, each GDP parameter `μ` of DP-SGD satisfies
  `sqrt (Σ_t W_u(t)²) / σ ≤ μ`.
* `dpsgd_gdp_iff`: on the instance, if group `u` has the largest value of
  `Σ_t W(t)²`, DP-SGD is `μ`-GDP if and only if `sqrt (Σ_t W_u(t)²) / σ ≤ μ`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.Paper

/-- The standard normal distribution on `ℝ` is `N(0, 1)`. -/
theorem stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  have h2 : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  simp only [Real.norm_eq_abs, h2]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
    Complex.ofReal_one]
  ring

/-- The isotropic normal distribution on `ℝ` with standard deviation `s` is
`N(0, s²)`. -/
theorem isoGaussian_real (s : ℝ) :
    isoGaussian ℝ s = gaussianReal 0 (s ^ 2).toNNReal := by
  rw [isoGaussian, stdGaussian_real]
  have : (fun x : ℝ => s • x) = (s * ·) := rfl
  rw [this, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [Real.coe_toNNReal _ (sq_nonneg s)]

/-- A kernel with `κ ω = N(ω + a, w)` for each state `ω` maps `N(m, v)` to
`N(m + a, v + w)`. -/
theorem bind_gaussianReal_shift (m a : ℝ) (v w : ℝ≥0) (κ : Kernel ℝ ℝ)
    (h : ∀ ω, κ ω = gaussianReal (ω + a) w) :
    (gaussianReal m v).bind κ = gaussianReal (m + a) (v + w) := by
  have hc : gaussianReal (m + a) (v + w) = gaussianReal m v ∗ gaussianReal a w :=
    gaussianReal_conv_gaussianReal.symm
  rw [hc]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_bind κ.aemeasurable hf.aemeasurable, Measure.lintegral_conv hf]
  refine lintegral_congr fun x => ?_
  have : gaussianReal (x + a) w = (gaussianReal a w).map (x + ·) := by
    rw [gaussianReal_map_const_add]; ring_nf
  rw [h, this, lintegral_map hf (by fun_prop)]


/-- A list of kernels that each add a constant and independent normal noise maps
`N(m, v)` to a normal distribution. The means add up and the variances add up. -/
theorem runStages_gaussianReal {τ : Type*} (κ : τ → Kernel ℝ ℝ) (a : τ → ℝ) (w : τ → ℝ≥0)
    (h : ∀ t ω, κ t ω = gaussianReal (ω + a t) (w t)) (l : List τ) (m : ℝ) (v : ℝ≥0) :
    runStages (gaussianReal m v) (l.map κ) =
      gaussianReal (m + (l.map a).sum) (v + (l.map w).sum) := by
  induction l generalizing m v with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, runStages_cons, bind_gaussianReal_shift m (a t) v (w t) (κ t) (h t), ih]
    simp [add_assoc]

/-- One affine noisy step on `ℝ`. If the query has the value `q₀` at each state, the
step `ω ↦ ω + c * (q₀ + z)` with `z ~ N(0, s²)` gives `N(ω + c q₀, c² s²)`. -/
theorem noisyStep_affine_apply {D : Type*} (s c q₀ : ℝ) (q : ℝ → D → ℝ) (d : D)
    (hq : ∀ ω, q ω d = q₀) (ω : ℝ) :
    noisyStep (isoGaussian ℝ s) q (fun p => p.1 + c * p.2) d ω =
      gaussianReal (ω + c * q₀) (c ^ 2 * s ^ 2).toNNReal := by
  have hm : Measurable fun p : ℝ × ℝ => p.1 + c * (q p.1 d + p.2) := by
    simp only [hq]; fun_prop
  rw [noisyStep_apply _ _ _ _ hm, isoGaussian_real]
  simp only [hq]
  have e : (fun z : ℝ => ω + c * (q₀ + z)) = (fun z => z + (ω + c * q₀)) ∘ (c * ·) := by
    funext z; simp; ring
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  congr 1
  · ring
  · ext; simp [Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ c ^ 2 * s ^ 2), sq_nonneg]

/-- **The law of an affine noisy pipeline.** `T` steps on `ℝ`; step `t` maps the state `ω`
to `ω + c t * (q₀ t + z)` with `z ~ N(0, s²)`. From `N(m, v)` the final state is
`N(m + Σ_t c t q₀ t, v + s² Σ_t (c t)²)`. -/
theorem runStages_affine (T : ℕ) {D : Type*} (s : ℝ) (c q₀ : Fin T → ℝ)
    (q : Fin T → ℝ → D → ℝ) (d : D) (hq : ∀ t ω, q t ω d = q₀ t) (m : ℝ) (v : ℝ≥0) :
    runStages (gaussianReal m v) ((List.finRange T).map fun t =>
        noisyStep (isoGaussian ℝ s) (q t) (fun p => p.1 + c t * p.2) d) =
      gaussianReal (m + ∑ t, c t * q₀ t) (v + (s ^ 2 * ∑ t, c t ^ 2).toNNReal) := by
  rw [runStages_gaussianReal _ (fun t => c t * q₀ t) (fun t => (c t ^ 2 * s ^ 2).toNNReal)
    (fun t ω => noisyStep_affine_apply s (c t) (q₀ t) (q t) d (hq t) ω), ← Fin.sum_univ_def,
    ← Fin.sum_univ_def, ← Real.toNNReal_sum_of_nonneg (fun t _ => by positivity), mul_sum]
  simp_rw [mul_comm (s ^ 2)]

variable {ι : Type*} [Fintype ι] {U : Type*}

/-- On the instance, the query of a step on the data set `D` (value `C` on group `u`,
`0` elsewhere) is `C * W_u`. -/
theorem sgdQuery_matched (G : Grouping ι U) (u : U) (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (ω : ℝ) :
    sgdQuery (α := fun _ : ι => ℝ) w C (fun _ _ x => x) ω
      ((G.records u).indicator fun _ => C) = C * G.weight w u := by
  unfold sgdQuery clipSum Grouping.weight
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  by_cases hi : i ∈ G.records u
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi,
      clip_of_norm_le (by rw [Real.norm_eq_abs, abs_of_nonneg hC]), smul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi,
      clip_of_norm_le (by simpa using hC)]
    simp

/-- **The bound of `prop2_dpsgd` is reached.** On the matched-filter instance (real
records, gradient = record, update `ω + W_u(t) * y`, first state `0`), each GDP
parameter `μ` of DP-SGD satisfies `sqrt (Σ_t W_u(t)²) / σ ≤ μ`. The proof uses the pair
`D = C` on group `u` (and `0` elsewhere), `D' = 0`. The final states are
`N(C Σ_t W_u(t)², (σ C)² Σ_t W_u(t)²)` and `N(0, (σ C)² Σ_t W_u(t)²)`. -/
theorem dpsgd_gdp_lower (G : Grouping ι U) (T : ℕ) (w : Fin T → ι → ℝ) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) (u : U) (hpos : 0 < ∑ t, (G.weight (w t) u) ^ 2) {μ : ℝ}
    (h : DP (G.Adj (RecRel.zeroOut fun _ => (0 : ℝ))) (Curve.gdp μ)
      (dpsgd (α := fun _ : ι => ℝ) (E := ℝ) T w C σ (fun _ _ _ x => x)
        (fun t p => p.1 + G.weight (w t) u * p.2) (Measure.dirac 0))) :
    Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) / σ ≤ μ := by
  set c : Fin T → ℝ := fun t => G.weight (w t) u with hc
  set D : ι → ℝ := (G.records u).indicator fun _ => C
  have hadj : G.Adj (RecRel.zeroOut fun _ => (0 : ℝ)) D 0 := by
    refine ⟨u, fun i => Or.inr (Or.inr rfl), fun i hi => ?_⟩
    exact Set.indicator_of_notMem (by simpa using hi) _
  have hlaw : ∀ (D₀ : ι → ℝ) (m : Fin T → ℝ),
      (∀ t (ω : ℝ), sgdQuery (α := fun _ : ι => ℝ) (w t) C (fun _ _ x => x) ω D₀ = m t) →
      dpsgd (α := fun _ : ι => ℝ) (E := ℝ) T w C σ (fun _ _ _ x => x)
        (fun t p => p.1 + c t * p.2) (Measure.dirac 0) D₀ =
      gaussianReal (∑ t, c t * m t) ((σ * C) ^ 2 * ∑ t, c t ^ 2).toNNReal := by
    intro D₀ m hm
    rw [dpsgd, ← gaussianReal_zero_var,
      runStages_affine T (σ * C) c m _ D₀ hm 0 0]
    simp
  have h1 := h hadj
  rw [hlaw D (fun t => C * c t) (fun t ω => sgdQuery_matched G u (w t) hC.le ω),
    hlaw 0 0 (fun t ω => by simp [sgdQuery, clipSum, clip])] at h1
  have hv : ((σ * C) ^ 2 * ∑ t, c t ^ 2).toNNReal ≠ 0 := by
    simpa using (by positivity : 0 < (σ * C) ^ 2 * ∑ t, c t ^ 2)
  have h2 := gaussianReal_gdp_lower hv h1
  rw [Real.coe_toNNReal _ (by positivity)] at h2
  refine le_trans (le_of_eq ?_) h2
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_sub, abs_neg]
  have hS : 0 < Real.sqrt (∑ t, c t ^ 2) := Real.sqrt_pos.mpr hpos
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have e : ∑ t, c t * (C * c t) = C * (Real.sqrt (∑ t, c t ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hpos.le, mul_sum]; congr 1; funext t; ring
  rw [e, abs_of_nonneg (by positivity)]
  field_simp
  rfl


/-- **The exact GDP parameter of DP-SGD on the instance.** If group `u` has the
largest value of `Σ_t W(t)²` and the weights are nonnegative, the matched-filter
instance of DP-SGD is `μ`-GDP if and only if `sqrt (Σ_t W_u(t)²) / σ ≤ μ`. The
direction `←` is `prop2_dpsgd`. -/
theorem dpsgd_gdp_iff (G : Grouping ι U) (T : ℕ) (w : Fin T → ι → ℝ) (hw : ∀ t i, 0 ≤ w t i)
    {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (u : U) (hpos : 0 < ∑ t, (G.weight (w t) u) ^ 2)
    (hmax : ∀ u', ∑ t, (G.weight (w t) u') ^ 2 ≤ ∑ t, (G.weight (w t) u) ^ 2) {μ : ℝ} :
    DP (G.Adj (RecRel.zeroOut fun _ => (0 : ℝ))) (Curve.gdp μ)
      (dpsgd (α := fun _ : ι => ℝ) (E := ℝ) T w C σ (fun _ _ _ x => x)
        (fun t p => p.1 + G.weight (w t) u * p.2) (Measure.dirac 0)) ↔
    Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) / σ ≤ μ := by
  refine ⟨dpsgd_gdp_lower G T w hC hσ u hpos, fun h => ?_⟩
  have hm : ∀ (t : Fin T) (D : ι → ℝ), Measurable fun p : ℝ × ℝ =>
      p.1 + G.weight (w t) u *
        (sgdQuery (α := fun _ : ι => ℝ) (w t) C (fun _ _ x => x) p.1 D + p.2) := by
    intro t D
    unfold sgdQuery
    exact measurable_fst.add (measurable_const.mul (measurable_const.add measurable_snd))
  exact (prop2_dpsgd (α := fun _ : ι => ℝ) G (fun _ => 0) T w hw hC hσ (fun _ _ _ x => x)
    (fun _ _ _ => rfl) _ hm (fun u' => Real.sqrt_le_sqrt (hmax u')) (Measure.dirac 0)).mono
    (Curve.gdp_mono h)

end DPLean.Paper
