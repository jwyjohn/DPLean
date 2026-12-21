import DPLean.Core.Noise
import DPLean.Core.GaussianMulti

/-!
# From Gaussian DP to `(ε, δ)`-DP

A `μ`-GDP guarantee gives an `(ε, δ)` guarantee for each `ε ≥ 0`, with

`δ(ε; μ) = Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2)`.

This is the privacy profile of the Gaussian mechanism (Balle and Wang 2018; Dong, Roth
and Su 2022).

* `deltaGauss`: the profile.
* `stdNormalCDF_shift_le`: the key inequality `Φ(t + μ) ≤ e^ε Φ(t) + δ(ε; μ)`.
* `Curve.gdp_le_approx`: the GDP curve is below the `(ε, δ(ε; μ))` curve.
* `gaussian_mechanism_approx`: the Gaussian mechanism in `(ε, δ)` form.
* `deltaGauss_exact`: the profile is exact for a pair of Gaussians.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DPLean

/-- The `(ε, δ)` profile of `μ`-GDP:
`δ(ε; μ) = Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2)`. -/
noncomputable def deltaGauss (ε μ : ℝ) : ℝ≥0∞ :=
  Curve.stdNormalCDF (-ε / μ + μ / 2) -
    ENNReal.ofReal (Real.exp ε) * Curve.stdNormalCDF (-ε / μ - μ / 2)

/-! ### Neyman–Pearson for the pair `N(0, 1)`, `N(-μ, 1)` -/

/-- The density ratio of `N(-μ, 1)` to `N(0, 1)`. -/
private theorem gaussianPDF_neg_one (μ x : ℝ) :
    gaussianPDF (-μ) 1 x =
      ENNReal.ofReal (Real.exp (-μ * x - μ ^ 2 / 2)) * gaussianPDF 0 1 x := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- The CDF of `N(-μ, 1)` is the standard normal CDF shifted by `μ`. -/
private theorem gaussianReal_neg_Iic (μ t : ℝ) :
    gaussianReal (-μ) 1 (Set.Iic t) = Curve.stdNormalCDF (t + μ) := by
  have h : (gaussianReal 0 1).map (fun x => x + -μ) = gaussianReal (-μ) 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [← h, Measure.map_apply (measurable_add_const _) measurableSet_Iic, Curve.stdNormalCDF]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  constructor <;> intro hx <;> linarith

/-- Neyman–Pearson: for each measurable `S`,
`Q S + e^ε P A ≤ Q A + e^ε P S` with `A = Iic (-ε/μ - μ/2)`. -/
private theorem np_gauss {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    gaussianReal (-μ) 1 S +
        ENNReal.ofReal (Real.exp ε) * gaussianReal 0 1 (Set.Iic (-ε / μ - μ / 2)) ≤
      gaussianReal (-μ) 1 (Set.Iic (-ε / μ - μ / 2)) +
        ENNReal.ofReal (Real.exp ε) * gaussianReal 0 1 S := by
  set A : Set ℝ := Set.Iic (-ε / μ - μ / 2) with hA_def
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε) with hc_def
  set P : Measure ℝ := gaussianReal 0 1
  set Q : Measure ℝ := gaussianReal (-μ) 1
  have hA : MeasurableSet A := measurableSet_Iic
  have e : μ * (-ε / μ - μ / 2) = -ε - μ ^ 2 / 2 := by field_simp
  have h1 : ∀ T, MeasurableSet T → T ⊆ Aᶜ → Q T ≤ c * P T := by
    intro T hT hTA
    simp only [Q, P]
    rw [gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero,
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    rw [gaussianPDF_neg_one]
    gcongr
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hx' : -ε / μ - μ / 2 < x := by simpa [A] using hTA hx
    have : μ * (-ε / μ - μ / 2) < μ * x := mul_lt_mul_of_pos_left hx' hμ
    linarith
  have h2 : ∀ T, MeasurableSet T → T ⊆ A → c * P T ≤ Q T := by
    intro T hT hTA
    simp only [Q, P]
    rw [gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero,
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    rw [gaussianPDF_neg_one]
    gcongr
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hx' : x ≤ -ε / μ - μ / 2 := by simpa [A] using hTA hx
    have : μ * x ≤ μ * (-ε / μ - μ / 2) := mul_le_mul_of_nonneg_left hx' hμ.le
    linarith
  have k1 := h1 (S \ A) (hS.diff hA) (fun x hx => hx.2)
  have k2 := h2 (A \ S) (hA.diff hS) (fun x hx => hx.1)
  rw [← measure_inter_add_sdiff S hA (μ := Q), ← measure_inter_add_sdiff A hS (μ := Q),
    ← measure_inter_add_sdiff S hA (μ := P), ← measure_inter_add_sdiff A hS (μ := P),
    Set.inter_comm A S]
  calc Q (S ∩ A) + Q (S \ A) + c * (P (S ∩ A) + P (A \ S))
      = (Q (S ∩ A) + c * P (S ∩ A)) + (Q (S \ A) + c * P (A \ S)) := by ring
    _ ≤ (Q (S ∩ A) + c * P (S ∩ A)) + (c * P (S \ A) + Q (A \ S)) := by gcongr
    _ = Q (S ∩ A) + Q (A \ S) + c * (P (S ∩ A) + P (S \ A)) := by ring

/-- The profile bound for every measurable set: `Q S ≤ e^ε P S + δ(ε; μ)`. -/
private theorem gauss_le_profile {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    gaussianReal (-μ) 1 S ≤
      ENNReal.ofReal (Real.exp ε) * gaussianReal 0 1 S + deltaGauss ε μ := by
  have hQA : gaussianReal (-μ) 1 (Set.Iic (-ε / μ - μ / 2)) =
      Curve.stdNormalCDF (-ε / μ + μ / 2) := by
    rw [gaussianReal_neg_Iic]; congr 1; ring
  have hmain := np_gauss hμ ε hS
  have hzero := np_gauss hμ ε MeasurableSet.empty
  simp only [measure_empty, mul_zero, add_zero, zero_add] at hzero
  rw [hQA] at hmain hzero
  set b := ENNReal.ofReal (Real.exp ε) * gaussianReal 0 1 (Set.Iic (-ε / μ - μ / 2))
  set d := Curve.stdNormalCDF (-ε / μ + μ / 2)
  have hb : b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hdelta : deltaGauss ε μ = d - b := rfl
  rw [hdelta]
  refine (ENNReal.add_le_add_iff_right hb).mp ?_
  rw [add_assoc, tsub_add_cancel_of_le hzero]
  calc gaussianReal (-μ) 1 S + b ≤ d + ENNReal.ofReal (Real.exp ε) * gaussianReal 0 1 S :=
        hmain
    _ = _ := add_comm _ _

/-- The standard normal CDF as the CDF of `N(0, 1)`. -/
private theorem stdNormalCDF_eq_ofReal (t : ℝ) :
    Curve.stdNormalCDF t = ENNReal.ofReal (cdf (gaussianReal 0 1) t) :=
  (ofReal_cdf _ t).symm

/-- The standard normal CDF (real form) is continuous. -/
private theorem continuous_cdf_gauss : Continuous (cdf (gaussianReal 0 1)) := by
  rw [continuous_iff_continuousAt]
  intro a
  set F := cdf (gaussianReal 0 1)
  have hleft : Function.leftLim F a = F a := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h := F.measure_singleton a
    rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h
    have := F.mono.leftLim_le (le_refl a)
    linarith
  have hl : ContinuousWithinAt F (Set.Iio a) a :=
    (F.mono.continuousWithinAt_Iio_iff_leftLim_eq).2 hleft
  exact continuousAt_iff_continuous_left_right.2
    ⟨continuousWithinAt_Iio_iff_Iic.1 hl, F.right_continuous a⟩

/-- **The key inequality.** For `μ > 0`, each `ε` and each `t`:
`Φ(t + μ) ≤ e^ε Φ(t) + δ(ε; μ)`. The function `t ↦ Φ(t + μ) - e^ε Φ(t)` has its
maximum at `t = -ε/μ - μ/2`. -/
theorem stdNormalCDF_shift_le {μ : ℝ} (hμ : 0 < μ) (ε t : ℝ) :
    Curve.stdNormalCDF (t + μ) ≤
      ENNReal.ofReal (Real.exp ε) * Curve.stdNormalCDF t + deltaGauss ε μ := by
  have h := gauss_le_profile hμ ε (measurableSet_Iic (a := t))
  rwa [gaussianReal_neg_Iic] at h

/-- **GDP gives `(ε, δ)`-DP.** For `μ > 0` and `ε ≥ 0` the `μ`-GDP curve is below the
`(ε, δ(ε; μ))` curve. -/
theorem Curve.gdp_le_approx {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 ≤ ε) :
    Curve.gdp μ ≤ Curve.approx ε (deltaGauss ε μ) := by
  intro p
  rw [Curve.approx_apply]
  set c := ENNReal.ofReal (Real.exp ε)
  have hc : 1 ≤ c := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  rcases le_or_gt 1 p with hp1 | hp1
  · -- `p ≥ 1`: the trivial bound `max p 1`
    calc Curve.gdp μ p ≤ max p 1 := Curve.gdp_apply_le_max μ p
      _ = p := max_eq_left hp1
      _ ≤ c * p := le_mul_of_one_le_left (by simp) hc
      _ ≤ c * p + deltaGauss ε μ := le_self_add
  rcases eq_or_ne p 0 with hp0 | hp0
  · -- `p = 0`: let `t → -∞` in the key inequality
    subst hp0
    have hb : ∀ t, Curve.gdp μ 0 ≤ c * Curve.stdNormalCDF t + deltaGauss ε μ := fun t =>
      (Curve.gdp_le_shift μ 0).trans
        ((Curve.shift_apply_le (Φ := Curve.stdNormalCDF) (μ := μ) (by simp)).trans
          (stdNormalCDF_shift_le hμ ε t))
    have ht : Filter.Tendsto (fun t => c * Curve.stdNormalCDF t + deltaGauss ε μ)
        Filter.atBot (nhds (c * 0 + deltaGauss ε μ)) := by
      refine (ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)).add_const _
      have hΦ : Curve.stdNormalCDF = fun t => ENNReal.ofReal (cdf (gaussianReal 0 1) t) :=
        funext stdNormalCDF_eq_ofReal
      rw [hΦ]
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_cdf_atBot (μ := gaussianReal 0 1))
    exact ge_of_tendsto ht (Filter.Eventually.of_forall hb)
  · -- `0 < p < 1`: `p = Φ t` for some `t` (intermediate value theorem)
    have hptop : p ≠ ⊤ := ne_top_of_lt hp1
    have hy0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hy1 : p.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hptop ENNReal.one_ne_top).2 hp1
      simpa using this
    have hrange : p.toReal ∈ Set.range (cdf (gaussianReal 0 1)) := by
      refine mem_range_of_exists_le_of_exists_ge continuous_cdf_gauss ?_ ?_
      · obtain ⟨a, ha⟩ :=
          ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).eventually (gt_mem_nhds hy0)).exists
        exact ⟨a, ha.le⟩
      · obtain ⟨b, hb⟩ :=
          ((tendsto_cdf_atTop (μ := gaussianReal 0 1)).eventually (lt_mem_nhds hy1)).exists
        exact ⟨b, hb.le⟩
    obtain ⟨t, ht⟩ := hrange
    have hΦt : Curve.stdNormalCDF t = p := by
      rw [stdNormalCDF_eq_ofReal, ht, ENNReal.ofReal_toReal hptop]
    calc Curve.gdp μ p ≤ Curve.shift Curve.stdNormalCDF μ p := Curve.gdp_le_shift μ p
      _ ≤ Curve.stdNormalCDF (t + μ) := Curve.shift_apply_le hΦt.ge
      _ ≤ c * Curve.stdNormalCDF t + deltaGauss ε μ := stdNormalCDF_shift_le hμ ε t
      _ = c * p + deltaGauss ε μ := by rw [hΦt]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A `μ`-GDP close pair is `(ε, δ(ε; μ))`-close. -/
theorem Indist.approx_of_gdp {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 ≤ ε) {P Q : Measure Ω}
    (h : Indist (Curve.gdp μ) P Q) : Indist (Curve.approx ε (deltaGauss ε μ)) P Q :=
  h.mono (Curve.gdp_le_approx hμ hε)

/-- A `μ`-GDP mechanism is `(ε, δ(ε; μ))`-DP. -/
theorem DP.approx_of_gdp {D : Type*} {Adj : D → D → Prop} {μ : ℝ} (hμ : 0 < μ) {ε : ℝ}
    (hε : 0 ≤ ε) {M : D → Measure Ω} (h : DP Adj (Curve.gdp μ) M) :
    DP Adj (Curve.approx ε (deltaGauss ε μ)) M :=
  fun _ _ hab => (h hab).approx_of_gdp hμ hε

section Mechanism

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian mechanism in `(ε, δ)` form.** If `f` has `ℓ²` sensitivity `Δ > 0`,
then `f + N(0, σ² I)` is `(ε, δ(ε; Δ/σ))`-DP for each `ε ≥ 0`. -/
theorem gaussian_mechanism_approx {D : Type*} {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop}
    {Δ : ℝ} (hΔ : 0 < Δ) {f : D → E} (hf : Sens Adj Δ f) {ε : ℝ} (hε : 0 ≤ ε) :
    DP Adj (Curve.approx ε (deltaGauss ε (Δ / σ)))
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f) := by
  exact DP.approx_of_gdp (div_pos hΔ hσ) hε (gaussian_mechanism_gdp_iso hσ hf)

end Mechanism

/-- **The profile is exact.** For the pair `N(0, 1)` and `N(-μ, 1)` with `μ > 0`:
the pair is `(ε, δ)`-close if and only if `δ(ε; μ) ≤ δ`. So no smaller `δ` holds for
the Gaussian mechanism at this `ε`. -/
theorem deltaGauss_exact {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) (δ : ℝ≥0∞) :
    Indist (Curve.approx ε δ) (gaussianReal 0 1) (gaussianReal (-μ) 1) ↔
      deltaGauss ε μ ≤ δ := by
  have hA : MeasurableSet (Set.Iic (-ε / μ - μ / 2)) := measurableSet_Iic
  constructor
  · intro h
    have h1 := h hA
    rw [Curve.approx_apply, gaussianReal_neg_Iic] at h1
    have e : -ε / μ - μ / 2 + μ = -ε / μ + μ / 2 := by ring
    rw [e] at h1
    exact tsub_le_iff_left.2 h1
  · intro h S hS
    rw [Curve.approx_apply]
    exact (gauss_le_profile hμ ε hS).trans (by gcongr)

end DPLean
