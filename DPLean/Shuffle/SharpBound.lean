import DPLean.Shuffle.MutualInformation
import DPLean.Shuffle.SharpConstant
import DPLean.Shuffle.MutualInfoDensity
import DPLean.Shuffle.ShuffleKL

/-!
# The worst-case mutual information of the shuffle model, up to a relative error of order `1 / n`

`m + 1` users use the same non-adaptive `ε₀`-DP local randomizer. Let `e = exp ε₀`. `worstInfo ε₀ m` is the
supremum of the mutual information between the input of one user and the shuffled reports, over all finite
`ε₀`-DP randomizers, all input laws and all fixed inputs of the other users. For `m ≥ 1`:

`sharpConst e / (2 (m + e)) ≤ worstInfo ε₀ m ≤ sharpConst e / (2 m) * (1 + liftError e / m)`.
-/

open MeasureTheory ProbabilityTheory Set InformationTheory Filter
open scoped ENNReal Topology

namespace DPLean

open private ShuffleInfo.exists_common ShuffleInfo.exists_density ShuffleInfo.measurable_pi
  from DPLean.Shuffle.MutualInformation
open private klDiv_compProd_const_le_integral from DPLean.Shuffle.MutualInfoDensity

/-! ### The shuffled run and its mean law -/

section Mean

variable {𝒳 Z : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Z]

private lemma SharpBound.shuffleKernel_apply (K : Kernel 𝒳 Z) [IsMarkovKernel K] {m : ℕ}
    (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (d : 𝒳) :
    shuffleKernel K x i₀ d = shuffleLaw (Function.update (fun i => K (x i)) i₀ (K d)) := by
  change shuffleLaw (fun i => K (Function.update x i₀ d i)) = _
  congr 1
  funext i
  rcases eq_or_ne i i₀ with rfl | hi
  · simp only [Function.update_self]
  · simp only [Function.update_of_ne hi]

private lemma SharpBound.isProb_update {n : ℕ} (M : Fin n → Measure Z)
    [∀ i, IsProbabilityMeasure (M i)] (j : Fin n) (R : Measure Z) [IsProbabilityMeasure R]
    (i : Fin n) : IsProbabilityMeasure (Function.update M j R i) := by
  by_cases h : i = j
  · subst h; simpa
  · simpa [h] using inferInstanceAs (IsProbabilityMeasure (M i))

private lemma SharpBound.measurable_pi_update {n : ℕ} (K : Kernel 𝒳 Z) [IsMarkovKernel K]
    (M : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (M i)] (s : Fin n) :
    Measurable fun d => Measure.pi (Function.update M s (K d)) := by
  have := fun t d => SharpBound.isProb_update M s (K d) t
  refine ShuffleInfo.measurable_pi (K := fun t d => Function.update M s (K d) t) fun t => ?_
  rcases eq_or_ne t s with rfl | h
  · simpa only [Function.update_self] using K.measurable
  · simpa only [Function.update_of_ne h] using measurable_const

/-- A product law is linear in each slot. -/
private lemma SharpBound.pi_update_bind {n : ℕ} (K : Kernel 𝒳 Z) [IsMarkovKernel K]
    (M : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (M i)] (s : Fin n) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] :
    Measure.pi (Function.update M s (K ∘ₘ μ))
      = μ.bind fun d => Measure.pi (Function.update M s (K d)) := by
  have := SharpBound.isProb_update M s (K ∘ₘ μ)
  have h2 := fun d => SharpBound.isProb_update M s (K d)
  refine Measure.pi_eq fun B hB => ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hB)
    (SharpBound.measurable_pi_update K M s).aemeasurable]
  have h3 : ∀ R : Measure Z, ∏ i ∈ Finset.univ.erase s, Function.update M s R i (B i)
      = ∏ i ∈ Finset.univ.erase s, M i (B i) := fun R =>
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), h3,
    Function.update_self]
  rw [lintegral_mul_const _ (K.measurable_coe (hB s)), Measure.bind_apply (hB s) K.aemeasurable]

/-- The mean output law is the shuffled run with a report from the mean law in slot `i₀`. -/
private lemma SharpBound.shuffleKernel_bind (K : Kernel 𝒳 Z) [IsMarkovKernel K] {m : ℕ}
    (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    shuffleKernel K x i₀ ∘ₘ μ
      = shuffleLaw (Function.update (fun i => K (x i)) i₀ (K ∘ₘ μ)) := by
  have hperm : ∀ (R : Measure Z) (π : Equiv.Perm (Fin (m + 1))),
      (fun t => Function.update (fun i => K (x i)) i₀ R (π t))
        = Function.update (fun t => K (x (π t))) (π.symm i₀) R := by
    intro R π
    funext t
    by_cases ht : π t = i₀
    · obtain rfl : t = π.symm i₀ := by rw [← ht, Equiv.symm_apply_apply]
      rw [ht, Function.update_self, Function.update_self]
    · have : t ≠ π.symm i₀ := fun h => ht (by rw [h, Equiv.apply_symm_apply])
      rw [Function.update_of_ne ht, Function.update_of_ne this]
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _)]
  simp only [SharpBound.shuffleKernel_apply, shuffleLaw, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul, hperm]
  have hm := fun π : Equiv.Perm (Fin (m + 1)) =>
    SharpBound.measurable_pi_update K (fun t => K (x (π t))) (π.symm i₀)
  have hm' := fun π : Equiv.Perm (Fin (m + 1)) => (Measure.measurable_coe hS).comp (hm π)
  simp only [Function.comp_def] at hm'
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => hm' π),
    lintegral_finsetSum _ fun π _ => hm' π]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [SharpBound.pi_update_bind, Measure.bind_apply hS (hm π).aemeasurable]

/-- The mean law of the input is also near to the common part. -/
private lemma SharpBound.bind_mem {Q : Measure Z} {K : Kernel 𝒳 Z} [IsMarkovKernel K] {a b : ℝ≥0∞}
    (hK : ∀ d, a • Q ≤ K d ∧ K d ≤ b • Q) (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    a • Q ≤ K ∘ₘ μ ∧ K ∘ₘ μ ≤ b • Q := by
  constructor
  · refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.bind_apply hB K.aemeasurable]
    calc (a • Q) B = ∫⁻ _, (a • Q) B ∂μ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono fun d => (hK d).1 B
  · refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.bind_apply hB K.aemeasurable]
    calc _ ≤ ∫⁻ _, (b • Q) B ∂μ := lintegral_mono fun d => (hK d).2 B
      _ = (b • Q) B := by rw [lintegral_const, measure_univ, mul_one]

/-- The mean of a bounded function under the mean law. -/
private lemma SharpBound.integral_bind {μ : Measure 𝒳} [IsProbabilityMeasure μ] (K : Kernel 𝒳 Z)
    [IsMarkovKernel K] {f : Z → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Integrable (fun d => ∫ z, f z ∂(K d)) μ ∧
      ∫ d, ∫ z, f z ∂(K d) ∂μ = ∫ z, f z ∂(K ∘ₘ μ) := by
  have hi : Integrable (fun p : 𝒳 × Z => f p.2) (μ ⊗ₘ K) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable C
      (ae_of_all _ fun p => hC p.2)
  constructor
  · refine Integrable.of_bound (hf.stronglyMeasurable.integral_kernel (κ := K)).aestronglyMeasurable
      C (ae_of_all _ fun d => ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := K d) (ae_of_all _ fun z =>
      (Real.norm_eq_abs _).trans_le (hC z))
  · rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
      hf.aestronglyMeasurable, Measure.integral_compProd hi]

private lemma SharpBound.integral_densLaw {Q : Measure Z} {ρ : Z → ℝ} (hρ : Measurable ρ)
    (hρ0 : ∀ z, 0 ≤ ρ z) (f : Z → ℝ) : ∫ z, f z ∂(densLaw Q ρ) = ∫ z, ρ z * f z ∂Q := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hρ0 _), smul_eq_mul]

omit [MeasurableSpace Z] in
/-- A bounded function divided by a density. -/
private lemma SharpBound.abs_div_le {γ C : ℝ} (hγ : 0 < γ) {f ρ : Z → ℝ} (hfC : ∀ z, |f z| ≤ C)
    (hρl : ∀ z, γ ≤ ρ z) (z : Z) : |f z / ρ z| ≤ C / γ := by
  rw [abs_div, abs_of_pos (hγ.trans_le (hρl z))]
  exact div_le_div₀ ((abs_nonneg _).trans (hfC z)) (hfC z) hγ (hρl z)

private lemma SharpBound.integrable {Q : Measure Z} [IsFiniteMeasure Q] {f : Z → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) : Integrable f Q :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

end Mean

/-- **Upper bound**, for all randomizers, all input laws and all inputs of the other users. -/
theorem mutualInfo_shuffleKernel_le_sharp {𝒳 Z : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Z]
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (K : Kernel 𝒳 Z) [IsMarkovKernel K]
    (hK : ∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal (Real.exp ε₀) * K d' S)
    {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] :
    mutualInfo μ (shuffleKernel K x i₀)
      ≤ ENNReal.ofReal (sharpConst (Real.exp ε₀) / (2 * m)
          * (1 + liftError (Real.exp ε₀) / m)) := by
  classical
  have he : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  -- the common part and the densities of all laws
  obtain ⟨Q, γ, hQ, hγ, -, hKγ⟩ :=
    ShuffleInfo.exists_common (Real.exp_pos ε₀) (fun d => K d) hK (x i₀)
  set e := Real.exp ε₀ with he'
  have h0 : 0 < e := by linarith
  have hab : γ ≤ e * γ := le_mul_of_one_le_left hγ.le he
  choose r hr hrl hru hr1 hKr using fun d =>
    ShuffleInfo.exists_density (P := K d) (Q := Q) hγ.le hab (hKγ d).1 (hKγ d).2
  have hKμ := SharpBound.bind_mem hKγ μ
  obtain ⟨s, hs, hsl, hsu, hs1, hKs⟩ :=
    ShuffleInfo.exists_density (P := K ∘ₘ μ) (Q := Q) hγ.le hab hKμ.1 hKμ.2
  let ρ : Fin (m + 1) → Z → ℝ := fun i => r (x i)
  have hrd : ∀ d, IsRatioDensity Q (r d) e γ := fun d => ⟨hr d, hrl d, hru d, hr1 d⟩
  have hsd : IsRatioDensity Q s e γ := ⟨hs, hsl, hsu, hs1⟩
  have hM : (fun i => K (x i)) = fun i => densLaw Q (ρ i) := funext fun i => hKr (x i)
  have hlaw : ∀ d, shuffleKernel K x i₀ d = shuffleLaw (slotLaws Q ρ i₀ (r d)) := fun d => by
    rw [SharpBound.shuffleKernel_apply, hM, hKr d]
  have hmean : shuffleKernel K x i₀ ∘ₘ μ = shuffleLaw (slotLaws Q ρ i₀ s) := by
    rw [SharpBound.shuffleKernel_bind, hM, hKs]
  -- bounds
  have hr0 : ∀ d z, 0 < r d z := fun d z => hγ.trans_le (hrl d z)
  have hs0 : ∀ z, 0 < s z := fun z => hγ.trans_le (hsl z)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : ((Finset.univ.erase i₀).card : ℝ) = m := by simp
  have hrs : ∀ d z, |r d z - s z| ≤ e * γ := fun d z =>
    abs_le.2 ⟨by linarith [hsu z, hr0 d z], by linarith [hru d z, hs0 z]⟩
  have hb1 : ∀ z, |(e + 1) * γ - 2 * s z| ≤ (e + 1) * γ + 2 * (e * γ) := fun z =>
    abs_le.2 ⟨by nlinarith [hsu z, mul_pos h0 hγ], by nlinarith [hs0 z, mul_pos h0 hγ]⟩
  have hb2 : ∀ z, |s z ^ 2 - e * γ ^ 2| ≤ (e * γ) ^ 2 + e * γ ^ 2 := fun z => by
    have h1 : s z ^ 2 ≤ (e * γ) ^ 2 := pow_le_pow_left₀ (hs0 z).le (hsu z) 2
    have h2 : 0 ≤ e * γ ^ 2 := by positivity
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (s z), sq_nonneg (e * γ)], by linarith⟩
  -- the linear upper bound for the input `d`
  let u : Fin (m + 1) → Z → ℝ := fun i z => ((e + 1) * γ - 2 * s z) / ρ i z
  let v : Fin (m + 1) → Z → ℝ := fun i z => (s z ^ 2 - e * γ ^ 2) / ρ i z
  have hum : ∀ i, Measurable (u i) := fun i =>
    (measurable_const.sub (hs.const_mul 2)).div (hr (x i))
  have hvm : ∀ i, Measurable (v i) := fun i => ((hs.pow_const 2).sub_const _).div (hr (x i))
  have hub : ∀ i z, |u i z| ≤ ((e + 1) * γ + 2 * (e * γ)) / γ := fun i =>
    SharpBound.abs_div_le hγ hb1 (hrl (x i))
  have hvb : ∀ i z, |v i z| ≤ ((e * γ) ^ 2 + e * γ ^ 2) / γ := fun i =>
    SharpBound.abs_div_le hγ hb2 (hrl (x i))
  have hvi : ∀ i, Integrable (v i) Q := fun i => SharpBound.integrable (hvm i) (hvb i)
  -- the integral of `u i` with respect to a law with a density
  have hui : ∀ (q : Z → ℝ), IsRatioDensity Q q e γ → ∀ i, Integrable (fun z => q z * u i z) Q :=
    fun q hq i => SharpBound.integrable (C := e * γ * (((e + 1) * γ + 2 * (e * γ)) / γ))
      (hq.meas.mul (hum i)) fun z => by
        rw [abs_mul, abs_of_pos (hγ.trans_le (hq.lower z))]
        exact mul_le_mul (hq.upper z) (hub i z) (abs_nonneg _) (by positivity)
  let B : ℝ := (1 + liftError e / m) / (2 * m ^ 2)
  have hE : 0 ≤ liftError e := by unfold liftError; positivity
  have hB : 0 ≤ B := by positivity
  let I : 𝒳 → Fin (m + 1) → ℝ := fun d i => ∫ z, u i z ∂(K d) + ∫ z, v i z ∂Q
  let F : 𝒳 → ℝ := fun d => B * ∑ i ∈ Finset.univ.erase i₀, I d i
  have hsq : ∀ d i, ∫ z, ((r d z - s z) / ρ i z) ^ 2 * ρ i z ∂Q ≤ I d i := by
    intro d i
    have h1 : I d i = ∫ z, (r d z * u i z + v i z) ∂Q := by
      change ∫ z, u i z ∂(K d) + _ = _
      rw [integral_add (hui _ (hrd d) i) (hvi i), hKr d]
      congr 1
      exact SharpBound.integral_densLaw (hr d) (fun z => (hr0 d z).le) _
    rw [h1]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_) ((hui _ (hrd d) i).add (hvi i))
      (ae_of_all _ fun z => ?_)
    · exact mul_nonneg (sq_nonneg _) (hr0 _ z).le
    · have h2 : 0 < ρ i z := hr0 _ z
      have h3 := div_nonneg (mul_nonneg (sub_nonneg.2 (hrl d z)) (sub_nonneg.2 (hru d z))) h2.le
      have h4 : r d z * u i z + v i z - ((r d z - s z) / ρ i z) ^ 2 * ρ i z
          = (r d z - γ) * (e * γ - r d z) / ρ i z := by
        simp only [u, v]
        field_simp
        ring
      simp only
      linarith
  have hsq0 : ∀ d i, 0 ≤ ∫ z, ((r d z - s z) / ρ i z) ^ 2 * ρ i z ∂Q := fun d i =>
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hr0 _ z).le
  have hF0 : ∀ d, 0 ≤ F d := fun d =>
    mul_nonneg hB (Finset.sum_nonneg fun i _ => (hsq0 d i).trans (hsq d i))
  have hI := fun i => SharpBound.integral_bind (μ := μ) K (hum i) (hub i)
  have hIi : ∀ i, Integrable (fun d => I d i) μ := fun i => (hI i).1.add (integrable_const _)
  have hFi : Integrable F μ := (integrable_finsetSum _ fun i _ => hIi i).const_mul _
  -- the divergence for the input `d`
  have hkl : ∀ d, klDiv (shuffleKernel K x i₀ d) (shuffleKernel K x i₀ ∘ₘ μ)
      ≤ ENNReal.ofReal (F d) := by
    intro d
    rw [hlaw, hmean]
    refine (klDiv_shuffleLaw_le_of_score (ρ := ρ) (g := fun i z => (r d z - s z) / ρ i z)
      (C := e * γ / γ) hm he hγ (fun i => hrd (x i)) (hrd d) hsd
      (fun i => ((hr d).sub hs).div (hr (x i)))
      (fun i => SharpBound.abs_div_le hγ (hrs d) (hrl (x i))) (fun i _ => ?_) fun z => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have h1 : ∀ z, (r d z - s z) / ρ i z * ρ i z = r d z - s z := fun z =>
        div_mul_cancel₀ _ (hr0 (x i) z).ne'
      have h2 : ∀ q : Z → ℝ, IsRatioDensity Q q e γ → Integrable q Q := fun q hq =>
        SharpBound.integrable hq.meas (C := e * γ) fun z => by
          rw [abs_of_pos (hγ.trans_le (hq.lower z))]; exact hq.upper z
      change ∫ z, (r d z - s z) / ρ i z * ρ i z ∂Q = 0
      simp only [h1]
      rw [integral_sub (h2 _ (hrd d)) (h2 _ hsd), hr1 d, hs1, sub_self]
    · have h1 : ∀ i, (r d z - s z) / ρ i z * ρ i z = r d z - s z := fun i =>
        div_mul_cancel₀ _ (hr0 (x i) z).ne'
      change ∑ i ∈ Finset.univ.erase i₀, (r d z - s z) / ρ i z * ρ i z = _
      simp only [h1]
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    · rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsq d i) hB
  rw [mutualInfo]
  refine (klDiv_compProd_const_le_integral hFi hF0 hkl).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the mean over the input
  have hIμ : ∀ i, ∫ d, I d i ∂μ ≤ sharpConst e := by
    intro i
    refine le_trans (le_of_eq ?_) (integral_sharpConst_le he hγ (hr (x i)) hs (hrl (x i))
      (hru (x i)) hsl hsu (hr1 (x i)) hs1)
    change ∫ d, (∫ z, u i z ∂(K d) + ∫ z, v i z ∂Q) ∂μ = _
    rw [integral_add (hI i).1 (integrable_const _), (hI i).2, integral_const, probReal_univ,
      one_smul, hKs]
    have h1 := SharpBound.integral_densLaw (Q := Q) hs (fun z => (hs0 z).le) (u i)
    rw [densLaw] at h1
    rw [h1, ← integral_add (hui _ hsd i) (hvi i)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [u, v, ρ]
    ring
  change ∫ d, B * ∑ i ∈ Finset.univ.erase i₀, I d i ∂μ ≤ _
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hIi i]
  calc _ ≤ B * ∑ _i ∈ Finset.univ.erase i₀, sharpConst e :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hIμ i) hB
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        simp only [B]
        field_simp

/-! ### The mutual information for a countable input space -/

/-- The mean divergence from the mean output law is at most the mutual information. -/
private lemma SharpBound.lintegral_klDiv_le {X Ω : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] [MeasurableSpace Ω] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : Kernel X Ω} [IsMarkovKernel A] :
    ∫⁻ d, klDiv (A d) (A ∘ₘ μ) ∂μ ≤ mutualInfo μ A := by
  set N := A ∘ₘ μ with hN
  -- absolute continuity for almost all inputs
  have hac : ∀ᵐ d ∂μ, A d ≪ N := Measure.absolutelyContinuous_comp_of_countable.mono fun d h => h
  let f : X × Ω → ℝ≥0∞ := fun p => (A p.1).rnDeriv N p.2
  have hf : Measurable f := measurable_from_prod_countable_right fun d =>
    Measure.measurable_rnDeriv (A d) N
  have hJ : μ ⊗ₘ A = (μ.prod N).withDensity f := by
    ext S hS
    rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ (hf.indicator hS).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hac] with d hd
    rw [← Measure.setLIntegral_rnDeriv hd, ← lintegral_indicator (measurable_prodMk_left hS)]
    rfl
  have hJac : μ ⊗ₘ A ≪ μ.prod N := by rw [hJ]; exact withDensity_absolutelyContinuous _ _
  have hrn : (μ ⊗ₘ A).rnDeriv (μ.prod N) =ᵐ[μ.prod N] f := by
    conv_lhs => rw [hJ]
    exact Measure.rnDeriv_withDensity _ hf
  have hk : Measurable fun p => ENNReal.ofReal (klFun (f p).toReal) :=
    (measurable_klFun.comp hf.ennreal_toReal).ennreal_ofReal
  rw [mutualInfo, klDiv_eq_lintegral_klFun_of_ac hJac,
    lintegral_congr_ae (g := fun p => ENNReal.ofReal (klFun (f p).toReal))
      (by filter_upwards [hrn] with p h; rw [h]), lintegral_prod _ hk.aemeasurable]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [hac] with d hd
  rw [klDiv_eq_lintegral_klFun_of_ac hd]

/-! ### Finite alphabets -/

/-- The law on `Fin k` with the point masses `p`. -/
private noncomputable def SharpBound.law {k : ℕ} (p : Fin k → ℝ) : Measure (Fin k) :=
  ∑ y, ENNReal.ofReal (p y) • Measure.dirac y

private lemma SharpBound.isProbabilityMeasure_law {k : ℕ} {p : Fin k → ℝ} (hp : ∀ y, 0 ≤ p y)
    (h1 : ∑ y, p y = 1) : IsProbabilityMeasure (SharpBound.law p) := by
  refine ⟨?_⟩
  rw [SharpBound.law, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hp y, h1, ENNReal.ofReal_one]

private lemma SharpBound.integral_law {k : ℕ} {p : Fin k → ℝ} (hp : ∀ y, 0 ≤ p y)
    (f : Fin k → ℝ) : ∫ y, f y ∂(SharpBound.law p) = ∑ y, p y * f y := by
  rw [SharpBound.law, integral_finsetSum_measure fun y _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp y), smul_eq_mul]

/-- The mean law of a finite family of densities. -/
private lemma SharpBound.comp_law {k : ℕ} {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}
    {p : Fin k → ℝ} (hp : ∀ x, 0 ≤ p x) {t : Fin k → Z → ℝ} (ht : ∀ x, Measurable (t x))
    (ht0 : ∀ x y, 0 ≤ t x y) {K : Kernel (Fin k) Z} (hK : ∀ x, K x = densLaw Q (t x)) :
    K ∘ₘ (SharpBound.law p) = densLaw Q fun y => ∑ x, p x * t x y := by
  ext S hS
  rw [Measure.bind_apply hS K.aemeasurable, SharpBound.law, lintegral_finsetSum_measure,
    withDensity_apply _ hS]
  simp only [lintegral_smul_measure, lintegral_dirac, hK, withDensity_apply _ hS, smul_eq_mul]
  have h1 : ∀ x, Measurable fun y => ENNReal.ofReal (t x y) := fun x => (ht x).ennreal_ofReal
  simp only [← lintegral_const_mul _ (h1 _)]
  rw [← lintegral_finsetSum _ fun x _ => (h1 x).const_mul _]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hp x) (ht0 x y)]
  exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (hp x)).symm

/-- A design `(q, t, p)` on `Fin l`, `Fin k` with the second-order value `J` gives a randomizer with a
mutual information of at least `J / (2 (m + e))` for each `m ≥ 1`. -/
private lemma SharpBound.exists_of_fin {k l : ℕ} {q : Fin l → ℝ} {p : Fin k → ℝ} {x₀ : Fin k}
    {t : Fin k → Fin l → ℝ} {e c J : ℝ} (he : 1 ≤ e) (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (ht0 : ∀ y, t x₀ y = 1)
    (htl : ∀ x y, 1 / e ≤ t x y) (htu : ∀ x y, t x y ≤ e)
    (hdp : ∀ x x' y, t x y ≤ e * t x' y) (ht1 : ∀ x, ∑ y, q y * t x y = 1)
    (hJ : ∑ x, p x * ∑ y, q y * (t x y - 1) ^ 2 - ∑ y, q y * (∑ x, p x * t x y - 1) ^ 2 = J)
    (hc : c ≤ J) :
    ∃ (K : Kernel (Fin k) (Fin l)) (_ : IsMarkovKernel K) (μ : Measure (Fin k))
      (_ : IsProbabilityMeasure μ) (x₀ : Fin k),
      (∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal e * K d' S) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ i₀ : Fin (m + 1),
        ENNReal.ofReal (c / (2 * (m + e))) ≤ mutualInfo μ (shuffleKernel K (fun _ => x₀) i₀) := by
  have he0 : 0 < e := by linarith
  have hinv0 : 0 < 1 / e := by positivity
  have hinv : 1 / e ≤ 1 := by rw [div_le_one he0]; exact he
  have hQ := SharpBound.isProbabilityMeasure_law hq hq1
  have hμ := SharpBound.isProbabilityMeasure_law hp hp1
  set Q := SharpBound.law q with hQdef
  have htm : ∀ x, Measurable (t x) := fun x => measurable_of_countable _
  have htn : ∀ x y, 0 ≤ t x y := fun x y => hinv0.le.trans (htl x y)
  let K : Kernel (Fin k) (Fin l) :=
    { toFun := fun x => densLaw Q (t x)
      measurable' := measurable_of_countable _ }
  have hK : ∀ x, K x = densLaw Q (t x) := fun _ => rfl
  have hKm : IsMarkovKernel K := by
    refine ⟨fun x => ⟨?_⟩⟩
    rw [hK, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ fun y => htn x y),
      SharpBound.integral_law hq, ht1, ENNReal.ofReal_one]
  refine ⟨K, hKm, SharpBound.law p, hμ, x₀, fun d d' S hS => ?_, fun m hm i₀ => ?_⟩
  · rw [hK, hK, withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul _ (measurable_of_countable _)]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul he0.le]
    exact ENNReal.ofReal_le_ofReal (hdp d d' y)
  -- the mean density
  set s : Fin l → ℝ := fun y => ∑ x, p x * t x y with hs
  have hsl : ∀ y, 1 / e ≤ s y := fun y => by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (htl x y) (hp x)
    rwa [← Finset.sum_mul, hp1, one_mul] at h1
  have hsu : ∀ y, s y ≤ e := fun y => by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (htu x y) (hp x)
    rwa [← Finset.sum_mul, hp1, one_mul] at h1
  have hs1 : ∑ y, q y * s y = 1 := by
    simp only [hs, Finset.mul_sum]
    rw [Finset.sum_comm, ← hp1]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_left_comm (q _), ← Finset.mul_sum]
    rw [ht1, mul_one]
  -- the two laws of the shuffled run
  have hone : (fun _ : Fin (m + 1) => K x₀) = fun _ => densLaw Q fun _ => 1 := by
    funext i
    rw [hK]
    congr 1
    exact funext fun y => by rw [ht0]
  have hlaw : ∀ d, shuffleKernel K (fun _ => x₀) i₀ d
      = shuffleLaw (slotLaws Q (fun _ _ => 1) i₀ (t d)) := fun d => by
    rw [SharpBound.shuffleKernel_apply, hone, hK]
  have hmean : shuffleKernel K (fun _ => x₀) i₀ ∘ₘ (SharpBound.law p)
      = shuffleLaw (slotLaws Q (fun _ _ => 1) i₀ s) := by
    rw [SharpBound.shuffleKernel_bind, hone, SharpBound.comp_law hp htm htn hK]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : ((Finset.univ.erase i₀).card : ℝ) = m := by simp
  let F : Fin k → ℝ := fun d => (∑ y, q y * (t d y - s y) ^ 2) / (2 * (m + e))
  have hF0 : ∀ d, 0 ≤ F d := fun d =>
    div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hq y) (sq_nonneg _)) (by positivity)
  have hkl : ∀ d, ENNReal.ofReal (F d) ≤ klDiv (shuffleKernel K (fun _ => x₀) i₀ d)
      (shuffleKernel K (fun _ => x₀) i₀ ∘ₘ (SharpBound.law p)) := by
    intro d
    rw [hlaw, hmean]
    refine le_trans (le_of_eq ?_) (le_klDiv_shuffleLaw_of_score (e := e) (C := e) (a := 1 / e)
      (b := e) (f := fun y => t d y - s y) (c := fun _ => 0) hm hinv0 (fun _ => measurable_const)
      (fun _ _ => hinv) (fun _ _ => he) (fun _ => by simp) (htm d) (htl d) (htu d)
      (by rw [SharpBound.integral_law hq, ht1]) (measurable_of_countable _) hsl hsu
      (by rw [SharpBound.integral_law hq, hs1]) (fun _ y => by rw [mul_one]; exact htu d y)
      (fun _ y => by rw [mul_one]; exact hsu y) (measurable_of_countable _) (fun y => ?_)
      (fun _ _ => ?_) fun y => ?_)
    · simp only [sub_zero, mul_one]
      rw [Finset.sum_const, nsmul_eq_mul, hcard, SharpBound.integral_law hq,
        mul_div_cancel_left₀ _ hm0.ne']
    · exact abs_le.2 ⟨by linarith [hsu y, htn d y], by linarith [htu d y, hinv0.le.trans (hsl y)]⟩
    · simp only [mul_one]
      rw [SharpBound.integral_law hq]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [ht1, hs1, sub_self]
    · simp only [sub_zero, mul_one]
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
  -- the mean over the input
  have hJ' : ∑ x, p x * F x = J / (2 * (m + e)) := by
    have h1 : ∀ y, ∑ x, p x * (t x y - s y) ^ 2
        = ∑ x, p x * (t x y - 1) ^ 2 - (s y - 1) ^ 2 := by
      intro y
      have h2 : ∀ x, p x * (t x y - s y) ^ 2 = p x * (t x y - 1) ^ 2
          - 2 * (s y - 1) * (p x * t x y) + (s y ^ 2 - 1) * p x := fun x => by ring
      simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
      change _ - 2 * (s y - 1) * s y + _ = _
      ring
    have h3 : ∑ x, p x * ∑ y, q y * (t x y - s y) ^ 2 = J := by
      rw [← hJ]
      have h4 : ∀ g : Fin k → Fin l → ℝ,
          ∑ x, p x * ∑ y, q y * g x y = ∑ y, q y * ∑ x, p x * g x y := fun g => by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      rw [h4 fun x y => (t x y - s y) ^ 2, h4 fun x y => (t x y - 1) ^ 2]
      simp only [h1, mul_sub, Finset.sum_sub_distrib]
      rfl
    rw [← h3, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => (mul_div_assoc _ _ _).symm
  calc ENNReal.ofReal (c / (2 * (m + e))) ≤ ENNReal.ofReal (J / (2 * (m + e))) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hc (by positivity))
    _ = ∫⁻ d, ENNReal.ofReal (F d) ∂(SharpBound.law p) := by
        rw [← hJ', ← SharpBound.integral_law hp,
          ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ hF0)]
    _ ≤ _ := (lintegral_mono hkl).trans SharpBound.lintegral_klDiv_le

/-- The same statement for finite types. -/
private lemma SharpBound.exists_of_fintype {X Y : Type*} [Fintype X] [Fintype Y] {q : Y → ℝ}
    {p : X → ℝ} {x₀ : X} {t : X → Y → ℝ} {e c J : ℝ} (he : 1 ≤ e) (hq : ∀ y, 0 ≤ q y)
    (hq1 : ∑ y, q y = 1) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (ht0 : ∀ y, t x₀ y = 1)
    (htl : ∀ x y, 1 / e ≤ t x y) (htu : ∀ x y, t x y ≤ e)
    (hdp : ∀ x x' y, t x y ≤ e * t x' y) (ht1 : ∀ x, ∑ y, q y * t x y = 1)
    (hJ : ∑ x, p x * ∑ y, q y * (t x y - 1) ^ 2 - ∑ y, q y * (∑ x, p x * t x y - 1) ^ 2 = J)
    (hc : c ≤ J) :
    ∃ (k l : ℕ) (K : Kernel (Fin k) (Fin l)) (_ : IsMarkovKernel K) (μ : Measure (Fin k))
      (_ : IsProbabilityMeasure μ) (x₀ : Fin k),
      (∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal e * K d' S) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ i₀ : Fin (m + 1),
        ENNReal.ofReal (c / (2 * (m + e))) ≤ mutualInfo μ (shuffleKernel K (fun _ => x₀) i₀) := by
  let f := (Fintype.equivFin X).symm
  let g := (Fintype.equivFin Y).symm
  have hg : ∀ F : Y → ℝ, ∑ y, F (g y) = ∑ y, F y := fun F => Equiv.sum_comp g F
  have hf : ∀ F : X → ℝ, ∑ x, F (f x) = ∑ x, F x := fun F => Equiv.sum_comp f F
  refine ⟨_, _, SharpBound.exists_of_fin (q := q ∘ g) (p := p ∘ f) (x₀ := f.symm x₀)
    (t := fun x y => t (f x) (g y)) he (fun y => hq _) ((hg q).trans hq1) (fun x => hp _)
    ((hf p).trans hp1) (fun y => by simp only [Equiv.apply_symm_apply, ht0])
    (fun x y => htl _ _) (fun x y => htu _ _) (fun x x' y => hdp _ _ _)
    (fun x => (hg fun y => q y * t (f x) y).trans (ht1 _)) ?_ hc⟩
  rw [← hJ]
  congr 1
  · refine Eq.trans ?_ (hf _)
    exact Finset.sum_congr rfl fun x _ =>
      congrArg (p (f x) * ·) (hg fun y => q y * (t (f x) y - 1) ^ 2)
  · refine Eq.trans ?_ (hg _)
    exact Finset.sum_congr rfl fun y _ =>
      congrArg (fun r => q (g y) * (r - 1) ^ 2) (hf fun x => p x * t x (g y))

/-! ### The design with two classes of symbols -/

section Design

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

omit [AddCommGroup G] in
private lemma SharpBound.sum_mem (S : Finset G) (A B : ℝ) :
    ∑ z, (if z ∈ S then A else B) = S.card * A + (Fintype.card G - S.card) * B := by
  have h : ∀ z, (if z ∈ S then A else B) = B + if z ∈ S then A - B else 0 := fun z => by
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- The density of the report. The input `none` is the reference input. The symbols `Sum.inl y` are
the low class and the symbols `Sum.inr y` are the high class. -/
private noncomputable def SharpBound.dens (e : ℝ) (S T : Finset G) : Option G → G ⊕ G → ℝ
  | none, _ => 1
  | some a, Sum.inl y => if y - a ∈ S then 1 else 1 / e
  | some a, Sum.inr y => if y - a ∈ T then e else 1

private lemma SharpBound.exists_of_design {e c a b : ℝ} (he : 1 < e) (S T : Finset G)
    (ha : a = 1 / e + (1 - 1 / e) * (S.card / Fintype.card G))
    (hb : b = 1 + (e - 1) * (T.card / Fintype.card G)) (ha1 : a < 1) (hb1 : 1 < b)
    (hc : c ≤ designValue e a b) :
    ∃ (k l : ℕ) (K : Kernel (Fin k) (Fin l)) (_ : IsMarkovKernel K) (μ : Measure (Fin k))
      (_ : IsProbabilityMeasure μ) (x₀ : Fin k),
      (∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal e * K d' S) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ i₀ : Fin (m + 1),
        ENNReal.ofReal (c / (2 * (m + e))) ≤ mutualInfo μ (shuffleKernel K (fun _ => x₀) i₀) := by
  have he0 : 0 < e := by linarith
  have hinv : 1 / e ≤ 1 := by rw [div_le_one he0]; exact he.le
  have hinv0 : 0 < 1 / e := by positivity
  have hk : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hba : 0 < b - a := by linarith
  -- the mass of the low class
  set α := (b - 1) / (b - a) with hα
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hba.le
  have hα1 : 1 - α = (1 - a) / (b - a) := by rw [hα]; field_simp; ring
  have hα1' : 0 ≤ 1 - α := by rw [hα1]; exact div_nonneg (by linarith) hba.le
  have hmass : α * a + (1 - α) * b = 1 := by rw [hα1, hα]; field_simp; ring
  -- sums over shifted sets
  have hR : ∀ (U : Finset G) (d : G) (A B : ℝ) (F : ℝ → ℝ), ∑ y, F (if y - d ∈ U then A else B)
      = U.card * F A + (Fintype.card G - U.card) * F B := by
    intro U d A B F
    rw [← SharpBound.sum_mem]
    refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun y => ?_
    rw [Equiv.subRight_apply]
    split_ifs <;> rfl
  have hL : ∀ (U : Finset G) (y : G) (A B : ℝ), ∑ d, (if y - d ∈ U then A else B)
      = U.card * A + (Fintype.card G - U.card) * B := by
    intro U y A B
    rw [← SharpBound.sum_mem]
    exact Fintype.sum_equiv (Equiv.subLeft y) _ _ fun d => rfl
  have hval : ∀ x y, SharpBound.dens e S T x y ∈ Icc (1 / e) e ∧
      ∀ x', SharpBound.dens e S T x y ≤ e * SharpBound.dens e S T x' y := by
    have h1 : e * (1 / e) = 1 := by field_simp
    intro x y
    constructor
    · rcases x with _ | d <;> rcases y with y | y <;> simp only [SharpBound.dens] <;>
        (try split_ifs) <;> constructor <;> linarith
    · intro x'
      rcases x with _ | d <;> rcases x' with _ | d' <;> rcases y with y | y <;>
        simp only [SharpBound.dens] <;> (try split_ifs) <;> nlinarith
  have hbarL : ∀ y : G, ∑ d : G, 1 / (Fintype.card G : ℝ) * SharpBound.dens e S T (some d)
      (Sum.inl y) = a := by
    intro y
    simp only [SharpBound.dens]
    rw [← Finset.mul_sum, hL, ha]
    field_simp
    ring
  have hbarR : ∀ y : G, ∑ d : G, 1 / (Fintype.card G : ℝ) * SharpBound.dens e S T (some d)
      (Sum.inr y) = b := by
    intro y
    simp only [SharpBound.dens]
    rw [← Finset.mul_sum, hL, hb]
    field_simp
    ring
  refine SharpBound.exists_of_fintype (X := Option G) (Y := G ⊕ G) (x₀ := none)
    (q := Sum.elim (fun _ => α / Fintype.card G) fun _ => (1 - α) / Fintype.card G)
    (p := fun x => x.elim 0 fun _ => 1 / (Fintype.card G : ℝ)) (t := SharpBound.dens e S T)
    (J := designValue e a b) he.le ?_ ?_ ?_ ?_ (fun _ => rfl) (fun x y => (hval x y).1.1)
    (fun x y => (hval x y).1.2) (fun x x' y => (hval x y).2 x') ?_ ?_ hc
  · rintro (y | y)
    · exact div_nonneg hα0 hk.le
    · exact div_nonneg hα1' hk.le
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · rintro (_ | d)
    · exact le_rfl
    · exact div_nonneg zero_le_one hk.le
  · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · rintro (_ | d)
    · simp only [SharpBound.dens, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
    · simp only [SharpBound.dens, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        ← Finset.mul_sum]
      rw [show ∑ y, (if y - d ∈ S then 1 else 1 / e) = _ from hR S d 1 (1 / e) id,
        show ∑ y, (if y - d ∈ T then e else 1) = _ from hR T d e 1 id]
      refine Eq.trans ?_ hmass
      rw [ha, hb]
      simp only [id]
      field_simp
      ring
  · have h1 : ∀ d : G, ∑ y : G ⊕ G, Sum.elim (fun _ => α / (Fintype.card G : ℝ))
        (fun _ => (1 - α) / (Fintype.card G : ℝ)) y * (SharpBound.dens e S T (some d) y - 1) ^ 2
        = α * ((1 - a) * (1 - 1 / e)) + (1 - α) * ((b - 1) * (e - 1)) := by
      intro d
      simp only [SharpBound.dens, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        ← Finset.mul_sum]
      rw [hR S d 1 (1 / e) fun r => (r - 1) ^ 2, hR T d e 1 fun r => (r - 1) ^ 2, ha, hb]
      field_simp
      ring
    simp only [Fintype.sum_option, Option.elim, h1, zero_mul, zero_add]
    simp only [Fintype.sum_sum_type, hbarL, hbarR, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [hα1, hα, designValue]
    field_simp
    ring

end Design

/-- **Lower bound.** For each `c < sharpConst e` there is one finite randomizer that is good for all numbers
of users `m + 1 ≥ 2`. It can depend on `c`. -/
theorem exists_le_mutualInfo_shuffleKernel {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : ℝ}
    (hc : c < sharpConst (Real.exp ε₀)) :
    ∃ (k l : ℕ) (K : Kernel (Fin k) (Fin l)) (_ : IsMarkovKernel K) (μ : Measure (Fin k))
      (_ : IsProbabilityMeasure μ) (x₀ : Fin k),
      (∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal (Real.exp ε₀) * K d' S) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ i₀ : Fin (m + 1),
        ENNReal.ofReal (c / (2 * (m + Real.exp ε₀)))
          ≤ mutualInfo μ (shuffleKernel K (fun _ => x₀) i₀) := by
  have he : 1 < Real.exp ε₀ := Real.one_lt_exp_iff.2 hε₀
  obtain ⟨k, i, j, hk, hi, hj, ha1, hb1, hv⟩ := exists_design he hc
  have : NeZero k := ⟨hk.ne'⟩
  -- the cyclic interval of length `i`
  have hcard : ∀ i ≤ k, (Finset.univ.filter fun z : ZMod k => z.val < i).card = i := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact (Fin.card_filter_val_lt (n := k + 1) (m := i)).trans (min_eq_right hi)
  exact SharpBound.exists_of_design (G := ZMod k) he
    (Finset.univ.filter fun z : ZMod k => z.val < i)
    (Finset.univ.filter fun z : ZMod k => z.val < j) (by rw [hcard i hi, ZMod.card])
    (by rw [hcard j hj, ZMod.card]) ha1 hb1 hv.le

/-- The worst-case mutual information for `m + 1` users: a supremum over finite alphabets. We do not claim
that a finite randomizer attains it. -/
noncomputable def worstInfo (ε₀ : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (l : ℕ) (K : Kernel (Fin k) (Fin l)) (_ : IsMarkovKernel K)
    (_ : ∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal (Real.exp ε₀) * K d' S)
    (x : Fin (m + 1) → Fin k) (i₀ : Fin (m + 1)) (μ : Measure (Fin k))
    (_ : IsProbabilityMeasure μ), mutualInfo μ (shuffleKernel K x i₀)

/-- Each randomizer gives a lower bound of `worstInfo`. -/
private lemma SharpBound.le_worstInfo {ε₀ : ℝ} {m k l : ℕ} (K : Kernel (Fin k) (Fin l))
    [hKm : IsMarkovKernel K]
    (hK : ∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal (Real.exp ε₀) * K d' S)
    (x : Fin (m + 1) → Fin k) (i₀ : Fin (m + 1)) (μ : Measure (Fin k))
    [hμ : IsProbabilityMeasure μ] :
    mutualInfo μ (shuffleKernel K x i₀) ≤ worstInfo ε₀ m :=
  le_iSup_of_le k <| le_iSup_of_le l <| le_iSup_of_le K <| le_iSup_of_le hKm <|
    le_iSup_of_le hK <| le_iSup_of_le x <| le_iSup_of_le i₀ <| le_iSup_of_le μ <|
      le_iSup_of_le hμ le_rfl

/-- **Two-sided bound for each number of users.** -/
theorem worstInfo_mem_Icc {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {m : ℕ} (hm : 1 ≤ m) :
    worstInfo ε₀ m ∈ Icc
      (ENNReal.ofReal (sharpConst (Real.exp ε₀) / (2 * (m + Real.exp ε₀))))
      (ENNReal.ofReal (sharpConst (Real.exp ε₀) / (2 * m) * (1 + liftError (Real.exp ε₀) / m))) := by
  constructor
  · rcases hε₀.eq_or_lt with h | h
    · -- the constant is `0` for `ε₀ = 0`
      have h1 : sharpConst (Real.exp ε₀) = 0 := by
        rw [← h, Real.exp_zero, sharpConst, ite_eq_left (by norm_num)]
        norm_num
      rw [h1, zero_div, ENNReal.ofReal_zero]
      exact zero_le
    · have hpos : 0 < 2 * ((m : ℝ) + Real.exp ε₀) := by positivity
      refine le_of_forall_lt fun b hb => ?_
      have hbt : b ≠ ∞ := (hb.trans ENNReal.ofReal_lt_top).ne
      have hb' : b.toReal < sharpConst (Real.exp ε₀) / (2 * (m + Real.exp ε₀)) :=
        (ENNReal.lt_ofReal_iff_toReal_lt hbt).1 hb
      obtain ⟨a, ha1, ha2⟩ := exists_between hb'
      obtain ⟨k, l, K, hKm, μ, hμ, x₀, hK, hN⟩ :=
        exists_le_mutualInfo_shuffleKernel h ((lt_div_iff₀ hpos).1 ha2)
      have h2 := (hN m hm 0).trans (SharpBound.le_worstInfo K hK _ 0 μ)
      rw [mul_div_cancel_right₀ _ hpos.ne'] at h2
      exact ((ENNReal.lt_ofReal_iff_toReal_lt hbt).2 ha1).trans_le h2
  · exact iSup_le fun k => iSup_le fun l => iSup_le fun K => iSup_le fun _ => iSup_le fun hK =>
      iSup_le fun x => iSup_le fun i₀ => iSup_le fun μ => iSup_le fun _ =>
        mutualInfo_shuffleKernel_le_sharp hε₀ K hK hm x i₀ μ

/-- **The exact constant for each fixed `ε₀`.** -/
theorem tendsto_worstInfo {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    Tendsto (fun m : ℕ => ENNReal.ofReal (2 * (m + 1)) * worstInfo ε₀ m) atTop
      (𝓝 (ENNReal.ofReal (sharpConst (Real.exp ε₀)))) := by
  have he0 := Real.exp_pos ε₀
  set c := sharpConst (Real.exp ε₀)
  set e := Real.exp ε₀
  set D := liftError e
  have hinv : ∀ a : ℝ, Tendsto (fun m : ℕ => a / (m : ℝ)) atTop (𝓝 0) := fun a =>
    tendsto_natCast_atTop_atTop.const_div_atTop a
  -- the two ends of the interval, scaled with `2 (m + 1)`
  have h1 : Tendsto (fun m : ℕ => c * ((1 + 1 / (m : ℝ)) / (1 + e / m))) atTop (𝓝 c) := by
    have := (((hinv 1).const_add 1).div ((hinv e).const_add 1) (by norm_num)).const_mul c
    simpa using this
  have h2 : Tendsto (fun m : ℕ => c * ((1 + 1 / (m : ℝ)) * (1 + D / m))) atTop (𝓝 c) := by
    have := (((hinv 1).const_add 1).mul ((hinv D).const_add 1)).const_mul c
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ENNReal.tendsto_ofReal h1)
    (ENNReal.tendsto_ofReal h2) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h := worstInfo_mem_Icc hε₀ hm
  · refine le_trans (le_of_eq ?_) (mul_le_mul_right h.1 _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change _ = 2 * ((m : ℝ) + 1) * (c / (2 * (m + e)))
    field_simp
  · refine (mul_le_mul_right h.2 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change 2 * ((m : ℝ) + 1) * (c / (2 * m) * (1 + D / m)) = _
    field_simp

end DPLean
