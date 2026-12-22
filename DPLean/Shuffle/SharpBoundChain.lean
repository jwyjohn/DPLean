import DPLean.Shuffle.SharpBound
import DPLean.Shuffle.ShuffleKLExact
import DPLean.Shuffle.ChainLiftMoment

/-!
# The upper bounds with the three-step error term

The lift with three steps gives the upper bounds of `ShuffleKL.lean`, `ShuffleKLExact.lean` and
`SharpBound.lean` with the relative error `chainError e m` in place of `liftError e / m`. For fixed
`e > 1` the new error is smaller for all sufficiently large `m`; the quotient tends to `1 / e`.
-/

open MeasureTheory ProbabilityTheory Set Finset InformationTheory
open scoped ENNReal

namespace DPLean

open private symAvg measurable_symAvg abs_symAvg_le symAvg_symm symAvg_sq_le integrable_of_abs_le'
  integral_shuffleLaw_eq isProb_slotLaws isRatioDensity_mix integral_pi_mix
  exists_density_shuffleLaw sq_integral_mul_le' from DPLean.Shuffle.ShuffleKL
open private BM BM.integrable BM.const BM.add BM.mul BM.sub BM.sum BM.inv IsRatioDensity.bm
  from DPLean.Shuffle.ShuffleKLExact
open private ShuffleInfo.exists_common ShuffleInfo.exists_density
  from DPLean.Shuffle.MutualInformation
open private klDiv_compProd_const_le_integral from DPLean.Shuffle.MutualInfoDensity
open private SharpBound.shuffleKernel_apply SharpBound.shuffleKernel_bind SharpBound.bind_mem
  SharpBound.integral_bind SharpBound.integral_densLaw SharpBound.abs_div_le SharpBound.integrable
  from DPLean.Shuffle.SharpBound

private lemma chainError_nonneg {e : ℝ} {m : ℕ} (hm : 3 ≤ m) (he : 1 ≤ e) :
    0 ≤ chainError e m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (0 : ℝ) < m - 1 := by linarith
  have h2 : (0 : ℝ) < m - 2 := by linarith
  unfold chainError ratioChi
  positivity

section KL

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ} {Q : Measure Z} [IsProbabilityMeasure Q]
  {ρ g : Fin (m + 1) → Z → ℝ} {r s : Z → ℝ} {e γ C : ℝ} {i₀ : Fin (m + 1)}

omit [IsProbabilityMeasure Q] in
/-- The score of the lift with three steps is measurable and bounded. -/
private lemma bm_chainScore {q : Z → ℝ} (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C) :
    BM (chainScore ρ g q i₀) := by
  -- a function of one coordinate
  have hev : ∀ {u : Z → ℝ}, BM u → ∀ i, BM fun z : Fin (m + 1) → Z => u (z i) :=
    fun hu i => ⟨hu.1.comp (measurable_pi_apply i), hu.2.imp fun _ hB z => hB (z i)⟩
  have hgb : ∀ i, BM (g i) := fun i => ⟨hg i, C, hgC i⟩
  have hρb : ∀ i, BM (ρ i) := fun i => IsRatioDensity.bm (hρ i) hγ
  have hqb : BM q := IsRatioDensity.bm hq hγ
  have hU : ∀ i j, BM fun z => (ρ i z - q z) * (ρ j z)⁻¹ := fun i j =>
    BM.mul (BM.sub (hρb i) hqb) (BM.inv (hρ j).meas hγ (hρ j).lower)
  have hW : ∀ k, BM fun z => ρ k z * (q z)⁻¹ := fun k =>
    BM.mul (hρb k) (BM.inv hq.meas hγ hq.lower)
  unfold chainScore
  simp only [div_eq_mul_inv]
  refine BM.add (BM.add (BM.mul (BM.sum _ fun i => hev (hgb i) i) (BM.const _))
    (BM.mul (BM.sum _ fun i => BM.sum _ fun j => ?_) (BM.const _)))
    (BM.mul (BM.sum _ fun i => BM.sum _ fun j => BM.sum _ fun k => ?_) (BM.const _))
  · exact BM.mul (hev (hgb i) i) (hev (hU i j) j)
  · exact BM.mul (BM.mul (BM.mul (hev (hgb i) i) (hev (hU i j) j)) (hev (hU j k) k))
      (hev (hW k) i₀)

/-- Upper bound for each family `g` of centred functions with `∑ i, g i ρ i = m (r - s)`. -/
theorem klDiv_shuffleLaw_le_of_score_chain (hm : 3 ≤ m) (he : 1 ≤ e) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hr : IsRatioDensity Q r e γ)
    (hs : IsRatioDensity Q s e γ) (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (hg0 : ∀ i ≠ i₀, ∫ z, g i z * ρ i z ∂Q = 0)
    (hsum : ∀ z, ∑ i ∈ univ.erase i₀, g i z * ρ i z = m * (r z - s z)) :
    klDiv (shuffleLaw (slotLaws Q ρ i₀ r)) (shuffleLaw (slotLaws Q ρ i₀ s))
      ≤ ENNReal.ofReal ((∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q) / (2 * m ^ 2)
          * (1 + chainError e m)) := by
  have i1 := isProb_slotLaws (i₀ := i₀) hγ hρ hr
  have i2 := isProb_slotLaws (i₀ := i₀) hγ hρ hs
  obtain ⟨he0, h, hh, hha, hhb, hP⟩ := exists_density_shuffleLaw (i₀ := i₀) hγ hρ hr hs
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (by omega : 0 < m)
  have hV : 0 ≤ ∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun z =>
      mul_nonneg (sq_nonneg _) (hγ.le.trans ((hρ i).lower z))
  have hE : 0 ≤ chainError e m := chainError_nonneg hm he
  rw [show (∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q) / (2 * (m : ℝ) ^ 2)
      * (1 + chainError e m)
    = ((∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q) / (m : ℝ) ^ 2
      * (1 + chainError e m)) / 2 by field_simp]
  refine klDiv_le_of_dual hh (inv_pos.2 he0) hha hhb hP (by positivity)
    fun t ht φ hφ ⟨C₀, hC₀⟩ => ?_
  have hq := isRatioDensity_mix hr hs ht
  have i3 := isProb_slotLaws (i₀ := i₀) hγ hρ hq
  -- replace `φ` by its symmetric mean
  have hψm := measurable_symAvg hφ
  have hψC := abs_symAvg_le hC₀
  have key := integral_symm_mul_chainScore (C := max C C₀) hm hγ hρ hq hr hs hg
    (fun i z => (hgC i z).trans (le_max_left _ _)) hsum hψm
    (fun z => (hψC z).trans (le_max_right _ _)) (symAvg_symm φ)
  have hφ2C : ∀ z, |φ z ^ 2| ≤ C₀ ^ 2 := fun z => by
    rw [abs_pow]
    have := hC₀ z
    gcongr
  have h3 : ∫ z, symAvg φ z ^ 2 ∂(Measure.pi (slotLaws Q ρ i₀ fun z => (1 - t) * s z + t * r z))
      ≤ (1 - t) * (∫ z, φ z ^ 2 ∂(shuffleLaw (slotLaws Q ρ i₀ s)))
        + t * ∫ z, φ z ^ 2 ∂(shuffleLaw (slotLaws Q ρ i₀ r)) := by
    rw [integral_shuffleLaw_eq _ (hφ.pow_const 2) hφ2C,
      integral_shuffleLaw_eq _ (hφ.pow_const 2) hφ2C,
      ← integral_pi_mix hγ hρ hr hs ht (measurable_symAvg (hφ.pow_const 2)) (abs_symAvg_le hφ2C)]
    refine integral_mono (integrable_of_abs_le' (hψm.pow_const 2) (C := C₀ ^ 2) fun z => ?_)
      (integrable_of_abs_le' (measurable_symAvg (hφ.pow_const 2)) (abs_symAvg_le hφ2C))
      (symAvg_sq_le φ)
    rw [abs_pow]
    have := hψC z
    gcongr
  obtain ⟨hSm, B, hB⟩ := bm_chainScore (i₀ := i₀) hγ hρ hq hg hgC
  rw [integral_shuffleLaw_eq _ hφ hC₀, integral_shuffleLaw_eq _ hφ hC₀, ← key]
  refine (sq_integral_mul_le' hψm hSm hψC hB).trans ?_
  rw [mul_comm]
  exact mul_le_mul (integral_chainScore_sq_le hm he hγ hρ hq hg hgC hg0) h3
    (integral_nonneg fun z => sq_nonneg _) (by positivity)

/-- The upper bound for each configuration, with the three-step error term. -/
theorem klDiv_shuffleLaw_le_chain (hm : 3 ≤ m) (he : 1 ≤ e) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hr : IsRatioDensity Q r e γ)
    (hs : IsRatioDensity Q s e γ) :
    klDiv (shuffleLaw (slotLaws Q ρ i₀ r)) (shuffleLaw (slotLaws Q ρ i₀ s))
      ≤ ENNReal.ofReal (shuffleChi Q ρ i₀ r s / (2 * m) * (1 + chainError e m)) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨f, C, c, hf, hfC, hc, hsum⟩ := exists_score (i₀ := i₀) hm1 hγ hρ hr hs
  have hchi := shuffleChi_eq hm1 hγ hρ hf hfC (fun i _ => hc i) hsum
  obtain ⟨D, hD⟩ : ∃ D, ∀ i, |c i| ≤ D :=
    ⟨∑ i, |c i|, fun i => Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)⟩
  have h := klDiv_shuffleLaw_le_of_score_chain (g := fun i z => f z - c i) (C := C + D) hm he hγ
    hρ hr hs (fun i => hf.sub_const _)
    (fun i z => (abs_sub _ _).trans (add_le_add (hfC z) (hD i)))
    (fun i _ => by
      have hfb : BM f := ⟨hf, C, hfC⟩
      have hρb := IsRatioDensity.bm (hρ i) hγ
      simp only [sub_mul]
      rw [integral_sub (BM.integrable (BM.mul hfb hρb))
        (BM.integrable (BM.mul (BM.const (c i)) hρb)),
        integral_const_mul, (hρ i).mean, hc i, mul_one, sub_self]) hsum
  refine h.trans (le_of_eq ?_)
  rw [hchi]
  congr 1
  field_simp

end KL

/-- **Upper bound with the sharp constant and the three-step error term**, for all randomizers, all
input laws and all inputs of the other users. -/
theorem mutualInfo_shuffleKernel_le_sharp_chain {𝒳 Z : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Z] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (K : Kernel 𝒳 Z) [IsMarkovKernel K]
    (hK : ∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal (Real.exp ε₀) * K d' S)
    {m : ℕ} (hm : 3 ≤ m) (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] :
    mutualInfo μ (shuffleKernel K x i₀)
      ≤ ENNReal.ofReal (sharpConst (Real.exp ε₀) / (2 * m)
          * (1 + chainError (Real.exp ε₀) m)) := by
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
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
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
  let B : ℝ := (1 + chainError e m) / (2 * m ^ 2)
  have hE : 0 ≤ chainError e m := chainError_nonneg hm he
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
    refine (klDiv_shuffleLaw_le_of_score_chain (ρ := ρ) (g := fun i z => (r d z - s z) / ρ i z)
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

/-- The supremum over finite alphabets has the same upper bound. -/
theorem worstInfo_le_chain {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {m : ℕ} (hm : 3 ≤ m) :
    worstInfo ε₀ m ≤ ENNReal.ofReal (sharpConst (Real.exp ε₀) / (2 * m)
      * (1 + chainError (Real.exp ε₀) m)) := by
  exact iSup_le fun k => iSup_le fun l => iSup_le fun K => iSup_le fun _ => iSup_le fun hK =>
    iSup_le fun x => iSup_le fun i₀ => iSup_le fun μ => iSup_le fun _ =>
      mutualInfo_shuffleKernel_le_sharp_chain hε₀ K hK hm x i₀ μ

end DPLean
