import DPLean.Sampling.ConvexOrderLimits

/-!
# Example-level sampling against user-level sampling: a conjecture fails at `ε = 0`

Charles et al. (arXiv 2407.07737, "Fine-tuning large language models with user-level differential privacy") compare two ways to train
with a user-level guarantee when each user has `K` records. Example-level sampling (ELS) takes each record with the probability `p`;
the number of the user's records in a batch has the law `Binomial(K, p)`. User-level sampling (ULS) takes the whole user with the
probability `p`. The calibrated noise is `σ = inf {σ > 0 | H^sym_{e^ε}(N(0, σ²), N(X, σ²)) ≤ δ}` (for `T` steps, the product of `T`
independent such pairs), where `H^sym` is the larger of the two hockey-stick divergences, with `X = Binomial(K, p)` for ELS and
`X = Bernoulli(p)` for ULS. Their Conjecture 1 says that `σ_ELS ≤ K σ_ULS` for all `ε`,
`δ`, `T`, `p` and `K`. Their Lemma 1 proves the Rényi form for integer orders.

- The Rényi form holds for each real order `α > 1` (`binomial_mixMoment_le` in `DPLean.Sampling.ConvexOrder`) and for the
  Kullback–Leibler divergence (`binomial_mixEntropy_le` in `DPLean.Sampling.ConvexOrderKL`).
- The conjecture as stated is false. This library already has counterexamples in `DPLean/Literature/ElsUls*.lean` (21 December
  2026), for example `DPLean.Literature.conjecture_one_inf_fails_tv` for `K = 2` and each `0 < p < 1`, with other quantifiers for
  `δ`. This file adds: for one step (`T = 1`), `p = 1/2`, `ε = 0` (both hockey-stick divergences are then the total variation
  distance), each `K ≥ 2` and each `δ` in `(0, 1/2)`: `K σ_ULS < σ_ELS` (`tvNoise_binomial_gt`). This file proves the case
  `p = 1/2` only. For a small `p` the whole interval can fail: for `δ > 1 - (1 - p) ^ K` both infima are `0`.

`mixTV w v` is the total variation distance between `N(0, 1)` and the mixture `∑ i, w i • N(v i, 1)`, for probabilities `w`. After
division of the outputs by `σ`, the pair with the noise `σ` is the pair with standard noise and the shifts `x i / σ`. `tvNoise` is
a real infimum over the scales `σ > 0`; it is `0` for an empty set, so it has the meaning of a calibrated noise only when a
feasible scale exists (this holds in `tvNoise_binomial_gt`). The files in `DPLean/Literature` use values in `ℝ≥0∞`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace DPLean

variable {ι : Type*} [Fintype ι]

/-- The total variation distance between `N(0, 1)` and the mixture `∑ i, w i • N(v i, 1)`, as half of the `L¹` distance of the
densities. -/
noncomputable def mixTV (w v : ι → ℝ) : ℝ := (∫ z, |mixRatio w v z - 1| ∂(gaussianReal 0 1)) / 2

/-! ### Helper lemmas: the density and the total variation distance -/

private lemma continuous_stepRatio (a : ℝ) : Continuous (stepRatio a) := by unfold stepRatio; fun_prop

private lemma continuous_mixRatio (w v : ι → ℝ) : Continuous (mixRatio w v) := by
  unfold mixRatio
  exact continuous_finsetSum _ fun i _ => (continuous_stepRatio (v i)).const_mul _

private lemma integrable_stepRatio (a : ℝ) : Integrable (stepRatio a) (gaussianReal 0 1) := by
  have h : stepRatio a = fun z => Real.exp (-(a ^ 2 / 2)) * Real.exp (a * z) := funext fun z => by
    rw [stepRatio, ← Real.exp_add]; congr 1; ring
  rw [h]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

private lemma integrable_mixRatio (w v : ι → ℝ) : Integrable (mixRatio w v) (gaussianReal 0 1) := by
  unfold mixRatio
  exact integrable_finsetSum _ fun i _ => (integrable_stepRatio (v i)).const_mul _

/-- The density of `N(a, 1)` with respect to `N(0, 1)` is `stepRatio a`. -/
private lemma gaussianReal_eq_withDensity_stepRatio (a : ℝ) :
    gaussianReal a 1 = (gaussianReal 0 1).withDensity fun z => ENNReal.ofReal (stepRatio a z) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (continuous_stepRatio a).measurable.ennreal_ofReal]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, stepRatio]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  push_cast
  ring

private lemma setIntegral_stepRatio (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ z in s, stepRatio a z ∂(gaussianReal 0 1) = (gaussianReal a 1).real s := by
  rw [measureReal_def, gaussianReal_eq_withDensity_stepRatio a, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_stepRatio a).integrableOn
      (ae_of_all _ fun z => (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun z => show 0 ≤ stepRatio a z from (Real.exp_pos _).le)]

private lemma mixGauss_real {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) (A : Set ℝ) :
    (mixGauss w v).real A = ∑ i, w i * (gaussianReal (v i) 1).real A := by
  simp only [mixGauss, measureReal_def, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i)]

private lemma setIntegral_mixRatio_sub_one {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ z in A, (mixRatio w v z - 1) ∂(gaussianReal 0 1) = (mixGauss w v).real A - (gaussianReal 0 1).real A := by
  rw [integral_sub (integrable_mixRatio w v).integrableOn (integrable_const 1), setIntegral_const, smul_eq_mul, mul_one,
    mixGauss_real hw]
  congr 1
  unfold mixRatio
  rw [integral_finsetSum _ fun i _ => ((integrable_stepRatio (v i)).const_mul _).integrableOn]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, setIntegral_stepRatio _ hA]

/-- The gap between `mixTV` and the difference for the event `A` is the integral of this function. It is the negative part of
`mixRatio - 1` on `A` and the positive part outside `A`. -/
private noncomputable def gapFun (w v : ι → ℝ) (A : Set ℝ) (z : ℝ) : ℝ :=
  (|mixRatio w v z - 1| + (mixRatio w v z - 1)) / 2 - A.indicator (fun z => mixRatio w v z - 1) z

private lemma gapFun_nonneg (w v : ι → ℝ) (A : Set ℝ) (z : ℝ) : 0 ≤ gapFun w v A z := by
  unfold gapFun
  by_cases hz : z ∈ A
  · rw [Set.indicator_of_mem hz]; linarith [le_abs_self (mixRatio w v z - 1)]
  · rw [Set.indicator_of_notMem hz]; linarith [neg_abs_le (mixRatio w v z - 1)]

private lemma integrable_sub_one (w v : ι → ℝ) : Integrable (fun z => mixRatio w v z - 1) (gaussianReal 0 1) :=
  (integrable_mixRatio w v).sub (integrable_const 1)

private lemma integrable_gapFun (w v : ι → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Integrable (gapFun w v A) (gaussianReal 0 1) :=
  (((integrable_sub_one w v).abs.add (integrable_sub_one w v)).div_const 2).sub ((integrable_sub_one w v).indicator hA)

private lemma integral_gapFun {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ z, gapFun w v A z ∂(gaussianReal 0 1) = mixTV w v - ((mixGauss w v).real A - (gaussianReal 0 1).real A) := by
  have := isProbabilityMeasure_mixGauss (v := v) hw hw1
  have hi := integrable_sub_one w v
  have h0 : ∫ z, (mixRatio w v z - 1) ∂(gaussianReal 0 1) = 0 := by
    have h := setIntegral_mixRatio_sub_one hw v MeasurableSet.univ
    rwa [setIntegral_univ, probReal_univ, probReal_univ, sub_self] at h
  have hs : Integrable (fun z => (|mixRatio w v z - 1| + (mixRatio w v z - 1)) / 2) (gaussianReal 0 1) :=
    (hi.abs.add hi).div_const 2
  unfold gapFun
  rw [integral_sub hs (hi.indicator hA), integral_div, integral_add hi.abs hi, h0,
    integral_indicator hA, setIntegral_mixRatio_sub_one hw v hA, mixTV, add_zero]

/-- No event has a larger difference of the two probabilities than `mixTV`. -/
theorem mixGauss_sub_le_mixTV {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (mixGauss w v).real A - (gaussianReal 0 1).real A ≤ mixTV w v := by
  have h := integral_gapFun (v := v) hw hw1 hA
  have h0 : 0 ≤ ∫ z, gapFun w v A z ∂(gaussianReal 0 1) := integral_nonneg (gapFun_nonneg w v A)
  linarith

/-- The same in the other direction. -/
theorem gaussian_sub_mixGauss_le_mixTV {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (gaussianReal 0 1).real A - (mixGauss w v).real A ≤ mixTV w v := by
  have := isProbabilityMeasure_mixGauss (v := v) hw hw1
  have h := mixGauss_sub_le_mixTV (v := v) hw hw1 hA.compl
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h
  linarith

/-- An event attains `mixTV`. So `mixTV` is the hockey-stick divergence at `ε = 0`, in each direction. -/
theorem exists_mixGauss_sub_eq_mixTV {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ A : Set ℝ, MeasurableSet A ∧ (mixGauss w v).real A - (gaussianReal 0 1).real A = mixTV w v := by
  have hA : MeasurableSet {z | 1 < mixRatio w v z} := measurableSet_lt measurable_const (continuous_mixRatio w v).measurable
  refine ⟨_, hA, ?_⟩
  have h := integral_gapFun (v := v) hw hw1 hA
  have h0 : ∀ z, gapFun w v {z | 1 < mixRatio w v z} z = 0 := fun z => by
    unfold gapFun
    by_cases hz : 1 < mixRatio w v z
    · rw [Set.indicator_of_mem (by exact hz), abs_of_pos (by linarith)]; ring
    · rw [Set.indicator_of_notMem (by exact hz), abs_of_nonpos (by linarith)]; ring
  simp only [h0, integral_zero] at h
  linarith

theorem stepTV_eq_mixTV (a r : ℝ) :
    stepTV a r = mixTV (fun b : Bool => if b then r else 1 - r) (fun b : Bool => if b then a else 0) := by
  have h : ∀ z, mixRatio (fun b : Bool => if b then r else 1 - r) (fun b : Bool => if b then a else 0) z
      = 1 - r + r * stepRatio a z := fun z => by
    simp [mixRatio, stepRatio]; ring
  simp only [stepTV, mixTV, h]

/-- The weights of the binomial law on `{0, …, K}`. -/
noncomputable def binomWeight (K : ℕ) (p : ℝ) (j : Fin (K + 1)) : ℝ := (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j)

private lemma binomWeight_nonneg (K : ℕ) (j : Fin (K + 1)) : 0 ≤ binomWeight K (1 / 2) j := by
  unfold binomWeight; norm_num

private lemma binomWeight_sum (K : ℕ) : ∑ j, binomWeight K (1 / 2) j = 1 := by
  unfold binomWeight
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * (1 / 2) ^ j * (1 - 1 / 2) ^ (K - j))]
  have h := add_pow (1 / 2 : ℝ) (1 - 1 / 2) K
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma binomWeight_rev (K : ℕ) (j : Fin (K + 1)) : binomWeight K (1 / 2) (Fin.rev j) = binomWeight K (1 / 2) j := by
  have hj : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2
  have e : ((Fin.rev j : Fin (K + 1)) : ℕ) = K - j := by rw [Fin.val_rev]; omega
  unfold binomWeight
  rw [e, Nat.choose_symm hj, Nat.sub_sub_self hj]
  norm_num
  ring

/-- By the symmetry of the weights, the mean of `Φ` at points that are symmetric about `0` is `1/2`. -/
private lemma binomWeight_sum_Phi {K : ℕ} (hK : 0 < K) (a : ℝ) :
    ∑ j : Fin (K + 1), binomWeight K (1 / 2) j * Phi (a / K * (j : ℕ) - a / 2) = 1 / 2 := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have h := Equiv.sum_comp Fin.revPerm fun j : Fin (K + 1) => binomWeight K (1 / 2) j * Phi (a / K * (j : ℕ) - a / 2)
  have e : ∀ j : Fin (K + 1), binomWeight K (1 / 2) (Fin.revPerm j) * Phi (a / K * ((Fin.revPerm j : Fin (K + 1)) : ℕ) - a / 2)
      = binomWeight K (1 / 2) j - binomWeight K (1 / 2) j * Phi (a / K * (j : ℕ) - a / 2) := fun j => by
    have hj : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2
    have e : ((Fin.rev j : Fin (K + 1)) : ℕ) = K - j := by rw [Fin.val_rev]; omega
    rw [Fin.revPerm_apply, binomWeight_rev, e, Nat.cast_sub hj,
      show a / K * ((K : ℝ) - (j : ℕ)) - a / 2 = -(a / K * (j : ℕ) - a / 2) by field_simp; ring, Phi_neg]
    ring
  simp only [e] at h
  rw [Finset.sum_sub_distrib, binomWeight_sum] at h
  linarith

/-- **At `ε = 0` the order of the Rényi form is reversed.** For `p = 1/2` and `K ≥ 2` records, example-level sampling with the noise
`K σ` (signal `a / K` for each record) has a strictly larger total variation distance than user-level sampling with the noise `σ`
(signal `a`). -/
theorem stepTV_lt_binomial_mixTV {K : ℕ} (hK : 2 ≤ K) {a : ℝ} (ha : 0 < a) :
    stepTV a (1 / 2) < mixTV (binomWeight K (1 / 2)) (fun j : Fin (K + 1) => a / K * (j : ℕ)) := by
  have hK0 : (0 : ℝ) < K := by positivity
  set w := binomWeight K (1 / 2) with hwdef
  set v : Fin (K + 1) → ℝ := fun j => a / K * (j : ℕ) with hv
  have hw : ∀ j, 0 ≤ w j := binomWeight_nonneg K
  have hw1 : ∑ j, w j = 1 := binomWeight_sum K
  -- the event `z > a / 2` has the difference `Φ (a / 2) - 1 / 2 = stepTV a (1 / 2)`
  have hdiff : (mixGauss w v).real (Set.Ioi (a / 2)) - (gaussianReal 0 1).real (Set.Ioi (a / 2)) = stepTV a (1 / 2) := by
    rw [mixGauss_real hw, stepTV_eq ha.le (by norm_num)]
    simp only [gaussianReal_real_Ioi]
    rw [binomWeight_sum_Phi (by omega) a, zero_sub, Phi_neg]
    ring
  -- the likelihood ratio at `a / 2` is larger than `1`
  have hL : 1 < mixRatio w v (a / 2) := by
    have hexp : ∀ j : Fin (K + 1), v j * (a / 2) - v j ^ 2 / 2 = a ^ 2 / (2 * K ^ 2) * ((j : ℕ) * (K - (j : ℕ))) := fun j => by
      simp only [hv]; field_simp
    rw [← hw1]
    unfold mixRatio stepRatio
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    · have hj : ((j : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      refine le_mul_of_one_le_right (hw j) (Real.one_le_exp ?_)
      rw [hexp]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    · have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have hw0 : 0 < w ⟨1, by omega⟩ := by
        simp only [hwdef, binomWeight, Nat.choose_one_right]
        norm_num; omega
      refine lt_mul_of_one_lt_right hw0 (Real.one_lt_exp_iff.2 ?_)
      rw [hexp]
      refine mul_pos (by positivity) ?_
      push_cast
      linarith
  -- so the gap function is positive on an interval to the left of `a / 2`
  obtain ⟨l, hl, hl2⟩ := exists_Ioc_subset_of_mem_nhds
    ((isOpen_lt continuous_const (continuous_mixRatio w v)).mem_nhds hL) (exists_lt (a / 2))
  have hpos : 0 < ∫ z, gapFun w v (Set.Ioi (a / 2)) z ∂(gaussianReal 0 1) := by
    rw [integral_pos_iff_support_of_nonneg (gapFun_nonneg w v _) (integrable_gapFun w v measurableSet_Ioi)]
    have hsub : Set.Ioc l (a / 2) ⊆ Function.support (gapFun w v (Set.Ioi (a / 2))) := fun z hz => by
      have h1 : 1 < mixRatio w v z := hl2 hz
      rw [Function.mem_support, gapFun, Set.indicator_of_notMem (by simpa using hz.2), abs_of_pos (by linarith)]
      intro h; linarith
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h => ?_) (measure_mono hsub)
    have h2 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h2
    linarith
  rw [integral_gapFun hw hw1 measurableSet_Ioi, hdiff] at hpos
  linarith

/-- The calibrated noise at `ε = 0` for one step: the infimum of the `σ > 0` for which the total variation distance between
`N(0, σ²)` and `N(X, σ²)` is at most `δ`. The random number `X` has the value `x i` with the probability `w i`. -/
noncomputable def tvNoise (w x : ι → ℝ) (δ : ℝ) : ℝ := sInf {σ : ℝ | 0 < σ ∧ mixTV w (fun i => x i / σ) ≤ δ}

/-- `mixTV` is continuous in the shifts (dominated convergence). -/
private lemma continuous_mixTV {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : Continuous (mixTV w) := by
  refine continuous_iff_continuousAt.2 fun v₀ => ?_
  unfold mixTV
  refine ContinuousAt.div_const ?_ 2
  set B : ℝ := ∑ i, |v₀ i| + 1 with hB
  have hnear : ∀ᶠ v in nhds v₀, ∀ i, |v i| < B := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : ContinuousAt (fun v : ι → ℝ => |v i|) v₀ := (continuous_apply i).abs.continuousAt
    refine hc.eventually_lt continuousAt_const ?_
    have := Finset.single_le_sum (f := fun i => |v₀ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  refine continuousAt_of_dominated (bound := fun z => Real.exp (B * z) + Real.exp (-B * z) + 1) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun v => ((continuous_mixRatio w v).sub continuous_const).abs.aestronglyMeasurable
  · filter_upwards [hnear] with v hv
    refine ae_of_all _ fun z => ?_
    have h1 : mixRatio w v z ≤ Real.exp (B * z) + Real.exp (-B * z) := by
      calc mixRatio w v z ≤ ∑ i, w i * (Real.exp (B * z) + Real.exp (-B * z)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
            have hv' := abs_lt.1 (hv i)
            unfold stepRatio
            rcases le_total 0 z with hz | hz
            · have : Real.exp (v i * z - v i ^ 2 / 2) ≤ Real.exp (B * z) :=
                Real.exp_le_exp.2 (by nlinarith [sq_nonneg (v i), mul_le_mul_of_nonneg_right hv'.2.le hz])
              linarith [Real.exp_pos (-B * z)]
            · have : Real.exp (v i * z - v i ^ 2 / 2) ≤ Real.exp (-B * z) :=
                Real.exp_le_exp.2 (by nlinarith [sq_nonneg (v i), mul_le_mul_of_nonpos_right hv'.1.le hz])
              linarith [Real.exp_pos (B * z)]
        _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
    have h0 : 0 ≤ mixRatio w v z := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith
  · exact ((integrable_exp_mul_gaussianReal _).add (integrable_exp_mul_gaussianReal _)).add (integrable_const 1)
  · refine ae_of_all _ fun z => ?_
    unfold mixRatio stepRatio
    fun_prop

private lemma mixTV_zero {w : ι → ℝ} (hw1 : ∑ i, w i = 1) : mixTV w (fun _ => 0) = 0 := by
  simp [mixTV, mixRatio, stepRatio, hw1]

/-- **Conjecture 1 of arXiv 2407.07737 fails at `ε = 0`.** One step, `p = 1/2`, `K ≥ 2` records for each user, `0 < δ < 1/2`:
the calibrated noise of example-level sampling is strictly larger than `K` times the calibrated noise of user-level sampling. -/
theorem tvNoise_binomial_gt {K : ℕ} (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    (K : ℝ) * tvNoise (fun b : Bool => if b then (1 / 2 : ℝ) else 1 - 1 / 2) (fun b : Bool => if b then (1 : ℝ) else 0) δ <
      tvNoise (binomWeight K (1 / 2)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ)) δ := by
  have hK0 : (0 : ℝ) < K := by positivity
  set c := probit (δ + 1 / 2) with hc
  have hPc : Phi c = δ + 1 / 2 := Phi_probit (by linarith) (by linarith)
  have hP0 : Phi 0 = 1 / 2 := by
    have h := Phi_neg 0
    rw [neg_zero] at h; linarith
  have hc0 : 0 < c := Phi_strictMono.lt_iff_lt.1 (by rw [hPc, hP0]; linarith)
  have hσ₀ : 0 < 1 / (2 * c) := by positivity
  -- the distance of one step of user-level sampling with the noise `σ`
  have hstep : ∀ σ : ℝ, 0 < σ → stepTV (1 / σ) (1 / 2) = Phi (1 / (2 * σ)) - 1 / 2 := fun σ hσ => by
    rw [stepTV_eq (by positivity) (by norm_num), show 1 / σ / 2 = 1 / (2 * σ) by field_simp]
    ring
  have hiff : ∀ σ : ℝ, 0 < σ → (stepTV (1 / σ) (1 / 2) ≤ δ ↔ 1 / (2 * c) ≤ σ) := fun σ hσ => by
    rw [hstep σ hσ, sub_le_iff_le_add, ← hPc, Phi_strictMono.le_iff_le, div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  -- the calibrated noise of user-level sampling
  have huser : tvNoise (fun b : Bool => if b then (1 / 2 : ℝ) else 1 - 1 / 2) (fun b : Bool => if b then (1 : ℝ) else 0) δ
      = 1 / (2 * c) := by
    have hset : {σ : ℝ | 0 < σ ∧ mixTV (fun b : Bool => if b then (1 / 2 : ℝ) else 1 - 1 / 2)
        (fun b : Bool => (if b then (1 : ℝ) else 0) / σ) ≤ δ} = Set.Ici (1 / (2 * c)) := by
      ext σ
      have e : (fun b : Bool => (if b then (1 : ℝ) else 0) / σ) = fun b : Bool => if b then 1 / σ else 0 := by
        funext b; cases b <;> simp
      rw [Set.mem_ofPred_eq, e, ← stepTV_eq_mixTV, Set.mem_Ici]
      exact ⟨fun h => (hiff σ h.1).1 h.2, fun h => ⟨hσ₀.trans_le h, (hiff σ (hσ₀.trans_le h)).2 h⟩⟩
    rw [tvNoise, hset, csInf_Ici]
  rw [huser]
  set w := binomWeight K (1 / 2) with hwdef
  have hcont : Continuous (mixTV w) := continuous_mixTV (binomWeight_nonneg K) (binomWeight_sum K)
  set F : ℝ → ℝ := fun σ => mixTV w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) with hF
  -- no noise up to `K / (2 c)` is sufficient for example-level sampling
  have hsmall : ∀ σ : ℝ, 0 < σ → σ ≤ K * (1 / (2 * c)) → δ < F σ := fun σ hσ hle => by
    have h := stepTV_lt_binomial_mixTV hK (a := K / σ) (by positivity)
    have e : (fun j : Fin (K + 1) => (K : ℝ) / σ / K * (j : ℕ)) = fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ := by
      funext j; field_simp
    rw [e] at h
    refine lt_of_le_of_lt ?_ h
    rw [stepTV_eq (by positivity) (by norm_num)]
    have h2 : c ≤ K / σ / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      rw [mul_one_div, le_div_iff₀ (by positivity)] at hle
      linarith
    have h3 := Phi_strictMono.monotone h2
    rw [hPc] at h3
    linarith
  have hs₁ : 0 < K * (1 / (2 * c)) := by positivity
  -- by continuity, a slightly larger noise is also not sufficient
  have hFc : ContinuousAt F (K * (1 / (2 * c))) := by
    refine hcont.continuousAt.comp (f := fun (σ : ℝ) (j : Fin (K + 1)) => ((j : ℕ) : ℝ) / σ) ?_
    exact continuousAt_pi.2 fun j => continuousAt_const.div continuousAt_id hs₁.ne'
  obtain ⟨u, hu, hu2⟩ := exists_Ico_subset_of_mem_nhds
    (hFc.eventually (lt_mem_nhds (hsmall _ hs₁ le_rfl))) (exists_gt _)
  -- a large noise is sufficient
  have hne : {σ : ℝ | 0 < σ ∧ F σ ≤ δ}.Nonempty := by
    have ht : Filter.Tendsto F Filter.atTop (nhds 0) := by
      rw [← mixTV_zero (binomWeight_sum K)]
      refine (hcont.tendsto _).comp (f := fun (σ : ℝ) (j : Fin (K + 1)) => ((j : ℕ) : ℝ) / σ) ?_
      exact tendsto_pi_nhds.2 fun j => Filter.tendsto_id.const_div_atTop _
    obtain ⟨σ, h1, h2⟩ := ((Filter.eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hδ))).exists
    exact ⟨σ, h1, h2.le⟩
  refine lt_of_lt_of_le hu (le_csInf hne fun σ hσ => ?_)
  by_contra hlt
  rw [not_le] at hlt
  rcases le_total σ (K * (1 / (2 * c))) with h | h
  · exact absurd hσ.2 (not_le.2 (hsmall σ hσ.1 h))
  · exact absurd hσ.2 (not_le.2 (hu2 ⟨h, hlt⟩))

end DPLean
