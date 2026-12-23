import DPLean.OneDirection.CrossingRange
import DPLean.OneDirection.Conjecture12
import DPLean.OneDirection.SampledStep

/-!
# DP-SGD: deterministic batches and Poisson sampling cross exactly once

Chua, Ghazi, Kamath, Kumar, Manurangsi, Sinha and Zhang, *How Private are DP-SGD Implementations?*, ICML 2024 (arXiv 2403.17673),
compare two curves for one epoch with `T` batches. Each curve is the larger one of the two directions. For `ε ≥ 0` the larger
direction is the one below:

* `δ_D (ε)`, deterministic batches: the curve of `N(1, σ²)` against `N(0, σ²)`;
* `δ_P (ε)`, Poisson sampling with the rate `1 / T`: the curve of the `T`-fold product of
  `(1 - 1/T) N(0, σ²) + (1/T) N(1, σ²)` against `N(0, σ²)^T`.

Their Theorem 4.2 says that `δ_D (ε) > δ_P (ε)` for `0 ≤ ε < ε₀` and `δ_D (ε) < δ_P (ε)` for `ε > ε₁`, for some `ε₀` and `ε₁`.
Their Conjecture 4.3 says that this is true with one common threshold `ε₀ = ε₁`.

**Credit.** The first public proof that we know is Theorem 1 of "Two conjectures on the privacy curves of the subsampled Gaussian
mechanism" (SOTA project of Continuable Intelligence, 5 December 2026, with a Lean proof). This file gives an independent
proof as a corollary of the general theorem `existsUnique_crossing` for an arbitrary random shift. The result for a general sampling
rate `q` and a general GDP parameter `μ` is `exists_unique_crossing`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The privacy curve of `T` steps with Poisson sampling at the rate `q ≤ 1` and noise `σ`, remove direction. -/
noncomputable def poissonProductCurve (T : ℕ) (q : ℝ≥0∞) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  hockeyStick ε (Measure.pi fun _ : Fin T => pairP q 1 σ) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))

/-! ### The law of the shift -/

/-- The law of the random vector of zeros and ones, as a finite sum over the masks. -/
private noncomputable def maskLaw (T : ℕ) (q : ℝ≥0∞) : Measure (Fin T → ℝ) :=
  Measure.pi fun _ : Fin T => mix q (Measure.dirac (0 : ℝ)) (Measure.dirac 1)

private lemma isProb_maskLaw (T : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) : IsProbabilityMeasure (maskLaw T q) := by
  have := mix_isProbabilityMeasure q hq (Measure.dirac (0 : ℝ)) (Measure.dirac 1)
  unfold maskLaw; infer_instance

private lemma shiftMix_maskLaw (T : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) :
    shiftMix (maskLaw T q) (fun _ => σ) = Measure.pi fun _ : Fin T => pairP q 1 σ := by
  have := mix_isProbabilityMeasure q hq (Measure.dirac (0 : ℝ)) (Measure.dirac 1)
  simp_rw [pairP, mix_gaussian_eq_bind]
  exact (pi_bind_gaussian_eq_shiftMix (fun _ : Fin T => mix q (Measure.dirac (0 : ℝ)) (Measure.dirac 1))
    fun _ => σ).symm

/-- The weight of a mask. -/
private noncomputable def maskWeight {T : ℕ} (q : ℝ≥0∞) (b : Fin T → Bool) : ℝ≥0∞ :=
  ∏ i, if b i then q else 1 - q

private lemma sum_maskWeight (T : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) :
    ∑ b : Fin T → Bool, maskWeight q b = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset Bool))
    (fun _ b => if b then q else 1 - q)
  simp only [Fintype.piFinset_univ] at h
  unfold maskWeight
  rw [← h]
  simp [add_tsub_cancel_of_le hq]

private lemma maskLaw_eq_sum (T : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) :
    maskLaw T q = ∑ b : Fin T → Bool, maskWeight q b •
      Measure.dirac (fun i => if b i then (1 : ℝ) else 0) := by
  have := mix_isProbabilityMeasure q hq (Measure.dirac (0 : ℝ)) (Measure.dirac 1)
  refine Measure.pi_eq fun s hs => ?_
  have h := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset Bool))
    (fun i b => (if b then q else 1 - q) * (s i).indicator (1 : ℝ → ℝ≥0∞) (if b then 1 else 0))
  simp only [Fintype.piFinset_univ] at h
  have h1 : ∀ i, mix q (Measure.dirac (0 : ℝ)) (Measure.dirac 1) (s i)
      = ∑ b : Bool, (if b then q else 1 - q) * (s i).indicator (1 : ℝ → ℝ≥0∞) (if b then 1 else 0) := by
    intro i
    rw [mix_apply, Measure.dirac_apply' _ (hs i), Measure.dirac_apply' _ (hs i)]
    simp [add_comm]
  simp_rw [h1]
  rw [h, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, maskWeight,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  congr 1
  by_cases hb : (fun i => if b i then (1 : ℝ) else 0) ∈ univ.pi s
  · rw [indicator_of_mem hb]
    symm
    exact Finset.prod_eq_one fun i _ => indicator_of_mem (hb i (mem_univ i)) _
  · rw [indicator_of_notMem hb]
    simp only [mem_univ_pi, not_forall] at hb
    obtain ⟨i, hi⟩ := hb
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

private lemma ae_maskLaw (T : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) :
    ∀ᵐ v ∂(maskLaw T q), ∀ i, |v i| ≤ 1 := by
  have hm : MeasurableSet {v : Fin T → ℝ | ∀ i, |v i| ≤ 1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  rw [ae_iff, maskLaw_eq_sum T hq, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h : (fun i => if b i then (1 : ℝ) else 0) ∉ {v : Fin T → ℝ | ∀ i, |v i| ≤ 1}ᶜ := by
    simp only [mem_compl_iff, mem_ofPred_eq, not_not]
    intro i
    split_ifs <;> simp
  have h1 := Measure.dirac_apply' (fun i => if b i then (1 : ℝ) else 0) hm.compl
  rw [indicator_of_notMem h] at h1
  rw [Measure.smul_apply]
  exact (congrArg (maskWeight q b • ·) h1).trans (smul_zero _)

/-- The norm of a vector with entries of absolute value at most `1`, in units of the noise. -/
private lemma norm_mask_le {T : ℕ} (σ : ℝ≥0) {v : Fin T → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    ‖(WithLp.toLp 2 fun i => v i / (σ : ℝ) : EuclideanSpace ℝ (Fin T))‖ ≤ √T / σ := by
  have h : √T / σ = √(T / (σ : ℝ) ^ 2) := by
    rw [Real.sqrt_div (Nat.cast_nonneg T), Real.sqrt_sq σ.coe_nonneg]
  rw [EuclideanSpace.norm_eq, h]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin T, ‖v i / (σ : ℝ)‖ ^ 2 ≤ ∑ _ : Fin T, 1 / (σ : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs, abs_div, div_pow, NNReal.abs_eq]
        gcongr
        exact pow_le_one₀ (abs_nonneg _) (hv i)
    _ = T / (σ : ℝ) ^ 2 := by simp [div_eq_mul_inv]

private lemma norm_ones {T : ℕ} (σ : ℝ≥0) :
    ‖(WithLp.toLp 2 fun _ => (1 : ℝ) / (σ : ℝ) : EuclideanSpace ℝ (Fin T))‖ = √T / σ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq (by positivity)]
  ring

private lemma outerRadius_maskLaw_le (T : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) :
    outerRadius (maskLaw T q) (fun _ => σ) ≤ ENNReal.ofReal (√T / σ) := by
  have hm : Measurable fun v : Fin T → ℝ =>
    (WithLp.toLp 2 fun i => v i / (σ : ℝ) : EuclideanSpace ℝ (Fin T)) := by fun_prop
  refine essSup_le_of_ae_le _ ?_
  rw [EventuallyLE, whitened, ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
  filter_upwards [ae_maskLaw T hq] with v hv
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_mask_le σ hv)

private lemma le_outerRadius_maskLaw (T : ℕ) {q : ℝ≥0∞} (hq0 : 0 < q) (hq : q ≤ 1) (σ : ℝ≥0) :
    ENNReal.ofReal (√T / σ) ≤ outerRadius (maskLaw T q) (fun _ => σ) := by
  rcases hq.eq_or_lt with rfl | hq1
  · -- the shift is constant
    have h : maskLaw T 1 = ∑ _ : Unit, (1 : ℝ≥0∞) • Measure.dirac (fun _ : Fin T => (1 : ℝ)) := by
      have h1 : mix 1 (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = Measure.dirac 1 := by simp [mix]
      rw [maskLaw, h1]
      simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      simp_rw [Measure.dirac_apply' _ (hs _)]
      by_cases hb : (fun _ : Fin T => (1 : ℝ)) ∈ univ.pi s
      · rw [indicator_of_mem hb]
        exact (Finset.prod_eq_one fun i _ => indicator_of_mem (hb i (mem_univ i)) _).symm
      · rw [indicator_of_notMem hb]
        simp only [mem_univ_pi, not_forall] at hb
        obtain ⟨i, hi⟩ := hb
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    rw [h, outerRadius_finite _ (by simp) (by simp)]
    refine le_iSup_of_le () ?_
    rw [← ofReal_norm, norm_ones]
  · have hw : ∀ b : Fin T → Bool, maskWeight q b ≠ 0 := fun b =>
      Finset.prod_ne_zero_iff.2 fun i _ => by
        split_ifs
        exacts [hq0.ne', (tsub_pos_of_lt hq1).ne']
    rw [maskLaw_eq_sum T hq, outerRadius_finite _ hw (sum_maskWeight T hq)]
    refine le_iSup_of_le (fun _ => true) ?_
    simp only [ite_true]
    rw [← ofReal_norm, norm_ones]

private lemma innerRadius_maskLaw (T : ℕ) {q : ℝ≥0∞} (hq0 : 0 < q) (hq1 : q < 1) (σ : ℝ≥0) :
    innerRadius (maskLaw T q) (fun _ => σ) = 0 := by
  have hw : ∀ b : Fin T → Bool, maskWeight q b ≠ 0 := fun b =>
    Finset.prod_ne_zero_iff.2 fun i _ => by
      split_ifs
      exacts [hq0.ne', (tsub_pos_of_lt hq1).ne']
  rw [maskLaw_eq_sum T hq1.le, innerRadius_finite _ hw (sum_maskWeight T hq1.le)]
  refine Metric.infDist_zero_of_mem (subset_convexHull ℝ _ ⟨fun _ => false, ?_⟩)
  ext i
  simp

private lemma curve_eq_maskLaw (T : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) (ε : ℝ) :
    poissonProductCurve T q σ ε = hockeyStick ε (shiftMix (maskLaw T q) fun _ => σ) (noisePi fun _ => σ) := by
  rw [shiftMix_maskLaw T hq]; rfl

/-- The product pair is a random shift plus noise, and the coordinates of the shift have absolute value at most `1`. (The shift in
the proof is a random vector of zeros and ones.) -/
theorem exists_shiftMix_eq_product (T : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) :
    ∃ π : Measure (Fin T → ℝ), IsProbabilityMeasure π ∧ (∀ᵐ v ∂π, ∀ i, |v i| ≤ 1) ∧
      shiftMix π (fun _ => σ) = Measure.pi fun _ : Fin T => pairP q 1 σ := by
  exact ⟨maskLaw T q, isProb_maskLaw T hq, ae_maskLaw T hq, shiftMix_maskLaw T hq σ⟩

/-- For `q < 1` and `μ > 0` there is a real `ε` where the product curve is strictly smaller than the `μ`-GDP curve. -/
theorem poissonProductCurve_lt_left (T : ℕ) {q : ℝ≥0∞} (hq : q < 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ ε, poissonProductCurve T q σ ε < deltaGauss ε μ := by
  rcases (zero_le (a := q)).eq_or_lt with rfl | hq0
  · -- without sampling the two laws are equal, and the curve is `0` at `ε = 0`
    refine ⟨0, lt_of_le_of_lt (b := 0) ?_ ((zero_le).trans_lt
      (deltaGauss_strictMono 0 (half_pos hμ) (half_lt_self hμ)))⟩
    have h : pairP 0 1 σ = gaussianReal 0 (σ ^ 2) := by simp [pairP, mix]
    rw [poissonProductCurve, h, hockeyStick_le_iff, indist_approx_iff]
    intro S _
    simp
  · have := isProb_maskLaw T hq.le
    simp_rw [curve_eq_maskLaw T hq.le]
    exact exists_curve_lt_gdp _ _ (fun _ => hσ) (by rwa [innerRadius_maskLaw T hq0 hq])

/-- For `q > 0` and `0 < μ < √T / σ` there is a real `ε` where the product curve is strictly larger than the `μ`-GDP curve. For
`q < 1` the theorem `exists_unique_crossing` gives the order on complete half lines. -/
theorem lt_poissonProductCurve_right {T : ℕ} {q : ℝ≥0∞} (hq0 : 0 < q) (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) (hμT : μ < √T / σ) :
    ∃ ε, deltaGauss ε μ < poissonProductCurve T q σ ε := by
  have := isProb_maskLaw T hq
  simp_rw [curve_eq_maskLaw T hq]
  exact exists_gdp_lt_curve _ _ (fun _ => hσ) hμ
    (((ENNReal.ofReal_lt_ofReal_iff (hμ.trans hμT)).2 hμT).trans_le (le_outerRadius_maskLaw T hq0 hq σ))

/-- **Exactly one crossing.** Let `0 < q < 1` and `0 < μ < √T / σ`. There is exactly one point `ε₀` where the curve of `T`
subsampled steps meets the `μ`-GDP curve. The subsampled curve is strictly smaller for `ε < ε₀` and strictly larger for
`ε > ε₀`. -/
theorem exists_unique_crossing {T : ℕ} {q : ℝ≥0∞} (hq0 : 0 < q) (hq : q < 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {μ : ℝ}
    (hμ : 0 < μ) (hμT : μ < √T / σ) :
    ∃! ε₀ : ℝ, poissonProductCurve T q σ ε₀ = deltaGauss ε₀ μ ∧
      (∀ ε < ε₀, poissonProductCurve T q σ ε < deltaGauss ε μ) ∧
      ∀ ε > ε₀, deltaGauss ε μ < poissonProductCurve T q σ ε := by
  have := isProb_maskLaw T hq.le
  simp_rw [curve_eq_maskLaw T hq.le]
  exact existsUnique_crossing _ _ (fun _ => hσ) hμ (by rwa [innerRadius_maskLaw T hq0 hq])
    (((ENNReal.ofReal_lt_ofReal_iff (hμ.trans hμT)).2 hμT).trans_le
      (le_outerRadius_maskLaw T hq0 hq.le σ))

/-- For `μ > 0` with `μ ≥ √T / σ` the GDP curve is at least the subsampled curve at all points. For `q = 1` and `μ = √T / σ` the
two curves are equal. -/
theorem poissonProductCurve_le_of_ge {T : ℕ} {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {μ : ℝ}
    (hμ : 0 < μ) (hμT : √T / σ ≤ μ) (ε : ℝ) : poissonProductCurve T q σ ε ≤ deltaGauss ε μ := by
  have := isProb_maskLaw T hq
  rw [curve_eq_maskLaw T hq]
  exact curve_le_of_outerRadius_le _ _ (fun _ => hσ) hμ
    ((outerRadius_maskLaw_le T hq σ).trans (ENNReal.ofReal_le_ofReal hμT)) ε

/-! ### The value at `ε = 0` -/

/-- Two probability measures have a common part with the mass `1 - TV`. -/
private lemma exists_common_part {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ R : Measure Ω, R ≤ P ∧ R ≤ Q ∧ 1 ≤ R univ + hockeyStick 0 P Q := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  refine ⟨P.restrict s + Q.restrict sᶜ, ?_, ?_, ?_⟩
  · calc P.restrict s + Q.restrict sᶜ ≤ P.restrict s + P.restrict sᶜ := by
          exact add_le_add le_rfl hs.ge_on_compl
      _ = P := Measure.restrict_add_restrict_compl hs.measurableSet
  · calc P.restrict s + Q.restrict sᶜ ≤ Q.restrict s + Q.restrict sᶜ := by
          exact add_le_add hs.le_on le_rfl
      _ = Q := Measure.restrict_add_restrict_compl hs.measurableSet
  · have h := apply_le_hockeyStick 0 P Q hs.measurableSet.compl
    rw [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h
    calc (1 : ℝ≥0∞) = P s + P sᶜ := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
      _ ≤ P s + (Q sᶜ + hockeyStick 0 P Q) := by gcongr
      _ = _ := by simp [add_assoc]

/-- The product measure is monotone in the factors. -/
private lemma pi_mono_measure {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {R P : Measure Ω}
    (h : R ≤ P) : (Measure.pi fun _ : ι => R) ≤ Measure.pi fun _ : ι => P := by
  rw [Measure.pi, Measure.pi]
  refine Measure.le_iff.2 fun S hS => ?_
  rw [toMeasure_apply _ _ hS, toMeasure_apply _ _ hS]
  refine (OuterMeasure.le_boundedBy.2 fun s => (OuterMeasure.boundedBy_le s).trans ?_) S
  exact Finset.prod_le_prod fun i _ => h _

/-- **Total variation of a product.** If one step has a distance of at most `t`, then `T` steps have a distance of at most
`1 - (1 - t)^T`. -/
private lemma tv_pi_le (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t : ℝ≥0∞} (ht : hockeyStick 0 P Q ≤ t) :
    hockeyStick 0 (Measure.pi fun _ : Fin T => P) (Measure.pi fun _ : Fin T => Q) ≤ 1 - (1 - t) ^ T := by
  obtain ⟨R, hP, hQ, hR⟩ := exists_common_part P Q
  have hRf : IsFiniteMeasure R := isFiniteMeasure_of_le P hP
  have hm : (1 - t) ^ T ≤ (Measure.pi fun _ : Fin T => R) univ := by
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    exact tsub_le_iff_right.2 (hR.trans (by gcongr))
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul]
  have h1 := pi_mono_measure (ι := Fin T) hP
  have h2 := pi_mono_measure (ι := Fin T) hQ
  set A := Measure.pi fun _ : Fin T => P
  set B := Measure.pi fun _ : Fin T => Q
  set C := Measure.pi fun _ : Fin T => R
  -- outside of `S` the product `A` has at least the mass of the common part
  have h3 : A S + C univ ≤ C S + 1 := by
    calc A S + C univ = C S + (A S + C Sᶜ) := by rw [← measure_add_measure_compl hS]; ring
      _ ≤ C S + (A S + A Sᶜ) := by gcongr
      _ = C S + 1 := by rw [measure_add_measure_compl hS, measure_univ]
  have h4 : (1 - t) ^ T ≤ 1 := pow_le_one' tsub_le_self T
  have h5 : A S + (1 - t) ^ T ≤ B S + 1 :=
    (add_le_add le_rfl hm).trans (h3.trans (add_le_add (h2 S) le_rfl))
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top h4)).1 (h5.trans ?_)
  rw [add_assoc, tsub_add_cancel_of_le h4]

/-- One sampled step at `ε = 0`: the distance is at most `q` times the distance without sampling. -/
private lemma tv_mix_le {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure Q]
    {q : ℝ≥0∞} (hq : q ≤ 1) : hockeyStick 0 (mix q Q P) Q ≤ q * hockeyStick 0 P Q := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  have h := apply_le_hockeyStick 0 P Q hS
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h ⊢
  rw [mix_apply]
  calc (1 - q) * Q S + q * P S ≤ (1 - q) * Q S + q * (Q S + hockeyStick 0 P Q) := by gcongr
    _ = (1 - q + q) * Q S + q * hockeyStick 0 P Q := by ring
    _ = _ := by rw [tsub_add_cancel_of_le hq, one_mul]

/-- The strict Bernoulli inequality for `T ≥ 2`. -/
private lemma one_sub_pow_lt {T : ℕ} (hT : 2 ≤ T) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    1 - (1 - t) ^ T < T * t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hT
  have h2 := one_add_mul_le_pow (a := -t) (by linarith) n
  rw [← sub_eq_add_neg] at h2
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 : (1 - t) ^ (2 + n) = (1 - t) ^ 2 * (1 - t) ^ n := pow_add _ _ _
  have h5 : (1 - t) ^ 2 * (1 + n * -t) ≤ (1 - t) ^ 2 * (1 - t) ^ n :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  push_cast
  rw [h4]
  have h6 : 0 < t ^ 2 := by positivity
  have h7 : 0 ≤ n * t ^ 2 * (1 - t) := by
    have := sub_nonneg.2 h1
    positivity
  have h8 : 0 ≤ n * t ^ 2 := by positivity
  nlinarith

/-- The two directions of one step without sampling have the same GDP curve. -/
private lemma hockeyStick_gaussian_pair {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) :
    hockeyStick ε (gaussianReal 1 (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) = deltaGauss ε (1 / σ) ∧
      hockeyStick ε (gaussianReal 0 (σ ^ 2)) (gaussianReal 1 (σ ^ 2)) = deltaGauss ε (1 / σ) := by
  have hσ0 : (0 : ℝ) < σ := by positivity
  have h0 : hockeyStick ε (gaussianReal (-(1 / σ)) 1) (gaussianReal 0 1) = deltaGauss ε (1 / σ) :=
    eq_of_forall_ge_iff fun δ => hockeyStick_le_iff.trans (deltaGauss_exact (by positivity) ε δ)
  -- the affine maps `x ↦ b + a x`
  have key : ∀ {a : ℝ} (ha : a ≠ 0) (b : ℝ), a ^ 2 = (σ : ℝ) ^ 2 →
      hockeyStick ε (gaussianReal (b + a * (-(1 / σ))) (σ ^ 2)) (gaussianReal b (σ ^ 2))
        = deltaGauss ε (1 / σ) := by
    intro a ha b hab
    have hmap : ∀ m : ℝ, ((gaussianReal m 1).map (MeasurableEquiv.mulLeft₀ a ha)).map
        (MeasurableEquiv.addLeft b) = gaussianReal (b + a * m) (σ ^ 2) := by
      intro m
      change ((gaussianReal m 1).map (fun x => a * x)).map (fun x => b + x) = _
      rw [gaussianReal_map_const_mul, gaussianReal_map_const_add, add_comm]
      congr 1
      ext
      simp [hab]
    have h1 := hmap 0
    rw [mul_zero, add_zero] at h1
    rw [← hmap, ← h1, hockeyStick_map_equiv, hockeyStick_map_equiv, h0]
  constructor
  · have h := key (a := -σ) (neg_ne_zero.2 hσ0.ne') 0 (by ring)
    rwa [show (0 : ℝ) + -σ * -(1 / σ) = 1 by field_simp; ring] at h
  · have h := key (a := σ) hσ0.ne' 1 rfl
    rwa [show (1 : ℝ) + σ * -(1 / σ) = 0 by field_simp; ring] at h

/-- At `ε = 0`: for `T ≥ 2`, `σ > 0` and a rate `0 < q ≤ 1 / T`, the total variation distance after `T` steps is strictly smaller
than the distance of one step without sampling. -/
theorem poissonProductCurve_zero_lt {T : ℕ} (hT : 2 ≤ T) {q : ℝ≥0∞} (hq0 : 0 < q) (hq : q ≤ (T : ℝ≥0∞)⁻¹)
    {σ : ℝ≥0} (hσ : σ ≠ 0) : poissonProductCurve T q σ 0 < deltaGauss 0 (1 / σ) := by
  have hT1 : (1 : ℝ≥0∞) ≤ T := by exact_mod_cast (one_le_two.trans hT)
  have hq1 : q ≤ 1 := hq.trans (ENNReal.inv_le_one.2 hT1)
  have hσ0 : (0 : ℝ) < 1 / σ := by positivity
  have hprob : IsProbabilityMeasure (pairP q 1 σ) := mix_isProbabilityMeasure q hq1 _ _
  -- `d` is the distance of one step without sampling, `t = q d`
  set d := deltaGauss 0 (1 / σ) with hd
  have hd0 : 0 < d := (zero_le).trans_lt (deltaGauss_strictMono 0 (half_pos hσ0) (half_lt_self hσ0))
  have hd1 : d ≤ 1 := by
    rw [hd, ← (hockeyStick_gaussian_pair hσ 0).1]
    exact hockeyStick_le_one 0
  have hstep : hockeyStick 0 (pairP q 1 σ) (gaussianReal 0 (σ ^ 2)) ≤ q * d := by
    rw [hd, ← (hockeyStick_gaussian_pair hσ 0).1]
    exact tv_mix_le _ _ hq1
  have ht1 : q * d ≤ 1 := mul_le_one' hq1 hd1
  have htop : q * d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ht1
  have ht0 : 0 < (q * d).toReal := ENNReal.toReal_pos (mul_ne_zero hq0.ne' hd0.ne') htop
  have ht1' : (q * d).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ht1)
  calc poissonProductCurve T q σ 0 ≤ 1 - (1 - q * d) ^ T := tv_pi_le T _ _ hstep
    _ = ENNReal.ofReal (1 - (1 - (q * d).toReal) ^ T) := by
        rw [ENNReal.ofReal_sub _ (by have := sub_nonneg.2 ht1'; positivity),
          ENNReal.ofReal_pow (sub_nonneg.2 ht1'), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal htop, ENNReal.ofReal_one]
    _ < ENNReal.ofReal (T * (q * d).toReal) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (one_sub_pow_lt hT ht0 ht1')
    _ = T * q * d := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal htop, mul_assoc]
    _ ≤ 1 * d := by
        gcongr
        calc (T : ℝ≥0∞) * q ≤ T * (T : ℝ≥0∞)⁻¹ := by gcongr
          _ ≤ 1 := ENNReal.mul_inv_le_one _
    _ = d := one_mul d

/-- The curve `δ_D` for deterministic batches: the larger one of the two directions. -/
noncomputable def deterministicCurve (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  max (hockeyStick ε (gaussianReal 1 (σ ^ 2)) (gaussianReal 0 (σ ^ 2)))
    (hockeyStick ε (gaussianReal 0 (σ ^ 2)) (gaussianReal 1 (σ ^ 2)))

/-- The curve `δ_P` for Poisson sampling with the rate `1 / T`: the larger one of the two directions. -/
noncomputable def poissonBatchCurve (T : ℕ) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  max (hockeyStick ε (Measure.pi fun _ : Fin T => pairP (T : ℝ≥0∞)⁻¹ 1 σ)
      (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)))
    (hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
      (Measure.pi fun _ : Fin T => pairP (T : ℝ≥0∞)⁻¹ 1 σ))

/-- **Conjecture 4.3 of Chua et al. (ICML 2024).** For each `σ > 0` and each `T ≥ 2` there is a common threshold `ε₀ > 0`:
deterministic batches have the strictly larger curve on `[0, ε₀)`, and Poisson sampling has the strictly larger curve on
`(ε₀, ∞)`. Only one number `ε₀` can satisfy these inequalities. -/
theorem chua_conjecture {T : ℕ} (hT : 2 ≤ T) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε, 0 ≤ ε → ε < ε₀ → poissonBatchCurve T σ ε < deterministicCurve σ ε) ∧
      ∀ ε, ε₀ < ε → deterministicCurve σ ε < poissonBatchCurve T σ ε := by
  have hT1 : (1 : ℝ≥0∞) < T := by exact_mod_cast hT
  have hq0 : 0 < (T : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top T)
  have hq1 : (T : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 hT1
  have hσ0 : (0 : ℝ) < σ := by positivity
  have hμT : 1 / (σ : ℝ) < √T / σ := by
    gcongr
    exact Real.lt_sqrt_of_sq_lt (by rw [one_pow]; exact_mod_cast hT)
  have hD : ∀ ε, deterministicCurve σ ε = deltaGauss ε (1 / σ) := fun ε => by
    rw [deterministicCurve, (hockeyStick_gaussian_pair hσ ε).1, (hockeyStick_gaussian_pair hσ ε).2,
      max_self]
  -- for `ε ≥ 0` the remove direction is the larger one
  have hP : ∀ ε, 0 ≤ ε → poissonBatchCurve T σ ε = poissonProductCurve T (T : ℝ≥0∞)⁻¹ σ ε :=
    fun ε hε => max_eq_left (conjecture_twelve T hq1.le hσ hε)
  obtain ⟨ε₀, ⟨h0, hl, hr⟩, -⟩ := exists_unique_crossing hq0 hq1 hσ (one_div_pos.2 hσ0) hμT
  have hz := poissonProductCurve_zero_lt hT hq0 le_rfl hσ
  have hpos : 0 < ε₀ := by
    by_contra! hcon
    rcases hcon.eq_or_lt with rfl | hneg
    · exact hz.ne h0
    · exact (hr 0 hneg).not_gt hz
  refine ⟨ε₀, hpos, fun ε hε hlt => ?_, fun ε hlt => ?_⟩
  · rw [hD, hP ε hε]; exact hl ε hlt
  · rw [hD, hP ε (hpos.trans hlt).le]; exact hr ε hlt

end DPLean
