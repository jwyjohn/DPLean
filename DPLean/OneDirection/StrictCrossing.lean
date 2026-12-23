import DPLean.OneDirection.ImpliedParameter

/-!
# A privacy curve is equal to a GDP curve, or it crosses this curve at most once, and strictly

Let `N` be Gaussian noise with finitely many independent coordinates and positive standard deviations. Let `M` be the law of an
independent random shift plus this noise. Let `μ > 0`. All curves have the direction `M` against `N`.

Examples are DP-SGD with Poisson sampling, random allocation and patient-level sampling. Correlated noise needs a change of the
coordinates or a separate reduction to this experiment. If such a pair only gives an upper bound for an adaptive mechanism, the
results are about the pair. They do not say that the curve of the mechanism has a crossing.

* `curve_eq_gdp_of_two_points`: if the curve of `(M, N)` is equal to the `μ`-GDP curve at two points, the two curves are equal
  at all points.
* `strict_single_crossing`: if the two curves meet at `ε₀` and are not equal, then the curve of `(M, N)` is strictly
  smaller for all `ε < ε₀` and strictly larger for all `ε > ε₀`.
* `impliedGDP_strictMono_or_const`: the implied GDP parameter is a positive constant, or it is strictly increasing on the set
  where it is positive.

The proof uses the equality case of the comparison with Ehrhard's inequality: the function `k ↦ Φ⁻¹ (N (log dM/dN ≤ k))`
is concave. The proof uses this concavity in the form of an inequality for sublevel sets (`ehrhard_lr`), so the probabilities
`0` and `1` are permitted. If the function is equal to an affine function on an interval, it is below this affine function at
all points. So one of the two likelihood ratios is stochastically larger, but both have the mean `1`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

variable {ι : Type*} [Fintype ι]

/-- The distribution function of a random variable is continuous from the right. -/
lemma le_cdf_of_forall_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {a k : ℝ} (h : ∀ k' > k, a ≤ P.real {x | X x ≤ k'}) :
    a ≤ P.real {x | X x ≤ k} := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hF : ∀ t, cdf (P.map X) t = P.real {x | X x ≤ t} := fun t => by
    rw [cdf_eq_real, map_measureReal_apply hX measurableSet_Iic]; rfl
  have hlim : Tendsto (cdf (P.map X)) (𝓝[>] k) (𝓝 (cdf (P.map X) k)) :=
    ((cdf (P.map X)).right_continuous k).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [← hF]
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hF]
  exact h t ht

/-- The smoothed distribution function of `ψ` at `k + η` is at least `Φ(η/δ) P(ψ ≤ k)`. -/
lemma mul_cdf_le_smoothed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : Ω → ℝ} (hψ : Measurable ψ) {δ : ℝ} (hδ : 0 < δ) (k η : ℝ) :
    Phi (η / δ) * P.real {x | ψ x ≤ k} ≤ ∫ x, Phi ((k + η + 0 - ψ x) / δ) ∂P := by
  have hA : MeasurableSet {x | ψ x ≤ k} := measurableSet_le hψ measurable_const
  have hm : Measurable fun x => (k + η + 0 - ψ x) / δ := by fun_prop
  calc Phi (η / δ) * P.real {x | ψ x ≤ k}
      = ∫ x, {x | ψ x ≤ k}.indicator (fun _ => Phi (η / δ)) x ∂P := by
        rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
    _ ≤ _ := by
        refine integral_mono ((integrable_const _).indicator hA) (integrable_Phi hm) fun x => ?_
        by_cases hx : ψ x ≤ k
        · simp only [indicator_of_mem (show x ∈ {x | ψ x ≤ k} from hx)]
          refine Phi_strictMono.monotone ?_
          gcongr
          linarith
        · simp only [indicator_of_notMem (show x ∉ {x | ψ x ≤ k} from hx)]
          exact (Phi_pos _).le

/-- The smoothed distribution function of `ψ` at `k` is at most `P(ψ ≤ k + η) + Φ(-η/δ)`. -/
lemma smoothed_le_cdf_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : Ω → ℝ} (hψ : Measurable ψ) {δ : ℝ} (hδ : 0 < δ) (k η : ℝ) :
    ∫ x, Phi ((k + 0 - ψ x) / δ) ∂P ≤ P.real {x | ψ x ≤ k + η} + Phi (-(η / δ)) := by
  have hA : MeasurableSet {x | ψ x ≤ k + η} := measurableSet_le hψ measurable_const
  have hm : Measurable fun x => (k + 0 - ψ x) / δ := by fun_prop
  have hi : Integrable ({x | ψ x ≤ k + η}.indicator fun _ => (1 : ℝ)) P :=
    (integrable_const _).indicator hA
  calc _ ≤ ∫ x, ({x | ψ x ≤ k + η}.indicator (fun _ => (1 : ℝ)) x + Phi (-(η / δ))) ∂P := by
        refine integral_mono (integrable_Phi hm) (hi.add (integrable_const _)) fun x => ?_
        by_cases hx : ψ x ≤ k + η
        · simp only [indicator_of_mem (show x ∈ {x | ψ x ≤ k + η} from hx)]
          linarith [Phi_lt_one ((k + 0 - ψ x) / δ), Phi_pos (-(η / δ))]
        · simp only [indicator_of_notMem (show x ∉ {x | ψ x ≤ k + η} from hx), zero_add]
          refine Phi_strictMono.monotone ?_
          rw [← neg_div]
          gcongr
          linarith [not_le.1 hx]
    _ = _ := by
        rw [integral_add hi (integrable_const _), integral_indicator_const _ hA]
        simp

/-- **Ehrhard's inequality for the sublevel sets of a convex Lipschitz function**, without smoothing. -/
theorem ehrhard_sublevel {ψ : (ι → ℝ) → ℝ} {Λ : ℝ≥0} (hconv : ConvexOn ℝ univ ψ) (hlip : LipschitzWith Λ ψ)
    {k₀ k₁ a₀ a₁ s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (h0 : Phi a₀ ≤ (stdPi ι).real {x | ψ x ≤ k₀})
    (h1 : Phi a₁ ≤ (stdPi ι).real {x | ψ x ≤ k₁}) :
    Phi ((1 - s) * a₀ + s * a₁) ≤ (stdPi ι).real {x | ψ x ≤ (1 - s) * k₀ + s * k₁} := by
  have hψ : Measurable ψ := hlip.continuous.measurable
  refine le_cdf_of_forall_gt hψ fun k' hk' => ?_
  -- the level `k'` is `(1 - s) k₀ + s k₁ + 2 η`
  obtain ⟨η, hη, rfl⟩ : ∃ η > 0, k' = (1 - s) * k₀ + s * k₁ + η + η :=
    ⟨(k' - ((1 - s) * k₀ + s * k₁)) / 2, by linarith, by ring⟩
  -- the inequality for each smoothing parameter `δ > 0`
  have key : ∀ δ : ℝ, 0 < δ →
      Phi ((1 - s) * probit (Phi (η / δ) * Phi a₀) + s * probit (Phi (η / δ) * Phi a₁))
        ≤ (stdPi ι).real {x | ψ x ≤ (1 - s) * k₀ + s * k₁ + η + η} + Phi (-(η / δ)) := by
    intro δ hδ
    have hm : ∀ k : ℝ, Measurable fun x => (k + 0 - ψ x) / δ := fun k => by fun_prop
    have hlow : ∀ a k : ℝ, Phi a ≤ (stdPi ι).real {x | ψ x ≤ k} →
        probit (Phi (η / δ) * Phi a)
          ≤ probitMean (stdPi ι) (fun x => (k + η + 0 - ψ x) / δ) := by
      intro a k h
      refine probit_le_probit (mul_pos (Phi_pos _) (Phi_pos _)) ?_ (integral_Phi_lt_one (hm _))
      exact (mul_le_mul_of_nonneg_left h (Phi_pos _).le).trans (mul_cdf_le_smoothed hψ hδ k η)
    have hc := (concaveOn_probitMean_gap hconv hlip hδ 0).2 (mem_univ (k₀ + η)) (mem_univ (k₁ + η))
      (sub_nonneg.2 hs1.le) hs0.le (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (1 - s) * (k₀ + η) + s * (k₁ + η) = (1 - s) * k₀ + s * k₁ + η by ring] at hc
    calc _ ≤ Phi (probitMean (stdPi ι) fun x => ((1 - s) * k₀ + s * k₁ + η + 0 - ψ x) / δ) := by
          refine Phi_strictMono.monotone (le_trans ?_ hc)
          exact add_le_add (mul_le_mul_of_nonneg_left (hlow a₀ k₀ h0) (sub_nonneg.2 hs1.le))
            (mul_le_mul_of_nonneg_left (hlow a₁ k₁ h1) hs0.le)
      _ = _ := Phi_probitMean (hm _)
      _ ≤ _ := smoothed_le_cdf_add hψ hδ _ η
  -- let `δ → 0`
  have hdiv : Tendsto (fun δ : ℝ => η / δ) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hη
  have hP1 : Tendsto (fun δ : ℝ => Phi (η / δ)) (𝓝[>] 0) (𝓝 1) := tendsto_Phi_atTop.comp hdiv
  have hP0 : Tendsto (fun δ : ℝ => Phi (-(η / δ))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_Phi_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  have hprobit : ∀ a : ℝ, Tendsto (fun δ : ℝ => probit (Phi (η / δ) * Phi a)) (𝓝[>] 0) (𝓝 a) := by
    intro a
    have h2 := hP1.mul_const (Phi a)
    rw [one_mul] at h2
    have h3 := (hasDerivAt_probit (Phi_pos a) (Phi_lt_one a)).continuousAt.tendsto.comp h2
    rwa [probit_Phi] at h3
  have hL := (continuous_Phi.tendsto _).comp
    (((hprobit a₀).const_mul (1 - s)).add ((hprobit a₁).const_mul s))
  have hR := hP0.const_add ((stdPi ι).real {x | ψ x ≤ (1 - s) * k₀ + s * k₁ + η + η})
  rw [add_zero] at hR
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ

/-- The exponent has an upper bound that does not depend on the shift. -/
lemma expo_le_half_sq (v x : ι → ℝ) : expo v x ≤ ∑ i, x i ^ 2 / 2 :=
  Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i - x i)]

/-- The likelihood ratio of a shift is integrable in the shift, for each finite law. -/
lemma integrable_exp_expo' (π : Measure (ι → ℝ)) [IsFiniteMeasure π] (x : ι → ℝ) :
    Integrable (fun v => Real.exp (expo v x)) π := by
  refine Integrable.of_bound (measurable_exp_expo x).aestronglyMeasurable
    (Real.exp (∑ i, x i ^ 2 / 2)) (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (expo_le_half_sq v x)

lemma measurable_lr (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] : Measurable (lr π) := by
  have h : StronglyMeasurable fun p : (ι → ℝ) × (ι → ℝ) => Real.exp (expo p.1 p.2) :=
    (Real.measurable_exp.comp measurable_expo).stronglyMeasurable
  exact h.integral_prod_left'.measurable

/-- The likelihood ratio is positive for each law of the shift. -/
theorem lr_pos' (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (x : ι → ℝ) : 0 < lr π x := by
  exact integral_exp_pos (integrable_exp_expo' π x)

theorem shiftMix_one_eq' (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] :
    shiftMix π (fun _ => 1) = (stdPi ι).withDensity fun x => ENNReal.ofReal (lr π x) := by
  ext S hS
  rw [shiftMix_apply _ _ hS, withDensity_apply _ hS]
  simp only [one_pow]
  simp_rw [pi_gaussian_eq_withDensity, withDensity_apply _ hS]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    rw [lr, ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_expo' π x) (ae_of_all _ fun v => (Real.exp_pos _).le)]
  · exact (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp measurable_expo)).aemeasurable

/-- The likelihood ratio has the total mass `1`. -/
lemma lintegral_lr_stdPi (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] :
    ∫⁻ x, ENNReal.ofReal (lr π x) ∂(stdPi ι) = 1 := by
  have h := (isProbabilityMeasure_shiftMix π fun _ => 1).measure_univ
  rwa [shiftMix_one_eq', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

lemma integrable_lr_stdPi (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] :
    Integrable (lr π) (stdPi ι) := by
  refine ⟨(measurable_lr π).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (lr_pos' π x).le), lintegral_lr_stdPi]
  exact ENNReal.one_lt_top

lemma integral_lr_stdPi (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] :
    ∫ x, lr π x ∂(stdPi ι) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (lr_pos' π x).le)
    (measurable_lr π).aestronglyMeasurable, lintegral_lr_stdPi, ENNReal.toReal_one]

/-- The likelihood ratio of the conditioned shift is a multiple of the truncated integral. -/
lemma mul_lr_cond (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] {B : Set (ι → ℝ)}
    (hB0 : π B ≠ 0) (x : ι → ℝ) :
    π.real B * lr (π[|B]) x = ∫ v in B, Real.exp (expo v x) ∂π := by
  have h : π.real B ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 hB0
  rw [lr, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, mul_inv_cancel_left₀ h]

/-- The sublevel form of Ehrhard's inequality for the log-likelihood ratio of each random shift. The shift can be
unbounded. -/
theorem ehrhard_lr (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    {k₀ k₁ a₀ a₁ s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (h0 : Phi a₀ ≤ (stdPi ι).real {x | Real.log (lr π x) ≤ k₀})
    (h1 : Phi a₁ ≤ (stdPi ι).real {x | Real.log (lr π x) ≤ k₁}) :
    Phi ((1 - s) * a₀ + s * a₁) ≤ (stdPi ι).real {x | Real.log (lr π x) ≤ (1 - s) * k₀ + s * k₁} := by
  -- the boxes `B n` and the truncated likelihood ratios `X n`
  set B : ℕ → Set (ι → ℝ) := fun n => {v | ∀ i, |v i| ≤ n} with hBdef
  have hBm : ∀ n, MeasurableSet (B n) := fun n => by
    simp only [hBdef, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hmono : Monotone B := fun m n hmn v hv i => (hv i).trans (by exact_mod_cast hmn)
  have hU : ⋃ n, B n = univ := by
    refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, |v i|)
    exact ⟨n, fun i => (Finset.single_le_sum (f := fun i => |v i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans hn⟩
  have hB1 : Tendsto (fun n => π (B n)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := π) hmono
    rwa [hU, measure_univ] at h
  set X : ℕ → (ι → ℝ) → ℝ := fun n x => ∫ v in B n, Real.exp (expo v x) ∂π with hXdef
  have hXlim : ∀ x, Tendsto (fun n => X n x) atTop (𝓝 (lr π x)) := fun x => by
    have h := tendsto_setIntegral_of_monotone (μ := π) hBm hmono
      (f := fun v => Real.exp (expo v x)) (integrable_exp_expo' π x).integrableOn
    rwa [hU, setIntegral_univ] at h
  have hXmono : ∀ x, Monotone fun n => X n x := fun x m n hmn =>
    setIntegral_mono_set (integrable_exp_expo' π x).integrableOn
      (ae_of_all _ fun v => (Real.exp_pos _).le) (hmono hmn).eventuallyLE
  have hXle : ∀ n x, X n x ≤ lr π x := fun n x => (hXmono x).ge_of_tendsto (hXlim x) n
  have hXm : ∀ n, Measurable (X n) := fun n => by
    have h : StronglyMeasurable fun p : (ι → ℝ) × (ι → ℝ) => Real.exp (expo p.1 p.2) :=
      (Real.measurable_exp.comp measurable_expo).stronglyMeasurable
    exact (h.integral_prod_left' (μ := π.restrict (B n))).measurable
  set K := (1 - s) * k₀ + s * k₁ with hK
  -- the inequality for the truncated ratios
  have key : ∀ᶠ n in atTop,
      Phi ((1 - s) * a₀ + s * a₁) ≤ (stdPi ι).real {x | X n x ≤ Real.exp K} := by
    filter_upwards [hB1.eventually_ne one_ne_zero] with n hn
    have := cond_isProbabilityMeasure (μ := π) hn
    have hae : ∀ᵐ v ∂(π[|B n]), ∀ i, |v i| ≤ (n : ℝ) := ae_cond_mem (hBm n)
    have hp : 0 < π.real (B n) :=
      lt_of_le_of_ne measureReal_nonneg
        ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hn).symm
    -- the sublevel sets of `X n`, written with the conditioned law
    have hset : ∀ k x, X n x ≤ Real.exp k ↔
        Real.log (lr (π[|B n]) x) ≤ k - Real.log (π.real (B n)) := by
      intro k x
      have h2 : X n x = π.real (B n) * lr (π[|B n]) x := (mul_lr_cond π hn x).symm
      have h3 := lr_pos' (π[|B n]) x
      rw [h2, ← Real.log_le_iff_le_exp (mul_pos hp h3), Real.log_mul hp.ne' h3.ne']
      constructor <;> intro h <;> linarith
    have hstep : ∀ a k : ℝ, Phi a ≤ (stdPi ι).real {x | Real.log (lr π x) ≤ k} →
        Phi a ≤ (stdPi ι).real
          {x | Real.log (lr (π[|B n]) x) ≤ k - Real.log (π.real (B n))} := by
      intro a k h
      refine h.trans (measureReal_mono fun x hx => ?_)
      exact (hset k x).1 ((hXle n x).trans ((Real.log_le_iff_le_exp (lr_pos' π x)).1 hx))
    have h2 := ehrhard_sublevel (convexOn_log_lr hae) (lipschitz_log_lr hae) hs0 hs1
      (hstep a₀ k₀ h0) (hstep a₁ k₁ h1)
    refine h2.trans (le_of_eq ?_)
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    rw [hset K x, hK]
    ring_nf
  -- the sublevel sets of `X n` decrease to the sublevel set of `lr π`
  have hlim : Tendsto (fun n => (stdPi ι).real {x | X n x ≤ Real.exp K}) atTop
      (𝓝 ((stdPi ι).real {x | Real.log (lr π x) ≤ K})) := by
    have hI : ⋂ n, {x | X n x ≤ Real.exp K} = {x | Real.log (lr π x) ≤ K} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
      rw [Real.log_le_iff_le_exp (lr_pos' π x)]
      exact ⟨fun h => le_of_tendsto' (hXlim x) h, fun h n => (hXle n x).trans h⟩
    have h := tendsto_measure_iInter_atTop (μ := stdPi ι) (s := fun n => {x | X n x ≤ Real.exp K})
      (fun n => (measurableSet_le (hXm n) measurable_const).nullMeasurableSet)
      (fun m n hmn x hx => (hXmono x hmn).trans hx) ⟨0, measure_ne_top _ _⟩
    rw [hI] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  exact ge_of_tendsto hlim key

/-- The curve of the pair is the call price of the likelihood ratio. -/
theorem hockeyStick_one_eq (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (ε : ℝ) :
    hockeyStick ε (shiftMix π fun _ => 1) (stdPi ι)
      = ENNReal.ofReal (∫ x, max (lr π x - Real.exp ε) 0 ∂(stdPi ι)) := by
  have he : ∀ x, Real.exp (Real.log (lr π x)) = lr π x := fun x => Real.exp_log (lr_pos' π x)
  have hint : Integrable (fun x => Real.exp (Real.log (lr π x))) (stdPi ι) := by
    simpa only [he] using integrable_lr_stdPi π
  have h1 := hockeyStick_withDensity_le hint ε
  have h2 := le_hockeyStick_remove (Real.measurable_log.comp (measurable_lr π)) hint ε
  simp only [Function.comp_apply, he] at h1 h2
  rw [shiftMix_one_eq']
  exact le_antisymm h1 h2

section CallPrice

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}

/-- The complement of a sublevel set. -/
lemma measureReal_gt_eq (hX : Measurable X) (c : ℝ) :
    P.real {x | c < X x} = 1 - P.real {x | X x ≤ c} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_le hX measurable_const)]
  congr 1
  ext x
  simp

/-- The fall of the call price from the strike `c` to the strike `c'` is between two bounds: `c' - c` times the upper tail at
`c'`, and `c' - c` times the upper tail at `c`. -/
lemma call_slope (hX : Measurable X) (hint : Integrable X P) {c c' : ℝ} (hc : c ≤ c') :
    (c' - c) * P.real {x | c' < X x} ≤ ∫ x, max (X x - c) 0 ∂P - ∫ x, max (X x - c') 0 ∂P ∧
      ∫ x, max (X x - c) 0 ∂P - ∫ x, max (X x - c') 0 ∂P ≤ (c' - c) * P.real {x | c < X x} := by
  have hi : ∀ c, Integrable (fun x => max (X x - c) 0) P := fun c =>
    (hint.sub (integrable_const c)).pos_part
  have hS : ∀ c, MeasurableSet {x | c < X x} := fun c => measurableSet_lt measurable_const hX
  have hind : ∀ b, (c' - c) * P.real {x | b < X x}
      = ∫ x, {x | b < X x}.indicator (fun _ => c' - c) x ∂P := fun b => by
    rw [integral_indicator_const _ (hS b), smul_eq_mul, mul_comm]
  rw [← integral_sub (hi c) (hi c'), hind, hind]
  constructor
  · refine integral_mono ((integrable_const _).indicator (hS c')) ((hi c).sub (hi c')) fun x => ?_
    by_cases hx : c' < X x
    · simp only [indicator_of_mem (show x ∈ {x | c' < X x} from hx)]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · simp only [indicator_of_notMem (show x ∉ {x | c' < X x} from hx)]
      exact sub_nonneg.2 (max_le_max (by linarith) le_rfl)
  · refine integral_mono ((hi c).sub (hi c')) ((integrable_const _).indicator (hS c)) fun x => ?_
    by_cases hx : c < X x
    · simp only [indicator_of_mem (show x ∈ {x | c < X x} from hx)]
      rw [max_eq_left (by linarith : 0 ≤ X x - c)]
      linarith [le_max_left (X x - c') 0]
    · simp only [indicator_of_notMem (show x ∉ {x | c < X x} from hx)]
      rw [max_eq_right (by linarith [not_lt.1 hx]), max_eq_right (by linarith [not_lt.1 hx])]
      simp

/-- Equal call prices at two strikes compare the two distribution functions. -/
lemma cdf_le_of_call_eq (hX : Measurable X) (hintX : Integrable X P) (hY : Measurable Y)
    (hintY : Integrable Y Q) {c c' : ℝ} (hc : c < c')
    (h : ∫ x, max (X x - c) 0 ∂P = ∫ y, max (Y y - c) 0 ∂Q)
    (h' : ∫ x, max (X x - c') 0 ∂P = ∫ y, max (Y y - c') 0 ∂Q) :
    P.real {x | X x ≤ c} ≤ Q.real {y | Y y ≤ c'} := by
  have h1 := (call_slope hX hintX hc.le).2
  have h2 := (call_slope hY hintY hc.le).1
  rw [h, h'] at h1
  have h3 := le_of_mul_le_mul_left (h2.trans h1) (sub_pos.2 hc)
  rw [measureReal_gt_eq hX, measureReal_gt_eq hY] at h3
  linarith

/-- The layer-cake comparison: larger upper tails give a larger mean. -/
lemma integral_le_of_tail_le {f : Ω → ℝ} {g : Ω' → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hf : Integrable f P) (hg : Integrable g Q)
    (h : ∀ t > 0, Q.real {y | t < g y} ≤ P.real {x | t < f x}) :
    ∫ y, g y ∂Q ≤ ∫ x, f x ∂P := by
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf0),
    ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0),
    ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0),
    lintegral_eq_lintegral_meas_lt P (ae_of_all _ hf0) hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt Q (ae_of_all _ hg0) hg.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h t ht)

/-- If `X` is stochastically larger than `Y` and the means are equal, all call prices are equal. -/
lemma call_eq_of_tail_le (hXpos : ∀ x, 0 ≤ X x) (hintX : Integrable X P) (hYpos : ∀ y, 0 ≤ Y y)
    (hintY : Integrable Y Q) (hmean : ∫ x, X x ∂P = ∫ y, Y y ∂Q)
    (h : ∀ t > 0, Q.real {y | t < Y y} ≤ P.real {x | t < X x}) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, max (X x - c) 0 ∂P = ∫ y, max (Y y - c) 0 ∂Q := by
  have hcX : Integrable (fun x => max (X x - c) 0) P :=
    (hintX.sub (integrable_const c)).pos_part
  have hcY : Integrable (fun y => max (Y y - c) 0) Q :=
    (hintY.sub (integrable_const c)).pos_part
  have hmX : Integrable (fun x => min (X x) c) P := hintX.inf (integrable_const c)
  have hmY : Integrable (fun y => min (Y y) c) Q := hintY.inf (integrable_const c)
  -- the call part
  have h1 : ∫ y, max (Y y - c) 0 ∂Q ≤ ∫ x, max (X x - c) 0 ∂P := by
    refine integral_le_of_tail_le (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hcX hcY
      fun t ht => ?_
    have e : ∀ z : ℝ, t < max (z - c) 0 ↔ t + c < z := fun z => by
      rw [lt_max_iff, or_iff_left (not_lt.2 ht.le), lt_sub_iff_add_lt]
    simp only [e]
    exact h (t + c) (by linarith)
  -- the rest `min X c`
  have h2 : ∫ y, min (Y y) c ∂Q ≤ ∫ x, min (X x) c ∂P := by
    refine integral_le_of_tail_le (fun x => le_min (hXpos x) hc) (fun y => le_min (hYpos y) hc)
      hmX hmY fun t ht => ?_
    simp only [lt_min_iff]
    by_cases htc : t < c
    · simpa only [htc, and_true] using h t ht
    · simp [htc]
  have e : ∀ z : ℝ, max (z - c) 0 + min z c = z := fun z => by
    rcases le_total z c with hz | hz
    · rw [max_eq_right (by linarith), min_eq_left hz, zero_add]
    · rw [max_eq_left (by linarith), min_eq_right hz, sub_add_cancel]
  have e1 : ∫ x, max (X x - c) 0 ∂P + ∫ x, min (X x) c ∂P = ∫ x, X x ∂P := by
    rw [← integral_add hcX hmX]; simp only [e]
  have e2 : ∫ y, max (Y y - c) 0 ∂Q + ∫ y, min (Y y) c ∂Q = ∫ y, Y y ∂Q := by
    rw [← integral_add hcY hmY]; simp only [e]
  linarith

end CallPrice

lemma measurable_gstep (μ : ℝ) : Measurable (gstep μ) := by unfold gstep; fun_prop

lemma gstep_pos (μ x : ℝ) : 0 < gstep μ x := Real.exp_pos _

/-- The distribution function of the Gaussian likelihood ratio. -/
lemma gstep_cdf {μ : ℝ} (hμ : 0 < μ) (k : ℝ) :
    (gaussianReal 0 1).real {x | gstep μ x ≤ Real.exp k} = Phi (k / μ + μ / 2) := by
  rw [Phi]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_Iic, gstep, Real.exp_le_exp]
  have e : k / μ + μ / 2 = (k + μ ^ 2 / 2) / μ := by field_simp
  rw [e, le_div_iff₀ hμ]
  constructor <;> intro h <;> linarith

/-- The upper tail of the Gaussian likelihood ratio. -/
lemma gstep_tail {μ : ℝ} (hμ : 0 < μ) (k : ℝ) :
    (gaussianReal 0 1).real {x | Real.exp k < gstep μ x} = 1 - Phi (k / μ + μ / 2) := by
  rw [measureReal_gt_eq (measurable_gstep μ), gstep_cdf hμ]

/-- Equal call prices on an interval give equal distribution functions inside the interval. -/
theorem cdf_eq_of_call_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hpos : ∀ x, 0 < X x) (hint : Integrable X P) {μ : ℝ} (hμ : 0 < μ) {ε₁ ε₂ : ℝ}
    (h : ∀ ε ∈ Icc ε₁ ε₂, ∫ x, max (X x - Real.exp ε) 0 ∂P = gaussCall μ (Real.exp ε)) {k : ℝ}
    (hk : k ∈ Ioo ε₁ ε₂) : P.real {x | Real.log (X x) ≤ k} = Phi (k / μ + μ / 2) := by
  have hset : ∀ x, Real.log (X x) ≤ k ↔ X x ≤ Real.exp k := fun x =>
    Real.log_le_iff_le_exp (hpos x)
  simp only [hset]
  have hcont : Continuous fun t : ℝ => Phi (t / μ + μ / 2) :=
    continuous_Phi.comp (by fun_prop)
  have hk' : k ∈ Icc ε₁ ε₂ := Ioo_subset_Icc_self hk
  apply le_antisymm
  · -- strikes above `k`
    refine ge_of_tendsto ((hcont.tendsto k).mono_left (nhdsWithin_le_nhds (s := Ioi k))) ?_
    filter_upwards [Ioo_mem_nhdsGT hk.2] with t ht
    rw [← gstep_cdf hμ]
    exact cdf_le_of_call_eq hX hint (measurable_gstep μ) (integrable_gstep μ)
      (Real.exp_lt_exp.2 ht.1) (h k hk') (h t ⟨hk.1.le.trans ht.1.le, ht.2.le⟩)
  · -- strikes below `k`
    refine le_of_tendsto ((hcont.tendsto k).mono_left (nhdsWithin_le_nhds (s := Iio k))) ?_
    filter_upwards [Ioo_mem_nhdsLT hk.1] with t ht
    rw [← gstep_cdf hμ]
    exact cdf_le_of_call_eq (measurable_gstep μ) (integrable_gstep μ) hX hint
      (Real.exp_lt_exp.2 ht.2) (h t ⟨ht.1.le, ht.2.le.trans hk.2.le⟩).symm (h k hk').symm

/-- If the log-likelihood ratio is stochastically larger than the Gaussian one and both ratios have the mean `1`, then
all call prices are equal. -/
theorem call_eq_of_cdf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hpos : ∀ x, 0 < X x) (hint : Integrable X P) (hmean : ∫ x, X x ∂P = 1) {μ : ℝ}
    (hμ : 0 < μ) (h : ∀ k, P.real {x | Real.log (X x) ≤ k} ≤ Phi (k / μ + μ / 2)) (ε : ℝ) :
    ∫ x, max (X x - Real.exp ε) 0 ∂P = gaussCall μ (Real.exp ε) := by
  refine call_eq_of_tail_le (Y := gstep μ) (fun x => (hpos x).le) hint
    (fun x => (gstep_pos μ x).le) (integrable_gstep μ) (hmean.trans (integral_gstep μ).symm)
    (fun t ht => ?_) (Real.exp_pos ε).le
  have h1 := h (Real.log t)
  simp only [Real.log_le_log_iff (hpos _) ht] at h1
  have h2 := gstep_tail hμ (Real.log t)
  rw [Real.exp_log ht] at h2
  rw [h2, measureReal_gt_eq hX]
  linarith

/-- For unit noise: if the curves are equal on an interval `[ε₁, ε₂]` with `ε₁ < ε₂`, they are equal at all points. -/
lemma curve_eq_gdp_of_two_points_unit (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] {μ : ℝ}
    (hμ : 0 < μ) {ε₁ ε₂ : ℝ} (h12 : ε₁ < ε₂)
    (h : ∀ ε ∈ Icc ε₁ ε₂, hockeyStick ε (shiftMix π fun _ => 1) (stdPi ι) = deltaGauss ε μ)
    (ε : ℝ) : hockeyStick ε (shiftMix π fun _ => 1) (stdPi ι) = deltaGauss ε μ := by
  -- the distribution function of `log lr` inside the interval
  have hcall : ∀ ε ∈ Icc ε₁ ε₂,
      ∫ x, max (lr π x - Real.exp ε) 0 ∂(stdPi ι) = gaussCall μ (Real.exp ε) := by
    intro ε hε
    have h1 := h ε hε
    rw [hockeyStick_one_eq, ← ofReal_gaussCall hμ] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => le_max_right _ _)
      (gaussCall_nonneg _ _)).1 h1
  have hcdf : ∀ k ∈ Ioo ε₁ ε₂,
      (stdPi ι).real {x | Real.log (lr π x) ≤ k} = Phi (k / μ + μ / 2) := fun k hk =>
    cdf_eq_of_call_eq (measurable_lr π) (lr_pos' π) (integrable_lr_stdPi π) hμ hcall hk
  -- the upper bound for each `k`
  have hle : ∀ k, (stdPi ι).real {x | Real.log (lr π x) ≤ k} ≤ Phi (k / μ + μ / 2) := by
    intro k
    by_contra hcon
    -- a number `a > k / μ + μ / 2` with `Φ a ≤ P (log lr ≤ k)`
    have hPhi : ∀ᶠ a in 𝓝[>] (k / μ + μ / 2),
        Phi a < (stdPi ι).real {x | Real.log (lr π x) ≤ k} :=
      ((continuous_Phi.tendsto _).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (not_le.1 hcon))
    obtain ⟨a, ha1, ha2⟩ := (hPhi.and self_mem_nhdsWithin).exists
    -- an interior point `m`, and an interior point between `k` and `m`
    set m := (ε₁ + ε₂) / 2 with hm
    have hmI : m ∈ Ioo ε₁ ε₂ := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    have hlim : Tendsto (fun s : ℝ => (1 - s) * k + s * m) (𝓝[<] 1) (𝓝 m) := by
      have hc : Continuous fun s : ℝ => (1 - s) * k + s * m := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    obtain ⟨s, hs, hs0, hs1⟩ := ((hlim.eventually (Ioo_mem_nhds hmI.1 hmI.2)).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    have h2 := ehrhard_lr π hs0 hs1 ha1.le (hcdf m hmI).ge
    rw [hcdf _ hs, Phi_strictMono.le_iff_le] at h2
    have h3 : (1 - s) * (k / μ + μ / 2) < (1 - s) * a :=
      mul_lt_mul_of_pos_left ha2 (sub_pos.2 hs1)
    have h4 : ((1 - s) * k + s * m) / μ + μ / 2
        = (1 - s) * (k / μ + μ / 2) + s * (m / μ + μ / 2) := by ring
    linarith
  rw [hockeyStick_one_eq, ← ofReal_gaussCall hμ, call_eq_of_cdf_le (measurable_lr π) (lr_pos' π)
    (integrable_lr_stdPi π) (integral_lr_stdPi π) hμ hle]

/-- **Two common points give equal curves.** -/
theorem curve_eq_gdp_of_two_points (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) {ε₁ ε₂ : ℝ} (h12 : ε₁ < ε₂)
    (h1 : hockeyStick ε₁ (shiftMix π s) (noisePi s) = deltaGauss ε₁ μ)
    (h2 : hockeyStick ε₂ (shiftMix π s) (noisePi s) = deltaGauss ε₂ μ) (ε : ℝ) :
    hockeyStick ε (shiftMix π s) (noisePi s) = deltaGauss ε μ := by
  -- the curves are equal on `[ε₁, ε₂]`
  have h : ∀ ε ∈ Icc ε₁ ε₂, hockeyStick ε (shiftMix π s) (noisePi s) = deltaGauss ε μ :=
    fun ε hε => le_antisymm (one_point_certificate π s hs hμ hε.2 h2.le)
      (gdp_fit_is_optimistic π s hs hμ hε.1 h1.ge)
  -- reduce to unit noise
  have hd : Measurable fun (v : ι → ℝ) i => v i / (s i : ℝ) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := π) hd.aemeasurable).2 inferInstance
  have hunit : ∀ ε, hockeyStick ε (shiftMix π s) (noisePi s)
      = hockeyStick ε (shiftMix (π.map fun v i => v i / s i) fun _ => 1) (stdPi ι) := fun ε => by
    rw [noisePi_eq_map s hs, shiftMix_eq_map π s hs, hockeyStick_map_equiv]
  simp only [hunit] at h ⊢
  exact curve_eq_gdp_of_two_points_unit _ hμ h12 h ε

/-- **Strict single crossing.** If the curve meets the `μ`-GDP curve at `ε₀` and differs from it at some point, then it is
strictly smaller to the left of `ε₀` and strictly larger to the right of `ε₀`. -/
theorem strict_single_crossing (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {μ : ℝ} (hμ : 0 < μ) {ε₀ : ℝ}
    (h0 : hockeyStick ε₀ (shiftMix π s) (noisePi s) = deltaGauss ε₀ μ)
    (hne : ∃ ε, hockeyStick ε (shiftMix π s) (noisePi s) ≠ deltaGauss ε μ) :
    (∀ ε < ε₀, hockeyStick ε (shiftMix π s) (noisePi s) < deltaGauss ε μ) ∧
      ∀ ε > ε₀, deltaGauss ε μ < hockeyStick ε (shiftMix π s) (noisePi s) := by
  obtain ⟨ε', hne⟩ := hne
  refine ⟨fun ε hε => lt_of_le_of_ne (one_point_certificate π s hs hμ hε.le h0.le) fun heq => ?_,
    fun ε hε => lt_of_le_of_ne (gdp_fit_is_optimistic π s hs hμ (le_of_lt hε) h0.ge) fun heq => ?_⟩
  · exact hne (curve_eq_gdp_of_two_points π s hs hμ hε heq h0 ε')
  · exact hne (curve_eq_gdp_of_two_points π s hs hμ hε h0 heq.symm ε')

/-- **The implied GDP parameter is strictly increasing on the set where it is positive, or it is a positive constant.** If it is
positive at `ε₁` and has the same value at a larger point, then it has this value at all points. It can be zero on a half line.
An example is unit noise and a shift that is `0` or `1` with probability `1/2` each. -/
theorem impliedGDP_strictMono_or_const (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) :
    StrictMonoOn (impliedGDP (shiftMix π s) (noisePi s)) {ε | 0 < impliedGDP (shiftMix π s) (noisePi s) ε} ∨
      ∃ μ > 0, ∀ ε, impliedGDP (shiftMix π s) (noisePi s) ε = μ := by
  by_cases h : ∃ ε₁ ε₂, ε₁ < ε₂ ∧ 0 < impliedGDP (shiftMix π s) (noisePi s) ε₁ ∧
      impliedGDP (shiftMix π s) (noisePi s) ε₁ = impliedGDP (shiftMix π s) (noisePi s) ε₂
  · -- two equal positive values: the curve is a GDP curve
    right
    obtain ⟨ε₁, ε₂, h12, hpos, heq⟩ := h
    set μ := impliedGDP (shiftMix π s) (noisePi s) ε₁ with hμ
    have h1 := (impliedGDP_spec π s hs ε₁).2
    have h2 := (impliedGDP_spec π s hs ε₂).2
    rw [← hμ, gdpProfile_of_pos hpos] at h1
    rw [← heq, gdpProfile_of_pos hpos] at h2
    refine ⟨μ, hpos, fun ε => impliedGDP_eq_of_eq hpos.le ?_⟩
    rw [gdpProfile_of_pos hpos]
    exact curve_eq_gdp_of_two_points π s hs hpos h12 h1 h2 ε
  · left
    intro ε₁ h1 ε₂ _ h12
    exact lt_of_le_of_ne (monotone_impliedGDP π s hs h12.le) fun heq => h ⟨ε₁, ε₂, h12, h1, heq⟩

end DPLean
