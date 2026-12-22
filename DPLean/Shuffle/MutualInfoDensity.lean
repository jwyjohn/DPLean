import DPLean.Shuffle.KLDivergence

/-!
# The mutual information of a channel with bounded densities

* `mutualInfo_comp_le`: data processing for the output of the channel.
* `mutualInfo_le_of_density`: if `A d = N.withDensity (t d)` and the mean output law is
  `N.withDensity ubar`, then `I ≤ ∫ F dμ - ∫ klFun ubar dN` for each integrable function `F` with
  `∫ klFun (t d) dN ≤ F d`. No joint measurability of `t` is necessary. (The function
  `d ↦ ∫ klFun (t d) dN` itself can be nonmeasurable.)
* `le_mutualInfo_of_density`: the opposite inequality, for a jointly measurable `t`.
-/

open MeasureTheory ProbabilityTheory Set InformationTheory Filter
open scoped ENNReal

namespace DPLean

variable {X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Data processing for the output. -/
theorem mutualInfo_comp_le (μ : Measure X) [IsProbabilityMeasure μ] (A : Kernel X Ω)
    [IsMarkovKernel A] (η : Kernel Ω Ω') [IsMarkovKernel η] :
    mutualInfo μ (η ∘ₖ A) ≤ mutualInfo μ A := by
  have h1 : μ ⊗ₘ (η ∘ₖ A) = (Kernel.id ∥ₖ η) ∘ₘ (μ ⊗ₘ A) :=
    Measure.parallelComp_comp_compProd.symm
  have h2 : μ.prod ((η ∘ₖ A) ∘ₘ μ) = (Kernel.id ∥ₖ η) ∘ₘ (μ.prod (A ∘ₘ μ)) := by
    rw [← Measure.compProd_const, ← Measure.compProd_const,
      Measure.parallelComp_comp_compProd, Kernel.comp_const, Measure.comp_assoc]
  rw [mutualInfo, mutualInfo, h1, h2]
  exact klDiv_comp_right_le _ _ _

open private integral_log_sub_le_klDiv trunc le_trunc trunc_le trunc_pos measurable_trunc
  trunc_integrand_nonneg tendsto_trunc_integrand from DPLean.Shuffle.KLDivergence

/-- The averaged form of the bound for the divergence of a joint law from a product law. The proof
integrates the variational lower bound, so it needs no densities of kernels. -/
private lemma klDiv_compProd_const_le_integral {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : Kernel X Ω} [IsMarkovKernel κ] {Q : Measure Ω} [IsProbabilityMeasure Q] {G : X → ℝ}
    (hG : Integrable G μ) (hG0 : ∀ x, 0 ≤ G x) (h : ∀ x, klDiv (κ x) Q ≤ ENNReal.ofReal (G x)) :
    klDiv (μ ⊗ₘ κ) (μ.prod Q) ≤ ENNReal.ofReal (∫ x, G x ∂μ) := by
  have hac : μ ⊗ₘ κ ≪ μ.prod Q := by
    rw [← Measure.compProd_const]
    refine Measure.AbsolutelyContinuous.compProd_right (ae_of_all _ fun x => ?_)
    exact (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h x))).1
  set J := μ ⊗ₘ κ with hJ
  set B := μ.prod Q with hB
  set f : X × Ω → ℝ := fun z => (J.rnDeriv B z).toReal with hf
  have hfm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hf0 : ∀ z, 0 ≤ f z := fun z => ENNReal.toReal_nonneg
  -- the bound for each truncation level
  have key : ∀ n : ℕ, ∫⁻ z, ENNReal.ofReal
      (f z * Real.log (trunc n (f z)) - (trunc n (f z) - 1)) ∂B
        ≤ ENNReal.ofReal (∫ x, G x ∂μ) := by
    intro n
    have hum : Measurable fun z => trunc n (f z) := (measurable_trunc n).comp hfm
    have hlog : ∀ z, ‖Real.log (trunc n (f z))‖
        ≤ max |Real.log (1 / ((n : ℝ) + 1))| |Real.log (n + 1)| := fun z => by
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs (Real.log_le_log (by positivity) (le_trunc n _))
        (Real.log_le_log (trunc_pos n _) (trunc_le n _))
    have hi0 : Integrable (fun z => Real.log (trunc n (f z))) J :=
      Integrable.of_bound hum.log.aestronglyMeasurable _ (ae_of_all _ hlog)
    have hi1 : Integrable (fun z => f z * Real.log (trunc n (f z))) B :=
      Measure.integrable_toReal_rnDeriv.mul_bdd hum.log.aestronglyMeasurable (ae_of_all _ hlog)
    have hi2 : Integrable (fun z => trunc n (f z) - 1) B := by
      refine Integrable.sub (Integrable.of_bound hum.aestronglyMeasurable (n + 1)
        (ae_of_all _ fun z => ?_)) (integrable_const _)
      rw [Real.norm_of_nonneg (trunc_pos n _).le]
      exact trunc_le n _
    -- the inner integrals
    have hi3 : Integrable (fun x => ∫ y, Real.log (trunc n (f (x, y))) ∂κ x) μ := by
      simpa using Integrable.integral_compProd (κ := Kernel.const Unit μ)
        (η := Kernel.prodMkLeft Unit κ) (a := ()) hi0
    have hi4 : Integrable (fun x => ∫ y, (trunc n (f (x, y)) - 1) ∂Q) μ := hi2.integral_prod_left
    have hle : ∫ z, (f z * Real.log (trunc n (f z)) - (trunc n (f z) - 1)) ∂B
        ≤ ∫ x, G x ∂μ := by
      rw [integral_sub hi1 hi2, integral_toReal_rnDeriv_mul hac, Measure.integral_compProd hi0,
        integral_prod _ hi2, ← integral_sub hi3 hi4]
      refine integral_mono (hi3.sub hi4) hG fun x => ?_
      refine (integral_log_sub_le_klDiv ENNReal.ofReal_ne_top (h x)
        (hum.comp measurable_prodMk_left) (by positivity) (fun y => le_trunc n _)
        (fun y => trunc_le n _)).trans_eq (ENNReal.toReal_ofReal (hG0 x))
    have heq := ofReal_integral_eq_lintegral_ofReal (hi1.sub hi2)
      (ae_of_all _ fun z => trunc_integrand_nonneg n (f z))
    simp only [Pi.sub_apply] at heq
    rw [← heq]
    exact ENNReal.ofReal_le_ofReal hle
  -- Fatou
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc ∫⁻ z, ENNReal.ofReal (klFun (f z)) ∂B
      = ∫⁻ z, liminf (fun n : ℕ => ENNReal.ofReal
          (f z * Real.log (trunc n (f z)) - (trunc n (f z) - 1))) atTop ∂B := by
        refine lintegral_congr fun z => ?_
        exact ((ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_trunc_integrand (hf0 z))).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ z, ENNReal.ofReal
          (f z * Real.log (trunc n (f z)) - (trunc n (f z) - 1)) ∂B) atTop := by
        refine lintegral_liminf_le fun n => ?_
        have hum : Measurable fun z => trunc n (f z) := (measurable_trunc n).comp hfm
        fun_prop
    _ ≤ ENNReal.ofReal (∫ x, G x ∂μ) := by
        refine (liminf_le_liminf (Eventually.of_forall key)).trans ?_
        simp

/-- The pointwise compensation identity. -/
private lemma mul_klFun_div {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    u * klFun (t / u) = klFun t - klFun u - (t * Real.log u - u * Real.log u) := by
  rw [klFun_apply, klFun_apply, klFun_apply, Real.log_div ht.ne' hu.ne']
  field_simp
  ring

/-- `log u` is bounded if `u` is between two positive numbers. -/
private lemma norm_log_le {a b u : ℝ} (ha : 0 < a) (h1 : a ≤ u) (h2 : u ≤ b) :
    ‖Real.log u‖ ≤ max |Real.log a| |Real.log b| := by
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (Real.log_le_log ha h1) (Real.log_le_log (ha.trans_le h1) h2)

/-- The function `klFun t` is integrable if `t` is measurable and bounded. -/
private lemma integrable_klFun_of_bdd {M : Measure Ω} [IsFiniteMeasure M] {t : Ω → ℝ}
    (ht : Measurable t) {a b : ℝ} (hta : ∀ ω, a ≤ t ω) (htb : ∀ ω, t ω ≤ b) :
    Integrable (fun ω => klFun (t ω)) M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    continuous_klFun.continuousOn
  exact Integrable.of_bound (measurable_klFun.comp ht).aestronglyMeasurable C
    (ae_of_all _ fun ω => hC _ ⟨hta ω, htb ω⟩)

/-- The product of a bounded function and the logarithm of a bounded function. -/
private lemma integrable_mul_log {M : Measure Ω} [IsFiniteMeasure M] {t u : Ω → ℝ}
    (ht : Measurable t) (hu : Measurable u) {a b : ℝ} (ha : 0 < a) (hta : ∀ ω, a ≤ t ω)
    (htb : ∀ ω, t ω ≤ b) (hua : ∀ ω, a ≤ u ω) (hub : ∀ ω, u ω ≤ b) :
    Integrable (fun ω => t ω * Real.log (u ω)) M := by
  refine Integrable.mul_bdd (c := max |Real.log a| |Real.log b|)
    (Integrable.of_bound ht.aestronglyMeasurable b (ae_of_all _ fun ω => ?_))
    hu.log.aestronglyMeasurable (ae_of_all _ fun ω => norm_log_le ha (hua ω) (hub ω))
  rw [Real.norm_of_nonneg (ha.le.trans (hta ω))]
  exact htb ω

/-- An integral with respect to a law with a density. -/
private lemma integral_withDensity_ofReal {M : Measure Ω} {t : Ω → ℝ} (ht : Measurable t)
    (ht0 : ∀ ω, 0 ≤ t ω) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(M.withDensity fun ω => ENNReal.ofReal (t ω)) = ∫ ω, t ω * g ω ∂M := by
  rw [integral_withDensity_eq_integral_toReal_smul ht.ennreal_ofReal
    (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (ht0 ω), smul_eq_mul]

/-- The divergence of two laws with densities `t` and `u` between two positive numbers. -/
private lemma klDiv_withDensity_eq {M : Measure Ω} [IsFiniteMeasure M] {t u : Ω → ℝ}
    (ht : Measurable t) (hu : Measurable u) {a b : ℝ} (ha : 0 < a) (hta : ∀ ω, a ≤ t ω)
    (htb : ∀ ω, t ω ≤ b) (hua : ∀ ω, a ≤ u ω) (hub : ∀ ω, u ω ≤ b)
    [IsFiniteMeasure (M.withDensity fun ω => ENNReal.ofReal (t ω))]
    [IsFiniteMeasure (M.withDensity fun ω => ENNReal.ofReal (u ω))] :
    0 ≤ ∫ ω, klFun (t ω) ∂M - ∫ ω, klFun (u ω) ∂M
        - (∫ ω, t ω * Real.log (u ω) ∂M - ∫ ω, u ω * Real.log (u ω) ∂M) ∧
    klDiv (M.withDensity fun ω => ENNReal.ofReal (t ω))
        (M.withDensity fun ω => ENNReal.ofReal (u ω))
      = ENNReal.ofReal (∫ ω, klFun (t ω) ∂M - ∫ ω, klFun (u ω) ∂M
        - (∫ ω, t ω * Real.log (u ω) ∂M - ∫ ω, u ω * Real.log (u ω) ∂M)) := by
  have ht0 : ∀ ω, 0 < t ω := fun ω => ha.trans_le (hta ω)
  have hu0 : ∀ ω, 0 < u ω := fun ω => ha.trans_le (hua ω)
  have i1 : Integrable (fun ω => klFun (t ω)) M := integrable_klFun_of_bdd ht hta htb
  have i2 : Integrable (fun ω => klFun (u ω)) M := integrable_klFun_of_bdd hu hua hub
  have i3 : Integrable (fun ω => t ω * Real.log (u ω)) M :=
    integrable_mul_log ht hu ha hta htb hua hub
  have i4 : Integrable (fun ω => u ω * Real.log (u ω)) M :=
    integrable_mul_log hu hu ha hua hub hua hub
  have hint : ∫ ω, u ω * klFun (t ω / u ω) ∂M = ∫ ω, klFun (t ω) ∂M - ∫ ω, klFun (u ω) ∂M
      - (∫ ω, t ω * Real.log (u ω) ∂M - ∫ ω, u ω * Real.log (u ω) ∂M) := by
    have h := integral_sub (i1.sub i2) (i3.sub i4)
    simp only [Pi.sub_apply] at h
    rw [← integral_sub i1 i2, ← integral_sub i3 i4, ← h]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_klFun_div (ht0 ω) (hu0 ω))
  have hi : Integrable (fun ω => u ω * klFun (t ω / u ω)) M :=
    ((i1.sub i2).sub (i3.sub i4)).congr
      (ae_of_all _ fun ω => (mul_klFun_div (ht0 ω) (hu0 ω)).symm)
  have h0 : ∀ ω, 0 ≤ u ω * klFun (t ω / u ω) := fun ω =>
    mul_nonneg (hu0 ω).le (klFun_nonneg (div_pos (ht0 ω) (hu0 ω)).le)
  rw [← hint]
  refine ⟨integral_nonneg h0, ?_⟩
  -- the density of the first law with respect to the second law
  have hr : Measurable fun ω => ENNReal.ofReal (t ω / u ω) := (ht.div hu).ennreal_ofReal
  have hd : (M.withDensity fun ω => ENNReal.ofReal (t ω))
      = (M.withDensity fun ω => ENNReal.ofReal (u ω)).withDensity
          fun ω => ENNReal.ofReal (t ω / u ω) := by
    rw [← withDensity_mul _ hu.ennreal_ofReal hr]
    congr 1
    funext ω
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hu0 ω).le, mul_div_cancel₀ _ (hu0 ω).ne']
  have hac : (M.withDensity fun ω => ENNReal.ofReal (t ω))
      ≪ M.withDensity fun ω => ENNReal.ofReal (u ω) := by
    rw [hd]; exact withDensity_absolutelyContinuous _ _
  have hrn : (M.withDensity fun ω => ENNReal.ofReal (t ω)).rnDeriv
      (M.withDensity fun ω => ENNReal.ofReal (u ω))
        =ᵐ[M.withDensity fun ω => ENNReal.ofReal (u ω)] fun ω => ENNReal.ofReal (t ω / u ω) := by
    conv_lhs => rw [hd]
    exact Measure.rnDeriv_withDensity _ hr
  have hk : Measurable fun ω => ENNReal.ofReal (klFun (t ω / u ω)) :=
    (measurable_klFun.comp (ht.div hu)).ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac hac,
    lintegral_congr_ae (g := fun ω => ENNReal.ofReal (klFun (t ω / u ω)))
      (by filter_upwards [hrn] with ω h
          rw [h, ENNReal.toReal_ofReal (div_pos (ht0 ω) (hu0 ω)).le]),
    lintegral_withDensity_eq_lintegral_mul _ hu.ennreal_ofReal hk,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  refine lintegral_congr fun ω => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hu0 ω).le]

/-- The integral of a bounded function with respect to the mean output law. -/
private lemma integral_integral_kernel (μ : Measure X) [IsProbabilityMeasure μ] (A : Kernel X Ω)
    [IsMarkovKernel A] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, ‖g ω‖ ≤ C) :
    Integrable (fun d => ∫ ω, g ω ∂(A d)) μ ∧
      ∫ d, ∫ ω, g ω ∂(A d) ∂μ = ∫ ω, g ω ∂(A ∘ₘ μ) := by
  have hi : Integrable (fun z : X × Ω => g z.2) (μ ⊗ₘ A) :=
    Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable C (ae_of_all _ fun z => hC _)
  constructor
  · simpa using Integrable.integral_compProd (κ := Kernel.const Unit μ)
      (η := Kernel.prodMkLeft Unit A) (a := ()) hi
  · rw [← Measure.snd_compProd, Measure.snd,
      integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable, Measure.integral_compProd hi]

/-- Upper bound from a compensation identity. -/
theorem mutualInfo_le_of_density {μ : Measure X} [IsProbabilityMeasure μ] {A : Kernel X Ω}
    [IsMarkovKernel A] {N : Measure Ω} [IsProbabilityMeasure N] {t : X → Ω → ℝ} {ubar : Ω → ℝ}
    (ht : ∀ d, Measurable (t d)) (hubar : Measurable ubar) {a b : ℝ} (ha : 0 < a)
    (hta : ∀ d ω, a ≤ t d ω) (htb : ∀ d ω, t d ω ≤ b) (hua : ∀ ω, a ≤ ubar ω)
    (hub : ∀ ω, ubar ω ≤ b)
    (hA : ∀ d, A d = N.withDensity fun ω => ENNReal.ofReal (t d ω))
    (hAμ : A ∘ₘ μ = N.withDensity fun ω => ENNReal.ofReal (ubar ω))
    {F : X → ℝ} (hF : Integrable F μ) (hFt : ∀ d, ∫ ω, klFun (t d ω) ∂N ≤ F d) :
    mutualInfo μ A ≤ ENNReal.ofReal (∫ d, F d ∂μ - ∫ ω, klFun (ubar ω) ∂N) := by
  have hu0 : ∀ ω, 0 ≤ ubar ω := fun ω => ha.le.trans (hua ω)
  have hQ : IsProbabilityMeasure (N.withDensity fun ω => ENNReal.ofReal (ubar ω)) := by
    rw [← hAμ]; infer_instance
  obtain ⟨hL, hL'⟩ := integral_integral_kernel μ A hubar.log
    fun ω => norm_log_le ha (hua ω) (hub ω)
  rw [hAμ, integral_withDensity_ofReal hubar hu0] at hL'
  set K := ∫ ω, klFun (ubar ω) ∂N with hK
  set R := ∫ ω, ubar ω * Real.log (ubar ω) ∂N with hR
  -- the divergence for each input
  have hd : ∀ d, 0 ≤ F d - K - (∫ ω, Real.log (ubar ω) ∂(A d) - R) ∧
      klDiv (A d) (N.withDensity fun ω => ENNReal.ofReal (ubar ω))
        ≤ ENNReal.ofReal (F d - K - (∫ ω, Real.log (ubar ω) ∂(A d) - R)) := by
    intro d
    have hP : IsProbabilityMeasure (N.withDensity fun ω => ENNReal.ofReal (t d ω)) := by
      rw [← hA]; infer_instance
    obtain ⟨h1, h2⟩ := klDiv_withDensity_eq (M := N) (ht d) hubar ha (hta d) (htb d) hua hub
    rw [hA d, integral_withDensity_ofReal (ht d) fun ω => ha.le.trans (hta d ω), h2]
    have h3 := hFt d
    exact ⟨by linarith, ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hi1 : Integrable (fun d => F d - K) μ := hF.sub (integrable_const _)
  have hi2 : Integrable (fun d => ∫ ω, Real.log (ubar ω) ∂(A d) - R) μ :=
    hL.sub (integrable_const _)
  rw [mutualInfo, hAμ]
  refine (klDiv_compProd_const_le_integral (hi1.sub hi2) (fun d => (hd d).1)
    fun d => (hd d).2).trans_eq ?_
  congr 1
  simp only [Pi.sub_apply]
  rw [integral_sub hi1 hi2, integral_sub hF (integrable_const _),
    integral_sub hL (integrable_const _), hL']
  simp

/-- Lower bound. Here `t` is jointly measurable. -/
theorem le_mutualInfo_of_density {μ : Measure X} [IsProbabilityMeasure μ] {A : Kernel X Ω}
    [IsMarkovKernel A] {N : Measure Ω} [IsProbabilityMeasure N] {t : X → Ω → ℝ} {ubar : Ω → ℝ}
    (ht : Measurable (Function.uncurry t)) (hubar : Measurable ubar) {a b : ℝ} (ha : 0 < a)
    (hta : ∀ d ω, a ≤ t d ω) (htb : ∀ d ω, t d ω ≤ b) (hua : ∀ ω, a ≤ ubar ω)
    (hub : ∀ ω, ubar ω ≤ b)
    (hA : ∀ d, A d = N.withDensity fun ω => ENNReal.ofReal (t d ω))
    (hAμ : A ∘ₘ μ = N.withDensity fun ω => ENNReal.ofReal (ubar ω))
    {F : X → ℝ} (hF : Integrable F μ) (hFt : ∀ d, F d ≤ ∫ ω, klFun (t d ω) ∂N) :
    ENNReal.ofReal (∫ d, F d ∂μ - ∫ ω, klFun (ubar ω) ∂N) ≤ mutualInfo μ A := by
  have hu0 : ∀ ω, 0 ≤ ubar ω := fun ω => ha.le.trans (hua ω)
  have htd : ∀ d, Measurable (t d) := fun d => ht.comp measurable_prodMk_left
  have hu2 : Measurable fun p : X × Ω => ubar p.2 := hubar.comp measurable_snd
  -- the two laws have densities with respect to `μ × N`
  have h1 : μ ⊗ₘ A = (μ.prod N).withDensity fun p => ENNReal.ofReal (Function.uncurry t p) := by
    ext S hS
    rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ (ht.ennreal_ofReal.indicator hS).aemeasurable]
    refine lintegral_congr fun d => ?_
    rw [hA, withDensity_apply _ (measurable_prodMk_left hS),
      ← lintegral_indicator (measurable_prodMk_left hS)]
    rfl
  have h2 : μ.prod (A ∘ₘ μ) = (μ.prod N).withDensity fun p => ENNReal.ofReal (ubar p.2) := by
    rw [hAμ, prod_withDensity_right hubar.ennreal_ofReal]
  have hf1 : IsFiniteMeasure
      ((μ.prod N).withDensity fun p => ENNReal.ofReal (Function.uncurry t p)) := by
    rw [← h1]; infer_instance
  have hf2 : IsFiniteMeasure ((μ.prod N).withDensity fun p => ENNReal.ofReal (ubar p.2)) := by
    rw [← h2]; infer_instance
  obtain ⟨-, h3⟩ := klDiv_withDensity_eq (M := μ.prod N) ht hu2 ha (fun p => hta p.1 p.2)
    (fun p => htb p.1 p.2) (fun p => hua p.2) (fun p => hub p.2)
  rw [mutualInfo, h1, h2, h3]
  refine ENNReal.ofReal_le_ofReal ?_
  have i1 : Integrable (fun p => klFun (Function.uncurry t p)) (μ.prod N) :=
    integrable_klFun_of_bdd ht (fun p => hta p.1 p.2) (fun p => htb p.1 p.2)
  have i3 : Integrable (fun p => Function.uncurry t p * Real.log (ubar p.2)) (μ.prod N) :=
    integrable_mul_log ht hu2 ha (fun p => hta p.1 p.2) (fun p => htb p.1 p.2)
      (fun p => hua p.2) (fun p => hub p.2)
  -- the two terms with `log ubar` are equal
  have hL := (integral_integral_kernel μ A hubar.log
    fun ω => norm_log_le ha (hua ω) (hub ω)).2
  rw [hAμ, integral_withDensity_ofReal hubar hu0] at hL
  have h4 : ∫ p, Function.uncurry t p * Real.log (ubar p.2) ∂(μ.prod N)
      = ∫ ω, ubar ω * Real.log (ubar ω) ∂N := by
    rw [integral_prod _ i3, ← hL]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    simp only [hA d]
    rw [integral_withDensity_ofReal (htd d) fun ω => ha.le.trans (hta d ω)]
    rfl
  have h5 : ∫ p : X × Ω, klFun (ubar p.2) ∂(μ.prod N) = ∫ ω, klFun (ubar ω) ∂N := by
    rw [integral_fun_snd (fun ω => klFun (ubar ω))]; simp
  have h6 : ∫ p : X × Ω, ubar p.2 * Real.log (ubar p.2) ∂(μ.prod N)
      = ∫ ω, ubar ω * Real.log (ubar ω) ∂N := by
    rw [integral_fun_snd (fun ω => ubar ω * Real.log (ubar ω))]; simp
  have h7 : ∫ d, F d ∂μ ≤ ∫ p, klFun (Function.uncurry t p) ∂(μ.prod N) := by
    rw [integral_prod _ i1]
    exact integral_mono hF i1.integral_prod_left hFt
  rw [h4, h5, h6]
  linarith

end DPLean
