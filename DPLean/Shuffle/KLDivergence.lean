import DPLean.OneDirection.Dominate
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Mutual information and the KL divergence of dominated pairs

* `mutualInfo μ κ`: the mutual information between an input `X ∼ μ` and the output of the channel
  `κ`, as the KL divergence between the joint law and the product of the marginals.
* `mutualInfo_le_of_klDiv_le`: a bound for `KL(κ x ‖ Q)`, for one fixed law `Q` and all `x`, is a
  bound for the mutual information for each input law.
* `Dominates.klDiv_le`: if the pair `(P, Q)` dominates the pair `(A, B)` in the hockey-stick
  divergence for all real `ε`, then `KL(A ‖ B) ≤ KL(P ‖ Q)`.
-/

open MeasureTheory ProbabilityTheory Set InformationTheory Filter
open scoped ENNReal Topology

namespace DPLean

/-- The mutual information `I(X; Y)` for `X ∼ μ` and `Y ∼ κ X`, in nats. -/
noncomputable def mutualInfo {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) : ℝ≥0∞ :=
  klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ))

/-! ### The divergence of a joint law from a product law -/

/-- Fenchel–Young inequality for `klFun`, with the dual variable `log u`. -/
private lemma mul_log_sub_le_klFun {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    p * Real.log u - (u - 1) ≤ klFun p := by
  rw [klFun_apply]
  rcases hp.eq_or_lt with rfl | hp
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hu hp)
    rw [Real.log_div hu.ne' hp.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hp.le
    have h3 : p * (u / p - 1) = u - p := by field_simp
    linarith

/-- The variational lower bound of the KL divergence, for a bounded function `log u`. -/
private lemma integral_log_sub_le_klDiv {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : klDiv P Q ≤ c) {u : Ω → ℝ} (hu : Measurable u) {a b : ℝ} (ha : 0 < a)
    (hau : ∀ x, a ≤ u x) (hub : ∀ x, u x ≤ b) :
    ∫ x, Real.log (u x) ∂P - ∫ x, (u x - 1) ∂Q ≤ c.toReal := by
  have hne : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top hc h
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hne
  have hlog : ∀ x, ‖Real.log (u x)‖ ≤ max |Real.log a| |Real.log b| := fun x => by
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (Real.log_le_log ha (hau x))
      (Real.log_le_log (ha.trans_le (hau x)) (hub x))
  have hi1 : Integrable (fun x => (P.rnDeriv Q x).toReal * Real.log (u x)) Q :=
    Measure.integrable_toReal_rnDeriv.mul_bdd hu.log.aestronglyMeasurable (ae_of_all _ hlog)
  have hi2 : Integrable (fun x => u x - 1) Q := by
    refine Integrable.sub (Integrable.of_bound hu.aestronglyMeasurable b (ae_of_all _ fun x => ?_))
      (integrable_const _)
    rw [Real.norm_of_nonneg (ha.le.trans (hau x))]
    exact hub x
  refine le_trans ?_ (ENNReal.toReal_mono hc h)
  rw [← integral_toReal_rnDeriv_mul hac, ← integral_sub hi1 hi2,
    toReal_klDiv_eq_integral_klFun hac]
  exact integral_mono (hi1.sub hi2) ((integrable_klFun_rnDeriv_iff hac).2 hint)
    fun x => mul_log_sub_le_klFun ENNReal.toReal_nonneg (ha.trans_le (hau x))

/-- The truncation of `x` to the interval `[1 / (n + 1), n + 1]`. -/
private noncomputable def trunc (n : ℕ) (x : ℝ) : ℝ := max (1 / ((n : ℝ) + 1)) (min x (n + 1))

private lemma le_trunc (n : ℕ) (x : ℝ) : 1 / ((n : ℝ) + 1) ≤ trunc n x := le_max_left _ _

private lemma one_div_le_one' (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]

private lemma trunc_le (n : ℕ) (x : ℝ) : trunc n x ≤ n + 1 :=
  max_le ((one_div_le_one' n).trans (by linarith [n.cast_nonneg (α := ℝ)])) (min_le_right _ _)

private lemma trunc_pos (n : ℕ) (x : ℝ) : 0 < trunc n x :=
  lt_of_lt_of_le (by positivity) (le_trunc n x)

private lemma measurable_trunc (n : ℕ) : Measurable (trunc n) := by
  unfold trunc; fun_prop

/-- The variational integrand at the truncated density is not negative. -/
private lemma trunc_integrand_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ x * Real.log (trunc n x) - (trunc n x - 1) := by
  have hu := trunc_pos n x
  have h0 := klFun_nonneg hu.le
  rw [klFun_apply] at h0
  -- the product `x log u` is at least `u log u`
  suffices h : trunc n x * Real.log (trunc n x) ≤ x * Real.log (trunc n x) by linarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases le_total x 1 with h1 | h1
  · have h2 : trunc n x = max (1 / ((n : ℝ) + 1)) x := by
      rw [trunc, min_eq_left (by linarith)]
    have h3 : trunc n x ≤ 1 := h2 ▸ max_le (one_div_le_one' n) h1
    exact mul_le_mul_of_nonpos_right (h2 ▸ le_max_right _ _) (Real.log_nonpos hu.le h3)
  · have h2 : trunc n x = min x (n + 1) :=
      max_eq_right ((one_div_le_one' n).trans (le_min h1 (by linarith)))
    exact mul_le_mul_of_nonneg_right (h2 ▸ min_le_left _ _)
      (Real.log_nonneg (h2 ▸ le_min h1 (by linarith)))

/-- The variational integrand at the truncated density tends to `klFun`. -/
private lemma tendsto_trunc_integrand {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => x * Real.log (trunc n x) - (trunc n x - 1)) atTop (𝓝 (klFun x)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => trunc n x) atTop (𝓝 x) := by
    have h2 : Tendsto (fun n : ℕ => max (1 / ((n : ℝ) + 1)) x) atTop (𝓝 x) := by
      simpa [max_eq_right hx] using h0.max (tendsto_const_nhds (x := x))
    refine h2.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge x
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [trunc, min_eq_left (by linarith)]
  have h3 : klFun x = x * Real.log x - (x - 1) := by rw [klFun_apply]; ring
  rw [h3]
  refine Tendsto.sub ?_ (h1.sub_const 1)
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact (h1.log hx.ne').const_mul x

/-- A bound for `KL(κ x ‖ Q)` for all `x` is a bound for the divergence of the joint law from
`μ × Q`. The proof integrates the variational lower bound, so it needs no densities of kernels. -/
private lemma klDiv_compProd_const_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {κ : Kernel X Y} [IsMarkovKernel κ]
    {Q : Measure Y} [IsProbabilityMeasure Q] {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ x, klDiv (κ x) Q ≤ c) : klDiv (μ ⊗ₘ κ) (μ.prod Q) ≤ c := by
  have hac : μ ⊗ₘ κ ≪ μ.prod Q := by
    rw [← Measure.compProd_const]
    refine Measure.AbsolutelyContinuous.compProd_right (ae_of_all _ fun x => ?_)
    exact (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top hc (h x))).1
  set J := μ ⊗ₘ κ with hJ
  set B := μ.prod Q with hB
  set f : X × Y → ℝ := fun z => (J.rnDeriv B z).toReal with hf
  have hfm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hf0 : ∀ z, 0 ≤ f z := fun z => ENNReal.toReal_nonneg
  -- the bound for each truncation level
  have key : ∀ n : ℕ, ∫⁻ z, ENNReal.ofReal
      (f z * Real.log (trunc n (f z)) - (trunc n (f z) - 1)) ∂B ≤ c := by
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
    have hle : ∫ z, (f z * Real.log (trunc n (f z)) - (trunc n (f z) - 1)) ∂B ≤ c.toReal := by
      rw [integral_sub hi1 hi2, integral_toReal_rnDeriv_mul hac, Measure.integral_compProd hi0,
        integral_prod _ hi2, ← integral_sub hi3 hi4]
      refine (integral_mono (hi3.sub hi4) (integrable_const c.toReal) fun x => ?_).trans (by simp)
      exact integral_log_sub_le_klDiv hc (h x) (hum.comp measurable_prodMk_left)
        (by positivity) (fun y => le_trunc n _) (fun y => trunc_le n _)
    have heq := ofReal_integral_eq_lintegral_ofReal (hi1.sub hi2)
      (ae_of_all _ fun z => trunc_integrand_nonneg n (f z))
    simp only [Pi.sub_apply] at heq
    rw [← heq]
    exact ENNReal.ofReal_le_of_le_toReal hle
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
    _ ≤ c := by
        refine (liminf_le_liminf (Eventually.of_forall key)).trans ?_
        simp

/-- Among the laws `μ × R`, the second marginal of `J` gives the smallest KL divergence. -/
private lemma klDiv_prod_snd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {Q : Measure Y} [IsProbabilityMeasure Q]
    (J : Measure (X × Y)) [IsProbabilityMeasure J] :
    klDiv J (μ.prod J.snd) ≤ klDiv J (μ.prod Q) := by
  by_cases htop : klDiv J (μ.prod Q) = ∞
  · rw [htop]; exact le_top
  obtain ⟨hJB, hint⟩ := klDiv_ne_top_iff.1 htop
  -- the marginal: data processing gives `N ≪ Q` and a finite divergence
  have hsnd : (μ.prod Q).map Prod.snd = Q := by simp
  have hNQ : klDiv J.snd Q ≠ ∞ := by
    refine ne_top_of_le_ne_top htop ?_
    have := klDiv_map_le J (μ.prod Q) measurable_snd
    rwa [hsnd] at this
  obtain ⟨hN, hNint⟩ := klDiv_ne_top_iff.1 hNQ
  set g : Y → ℝ≥0∞ := J.snd.rnDeriv Q with hg
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  -- the density of `μ × N` with respect to `μ × Q`
  have hA : μ.prod J.snd = (μ.prod Q).withDensity fun z => g z.2 := by
    rw [← prod_withDensity_right hgm, Measure.withDensity_rnDeriv_eq _ _ hN]
  have hgpos : ∀ᵐ z ∂J, 0 < g z.2 := by
    have h1 : ∀ᵐ y ∂J.snd, 0 < g y := Measure.rnDeriv_pos hN
    exact ae_of_ae_map measurable_snd.aemeasurable h1
  have hJA : J ≪ μ.prod J.snd := by
    refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
    rw [hA, withDensity_apply_eq_zero (by fun_prop)] at h0
    have h1 := hJB h0
    have h2 : J {z | ¬ 0 < g z.2} = 0 := ae_iff.1 hgpos
    refine measure_mono_null (fun z hz => ?_) (measure_union_null h1 h2)
    by_cases h3 : 0 < g z.2
    · exact Or.inl ⟨h3.ne', hz⟩
    · exact Or.inr h3
  -- the chain rule for the densities
  have hllr : llr J (μ.prod J.snd) =ᵐ[J] fun z => llr J (μ.prod Q) z - llr J.snd Q z.2 := by
    have h1 := hJB.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ.prod Q) hJA)
    have h2 : (μ.prod J.snd).rnDeriv (μ.prod Q) =ᵐ[J] fun z => g z.2 := by
      refine hJB.ae_le ?_
      rw [hA]
      exact Measure.rnDeriv_withDensity _ (by fun_prop)
    filter_upwards [h1, h2, hgpos, Measure.rnDeriv_pos hJA, hJA.ae_le (J.rnDeriv_ne_top _),
      ae_of_ae_map measurable_snd.aemeasurable (hN.ae_le (J.snd.rnDeriv_ne_top Q))]
      with z h1 h2 h3 h4 h5 h6
    simp only [llr]
    rw [← h1, Pi.mul_apply, h2, ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos h4.ne' h5).ne'
      (ENNReal.toReal_pos h3.ne' h6).ne']
    ring
  have hi : Integrable (fun z : X × Y => llr J.snd Q z.2) J :=
    (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable
      measurable_snd.aemeasurable).1 hNint
  have hint' : Integrable (llr J (μ.prod J.snd)) J := (integrable_congr hllr).2 (hint.sub hi)
  rw [klDiv_of_ac_of_integrable hJA hint', klDiv_of_ac_of_integrable hJB hint]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN0 := integral_llr_add_sub_measure_univ_nonneg hN hNint
  have hmap : ∫ y, llr J.snd Q y ∂J.snd = ∫ z, llr J.snd Q z.2 ∂J :=
    integral_map measurable_snd.aemeasurable (measurable_llr _ _).aestronglyMeasurable
  rw [integral_congr_ae hllr, integral_sub hint hi]
  simp only [probReal_univ] at hN0 ⊢
  linarith

/-- The reference law `Q` can be any probability measure that does not depend on the input. -/
theorem mutualInfo_le_of_klDiv_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {κ : Kernel X Y} [IsMarkovKernel κ]
    {Q : Measure Y} [IsProbabilityMeasure Q] {c : ℝ≥0∞} (h : ∀ x, klDiv (κ x) Q ≤ c) :
    mutualInfo μ κ ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc
  · exact le_top
  rw [mutualInfo, ← Measure.snd_compProd]
  exact (klDiv_prod_snd_le (Q := Q) (μ ⊗ₘ κ)).trans (klDiv_compProd_const_le hc h)

/-! ### The KL divergence as a mixture of hockey-stick divergences -/

private lemma integral_sub_div {x : ℝ} (hx : 0 < x) :
    ∫ t in (1 : ℝ)..x, (x - t) / t = klFun x := by
  have hpos : ∀ t ∈ uIcc 1 x, 0 < t := fun t ht => (lt_min one_pos hx).trans_le ht.1
  have hd : ∀ t ∈ uIcc 1 x, HasDerivAt (fun t => x * Real.log t - t) ((x - t) / t) t := by
    intro t ht
    have h0 := (hpos t ht).ne'
    have h := ((Real.hasDerivAt_log h0).const_mul x).sub (hasDerivAt_id t)
    refine h.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, klFun_apply]
  · simp; ring
  · refine ContinuousOn.intervalIntegrable ?_
    exact (by fun_prop : ContinuousOn (fun t => x - t) _).div continuousOn_id
      fun t ht => (hpos t ht).ne'

/-- `klFun` as a mixture of the functions `(x - t)₊` for `t > 1` and `(t - x)₊` for `t ≤ 1`. -/
private lemma ofReal_klFun_eq {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (klFun x) = (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((x - t) / t))
      + ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((t - x) / t) := by
  rcases le_total 1 x with h1 | h1
  · -- only the first integral is positive
    have hz : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((t - x) / t) = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc]
      · simp
      · intro t ht
        exact ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) ht.1.le)
    have hs : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((x - t) / t)
        = ∫⁻ t in Ioc (1 : ℝ) x, ENNReal.ofReal ((x - t) / t) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t => ?_
      by_cases ht : 1 < t
      · by_cases ht' : t ≤ x
        · rw [indicator_of_mem (by exact ht), indicator_of_mem (by exact ⟨ht, ht'⟩)]
        · rw [indicator_of_mem (by exact ht), indicator_of_notMem (fun h => ht' h.2)]
          exact ENNReal.ofReal_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      · rw [indicator_of_notMem (by exact ht), indicator_of_notMem (fun h => ht h.1)]
    have hi : IntegrableOn (fun t => (x - t) / t) (Ioc 1 x) := by
      refine ((ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => ?_).integrableOn_Icc
        (μ := volume) (a := 1) (b := x)).mono_set Ioc_subset_Icc_self
      exact (zero_lt_one.trans_le ht.1).ne'
    rw [hz, add_zero, hs, ← ofReal_integral_eq_lintegral_ofReal hi,
      ← intervalIntegral.integral_of_le h1, integral_sub_div (by linarith)]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    exact div_nonneg (by linarith [ht.2]) (by linarith [ht.1])
  · -- only the second integral is positive
    have hz : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((x - t) / t) = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi]
      · simp
      · intro t ht
        have ht : 1 < t := ht
        exact ENNReal.ofReal_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [hz, zero_add]
    rcases hx.eq_or_lt with rfl | hx
    · rw [setLIntegral_congr_fun (g := fun _ => 1) measurableSet_Ioc]
      · simp [klFun_zero]
      · intro t ht
        simp [div_self ht.1.ne']
    have hs : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((t - x) / t)
        = ∫⁻ t in Ioc x 1, ENNReal.ofReal ((t - x) / t) := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioc 0 1
      · by_cases ht' : x < t
        · rw [indicator_of_mem ht, indicator_of_mem (by exact ⟨ht', ht.2⟩)]
        · rw [indicator_of_mem ht, indicator_of_notMem (fun h => ht' h.1)]
          exact ENNReal.ofReal_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le)
      · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht ⟨hx.trans h.1, h.2⟩)]
    have hi : IntegrableOn (fun t => (t - x) / t) (Ioc x 1) := by
      refine ((ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => ?_).integrableOn_Icc
        (μ := volume) (a := x) (b := 1)).mono_set Ioc_subset_Icc_self
      exact (hx.trans_le ht.1).ne'
    rw [hs, ← ofReal_integral_eq_lintegral_ofReal hi, ← intervalIntegral.integral_of_le h1,
      ← integral_sub_div hx, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    · congr 2
      ext t
      ring
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
      exact div_nonneg (by linarith [ht.1]) (hx.trans ht.1).le

section Mixture

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The hockey-stick divergence is the integral of the positive part of `dP/dQ - e^ε`. -/
private lemma hockeyStick_eq_lintegral {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) (ε : ℝ) :
    hockeyStick ε P Q
      = ∫⁻ x, ENNReal.ofReal ((P.rnDeriv Q x).toReal - Real.exp ε) ∂Q := by
  set p := P.rnDeriv Q with hp
  have hpm : Measurable p := Measure.measurable_rnDeriv _ _
  have hP : ∀ S, P S = ∫⁻ x in S, p x ∂Q := fun S => by
    rw [← withDensity_apply' _ S, Measure.withDensity_rnDeriv_eq _ _ hac]
  set c := ENNReal.ofReal (Real.exp ε) with hc
  have hcQ : ∀ S, c * Q S = ∫⁻ _ in S, c ∂Q := fun S => by simp
  -- the integrand as a truncated difference
  have hint : ∫⁻ x, ENNReal.ofReal ((p x).toReal - Real.exp ε) ∂Q = ∫⁻ x, (p x - c) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [P.rnDeriv_ne_top Q] with x hx
    rw [ENNReal.ofReal_sub _ (Real.exp_pos ε).le, ENNReal.ofReal_toReal hx]
  rw [hint]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun S hS => ?_
    rw [tsub_le_iff_left, hP, hcQ]
    calc ∫⁻ x in S, p x ∂Q ≤ ∫⁻ x in S, (c + (p x - c)) ∂Q :=
          lintegral_mono fun x => le_add_tsub
      _ = ∫⁻ _ in S, c ∂Q + ∫⁻ x in S, (p x - c) ∂Q := lintegral_add_left measurable_const _
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  · have hS : MeasurableSet {x | c < p x} := measurableSet_lt measurable_const hpm
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (S : Set Ω) (_ : MeasurableSet S) =>
      P S - c * Q S) {x | c < p x} hS)
    rw [hP, hcQ, ← lintegral_sub measurable_const, ← lintegral_indicator hS]
    · refine lintegral_congr fun x => ?_
      by_cases hx : c < p x
      · rw [indicator_of_mem (by exact hx)]
      · rw [indicator_of_notMem (by exact hx), tsub_eq_zero_of_le (not_lt.1 hx)]
    · rw [← hcQ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · exact (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => le_of_lt hx)

/-- The two one-sided integrals differ by `1 - t`. -/
private lemma lintegral_swap_add_one {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (t - (P.rnDeriv Q x).toReal) ∂Q + 1
      = ∫⁻ x, ENNReal.ofReal ((P.rnDeriv Q x).toReal - t) ∂Q + ENNReal.ofReal t := by
  have hm : Measurable fun x => (P.rnDeriv Q x).toReal :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have h1 : ∫⁻ x, ENNReal.ofReal (P.rnDeriv Q x).toReal ∂Q = 1 := by
    rw [lintegral_congr_ae (g := P.rnDeriv Q), Measure.lintegral_rnDeriv hac, measure_univ]
    filter_upwards [P.rnDeriv_ne_top Q] with x hx using ENNReal.ofReal_toReal hx
  have h2 : ∫⁻ _, ENNReal.ofReal t ∂Q = ENNReal.ofReal t := by simp
  rw [← h1, ← h2, ← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have h0 : 0 ≤ (P.rnDeriv Q x).toReal := ENNReal.toReal_nonneg
  rcases le_total t (P.rnDeriv Q x).toReal with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add,
      ← ENNReal.ofReal_add (sub_nonneg.2 h) ht.le, sub_add_cancel]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add,
      ← ENNReal.ofReal_add (sub_nonneg.2 h) h0, sub_add_cancel]

/-- The KL divergence as a mixture of one-sided integrals. -/
private lemma klDiv_eq_lintegral_mixture {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    klDiv P Q
      = (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal t⁻¹
          * ∫⁻ x, ENNReal.ofReal ((P.rnDeriv Q x).toReal - t) ∂Q)
        + ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹
          * ∫⁻ x, ENNReal.ofReal (t - (P.rnDeriv Q x).toReal) ∂Q := by
  have hm : Measurable fun x => (P.rnDeriv Q x).toReal :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  simp_rw [ofReal_klFun_eq ENNReal.toReal_nonneg]
  have m1 : Measurable fun z : Ω × ℝ =>
      ENNReal.ofReal (((P.rnDeriv Q z.1).toReal - z.2) / z.2) := by fun_prop
  have m2 : Measurable fun z : Ω × ℝ =>
      ENNReal.ofReal ((z.2 - (P.rnDeriv Q z.1).toReal) / z.2) := by fun_prop
  rw [lintegral_add_left m1.lintegral_prod_right',
    lintegral_lintegral_swap (f := fun x t => ENNReal.ofReal (((P.rnDeriv Q x).toReal - t) / t))
      m1.aemeasurable,
    lintegral_lintegral_swap (f := fun x t => ENNReal.ofReal ((t - (P.rnDeriv Q x).toReal) / t))
      m2.aemeasurable]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h0 : 0 ≤ t⁻¹ := inv_nonneg.2 (zero_le_one.trans (le_of_lt ht))
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul h0, div_eq_inv_mul]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h0 : 0 ≤ t⁻¹ := inv_nonneg.2 ht.1.le
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul h0, div_eq_inv_mul]

/-- For `P ≪ Q`, the hockey-stick divergence tends to `0`. -/
private lemma tendsto_hockeyStick_atTop {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    Tendsto (fun n : ℕ => hockeyStick n P Q) atTop (𝓝 0) := by
  simp_rw [hockeyStick_eq_lintegral hac]
  have hm : Measurable fun x => (P.rnDeriv Q x).toReal :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hexp : Tendsto (fun n : ℕ => Real.exp n) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have h := tendsto_lintegral_of_dominated_convergence (μ := Q)
    (F := fun (n : ℕ) x => ENNReal.ofReal ((P.rnDeriv Q x).toReal - Real.exp n))
    (f := fun _ => 0) (P.rnDeriv Q) (fun n => by fun_prop)
    (fun n => ae_of_all _ fun x => ?_) (Measure.lintegral_rnDeriv_lt_top P Q).ne
    (ae_of_all _ fun x => ?_)
  · simpa using h
  · exact (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos n])).trans ENNReal.ofReal_toReal_le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hexp.eventually_ge_atTop (P.rnDeriv Q x).toReal] with n hn
    exact (ENNReal.ofReal_of_nonpos (by linarith)).symm

end Mixture

/-- Domination in the hockey-stick divergence for all real `ε` gives an inequality for the KL
divergences. -/
theorem Dominates.klDiv_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A B : Measure Ω'}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (h : Dominates P Q A B) :
    klDiv A B ≤ klDiv P Q := by
  by_cases hPQ : P ≪ Q
  swap
  · rw [klDiv_of_not_ac hPQ]; exact le_top
  -- the domination gives absolute continuity
  have hAB : A ≪ B := by
    refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
    refine le_antisymm (ge_of_tendsto (tendsto_hockeyStick_atTop hPQ)
      (Eventually.of_forall fun n => ?_)) zero_le
    have h1 := apply_le_hockeyStick (n : ℝ) A B hS
    rw [h0, mul_zero, zero_add] at h1
    exact h1.trans (h n)
  -- the one-sided integrals are monotone
  have h1 : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal ((A.rnDeriv B x).toReal - t) ∂B
      ≤ ∫⁻ x, ENNReal.ofReal ((P.rnDeriv Q x).toReal - t) ∂Q := by
    intro t ht
    have h2 := h (Real.log t)
    rwa [hockeyStick_eq_lintegral hPQ, hockeyStick_eq_lintegral hAB, Real.exp_log ht] at h2
  have h2 : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal (t - (A.rnDeriv B x).toReal) ∂B
      ≤ ∫⁻ x, ENNReal.ofReal (t - (P.rnDeriv Q x).toReal) ∂Q := by
    intro t ht
    rw [← ENNReal.add_le_add_iff_right ENNReal.one_ne_top, lintegral_swap_add_one hAB ht,
      lintegral_swap_add_one hPQ ht]
    gcongr
    exact h1 t ht
  rw [klDiv_eq_lintegral_mixture hAB, klDiv_eq_lintegral_mixture hPQ]
  refine add_le_add (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
    (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
  · gcongr
    exact h1 t (zero_lt_one.trans ht)
  · gcongr
    exact h2 t ht.1

end DPLean
