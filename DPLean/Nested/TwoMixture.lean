import DPLean.OneDirection.SampledStep
import DPLean.OneDirection.ImpliedGDP

/-!
# A protected group inside one sampled patient: the one-step pair

The training samples patients with rate `q`. A protected group (for example one visit) is a part
of the data of one patient. If the patient is not sampled, the group has no effect. If the
patient is sampled, the contribution of the patient is `v` with the group and `v'` without it,
with `‖v‖, ‖v'‖ ≤ s` (the clipping norm of the patient) and `‖v - v'‖ ≤ c`. So the two
outputs are the two mixtures `mixStep q σ v` and `mixStep q σ v'`: both depend on the coin.

The *symmetrised pair* `(symP, symQ)` is the smallest dominating pair of this family for one step.
Its profile is, for each real `ε`, the larger one of the profiles of the line pair
`(mixStep q 1 s, mixStep q 1 (s - c))` and of the same pair in the other order.

`mixStep_lt_sym`: if `c < 2 s`, no pair of the family has the full profile of the symmetrised
pair. It is strictly smaller for all `ε > 0`, or strictly smaller for all `ε < 0`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One step: with probability `q` the patient is sampled and moves the output by `v`; the noise
is `N(0, σ² I)`. -/
noncomputable def mixStep (q : ℝ≥0∞) (σ : ℝ≥0) (v : E) : Measure E :=
  mix q (isoGaussian E σ) ((isoGaussian E σ).map fun x => v + x)

/-- The density of `(1 - q) N(0, 1) + q N(a, 1)` with respect to `N(0, 1)`. -/
noncomputable def mixDens (q a x : ℝ) : ℝ := (1 - q) + q * Real.exp (a * x - a ^ 2 / 2)

/-- The density of the symmetrised pair on `ℝ × Bool`. Above the midpoint `(a + b) / 2` there are
two copies of the line: one has the density of the shift `a`, the other one that of the shift `b`.
The rest of the mass is a part on which both laws of the pair agree. -/
noncomputable def symDens (q a b : ℝ) (z : ℝ × Bool) : ℝ :=
  if (a + b) / 2 < z.1 then (if z.2 then mixDens q a z.1 else mixDens q b z.1)
  else if -((a + b) / 2) < z.1 ∧ z.2 = true then 1 - q else 0

/-- The first law of the symmetrised pair for the shifts `a` and `b`. The second law is
`symPair q b a`. -/
noncomputable def symPair (q a b : ℝ) : Measure (ℝ × Bool) :=
  ((gaussianReal 0 1).prod Measure.count).withDensity fun z => ENNReal.ofReal (symDens q a b z)

/-! ### The hockey-stick divergence of two densities

The namespace `TwoMix` contains the helpers that `ThreeNorm.lean` also uses. -/

namespace TwoMix

section General

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The hockey-stick divergence of two measures with real densities is the integral of the positive
part of `p - e^ε q`. (`ENNReal.ofReal` is `0` on negative numbers.) -/
lemma hockeyStick_densities {μ : Measure Ω} {p r : Ω → ℝ} (hp : Measurable p)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hri : Integrable r μ) (ε : ℝ) :
    hockeyStick ε (μ.withDensity fun x => ENNReal.ofReal (p x))
        (μ.withDensity fun x => ENNReal.ofReal (r x))
      = ∫⁻ x, ENNReal.ofReal (p x - Real.exp ε * r x) ∂μ := by
  have he := (Real.exp_pos ε).le
  have hQ : ∀ S, MeasurableSet S → ENNReal.ofReal (Real.exp ε)
      * μ.withDensity (fun x => ENNReal.ofReal (r x)) S
      = ∫⁻ x in S, ENNReal.ofReal (Real.exp ε * r x) ∂μ := by
    intro S hS
    rw [withDensity_apply _ hS, ← lintegral_const_mul _ hr.ennreal_ofReal]
    simp_rw [← ENNReal.ofReal_mul he]
  refine le_antisymm ?_ ?_
  · rw [hockeyStick_le_iff, indist_approx_iff]
    intro S hS
    rw [hQ S hS, withDensity_apply _ hS]
    calc ∫⁻ x in S, ENNReal.ofReal (p x) ∂μ
        ≤ ∫⁻ x in S, (ENNReal.ofReal (Real.exp ε * r x)
            + ENNReal.ofReal (p x - Real.exp ε * r x)) ∂μ := by
          refine lintegral_mono fun x => ?_
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
          linarith
      _ = _ + ∫⁻ x in S, ENNReal.ofReal (p x - Real.exp ε * r x) ∂μ :=
          lintegral_add_left (by fun_prop) _
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  · have hS : MeasurableSet {x | Real.exp ε * r x < p x} :=
      measurableSet_lt (hr.const_mul _) hp
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (S : Set Ω) (_ : MeasurableSet S) =>
      (μ.withDensity fun x => ENNReal.ofReal (p x)) S
        - ENNReal.ofReal (Real.exp ε) * (μ.withDensity fun x => ENNReal.ofReal (r x)) S)
      {x | Real.exp ε * r x < p x} hS)
    rw [hQ _ hS, withDensity_apply _ hS, ← lintegral_sub (by fun_prop), ← lintegral_indicator hS]
    · refine lintegral_congr fun x => ?_
      by_cases hx : Real.exp ε * r x < p x
      · rw [indicator_of_mem (by exact hx), ENNReal.ofReal_sub _ (mul_nonneg he (hr0 x))]
      · rw [indicator_of_notMem (by exact hx), ENNReal.ofReal_of_nonpos (by linarith)]
    · exact ((hri.const_mul _).restrict (s := {x | Real.exp ε * r x < p x})).lintegral_lt_top.ne
    · refine (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_)
      exact ENNReal.ofReal_le_ofReal (le_of_lt hx)

private lemma hockeyStick_le_one {P Q : Measure Ω} [IsProbabilityMeasure P] (ε : ℝ) :
    hockeyStick ε P Q ≤ 1 :=
  iSup₂_le fun _ _ => tsub_le_self.trans prob_le_one

/-- One half of the reversal. -/
private lemma hockeyStick_reverse_le {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ε : ℝ) :
    (hockeyStick (-ε) Q P).toReal
      ≤ Real.exp (-ε) * ((hockeyStick ε P Q).toReal - 1 + Real.exp ε) := by
  have hfin : hockeyStick ε P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one ε)
  have e : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  have hreal : ∀ S, MeasurableSet S →
      P.real S ≤ Real.exp ε * Q.real S + (hockeyStick ε P Q).toReal := by
    intro S hS
    have h := apply_le_hockeyStick ε P Q hS
    have h' := ENNReal.toReal_mono (by finiteness) h
    rwa [ENNReal.toReal_add (by finiteness) hfin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at h'
  have h1 := hreal univ MeasurableSet.univ
  simp only [probReal_univ, mul_one] at h1
  have hnn : 0 ≤ Real.exp (-ε) * ((hockeyStick ε P Q).toReal - 1 + Real.exp ε) :=
    mul_nonneg (Real.exp_pos _).le (by linarith)
  refine ENNReal.toReal_le_of_le_ofReal hnn ?_
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := hreal Sᶜ hS.compl
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at hc
  have hm := mul_le_mul_of_nonneg_left hc (Real.exp_pos (-ε)).le
  linear_combination hm - Q.real S * e

/-- **Reversal** of the hockey-stick divergence for probability measures. -/
private lemma hockeyStick_reverse {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ε : ℝ) :
    (hockeyStick ε P Q).toReal
      = 1 - Real.exp ε + Real.exp ε * (hockeyStick (-ε) Q P).toReal := by
  have h1 := hockeyStick_reverse_le (P := P) (Q := Q) ε
  have h2 := hockeyStick_reverse_le (P := Q) (Q := P) (-ε)
  rw [neg_neg] at h2
  have e : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ε).le
  apply le_antisymm
  · linear_combination h2 + e
  · linear_combination hm + ((hockeyStick ε P Q).toReal - 1 + Real.exp ε) * e

private lemma hockeyStick_ne_top {P Q : Measure Ω} [IsProbabilityMeasure P] (ε : ℝ) :
    hockeyStick ε P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one ε)

/-- The reversal turns a bound at `-ε` for the reversed pairs into a bound at `ε`. -/
lemma hockeyStick_le_of_reverse {Ω' : Type*} [MeasurableSpace Ω'] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {P' Q' : Measure Ω'}
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] {ε : ℝ}
    (h : hockeyStick (-ε) Q P ≤ hockeyStick (-ε) Q' P') :
    hockeyStick ε P Q ≤ hockeyStick ε P' Q' := by
  rw [← ENNReal.toReal_le_toReal (hockeyStick_ne_top _) (hockeyStick_ne_top _)] at h ⊢
  rw [hockeyStick_reverse, hockeyStick_reverse (P := P')]
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos ε).le
  linarith

private lemma hockeyStick_lt_of_reverse {Ω' : Type*} [MeasurableSpace Ω'] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {P' Q' : Measure Ω'}
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] {ε : ℝ}
    (h : hockeyStick (-ε) Q P < hockeyStick (-ε) Q' P') :
    hockeyStick ε P Q < hockeyStick ε P' Q' := by
  rw [← ENNReal.toReal_lt_toReal (hockeyStick_ne_top _) (hockeyStick_ne_top _)] at h ⊢
  rw [hockeyStick_reverse, hockeyStick_reverse (P := P')]
  have := mul_lt_mul_of_pos_left h (Real.exp_pos ε)
  linarith

end General

/-! ### Densities of the mixtures -/

section Density

/-- The density of the standard Gaussian moved by `v`. -/
private noncomputable def gE (v x : E) : ℝ := Real.exp (inner ℝ v x - ‖v‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] in
private lemma measurable_gE [SecondCountableTopology E] (v : E) : Measurable (gE v) := by
  unfold gE; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_gE (v : E) : Continuous (gE v) := by
  unfold gE; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gE_pos (v x : E) : 0 < gE v x := Real.exp_pos _

/-- **Cameron–Martin** for the standard Gaussian. -/
private lemma stdGaussian_map_add' (v : E) :
    (stdGaussian E).map (fun x => v + x)
      = (stdGaussian E).withDensity fun x => ENNReal.ofReal (gE v x) := by
  set b := stdOrthonormalBasis ℝ E
  set w : Fin (Module.finrank ℝ E) → ℝ := fun i => inner ℝ (b i) v with hw
  set T : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x => ∑ i, x i • b i with hT
  have hTm : Measurable T := by fun_prop
  have hstd : stdGaussian E = (stdPi _).map T := rfl
  have hv : v = ∑ i, w i • b i := (b.sum_repr' v).symm
  have hshift : (stdPi (Fin (Module.finrank ℝ E))).map (fun x => w + x)
      = (stdPi _).withDensity fun x => ENNReal.ofReal (Real.exp (expo w x)) := by
    rw [← pi_gaussian_eq_withDensity]
    have h := Measure.pi_map_pi (μ := fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)
      (f := fun i y => w i + y) fun i => (measurable_const_add (w i)).aemeasurable
    simp_rw [gaussianReal_map_const_add, zero_add] at h
    exact h
  have hexpo : ∀ x, Real.exp (expo w x) = gE v (T x) := by
    intro x
    have h1 : inner ℝ v (T x) = ∑ i, w i * x i := by
      rw [hT]; simp only [inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => by rw [hw, real_inner_comm, mul_comm]
    have h2 : ‖v‖ ^ 2 = ∑ i, w i ^ 2 := (b.sum_sq_inner_right v).symm
    rw [gE, h1, h2, expo, Finset.sum_sub_distrib, Finset.sum_div]
  have hcomp : (fun x => v + x) ∘ T = T ∘ fun x => w + x := by
    funext x
    simp only [Function.comp_apply, hT, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hv]
  rw [hstd, Measure.map_map (by fun_prop) hTm, hcomp,
    ← Measure.map_map hTm (by fun_prop), hshift]
  ext S hS
  rw [Measure.map_apply hTm hS, withDensity_apply _ (hTm hS), withDensity_apply _ hS,
    setLIntegral_map hS (measurable_gE v).ennreal_ofReal hTm]
  simp_rw [hexpo]

private lemma integral_mul_gE (v : E) {f : E → ℝ} (hf : Measurable f) :
    ∫ x, f x * gE v x ∂(stdGaussian E) = ∫ x, f (v + x) ∂(stdGaussian E) := by
  rw [← integral_map (φ := fun x => v + x) (by fun_prop) hf.aestronglyMeasurable,
    stdGaussian_map_add', integral_withDensity_eq_integral_toReal_smul
      (measurable_gE v).ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (gE_pos v x).le, smul_eq_mul, mul_comm]

private lemma integrable_gE (v : E) : Integrable (gE v) (stdGaussian E) := by
  refine ⟨(measurable_gE v).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (gE_pos v x).le),
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← stdGaussian_map_add']
  exact measure_lt_top _ _

omit [BorelSpace E] in
private lemma isoGaussian_one : isoGaussian E ((1 : ℝ≥0) : ℝ) = stdGaussian E := by
  simp [isoGaussian]

/-- The law of `⟪e, x⟫` for a unit vector `e`. -/
private lemma integral_inner_unit {e : E} (he : ‖e‖ = 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f (inner ℝ e x) ∂(stdGaussian E) = ∫ y, f y ∂(gaussianReal 0 1) := by
  have h := isoGaussian_map_inner (E := E) 1 he
  rw [isoGaussian_one, one_pow] at h
  rw [← h, integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- The density of the mixture. -/
private noncomputable def mixE (q : ℝ) (v x : E) : ℝ := (1 - q) + q * gE v x

private lemma measurable_mixE (q : ℝ) (v : E) : Measurable (mixE q v) := by
  unfold mixE; exact ((measurable_gE v).const_mul q).const_add _

private lemma integrable_mixE (q : ℝ) (v : E) : Integrable (mixE q v) (stdGaussian E) := by
  unfold mixE; exact (integrable_const _).add ((integrable_gE v).const_mul q)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mixE_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v x : E) : 0 ≤ mixE q v x :=
  add_nonneg (by linarith) (mul_nonneg hq0 (gE_pos v x).le)

private lemma mixStep_eq_withDensity {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : E) :
    mixStep (ENNReal.ofReal q) 1 v
      = (stdGaussian E).withDensity fun x => ENNReal.ofReal (mixE q v x) := by
  have h : (fun x => ENNReal.ofReal (mixE q v x))
      = (fun _ => ENNReal.ofReal (1 - q))
        + ENNReal.ofReal q • fun x => ENNReal.ofReal (gE v x) := by
    funext x
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hq0,
      ← ENNReal.ofReal_add (by linarith) (mul_nonneg hq0 (gE_pos v x).le), mixE]
  rw [mixStep, isoGaussian_one, mix, h, withDensity_add_left measurable_const, withDensity_const,
    withDensity_smul _ (measurable_gE v).ennreal_ofReal, stdGaussian_map_add',
    ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]

/-- The divergence of two mixtures as a real integral. -/
private lemma hockeyStick_mixStep_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v v' : E) (ε : ℝ) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v')
      = ENNReal.ofReal (∫ x, max (mixE q v x - Real.exp ε * mixE q v' x) 0 ∂(stdGaussian E)) := by
  rw [mixStep_eq_withDensity hq0 hq1, mixStep_eq_withDensity hq0 hq1,
    hockeyStick_densities (measurable_mixE q v) (measurable_mixE q v') (mixE_nonneg hq0 hq1 v')
      (integrable_mixE q v')]
  have hi : Integrable (fun x => max (mixE q v x - Real.exp ε * mixE q v' x) 0) (stdGaussian E) :=
    ((integrable_mixE q v).sub ((integrable_mixE q v').const_mul _)).pos_part
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => le_max_right _ _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mixE_smul (q a : ℝ) {e : E} (he : ‖e‖ = 1) (x : E) :
    mixE q (a • e) x = mixDens q a (inner ℝ e x) := by
  rw [mixE, gE, mixDens, real_inner_smul_left, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

lemma measurable_mixDens (q a : ℝ) : Measurable (mixDens q a) := by
  unfold mixDens; fun_prop

/-- The divergence of the line pair. -/
private lemma hockeyStick_smul_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b : ℝ) {e : E}
    (he : ‖e‖ = 1) (ε : ℝ) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (a • e)) (mixStep (ENNReal.ofReal q) 1 (b • e))
      = ENNReal.ofReal
          (∫ y, max (mixDens q a y - Real.exp ε * mixDens q b y) 0 ∂(gaussianReal 0 1)) := by
  rw [hockeyStick_mixStep_eq hq0 hq1]
  simp_rw [mixE_smul q _ he]
  have h := integral_inner_unit he
    (f := fun y => max (mixDens q a y - Real.exp ε * mixDens q b y) 0)
    (((measurable_mixDens q a).sub ((measurable_mixDens q b).const_mul _)).max measurable_const)
  rw [h]

lemma hockeyStick_line_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b ε : ℝ) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 a) (mixStep (ENNReal.ofReal q) 1 b)
      = ENNReal.ofReal
          (∫ y, max (mixDens q a y - Real.exp ε * mixDens q b y) 0 ∂(gaussianReal 0 1)) := by
  have h := hockeyStick_smul_eq (E := ℝ) hq0 hq1 a b (e := 1) (by simp) ε
  simpa using h

end Density

end TwoMix

open TwoMix

set_option linter.unusedSectionVars false in
theorem mixStep_isProbabilityMeasure {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) (v : E) :
    IsProbabilityMeasure (mixStep q σ v) := by
  have : IsProbabilityMeasure ((isoGaussian E σ).map fun x => v + x) := inferInstance
  exact mix_isProbabilityMeasure q hq _ _

/-- The pair in the direction of a unit vector `e` of `E` has the divergence of the line pair. -/
theorem hockeyStick_mixStep_smul {q : ℝ≥0∞} (hq : q ≤ 1) (a b : ℝ) {e : E} (he : ‖e‖ = 1)
    (ε : ℝ) :
    hockeyStick ε (mixStep q 1 (a • e)) (mixStep q 1 (b • e))
      = hockeyStick ε (mixStep q 1 a) (mixStep q 1 b) := by
  have hqt : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hq1 : q.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
  rw [← ENNReal.ofReal_toReal hqt, hockeyStick_smul_eq ENNReal.toReal_nonneg hq1 a b he,
    hockeyStick_line_eq ENNReal.toReal_nonneg hq1]

/-! ### The symmetrised pair -/

lemma TwoMix.lintegral_prod_count_bool {N : Measure ℝ} [SFinite N] {f : ℝ × Bool → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂(N.prod Measure.count) = ∫⁻ x, (f (x, true) + f (x, false)) ∂N := by
  rw [lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_count, tsum_fintype, Fintype.sum_bool]

private lemma measurable_symDens (q a b : ℝ) : Measurable (symDens q a b) := by
  unfold symDens
  have h2 : MeasurableSet {z : ℝ × Bool | z.2 = true} := measurable_snd (measurableSet_singleton _)
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (Measurable.ite h2 ((measurable_mixDens q a).comp measurable_fst)
      ((measurable_mixDens q b).comp measurable_fst))
    (Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter h2)
      measurable_const measurable_const)

private lemma symDens_true (q a b x : ℝ) : symDens q a b (x, true)
    = if (a + b) / 2 < x then mixDens q a x else if -((a + b) / 2) < x then 1 - q else 0 := by
  simp [symDens]

private lemma symDens_false (q a b x : ℝ) : symDens q a b (x, false)
    = if (a + b) / 2 < x then mixDens q b x else 0 := by
  simp [symDens]

/-- The exchange of the two copies of the line above the midpoint `m`. -/
private noncomputable def swapCopy (m : ℝ) (z : ℝ × Bool) : ℝ × Bool :=
  if m < z.1 then (z.1, !z.2) else z

private lemma measurable_swapCopy (m : ℝ) : Measurable (swapCopy m) := by
  unfold swapCopy
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_fst.prodMk ((measurable_of_finite _).comp measurable_snd)) measurable_id

/-- The exchange of the copies maps one law of the pair to the other one. -/
private lemma symPair_preimage_swapCopy (q a b : ℝ) {S : Set (ℝ × Bool)} (hS : MeasurableSet S) :
    symPair q b a (swapCopy ((a + b) / 2) ⁻¹' S) = symPair q a b S := by
  classical
  have hS' := measurable_swapCopy ((a + b) / 2) hS
  have hm : ∀ a b, Measurable fun z => ENNReal.ofReal (symDens q a b z) := fun a b =>
    (measurable_symDens q a b).ennreal_ofReal
  rw [symPair, symPair, withDensity_apply _ hS, withDensity_apply _ hS', ← lintegral_indicator hS,
    ← lintegral_indicator hS', lintegral_prod_count_bool ((hm b a).indicator hS'),
    lintegral_prod_count_bool ((hm a b).indicator hS)]
  refine lintegral_congr fun x => ?_
  by_cases hx : (a + b) / 2 < x
  · have hx' : (b + a) / 2 < x := by rwa [add_comm b a]
    have e1 : swapCopy ((a + b) / 2) (x, true) = (x, false) := by simp [swapCopy, hx]
    have e2 : swapCopy ((a + b) / 2) (x, false) = (x, true) := by simp [swapCopy, hx]
    simp only [indicator_apply, mem_preimage, e1, e2, symDens_true, symDens_false, hx, hx',
      ite_true]
    rw [add_comm]
  · have hx' : ¬ (b + a) / 2 < x := by rwa [add_comm b a]
    have e : ∀ i, swapCopy ((a + b) / 2) (x, i) = (x, i) := fun i => by simp [swapCopy, hx]
    simp only [indicator_apply, mem_preimage, e, symDens_true, symDens_false, hx, ite_false,
      add_comm b a]

private lemma hockeyStick_symPair_swap_le (q a b ε : ℝ) :
    hockeyStick ε (symPair q a b) (symPair q b a)
      ≤ hockeyStick ε (symPair q b a) (symPair q a b) := by
  refine iSup₂_le fun S hS => ?_
  have h1 := symPair_preimage_swapCopy q a b hS
  have h2 := symPair_preimage_swapCopy q b a hS
  rw [add_comm b a] at h2
  rw [← h1, ← h2]
  exact le_iSup₂ (f := fun (S : Set (ℝ × Bool)) (_ : MeasurableSet S) =>
    symPair q b a S - ENNReal.ofReal (Real.exp ε) * symPair q a b S)
    (swapCopy ((a + b) / 2) ⁻¹' S) (measurable_swapCopy _ hS)

/-- The symmetrised pair has the same divergence in both directions. -/
theorem hockeyStick_symPair_swap (q a b ε : ℝ) :
    hockeyStick ε (symPair q a b) (symPair q b a) = hockeyStick ε (symPair q b a) (symPair q a b) :=
  le_antisymm (hockeyStick_symPair_swap_le q a b ε) (hockeyStick_symPair_swap_le q b a ε)

lemma TwoMix.mixDens_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a x : ℝ) :
    0 ≤ mixDens q a x :=
  add_nonneg (by linarith) (mul_nonneg hq0 (Real.exp_pos _).le)

lemma TwoMix.integrable_mixDens (q a : ℝ) : Integrable (mixDens q a) (gaussianReal 0 1) :=
  (integrable_const _).add ((integrable_gstep a).const_mul q)

/-- The mass of a half line under the mixture density. -/
lemma TwoMix.lintegral_mixDens_Ioi {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a m : ℝ) :
    ∫⁻ x in Ioi m, ENNReal.ofReal (mixDens q a x) ∂(gaussianReal 0 1)
      = ENNReal.ofReal ((1 - q) * Phi (-m) + q * Phi (a - m)) := by
  have h : ∀ x, ENNReal.ofReal (mixDens q a x) = ENNReal.ofReal (1 - q)
      + ENNReal.ofReal q * ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2)) := fun x => by
    rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (by linarith)
      (mul_nonneg hq0 (Real.exp_pos _).le), mixDens]
  simp_rw [h]
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop), setLIntegral_const,
    ← withDensity_apply _ measurableSet_Ioi, ← gaussianReal_eq_withDensity,
    ← ofReal_measureReal, ← ofReal_measureReal, gaussianReal_real_Ioi, gaussianReal_real_Ioi,
    zero_sub, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hq0,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (Phi_pos _).le)
      (mul_nonneg hq0 (Phi_pos _).le)]

private lemma symPair_univ {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hab : 0 ≤ a + b) :
    symPair q a b univ = 1 := by
  set m := (a + b) / 2 with hm
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hq1' : 0 ≤ 1 - q := by linarith
  have hpt : ∀ x,
      ENNReal.ofReal (symDens q a b (x, true)) + ENNReal.ofReal (symDens q a b (x, false))
      = (Ioi m).indicator (fun x => ENNReal.ofReal (mixDens q a x)) x
        + (Ioi m).indicator (fun x => ENNReal.ofReal (mixDens q b x)) x
        + (Ioc (-m) m).indicator (fun _ => ENNReal.ofReal (1 - q)) x := by
    intro x
    rw [symDens_true, symDens_false, ← hm]
    by_cases hx : m < x
    · simp [indicator, hx, not_le.2 hx]
    · by_cases hx' : -m < x
      · simp [indicator, hx, hx', not_lt.1 hx]
      · simp [indicator, hx, hx']
  have hIoc : (gaussianReal 0 1).real (Ioc (-m) m) = Phi m - Phi (-m) := by
    have h := measureReal_sdiff (μ := gaussianReal 0 1) (Ioi_subset_Ioi (by linarith : -m ≤ m))
      measurableSet_Ioi
    rw [Ioi_sdiff_Ioi, gaussianReal_real_Ioi, gaussianReal_real_Ioi] at h
    simpa using h
  rw [symPair, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_prod_count_bool (measurable_symDens q a b).ennreal_ofReal]
  simp_rw [hpt]
  have hma := ((measurable_mixDens q a).ennreal_ofReal).indicator (measurableSet_Ioi (a := m))
  have hmb := ((measurable_mixDens q b).ennreal_ofReal).indicator (measurableSet_Ioi (a := m))
  rw [lintegral_add_left (by exact hma.add hmb), lintegral_add_left hma,
    lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioi,
    lintegral_indicator measurableSet_Ioc,
    lintegral_mixDens_Ioi hq0 hq1, lintegral_mixDens_Ioi hq0 hq1, setLIntegral_const,
    ← ofReal_measureReal, hIoc, ← ENNReal.ofReal_mul hq1']
  have h1 := Phi_neg m
  have h2 : Phi (b - m) = 1 - Phi (a - m) := by
    rw [← Phi_neg]; congr 1; rw [hm]; ring
  have p1 := (Phi_pos (-m)).le
  have p2 := (Phi_pos (a - m)).le
  have p3 := (Phi_pos (b - m)).le
  have p4 : 0 ≤ Phi m - Phi (-m) := sub_nonneg.2 (Phi_strictMono.monotone (by linarith))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  congr 1
  rw [h2, h1]; ring

theorem symPair_isProbabilityMeasure {q s c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hcs : c ≤ 2 * s) :
    IsProbabilityMeasure (symPair q s (s - c)) ∧ IsProbabilityMeasure (symPair q (s - c) s) := by
  have _ := hc
  exact ⟨⟨symPair_univ hq0 hq1 (by linarith)⟩, ⟨symPair_univ hq0 hq1 (by linarith)⟩⟩

/-- The two mixture densities cross at the midpoint of the shifts. -/
lemma TwoMix.mixDens_le_mixDens {q a b : ℝ} (hq0 : 0 ≤ q) {x : ℝ}
    (h : 0 ≤ (b - a) * (x - (a + b) / 2)) : mixDens q a x ≤ mixDens q b x := by
  have h1 : a * x - a ^ 2 / 2 ≤ b * x - b ^ 2 / 2 := by linear_combination h
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hq0
  unfold mixDens
  linarith

/-- For `ε ≥ 0` the symmetrised pair has the divergence of the line pair. -/
theorem hockeyStick_symPair {q s c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hcs : c ≤ 2 * s) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (symPair q s (s - c)) (symPair q (s - c) s)
      = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 s) (mixStep (ENNReal.ofReal q) 1 (s - c)) := by
  have ht : 1 ≤ Real.exp ε := Real.one_le_exp hε
  set t := Real.exp ε with ht'
  have hnn : ∀ z, 0 ≤ symDens q (s - c) s z := by
    intro z
    unfold symDens
    split_ifs
    exacts [mixDens_nonneg hq0 hq1 _ _, mixDens_nonneg hq0 hq1 _ _, by linarith, le_rfl]
  have hint : Integrable (symDens q (s - c) s) ((gaussianReal 0 1).prod Measure.count) := by
    refine ⟨(measurable_symDens _ _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ]
    change symPair q (s - c) s univ < ∞
    rw [symPair_univ hq0 hq1 (by linarith)]
    exact ENNReal.one_lt_top
  rw [symPair, symPair, hockeyStick_densities (measurable_symDens _ _ _) (measurable_symDens _ _ _)
    hnn hint, lintegral_prod_count_bool (f := fun z => ENNReal.ofReal
      (symDens q s (s - c) z - Real.exp ε * symDens q (s - c) s z))
      ((measurable_symDens _ _ _).sub ((measurable_symDens _ _ _).const_mul _)).ennreal_ofReal,
    hockeyStick_line_eq hq0 hq1]
  have hi : Integrable (fun x => max (mixDens q s x - Real.exp ε * mixDens q (s - c) x) 0)
      (gaussianReal 0 1) :=
    ((integrable_mixDens q s).sub ((integrable_mixDens q (s - c)).const_mul _)).pos_part
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => le_max_right _ _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, symDens_true, symDens_true,
    symDens_false, symDens_false, add_comm (s - c) s, ← ht']
  have hA := mixDens_nonneg hq0 hq1 s x
  have hB := mixDens_nonneg hq0 hq1 (s - c) x
  by_cases hx : (s + (s - c)) / 2 < x
  · -- above the midpoint: the copy `false` gives `0`
    have hle : mixDens q (s - c) x ≤ mixDens q s x := mixDens_le_mixDens hq0 (by nlinarith)
    simp only [ite_eq_left hx]
    rw [ENNReal.ofReal_of_nonpos (p := mixDens q (s - c) x - t * mixDens q s x) (by nlinarith),
      add_zero]
  · -- below the midpoint: both sides are `0`
    have hle : mixDens q s x ≤ mixDens q (s - c) x := mixDens_le_mixDens hq0 (by nlinarith)
    simp only [ite_eq_right hx]
    rw [ENNReal.ofReal_of_nonpos (p := mixDens q s x - t * mixDens q (s - c) x) (by nlinarith)]
    split_ifs
    · rw [ENNReal.ofReal_of_nonpos (by nlinarith), ENNReal.ofReal_of_nonpos (by simp), add_zero]
    · simp

/-- For `ε ≤ 0` the symmetrised pair has the divergence of the line pair in the other order. -/
theorem hockeyStick_symPair_of_nonpos {q s c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hcs : c ≤ 2 * s) {ε : ℝ} (hε : ε ≤ 0) :
    hockeyStick ε (symPair q s (s - c)) (symPair q (s - c) s)
      = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (s - c)) (mixStep (ENNReal.ofReal q) 1 s) := by
  obtain ⟨i1, i2⟩ := symPair_isProbabilityMeasure hq0 hq1 hc hcs
  have hq : ENNReal.ofReal q ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hq1
  have i3 := mixStep_isProbabilityMeasure hq 1 s
  have i4 := mixStep_isProbabilityMeasure hq 1 (s - c)
  -- reverse both sides, then use the case `-ε ≥ 0`
  have h := hockeyStick_symPair hq0 hq1 hc hcs (neg_nonneg.2 hε)
  rw [hockeyStick_symPair_swap] at h
  exact le_antisymm (hockeyStick_le_of_reverse h.le) (hockeyStick_le_of_reverse h.ge)

/-! ### The Gaussian price with two weights -/

section Price

/-- `∫ (α e^{ρ y - ρ²/2} - β)₊` under the standard normal law. -/
private noncomputable def price (α β ρ : ℝ) : ℝ :=
  ∫ y, max (α * Real.exp (ρ * y - ρ ^ 2 / 2) - β) 0 ∂(gaussianReal 0 1)

private lemma price_eq {α : ℝ} (hα : 0 < α) (β ρ : ℝ) :
    price α β ρ = α * gaussCall ρ (β / α) := by
  rw [price, gaussCall, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [mul_max_of_nonneg _ _ hα.le, mul_zero, mul_sub, mul_div_cancel₀ _ hα.ne']

/-- The strict monotonicity of the price, with the shift `0` included. -/
private lemma gaussCall_zero_lt {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) :
    gaussCall 0 k < gaussCall μ k := by
  have h1 := gaussCall_strictMono hk (half_pos hμ) (half_lt_self hμ)
  have h0 : gaussCall 0 k = max (1 - k) 0 := by simp [gaussCall]
  have h2 : 1 - k ≤ gaussCall (μ / 2) k := by
    have hi : Integrable (fun y => gstep (μ / 2) y - k) (gaussianReal 0 1) :=
      (integrable_gstep _).sub (integrable_const _)
    calc 1 - k = ∫ y, (gstep (μ / 2) y - k) ∂(gaussianReal 0 1) := by
          rw [integral_sub (integrable_gstep _) (integrable_const _), integral_gstep]; simp
      _ ≤ _ := integral_mono hi hi.pos_part fun y => le_max_left _ _
  rw [h0]
  exact (max_le h2 (gaussCall_nonneg _ _)).trans_lt h1

private lemma price_lt {α β ρ ρ' : ℝ} (hα : 0 < α) (hβ : 0 < β) (h0 : 0 ≤ ρ) (h : ρ < ρ') :
    price α β ρ < price α β ρ' := by
  rw [price_eq hα, price_eq hα]
  refine mul_lt_mul_of_pos_left ?_ hα
  rcases h0.eq_or_lt with rfl | h0
  · exact gaussCall_zero_lt (div_pos hβ hα) h
  · exact gaussCall_strictMono (div_pos hβ hα) h0 h

private lemma price_mono {α β ρ ρ' : ℝ} (hα : 0 ≤ α) (hβ : α = 0 ∨ 0 < β) (h0 : 0 ≤ ρ)
    (h : ρ ≤ ρ') : price α β ρ ≤ price α β ρ' := by
  rcases hα.eq_or_lt with rfl | hα
  · simp [price]
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (price_lt hα (hβ.resolve_left hα.ne') h0 h).le

/-- The price for one shift of `E` depends only on the norm. -/
private lemma integral_one_shift (α β : ℝ) (v : E) :
    ∫ x, max (α * gE v x - β) 0 ∂(stdGaussian E) = price α β ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gE, price]
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have he : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    rw [price, ← integral_inner_unit he (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gE]
    rw [real_inner_smul_left, mul_inv_cancel_left₀ hn]

/-- The price for two shifts depends only on the norm of the difference. -/
private lemma integral_two_shift (α β : ℝ) (v v' : E) :
    ∫ x, max (α * gE v x - β * gE v' x) 0 ∂(stdGaussian E) = price α β ‖v - v'‖ := by
  have hm : Measurable fun x => max (α * (gE v x / gE v' x) - β) 0 :=
    ((((measurable_gE v).div (measurable_gE v')).const_mul α).sub_const β).max measurable_const
  rw [← integral_one_shift, ← sub_add_cancel v v']
  have h := integral_mul_gE v' hm
  have h1 : ∀ x, max (α * (gE v x / gE v' x) - β) 0 * gE v' x
      = max (α * gE v x - β * gE v' x) 0 := by
    intro x
    have := gE_pos v' x
    rw [max_mul_of_nonneg _ _ this.le, zero_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ this.ne']
  have h2 : ∀ x, gE v (v' + x) / gE v' (v' + x) = gE (v - v') x := by
    intro x
    rw [gE, gE, gE, ← Real.exp_sub]
    congr 1
    rw [inner_add_right, inner_add_right, inner_sub_left, norm_sub_sq_real,
      real_inner_self_eq_norm_sq]
    ring
  simp_rw [h1, h2] at h
  rw [sub_add_cancel, h]

end Price

/-! ### The comparison for `t ≥ 1` -/

section Core

open Filter

/-- `∫ (φ_v - t φ_{v'} - κ φ_0)₊`. -/
private noncomputable def twoCall (t κ : ℝ) (v v' : E) : ℝ :=
  ∫ x, max (gE v x - t * gE v' x - κ) 0 ∂(stdGaussian E)

private lemma integrable_two (α β : ℝ) (v v' : E) :
    Integrable (fun x => max (α * gE v x - β * gE v' x) 0) (stdGaussian E) :=
  (((integrable_gE v).const_mul α).sub ((integrable_gE v').const_mul β)).pos_part

private lemma integrable_one (α β : ℝ) (v : E) :
    Integrable (fun x => max (α * gE v x - β) 0) (stdGaussian E) :=
  (((integrable_gE v).const_mul α).sub (integrable_const β)).pos_part

private lemma integrable_twoCall (t κ : ℝ) (v v' : E) :
    Integrable (fun x => max (gE v x - t * gE v' x - κ) 0) (stdGaussian E) :=
  (((integrable_gE v).sub ((integrable_gE v').const_mul t)).sub (integrable_const κ)).pos_part

private lemma price_add_price (l t κ : ℝ) (v v' : E) :
    price l t ‖v - v'‖ + price (1 - l) κ ‖v‖
      = ∫ x, (max (l * gE v x - t * gE v' x) 0 + max ((1 - l) * gE v x - κ) 0)
          ∂(stdGaussian E) := by
  rw [integral_add (integrable_two l t v v') (integrable_one _ _ _), integral_two_shift,
    integral_one_shift]

/-- The split of the positive part with the weight `l`. -/
private lemma split_le (l t κ y z : ℝ) :
    max (y - t * z - κ) 0 ≤ max (l * y - t * z) 0 + max ((1 - l) * y - κ) 0 := by
  have h1 := le_max_left (l * y - t * z) 0
  have h2 := le_max_right (l * y - t * z) 0
  have h3 := le_max_left ((1 - l) * y - κ) 0
  have h4 := le_max_right ((1 - l) * y - κ) 0
  exact max_le (by linarith) (by linarith)

private lemma twoCall_le (l t κ : ℝ) (v v' : E) :
    twoCall t κ v v' ≤ price l t ‖v - v'‖ + price (1 - l) κ ‖v‖ := by
  rw [price_add_price]
  exact integral_mono (integrable_twoCall t κ v v')
    ((integrable_two l t v v').add (integrable_one _ _ _)) fun x => split_le _ _ _ _ _

/-- On the line, the three sets in the split are the same half line for one weight `l`. -/
private lemma exists_weight {s c t κ : ℝ} (hc : 0 < c) (hs : 0 < s) (ht : 1 ≤ t) (hκ : 0 ≤ κ) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ (l < 1 ↔ 0 < κ) ∧
      twoCall t κ s (s - c) = price l t c + price (1 - l) κ s := by
  -- the ratios to the density of the shift `s`
  set r : ℝ → ℝ := fun x => t * Real.exp (-(c * x) + (s ^ 2 - (s - c) ^ 2) / 2) with hr
  set r' : ℝ → ℝ := fun x => κ * Real.exp (-(s * x) + s ^ 2 / 2) with hr'
  have hcont : Continuous fun x => r x + r' x := by simp only [hr, hr']; fun_prop
  have hlim : Tendsto (fun x => r x + r' x) atTop (nhds (t * 0 + κ * 0)) := by
    have h : ∀ a b : ℝ, 0 < a → Tendsto (fun x => Real.exp (-(a * x) + b)) atTop (nhds 0) :=
      fun a b ha => Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)))
    exact ((h c _ hc).const_mul t).add ((h s _ hs).const_mul κ)
  rw [mul_zero, mul_zero, add_zero] at hlim
  obtain ⟨X, hX, hXm⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (eventually_ge_atTop (s - c / 2))).exists
  have hm : 1 ≤ r (s - c / 2) + r' (s - c / 2) := by
    have h1 : r (s - c / 2) = t := by
      simp only [hr]
      rw [show -(c * (s - c / 2)) + (s ^ 2 - (s - c) ^ 2) / 2 = 0 by ring]; simp
    have h2 : 0 ≤ r' (s - c / 2) := mul_nonneg hκ (Real.exp_pos _).le
    linarith
  obtain ⟨x₀, -, hx₀⟩ := intermediate_value_Icc' hXm hcont.continuousOn ⟨hX.le, hm⟩
  simp only at hx₀
  have hl0 : 0 < r x₀ := mul_pos (by linarith) (Real.exp_pos _)
  have hr'0 : 0 ≤ r' x₀ := mul_nonneg hκ (Real.exp_pos _).le
  have hκiff : 0 < r' x₀ ↔ 0 < κ := mul_pos_iff_of_pos_right (Real.exp_pos _)
  refine ⟨r x₀, hl0, by linarith, ?_, ?_⟩
  · rw [← hκiff]; constructor <;> intro h <;> linarith
  have hn1 : ‖s - (s - c)‖ = c := by rw [sub_sub_cancel, Real.norm_of_nonneg hc.le]
  have hn2 : ‖s‖ = s := Real.norm_of_nonneg hs.le
  have h := price_add_price (r x₀) t κ s (s - c)
  rw [hn1, hn2] at h
  rw [h, twoCall]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  -- the two densities in terms of the ratios
  have e1 : t * gE (s - c) x = r x * gE s x := by
    simp only [hr, gE, mul_assoc, ← Real.exp_add, Real.norm_eq_abs, sq_abs]
    congr 2
    simp
    ring
  have e2 : κ = r' x * gE s x := by
    simp only [hr', gE, mul_assoc, ← Real.exp_add, Real.norm_eq_abs, sq_abs]
    have : -(s * x) + s ^ 2 / 2 + (inner ℝ s x - s ^ 2 / 2) = 0 := by simp; ring
    rw [this, Real.exp_zero, mul_one]
  have hg := gE_pos s x
  have hrx : 1 - r x₀ = r' x₀ := by linarith
  have ht0 : 0 < t := by linarith
  rw [hrx, e1]
  nth_rewrite 1 [e2]
  nth_rewrite 1 [e2]
  have f1 : gE s x - r x * gE s x - r' x * gE s x
      = (r x₀ - r x) * gE s x + (r' x₀ - r' x) * gE s x := by
    linear_combination (-gE s x) * hx₀
  rw [f1, ← sub_mul, ← sub_mul]
  rcases le_total x₀ x with hx | hx
  · have g1 : r x ≤ r x₀ := by simp only [hr]; gcongr
    have g2 : r' x ≤ r' x₀ := by simp only [hr']; gcongr
    have k1 := mul_nonneg (sub_nonneg.2 g1) hg.le
    have k2 := mul_nonneg (sub_nonneg.2 g2) hg.le
    rw [max_eq_left k1, max_eq_left k2, max_eq_left (add_nonneg k1 k2)]
  · have g1 : r x₀ ≤ r x := by simp only [hr]; gcongr
    have g2 : r' x₀ ≤ r' x := by simp only [hr']; gcongr
    have k1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 g1) hg.le
    have k2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 g2) hg.le
    rw [max_eq_right k1, max_eq_right k2, max_eq_right (add_nonpos k1 k2), add_zero]

/-- The line pair is the worst case for `t ≥ 1`. -/
private lemma twoCall_le_line {s c t κ : ℝ} (hc : 0 < c) (hs : 0 < s) (ht : 1 ≤ t) (hκ : 0 ≤ κ)
    {v v' : E} (hv : ‖v‖ ≤ s) (hvv : ‖v - v'‖ ≤ c) :
    twoCall t κ v v' ≤ twoCall t κ s (s - c) := by
  obtain ⟨l, hl0, hl1, hl, h⟩ := exists_weight hc hs ht hκ
  rw [h]
  refine (twoCall_le l t κ v v').trans (add_le_add ?_ ?_)
  · exact price_mono hl0.le (Or.inr (by linarith)) (norm_nonneg _) hvv
  · refine price_mono (by linarith) ?_ (norm_nonneg _) hv
    rcases hl1.eq_or_lt with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (hl.1 h1)

private lemma isOpenPos_stdGaussian : (stdGaussian E).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  set b := stdOrthonormalBasis ℝ E
  have hT : Continuous fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • b i := by fun_prop
  refine hT.isOpenPosMeasure_map fun v => ⟨fun i => inner ℝ (b i) v, b.sum_repr' v⟩

/-- If `v - v'` is not in the direction of `v`, the split is strict at some point. -/
private lemma twoCall_lt_split {l t κ : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (ht : 0 < t) (hκ : 0 < κ)
    {v v' : E} (hv : 0 < ‖v‖) (hvv : 0 < ‖v - v'‖) (h : ‖v‖ • (v - v') ≠ ‖v - v'‖ • v) :
    twoCall t κ v v' < price l t ‖v - v'‖ + price (1 - l) κ ‖v‖ := by
  have := isOpenPos_stdGaussian (E := E)
  set w := v - v' with hw
  have hlt : inner ℝ w v < ‖w‖ * ‖v‖ := inner_lt_norm_mul_iff_real.2 h
  -- along `u` the first bracket becomes positive and the second one becomes negative
  set u := ‖v‖ • w - ‖w‖ • v with hu
  have ha : 0 < inner ℝ w u := by
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    nlinarith
  have hb : inner ℝ v u < 0 := by
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm]
    nlinarith
  obtain ⟨N, hN1, hN2⟩ := (((tendsto_id.atTop_mul_const ha).eventually_gt_atTop
    (Real.log (t / l) + (‖v‖ ^ 2 - ‖v'‖ ^ 2) / 2)).and
    ((tendsto_id.atTop_mul_const_of_neg hb).eventually_lt_atBot
      (Real.log (κ / (1 - l)) + ‖v‖ ^ 2 / 2))).exists
  simp only [id_eq] at hN1 hN2
  have hl1' : 0 < 1 - l := by linarith
  have p1 : t * gE v' (N • u) < l * gE v (N • u) := by
    have h1 : t / l < Real.exp (N * inner ℝ w u - (‖v‖ ^ 2 - ‖v'‖ ^ 2) / 2) := by
      rw [← Real.log_lt_iff_lt_exp (div_pos ht hl0)]; linarith
    have h2 : gE v (N • u) = Real.exp (N * inner ℝ w u - (‖v‖ ^ 2 - ‖v'‖ ^ 2) / 2)
        * gE v' (N • u) := by
      rw [gE, gE, ← Real.exp_add, real_inner_smul_right, real_inner_smul_right, hw, inner_sub_left]
      congr 1; ring
    rw [div_lt_iff₀ hl0] at h1
    rw [h2, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (gE_pos _ _)
  have p2 : (1 - l) * gE v (N • u) < κ := by
    have h1 : Real.exp (N * inner ℝ v u - ‖v‖ ^ 2 / 2) < κ / (1 - l) := by
      rw [← Real.lt_log_iff_exp_lt (div_pos hκ hl1')]; linarith
    rw [lt_div_iff₀ hl1'] at h1
    rw [gE, real_inner_smul_right]
    linarith
  rw [price_add_price, ← sub_pos, twoCall, ← integral_sub
    (by exact (integrable_two l t v v').add (integrable_one _ _ _)) (integrable_twoCall t κ v v')]
  have c1 := continuous_gE v
  have c2 := continuous_gE v'
  refine integral_pos_of_integrable_nonneg_nonzero (x := N • u) (by fun_prop)
    (((integrable_two l t v v').add (integrable_one _ _ _)).sub (integrable_twoCall t κ v v'))
    (fun x => sub_nonneg.2 (split_le _ _ _ _ _)) ?_
  refine (sub_pos.2 ?_).ne'
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ l * gE v (N • u) - t * gE v' (N • u)),
    max_eq_right (by linarith : (1 - l) * gE v (N • u) - κ ≤ 0), add_zero]
  exact max_lt (by linarith) (by linarith)

/-- For `t > 1` and `κ > 0` only the aligned pairs reach the value of the line pair. -/
private lemma twoCall_lt_line {s c t κ : ℝ} (hc : 0 < c) (hs : 0 < s) (ht : 1 ≤ t) (hκ : 0 < κ)
    {v v' : E} (hv : ‖v‖ ≤ s) (hvv : ‖v - v'‖ ≤ c)
    (h : ¬(‖v‖ = s ∧ s • (v - v') = c • v)) :
    twoCall t κ v v' < twoCall t κ s (s - c) := by
  obtain ⟨l, hl0, -, hl, hline⟩ := exists_weight hc hs ht hκ.le
  have hl1 := hl.2 hκ
  have ht0 : 0 < t := by linarith
  have m1 := price_mono hl0.le (Or.inr ht0) (norm_nonneg _) hvv
  have m2 := price_mono (by linarith : 0 ≤ 1 - l) (Or.inr hκ) (norm_nonneg _) hv
  have hle := twoCall_le l t κ v v'
  rw [hline]
  rcases hv.lt_or_eq with h1 | h1
  · have := price_lt (by linarith : 0 < 1 - l) hκ (norm_nonneg _) h1
    linarith
  rcases hvv.lt_or_eq with h2 | h2
  · have := price_lt hl0 ht0 (norm_nonneg _) h2
    linarith
  have h3 := twoCall_lt_split hl0 hl1 ht0 hκ (v := v) (v' := v') (by linarith) (by linarith)
    (by rw [h1, h2]; exact fun h' => h ⟨h1, h'⟩)
  rwa [h1, h2] at h3

omit [BorelSpace E] in
/-- The price of the mixtures in terms of `twoCall`. -/
private lemma integral_mixE_eq {q t : ℝ} (hq0 : 0 < q) (v v' : E) :
    ∫ x, max (mixE q v x - t * mixE q v' x) 0 ∂(stdGaussian E)
      = q * twoCall t ((1 - q) * (t - 1) / q) v v' := by
  rw [twoCall, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [mul_max_of_nonneg _ _ hq0.le, mul_zero, mul_sub, mul_div_cancel₀ _ hq0.ne', mixE, mixE]
  congr 1
  ring

end Core

/-- **The line pair `(a, a - c)` is the worst case for `ε ≥ 0`.** There is no bound on `‖v'‖`. -/
lemma TwoMix.hockeyStick_mixStep_le_line {q a c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha : 0 < a)
    (hc : 0 < c) {v v' : E} (hv : ‖v‖ ≤ a) (hvv : ‖v - v'‖ ≤ c) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v')
      ≤ hockeyStick ε (mixStep (ENNReal.ofReal q) 1 a) (mixStep (ENNReal.ofReal q) 1 (a - c)) := by
  have ht : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [hockeyStick_mixStep_eq hq0 hq1, hockeyStick_mixStep_eq hq0 hq1]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hq0.eq_or_lt with rfl | hq0
  · simp [mixE]
  · rw [integral_mixE_eq hq0, integral_mixE_eq hq0]
    refine mul_le_mul_of_nonneg_left (twoCall_le_line hc ha ht ?_ hv hvv) hq0.le
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hq0.le

/-- The case `ε ≥ 0` of the domination. -/
private lemma hockeyStick_mixStep_le {q s c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hcs : c ≤ 2 * s) {v v' : E} (hv : ‖v‖ ≤ s) (hvv : ‖v - v'‖ ≤ c) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v')
      ≤ hockeyStick ε (symPair q s (s - c)) (symPair q (s - c) s) := by
  rw [hockeyStick_symPair hq0 hq1 hc hcs hε]
  exact hockeyStick_mixStep_le_line hq0 hq1 (by linarith) hc hv hvv hε

/-- The case `ε > 0` of the strict inequality. -/
private lemma hockeyStick_mixStep_lt {q s c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hcs : c ≤ 2 * s) {v v' : E} (hv : ‖v‖ ≤ s) (hvv : ‖v - v'‖ ≤ c)
    (h : ¬(‖v‖ = s ∧ s • (v - v') = c • v)) {ε : ℝ} (hε : 0 < ε) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v')
      < hockeyStick ε (symPair q s (s - c)) (symPair q (s - c) s) := by
  have ht : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  have hκ : 0 < (1 - q) * (Real.exp ε - 1) / q :=
    div_pos (mul_pos (by linarith) (by linarith)) hq0
  rw [hockeyStick_symPair hq0.le hq1.le hc hcs hε.le, hockeyStick_mixStep_eq hq0.le hq1.le,
    hockeyStick_mixStep_eq hq0.le hq1.le, integral_mixE_eq hq0, integral_mixE_eq hq0]
  have hlt := mul_lt_mul_of_pos_left (twoCall_lt_line hc (by linarith) ht.le hκ hv hvv h) hq0
  have h0 : 0 ≤ q * twoCall (Real.exp ε) ((1 - q) * (Real.exp ε - 1) / q) v v' :=
    mul_nonneg hq0.le (integral_nonneg fun _ => le_max_right _ _)
  exact (ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt hlt)).2 hlt

/-- **The symmetrised pair dominates the family.** -/
theorem dominates_mixStep {q s c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c) (hcs : c ≤ 2 * s)
    {v v' : E} (hv : ‖v‖ ≤ s) (hv' : ‖v'‖ ≤ s) (hvv : ‖v - v'‖ ≤ c) :
    Dominates (symPair q s (s - c)) (symPair q (s - c) s)
      (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v') := by
  intro ε
  rcases le_total 0 ε with hε | hε
  · exact hockeyStick_mixStep_le hq0 hq1 hc hcs hv hvv hε
  · -- reverse the pair and use the case `-ε ≥ 0` for `(v', v)`
    obtain ⟨i1, i2⟩ := symPair_isProbabilityMeasure hq0 hq1 hc hcs
    have hq : ENNReal.ofReal q ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hq1
    have i3 := mixStep_isProbabilityMeasure hq 1 v
    have i4 := mixStep_isProbabilityMeasure hq 1 v'
    refine hockeyStick_le_of_reverse ?_
    rw [← hockeyStick_symPair_swap]
    exact hockeyStick_mixStep_le hq0 hq1 hc hcs hv' (by rwa [norm_sub_rev]) (neg_nonneg.2 hε)

/-- **No pair of the family has the full profile of the symmetrised pair** if `c < 2 s`. -/
theorem mixStep_lt_sym {q s c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hcs : c < 2 * s)
    {v v' : E} (hv : ‖v‖ ≤ s) (hv' : ‖v'‖ ≤ s) (hvv : ‖v - v'‖ ≤ c) :
    (∀ ε : ℝ, 0 < ε → hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v)
        (mixStep (ENNReal.ofReal q) 1 v')
          < hockeyStick ε (symPair q s (s - c)) (symPair q (s - c) s)) ∨
      ∀ ε : ℝ, ε < 0 → hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v)
        (mixStep (ENNReal.ofReal q) 1 v')
          < hockeyStick ε (symPair q s (s - c)) (symPair q (s - c) s) := by
  by_cases h : ‖v‖ = s ∧ s • (v - v') = c • v
  · -- `v' = (1 - c / s) v` is shorter than `s`, so the pair `(v', v)` is not extremal
    right
    intro ε hε
    have hs : 0 < s := by linarith
    have hlt : ‖v'‖ < s := by
      have h1 : s • v' = (s - c) • v := by
        rw [sub_smul, ← h.2, smul_sub]; abel
      have h2 := congrArg norm h1
      rw [norm_smul, norm_smul, h.1, Real.norm_of_nonneg hs.le, Real.norm_eq_abs, mul_comm] at h2
      have h3 : ‖v'‖ = |s - c| := mul_right_cancel₀ hs.ne' h2
      rw [h3, abs_lt]
      constructor <;> linarith
    obtain ⟨i1, i2⟩ := symPair_isProbabilityMeasure hq0.le hq1.le hc hcs.le
    have hq : ENNReal.ofReal q ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hq1.le
    have i3 := mixStep_isProbabilityMeasure hq 1 v
    have i4 := mixStep_isProbabilityMeasure hq 1 v'
    refine hockeyStick_lt_of_reverse ?_
    rw [← hockeyStick_symPair_swap]
    exact hockeyStick_mixStep_lt hq0 hq1 hc hcs.le hv' (by rwa [norm_sub_rev])
      (fun h' => hlt.ne h'.1) (neg_pos.2 hε)
  · exact Or.inl fun ε hε => hockeyStick_mixStep_lt hq0 hq1 hc hcs.le hv hvv h hε

end DPLean
