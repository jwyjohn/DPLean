import DPLean.Shuffle.KLInterpolation
import DPLean.Shuffle.MutualInformation
import DPLean.Shuffle.SignedLiftMoment

/-!
# The KL divergence between two shuffled runs that differ in one user

* `klDiv_shuffleLaw_le_of_score`: an upper bound with a relative error of order `1 / m`.
* `le_klDiv_shuffleLaw_of_score`: the lower bound with the same leading term.

The score `f` solves the normal equation `∑ i, (f - c i) ρ i = m (r - s)`, where `c i` is the mean of
`f` under user `i`. If all other users have the same density `ρ`, then `f = (r - s) / ρ` is a solution.
-/

open MeasureTheory ProbabilityTheory Set Finset InformationTheory
open scoped ENNReal

namespace DPLean

open private pi_map_perm from DPLean.Shuffle.BlanketShuffle
open private ShuffleInfo.exists_density from DPLean.Shuffle.MutualInformation

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}

/-! ### The symmetric mean of a function -/

/-- The mean of `φ` over all orders of the coordinates. -/
private noncomputable def symAvg (φ : (Fin (m + 1) → Z) → ℝ) (z : Fin (m + 1) → Z) : ℝ :=
  ((m + 1).factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin (m + 1)), φ fun t => z (π t)

private lemma measurable_symAvg {φ : (Fin (m + 1) → Z) → ℝ} (hφ : Measurable φ) :
    Measurable (symAvg φ) := by
  unfold symAvg
  refine (Finset.measurable_fun_sum _ fun π _ => ?_).const_mul _
  exact hφ.comp (by fun_prop)

private lemma factorial_pos' : (0 : ℝ) < ((m + 1).factorial : ℝ) := by
  exact_mod_cast (m + 1).factorial_pos

omit [MeasurableSpace Z] in
private lemma abs_symAvg_le {φ : (Fin (m + 1) → Z) → ℝ} {C : ℝ} (hC : ∀ z, |φ z| ≤ C)
    (z : Fin (m + 1) → Z) : |symAvg φ z| ≤ C := by
  have h0 := factorial_pos' (m := m)
  rw [symAvg, abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun π _ => hC _).trans ?_
  simp [Fintype.card_perm]

omit [MeasurableSpace Z] in
private lemma symAvg_symm (φ : (Fin (m + 1) → Z) → ℝ) (σ : Equiv.Perm (Fin (m + 1)))
    (z : Fin (m + 1) → Z) : symAvg φ (fun i => z (σ i)) = symAvg φ z := by
  unfold symAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => rfl

omit [MeasurableSpace Z] in
private lemma symAvg_sq_le (φ : (Fin (m + 1) → Z) → ℝ) (z : Fin (m + 1) → Z) :
    symAvg φ z ^ 2 ≤ symAvg (fun z => φ z ^ 2) z := by
  have h0 := factorial_pos' (m := m)
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Equiv.Perm (Fin (m + 1)))))
    (f := fun π => φ fun t => z (π t))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  unfold symAvg
  rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
  refine h1.trans_eq ?_
  field_simp

private lemma integrable_of_abs_le' {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω}
    [IsFiniteMeasure M] {φ : Ω → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) :
    Integrable φ M :=
  Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hC)

/-- The shuffled law as a mean of images of the product law. -/
private lemma shuffleLaw_eq_map (K : Fin (m + 1) → Measure Z) [∀ i, IsProbabilityMeasure (K i)] :
    shuffleLaw K = ((m + 1).factorial : ℝ≥0∞)⁻¹ • ∑ π : Equiv.Perm (Fin (m + 1)),
      (Measure.pi K).map fun y t => y (π t) := by
  rw [shuffleLaw]
  congr 1
  exact Finset.sum_congr rfl fun π _ => (pi_map_perm K π).symm

/-- The integral of `φ` after the shuffle is the integral of its symmetric mean before the shuffle. -/
private lemma integral_shuffleLaw_eq (K : Fin (m + 1) → Measure Z)
    [∀ i, IsProbabilityMeasure (K i)] {φ : (Fin (m + 1) → Z) → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ z, |φ z| ≤ C) :
    ∫ z, φ z ∂(shuffleLaw K) = ∫ z, symAvg φ z ∂(Measure.pi K) := by
  have hπ : ∀ π : Equiv.Perm (Fin (m + 1)), Measurable fun (y : Fin (m + 1) → Z) t => y (π t) :=
    fun π => by fun_prop
  rw [shuffleLaw_eq_map, integral_smul_measure,
    integral_finsetSum_measure fun π _ => integrable_of_abs_le' hφ hC]
  simp only [symAvg]
  have h2 : ∀ π : Equiv.Perm (Fin (m + 1)),
      Integrable (fun z : Fin (m + 1) → Z => φ fun t => z (π t)) (Measure.pi K) := fun π =>
    integrable_of_abs_le' (hφ.comp (hπ π)) fun z => hC _
  rw [integral_const_mul, integral_finsetSum _ fun π _ => h2 π, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun π _ => integral_map (hπ π).aemeasurable hφ.aestronglyMeasurable

/-! ### The laws of the slots -/

variable {Q : Measure Z} [IsProbabilityMeasure Q] {ρ g : Fin (m + 1) → Z → ℝ} {q r s : Z → ℝ}
  {e γ C : ℝ} {i₀ : Fin (m + 1)}

omit [IsProbabilityMeasure Q] in
private lemma isProb_densLaw {f : Z → ℝ} (hγ : 0 < γ) (hf : IsRatioDensity Q f e γ) :
    IsProbabilityMeasure (densLaw Q f) := by
  refine ⟨?_⟩
  have hi : Integrable f Q := integrable_of_integral_eq_one hf.mean
  rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => hγ.le.trans (hf.lower z)),
    hf.mean, ENNReal.ofReal_one]

omit [IsProbabilityMeasure Q] in
private lemma isProb_slotLaws (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (i : Fin (m + 1)) :
    IsProbabilityMeasure (slotLaws Q ρ i₀ q i) := by
  rcases eq_or_ne i i₀ with rfl | h
  · rw [slotLaws, Function.update_self]; exact isProb_densLaw hγ hq
  · rw [slotLaws, Function.update_of_ne h]; exact isProb_densLaw hγ (hρ i)

omit [IsProbabilityMeasure Q] in
private lemma integral_densLaw {f : Z → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (u : Z → ℝ) :
    ∫ z, u z ∂(densLaw Q f) = ∫ z, u z * f z ∂Q := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hf0 z), smul_eq_mul, mul_comm]

omit [IsProbabilityMeasure Q] in
/-- The mixture of two densities. -/
private lemma isRatioDensity_mix (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsRatioDensity Q (fun z => (1 - t) * s z + t * r z) e γ := by
  have hr' : Integrable r Q := integrable_of_integral_eq_one hr.mean
  have hs' : Integrable s Q := integrable_of_integral_eq_one hs.mean
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  refine ⟨(hs.meas.const_mul _).add (hr.meas.const_mul _), fun z => ?_, fun z => ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (hr.lower z) ht.1,
      mul_le_mul_of_nonneg_left (hs.lower z) h1]
  · nlinarith [mul_le_mul_of_nonneg_left (hr.upper z) ht.1,
      mul_le_mul_of_nonneg_left (hs.upper z) h1]
  · rw [integral_add (hs'.const_mul _) (hr'.const_mul _), integral_const_mul, integral_const_mul,
      hr.mean, hs.mean]
    ring

omit [IsProbabilityMeasure Q] in
/-- The product law is affine in the density of slot `i₀`. -/
private lemma pi_slotLaws_mix (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Measure.pi (slotLaws Q ρ i₀ fun z => (1 - t) * s z + t * r z)
      = ENNReal.ofReal (1 - t) • Measure.pi (slotLaws Q ρ i₀ s)
        + ENNReal.ofReal t • Measure.pi (slotLaws Q ρ i₀ r) := by
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have := isProb_slotLaws (i₀ := i₀) hγ hρ hr
  have := isProb_slotLaws (i₀ := i₀) hγ hρ hs
  have := isProb_slotLaws (i₀ := i₀) hγ hρ (isRatioDensity_mix hr hs ht)
  have h2 : densLaw Q (fun z => (1 - t) * s z + t * r z)
      = ENNReal.ofReal (1 - t) • densLaw Q s + ENNReal.ofReal t • densLaw Q r := by
    have h3 : (fun z => ENNReal.ofReal ((1 - t) * s z + t * r z))
        = (ENNReal.ofReal (1 - t) • fun z => ENNReal.ofReal (s z))
          + ENNReal.ofReal t • fun z => ENNReal.ofReal (r z) := by
      funext z
      have hs0 := hγ.le.trans (hs.lower z)
      have hr0 := hγ.le.trans (hr.lower z)
      rw [ENNReal.ofReal_add (mul_nonneg h1 hs0) (mul_nonneg ht.1 hr0), ENNReal.ofReal_mul h1,
        ENNReal.ofReal_mul ht.1]
      rfl
    rw [densLaw, h3, withDensity_add_left (hs.meas.ennreal_ofReal.const_smul _),
      withDensity_smul _ hs.meas.ennreal_ofReal, withDensity_smul _ hr.meas.ennreal_ofReal]
  refine Measure.pi_eq fun S _ => ?_
  have h4 : ∀ q : Z → ℝ, ∏ i, slotLaws Q ρ i₀ q i (S i)
      = densLaw Q q (S i₀) * ∏ i ∈ univ.erase i₀, densLaw Q (ρ i) (S i) := fun q => by
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i₀)]
    congr 1
    · rw [slotLaws, Function.update_self]
    · exact Finset.prod_congr rfl fun i hi => by
        rw [slotLaws, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.pi_pi, Measure.pi_pi,
    h4, h4, h4, h2, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp only [smul_eq_mul]
  ring

omit [IsProbabilityMeasure Q] in
/-- The integral under the mixture. -/
private lemma integral_pi_mix (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ) (hC : ∀ z, |ψ z| ≤ C) :
    ∫ z, ψ z ∂(Measure.pi (slotLaws Q ρ i₀ fun z => (1 - t) * s z + t * r z))
      = (1 - t) * (∫ z, ψ z ∂(Measure.pi (slotLaws Q ρ i₀ s)))
        + t * ∫ z, ψ z ∂(Measure.pi (slotLaws Q ρ i₀ r)) := by
  have := isProb_slotLaws (i₀ := i₀) hγ hρ hr
  have := isProb_slotLaws (i₀ := i₀) hγ hρ hs
  rw [pi_slotLaws_mix hγ hρ hr hs ht, integral_add_measure
    ((integrable_of_abs_le' hψ hC).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_of_abs_le' hψ hC).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht.1,
    ENNReal.toReal_ofReal (by linarith [ht.2])]
  rfl

omit [IsProbabilityMeasure Q] in
/-- The comparison of two shuffled laws. -/
private lemma shuffleLaw_le_smul (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ) :
    shuffleLaw (slotLaws Q ρ i₀ r) ≤ ENNReal.ofReal e • shuffleLaw (slotLaws Q ρ i₀ s) := by
  have i1 := isProb_slotLaws (i₀ := i₀) hγ hρ hr
  have i2 := isProb_slotLaws (i₀ := i₀) hγ hρ hs
  have hs0 : ∀ z, 0 < s z := fun z => hγ.trans_le (hs.lower z)
  have hm : Measurable fun z => ENNReal.ofReal (r z / s z) := (hr.meas.div hs.meas).ennreal_ofReal
  have h1 : densLaw Q r = (slotLaws Q ρ i₀ s i₀).withDensity fun z => ENNReal.ofReal (r z / s z) := by
    rw [slotLaws, Function.update_self, densLaw, densLaw,
      ← withDensity_mul _ hs.meas.ennreal_ofReal hm]
    congr 1
    funext z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hs0 z).le, mul_div_cancel₀ _ (hs0 z).ne']
  have i3 : IsFiniteMeasure
      ((slotLaws Q ρ i₀ s i₀).withDensity fun z => ENNReal.ofReal (r z / s z)) := by
    rw [← h1]
    have := isProb_densLaw hγ hr
    infer_instance
  have h2 : Measure.pi (slotLaws Q ρ i₀ r)
      = (Measure.pi (slotLaws Q ρ i₀ s)).withDensity fun y => ENNReal.ofReal (r (y i₀) / s (y i₀)) := by
    rw [← pi_update_withDensity (slotLaws Q ρ i₀ s) i₀ hm, ← h1]
    congr 1
    rw [slotLaws, slotLaws, Function.update_idem]
  have h3 : Measure.pi (slotLaws Q ρ i₀ r) ≤ ENNReal.ofReal e • Measure.pi (slotLaws Q ρ i₀ s) := by
    rw [h2, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (hs0 _)]
    have he : 0 ≤ e := by
      by_contra h
      push Not at h
      nlinarith [hr.lower (y i₀), hr.upper (y i₀)]
    exact (hr.upper _).trans (mul_le_mul_of_nonneg_left (hs.lower _) he)
  rw [shuffleLaw_eq_map, shuffleLaw_eq_map, smul_comm]
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.smul_sum, Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Finset.sum_le_sum fun π _ => ?_
  have hπ : Measurable fun (y : Fin (m + 1) → Z) t => y (π t) := by fun_prop
  rw [← Measure.map_smul _ hπ.aemeasurable]
  exact Measure.map_mono h3 hπ S

/-- The density of one shuffled law with respect to the other. -/
private lemma exists_density_shuffleLaw (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ) :
    0 < e ∧ ∃ h : (Fin (m + 1) → Z) → ℝ, Measurable h ∧ (∀ z, e⁻¹ ≤ h z) ∧ (∀ z, h z ≤ e) ∧
      shuffleLaw (slotLaws Q ρ i₀ r)
        = (shuffleLaw (slotLaws Q ρ i₀ s)).withDensity fun z => ENNReal.ofReal (h z) := by
  have i1 := isProb_slotLaws (i₀ := i₀) hγ hρ hr
  have i2 := isProb_slotLaws (i₀ := i₀) hγ hρ hs
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure Q
  have he : 1 ≤ e := by
    by_contra h
    push Not at h
    nlinarith [hr.lower z, hr.upper z]
  have he0 : 0 < e := one_pos.trans_le he
  refine ⟨he0, ?_⟩
  have h1 : ENNReal.ofReal e⁻¹ • shuffleLaw (slotLaws Q ρ i₀ s) ≤ shuffleLaw (slotLaws Q ρ i₀ r) := by
    refine Measure.le_iff.2 fun S _ => ?_
    have h2 := shuffleLaw_le_smul (i₀ := i₀) hγ hρ hs hr S
    rw [Measure.smul_apply, smul_eq_mul] at h2 ⊢
    calc ENNReal.ofReal e⁻¹ * shuffleLaw (slotLaws Q ρ i₀ s) S
        ≤ ENNReal.ofReal e⁻¹ * (ENNReal.ofReal e * shuffleLaw (slotLaws Q ρ i₀ r) S) := by gcongr
      _ = shuffleLaw (slotLaws Q ρ i₀ r) S := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ he0.ne',
          ENNReal.ofReal_one, one_mul]
  obtain ⟨h, hh, ha, hb, -, hP⟩ := ShuffleInfo.exists_density (inv_nonneg.2 he0.le)
    ((inv_le_one_of_one_le₀ he).trans he) h1 (shuffleLaw_le_smul (i₀ := i₀) hγ hρ hr hs)
  exact ⟨h, hh, ha, hb, hP⟩

/-! ### The bounds of the score -/

/-- The Cauchy–Schwarz inequality for bounded functions. -/
private lemma sq_integral_mul_le' {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω}
    [IsFiniteMeasure M] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (hA : ∀ ω, |f ω| ≤ A) (hB : ∀ ω, |g ω| ≤ B) :
    (∫ ω, f ω * g ω ∂M) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂M) * ∫ ω, g ω ^ 2 ∂M := by
  have i1 : Integrable (fun ω => f ω ^ 2) M := by
    refine integrable_of_abs_le' (hf.pow_const 2) (C := A ^ 2) fun ω => ?_
    rw [abs_pow]
    have := hA ω
    gcongr
  have i2 : Integrable (fun ω => g ω ^ 2) M := by
    refine integrable_of_abs_le' (hg.pow_const 2) (C := B ^ 2) fun ω => ?_
    rw [abs_pow]
    have := hB ω
    gcongr
  have i3 : Integrable (fun ω => f ω * g ω) M := by
    refine integrable_of_abs_le' (hf.mul hg) (C := A * B) fun ω => ?_
    rw [abs_mul]
    exact mul_le_mul (hA ω) (hB ω) (abs_nonneg _) ((abs_nonneg _).trans (hA ω))
  have h : ∀ x : ℝ, 0 ≤ (∫ ω, g ω ^ 2 ∂M) * (x * x) + (-2 * ∫ ω, f ω * g ω ∂M) * x
      + ∫ ω, f ω ^ 2 ∂M := fun x => by
    have h1 : 0 ≤ ∫ ω, (f ω - x * g ω) ^ 2 ∂M := integral_nonneg fun ω => sq_nonneg _
    have h2 : ∫ ω, (f ω - x * g ω) ^ 2 ∂M
        = ∫ ω, (g ω ^ 2 * (x * x) + -2 * (f ω * g ω) * x + f ω ^ 2) ∂M :=
      integral_congr_ae (ae_of_all _ fun ω => by ring)
    have i4 : Integrable (fun ω => g ω ^ 2 * (x * x)) M := i2.mul_const _
    have i5 : Integrable (fun ω => -2 * (f ω * g ω) * x) M := (i3.const_mul _).mul_const _
    have i6 : Integrable (fun ω => g ω ^ 2 * (x * x) + -2 * (f ω * g ω) * x) M := i4.add i5
    rw [h2, integral_add i6 i1, integral_add i4 i5, integral_mul_const,
      integral_mul_const, integral_const_mul] at h1
    exact h1
  have h3 := discrim_le_zero h
  rw [discrim] at h3
  nlinarith

omit [IsProbabilityMeasure Q] in
private lemma measurable_liftScore (hρ : ∀ i, Measurable (ρ i)) (hq : Measurable q)
    (hg : ∀ i, Measurable (g i)) : Measurable (liftScore ρ g q i₀) := by
  unfold liftScore
  refine ((Finset.measurable_fun_sum _ fun i _ => (hg i).comp (measurable_pi_apply i)).div_const
    _).add ((Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      ?_).div_const _)
  have h1 := hg i
  have h2 := hρ i
  have h3 := hρ j
  unfold liftTerm
  split_ifs <;> fun_prop

omit [IsProbabilityMeasure Q] in
private lemma exists_bound_liftScore (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (hgC : ∀ i z, |g i z| ≤ C) :
    ∃ B, ∀ z, |liftScore ρ g q i₀ z| ≤ B := by
  -- the ratios are at most `e`
  have h1 : ∀ {u v w : Z → ℝ}, IsRatioDensity Q u e γ → IsRatioDensity Q v e γ →
      IsRatioDensity Q w e γ → ∀ z, |(u z - v z) / w z| ≤ e := fun hu hv hw z => by
    have hw0 := hγ.trans_le (hw.lower z)
    have he : 0 ≤ e := by
      by_contra h
      push Not at h
      nlinarith [hw.lower z, hw.upper z]
    rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.lower z) he)
    rw [abs_le]
    constructor <;> linarith [hu.lower z, hu.upper z, hv.lower z, hv.upper z]
  have h2 : ∀ {u w : Z → ℝ}, IsRatioDensity Q u e γ → IsRatioDensity Q w e γ →
      ∀ z, |u z / w z| ≤ e := fun hu hw z => by
    have hw0 := hγ.trans_le (hw.lower z)
    have he : 0 ≤ e := by
      by_contra h
      push Not at h
      nlinarith [hw.lower z, hw.upper z]
    rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0, abs_of_pos (hγ.trans_le (hu.lower z))]
    exact (hu.upper z).trans (mul_le_mul_of_nonneg_left (hw.lower z) he)
  have h3 : ∀ i j, ∃ B, ∀ z, |liftTerm ρ g q i₀ i j z| ≤ B := fun i j => by
    unfold liftTerm
    split_ifs with hj
    · refine ⟨C * e, fun z => ?_⟩
      rw [abs_mul]
      exact mul_le_mul (hgC _ _) (h1 (hρ i) hq hq _) (abs_nonneg _)
        ((abs_nonneg _).trans (hgC i (z i)))
    · refine ⟨C * e * e, fun z => ?_⟩
      have hC := (abs_nonneg _).trans (hgC i (z i))
      have h4 := h2 (hρ j) hq (z i₀)
      have h5 := (abs_nonneg _).trans h4
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hgC _ _) (h1 (hρ i) hq (hρ j) _) (abs_nonneg _) hC) h4
        (abs_nonneg _) (by positivity)
  choose B hB using h3
  refine ⟨(∑ i ∈ univ.erase i₀, C) / m
    + (∑ i ∈ univ.erase i₀, ∑ j ∈ univ.erase i, B i j) / m ^ 2, fun z => ?_⟩
  unfold liftScore
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, Nat.abs_cast]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hgC _ _)
  · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hB _ _ _)

/-- **Upper bound** for each family `g` of centred functions with `∑ i, g i ρ i = m (r - s)`. -/
theorem klDiv_shuffleLaw_le_of_score (hm : 1 ≤ m) (he : 1 ≤ e) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hr : IsRatioDensity Q r e γ)
    (hs : IsRatioDensity Q s e γ) (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (hg0 : ∀ i ≠ i₀, ∫ z, g i z * ρ i z ∂Q = 0)
    (hsum : ∀ z, ∑ i ∈ univ.erase i₀, g i z * ρ i z = m * (r z - s z)) :
    klDiv (shuffleLaw (slotLaws Q ρ i₀ r)) (shuffleLaw (slotLaws Q ρ i₀ s))
      ≤ ENNReal.ofReal ((∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q) / (2 * m ^ 2)
          * (1 + liftError e / m)) := by
  have i1 := isProb_slotLaws (i₀ := i₀) hγ hρ hr
  have i2 := isProb_slotLaws (i₀ := i₀) hγ hρ hs
  obtain ⟨he0, h, hh, hha, hhb, hP⟩ := exists_density_shuffleLaw (i₀ := i₀) hγ hρ hr hs
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hV : 0 ≤ ∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun z =>
      mul_nonneg (sq_nonneg _) (hγ.le.trans ((hρ i).lower z))
  have hE : 0 ≤ liftError e := by unfold liftError; positivity
  rw [show (∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q) / (2 * (m : ℝ) ^ 2)
      * (1 + liftError e / m)
    = ((∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q) / (m : ℝ) ^ 2
      * (1 + liftError e / m)) / 2 by field_simp]
  refine klDiv_le_of_dual hh (inv_pos.2 he0) hha hhb hP (by positivity)
    fun t ht φ hφ ⟨C₀, hC₀⟩ => ?_
  have hq := isRatioDensity_mix hr hs ht
  have i3 := isProb_slotLaws (i₀ := i₀) hγ hρ hq
  -- replace `φ` by its symmetric mean
  have hψm := measurable_symAvg hφ
  have hψC := abs_symAvg_le hC₀
  have key := integral_symm_mul_liftScore (C := max C C₀) hm hγ hρ hq hr hs hg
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
  obtain ⟨B, hB⟩ := exists_bound_liftScore (i₀ := i₀) hγ hρ hq hgC
  rw [integral_shuffleLaw_eq _ hφ hC₀, integral_shuffleLaw_eq _ hφ hC₀, ← key]
  refine (sq_integral_mul_le' hψm (measurable_liftScore (fun i => (hρ i).meas) hq.meas hg)
    hψC hB).trans ?_
  rw [mul_comm]
  exact mul_le_mul (integral_liftScore_sq_le hm he hγ hρ hq hg hgC hg0) h3
    (integral_nonneg fun z => sq_nonneg _) (by positivity)

/-! ### The lower bound -/

/-- The second moment of a sum of independent terms, all centred except for one term. -/
private lemma integral_sum_slot_sq (K : Fin (m + 1) → Measure Z) [∀ i, IsProbabilityMeasure (K i)]
    {u : Fin (m + 1) → Z → ℝ} (hu : ∀ i, Measurable (u i)) {D : ℝ} (hD : ∀ i z, |u i z| ≤ D)
    (h0 : ∀ i ≠ i₀, ∫ z, u i z ∂(K i) = 0) :
    ∫ z, (∑ i, u i (z i)) ^ 2 ∂(Measure.pi K) = ∑ i, ∫ z, u i z ^ 2 ∂(K i) := by
  have hm : ∀ i, Measurable fun z : Fin (m + 1) → Z => u i (z i) := fun i =>
    (hu i).comp (measurable_pi_apply i)
  have hi : ∀ i j, Integrable (fun z : Fin (m + 1) → Z => u i (z i) * u j (z j))
      (Measure.pi K) := fun i j => by
    refine integrable_of_abs_le' ((hm i).mul (hm j)) (C := D * D) fun z => ?_
    rw [abs_mul]
    exact mul_le_mul (hD _ _) (hD _ _) (abs_nonneg _) ((abs_nonneg _).trans (hD i (z i)))
  have h1 : ∀ i j, i ≠ j → ∫ z, u i (z i) * u j (z j) ∂(Measure.pi K) = 0 := fun i j hij => by
    have h2 := ((iIndepFun_pi (μ := K) fun i => (hu i).aemeasurable).indepFun
      hij).integral_fun_mul_eq_mul_integral (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable
    rw [h2, integral_comp_eval (μ := K) (hu i).aestronglyMeasurable,
      integral_comp_eval (μ := K) (hu j).aestronglyMeasurable]
    rcases eq_or_ne i i₀ with rfl | h
    · rw [h0 j hij.symm, mul_zero]
    · rw [h0 i h, zero_mul]
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j,
    Finset.sum_eq_single i (fun j _ hj => h1 i j hj.symm) (by simp)]
  exact integral_comp_eval (μ := K) (f := fun z => u i z * u i z)
    ((hu i).mul (hu i)).aestronglyMeasurable

/-- **Lower bound** for a score `f` with `∑ i, (f - c i) ρ i = m (r - s)`. The densities can have any
bounds `0 < a`, `b`. Only the ratios `r / ρ i` and `s / ρ i` are at most `e`. -/
theorem le_klDiv_shuffleLaw_of_score (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a)
    (hρm : ∀ i, Measurable (ρ i)) (hρa : ∀ i z, a ≤ ρ i z) (hρb : ∀ i z, ρ i z ≤ b)
    (hρ1 : ∀ i, ∫ z, ρ i z ∂Q = 1) (hrm : Measurable r) (hra : ∀ z, a ≤ r z) (hrb : ∀ z, r z ≤ b)
    (hr1 : ∫ z, r z ∂Q = 1) (hsm : Measurable s) (hsa : ∀ z, a ≤ s z) (hsb : ∀ z, s z ≤ b)
    (hs1 : ∫ z, s z ∂Q = 1) (hre : ∀ i z, r z ≤ e * ρ i z) (hse : ∀ i z, s z ≤ e * ρ i z)
    {f : Z → ℝ} (hf : Measurable f) (hfC : ∀ z, |f z| ≤ C) {c : Fin (m + 1) → ℝ}
    (hc : ∀ i ≠ i₀, ∫ z, f z * ρ i z ∂Q = c i)
    (hsum : ∀ z, ∑ i ∈ univ.erase i₀, (f z - c i) * ρ i z = m * (r z - s z)) :
    ENNReal.ofReal ((∑ i ∈ univ.erase i₀, ∫ z, (f z - c i) ^ 2 * ρ i z ∂Q) / m / (2 * (m + e)))
      ≤ klDiv (shuffleLaw (slotLaws Q ρ i₀ r)) (shuffleLaw (slotLaws Q ρ i₀ s)) := by
  have hab : b / a * a = b := div_mul_cancel₀ _ ha.ne'
  have hρ : ∀ i, IsRatioDensity Q (ρ i) (b / a) a := fun i =>
    ⟨hρm i, hρa i, fun z => by rw [hab]; exact hρb i z, hρ1 i⟩
  have hr : IsRatioDensity Q r (b / a) a := ⟨hrm, hra, fun z => by rw [hab]; exact hrb z, hr1⟩
  have hs : IsRatioDensity Q s (b / a) a := ⟨hsm, hsa, fun z => by rw [hab]; exact hsb z, hs1⟩
  have i1 := isProb_slotLaws (i₀ := i₀) ha hρ hr
  have i2 := isProb_slotLaws (i₀ := i₀) ha hρ hs
  obtain ⟨hba, h, hh, hha, hhb, hP⟩ := exists_density_shuffleLaw (i₀ := i₀) ha hρ hr hs
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure Q
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have he0 : 0 < e := by
    by_contra hcon
    push Not at hcon
    nlinarith [hre i₀ z₀, hra z₀, hρa i₀ z₀]
  have hρ0 : ∀ i z, 0 ≤ ρ i z := fun i z => ha.le.trans (hρa i z)
  have hρi : ∀ i, Integrable (ρ i) Q := fun i => integrable_of_integral_eq_one (hρ1 i)
  have hcard : ((univ.erase i₀ : Finset (Fin (m + 1))).card : ℝ) = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  set V := ∑ i ∈ univ.erase i₀, ∫ z, (f z - c i) ^ 2 * ρ i z ∂Q with hVdef
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => integral_nonneg fun z =>
    mul_nonneg (sq_nonneg _) (hρ0 i z)
  rcases hV0.eq_or_lt with hV | hV
  · rw [← hV]; simp
  -- the statistic
  set c₀ : ℝ := (∑ i ∈ univ.erase i₀, c i) / m with hc₀
  set c' : Fin (m + 1) → ℝ := Function.update c i₀ c₀ with hc'
  have hc'0 : c' i₀ = c₀ := Function.update_self ..
  have hc'1 : ∀ i ≠ i₀, c' i = c i := fun i hi => Function.update_of_ne hi ..
  have hum : ∀ i, Measurable fun z => f z - c' i := fun i => hf.sub_const _
  have huD : ∀ i z, |f z - c' i| ≤ C + ∑ i, |c' i| := fun i z =>
    (abs_sub _ _).trans (add_le_add (hfC z)
      (Finset.single_le_sum (f := fun i => |c' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  set D := C + ∑ i, |c' i| with hD
  set L : (Fin (m + 1) → Z) → ℝ := fun z => ∑ i, (f (z i) - c' i) with hL
  have hLm : Measurable L := Finset.measurable_fun_sum _ fun i _ =>
    (hum i).comp (measurable_pi_apply i)
  have hLC : ∀ z, |L z| ≤ ∑ _i : Fin (m + 1), D := fun z =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => huD _ _)
  have hL2C : ∀ z, |L z ^ 2| ≤ (∑ _i : Fin (m + 1), D) ^ 2 := fun z => by
    rw [abs_pow]
    have := hLC z
    gcongr
  have hLs : ∀ (σ : Equiv.Perm (Fin (m + 1))) z, L (fun i => z (σ i)) = L z := fun σ z => by
    simp only [hL, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp σ fun i => f (z i)]
  -- integrals with respect to the slots
  have hiρ : ∀ {w : Z → ℝ}, Integrable w Q → ∀ {u : Z → ℝ}, Measurable u → ∀ {B : ℝ},
      (∀ z, |u z| ≤ B) → Integrable (fun z => u z * w z) Q := fun hw u hu B hB =>
    hw.bdd_mul hu.aestronglyMeasurable (c := B) (ae_of_all _ hB)
  have hcent : ∀ i ≠ i₀, ∫ z, (f z - c i) * ρ i z ∂Q = 0 := fun i hi => by
    simp_rw [sub_mul]
    rw [integral_sub (hiρ (hρi i) hf hfC) ((hρi i).const_mul _), hc i hi, integral_const_mul,
      hρ1 i, mul_one, sub_self]
  have hD2 : ∀ i ≠ i₀, ∀ z, |(f z - c i) ^ 2| ≤ D ^ 2 := fun i hi z => by
    rw [abs_pow]
    have := huD i z
    rw [hc'1 i hi] at this
    gcongr
  have hvi : ∀ i ≠ i₀, Integrable (fun z => (f z - c i) ^ 2 * ρ i z) Q := fun i hi =>
    hiρ (hρi i) ((hf.sub_const _).pow_const 2) (hD2 i hi)
  have hslot : ∀ (q : Z → ℝ), ∀ i ≠ i₀, ∀ u : Z → ℝ,
      ∫ z, u z ∂(slotLaws Q ρ i₀ q i) = ∫ z, u z * ρ i z ∂Q := fun q i hi u => by
    rw [slotLaws, Function.update_of_ne hi]; exact integral_densLaw (hρm i) (hρ0 i) u
  have hslot0 : ∀ {q : Z → ℝ}, IsRatioDensity Q q (b / a) a → ∀ u : Z → ℝ,
      ∫ z, u z ∂(slotLaws Q ρ i₀ q i₀) = ∫ z, u z * q z ∂Q := fun hq u => by
    rw [slotLaws, Function.update_self]
    exact integral_densLaw hq.meas (fun z => ha.le.trans (hq.lower z)) u
  -- the second moment
  have hsq : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * (∫ z, L z ^ 2 ∂(shuffleLaw (slotLaws Q ρ i₀ s)))
      + t * (∫ z, L z ^ 2 ∂(shuffleLaw (slotLaws Q ρ i₀ r))) ≤ V * (1 + e / m) := fun t ht => by
    have hq := isRatioDensity_mix hr hs ht
    have hs2 : ∀ (σ : Equiv.Perm (Fin (m + 1))) z, L (fun i => z (σ i)) ^ 2 = L z ^ 2 :=
      fun σ z => by rw [hLs]
    rw [integral_shuffleLaw_of_symm _ (hLm.pow_const 2) hL2C hs2,
      integral_shuffleLaw_of_symm _ (hLm.pow_const 2) hL2C hs2,
      ← integral_pi_mix ha hρ hr hs ht (hLm.pow_const 2) hL2C]
    have hqe : ∀ i z, (1 - t) * s z + t * r z ≤ e * ρ i z := fun i z => by
      nlinarith [mul_le_mul_of_nonneg_left (hre i z) ht.1,
        mul_le_mul_of_nonneg_left (hse i z) (sub_nonneg.2 ht.2)]
    obtain ⟨q, hqd⟩ : ∃ q : Z → ℝ, q = fun z => (1 - t) * s z + t * r z := ⟨_, rfl⟩
    replace hqe : ∀ i z, q z ≤ e * ρ i z := fun i z => by rw [hqd]; exact hqe i z
    rw [← hqd] at hq ⊢
    have i3 := isProb_slotLaws (i₀ := i₀) ha hρ hq
    have hq0 : ∀ z, 0 ≤ q z := fun z => ha.le.trans (hq.lower z)
    have hqi : Integrable q Q := integrable_of_integral_eq_one hq.mean
    -- the term of slot `i₀`
    have h1 : ∀ z, (f z - c₀) ^ 2 * q z
        ≤ e / m * ∑ i ∈ univ.erase i₀, (f z - c i) ^ 2 * ρ i z := fun z => by
      have h2 : m * (f z - c₀) = ∑ i ∈ univ.erase i₀, (f z - c i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hc₀]
        field_simp
      have h3 := sq_sum_le_card_mul_sum_sq (s := univ.erase i₀) (f := fun i => f z - c i)
      rw [hcard, ← h2] at h3
      have h4 : (f z - c₀) ^ 2 ≤ (∑ i ∈ univ.erase i₀, (f z - c i) ^ 2) / m := by
        rw [le_div_iff₀ hm0]
        refine le_of_mul_le_mul_left ?_ hm0
        nlinarith
      calc (f z - c₀) ^ 2 * q z ≤ (∑ i ∈ univ.erase i₀, (f z - c i) ^ 2) / m * q z :=
            mul_le_mul_of_nonneg_right h4 (hq0 z)
        _ = ∑ i ∈ univ.erase i₀, (f z - c i) ^ 2 * q z / m := by
            rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        _ ≤ ∑ i ∈ univ.erase i₀, (f z - c i) ^ 2 * (e * ρ i z) / m := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := hqe i z
            gcongr
        _ = e / m * ∑ i ∈ univ.erase i₀, (f z - c i) ^ 2 * ρ i z := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
    have h5 : ∫ z, (f z - c₀) ^ 2 * q z ∂Q ≤ e / m * V := by
      have hvi' : ∀ i ∈ univ.erase i₀, Integrable (fun z => (f z - c i) ^ 2 * ρ i z) Q :=
        fun i hi => hvi i (Finset.ne_of_mem_erase hi)
      rw [hVdef, ← integral_finsetSum _ hvi', ← integral_const_mul]
      refine integral_mono (hiρ hqi ((hf.sub_const c₀).pow_const 2) (B := D ^ 2) fun z => ?_)
        ((integrable_finsetSum _ hvi').const_mul _) h1
      rw [abs_pow]
      have := huD i₀ z
      rw [hc'0] at this
      gcongr
    simp only [hL]
    rw [integral_sum_slot_sq (i₀ := i₀) _ hum huD fun i hi => by
      rw [hslot q i hi, hc'1 i hi]; exact hcent i hi]
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i₀), hslot0 hq, hc'0,
      Finset.sum_congr rfl fun i hi => (hslot q i (Finset.ne_of_mem_erase hi) _).trans
        (by rw [hc'1 i (Finset.ne_of_mem_erase hi)])]
    rw [← hVdef]
    linarith
  -- the difference of the means
  have hEL : ∀ {q : Z → ℝ}, IsRatioDensity Q q (b / a) a →
      ∫ z, L z ∂(Measure.pi (slotLaws Q ρ i₀ q)) = ∫ z, (f z - c₀) * q z ∂Q := fun {q} hq => by
    have i3 := isProb_slotLaws (i₀ := i₀) ha hρ hq
    simp only [hL]
    have hint : ∀ i, Integrable (fun z : Fin (m + 1) → Z => f (z i) - c' i)
        (Measure.pi (slotLaws Q ρ i₀ q)) := fun i =>
      integrable_of_abs_le' ((hum i).comp (measurable_pi_apply i)) fun z => huD i _
    rw [integral_finsetSum _ fun i _ => hint i]
    simp_rw [fun i => integral_comp_eval (μ := slotLaws Q ρ i₀ q) (i := i)
      (hum i).aestronglyMeasurable]
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i₀), hslot0 hq, hc'0,
      Finset.sum_eq_zero fun i hi => ?_, add_zero]
    have hi' := Finset.ne_of_mem_erase hi
    rw [hslot q i hi', hc'1 i hi']
    exact hcent i hi'
  have hmean : (∫ z, L z ∂(shuffleLaw (slotLaws Q ρ i₀ r)))
      - ∫ z, L z ∂(shuffleLaw (slotLaws Q ρ i₀ s)) = V / m := by
    have hri : Integrable r Q := integrable_of_integral_eq_one hr1
    have hsi : Integrable s Q := integrable_of_integral_eq_one hs1
    have hb0 : ∀ z, |f z - c₀| ≤ D := fun z => by simpa only [hc'0] using huD i₀ z
    have hb1 : ∀ i ∈ univ.erase i₀, ∀ z, |f z - c i| ≤ D := fun i hi z => by
      simpa only [hc'1 i (Finset.ne_of_mem_erase hi)] using huD i z
    rw [integral_shuffleLaw_of_symm _ hLm hLC hLs, integral_shuffleLaw_of_symm _ hLm hLC hLs,
      hEL hr, hEL hs, ← integral_sub (hiρ hri (hf.sub_const _) hb0) (hiρ hsi (hf.sub_const _) hb0)]
    have h1 : ∀ z, (f z - c₀) * r z - (f z - c₀) * s z = (∑ i ∈ univ.erase i₀,
        ((f z - c i) ^ 2 * ρ i z + (c i - c₀) * ((f z - c i) * ρ i z))) / m := fun z => by
      rw [eq_div_iff hm0.ne']
      calc ((f z - c₀) * r z - (f z - c₀) * s z) * m = (f z - c₀) * (m * (r z - s z)) := by ring
        _ = _ := by
          rw [← hsum z, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∀ i ∈ univ.erase i₀,
        Integrable (fun z => (c i - c₀) * ((f z - c i) * ρ i z)) Q := fun i hi =>
      (hiρ (hρi i) (hf.sub_const _) (hb1 i hi)).const_mul _
    have h3 : ∀ i ∈ univ.erase i₀, Integrable (fun z => (f z - c i) ^ 2 * ρ i z) Q :=
      fun i hi => hvi i (Finset.ne_of_mem_erase hi)
    have h4 : ∀ i ∈ univ.erase i₀, Integrable (fun z => (f z - c i) ^ 2 * ρ i z
        + (c i - c₀) * ((f z - c i) * ρ i z)) Q := fun i hi => (h3 i hi).add (h2 i hi)
    simp_rw [h1]
    rw [integral_div, integral_finsetSum _ h4, hVdef]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_add (h3 i hi) (h2 i hi), integral_const_mul,
      hcent i (Finset.ne_of_mem_erase hi), mul_zero, add_zero]
  have hW : 0 < V * (1 + e / m) := by positivity
  have hfin := le_klDiv_of_secondMoment hh (inv_pos.2 hba) hha hhb hP hLm hLC hW hsq
  rw [hmean] at hfin
  refine le_of_eq_of_le ?_ hfin
  congr 1
  field_simp

end DPLean
