import DPLean.Sampling.TwoLevelHospital
import DPLean.Sampling.ClientFirstBound
import DPLean.Nested.FixedBatchNotTight
import DPLean.Correlated.SamplerOrder
import DPLean.OneDirection.Dominate

/-!
# Two-level against flat sampling for one hospital: the order at `ε = 0` can reverse after many steps

## The setting

The privacy unit is one hospital with `K` patients. Two samplers are compared, as in `DPLean.Sampling.TwoLevelHospital`.

* Two-level sampling: the hospital takes part with the probability `h`; then each of its patients is sampled with the probability `u`.
  The number of sampled patients has the law `hospitalWeight K h u`.
* Flat sampling: each patient is sampled with the probability `h u`. The number has the law `binomWeight K (h * u)`.

For `K ≥ 2`, `0 < h < 1`, `0 < u ≤ 1` and `σ > 0`, two-level sampling has the strictly smaller total variation distance after one step
(`hospital_tv_lt`). This file shows, for one explicit choice of the parameters, that the order after `100` steps is the opposite one.

The `T`-step objects that are compared:

* `hospitalProdRun w σ T`, the output with the hospital: the product of `T` copies of the one-step output `hospitalOutput w σ`, which is
  the mixture `∑ j, w j • N(j, σ²)`;
* `noiseRun σ T`, the output without the hospital: the product of `T` copies of `N(0, σ²)`;
* `hospitalTV w σ T`, the hockey-stick divergence of these two products at `ε = 0`. This is the total variation distance, and it has
  the same value in the add direction (`hospitalTV_comm`).

Why these objects. Constant aligned unit gradients (each patient of the hospital gives the same gradient of norm `1` in each step), with
fresh random choices in each step, give these product laws. Section 5.7 of the referee report has a separate mathematical argument that
these gradients attain the worst-case privacy curve of the hospital, for each of the two samplers. **The worst case over the gradients
is not in this Lean file.** `flat_adaptive_hundred_lt` extends the upper bound for flat sampling to the adaptive runs that satisfy its
hypothesis: at each step and each history the pair of the step is dominated by the flat pair. The file does not prove this hypothesis
for the training mechanism.

## The results

* `hospital_tv_reversal`: for `K = 10`, `h = 1/100`, `u = 1`, `σ = 2`, two-level sampling has the strictly smaller total variation
  distance after `1` step, and the strictly larger one after `100` steps: more than `0.5944` against less than `0.2909`.
* `twoLevel_hundred_gt`, `flat_hundred_lt`: the two bounds for `100` steps.
* `hospitalTV_one_lt`: the order after one step for all `K ≥ 2`, `0 < h < 1`, `0 < u ≤ 1`, `σ > 0`.
* `le_hospitalTV`, `hospitalTV_le`: a lower bound from an event and an upper bound from the second moment, for each probability law of
  the count, each `σ > 0` and each finite number of steps.
* `le_tv_pi_of_event`, `tv_le_of_secondMoment`, `tv_pi_le_of_secondMoment`: the general bounds for products.

What it means. In this example the one-step advantage of two-level sampling for the hospital unit does not survive composition. A comparison of the
two samplers for one step is not a guide for a training run with many steps.

## The proof

The lower bound: use the event "some output is larger than `7`". With `a = Phi (7/2)` and `b = Phi (-3/2)` the gain of this event is
`a^100 - (0.99 a + 0.01 b)^100`. It increases in `a` and decreases in `b`. The bounds `a > 0.9997672` and `b < 0.066808` come from the
alternating series `Phi_series_alternating` with `30` and `10` terms.

The upper bound: let `L` be the likelihood ratio of the flat step. The Gaussian second moment is `E L² = ∑ i j, w i w j e^{i j / σ²}`.
For the product it is the power `(E L²)^T`. The Cauchy–Schwarz inequality gives `TV ≤ √((E L²)^T - 1) / 2`. Here `E L² ≤ 1.002919`,
from `e^{1/4} ≤ 1.284026`.

The reason for the reversal: two-level sampling puts its small probability on a large shift (`10` patients at once). One step rarely
has this shift. In `100` steps it probably occurs, and then the large output is easy to see.

## Limits

* This is one example. The file does not say for which parameters the order reverses, or after how many steps. The report has numerical
  examples (not proved here) in which the exponential rates for large `T` have one order for small noise and the other order for
  larger noise.
* The two bounds are not the exact values of the total variation distances.
* The result is at `ε = 0` only. For other `ε` after many steps this file says nothing.
* The comparison assumes hidden sampling indicators, sampling probabilities that do not depend on the data, one common noise `σ > 0`, and
  the addition or removal of one whole hospital. The sum of a hospital is not clipped again. The file does not derive the count
  mixtures from the sampling mechanism (`sampledStep`, `patientStep`), and it does not prove that they are the worst case over adaptive
  gradients. The reversal for the products does not need these two facts.

## Earlier work

The source is the referee report `reviews/codex_scan8_multi_check.md`, Section 4. The numbers were computed again with
a working script that is not in the repository.

* The closest source is arXiv 2401.10294 (revised 13 March 2024). Theorem 3.1 has the binomial Gaussian mixture and its composition for
  flat sampling; Section 3.3 has the attainment with aligned gradients.
* The second-moment bound and the product event are standard tools.
* We did not find an example of this reversal of the total variation order after a finite number of steps in another source.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

open private mixGauss_eq_withDensity from DPLean.Sampling.ConvexOrderLimits
open private pi_withDensity_eq from DPLean.Nested.FixedBatchNotTight
open private gaussianReal_sq_real_Ioi from DPLean.Sampling.ClientFirstBound
open private stepRatio_mul_smo integrable_stepRatio_smo integral_stepRatio_smo from DPLean.Correlated.SamplerOrder
open private tlh_scale tlh_output_eq_map tlh_mixRatio_nonneg tlh_integral_mixRatio from DPLean.Sampling.TwoLevelHospital

/-! ### Total variation distance and products -/

section General

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The gain of one event at `ε = 0`, as a real number. -/
private lemma gain_eq (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (S : Set Ω) :
    P S - ENNReal.ofReal (Real.exp 0) * Q S = ENNReal.ofReal (P.real S - Q.real S) := by
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]

/-- The gain of one event is a lower bound of the total variation distance. -/
private lemma ofReal_sub_le_tv (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set Ω}
    (hS : MeasurableSet S) : ENNReal.ofReal (P.real S - Q.real S) ≤ hockeyStick 0 P Q := by
  rw [← gain_eq]
  exact le_iSup₂ (f := fun (S : Set Ω) (_ : MeasurableSet S) => P S - ENNReal.ofReal (Real.exp 0) * Q S) S hS

/-- At `ε = 0` the hockey-stick divergence of two probability measures is symmetric: it is the total variation distance. So the
remove direction and the add direction have the same value at `ε = 0`. -/
theorem hockeyStick_zero_comm (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hockeyStick 0 P Q = hockeyStick 0 Q P := by
  have key : ∀ (A B : Measure Ω) [IsProbabilityMeasure A] [IsProbabilityMeasure B], hockeyStick 0 A B ≤ hockeyStick 0 B A := by
    intro A B _ _
    refine iSup₂_le fun S hS => ?_
    refine le_trans (le_of_eq ?_) (ofReal_sub_le_tv B A hS.compl)
    rw [gain_eq, probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS]
    congr 1
    ring
  exact le_antisymm (key P Q) (key Q P)

/-- **The product event.** For each measurable `A` the event "some coordinate is outside `A`" gives a lower bound of the total variation
distance of two `T`-fold products. -/
theorem le_tv_pi_of_event (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (T : ℕ) {A : Set Ω}
    (hA : MeasurableSet A) :
    ENNReal.ofReal (Q.real A ^ T - P.real A ^ T)
      ≤ hockeyStick 0 (Measure.pi fun _ : Fin T => P) (Measure.pi fun _ : Fin T => Q) := by
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin T => A) := MeasurableSet.univ_pi fun _ => hA
  have e : ∀ R : Measure Ω, [IsProbabilityMeasure R] →
      (Measure.pi fun _ : Fin T => R).real (Set.univ.pi fun _ : Fin T => A) = R.real A ^ T := fun R _ => by
    simp [measureReal_def, Measure.pi_pi, ENNReal.toReal_pow]
  refine le_trans (le_of_eq ?_) (ofReal_sub_le_tv _ _ hm.compl)
  rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub hm, e P, e Q]
  congr 1
  ring

/-- **Cauchy–Schwarz for the total variation distance.** If `P` has the density `L ≥ 0` with respect to `Q`, then
`TV(P, Q) ≤ √(∫ L² dQ - 1) / 2`. -/
theorem tv_le_of_secondMoment (Q : Measure Ω) [IsProbabilityMeasure Q] {L : Ω → ℝ} (h0 : ∀ x, 0 ≤ L x) (hi : Integrable L Q)
    (h1 : ∫ x, L x ∂Q = 1) (h2 : Integrable (fun x => L x ^ 2) Q) :
    hockeyStick 0 (Q.withDensity fun x => ENNReal.ofReal (L x)) Q ≤ ENNReal.ofReal (√(∫ x, L x ^ 2 ∂Q - 1) / 2) := by
  have hg : Integrable (fun x => L x - 1) Q := hi.sub (integrable_const 1)
  have hg0 : ∫ x, (L x - 1) ∂Q = 0 := by rw [integral_sub hi (integrable_const 1), h1]; simp
  have hsq : ∀ x, |L x - 1| ^ 2 = L x ^ 2 - 2 * L x + 1 := fun x => by rw [sq_abs]; ring
  have hg2 : Integrable (fun x => |L x - 1| ^ 2) Q := by
    simp only [hsq]
    exact (h2.sub (hi.const_mul 2)).add (integrable_const 1)
  have hv : ∫ x, |L x - 1| ^ 2 ∂Q = ∫ x, L x ^ 2 ∂Q - 1 := by
    simp only [hsq]
    have a1 : Integrable (fun x => L x ^ 2 - 2 * L x) Q := h2.sub (hi.const_mul 2)
    rw [integral_add a1 (integrable_const 1), integral_sub h2 (hi.const_mul 2), integral_const_mul, h1]
    simp
    ring
  set m := ∫ x, |L x - 1| ∂Q with hm
  -- the mean of the absolute value
  have hcs : m ^ 2 ≤ ∫ x, L x ^ 2 ∂Q - 1 := by
    have h : 0 ≤ ∫ x, (|L x - 1| - m) ^ 2 ∂Q := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (|L x - 1| - m) ^ 2 = |L x - 1| ^ 2 - 2 * m * |L x - 1| + m ^ 2 := fun x => by ring
    simp only [e] at h
    have a1 : Integrable (fun x => |L x - 1| ^ 2 - 2 * m * |L x - 1|) Q := hg2.sub (hg.abs.const_mul _)
    rw [integral_add a1 (integrable_const _), integral_sub hg2 (hg.abs.const_mul _),
      integral_const_mul, hv, ← hm] at h
    simp at h
    nlinarith
  have hm2 : m ≤ √(∫ x, L x ^ 2 ∂Q - 1) := Real.le_sqrt_of_sq_le hcs
  refine iSup₂_le fun S hS => ?_
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ h0), ← ofReal_measureReal (μ := Q) (s := S),
    ← ENNReal.ofReal_sub _ measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ∫ x in S, L x ∂Q - Q.real S = ∫ x in S, (L x - 1) ∂Q := by
    rw [integral_sub hi.integrableOn (integrable_const 1)]; simp
  have e2 := integral_add_compl hS hg
  have e3 := integral_add_compl hS hg.abs
  have b1 : ∫ x in S, (L x - 1) ∂Q ≤ ∫ x in S, |L x - 1| ∂Q :=
    integral_mono hg.integrableOn hg.abs.integrableOn fun x => le_abs_self _
  have b2 : -∫ x in Sᶜ, (L x - 1) ∂Q ≤ ∫ x in Sᶜ, |L x - 1| ∂Q := by
    rw [← integral_neg]
    exact integral_mono hg.integrableOn.neg hg.abs.integrableOn fun x => neg_le_abs _
  rw [e1]
  rw [hg0] at e2
  rw [← hm] at e3
  linarith

end General

/-- **The product bound.** `P` has the density `L ≥ 0` with respect to `Q`. The second moment of the density of the `T`-fold product is
the `T`-th power, so `TV(P^T, Q^T) ≤ √((∫ L² dQ)^T - 1) / 2`. -/
theorem tv_pi_le_of_secondMoment (Q : Measure ℝ) [IsProbabilityMeasure Q] {L : ℝ → ℝ} (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hi : Integrable L Q) (h1 : ∫ x, L x ∂Q = 1) (h2 : Integrable (fun x => L x ^ 2) Q) (T : ℕ) :
    hockeyStick 0 (Measure.pi fun _ : Fin T => Q.withDensity fun x => ENNReal.ofReal (L x)) (Measure.pi fun _ : Fin T => Q)
      ≤ ENNReal.ofReal (√((∫ x, L x ^ 2 ∂Q) ^ T - 1) / 2) := by
  have hP : IsProbabilityMeasure (Q.withDensity fun x => ENNReal.ofReal (L x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1,
      ENNReal.ofReal_one]
  have e : ∀ x : Fin T → ℝ, (∏ i, L (x i)) ^ 2 = ∏ i, L (x i) ^ 2 := fun x => (Finset.prod_pow _ _ _).symm
  have h := tv_le_of_secondMoment (Measure.pi fun _ : Fin T => Q) (L := fun x => ∏ i, L (x i))
    (fun x => Finset.prod_nonneg fun i _ => h0 _) (Integrable.fintype_prod (f := fun _ => L) fun _ => hi)
    (by rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ x => L x)]; simp [h1])
    (by simp only [e]; exact Integrable.fintype_prod (f := fun _ x => L x ^ 2) fun _ => h2)
  simp only [e] at h
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ x => L x ^ 2)] at h
  rw [pi_withDensity_eq Q hL h0 T]
  simpa using h

/-! ### The Gaussian second moment -/

section Moment

variable {ι : Type*} [Fintype ι]

private lemma mixRatio_sq (w v : ι → ℝ) (z : ℝ) :
    mixRatio w v z ^ 2 = ∑ i, ∑ j, w i * w j * Real.exp (v i * v j) * stepRatio (v i + v j) z := by
  rw [mixRatio, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, stepRatio_mul_smo]; ring

private lemma integrable_mixRatio_sq (w v : ι → ℝ) : Integrable (fun z => mixRatio w v z ^ 2) (gaussianReal 0 1) := by
  simp only [mixRatio_sq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_stepRatio_smo _).const_mul _

/-- **The Gaussian second moment.** `E_Q L² = ∑ i j, w i w j e^{v i v j}` (known). -/
theorem integral_mixRatio_sq (w v : ι → ℝ) :
    ∫ z, mixRatio w v z ^ 2 ∂(gaussianReal 0 1) = ∑ i, ∑ j, w i * w j * Real.exp (v i * v j) := by
  simp only [mixRatio_sq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_stepRatio_smo _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_stepRatio_smo _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_stepRatio_smo, mul_one]

end Moment

/-! ### The `T`-step objects -/

/-- The output of `T` steps with the hospital, for constant aligned unit gradients: `T` independent copies of `hospitalOutput w σ`. -/
noncomputable def hospitalProdRun {K : ℕ} (w : Fin (K + 1) → ℝ) (σ : ℝ≥0) (T : ℕ) : Measure (Fin T → ℝ) :=
  Measure.pi fun _ : Fin T => hospitalOutput w σ

/-- The output of `T` steps without the hospital: `T` independent copies of `N(0, σ²)`. -/
noncomputable def noiseRun (σ : ℝ≥0) (T : ℕ) : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)

/-- The total variation distance of the two outputs after `T` steps: the hockey-stick divergence at `ε = 0`. -/
noncomputable def hospitalTV {K : ℕ} (w : Fin (K + 1) → ℝ) (σ : ℝ≥0) (T : ℕ) : ℝ≥0∞ :=
  hockeyStick 0 (hospitalProdRun w σ T) (noiseRun σ T)

section Steps

variable {K : ℕ} {w : Fin (K + 1) → ℝ} {σ : ℝ≥0}

theorem isProbabilityMeasure_hospitalOutput (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (σ : ℝ≥0) :
    IsProbabilityMeasure (hospitalOutput w σ) := by
  refine ⟨?_⟩
  simp only [hospitalOutput, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, hw1, ENNReal.ofReal_one]

/-- The add direction has the same total variation distance after `T` steps. -/
theorem hospitalTV_comm (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (T : ℕ) :
    hospitalTV w σ T = hockeyStick 0 (noiseRun σ T) (hospitalProdRun w σ T) := by
  have := isProbabilityMeasure_hospitalOutput hw hw1 σ
  unfold hospitalTV hospitalProdRun noiseRun
  exact hockeyStick_zero_comm _ _

/-- One step: `hospitalTV` is the one-step total variation distance of the library. -/
theorem hospitalTV_one (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    hospitalTV w σ 1 = hockeyStick 0 (hospitalOutput w σ) (gaussianReal 0 (σ ^ 2)) := by
  have := isProbabilityMeasure_hospitalOutput hw hw1 σ
  have e : ∀ R : Measure ℝ, [IsProbabilityMeasure R] →
      (Measure.pi fun _ : Fin 1 => R).map (MeasurableEquiv.funUnique (Fin 1) ℝ) = R := fun R _ =>
    (measurePreserving_funUnique R (Fin 1)).map_eq
  unfold hospitalTV hospitalProdRun noiseRun
  rw [← hockeyStick_map_equiv 0 _ _ (MeasurableEquiv.funUnique (Fin 1) ℝ), e, e]

/-- The probability of a half-line `(-∞, τ]` for one step with the hospital. -/
theorem hospitalOutput_real_Iic (hσ : 0 < σ) (hw : ∀ j, 0 ≤ w j) (τ : ℝ) :
    (hospitalOutput w σ).real (Set.Iic τ) = ∑ j, w j * Phi ((τ - (j : ℕ)) / σ) := by
  have h : ∀ m : ℝ, (gaussianReal m (σ ^ 2)).real (Set.Iic τ) = Phi ((τ - m) / σ) := fun m => by
    rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, gaussianReal_sq_real_Ioi hσ,
      show (τ - m) / σ = -((m - τ) / σ) by ring, Phi_neg]
  rw [measureReal_def, hospitalOutput]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun j _ => by finiteness]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw j), ← h]
  rfl

/-- **The lower bound from the event `max X_t > τ`**, for `T` steps. -/
theorem le_hospitalTV (hσ : 0 < σ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (T : ℕ) (τ : ℝ) :
    ENNReal.ofReal (Phi (τ / σ) ^ T - (∑ j, w j * Phi ((τ - (j : ℕ)) / σ)) ^ T) ≤ hospitalTV w σ T := by
  have := isProbabilityMeasure_hospitalOutput hw hw1 σ
  have h := le_tv_pi_of_event (hospitalOutput w σ) (gaussianReal 0 (σ ^ 2)) T (measurableSet_Iic (a := τ))
  have hQ : (gaussianReal 0 (σ ^ 2)).real (Set.Iic τ) = Phi (τ / σ) := by
    rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, gaussianReal_sq_real_Ioi hσ,
      show τ / σ = -((0 - τ) / σ) by ring, Phi_neg]
  rwa [hospitalOutput_real_Iic hσ hw, hQ] at h

/-- **The upper bound from the second moment**, for `T` steps:
`TV ≤ √((∑ i j, w i w j e^{i j / σ²})^T - 1) / 2`. -/
theorem hospitalTV_le (hσ : 0 < σ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (T : ℕ) :
    hospitalTV w σ T ≤ ENNReal.ofReal
      (√((∑ i : Fin (K + 1), ∑ j : Fin (K + 1), w i * w j * Real.exp (((i : ℕ) : ℝ) / σ * (((j : ℕ) : ℝ) / σ))) ^ T - 1) / 2) := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  set v : Fin (K + 1) → ℝ := fun j => ((j : ℕ) : ℝ) / σ with hv
  have h := tv_pi_le_of_secondMoment (gaussianReal 0 1) (L := mixRatio w v) (continuous_mixRatio w v).measurable
    (tlh_mixRatio_nonneg hw v) (integrable_mixRatio w v) (tlh_integral_mixRatio hw hw1 v) (integrable_mixRatio_sq w v) T
  rw [integral_mixRatio_sq, ← mixGauss_eq_withDensity hw v] at h
  refine le_trans ?_ h
  have hp := isProbabilityMeasure_mixGauss (v := v) hw hw1
  have hmeas : ∀ _ : Fin T, AEMeasurable (fun x : ℝ => (σ : ℝ) * x) (gaussianReal 0 1) := fun _ => by fun_prop
  have e1 : hospitalProdRun w σ T = (Measure.pi fun _ : Fin T => mixGauss w v).map fun x i => (σ : ℝ) * x i := by
    rw [Measure.pi_map_pi (f := fun _ x => (σ : ℝ) * x) fun _ => by fun_prop, hospitalProdRun, tlh_output_eq_map w hσ']
    rfl
  have e2 : noiseRun σ T = (Measure.pi fun _ : Fin T => gaussianReal 0 1).map fun x i => (σ : ℝ) * x i := by
    rw [Measure.pi_map_pi (f := fun _ x => (σ : ℝ) * x) fun _ => by fun_prop, noiseRun]
    have h0 := tlh_scale hσ' 0
    rw [zero_div] at h0
    rw [← h0]
    rfl
  rw [hospitalTV, e1, e2]
  exact hockeyStick_map_le 0 _ _ (by fun_prop)

end Steps

/-! ### The two certificates -/

private lemma inv_sqrt_two_pi_ge : 0.3989422 ≤ (√(2 * Real.pi))⁻¹ := by
  have hs : 0 < √(2 * Real.pi) := by positivity
  rw [le_inv_comm₀ (by norm_num) hs]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have := Real.pi_lt_d6
  norm_num at this ⊢
  linarith

private lemma lt_Phi {n : ℕ} (hn : Even n) {x b : ℝ} (hx : 0 ≤ x) (hG : 0 ≤ gaussSeries n x)
    (hb : b < 1 / 2 + 0.3989422 * gaussSeries n x) : b < Phi x := by
  have h := Phi_series_alternating n hx
  rw [hn.neg_one_pow, one_mul] at h
  linarith [mul_le_mul_of_nonneg_right inv_sqrt_two_pi_ge hG]

private lemma Phi_seven_halves : 0.9997672 < Phi (7 / 2) := by
  have h : (0.9997672 - 1 / 2) / 0.3989422 < gaussSeries 30 (7 / 2) := by
    simp only [gaussSeries, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  exact lt_Phi (by decide) (by norm_num) (le_trans (by norm_num) h.le) (by rw [div_lt_iff₀ (by norm_num)] at h; linarith)

private lemma Phi_neg_three_halves : Phi (-(3 / 2)) < 0.066808 := by
  have h : (0.933192 - 1 / 2) / 0.3989422 < gaussSeries 10 (3 / 2) := by
    simp only [gaussSeries, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have := lt_Phi (by decide) (by norm_num) (le_trans (by norm_num) h.le)
    (show (0.933192 : ℝ) < _ by rw [div_lt_iff₀ (by norm_num)] at h; linarith)
  rw [Phi_neg]; linarith

/-- The event gain is increasing in `a` and decreasing in `b` (only `b ≤ a` is needed). -/
private lemma gain_mono {a₀ a b₀ b : ℝ} (ha : a₀ ≤ a) (hb0 : 0 ≤ b) (hb : b ≤ b₀) (hab : b₀ ≤ a₀) (n : ℕ) :
    a₀ ^ n - (0.99 * a₀ + 0.01 * b₀) ^ n ≤ a ^ n - (0.99 * a + 0.01 * b) ^ n := by
  have ha0 : 0 ≤ a := by linarith
  have hm : (0.99 * a + 0.01 * b) ^ n ≤ (0.99 * a + 0.01 * b₀) ^ n := by gcongr
  refine le_trans ?_ (sub_le_sub_left hm _)
  -- `xⁿ - yⁿ = (x - y) ∑ xⁱ yⁿ⁻¹⁻ⁱ`; both factors increase
  rw [← (Commute.all _ _).geom_sum₂_mul, ← (Commute.all _ _).geom_sum₂_mul]
  have h0 : 0 ≤ b₀ := hb0.trans hb
  have h1 : 0 ≤ a₀ := h0.trans hab
  refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
  gcongr

/-- **Two-level sampling after `100` steps.** `K = 10`, `h = 1/100`, `u = 1`, `σ = 2`. -/
theorem twoLevel_hundred_gt : ENNReal.ofReal 0.5944 < hospitalTV (hospitalWeight 10 (1 / 100) 1) 2 100 := by
  have h := le_hospitalTV (σ := 2) (by norm_num) (hospitalWeight_nonneg (K := 10) (h := 1 / 100) (u := 1) (by norm_num) (by norm_num)
    (by norm_num) le_rfl) (sum_hospitalWeight 10 (1 / 100) 1) 100 7
  have e : ∑ j : Fin (10 + 1), hospitalWeight 10 (1 / 100) 1 j * Phi ((7 - ((j : ℕ) : ℝ)) / (2 : ℝ≥0))
      = 0.99 * Phi (7 / 2) + 0.01 * Phi (-(3 / 2)) := by
    simp only [Fin.sum_univ_succ, hospitalWeight, binomWeight]
    norm_num
  rw [e] at h
  refine lt_of_lt_of_le ?_ h
  have hb0 : 0 ≤ Phi (-(3 / 2)) := measureReal_nonneg
  have hg := gain_mono Phi_seven_halves.le hb0 Phi_neg_three_halves.le (by norm_num) 100
  have hn : (0.5944 : ℝ) < 0.9997672 ^ 100 - (0.99 * 0.9997672 + 0.01 * 0.066808) ^ 100 := by norm_num
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
  simpa using hn.trans_le hg

private lemma exp_quarter : Real.exp (1 / 4) ≤ 1.284026 := by
  refine (Real.exp_bound' (x := 1 / 4) (by norm_num) (by norm_num) (n := 6) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The second moment of the flat step. -/
private lemma flat_moment : ∑ i : Fin (10 + 1), ∑ j : Fin (10 + 1), binomWeight 10 (1 / 100 * 1) i * binomWeight 10 (1 / 100 * 1) j
    * Real.exp (((i : ℕ) : ℝ) / (2 : ℝ≥0) * (((j : ℕ) : ℝ) / (2 : ℝ≥0))) ≤ 1.002919 := by
  have hb : ∀ i j : Fin (10 + 1), Real.exp (((i : ℕ) : ℝ) / (2 : ℝ≥0) * (((j : ℕ) : ℝ) / (2 : ℝ≥0))) ≤ 1.284026 ^ ((i : ℕ) * (j : ℕ)) :=
    fun i j => by
      have : ((i : ℕ) : ℝ) / (2 : ℝ≥0) * (((j : ℕ) : ℝ) / (2 : ℝ≥0)) = (((i : ℕ) * (j : ℕ) : ℕ) : ℝ) * (1 / 4) := by
        push_cast; ring
      rw [this, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_quarter _
  have hw := binomWeight_nonneg_of_mem (K := 10) (p := 1 / 100 * 1) (by norm_num) (by norm_num)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hb i j) (mul_nonneg (hw i) (hw j))).trans ?_
  -- the inner sum is a power (binomial theorem)
  have e : ∀ i : Fin (10 + 1), ∑ j : Fin (10 + 1), binomWeight 10 (1 / 100 * 1) i * binomWeight 10 (1 / 100 * 1) j
      * (1.284026 : ℝ) ^ ((i : ℕ) * (j : ℕ)) = binomWeight 10 (1 / 100 * 1) i * ((99 + 1.284026 ^ (i : ℕ)) / 100) ^ 10 := fun i => by
    simp only [binomWeight]
    rw [show ((99 + (1.284026 : ℝ) ^ (i : ℕ)) / 100) = 1 / 100 * 1.284026 ^ (i : ℕ) + 99 / 100 by ring, add_pow, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => (Nat.choose 10 (i : ℕ) : ℝ) * (1 / 100 * 1) ^ (i : ℕ)
        * (1 - 1 / 100 * 1) ^ (10 - (i : ℕ)) * ((Nat.choose 10 j : ℝ) * (1 / 100 * 1) ^ j
        * (1 - 1 / 100 * 1) ^ (10 - j)) * (1.284026 : ℝ) ^ ((i : ℕ) * j)) (10 + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul, mul_pow]
    norm_num
    ring
  simp only [e]
  simp only [Fin.sum_univ_succ, binomWeight]
  norm_num [Nat.choose]

/-- **Flat sampling after `100` steps.** `K = 10`, the rate `h u = 1/100`, `σ = 2`. -/
theorem flat_hundred_lt : hospitalTV (binomWeight 10 (1 / 100 * 1)) 2 100 < ENNReal.ofReal 0.2909 := by
  have hw := binomWeight_nonneg_of_mem (K := 10) (p := 1 / 100 * 1) (by norm_num) (by norm_num)
  refine (hospitalTV_le (by norm_num) hw (sum_binomWeight 10 _) 100).trans_lt ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num), div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
  have h0 : 0 ≤ ∑ i : Fin (10 + 1), ∑ j : Fin (10 + 1), binomWeight 10 (1 / 100 * 1) i * binomWeight 10 (1 / 100 * 1) j
    * Real.exp (((i : ℕ) : ℝ) / (2 : ℝ≥0) * (((j : ℕ) : ℝ) / (2 : ℝ≥0))) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (Real.exp_pos _).le
  have h1 := pow_le_pow_left₀ h0 flat_moment 100
  have h2 : (1.002919 : ℝ) ^ 100 < (0.2909 * 2) ^ 2 + 1 := by norm_num
  linarith

/-! ### The reversal -/

/-- One step: the strict order of `hospital_tv_lt`, as a hockey-stick divergence at `ε = 0`. -/
theorem hospitalTV_one_lt {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    hospitalTV (hospitalWeight K h u) σ 1 < hospitalTV (binomWeight K (h * u)) σ 1 := by
  have hq1 : h * u < 1 := by nlinarith
  have hq0 : 0 < h * u := by positivity
  rw [hospitalTV_one (hospitalWeight_nonneg h0.le h1.le u0.le u1) (sum_hospitalWeight K h u),
    hospitalTV_one (binomWeight_nonneg_of_mem hq0.le hq1.le) (sum_binomWeight K _)]
  obtain ⟨εs, hpos, -, -, hlow, -⟩ := hospital_unique_crossing hK h0 h1 u0 u1 hσ
  refine hlow 0 ?_ hpos
  rw [Real.exp_zero]
  exact pow_lt_one₀ (by linarith) (by linarith) (by omega)

/-- **The order reverses under composition.** One hospital with `K = 10` patients, `h = 1/100`, `u = 1`, `σ = 2`. After one step
two-level sampling has the strictly smaller total variation distance. After `100` steps it has the strictly larger one: more than
`0.5944` against less than `0.2909`. -/
theorem hospital_tv_reversal :
    hospitalTV (hospitalWeight 10 (1 / 100) 1) 2 1 < hospitalTV (binomWeight 10 (1 / 100 * 1)) 2 1 ∧
      hospitalTV (binomWeight 10 (1 / 100 * 1)) 2 100 < ENNReal.ofReal 0.2909 ∧
      ENNReal.ofReal 0.5944 < hospitalTV (hospitalWeight 10 (1 / 100) 1) 2 100 ∧
      hospitalTV (binomWeight 10 (1 / 100 * 1)) 2 100 < hospitalTV (hospitalWeight 10 (1 / 100) 1) 2 100 :=
  ⟨hospitalTV_one_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num), flat_hundred_lt, twoLevel_hundred_gt,
    flat_hundred_lt.trans (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by norm_num)) twoLevel_hundred_gt)⟩

/-- **Flat sampling, adaptive steps.** The upper bound also holds for `100` adaptive steps, if for each step and each history the pair
of the step is dominated by the flat pair. -/
theorem flat_adaptive_hundred_lt {Y : Type*} [MeasurableSpace Y] {κ κ' : ∀ t : ℕ, Kernel (Fin t → Y) Y}
    [∀ t, IsMarkovKernel (κ t)] [∀ t, IsMarkovKernel (κ' t)]
    (h : ∀ t hist, Dominates (hospitalOutput (binomWeight 10 (1 / 100 * 1)) 2) (gaussianReal 0 (2 ^ 2)) (κ t hist) (κ' t hist)) :
    hockeyStick 0 (adaptiveRun κ 100) (adaptiveRun κ' 100) < ENNReal.ofReal 0.2909 := by
  have := isProbabilityMeasure_hospitalOutput (binomWeight_nonneg_of_mem (K := 10) (p := 1 / 100 * 1) (by norm_num) (by norm_num))
    (sum_binomWeight 10 _) 2
  exact (dominates_adaptiveRun (P := fun _ => hospitalOutput (binomWeight 10 (1 / 100 * 1)) 2)
    (Q := fun _ => gaussianReal 0 (2 ^ 2)) h 100 0).trans_lt flat_hundred_lt

end DPLean
