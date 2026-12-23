import DPLean.Allocation.OrderSharp
import DPLean.Renyi.Basic

/-!
# Participation samplers: the Rényi moment of order 2

A record takes part in a random set `S` of the `T` steps. The sampler is uniform on a nonempty family `F` of sets (for an empty
family all objects of this file are zero and have no probability meaning). The mechanism releases
`C G + Z` with a strategy matrix `C` and standard normal noise `Z`. With aligned inputs and the signal `a = 1 / σ`, the output with
the record is a mixture of Gaussian laws (`samplerMix`), and the output without the record is standard normal noise.

* `lintegral_rnDeriv_samplerMix_sq`, `renyiLE_two_samplerMix_iff`: the Rényi moment of order 2 is the sum
  `gramMoment C F a = E exp (a² ⟪C 1_S, C 1_S'⟫)` over two independent draws. For `C = 1` it is `pairMoment F t = E t ^ |S ∩ S'|`
  with `t = exp (a²)`. **This formula is known** (for example Lemma 3.1 of Che and Xu, arXiv 2609.01944).
* Three families: `circFam` (circular minimum separation `b`), `linFam` (minimum separation `b` on a line) and `nestedFam` (all
  steps in one residue class modulo `b`). The samplers are from McKenna and Ganesh, arXiv 2610.12712.
* Two exact examples. `nested_lt_lin_four`: for `T = 4`, `K = 2`, `b = 2` and `C = 1`, minimum separation on a line has a larger
  moment than the nested sampler exactly for `1 < t < 5/3`. `band_nested_lt_circ`: for `T = 9`, `K = 2`, `b = 3` and the banded
  matrix `bandC` (the identity plus the first lower diagonal, no wrap), circular minimum separation has a larger moment than the
  nested sampler exactly if `7 t² < 5 t + 8`, that is `1 < t < (5 + √249) / 14 ≈ 1.4843`. So the comparison
  of `DPLean.Correlated.CircularNested` (`C = 1`) does not extend to banded strategies.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace DPLean

/-- The output with the record: the sampler is uniform on the nonempty family `F`, the strategy matrix is `C`, the inputs are aligned
and the signal is `a`. The step `c` has the mean `a * ∑ j ∈ S, C c j` and standard normal noise. For an empty `F` this is the zero
measure. Any real matrix is allowed; a causal mechanism needs a lower triangular `C`. -/
noncomputable def samplerMix {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) : Measure (Fin T → ℝ) :=
  ∑ S ∈ F, (F.card : ℝ≥0∞)⁻¹ • Measure.pi fun c => gaussianReal (a * ∑ j ∈ S, C c j) 1

/-- The likelihood ratio of `samplerMix` to the standard normal noise. -/
noncomputable def samplerRatio {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) (y : Fin T → ℝ) : ℝ :=
  (∑ S ∈ F, ∏ c, stepRatio (a * ∑ j ∈ S, C c j) (y c)) / F.card

/-- The second moment `E exp (a² ⟪C 1_S, C 1_S'⟫)` for two independent uniform draws from `F`. -/
noncomputable def gramMoment {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) : ℝ :=
  (∑ S ∈ F, ∑ S' ∈ F, Real.exp (a ^ 2 * ∑ c, (∑ j ∈ S, C c j) * (∑ j ∈ S', C c j))) / (F.card : ℝ) ^ 2

/-- The second moment `E t ^ |S ∩ S'|` for two independent uniform draws from `F`. -/
noncomputable def pairMoment {ι : Type*} [DecidableEq ι] (F : Finset (Finset ι)) (t : ℝ) : ℝ :=
  (∑ S ∈ F, ∑ S' ∈ F, t ^ (S ∩ S').card) / (F.card : ℝ) ^ 2

/-! ### Helper lemmas: Gaussian product laws and their densities -/

private lemma measurable_stepRatio_smo (a : ℝ) : Measurable (stepRatio a) := by unfold stepRatio; fun_prop

private lemma stepRatio_nonneg_smo (a z : ℝ) : 0 ≤ stepRatio a z := (Real.exp_pos _).le

/-- The density of `N(a, 1)` with respect to `N(0, 1)` is `stepRatio a`. -/
private lemma gaussianReal_eq_withDensity_smo (a : ℝ) :
    gaussianReal a 1 = (gaussianReal 0 1).withDensity fun z => ENNReal.ofReal (stepRatio a z) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_stepRatio_smo a).ennreal_ofReal]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, stepRatio]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  push_cast
  ring

private lemma integrable_stepRatio_smo (a : ℝ) : Integrable (stepRatio a) (gaussianReal 0 1) := by
  have h : stepRatio a = fun z => Real.exp (-(a ^ 2 / 2)) * Real.exp (a * z) := by
    ext z; rw [stepRatio, ← Real.exp_add]; congr 1; ring
  rw [h]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

private lemma integral_stepRatio_smo (a : ℝ) : ∫ z, stepRatio a z ∂(gaussianReal 0 1) = 1 := by
  have h : gaussianReal a 1 Set.univ = 1 := measure_univ
  rw [gaussianReal_eq_withDensity_smo a, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_stepRatio_smo a) (ae_of_all _ fun z => stepRatio_nonneg_smo a z)] at h
  exact ENNReal.ofReal_eq_one.1 h

private lemma stepRatio_mul_smo (u v z : ℝ) : stepRatio u z * stepRatio v z = Real.exp (u * v) * stepRatio (u + v) z := by
  simp only [stepRatio, ← Real.exp_add]; congr 1; ring

/-- The density of a product of shifted normal laws. -/
private lemma pi_gaussianReal_eq_withDensity {T : ℕ} (u : Fin T → ℝ) :
    Measure.pi (fun c => gaussianReal (u c) 1)
      = (Measure.pi fun _ : Fin T => gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (∏ c, stepRatio (u c) (y c)) := by
  refine Measure.pi_eq fun t ht => ?_
  have hX : ∀ k, Measurable ((t k).indicator fun x => ENNReal.ofReal (stepRatio (u k) x)) := fun k =>
    (measurable_stepRatio_smo (u k)).ennreal_ofReal.indicator (ht k)
  have hind := iIndepFun_pi (μ := fun _ : Fin T => gaussianReal 0 1) fun k => (hX k).aemeasurable
  have h1 : ∀ z : Fin T → ℝ,
      (Set.univ.pi t).indicator (fun z => ENNReal.ofReal (∏ k, stepRatio (u k) (z k))) z
        = ∏ k, (t k).indicator (fun x => ENNReal.ofReal (stepRatio (u k) x)) (z k) := fun z => by
    by_cases hz : z ∈ Set.univ.pi t
    · rw [Set.indicator_of_mem hz, ENNReal.ofReal_prod_of_nonneg fun k _ => stepRatio_nonneg_smo _ _]
      exact Finset.prod_congr rfl fun k _ => by rw [Set.indicator_of_mem (hz k (Set.mem_univ k))]
    · rw [Set.indicator_of_notMem hz]
      obtain ⟨k, hk⟩ : ∃ k, z k ∉ t k := by simpa using hz
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), ← lintegral_indicator (MeasurableSet.univ_pi ht), lintegral_congr h1,
    lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind fun k => (hX k).comp (measurable_pi_apply k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [gaussianReal_eq_withDensity_smo (u k), withDensity_apply _ (ht k), ← lintegral_indicator (ht k)]
  exact (measurePreserving_eval (fun _ : Fin T => gaussianReal 0 1) k).lintegral_comp (hX k)

/-- The product of two likelihood ratios is integrable. -/
private lemma integrable_prod_mul_prod {T : ℕ} (u v : Fin T → ℝ) :
    Integrable (fun y : Fin T → ℝ => (∏ c, stepRatio (u c) (y c)) * ∏ c, stepRatio (v c) (y c))
      (Measure.pi fun _ : Fin T => gaussianReal 0 1) := by
  simp only [← Finset.prod_mul_distrib, stepRatio_mul_smo]
  exact Integrable.fintype_prod (f := fun c z => Real.exp (u c * v c) * stepRatio (u c + v c) z)
    fun c => (integrable_stepRatio_smo _).const_mul _

/-- The mean of the product of two likelihood ratios. -/
private lemma integral_prod_mul_prod {T : ℕ} (u v : Fin T → ℝ) :
    ∫ y : Fin T → ℝ, (∏ c, stepRatio (u c) (y c)) * ∏ c, stepRatio (v c) (y c)
      ∂(Measure.pi fun _ : Fin T => gaussianReal 0 1) = Real.exp (∑ c, u c * v c) := by
  simp only [← Finset.prod_mul_distrib, stepRatio_mul_smo]
  rw [integral_fintype_prod_eq_prod (fun c z => Real.exp (u c * v c) * stepRatio (u c + v c) z), Real.exp_sum]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [integral_const_mul, integral_stepRatio_smo, mul_one]

private lemma measurable_prodRatio {T : ℕ} (u : Fin T → ℝ) : Measurable fun y : Fin T → ℝ => ∏ c, stepRatio (u c) (y c) :=
  Finset.measurable_fun_prod _ fun c _ => (measurable_stepRatio_smo (u c)).comp (measurable_pi_apply c)

private lemma samplerRatio_nonneg {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) (y : Fin T → ℝ) :
    0 ≤ samplerRatio C F a y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => stepRatio_nonneg_smo _ _) (Nat.cast_nonneg _)

private lemma measurable_samplerRatio {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) :
    Measurable (samplerRatio C F a) := by
  unfold samplerRatio
  exact (Finset.measurable_fun_sum _ fun S _ => measurable_prodRatio fun c => a * ∑ j ∈ S, C c j).div_const _

/-- The square of the likelihood ratio as a double sum. -/
private lemma samplerRatio_sq {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) (y : Fin T → ℝ) :
    samplerRatio C F a y ^ 2 = (∑ S ∈ F, ∑ S' ∈ F, (∏ c, stepRatio (a * ∑ j ∈ S, C c j) (y c))
      * ∏ c, stepRatio (a * ∑ j ∈ S', C c j) (y c)) / (F.card : ℝ) ^ 2 := by
  rw [samplerRatio, div_pow, sq (∑ S ∈ F, _), Finset.sum_mul_sum]

private lemma integrable_samplerRatio_sq {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) :
    Integrable (fun y => samplerRatio C F a y ^ 2) (Measure.pi fun _ : Fin T => gaussianReal 0 1) := by
  simp only [samplerRatio_sq]
  exact (integrable_finsetSum _ fun S _ => integrable_finsetSum _ fun S' _ => integrable_prod_mul_prod _ _).div_const _

/-- `samplerMix` has the density `samplerRatio`. -/
theorem samplerMix_eq_withDensity {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) :
    samplerMix C F a
      = (Measure.pi fun _ : Fin T => gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (samplerRatio C F a y) := by
  ext s hs
  have e : ∀ y, ENNReal.ofReal (samplerRatio C F a y)
      = ∑ S ∈ F, (F.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∏ c, stepRatio (a * ∑ j ∈ S, C c j) (y c)) := fun y => by
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp [samplerRatio]
    have hc : (0 : ℝ) < F.card := Nat.cast_pos.2 hF.card_pos
    rw [samplerRatio, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ENNReal.ofReal_inv_of_pos hc,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun S _ => Finset.prod_nonneg fun c _ => stepRatio_nonneg_smo _ _,
      Finset.mul_sum]
  have hm : ∀ S : Finset (Fin T), Measurable fun y : Fin T → ℝ => ENNReal.ofReal (∏ c, stepRatio (a * ∑ j ∈ S, C c j) (y c)) :=
    fun S => (measurable_prodRatio fun c => a * ∑ j ∈ S, C c j).ennreal_ofReal
  rw [withDensity_apply _ hs]
  simp only [e]
  rw [lintegral_finsetSum _ fun S _ => (hm S).const_mul _]
  simp only [samplerMix, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [lintegral_const_mul _ (hm S), pi_gaussianReal_eq_withDensity, withDensity_apply _ hs]

/-- The second moment of the likelihood ratio is `gramMoment` (known). -/
theorem integral_samplerRatio_sq {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) :
    ∫ y, samplerRatio C F a y ^ 2 ∂(Measure.pi fun _ : Fin T => gaussianReal 0 1) = gramMoment C F a := by
  simp only [samplerRatio_sq]
  rw [integral_div, gramMoment, integral_finsetSum _ fun S _ => integrable_finsetSum _ fun S' _ => integrable_prod_mul_prod _ _]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_finsetSum _ fun S' _ => integrable_prod_mul_prod _ _]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [integral_prod_mul_prod, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The same for the Radon–Nikodym derivative. -/
theorem lintegral_rnDeriv_samplerMix_sq {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) :
    ∫⁻ y, (samplerMix C F a).rnDeriv (Measure.pi fun _ : Fin T => gaussianReal 0 1) y ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin T => gaussianReal 0 1) = ENNReal.ofReal (gramMoment C F a) := by
  rw [← integral_samplerRatio_sq, ofReal_integral_eq_lintegral_ofReal (integrable_samplerRatio_sq C F a)
    (ae_of_all _ fun y => sq_nonneg _), samplerMix_eq_withDensity]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity (Measure.pi fun _ : Fin T => gaussianReal 0 1)
    (measurable_samplerRatio C F a).ennreal_ofReal] with y hy
  rw [hy, ENNReal.ofReal_rpow_of_nonneg (samplerRatio_nonneg C F a y) zero_le_two, Real.rpow_two]

/-- The Rényi divergence of order 2 of a sampler (remove direction) is at most `ε` if and only if `gramMoment ≤ exp ε`. For an empty
family both sides are true for each `ε`. -/
theorem renyiLE_two_samplerMix_iff {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a ε : ℝ) :
    RenyiLE 2 ε (samplerMix C F a) (Measure.pi fun _ : Fin T => gaussianReal 0 1) ↔ gramMoment C F a ≤ Real.exp ε := by
  have hac : samplerMix C F a ≪ Measure.pi fun _ : Fin T => gaussianReal 0 1 := by
    rw [samplerMix_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  rw [RenyiLE, lintegral_rnDeriv_samplerMix_sq, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    show ((2 : ℝ) - 1) * ε = ε by ring]
  exact and_iff_right hac

/-- Without correlation (`C = 1`) the moment is `E t ^ |S ∩ S'|` with `t = exp (a²)`. -/
theorem gramMoment_one {T : ℕ} (F : Finset (Finset (Fin T))) (a : ℝ) :
    gramMoment (1 : Matrix (Fin T) (Fin T) ℝ) F a = pairMoment F (Real.exp (a ^ 2)) := by
  rw [gramMoment, pairMoment]
  congr 1
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
  have h : ∑ c, (∑ j ∈ S, (1 : Matrix (Fin T) (Fin T) ℝ) c j) * (∑ j ∈ S', (1 : Matrix (Fin T) (Fin T) ℝ) c j)
      = ((S ∩ S').card : ℝ) := by
    simp only [Matrix.one_apply, Finset.sum_ite_eq]
    simp [← ite_and, ← Finset.mem_inter, Finset.inter_comm S' S]
  rw [h, mul_comm, Real.exp_nat_mul]

/-! ### Three families -/

/-- Circular minimum separation: `K` of the `T` steps, and the circular distance of two steps is at least `b`. -/
def circFam (T b K : ℕ) : Finset (Finset (Fin T)) :=
  (powersetCard K univ).filter fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → b ≤ (j : ℕ) - i ∧ (j : ℕ) - i + b ≤ T

/-- Minimum separation on a line: `K` of the `T` steps, and the distance of two steps is at least `b`. -/
def linFam (T b K : ℕ) : Finset (Finset (Fin T)) :=
  (powersetCard K univ).filter fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → b ≤ (j : ℕ) - i

/-- Nested: `K` of the `T` steps, all in one residue class modulo `b`. -/
def nestedFam (T b K : ℕ) : Finset (Finset (Fin T)) :=
  (powersetCard K univ).filter fun S => ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) % b = (j : ℕ) % b

/-! ### Helper lemmas: double sums of powers, grouped by the exponent -/

/-- A double sum of powers, grouped by the exponent. The two hypotheses are decidable for a concrete family. -/
private lemma sum_sum_pow_eq {α : Type*} (F : Finset α) (g : α → α → ℕ) (t : ℝ) (n : ℕ) (N : ℕ → ℕ)
    (hN : ∀ k < n, ((F ×ˢ F).filter fun p => g p.1 p.2 = k).card = N k)
    (hb : ((F ×ˢ F).filter fun p => ¬ g p.1 p.2 < n).card = 0) :
    ∑ S ∈ F, ∑ S' ∈ F, t ^ g S S' = ∑ k ∈ range n, (N k : ℝ) * t ^ k := by
  have hb' : ∀ p ∈ F ×ˢ F, g p.1 p.2 ∈ range n := fun p hp =>
    mem_range.2 (not_not.1 (filter_eq_empty_iff.1 (card_eq_zero.1 hb) hp))
  rw [← sum_product', ← sum_fiberwise_of_maps_to hb']
  refine sum_congr rfl fun k hk => ?_
  rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, hN k (mem_range.1 hk), nsmul_eq_mul]

/-! ### Example 1: minimum separation on a line against the nested sampler -/

theorem pairMoment_linFam_four (t : ℝ) : pairMoment (linFam 4 2 2) t = (3 * t ^ 2 + 4 * t + 2) / 9 := by
  have hc : (linFam 4 2 2).card = 3 := by decide +kernel
  have h := sum_sum_pow_eq (linFam 4 2 2) (fun S S' => (S ∩ S').card) t 3 (fun k => [2, 4, 3].getD k 0)
    (by decide +kernel) (by decide +kernel)
  rw [pairMoment, hc, h]
  simp only [sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  ring

theorem pairMoment_nestedFam_four (t : ℝ) : pairMoment (nestedFam 4 2 2) t = (t ^ 2 + 1) / 2 := by
  have hc : (nestedFam 4 2 2).card = 2 := by decide +kernel
  have h := sum_sum_pow_eq (nestedFam 4 2 2) (fun S S' => (S ∩ S').card) t 3 (fun k => [2, 0, 2].getD k 0)
    (by decide +kernel) (by decide +kernel)
  rw [pairMoment, hc, h]
  simp only [sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  ring

/-- For `T = 4`, `K = 2`, `b = 2`: with much noise (`1 < t < 5/3`, `t = exp (1/σ²)`) minimum separation on a line is worse than the
nested sampler. -/
theorem nested_lt_lin_four {t : ℝ} (h1 : 1 < t) (h2 : t < 5 / 3) :
    pairMoment (nestedFam 4 2 2) t < pairMoment (linFam 4 2 2) t := by
  rw [pairMoment_linFam_four, pairMoment_nestedFam_four]
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

/-- With little noise (`5/3 < t`) the order is the opposite one. -/
theorem lin_lt_nested_four {t : ℝ} (h : 5 / 3 < t) : pairMoment (linFam 4 2 2) t < pairMoment (nestedFam 4 2 2) t := by
  rw [pairMoment_linFam_four, pairMoment_nestedFam_four]
  nlinarith [mul_pos (sub_pos.2 h) (show 0 < t - 1 by linarith)]

/-! ### Example 2: a banded strategy -/

/-- The banded Toeplitz matrix with the first column `(1, 1, 0, …)`, for 9 steps. -/
def bandC : Matrix (Fin 9) (Fin 9) ℝ := fun i j => if (i : ℕ) = j ∨ (i : ℕ) = j + 1 then 1 else 0

/-- The exponent `⟪bandC 1_S, bandC 1_S'⟫` as a natural number. -/
private def bandN (S S' : Finset (Fin 9)) : ℕ :=
  ∑ c : Fin 9, (S.filter fun j : Fin 9 => (c : ℕ) = j ∨ (c : ℕ) = j + 1).card
    * (S'.filter fun j : Fin 9 => (c : ℕ) = j ∨ (c : ℕ) = j + 1).card

private lemma exp_band_eq (a : ℝ) (S S' : Finset (Fin 9)) :
    Real.exp (a ^ 2 * ∑ c, (∑ j ∈ S, bandC c j) * (∑ j ∈ S', bandC c j)) = Real.exp (a ^ 2) ^ bandN S S' := by
  have h : ∑ c, (∑ j ∈ S, bandC c j) * (∑ j ∈ S', bandC c j) = (bandN S S' : ℝ) := by
    simp only [bandC, bandN, sum_boole]
    push_cast
    rfl
  rw [h, mul_comm, Real.exp_nat_mul]

theorem gramMoment_band_circ (a : ℝ) :
    gramMoment bandC (circFam 9 3 2) a
      = (32 + 130 * Real.exp (a ^ 2) + 102 * Real.exp (a ^ 2) ^ 2 + 46 * Real.exp (a ^ 2) ^ 3 + 14 * Real.exp (a ^ 2) ^ 4) / 324 := by
  have hc : (circFam 9 3 2).card = 18 := by decide +kernel
  simp only [gramMoment, exp_band_eq]
  rw [hc, sum_sum_pow_eq _ bandN _ 5 (fun k => [32, 130, 102, 46, 14].getD k 0) (by decide +kernel) (by decide +kernel)]
  simp only [sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  ring

theorem gramMoment_band_nested (a : ℝ) :
    gramMoment bandC (nestedFam 9 3 2) a
      = (4 + 38 * Real.exp (a ^ 2) + 30 * Real.exp (a ^ 2) ^ 2 + 2 * Real.exp (a ^ 2) ^ 3 + 7 * Real.exp (a ^ 2) ^ 4) / 81 := by
  have hc : (nestedFam 9 3 2).card = 9 := by decide +kernel
  simp only [gramMoment, exp_band_eq]
  rw [hc, sum_sum_pow_eq _ bandN _ 5 (fun k => [4, 38, 30, 2, 7].getD k 0) (by decide +kernel) (by decide +kernel)]
  simp only [sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  ring

/-- For the banded matrix, `T = 9`, `K = 2`, `b = 3`: with much noise (`7 t² < 5 t + 8`, that is `1 < t < (5 + √249) / 14 ≈ 1.4843`, `t = exp (a²)`)
circular minimum separation is worse than the nested sampler. -/
theorem band_nested_lt_circ {a : ℝ} (ha : a ≠ 0) (h : 7 * Real.exp (a ^ 2) ^ 2 < 5 * Real.exp (a ^ 2) + 8) :
    gramMoment bandC (nestedFam 9 3 2) a < gramMoment bandC (circFam 9 3 2) a := by
  have ht : 1 < Real.exp (a ^ 2) := Real.one_lt_exp_iff.2 (by positivity)
  rw [gramMoment_band_circ, gramMoment_band_nested]
  generalize Real.exp (a ^ 2) = t at *
  -- the difference is `(t - 1)² (8 + 5 t - 7 t²) / 162`
  have h1 : 0 < (t - 1) ^ 2 * (8 + 5 * t - 7 * t ^ 2) := mul_pos (pow_pos (sub_pos.2 ht) 2) (by linarith)
  linarith

/-- With little noise the order is the opposite one. -/
theorem band_circ_lt_nested {a : ℝ} (h : 5 * Real.exp (a ^ 2) + 8 < 7 * Real.exp (a ^ 2) ^ 2) :
    gramMoment bandC (circFam 9 3 2) a < gramMoment bandC (nestedFam 9 3 2) a := by
  rw [gramMoment_band_circ, gramMoment_band_nested]
  generalize Real.exp (a ^ 2) = t at *
  have ht : t - 1 ≠ 0 := fun h0 => by
    obtain rfl : t = 1 := by linarith
    norm_num at h
  have h1 : 0 < (t - 1) ^ 2 * (7 * t ^ 2 - 5 * t - 8) := mul_pos (by positivity) (by linarith)
  linarith

end DPLean
