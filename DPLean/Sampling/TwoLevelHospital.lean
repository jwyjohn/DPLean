import DPLean.Sampling.UserSamplingAllRates
import DPLean.Sampling.ConvexOrderKL
import DPLean.Nested.TwoMixture
import DPLean.OneDirection.Mixtures

/-!
# Two-level sampling against flat sampling: privacy of one hospital

## The setting

One training step uses the patients of many hospitals. The privacy unit is one hospital: the neighbour data set does not have this
hospital and its `K` patients. Two samplers are compared.

* Two-level sampling: the hospital takes part with the probability `h`. If it takes part, each of its patients is sampled with the
  probability `u`. The number of its sampled patients has the law `hospitalWeight K h u`.
* Flat sampling: each patient is sampled with the probability `h u`. The number has the law `binomWeight K (h * u)`.

Both numbers have the mean `K h u` (`hospitalWeight_mean_eq`). The output with the hospital is `hospitalOutput w σ`, the mixture
`∑ j, w j • N(j, σ²)`. The output without the hospital is `N(0, σ²)`.

The model assumptions:

* The observer receives the sum with Gaussian noise. The comparison is about this noisy sum. A fixed transformation of it keeps the
  upper bounds, but a strict comparison can disappear after the transformation.
* The indicator of the hospital, the indicators of the patients and the number of sampled patients stay hidden.
* The contribution of each patient has at most the norm `1`. The sum of the hospital is not clipped again.
* The sampling probabilities are fixed. They do not depend on the protected data.
* Neighbours differ by the addition or the removal of the hospital.
* There is one step, and both samplers have the same noise `σ`.

## The results

Let `K ≥ 2`, `0 < h < 1`, `0 < u ≤ 1` and `σ > 0`.

* `hospitalCurve_unique_crossing` (both directions together), `hospital_unique_crossing` (remove direction),
  `hospital_existsUnique_crossing`: there is one level `εs > 0`. Two-level sampling has the strictly smaller `δ` for `0 ≤ ε < εs`,
  and the strictly larger `δ` for each `ε > εs`.
* `hospital_add_direction`: in the add direction two-level sampling is not worse for each `ε ≥ 0`.
* `hospital_tv_lt`: at `ε = 0` (total variation distance) two-level sampling is strictly better.
* `hospital_tvNoise_lt_iff`: for a target `δ > 0` at `ε = 0`, two-level sampling needs strictly less noise if and only if
  `δ < 1 - (1 - h u) ^ K`.
* `hospital_renyi_lt`: in the remove direction the Rényi divergence of each order `α > 1` and the Kullback–Leibler divergence are
  strictly larger for two-level sampling. `hospital_convexLE` is the convex order behind this.
* `hospitalWeight_sign`, `hospitalWeight_div`: the difference of the two count laws has the signs `+, -, +`.

Two results are more general than the two samplers.

* `mixGauss_unique_crossing`: two finite Gaussian location mixtures on the same nonnegative shifts, with weights `p` and `q`. The
  hypotheses: the shift zero occurs once (`i₀`) and the largest shift occurs once (`i₁`); `p` has strictly more weight than `q` at
  these two shifts; and the sign condition `0 ≤ (p i - q i) * ((v i - x) * (v i - y))` holds for two positive numbers `x`, `y`.
  Then, in the remove direction (mixture against noise), the two privacy curves are equal for `e ^ ε ≤ q i₀` and cross exactly once
  in the range `e ^ ε > q i₀`. Equal means are not necessary.
* `mixMoment_lt_of_convexLE`, `mixEntropy_lt_of_convexLE`: the strict forms of the comparison of moments from the convex order.

The practical meaning. For the privacy of a hospital, two-level sampling is better in the range of small `ε` (below `εs`), and flat
sampling is better in the range of large `ε` (above `εs`). The level `εs` depends on the noise. Numerical values (not proved here):
for `K = 10`, `h = u = 0.1`, the level is about `0.066` for `σ = 1` and about `1.21` for `σ = 0.4`. So a comparison at one `ε`, or a
comparison of Rényi divergences only, does not decide which sampler is better at another `ε`.

## The proof

The difference of the two likelihood ratios is an exponential sum with the sign pattern `+, -, +`. After multiplication by an
exponential function it first decreases and then increases (`tlh_quasiconvex`). Its mean under the noise is `0`, so it is negative
at some point and it has exactly two zeros. Between the two zeros the ratio of two-level sampling is the smaller one. Both ratios are
strictly increasing. So the difference of the curves `t ↦ ∫ (L - t)₊` is negative up to the first common value of the ratios, strictly
increasing up to the second common value, and positive after it (`hospitalCall_crossing`). This proof has no derivative in `t`.

The level is positive because of the strict comparison at `ε = 0`. This comparison uses `elsTV_div_antitoneOn`: the total variation
distance divided by the rate does not increase in the rate. `elsTV_hospital_lt` is the strict form. If the quotient were constant
between two rates, the derivative at a best threshold would be `0`, but the multiplier inequality shows that it is negative.

## Limits

* The theorems compare the pair (mixture, noise) of each sampler. The report below has a proof on paper that these pairs dominate the
  step for each choice of the gradients and that equal gradients attain them. That proof is not in this file.
  (`DPLean.OneDirection.GroupStep` has such a result for flat sampling.) The count laws are definitions here; this file does not
  derive them from the random indicators.
* There is one step. The crossing result says nothing about the `(ε, δ)` curve of many steps.
* The theorems give no formula for `εs`.
* If the list of the hospitals that take part is published, the comparison does not apply. If the sum is divided by the realized batch
  size, another analysis is necessary.
* The unit is the hospital. For the unit "one patient" two-level sampling is a different question.

## Earlier work

The source is the referee report `reviews/codex_scan6_sampling_check.md`, Section A1.

* The total variation part is partly known. arXiv 2401.10294 (Lemma 2.9, Theorem 3.1 and Section 3.3) has the dominating pairs for
  flat sampling. The monotone quotient is `elsTV_div_antitoneOn` of this library.
* arXiv 2407.07737 has the accountants for example-level and user-level sampling, its Conjecture 1, and a Rényi comparison for integer
  orders (Lemma 1). After a change of the scale its user-level sampler is the case `u = 1` here. The Rényi part of this file follows
  easily from this and from the convex-order results of the library.
* arXiv 2403.04867v3 (Theorem 3.8) has a tight formula for group mixtures. arXiv 2408.09943 (Theorem 4.1) has a Rényi bound with a
  binomial mean. arXiv 2502.02410v3 (Section 4.5) discusses the trade-off between two sampling levels for subsequences.
* We did not find the unique crossing of the two mixtures, the strict comparison at `ε = 0` for general `u`, or its exact noise
  interval in another source.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

open private mixGauss_eq_withDensity from DPLean.Sampling.ConvexOrderLimits
open private sum_binomWeight_mul lt_tvNoise_els mixTV_els from DPLean.Sampling.UserSamplingAllRates
open private binE binE_eq binE_one binE_sub binE_const_mul hasDerivAt_binE gain binE_gain_le exists_threshold
  exists_gain_multiplier from DPLean.Sampling.BinomialTVRatio
open private ExpGrowth ExpGrowth.integrable ExpGrowth.const ExpGrowth.add ExpGrowth.mul ExpGrowth.rpow mixRatio_growth
  log_mixRatio_growth exists_pos_of_sum_eq_one integral_mul_mixRatio_le convexOn_log_mixRatio convexOn_mixRatio_rpow rpow_tangent mul_log_tangent
  from DPLean.Sampling.ConvexOrder

variable {ι : Type*} [Fintype ι]

/-! ### The privacy curve of one likelihood ratio -/

/-- The integral `∫ (L - t)₊ dμ`. If `L` is the likelihood ratio of `P` against `μ`, this is the hockey-stick divergence of `P` from
`μ` at the level `t = e ^ ε`. -/
noncomputable def hospitalCall (μ : Measure ℝ) (L : ℝ → ℝ) (t : ℝ) : ℝ := ∫ z, max (L z - t) 0 ∂μ

section Call

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : ℝ → ℝ}

private lemma tlh_integrable_call (hA : Integrable A μ) (t : ℝ) : Integrable (fun z => max (A z - t) 0) μ :=
  (hA.sub (integrable_const t)).pos_part

private lemma tlh_integrable_put (hA : Integrable A μ) (t : ℝ) : Integrable (fun z => max (t - A z) 0) μ :=
  ((integrable_const t).sub hA).pos_part

/-- The call and the put differ by the mean minus the level. -/
private lemma tlh_call_eq_put (hA : Integrable A μ) (t : ℝ) :
    hospitalCall μ A t = (∫ z, A z ∂μ) - t + ∫ z, max (t - A z) 0 ∂μ := by
  have e : ∀ z, max (A z - t) 0 = (A z - t) + max (t - A z) 0 := fun z => by
    rcases le_total (A z) t with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have h1 : ∫ z, (A z - t) ∂μ = (∫ z, A z ∂μ) - t := by
    rw [integral_sub hA (integrable_const t)]; simp
  unfold hospitalCall
  simp only [e]
  have h2 : Integrable (fun z => A z - t) μ := hA.sub (integrable_const t)
  rw [integral_add h2 (tlh_integrable_put hA t), h1]

private lemma tlh_continuous_call (hA : Integrable A μ) : Continuous (hospitalCall μ A) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  unfold hospitalCall
  rw [← integral_sub (tlh_integrable_call hA s) (tlh_integrable_call hA t)]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := |s - t|)
    (f := fun z => max (A z - s) 0 - max (A z - t) 0) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
      rw [show A z - s - (A z - t) = -(s - t) by ring, abs_neg])
  simpa using h

/-- **The crossing lemma for likelihood ratios.** `A` and `B` are two continuous strictly increasing functions with the same mean.
`A` is larger than `B` outside an interval `[z₁, z₂]` and smaller inside. Then the two curves `t ↦ ∫ (A - t)₊` and `t ↦ ∫ (B - t)₊`
cross once: there is a level `s` between `A z₁` and `A z₂` such that the curve of `A` is strictly smaller below `s` (at each level
above the infimum of `B`) and strictly larger above `s` (at each level below the supremum of `A`). -/
theorem hospitalCall_crossing [μ.IsOpenPosMeasure] (hAc : Continuous A) (hBc : Continuous B) (hAm : StrictMono A)
    (hBm : StrictMono B) (hA : Integrable A μ) (hB : Integrable B μ) (hAB : ∫ z, A z ∂μ = ∫ z, B z ∂μ) {z₁ z₂ : ℝ}
    (h12 : z₁ < z₂) (h1 : A z₁ = B z₁) (h2 : A z₂ = B z₂) (hl : ∀ z < z₁, B z < A z)
    (hm : ∀ z, z₁ < z → z < z₂ → A z < B z) (hr : ∀ z, z₂ < z → B z < A z) :
    ∃ s, A z₁ < s ∧ s < A z₂ ∧ hospitalCall μ A s = hospitalCall μ B s ∧
      (∀ t < s, (∃ z, B z < t) → hospitalCall μ A t < hospitalCall μ B t) ∧
      (∀ t, s < t → (∃ z, t < A z) → hospitalCall μ B t < hospitalCall μ A t) := by
  -- above the second common value
  have hhigh : ∀ t, A z₂ ≤ t → (∃ z, t < A z) → hospitalCall μ B t < hospitalCall μ A t := fun t ht ⟨z₀, hz₀⟩ => by
    rw [← sub_pos]
    unfold hospitalCall
    rw [← integral_sub (tlh_integrable_call hA t) (tlh_integrable_call hB t)]
    refine integral_pos_of_integrable_nonneg_nonzero (x := z₀) (by fun_prop)
      ((tlh_integrable_call hA t).sub (tlh_integrable_call hB t)) (fun z => ?_) ?_
    · rw [Pi.zero_apply, sub_nonneg]
      rcases le_or_gt z z₂ with hz | hz
      · rw [max_eq_right (a := B z - t) (by linarith [hBm.monotone hz])]; exact le_max_right _ _
      · exact max_le_max (by linarith [hr z hz]) le_rfl
    · have hz : z₂ < z₀ := hAm.lt_iff_lt.1 (ht.trans_lt hz₀)
      rw [max_eq_left (a := A z₀ - t) (by linarith)]
      have : max (B z₀ - t) 0 < A z₀ - t := max_lt (by linarith [hr z₀ hz]) (by linarith)
      exact (sub_pos.2 this).ne'
  -- below the first common value
  have hlow : ∀ t, t ≤ A z₁ → (∃ z, B z < t) → hospitalCall μ A t < hospitalCall μ B t := fun t ht ⟨z₀, hz₀⟩ => by
    rw [tlh_call_eq_put hA, tlh_call_eq_put hB, hAB, add_lt_add_iff_left, ← sub_pos,
      ← integral_sub (tlh_integrable_put hB t) (tlh_integrable_put hA t)]
    refine integral_pos_of_integrable_nonneg_nonzero (x := z₀) (by fun_prop)
      ((tlh_integrable_put hB t).sub (tlh_integrable_put hA t)) (fun z => ?_) ?_
    · rw [Pi.zero_apply, sub_nonneg]
      rcases le_or_gt z₁ z with hz | hz
      · rw [max_eq_right (a := t - A z) (by linarith [hAm.monotone hz])]; exact le_max_right _ _
      · exact max_le_max (by linarith [hl z hz]) le_rfl
    · have hz : z₀ < z₁ := hBm.lt_iff_lt.1 (by linarith)
      rw [max_eq_left (a := t - B z₀) (by linarith)]
      have : max (t - A z₀) 0 < t - B z₀ := max_lt (by linarith [hl z₀ hz]) (by linarith)
      exact (sub_pos.2 this).ne'
  -- between the two common values the difference is strictly increasing
  set D : ℝ → ℝ := fun t => hospitalCall μ A t - hospitalCall μ B t with hD
  have hmid : ∀ s t, A z₁ ≤ s → s < t → t ≤ A z₂ → D s < D t := fun s t hs hst ht => by
    obtain ⟨z₀, -, hz₀⟩ := intermediate_value_Icc h12.le hAc.continuousOn
      (show (s + t) / 2 ∈ Set.Icc (A z₁) (A z₂) from ⟨by linarith, by linarith⟩)
    have hz1 : z₁ < z₀ := hAm.lt_iff_lt.1 (by linarith)
    have hz2 : z₀ < z₂ := hAm.lt_iff_lt.1 (by linarith)
    have iA : Integrable (fun z => max (A z - t) 0 - max (A z - s) 0) μ :=
      (tlh_integrable_call hA t).sub (tlh_integrable_call hA s)
    have iB : Integrable (fun z => max (B z - t) 0 - max (B z - s) 0) μ :=
      (tlh_integrable_call hB t).sub (tlh_integrable_call hB s)
    have e : D t - D s = ∫ z, ((max (A z - t) 0 - max (A z - s) 0) - (max (B z - t) 0 - max (B z - s) 0)) ∂μ := by
      rw [integral_sub iA iB, integral_sub (tlh_integrable_call hA t) (tlh_integrable_call hA s),
        integral_sub (tlh_integrable_call hB t) (tlh_integrable_call hB s)]
      simp only [hD, hospitalCall]; ring
    rw [← sub_pos, e]
    -- `x ↦ (x - t)₊ - (x - s)₊` does not increase
    have hanti : ∀ x y : ℝ, x ≤ y → max (y - t) 0 - max (y - s) 0 ≤ max (x - t) 0 - max (x - s) 0 := fun x y hxy => by
      rcases max_cases (y - t) 0 with h | h <;> rcases max_cases (y - s) 0 with h' | h' <;>
        rcases max_cases (x - t) 0 with h'' | h'' <;> rcases max_cases (x - s) 0 with h3 | h3 <;>
        rw [h.1, h'.1, h''.1, h3.1] <;> linarith [h.2, h'.2, h''.2, h3.2]
    refine integral_pos_of_integrable_nonneg_nonzero (x := z₀) (by fun_prop) (iA.sub iB) (fun z => ?_) ?_
    · rw [Pi.zero_apply, sub_nonneg]
      rcases le_or_gt z z₁ with hz | hz
      · have a1 := hAm.monotone hz
        have a2 := hBm.monotone hz
        rw [max_eq_right (a := A z - t) (by linarith), max_eq_right (a := A z - s) (by linarith),
          max_eq_right (a := B z - t) (by linarith), max_eq_right (a := B z - s) (by linarith)]
      · rcases le_or_gt z₂ z with hz' | hz'
        · have a1 := hAm.monotone hz'
          have a2 := hBm.monotone hz'
          rw [max_eq_left (a := A z - t) (by linarith), max_eq_left (a := A z - s) (by linarith),
            max_eq_left (a := B z - t) (by linarith), max_eq_left (a := B z - s) (by linarith)]
          linarith
        · exact hanti _ _ (hm z hz hz').le
    · have h3 := hm z₀ hz1 hz2
      rw [max_eq_right (a := A z₀ - t) (by linarith), max_eq_left (a := A z₀ - s) (by linarith),
        max_eq_left (a := B z₀ - s) (by linarith)]
      refine (sub_pos.2 ?_).ne'
      rcases max_cases (B z₀ - t) 0 with h | h <;> rw [h.1] <;> linarith
  have hAz := hAm h12
  have hD1 : D (A z₁) < 0 := sub_neg.2 (hlow _ le_rfl ⟨z₁ - 1, h1 ▸ hBm (by linarith)⟩)
  have hD2 : 0 < D (A z₂) := sub_pos.2 (hhigh _ le_rfl ⟨z₂ + 1, hAm (by linarith)⟩)
  have hDc : Continuous D := (tlh_continuous_call hA).sub (tlh_continuous_call hB)
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo hAz.le hDc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨hD1, hD2⟩)
  refine ⟨s, hs.1, hs.2, sub_eq_zero.1 hs0, fun t ht hz => ?_, fun t ht hz => ?_⟩
  · rcases le_total t (A z₁) with h | h
    · exact hlow t h hz
    · have := hmid t s h ht hs.2.le
      rw [hs0] at this
      exact sub_neg.1 this
  · rcases le_total (A z₂) t with h | h
    · exact hhigh t h hz
    · have := hmid s t hs.1.le ht h
      rw [hs0] at this
      exact sub_pos.1 this

end Call

/-! ### Exponential sums with the sign pattern `+, -, +` -/

/-- An exponential sum tends to its constant term if all the other exponents are negative. -/
private lemma tlh_tendsto_expSum {b k : ι → ℝ} {i₀ : ι} (h0 : k i₀ = 0) (hk : ∀ i, i ≠ i₀ → k i < 0) :
    Filter.Tendsto (fun z : ℝ => ∑ i, b i * Real.exp (k i * z)) Filter.atTop (nhds (b i₀)) := by
  classical
  have h : ∀ i ∈ univ, Filter.Tendsto (fun z : ℝ => b i * Real.exp (k i * z)) Filter.atTop
      (nhds (if i = i₀ then b i₀ else 0)) := fun i _ => by
    split_ifs with hi
    · subst hi; simp [h0]
    · have h1 : Filter.Tendsto (fun z : ℝ => k i * z) Filter.atTop Filter.atBot :=
        Filter.tendsto_id.const_mul_atTop_of_neg (hk i hi)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (b i)
  simpa using tendsto_finsetSum univ h

/-- **The sign lemma.** Let the coefficient `b i` be nonnegative for the exponents outside the interval between `x` and `y`, and
nonpositive for the exponents inside. Then `z ↦ e ^ (-x z) ∑ i, b i e ^ (v i z)` first decreases and then increases. Here: its value at
an interior point is smaller than one of the values at the two ends. -/
private lemma tlh_quasiconvex {b v : ι → ℝ} {x y : ℝ} (hb : ∀ i, 0 ≤ b i * ((v i - x) * (v i - y)))
    {i₀ : ι} (hi₀ : 0 < b i₀ * ((v i₀ - x) * (v i₀ - y))) {r s t : ℝ} (hrs : r < s) (hst : s < t) :
    ∑ i, b i * Real.exp ((v i - x) * s) <
      max (∑ i, b i * Real.exp ((v i - x) * r)) (∑ i, b i * Real.exp ((v i - x) * t)) := by
  set T : ℝ → ℝ := fun z => ∑ i, b i * Real.exp ((v i - x) * z) with hT
  set M : ℝ → ℝ := fun z => ∑ i, b i * (v i - x) * Real.exp ((v i - y) * z) with hM
  have hexp : ∀ k z : ℝ, HasDerivAt (fun z : ℝ => Real.exp (k * z)) (Real.exp (k * z) * k) z := fun k z => by
    simpa using ((hasDerivAt_id z).const_mul k).exp
  have hTd : ∀ z, HasDerivAt T (Real.exp ((y - x) * z) * M z) z := fun z => by
    refine (HasDerivAt.fun_sum fun i _ => (hexp (v i - x) z).const_mul (b i)).congr_deriv ?_
    rw [hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (v i - x) * z = (y - x) * z + (v i - y) * z by ring, Real.exp_add]; ring
  have hMm : StrictMono M := by
    refine strictMono_of_hasDerivAt_pos
      (f' := fun z => ∑ i, b i * (v i - x) * (Real.exp ((v i - y) * z) * (v i - y)))
      (fun z => HasDerivAt.fun_sum fun i _ => (hexp (v i - y) z).const_mul (b i * (v i - x))) fun z => ?_
    have e : ∀ i, b i * (v i - x) * (Real.exp ((v i - y) * z) * (v i - y))
        = b i * ((v i - x) * (v i - y)) * Real.exp ((v i - y) * z) := fun i => by ring
    simp only [e]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hb i) (Real.exp_pos _).le)
      ⟨i₀, mem_univ _, mul_pos hi₀ (Real.exp_pos _)⟩
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun z => (hTd z).continuousAt
  rcases le_total (M s) 0 with h | h
  · refine lt_max_of_lt_left ?_
    refine strictAntiOn_of_deriv_neg (convex_Iic s) hTc.continuousOn (fun z hz => ?_) (Set.mem_Iic.2 hrs.le)
      (Set.mem_Iic.2 le_rfl) hrs
    rw [interior_Iic] at hz
    rw [(hTd z).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) ((hMm hz).trans_le h)
  · refine lt_max_of_lt_right ?_
    refine strictMonoOn_of_deriv_pos (convex_Ici s) hTc.continuousOn (fun z hz => ?_) (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hst.le) hst
    rw [interior_Ici] at hz
    rw [(hTd z).deriv]
    exact mul_pos (Real.exp_pos _) (h.trans_lt (hMm hz))

/-- A continuous function of this shape with a negative value and a positive value on each side has exactly two zeros. -/
private lemma tlh_two_zeros {T : ℝ → ℝ} (hTc : Continuous T) (hq : ∀ r s t, r < s → s < t → T s < max (T r) (T t))
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (ha : 0 < T a) (hc : T c < 0) (hb : 0 < T b) :
    ∃ z₁ z₂, z₁ < z₂ ∧ T z₁ = 0 ∧ T z₂ = 0 ∧ (∀ z < z₁, 0 < T z) ∧ (∀ z, z₁ < z → z < z₂ → T z < 0) ∧ ∀ z, z₂ < z → 0 < T z := by
  obtain ⟨z₁, h1, h10⟩ := intermediate_value_Ioo' hac.le hTc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨hc, ha⟩)
  obtain ⟨z₂, h2, h20⟩ := intermediate_value_Ioo hcb.le hTc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨hc, hb⟩)
  refine ⟨z₁, z₂, h1.2.trans h2.1, h10, h20, fun z hz => ?_, fun z hz hz' => ?_, fun z hz => ?_⟩
  · by_contra h
    have := hq z z₁ c hz h1.2
    rw [h10] at this
    rcases lt_max_iff.1 this with h' | h' <;> linarith
  · have := hq z₁ z z₂ hz hz'
    rwa [h10, h20, max_self] at this
  · by_contra h
    have := hq c z₂ z h2.1 hz
    rw [h20] at this
    rcases lt_max_iff.1 this with h' | h' <;> linarith

/-! ### Gaussian location mixtures -/

private lemma tlh_isOpenPos : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

private lemma tlh_stepRatio (a z : ℝ) : stepRatio a z = Real.exp (-(a ^ 2 / 2)) * Real.exp (a * z) := by
  rw [stepRatio, ← Real.exp_add]; congr 1; ring

private lemma tlh_mixRatio_eq (w v : ι → ℝ) (z : ℝ) :
    mixRatio w v z = ∑ i, w i * Real.exp (-(v i ^ 2 / 2)) * Real.exp (v i * z) := by
  rw [mixRatio]; exact Finset.sum_congr rfl fun i _ => by rw [tlh_stepRatio]; ring

private lemma tlh_integral_mixRatio {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (v : ι → ℝ) :
    ∫ z, mixRatio w v z ∂(gaussianReal 0 1) = 1 := by
  have := isProbabilityMeasure_mixGauss (v := v) hw hw1
  have h := setIntegral_mixRatio_sub_one hw v MeasurableSet.univ
  rw [setIntegral_univ, probReal_univ, probReal_univ, sub_self,
    integral_sub (integrable_mixRatio w v) (integrable_const 1)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

private lemma tlh_strictMono_mixRatio {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) {i : ι} (hi : 0 < w i)
    (hvi : 0 < v i) : StrictMono (mixRatio w v) := fun x y hxy => by
  refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw j))
    ⟨i, mem_univ _, mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hi⟩
  · nlinarith [hv j]
  · nlinarith

/-- **The crossing theorem for Gaussian location mixtures, integral form.** Two laws `p` and `q` on the same finite set of shifts `v`.
One shift is `0` and the others are positive; one shift is the largest. The sign of `p i - q i` is `≥ 0` for the shifts below `x`,
`≤ 0` between `x` and `y`, and `≥ 0` above `y` (this is the hypothesis `hsign`), and it is strictly positive at the shift `0` and at the
largest shift. Then the curves `t ↦ ∫ (dP/dN - t)₊ dN` cross exactly once above the level `q i₀`. Equal means are not necessary. -/
theorem hospitalCall_mixture_crossing {p q v : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1)
    (hq1 : ∑ i, q i = 1) {i₀ i₁ : ι} (hv0 : v i₀ = 0) (hv : ∀ i, i ≠ i₀ → 0 < v i) (hv1 : ∀ i, i ≠ i₁ → v i < v i₁)
    (h0 : q i₀ < p i₀) (h1 : q i₁ < p i₁) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hsign : ∀ i, 0 ≤ (p i - q i) * ((v i - x) * (v i - y))) :
    ∃ s, q i₀ < s ∧ hospitalCall (gaussianReal 0 1) (mixRatio p v) s = hospitalCall (gaussianReal 0 1) (mixRatio q v) s ∧
      (∀ t ≤ q i₀, hospitalCall (gaussianReal 0 1) (mixRatio p v) t = hospitalCall (gaussianReal 0 1) (mixRatio q v) t) ∧
      (∀ t, q i₀ < t → t < s →
        hospitalCall (gaussianReal 0 1) (mixRatio p v) t < hospitalCall (gaussianReal 0 1) (mixRatio q v) t) ∧
      (∀ t, s < t → hospitalCall (gaussianReal 0 1) (mixRatio q v) t < hospitalCall (gaussianReal 0 1) (mixRatio p v) t) := by
  have := tlh_isOpenPos
  have hvn : ∀ i, 0 ≤ v i := fun i => by
    by_cases h : i = i₀
    · rw [h, hv0]
    · exact (hv i h).le
  -- the largest shift is positive, and `q` has a positive weight at a positive shift
  obtain ⟨j, hj, hqj⟩ : ∃ j, j ≠ i₀ ∧ 0 < q j := by
    by_contra h
    push Not at h
    have h2 : ∑ i, q i = q i₀ := Finset.sum_eq_single i₀ (fun i _ hi => le_antisymm (h i hi) (hq i)) (by simp)
    have h3 := Finset.single_le_sum (fun i _ => hp i) (mem_univ i₀)
    linarith
  have hvi1 : 0 < v i₁ := by
    by_cases h : j = i₁
    · exact h ▸ hv j hj
    · exact (hv j hj).trans (hv1 j h)
  have hpm := tlh_strictMono_mixRatio hp hvn ((hq i₁).trans_lt h1) hvi1
  have hqm := tlh_strictMono_mixRatio hq hvn hqj (hv j hj)
  have hpc := continuous_mixRatio p v
  have hqc := continuous_mixRatio q v
  have hpi := integrable_mixRatio p v
  have hqi := integrable_mixRatio q v
  have hpq : ∫ z, mixRatio p v z ∂(gaussianReal 0 1) = ∫ z, mixRatio q v z ∂(gaussianReal 0 1) := by
    rw [tlh_integral_mixRatio hp hp1, tlh_integral_mixRatio hq hq1]
  -- the difference as an exponential sum
  set b : ι → ℝ := fun i => (p i - q i) * Real.exp (-(v i ^ 2 / 2)) with hb
  have hR : ∀ z, mixRatio p v z - mixRatio q v z = ∑ i, b i * Real.exp (v i * z) := fun z => by
    rw [tlh_mixRatio_eq, tlh_mixRatio_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [hb]; ring
  set T : ℝ → ℝ := fun z => ∑ i, b i * Real.exp ((v i - x) * z) with hT
  have hTR : ∀ z, T z = Real.exp (-(x * z)) * (mixRatio p v z - mixRatio q v z) := fun z => by
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (v i - x) * z = -(x * z) + v i * z by ring, Real.exp_add]; ring
  have hTc : Continuous T := by simp only [hT]; fun_prop
  have hbs : ∀ i, b i * ((v i - x) * (v i - y)) = (p i - q i) * ((v i - x) * (v i - y)) * Real.exp (-(v i ^ 2 / 2)) :=
    fun i => by simp only [hb]; ring
  have hquasi : ∀ r s t, r < s → s < t → T s < max (T r) (T t) := fun r s t hrs hst => by
    refine tlh_quasiconvex (y := y) (i₀ := i₀) (fun i => ?_) ?_ hrs hst
    · rw [hbs]; exact mul_nonneg (hsign i) (Real.exp_pos _).le
    · rw [hbs, hv0]
      exact mul_pos (mul_pos (sub_pos.2 h0) (by nlinarith)) (Real.exp_pos _)
  have hbpos : ∀ i, q i < p i → 0 < b i := fun i hi => mul_pos (sub_pos.2 hi) (Real.exp_pos _)
  -- the limits at the two ends
  have hlimq : Filter.Tendsto (fun z : ℝ => mixRatio q v (-z)) Filter.atTop (nhds (q i₀)) := by
    have h := tlh_tendsto_expSum (b := fun i => q i * Real.exp (-(v i ^ 2 / 2))) (k := fun i => -v i) (i₀ := i₀)
      (by simp [hv0]) (fun i hi => neg_neg_of_pos (hv i hi))
    simp only [hv0] at h
    refine (h.congr fun z => ?_).trans (le_of_eq (by simp))
    rw [tlh_mixRatio_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [neg_mul, mul_neg]
  have hleft : ∀ᶠ z : ℝ in Filter.atTop, 0 < T (-z) := by
    have h := tlh_tendsto_expSum (b := b) (k := fun i => -v i) (i₀ := i₀) (by simp [hv0]) (fun i hi => neg_neg_of_pos (hv i hi))
    filter_upwards [h.eventually (lt_mem_nhds (hbpos i₀ h0))] with z hz
    rw [hTR, hR]
    refine mul_pos (Real.exp_pos _) (lt_of_lt_of_eq hz ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [neg_mul, mul_neg]
  have hright : ∀ᶠ z : ℝ in Filter.atTop, 0 < T z := by
    have h := tlh_tendsto_expSum (b := b) (k := fun i => v i - v i₁) (i₀ := i₁) (by simp) (fun i hi => sub_neg.2 (hv1 i hi))
    filter_upwards [h.eventually (lt_mem_nhds (hbpos i₁ h1))] with z hz
    have e : T z = Real.exp ((v i₁ - x) * z) * ∑ i, b i * Real.exp ((v i - v i₁) * z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (v i - x) * z = (v i₁ - x) * z + (v i - v i₁) * z by ring, Real.exp_add]; ring
    rw [e]; exact mul_pos (Real.exp_pos _) hz
  -- the mean of the difference is `0`, so it is negative at some point
  obtain ⟨c, hc⟩ : ∃ c, T c < 0 := by
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ := hright.exists
    have hsgn : ∀ z, 0 ≤ mixRatio p v z - mixRatio q v z := fun z =>
      nonneg_of_mul_nonneg_right (by rw [← hTR]; exact h z) (Real.exp_pos _)
    have h2 := integral_pos_of_integrable_nonneg_nonzero (μ := gaussianReal 0 1) (x := z) (hpc.sub hqc) (hpi.sub hqi)
      (fun z => hsgn z) (fun h0 => by
        rw [Pi.sub_apply] at h0
        rw [hTR, h0, mul_zero] at hz
        exact lt_irrefl _ hz)
    simp only [Pi.sub_apply] at h2
    rw [integral_sub hpi hqi, hpq, sub_self] at h2
    exact lt_irrefl _ h2
  obtain ⟨a, ha1, ha2⟩ := (hleft.and (Filter.eventually_gt_atTop (-c))).exists
  obtain ⟨d, hd1, hd2⟩ := (hright.and (Filter.eventually_gt_atTop c)).exists
  obtain ⟨z₁, z₂, h12, e1, e2, hl, hm, hr⟩ := tlh_two_zeros hTc hquasi (show -a < c by linarith) hd2 ha1 hc hd1
  have hpos : ∀ z, 0 < T z → mixRatio q v z < mixRatio p v z := fun z hz => by
    rw [hTR] at hz; exact sub_pos.1 (pos_of_mul_pos_right hz (Real.exp_pos _).le)
  have hneg : ∀ z, T z < 0 → mixRatio p v z < mixRatio q v z := fun z hz => by
    rw [hTR] at hz; exact sub_neg.1 (neg_of_mul_neg_right hz (Real.exp_pos _).le)
  have hzero : ∀ z, T z = 0 → mixRatio p v z = mixRatio q v z := fun z hz => by
    rw [hTR] at hz; exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left (Real.exp_pos _).ne')
  obtain ⟨s, hs1, -, hs, hslow, hshigh⟩ := hospitalCall_crossing (μ := gaussianReal 0 1) hpc hqc hpm hqm hpi hqi hpq h12
    (hzero _ e1) (hzero _ e2) (fun z hz => hpos z (hl z hz)) (fun z h h' => hneg z (hm z h h')) (fun z hz => hpos z (hr z hz))
  -- the ratio is at least its weight at the shift `0`
  have hlow : ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∀ z, w i₀ ≤ mixRatio w v z := fun w hw z => by
    have h := Finset.single_le_sum (f := fun i => w i * stepRatio (v i) z)
      (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (mem_univ i₀)
    simpa [mixRatio, hv0, stepRatio] using h
  have hsup : ∀ t, ∃ z, t < mixRatio p v z := fun t => by
    have h2 : Filter.Tendsto (fun z : ℝ => p i₁ * Real.exp (-(v i₁ ^ 2 / 2)) * Real.exp (v i₁ * z)) Filter.atTop Filter.atTop :=
      (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hvi1)).const_mul_atTop
        (mul_pos ((hq i₁).trans_lt h1) (Real.exp_pos _))
    obtain ⟨z, hz⟩ := (h2.eventually_gt_atTop t).exists
    refine ⟨z, hz.trans_le ?_⟩
    rw [tlh_mixRatio_eq]
    exact Finset.single_le_sum (f := fun i => p i * Real.exp (-(v i ^ 2 / 2)) * Real.exp (v i * z))
      (fun i _ => mul_nonneg (mul_nonneg (hp i) (Real.exp_pos _).le) (Real.exp_pos _).le) (mem_univ i₁)
  refine ⟨s, h0.trans ((hlow p hp z₁).trans_lt hs1), hs, fun t ht => ?_, fun t ht hts => ?_, fun t ht => hshigh t ht (hsup t)⟩
  · have e : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → t ≤ w i₀ → ∑ i, w i = 1 →
        hospitalCall (gaussianReal 0 1) (mixRatio w v) t = 1 - t := fun w hw h hw1 => by
      rw [tlh_call_eq_put (integrable_mixRatio w v), tlh_integral_mixRatio hw hw1]
      have : ∀ z, max (t - mixRatio w v z) 0 = 0 := fun z => max_eq_right (by linarith [hlow w hw z])
      simp [this]
    rw [e p hp (ht.trans h0.le) hp1, e q hq ht hq1]
  · obtain ⟨z, hz⟩ := (hlimq.eventually (gt_mem_nhds ht)).exists
    exact hslow t hts ⟨-z, hz⟩

/-! ### The link to the hockey-stick divergence -/

private lemma tlh_mixRatio_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) (z : ℝ) : 0 ≤ mixRatio w v z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le

private lemma tlh_withDensity_one : (gaussianReal 0 1).withDensity (fun _ => ENNReal.ofReal 1) = gaussianReal 0 1 := by
  simp

/-- Remove direction: the hockey-stick divergence of the mixture from the noise. -/
theorem hockeyStick_mixGauss_eq_hospitalCall {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) (ε : ℝ) :
    hockeyStick ε (mixGauss w v) (gaussianReal 0 1)
      = ENNReal.ofReal (hospitalCall (gaussianReal 0 1) (mixRatio w v) (Real.exp ε)) := by
  have h := TwoMix.hockeyStick_densities (μ := gaussianReal 0 1) (continuous_mixRatio w v).measurable (r := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (integrable_const 1) ε
  rw [tlh_withDensity_one, ← mixGauss_eq_withDensity hw v] at h
  rw [h, hospitalCall, ofReal_integral_eq_lintegral_ofReal (tlh_integrable_call (integrable_mixRatio w v) _)
    (ae_of_all _ fun z => le_max_right _ _)]
  refine lintegral_congr fun z => ?_
  rw [mul_one, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

/-- Add direction: `H_t(Q ‖ P) = 1 - t + t H_{1/t}(P ‖ Q)`. -/
theorem hockeyStick_mixGauss_add_eq {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (v : ι → ℝ) (ε : ℝ) :
    hockeyStick ε (gaussianReal 0 1) (mixGauss w v)
      = ENNReal.ofReal (1 - Real.exp ε
          + Real.exp ε * hospitalCall (gaussianReal 0 1) (mixRatio w v) (Real.exp (-ε))) := by
  have hi := integrable_mixRatio w v
  have h := TwoMix.hockeyStick_densities (μ := gaussianReal 0 1) (p := fun _ => 1) measurable_const
    (continuous_mixRatio w v).measurable (tlh_mixRatio_nonneg hw v) hi ε
  rw [tlh_withDensity_one, ← mixGauss_eq_withDensity hw v] at h
  have hee : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  have e : 1 - Real.exp ε + Real.exp ε * hospitalCall (gaussianReal 0 1) (mixRatio w v) (Real.exp (-ε))
      = ∫ z, Real.exp ε * max (Real.exp (-ε) - mixRatio w v z) 0 ∂(gaussianReal 0 1) := by
    rw [tlh_call_eq_put hi, tlh_integral_mixRatio hw hw1, integral_const_mul]
    linear_combination -hee
  rw [h, e, ofReal_integral_eq_lintegral_ofReal ((tlh_integrable_put hi _).const_mul _)
    (ae_of_all _ fun z => mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
  refine lintegral_congr fun z => ?_
  rw [mul_max_of_nonneg _ _ (Real.exp_pos ε).le, mul_sub, hee, mul_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left zero_le]

private lemma tlh_call_nonneg (L : ℝ → ℝ) (t : ℝ) : 0 ≤ hospitalCall (gaussianReal 0 1) L t :=
  integral_nonneg fun _ => le_max_right _ _

private lemma tlh_ofReal_lt {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : ENNReal.ofReal a < ENNReal.ofReal b :=
  (ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt h)).2 h

/-- **The crossing theorem for Gaussian location mixtures.** The hypotheses are those of `hospitalCall_mixture_crossing`: two laws `p`
and `q` on the same finite set of nonnegative shifts, with the sign pattern `+, -, +` of `p - q`. There is one level `εs` with
`e ^ εs > q i₀` such that, in the direction mixture against noise: the two privacy curves are equal at `εs` and at each `ε` with
`e ^ ε ≤ q i₀`; the curve of `p` is strictly smaller between these two regions, and strictly larger for each `ε > εs`. -/
theorem mixGauss_unique_crossing {p q v : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1)
    (hq1 : ∑ i, q i = 1) {i₀ i₁ : ι} (hv0 : v i₀ = 0) (hv : ∀ i, i ≠ i₀ → 0 < v i) (hv1 : ∀ i, i ≠ i₁ → v i < v i₁)
    (h0 : q i₀ < p i₀) (h1 : q i₁ < p i₁) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hsign : ∀ i, 0 ≤ (p i - q i) * ((v i - x) * (v i - y))) :
    ∃ εs : ℝ, q i₀ < Real.exp εs ∧
      hockeyStick εs (mixGauss p v) (gaussianReal 0 1) = hockeyStick εs (mixGauss q v) (gaussianReal 0 1) ∧
      (∀ ε, Real.exp ε ≤ q i₀ →
        hockeyStick ε (mixGauss p v) (gaussianReal 0 1) = hockeyStick ε (mixGauss q v) (gaussianReal 0 1)) ∧
      (∀ ε, q i₀ < Real.exp ε → ε < εs →
        hockeyStick ε (mixGauss p v) (gaussianReal 0 1) < hockeyStick ε (mixGauss q v) (gaussianReal 0 1)) ∧
      (∀ ε, εs < ε →
        hockeyStick ε (mixGauss q v) (gaussianReal 0 1) < hockeyStick ε (mixGauss p v) (gaussianReal 0 1)) := by
  obtain ⟨s, hs0, hs, heq, hlow, hhigh⟩ := hospitalCall_mixture_crossing hp hq hp1 hq1 hv0 hv hv1 h0 h1 hx hy hsign
  have hspos : 0 < s := (hq i₀).trans_lt hs0
  simp only [hockeyStick_mixGauss_eq_hospitalCall hp, hockeyStick_mixGauss_eq_hospitalCall hq]
  refine ⟨Real.log s, by rwa [Real.exp_log hspos], by rw [Real.exp_log hspos, hs], fun ε hε => by rw [heq _ hε],
    fun ε hε h => ?_, fun ε h => ?_⟩
  · exact tlh_ofReal_lt (tlh_call_nonneg _ _) (hlow _ hε ((Real.lt_log_iff_exp_lt hspos).1 h))
  · exact tlh_ofReal_lt (tlh_call_nonneg _ _) (hhigh _ ((Real.log_lt_iff_lt_exp hspos).1 h))

/-! ### The two count laws -/

/-- The law of the number of sampled patients of one hospital with `K` patients under two-level sampling: the hospital takes part
with the probability `h`; then each of its patients is sampled with the probability `u`. The value `0` has the additional weight
`1 - h`. (For flat sampling with the same expected number the law is `binomWeight K (h * u)`.) -/
noncomputable def hospitalWeight (K : ℕ) (h u : ℝ) (j : Fin (K + 1)) : ℝ :=
  (if j = 0 then 1 - h else 0) + h * binomWeight K u j

theorem hospitalWeight_nonneg {K : ℕ} {h u : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (u0 : 0 ≤ u) (u1 : u ≤ 1) (j : Fin (K + 1)) :
    0 ≤ hospitalWeight K h u j := by
  have := mul_nonneg h0 (binomWeight_nonneg_of_mem u0 u1 j)
  unfold hospitalWeight
  split_ifs <;> linarith

theorem sum_hospitalWeight (K : ℕ) (h u : ℝ) : ∑ j, hospitalWeight K h u j = 1 := by
  unfold hospitalWeight
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_binomWeight]
  simp

/-- The two samplers have the same expected number `K h u` of sampled patients. -/
theorem hospitalWeight_mean_eq (K : ℕ) (h u : ℝ) :
    ∑ j, hospitalWeight K h u j * ((j : ℕ) : ℝ) = K * (h * u) ∧
      ∑ j, binomWeight K (h * u) j * ((j : ℕ) : ℝ) = K * (h * u) := by
  refine ⟨?_, sum_binomWeight_mul K (h * u)⟩
  have e : ∀ j : Fin (K + 1), hospitalWeight K h u j * ((j : ℕ) : ℝ) = h * (binomWeight K u j * ((j : ℕ) : ℝ)) := fun j => by
    unfold hospitalWeight
    split_ifs with hj
    · simp [hj]
    · ring
  simp only [e]
  rw [← Finset.mul_sum, sum_binomWeight_mul]; ring

private lemma tlh_weight_of_ne {K : ℕ} (h u : ℝ) {j : Fin (K + 1)} (hj : j ≠ 0) :
    hospitalWeight K h u j = h * binomWeight K u j := by
  simp [hospitalWeight, hj]

private lemma tlh_hu {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) : 0 < h * u ∧ h * u < u ∧ h * u < 1 :=
  ⟨mul_pos h0 u0, by nlinarith, by nlinarith⟩

/-- The ratio of the two weights at a positive count `j`: `((1 - u) / (1 - h u)) ^ (K - j) / h ^ (j - 1)`. -/
theorem hospitalWeight_div {K : ℕ} {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u < 1) {j : Fin (K + 1)}
    (hj : j ≠ 0) :
    hospitalWeight K h u j / binomWeight K (h * u) j = ((1 - u) / (1 - h * u)) ^ (K - (j : ℕ)) / h ^ ((j : ℕ) - 1) := by
  obtain ⟨-, -, hq⟩ := tlh_hu h0 h1 u0 u1.le
  have a1 : (1 - h * u) ≠ 0 := by linarith
  have hc : ((K.choose j : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 j.2)).ne'
  obtain ⟨n, hn⟩ : ∃ n, (j : ℕ) = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hj (Fin.ext (by simpa using h))
  rw [tlh_weight_of_ne h u hj, binomWeight, binomWeight, hn, Nat.add_sub_cancel, div_pow, mul_pow]
  rw [hn] at hc
  field_simp
  ring

/-- The ratio of the two weights is strictly increasing in the positive count. -/
theorem hospitalWeight_div_lt {K : ℕ} {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u < 1) {i j : Fin (K + 1)}
    (hi : i ≠ 0) (hij : i < j) :
    hospitalWeight K h u i / binomWeight K (h * u) i < hospitalWeight K h u j / binomWeight K (h * u) j := by
  obtain ⟨-, hq, hq1⟩ := tlh_hu h0 h1 u0 u1.le
  have hij' : (i : ℕ) < j := hij
  have hjK : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2
  have hj : j ≠ 0 := fun h => by
    have : (j : ℕ) = 0 := by simp [h]
    omega
  rw [hospitalWeight_div h0 h1 u0 u1 hi, hospitalWeight_div h0 h1 u0 u1 hj]
  have ha0 : 0 < (1 - u) / (1 - h * u) := div_pos (by linarith) (by linarith)
  have ha1 : (1 - u) / (1 - h * u) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  exact div_lt_div₀ (pow_lt_pow_right_of_lt_one₀ ha0 ha1 (by omega)) (pow_le_pow_of_le_one h0.le h1.le (by omega))
    (pow_pos ha0 _).le (pow_pos h0 _)

/-- At the count `0` two-level sampling has the larger weight. -/
theorem flat_lt_hospitalWeight_zero {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) :
    binomWeight K (h * u) 0 < hospitalWeight K h u 0 := by
  have hc := (strictConvexOn_pow hK).2 (Set.mem_Ici.2 (zero_le_one : (0 : ℝ) ≤ 1))
    (Set.mem_Ici.2 (show (0 : ℝ) ≤ 1 - u by linarith)) (show (1 : ℝ) ≠ 1 - u by linarith) (show 0 < 1 - h by linarith) h0
    (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hc
  rw [show 1 - h + h * (1 - u) = 1 - h * u by ring] at hc
  simpa [hospitalWeight, binomWeight] using hc

/-- At the largest count `K` two-level sampling has the larger weight. -/
theorem flat_lt_hospitalWeight_last {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) :
    binomWeight K (h * u) (Fin.last K) < hospitalWeight K h u (Fin.last K) := by
  have hne : Fin.last K ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp at this; omega
  rw [tlh_weight_of_ne h u hne]
  simp only [binomWeight, Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, mul_pow]
  exact mul_lt_mul_of_pos_right (pow_lt_self_of_lt_one₀ h0 h1 (by omega)) (pow_pos u0 K)

/-- At the count `1` flat sampling has the larger weight. -/
theorem hospitalWeight_one_lt_flat {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) :
    hospitalWeight K h u ⟨1, by omega⟩ < binomWeight K (h * u) ⟨1, by omega⟩ := by
  obtain ⟨-, hq, -⟩ := tlh_hu h0 h1 u0 u1
  rw [tlh_weight_of_ne h u (fun h => by simpa using congrArg Fin.val h)]
  simp only [binomWeight, Nat.choose_one_right, pow_one]
  have h2 : (1 - u) ^ (K - 1) < (1 - h * u) ^ (K - 1) := pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have h3 : 0 < (K : ℝ) * (h * u) := by positivity
  nlinarith [mul_lt_mul_of_pos_left h2 h3]

/-- If two-level sampling has the larger weight at a positive count, then also at the next count. -/
private lemma tlh_sign_step {K : ℕ} {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) {j : ℕ} (hj : 1 ≤ j)
    (hjK : j + 1 < K + 1) (hc : binomWeight K (h * u) ⟨j, by omega⟩ < hospitalWeight K h u ⟨j, by omega⟩) :
    binomWeight K (h * u) ⟨j + 1, hjK⟩ < hospitalWeight K h u ⟨j + 1, hjK⟩ := by
  obtain ⟨hq0, hq, hq1⟩ := tlh_hu h0 h1 u0 u1
  have n1 : (⟨j, by omega⟩ : Fin (K + 1)) ≠ 0 := fun h => by
    have h2 : j = 0 := by simpa using congrArg Fin.val h
    omega
  have n2 : (⟨j + 1, hjK⟩ : Fin (K + 1)) ≠ 0 := fun h => by simpa using congrArg Fin.val h
  rw [tlh_weight_of_ne h u n1] at hc
  rw [tlh_weight_of_ne h u n2]
  obtain ⟨n, hn⟩ : ∃ n, K - j = n + 1 := ⟨K - j - 1, by omega⟩
  have hn' : K - (j + 1) = n := by omega
  simp only [binomWeight, hn, hn', mul_pow] at hc ⊢
  have hC : 0 < ((K.choose j : ℕ) : ℝ) * u ^ j := mul_pos (by exact_mod_cast Nat.choose_pos (by omega)) (pow_pos u0 j)
  have hC' : 0 < ((K.choose (j + 1) : ℕ) : ℝ) * u ^ (j + 1) :=
    mul_pos (by exact_mod_cast Nat.choose_pos (by omega)) (pow_pos u0 _)
  have a0 : 0 ≤ 1 - u := by linarith
  have b0 : 0 < 1 - h * u := by linarith
  have key : h ^ j * (1 - h * u) ^ (n + 1) < h * (1 - u) ^ (n + 1) := by
    refine lt_of_mul_lt_mul_left ?_ hC.le
    linarith
  have key2 : h ^ j * (1 - h * u) ^ n < h * (1 - u) ^ n := by
    by_contra hcon
    rw [not_lt] at hcon
    have h2 : h * (1 - u) ^ n * (1 - u) ≤ h ^ j * (1 - h * u) ^ n * (1 - h * u) :=
      mul_le_mul hcon (by linarith) a0 (by positivity)
    rw [pow_succ, pow_succ] at key
    linarith
  have key3 : h ^ (j + 1) * (1 - h * u) ^ n < h * (1 - u) ^ n := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (pow_nonneg b0.le n)) key2
    exact pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ j)
  have := mul_lt_mul_of_pos_left key3 hC'
  linarith

/-- **The sign pattern `+, -, +`.** There is a count `m` with `2 ≤ m ≤ K`: two-level sampling has the strictly larger weight at the
count `0` and at each count from `m` on, and not the larger weight at the counts `1, …, m - 1` (at the count `1` it is strictly
smaller). -/
theorem hospitalWeight_sign {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ K ∧ binomWeight K (h * u) 0 < hospitalWeight K h u 0 ∧
      (∀ j : Fin (K + 1), 1 ≤ (j : ℕ) → (j : ℕ) < m → hospitalWeight K h u j ≤ binomWeight K (h * u) j) ∧
      (∀ j : Fin (K + 1), m ≤ (j : ℕ) → binomWeight K (h * u) j < hospitalWeight K h u j) := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ hm : m < K + 1, binomWeight K (h * u) ⟨m, hm⟩ < hospitalWeight K h u ⟨m, hm⟩ :=
    ⟨K, by omega, by omega, flat_lt_hospitalWeight_last hK h0 h1 u0⟩
  obtain ⟨hm1, hmK, hm⟩ := Nat.find_spec hex
  set m := Nat.find hex with hmdef
  refine ⟨m, ?_, by omega, flat_lt_hospitalWeight_zero hK h0 h1 u0 u1, fun j hj hjm => ?_, fun j hj => ?_⟩
  · by_contra hlt
    have h2 : m = 1 := by omega
    have h3 := hospitalWeight_one_lt_flat hK h0 h1 u0 u1
    rw [show (⟨m, hmK⟩ : Fin (K + 1)) = ⟨1, by omega⟩ from Fin.ext h2] at hm
    linarith
  · have := Nat.find_min hex hjm
    by_contra hcon
    exact this ⟨hj, j.2, not_le.1 hcon⟩
  · have hall : ∀ n, m ≤ n → ∀ hn : n < K + 1, binomWeight K (h * u) ⟨n, hn⟩ < hospitalWeight K h u ⟨n, hn⟩ := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => hm
      | succ n hn ih => exact fun hn' => tlh_sign_step h0 h1 u0 u1 (by omega) hn' (ih (by omega))
    exact hall j hj j.2

/-- The sign pattern in the form of the crossing theorem, for the shifts `d j`. -/
private lemma tlh_sign_form {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) {d : ℝ}
    (hd : 0 < d) : ∃ x y : ℝ, 0 < x ∧ x < y ∧ ∀ j : Fin (K + 1),
      0 ≤ (hospitalWeight K h u j - binomWeight K (h * u) j) * ((d * (j : ℕ) - x) * (d * (j : ℕ) - y)) := by
  obtain ⟨m, hm2, -, hs0, hs1, hs2⟩ := hospitalWeight_sign hK h0 h1 u0 u1
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  refine ⟨d * (1 / 2), d * (m - 1 / 2), by positivity, by nlinarith, fun j => ?_⟩
  have e : (d * ((j : ℕ) : ℝ) - d * (1 / 2)) * (d * (j : ℕ) - d * (m - 1 / 2))
      = d ^ 2 * ((((j : ℕ) : ℝ) - 1 / 2) * ((j : ℕ) - (m - 1 / 2))) := by ring
  rw [e]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · have hj' : j = 0 := Fin.ext (by simpa using hj)
    subst hj'
    refine mul_nonneg (by linarith) (mul_nonneg (sq_nonneg d) (mul_nonneg_of_nonpos_of_nonpos ?_ ?_))
    · simp
    · simp; linarith
  have hj1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hj
  rcases lt_or_ge (j : ℕ) m with hjm | hjm
  · have : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hjm
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hs1 j hj hjm])
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
  · have : (m : ℝ) ≤ (j : ℕ) := by exact_mod_cast hjm
    exact mul_nonneg (by linarith [hs2 j hjm]) (mul_nonneg (sq_nonneg d) (mul_nonneg (by linarith) (by linarith)))

/-! ### The total variation distance: the strict comparison -/

/-- A second difference of `Φ` at a positive point is negative. -/
private lemma tlh_Phi_second {x s : ℝ} (hx : 0 < x) (hs : 0 < s) : Phi (x + s) + Phi (x - s) < 2 * Phi x := by
  have hd : ∀ s, HasDerivAt (fun s => Phi (x + s) + Phi (x - s)) (phi (x + s) * 1 + phi (x - s) * (-1)) s := fun s =>
    ((hasDerivAt_Phi (x + s)).comp s ((hasDerivAt_id s).const_add x)).add
      ((hasDerivAt_Phi (x - s)).comp s ((hasDerivAt_id s).const_sub x))
  have hanti : StrictAntiOn (fun s => Phi (x + s) + Phi (x - s)) (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have hs0 : (0 : ℝ) < s := hs
    have : phi (x + s) < phi (x - s) := by
      rw [phi_eq, phi_eq]
      have : Real.exp (-(x + s) ^ 2 / 2) < Real.exp (-(x - s) ^ 2 / 2) :=
        Real.exp_lt_exp.2 (by nlinarith [mul_pos hx hs0])
      gcongr
    rw [(hd s).deriv]; linarith
  have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs.le) hs
  simp only [add_zero, sub_zero] at h
  linarith

private lemma tlh_binE_lt {K : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f g : ℕ → ℝ} (h : ∀ j ≤ K, f j ≤ g j) {j₀ : ℕ}
    (hj₀ : j₀ ≤ K) (hlt : f j₀ < g j₀) : binE K p f < binE K p g := by
  have h1 : 0 < 1 - p := by linarith
  have hc : ∀ j ≤ K, 0 < ((K.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (K - j) := fun j hj => by
    have : 0 < ((K.choose j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hj
    positivity
  unfold binE
  refine Finset.sum_lt_sum (fun j hj => ?_) ⟨j₀, by simpa [Nat.lt_succ_iff] using hj₀, mul_lt_mul_of_pos_left hlt (hc _ hj₀)⟩
  have hj' : j ≤ K := by simpa [Nat.lt_succ_iff] using hj
  exact mul_le_mul_of_nonneg_left (h j hj') (hc j hj').le

/-- At the best threshold of an interior rate, the mean of `D(J)` is strictly positive. -/
private lemma tlh_mean_defect_pos {K : ℕ} (hK : 2 ≤ K) {a r τ : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr1 : r < 1)
    (hτ1 : a / K / 2 ≤ τ) (hτ2 : τ ≤ a / 2) (hτ : binE K r (fun j => stepRatio (a / K * j) τ) = 1) :
    0 < binE K r (fun J => gain (a / K) τ J - J * (gain (a / K) τ J - gain (a / K) τ (J - 1))) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set d := a / K with hd
  have hd0 : 0 < d := div_pos ha hK0
  have hdK : d * K = a := div_mul_cancel₀ _ hK0.ne'
  have hexp : ∀ j : ℕ, d * j * τ - (d * j) ^ 2 / 2 = d * j * (τ - d * j / 2) := fun j => by ring
  -- the threshold is strictly inside the interval
  have hτ1' : d / 2 < τ := by
    refine hτ1.lt_of_ne fun h => ?_
    have h2 := tlh_binE_lt (K := K) hr0 hr1 (f := fun j => stepRatio (d * j) τ) (g := fun _ => 1) (fun j _ => ?_) hK ?_
    · rw [hτ, binE_one] at h2; exact lt_irrefl _ h2
    · refine Real.exp_le_one_iff.2 ?_
      rw [hexp, ← h]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
    · refine Real.exp_lt_one_iff.2 ?_
      rw [hexp, ← h]
      exact mul_neg_of_pos_of_neg (by positivity) (by push_cast; linarith)
  have hτ2' : τ < a / 2 := by
    refine hτ2.lt_of_ne fun h => ?_
    have h2 := tlh_binE_lt (K := K) hr0 hr1 (f := fun _ => 1) (g := fun j => stepRatio (d * j) τ) (fun j hj => ?_)
      (show 1 ≤ K by omega) ?_
    · rw [hτ, binE_one] at h2; exact lt_irrefl _ h2
    · refine Real.one_le_exp ?_
      rw [hexp, h, ← hdK]
      have : (j : ℝ) ≤ K := by exact_mod_cast hj
      exact mul_nonneg (by positivity) (by nlinarith)
    · refine Real.one_lt_exp_iff.2 ?_
      rw [hexp, h, ← hdK]
      exact mul_pos (by positivity) (by push_cast; nlinarith)
  obtain ⟨l, hl0, -, hl⟩ := exists_gain_multiplier (K := K) hd0 hτ1'.le (by rw [hdK]; exact hτ2)
  set G := gain d τ with hG
  have hmean : binE K r (fun J => l * (1 - stepRatio (d * J) τ)) = 0 := by
    rw [binE_const_mul, binE_sub, binE_one, hτ]; ring
  by_contra hcon
  -- then the multiplier inequality is an equality for each count
  have heq : ∀ J ≤ K, G J - J * (G J - G (J - 1)) = l * (1 - stepRatio (d * J) τ) := fun J hJ => by
    refine le_antisymm (not_lt.1 fun hlt => hcon ?_) (hl J)
    rw [← hmean]
    exact tlh_binE_lt hr0 hr1 (fun j _ => hl j) hJ hlt
  have g0 : G 0 = 0 := by simp [hG, gain]
  have hl' : l = 0 := by
    have h1 := heq 1 (by omega)
    have hy : 1 < stepRatio (d * (1 : ℕ)) τ := by
      refine Real.one_lt_exp_iff.2 ?_
      rw [hexp]
      exact mul_pos (by positivity) (by push_cast; linarith)
    simp only [Nat.sub_self, g0] at h1
    push_cast at h1 hy
    have h2 : l * (1 - stepRatio (d * 1) τ) = 0 := by rw [← h1]; ring
    exact (mul_eq_zero.1 h2).resolve_right (by linarith)
  simp only [hl', zero_mul] at heq
  -- the gain is linear in the count, so the threshold is `d`
  have e2 := heq 2 hK
  have eG : ∀ j : ℕ, G j = Phi (d * j - τ) - Phi (-τ) := fun j => rfl
  rw [show 2 - 1 = 1 from rfl, eG, eG] at e2
  push_cast at e2
  have e2' : Phi (d - τ + d) + Phi (d - τ - d) = 2 * Phi (d - τ) := by
    rw [show d - τ + d = d * 2 - τ by ring, show d - τ - d = -τ by ring]
    rw [mul_one] at e2
    linarith
  have hτd : τ = d := by
    rcases lt_trichotomy (d - τ) 0 with h | h | h
    · have h3 := tlh_Phi_second (neg_pos.2 h) hd0
      rw [show -(d - τ) + d = -(d - τ - d) by ring, show -(d - τ) - d = -(d - τ + d) by ring, Phi_neg, Phi_neg, Phi_neg] at h3
      linarith
    · linarith
    · linarith [tlh_Phi_second h hd0]
  rcases hK.eq_or_lt with h | h
  · rw [← hdK, ← h] at hτ2'
    push_cast at hτ2'
    linarith
  · have e3 := heq 3 h
    rw [show 3 - 1 = 2 from rfl, eG, eG, hτd] at e3
    rw [hτd] at e2
    push_cast at e2 e3
    have h4 := tlh_Phi_second hd0 hd0
    rw [show d * 3 - d = d + d by ring, show d * 2 - d = d by ring] at e3
    rw [show d * 2 - d = d by ring, show d * 1 - d = 0 by ring] at e2
    rw [sub_self] at h4
    linarith

/-- **Strict form of `elsTV_div_antitoneOn`.** For `K ≥ 2` the total variation distance of flat sampling, divided by the rate, is
strictly decreasing in the rate: it is strictly smaller at the rate `u` than at the rate `h u`. -/
theorem elsTV_hospital_lt {K : ℕ} (hK : 2 ≤ K) {a h u : ℝ} (ha : 0 < a) (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) :
    h * elsTV K a u < elsTV K a (h * u) := by
  obtain ⟨hq0, hqu, hq1⟩ := tlh_hu h0 h1 u0 u1
  have hanti := elsTV_div_antitoneOn (K := K) (by omega) ha
  have hle := hanti ⟨hq0, hq1.le⟩ ⟨u0, u1⟩ hqu.le
  simp only at hle
  suffices hlt : elsTV K a u / u < elsTV K a (h * u) / (h * u) by
    rw [div_lt_div_iff₀ u0 hq0] at hlt
    exact lt_of_mul_lt_mul_right (by linarith) u0.le
  refine hle.lt_of_ne fun heq => ?_
  -- the quotient is constant between the two rates; take a rate in the interior and its best threshold
  have hconst : ∀ p, h * u ≤ p → p ≤ u → elsTV K a p / p = elsTV K a u / u := fun p hp hp' =>
    le_antisymm ((hanti ⟨hq0, hq1.le⟩ ⟨hq0.trans_le hp, hp'.trans u1⟩ hp).trans heq.ge)
      (hanti ⟨hq0.trans_le hp, hp'.trans u1⟩ ⟨u0, u1⟩ hp')
  obtain ⟨r, hr1, hr2⟩ := exists_between hqu
  have hr0 : 0 < r := hq0.trans hr1
  obtain ⟨τ, hτ1, hτ2, hτ, hF⟩ := exists_threshold (by omega : 1 ≤ K) ha hr0 (hr2.le.trans u1)
  have hpos := tlh_mean_defect_pos hK ha hr0 (hr2.trans_le u1) hτ1 hτ2 hτ
  have hder : HasDerivAt (fun p => binE K p (gain (a / K) τ) / p)
      (-binE K r (fun J => gain (a / K) τ J - J * (gain (a / K) τ J - gain (a / K) τ (J - 1))) / r ^ 2) r := by
    refine ((hasDerivAt_binE K (gain (a / K) τ) hr0.ne').div (hasDerivAt_id r) hr0.ne').congr_deriv ?_
    rw [binE_sub]
    simp only [id]
    field_simp
    ring
  have hmax : IsLocalMax (fun p => binE K p (gain (a / K) τ) / p) r := by
    filter_upwards [Ioo_mem_nhds hr1 hr2] with p hp
    have hp0 : 0 < p := hq0.trans hp.1
    rw [← hF, hconst r hr1.le hr2.le, ← hconst p hp.1.le hp.2.le]
    exact div_le_div_of_nonneg_right (binE_gain_le hp0.le (hp.2.le.trans u1) a τ) hp0.le
  have hz := hmax.hasDerivAt_eq_zero hder
  rw [neg_div, neg_eq_zero, div_eq_zero_iff] at hz
  rcases hz with hz | hz
  · exact hpos.ne' hz
  · exact (pow_pos hr0 2).ne' hz

/-- Given that the hospital does not take part, the output is noise. So the distance of two-level sampling is `h` times the distance of
the inner sampler. -/
theorem mixTV_hospitalWeight {K : ℕ} {h : ℝ} (h0 : 0 ≤ h) (u : ℝ) {v : Fin (K + 1) → ℝ} (hv : v 0 = 0) :
    mixTV (hospitalWeight K h u) v = h * mixTV (binomWeight K u) v := by
  have e : ∀ z, mixRatio (hospitalWeight K h u) v z - 1 = h * (mixRatio (binomWeight K u) v z - 1) := fun z => by
    simp only [mixRatio, hospitalWeight, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
      ite_true, mul_assoc]
    rw [← Finset.mul_sum, hv]
    simp only [stepRatio]
    norm_num
    ring
  unfold mixTV
  simp only [e, abs_mul, abs_of_nonneg h0]
  rw [integral_const_mul]; ring

/-- **At `ε = 0` two-level sampling is strictly better for the hospital.** Same noise `σ`, same expected number of patients: the total
variation distance of two-level sampling is strictly smaller than the distance of flat sampling. -/
theorem hospital_tv_lt {K : ℕ} (hK : 2 ≤ K) {h u σ : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) (hσ : 0 < σ) :
    mixTV (hospitalWeight K h u) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) <
      mixTV (binomWeight K (h * u)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) := by
  have hK0 : 0 < K := by omega
  rw [mixTV_hospitalWeight h0.le u (by simp), mixTV_els hK0, mixTV_els hK0]
  exact elsTV_hospital_lt hK (by positivity) h0 h1 u0 u1

/-- **The exact noise threshold at `ε = 0`.** For a target `δ > 0`, the calibrated noise of two-level sampling is strictly smaller than
the calibrated noise of flat sampling if and only if `δ < 1 - (1 - h u) ^ K`. (For larger `δ` each positive noise is sufficient for both
samplers, and both infima are `0`.) -/
theorem hospital_tvNoise_lt_iff {K : ℕ} (hK : 2 ≤ K) {h u δ : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1)
    (hδ : 0 < δ) :
    tvNoise (hospitalWeight K h u) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ)) δ <
      tvNoise (binomWeight K (h * u)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ)) δ ↔ δ < 1 - (1 - h * u) ^ K := by
  have hKpos : 0 < K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hKpos
  obtain ⟨hq0, -, hq1⟩ := tlh_hu h0 h1 u0 u1
  have hn0 : 0 ≤ tvNoise (hospitalWeight K h u) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ)) δ :=
    Real.sInf_nonneg fun σ hσ => hσ.1.le
  constructor
  · -- for `δ ≥ 1 - (1 - h u) ^ K` each noise is sufficient for flat sampling
    intro hlt
    by_contra hge
    rw [not_lt] at hge
    have hset : {σ : ℝ | 0 < σ ∧ mixTV (binomWeight K (h * u)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) ≤ δ} = Set.Ioi 0 := by
      ext σ
      rw [Set.mem_ofPred_eq, Set.mem_Ioi]
      refine ⟨fun h => h.1, fun hσ => ⟨hσ, ?_⟩⟩
      rw [mixTV_els hKpos]
      exact (elsTV_lt hKpos (by positivity) hq0 hq1.le).le.trans hge
    have h2 : tvNoise (binomWeight K (h * u)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ)) δ = 0 := by
      rw [tvNoise, hset, csInf_Ioi]
    linarith
  · intro hlt
    rcases hn0.eq_or_lt with hz | hs
    · -- the calibrated noise of two-level sampling is `0`; a small noise is not sufficient for flat sampling
      rw [← hz]
      obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
        ((tendsto_elsTV_atTop hKpos hq0.le hq1.le).eventually (lt_mem_nhds hlt))
      have hm : 0 < max a₀ 1 := lt_max_of_lt_right one_pos
      have hs : 0 < K / max a₀ 1 := by positivity
      refine hs.trans (lt_tvNoise_els hq0.le hq1.le hδ hs fun σ hσ hle => ?_)
      rw [mixTV_els hKpos]
      refine ha₀ _ ((le_max_left a₀ 1).trans ?_)
      rw [le_div_iff₀ hm] at hle
      rw [le_div_iff₀ hσ]
      linarith
    · -- at each noise up to the calibrated noise of two-level sampling its distance is at least `δ`
      set s := tvNoise (hospitalWeight K h u) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ)) δ with hsdef
      set F : ℝ → ℝ := fun σ => mixTV (hospitalWeight K h u) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) with hF
      have hbelow : ∀ σ, 0 < σ → σ < s → δ < F σ := fun σ hσ hσs => by
        by_contra hcon
        have : s ≤ σ := csInf_le ⟨0, fun x hx => hx.1.le⟩ ⟨hσ, not_lt.1 hcon⟩
        linarith
      have hFc : ContinuousAt F s := by
        refine (continuous_mixTV (hospitalWeight_nonneg h0.le h1.le u0.le u1) (sum_hospitalWeight K h u)).continuousAt.comp
          (f := fun (σ : ℝ) (j : Fin (K + 1)) => ((j : ℕ) : ℝ) / σ) ?_
        exact continuousAt_pi.2 fun j => continuousAt_const.div continuousAt_id hs.ne'
      have hat : δ ≤ F s := by
        refine ge_of_tendsto (hFc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio s))) ?_
        filter_upwards [Ioo_mem_nhdsLT hs] with σ hσ using (hbelow σ hσ.1 hσ.2).le
      refine lt_tvNoise_els hq0.le hq1.le hδ hs fun σ hσ hle => ?_
      refine lt_of_le_of_lt ?_ (hospital_tv_lt hK h0 h1 u0 u1 hσ)
      rcases hle.eq_or_lt with rfl | hlt'
      · exact hat
      · exact (hbelow σ hσ hlt').le

/-! ### The two samplers: the outputs, the unique crossing, both directions -/

/-- The output of one step for the hospital: a random number of sampled patients with the weights `w`, plus Gaussian noise with the
standard deviation `σ`. The output without the hospital is `gaussianReal 0 (σ ^ 2)`. -/
noncomputable def hospitalOutput {K : ℕ} (w : Fin (K + 1) → ℝ) (σ : ℝ≥0) : Measure ℝ :=
  ∑ j : Fin (K + 1), ENNReal.ofReal (w j) • gaussianReal ((j : ℕ) : ℝ) (σ ^ 2)

private lemma tlh_scale {σ : ℝ≥0} (hσ : (σ : ℝ) ≠ 0) (m : ℝ) :
    (gaussianReal (m / σ) 1).map (MeasurableEquiv.mulLeft₀ (σ : ℝ) hσ) = gaussianReal m (σ ^ 2) := by
  change (gaussianReal (m / σ) 1).map (fun x => (σ : ℝ) * x) = _
  rw [gaussianReal_map_const_mul, mul_div_cancel₀ _ hσ]
  congr 1
  ext
  simp

private lemma tlh_output_eq_map {K : ℕ} (w : Fin (K + 1) → ℝ) {σ : ℝ≥0} (hσ : (σ : ℝ) ≠ 0) :
    hospitalOutput w σ
      = (mixGauss w fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ).map (MeasurableEquiv.mulLeft₀ (σ : ℝ) hσ) := by
  ext S hS
  rw [Measure.map_apply (MeasurableEquiv.measurable _) hS]
  simp only [hospitalOutput, mixGauss, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tlh_scale hσ, Measure.map_apply (MeasurableEquiv.measurable _) hS]

/-- In units of the noise: the output is the standard mixture with the shifts `j / σ`, in both directions. -/
theorem hockeyStick_hospitalOutput {K : ℕ} (w : Fin (K + 1) → ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) :
    hockeyStick ε (hospitalOutput w σ) (gaussianReal 0 (σ ^ 2))
        = hockeyStick ε (mixGauss w fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) (gaussianReal 0 1) ∧
      hockeyStick ε (gaussianReal 0 (σ ^ 2)) (hospitalOutput w σ)
        = hockeyStick ε (gaussianReal 0 1) (mixGauss w fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  have h0 := tlh_scale hσ' 0
  rw [zero_div] at h0
  rw [tlh_output_eq_map w hσ', ← h0, hockeyStick_map_equiv, hockeyStick_map_equiv]
  exact ⟨rfl, rfl⟩

private lemma tlh_mixTV_eq_call {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (v : ι → ℝ) :
    mixTV w v = hospitalCall (gaussianReal 0 1) (mixRatio w v) 1 := by
  have hi := integrable_mixRatio w v
  have e : ∀ z, |mixRatio w v z - 1| = 2 * max (mixRatio w v z - 1) 0 - (mixRatio w v z - 1) := fun z => by
    rcases le_total (mixRatio w v z) 1 with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
  have h1 : ∫ z, (mixRatio w v z - 1) ∂(gaussianReal 0 1) = 0 := by
    rw [integral_sub hi (integrable_const 1), tlh_integral_mixRatio hw hw1]; simp
  have hi1 : Integrable (fun z => mixRatio w v z - 1) (gaussianReal 0 1) := hi.sub (integrable_const 1)
  unfold mixTV
  simp only [e]
  rw [integral_sub ((tlh_integrable_call hi 1).const_mul 2) hi1, h1, integral_const_mul]
  unfold hospitalCall
  ring

/-- The crossing for the two samplers in the integral form. The crossing level is larger than `1`. -/
private lemma tlh_core {K : ℕ} (hK : 2 ≤ K) {h u σ : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) (hσ : 0 < σ) :
    let W := hospitalCall (gaussianReal 0 1) (mixRatio (hospitalWeight K h u) fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ)
    let F := hospitalCall (gaussianReal 0 1) (mixRatio (binomWeight K (h * u)) fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ)
    ∃ s, 1 < s ∧ W s = F s ∧ (∀ t ≤ (1 - h * u) ^ K, W t = F t) ∧ (∀ t, (1 - h * u) ^ K < t → t < s → W t < F t) ∧
      ∀ t, s < t → F t < W t := by
  intro W F
  obtain ⟨hq0, -, hq1⟩ := tlh_hu h0 h1 u0 u1
  have hw := hospitalWeight_nonneg (K := K) h0.le h1.le u0.le u1
  have hf := binomWeight_nonneg_of_mem (K := K) hq0.le hq1.le
  obtain ⟨x, y, hx, hxy, hs⟩ := tlh_sign_form hK h0 h1 u0 u1 (one_div_pos.2 hσ)
  have e : ∀ j : Fin (K + 1), 1 / σ * ((j : ℕ) : ℝ) = ((j : ℕ) : ℝ) / σ := fun j => by ring
  simp only [e] at hs
  obtain ⟨s, -, hs, heq, hlow, hhigh⟩ := hospitalCall_mixture_crossing (v := fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ)
    (i₀ := 0) (i₁ := Fin.last K) hw hf (sum_hospitalWeight K h u) (sum_binomWeight K (h * u)) (by simp)
    (fun j hj => div_pos (by exact_mod_cast Nat.pos_of_ne_zero fun h => hj (Fin.ext (by simpa using h))) hσ)
    (fun j hj => div_lt_div_of_pos_right (by exact_mod_cast Fin.lt_last_iff_ne_last.2 hj) hσ)
    (flat_lt_hospitalWeight_zero hK h0 h1 u0 u1) (flat_lt_hospitalWeight_last hK h0 h1 u0) hx (hx.trans hxy) hs
  have e0 : binomWeight K (h * u) 0 = (1 - h * u) ^ K := by simp [binomWeight]
  rw [e0] at heq hlow
  refine ⟨s, ?_, hs, heq, hlow, hhigh⟩
  -- the strict comparison of the total variation distances
  have htv := hospital_tv_lt hK h0 h1 u0 u1 hσ
  rw [tlh_mixTV_eq_call hw (sum_hospitalWeight K h u), tlh_mixTV_eq_call hf (sum_binomWeight K (h * u))] at htv
  rcases lt_trichotomy s 1 with h2 | h2 | h2
  · exact absurd (hhigh 1 h2) htv.asymm
  · rw [h2] at hs
    exact absurd hs htv.ne
  · exact h2

/-- **The unique crossing of the two samplers (remove direction).** One hospital with `K ≥ 2` patients, `0 < h < 1`, `0 < u ≤ 1`, noise
`σ > 0`. There is one level `εs > 0` such that two-level sampling has the strictly smaller `δ` for `0 ≤ ε < εs` (and also for the
negative `ε` with `e ^ ε > (1 - h u) ^ K`), the same `δ` at `εs`, and the strictly larger `δ` for each `ε > εs`. For
`e ^ ε ≤ (1 - h u) ^ K` the two values are equal. -/
theorem hospital_unique_crossing {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ εs : ℝ, 0 < εs ∧
      hockeyStick εs (hospitalOutput (hospitalWeight K h u) σ) (gaussianReal 0 (σ ^ 2))
        = hockeyStick εs (hospitalOutput (binomWeight K (h * u)) σ) (gaussianReal 0 (σ ^ 2)) ∧
      (∀ ε, Real.exp ε ≤ (1 - h * u) ^ K →
        hockeyStick ε (hospitalOutput (hospitalWeight K h u) σ) (gaussianReal 0 (σ ^ 2))
          = hockeyStick ε (hospitalOutput (binomWeight K (h * u)) σ) (gaussianReal 0 (σ ^ 2))) ∧
      (∀ ε, (1 - h * u) ^ K < Real.exp ε → ε < εs →
        hockeyStick ε (hospitalOutput (hospitalWeight K h u) σ) (gaussianReal 0 (σ ^ 2))
          < hockeyStick ε (hospitalOutput (binomWeight K (h * u)) σ) (gaussianReal 0 (σ ^ 2))) ∧
      (∀ ε, εs < ε →
        hockeyStick ε (hospitalOutput (binomWeight K (h * u)) σ) (gaussianReal 0 (σ ^ 2))
          < hockeyStick ε (hospitalOutput (hospitalWeight K h u) σ) (gaussianReal 0 (σ ^ 2))) := by
  have hσ0 : (0 : ℝ) < σ := by positivity
  obtain ⟨hq0, -, hq1⟩ := tlh_hu h0 h1 u0 u1
  obtain ⟨s, hs1, hs, heq, hlow, hhigh⟩ := tlh_core hK h0 h1 u0 u1 hσ0
  have hspos : 0 < s := by linarith
  simp only [(hockeyStick_hospitalOutput _ hσ _).1, hockeyStick_mixGauss_eq_hospitalCall
    (hospitalWeight_nonneg (K := K) h0.le h1.le u0.le u1), hockeyStick_mixGauss_eq_hospitalCall
    (binomWeight_nonneg_of_mem (K := K) hq0.le hq1.le)]
  refine ⟨Real.log s, Real.log_pos hs1, by rw [Real.exp_log hspos, hs], fun ε hε => by rw [heq _ hε],
    fun ε hε h => ?_, fun ε h => ?_⟩
  · exact tlh_ofReal_lt (tlh_call_nonneg _ _) (hlow _ hε ((Real.lt_log_iff_exp_lt hspos).1 h))
  · exact tlh_ofReal_lt (tlh_call_nonneg _ _) (hhigh _ ((Real.log_lt_iff_lt_exp hspos).1 h))

private lemma tlh_flat_zero_lt_one {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) :
    (1 - h * u) ^ K < 1 := by
  obtain ⟨hq0, -, hq1⟩ := tlh_hu h0 h1 u0 u1
  exact pow_lt_one₀ (by linarith) (by linarith) (by omega)

/-- There is exactly one nonnegative `ε` at which the two samplers have the same `δ` (remove direction). It is positive. -/
theorem hospital_existsUnique_crossing {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃! ε : ℝ, 0 ≤ ε ∧ hockeyStick ε (hospitalOutput (hospitalWeight K h u) σ) (gaussianReal 0 (σ ^ 2))
      = hockeyStick ε (hospitalOutput (binomWeight K (h * u)) σ) (gaussianReal 0 (σ ^ 2)) := by
  obtain ⟨εs, hpos, heq, -, hlow, hhigh⟩ := hospital_unique_crossing hK h0 h1 u0 u1 hσ
  refine ⟨εs, ⟨hpos.le, heq⟩, fun ε ⟨hε, he⟩ => ?_⟩
  rcases lt_trichotomy ε εs with h2 | h2 | h2
  · exact absurd he (hlow ε ((tlh_flat_zero_lt_one hK h0 h1 u0 u1).trans_le (Real.one_le_exp hε)) h2).ne
  · exact h2
  · exact absurd he (hhigh ε h2).ne'

/-- **Add direction.** For each `ε ≥ 0` the `δ` of two-level sampling is at most the `δ` of flat sampling. It is strictly smaller if
`e ^ (-ε) > (1 - h u) ^ K`, and equal in the other case. -/
theorem hospital_add_direction {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (Real.exp (-ε) ≤ (1 - h * u) ^ K →
      hockeyStick ε (gaussianReal 0 (σ ^ 2)) (hospitalOutput (hospitalWeight K h u) σ)
        = hockeyStick ε (gaussianReal 0 (σ ^ 2)) (hospitalOutput (binomWeight K (h * u)) σ)) ∧
    ((1 - h * u) ^ K < Real.exp (-ε) →
      hockeyStick ε (gaussianReal 0 (σ ^ 2)) (hospitalOutput (hospitalWeight K h u) σ)
        < hockeyStick ε (gaussianReal 0 (σ ^ 2)) (hospitalOutput (binomWeight K (h * u)) σ)) := by
  have hσ0 : (0 : ℝ) < σ := by positivity
  obtain ⟨hq0, -, hq1⟩ := tlh_hu h0 h1 u0 u1
  obtain ⟨s, hs1, -, heq, hlow, -⟩ := tlh_core hK h0 h1 u0 u1 hσ0
  have hw := hospitalWeight_nonneg (K := K) h0.le h1.le u0.le u1
  have hw1 := sum_hospitalWeight K h u
  rw [(hockeyStick_hospitalOutput _ hσ _).2, (hockeyStick_hospitalOutput _ hσ _).2,
    hockeyStick_mixGauss_add_eq hw hw1,
    hockeyStick_mixGauss_add_eq (binomWeight_nonneg_of_mem (K := K) hq0.le hq1.le) (sum_binomWeight K (h * u))]
  refine ⟨fun h2 => by rw [heq _ h2], fun h2 => tlh_ofReal_lt ?_ ?_⟩
  · -- the value is not negative: the call is at least the mean minus the level
    set v : Fin (K + 1) → ℝ := fun j => ((j : ℕ) : ℝ) / σ
    have h3 := tlh_call_eq_put (integrable_mixRatio (hospitalWeight K h u) v) (Real.exp (-ε))
    rw [tlh_integral_mixRatio hw hw1] at h3
    have h4 : 0 ≤ ∫ z, max (Real.exp (-ε) - mixRatio (hospitalWeight K h u) v z) 0 ∂(gaussianReal 0 1) :=
      integral_nonneg fun _ => le_max_right _ _
    have hee : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    rw [h3]
    nlinarith [mul_nonneg (Real.exp_pos ε).le h4]
  · have h3 := hlow _ h2 ((Real.exp_le_one_iff.2 (by linarith)).trans_lt hs1)
    linarith [mul_lt_mul_of_pos_left h3 (Real.exp_pos ε)]

/-- For each count law the remove direction is the larger one. -/
theorem hospitalOutput_add_le_remove {K : ℕ} {w : Fin (K + 1) → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) {σ : ℝ≥0}
    (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (gaussianReal 0 (σ ^ 2)) (hospitalOutput w σ)
      ≤ hockeyStick ε (hospitalOutput w σ) (gaussianReal 0 (σ ^ 2)) := by
  have h := remove_dominates_add_finite_mixture (ι := Unit) (fun j => ENNReal.ofReal (w j))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hw j, hw1, ENNReal.ofReal_one])
    (fun (j : Fin (K + 1)) _ => ((j : ℕ) : ℝ)) (fun _ => σ) (fun _ => hσ) hε
  have hN : ∀ m : ℝ, (Measure.pi fun _ : Unit => gaussianReal m (σ ^ 2)).map (MeasurableEquiv.funUnique Unit ℝ)
      = gaussianReal m (σ ^ 2) := fun m => (measurePreserving_funUnique (gaussianReal m (σ ^ 2)) Unit).map_eq
  have hP : (∑ j, ENNReal.ofReal (w j) • Measure.pi fun _ : Unit => gaussianReal ((j : ℕ) : ℝ) (σ ^ 2)).map
      (MeasurableEquiv.funUnique Unit ℝ) = hospitalOutput w σ := by
    ext S hS
    rw [Measure.map_apply (MeasurableEquiv.measurable _) hS]
    simp only [hospitalOutput, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hN ((j : ℕ) : ℝ), Measure.map_apply (MeasurableEquiv.measurable _) hS, hN]
  rw [← hockeyStick_map_equiv ε _ _ (MeasurableEquiv.funUnique Unit ℝ),
    ← hockeyStick_map_equiv ε (∑ j, _) _ (MeasurableEquiv.funUnique Unit ℝ), hP, noisePi, hN] at h
  exact h

/-- The two-sided `δ` of one step for the unit "one hospital": the larger one of the two directions. -/
noncomputable def hospitalCurve {K : ℕ} (w : Fin (K + 1) → ℝ) (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  max (hockeyStick ε (hospitalOutput w σ) (gaussianReal 0 (σ ^ 2)))
    (hockeyStick ε (gaussianReal 0 (σ ^ 2)) (hospitalOutput w σ))

/-- **The two-sided privacy curves cross exactly once on `ε ≥ 0`.** Two-level sampling is strictly better for `0 ≤ ε < εs` and strictly
worse for `ε > εs`. -/
theorem hospitalCurve_unique_crossing {K : ℕ} (hK : 2 ≤ K) {h u : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ εs : ℝ, 0 < εs ∧ hospitalCurve (hospitalWeight K h u) σ εs = hospitalCurve (binomWeight K (h * u)) σ εs ∧
      (∀ ε, 0 ≤ ε → ε < εs → hospitalCurve (hospitalWeight K h u) σ ε < hospitalCurve (binomWeight K (h * u)) σ ε) ∧
      (∀ ε, εs < ε → hospitalCurve (binomWeight K (h * u)) σ ε < hospitalCurve (hospitalWeight K h u) σ ε) := by
  obtain ⟨hq0, -, hq1⟩ := tlh_hu h0 h1 u0 u1
  obtain ⟨εs, hpos, heq, -, hlow, hhigh⟩ := hospital_unique_crossing hK h0 h1 u0 u1 hσ
  have eW : ∀ ε, 0 ≤ ε → hospitalCurve (hospitalWeight K h u) σ ε
      = hockeyStick ε (hospitalOutput (hospitalWeight K h u) σ) (gaussianReal 0 (σ ^ 2)) := fun ε hε =>
    max_eq_left (hospitalOutput_add_le_remove (hospitalWeight_nonneg h0.le h1.le u0.le u1) (sum_hospitalWeight K h u) hσ hε)
  have eF : ∀ ε, 0 ≤ ε → hospitalCurve (binomWeight K (h * u)) σ ε
      = hockeyStick ε (hospitalOutput (binomWeight K (h * u)) σ) (gaussianReal 0 (σ ^ 2)) := fun ε hε =>
    max_eq_left (hospitalOutput_add_le_remove (binomWeight_nonneg_of_mem hq0.le hq1.le) (sum_binomWeight K (h * u)) hσ hε)
  refine ⟨εs, hpos, by rw [eW _ hpos.le, eF _ hpos.le, heq], fun ε hε h2 => ?_, fun ε h2 => ?_⟩
  · rw [eW _ hε, eF _ hε]
    exact hlow ε ((tlh_flat_zero_lt_one hK h0 h1 u0 u1).trans_le (Real.one_le_exp hε)) h2
  · rw [eW _ (hpos.trans h2).le, eF _ (hpos.trans h2).le]
    exact hhigh ε h2

/-! ### The convex order, the Rényi divergence and the Kullback–Leibler divergence -/

/-- The sign pattern `+, -, +` and equal means give the convex order: the law `q` is smaller than the law `p`. The hypothesis `hsign`
is the one of `mixGauss_unique_crossing`. -/
theorem convexLE_of_hospital_sign {p q v : ι → ℝ} (hpq : ∑ i, p i = ∑ i, q i) (hmean : ∑ i, p i * v i = ∑ i, q i * v i)
    {x y : ℝ} (hxy : x < y) (hsign : ∀ i, 0 ≤ (p i - q i) * ((v i - x) * (v i - y))) : ConvexLE q v p v := by
  intro f hf
  have hyx : 0 < y - x := by linarith
  -- the line through the graph at `x` and `y`
  set k := (f y - f x) / (y - x) with hk
  have hky : f x + k * (y - x) = f y := by rw [hk]; field_simp; ring
  have hslope : ∀ t, 0 ≤ (f t - (f x + k * (t - x))) * ((t - x) * (t - y)) := fun t => by
    have hconv := fun (a b c : ℝ) (hab : a < b) (hbc : b < c) =>
      (convexOn_iff_slope_mono_adjacent.1 hf).2 (Set.mem_univ a) (Set.mem_univ c) hab hbc
    rcases lt_trichotomy t x with h | h | h
    · have h2 := hconv t x y h hxy
      rw [div_le_div_iff₀ (by linarith) hyx] at h2
      have h3 : k * (y - x) = f y - f x := by linarith
      have h4 : 0 ≤ (f t - (f x + k * (t - x))) * (y - x) := by nlinarith
      exact mul_nonneg (nonneg_of_mul_nonneg_left h4 hyx) (by nlinarith)
    · subst h; simp
    · rcases lt_trichotomy t y with h' | h' | h'
      · have h2 := hconv x t y h h'
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at h2
        have h3 : k * (y - x) = f y - f x := by linarith
        have h4 : (f t - (f x + k * (t - x))) * (y - x) ≤ 0 := by nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonpos_left h4 hyx) (by nlinarith)
      · subst h'; simp
      · have h2 := hconv x y t hxy h'
        rw [div_le_div_iff₀ hyx (by linarith)] at h2
        have h3 : k * (y - x) = f y - f x := by linarith
        have h4 : 0 ≤ (f t - (f x + k * (t - x))) * (y - x) := by nlinarith
        exact mul_nonneg (nonneg_of_mul_nonneg_left h4 hyx) (by nlinarith)
  have hterm : ∀ i, 0 ≤ (p i - q i) * (f (v i) - (f x + k * (v i - x))) := fun i => by
    have h1 := hsign i
    have h2 := hslope (v i)
    rcases lt_trichotomy ((v i - x) * (v i - y)) 0 with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left h1 h) (nonpos_of_mul_nonneg_left h2 h)
    · rcases mul_eq_zero.1 h with h3 | h3
      · rw [show v i = x by linarith]; simp
      · rw [show v i = y by linarith, hky]; simp
    · exact mul_nonneg (nonneg_of_mul_nonneg_left h1 h) (nonneg_of_mul_nonneg_left h2 h)
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ univ) => hterm i
  have e : ∑ i, (p i - q i) * (f (v i) - (f x + k * (v i - x)))
      = (∑ i, p i * f (v i) - ∑ i, q i * f (v i)) - (f x - k * x) * (∑ i, p i - ∑ i, q i)
        - k * (∑ i, p i * v i - ∑ i, q i * v i) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hpq, hmean] at hsum
  linarith

/-- **The number of patients under two-level sampling is larger in the convex order than under flat sampling.** -/
theorem hospital_convexLE {K : ℕ} (hK : 2 ≤ K) {h u d : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) (hd : 0 < d) :
    ConvexLE (binomWeight K (h * u)) (fun j : Fin (K + 1) => d * (j : ℕ)) (hospitalWeight K h u)
      (fun j : Fin (K + 1) => d * (j : ℕ)) := by
  obtain ⟨x, y, -, hxy, hs⟩ := tlh_sign_form hK h0 h1 u0 u1 hd
  refine convexLE_of_hospital_sign (by rw [sum_hospitalWeight, sum_binomWeight]) ?_ hxy hs
  obtain ⟨e1, e2⟩ := hospitalWeight_mean_eq K h u
  simp only [mul_left_comm _ d]
  rw [← Finset.mul_sum, ← Finset.mul_sum, e1, e2]

/-- A weak tangent inequality at the midpoint and strict convexity give the strict tangent inequality. -/
private lemma tlh_strict_tangent {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f) {x y k : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (ht : ∀ m, 0 < m → f x + (k * m - k * x) ≤ f m) : f x + (k * y - k * x) < f y := by
  have h1 := hf.2 (Set.mem_Ici.2 hx.le) (Set.mem_Ici.2 hy.le) hxy (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have h2 := ht (1 / 2 * x + 1 / 2 * y) (by positivity)
  simp only [smul_eq_mul] at h1
  linarith

section Strict

variable {κ : Type*} [Fintype κ] {w v : ι → ℝ} {w' v' : κ → ℝ}

private lemma tlh_ratio_pos (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (v : ι → ℝ) (z : ℝ) : 0 < mixRatio w v z := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos fun i (_ : i ∈ univ) => h i
    linarith
  exact (mul_pos hi (Real.exp_pos _)).trans_le (Finset.single_le_sum (f := fun i => w i * stepRatio (v i) z)
    (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (mem_univ i))

/-- The strict form of `mixMoment_le_of_convexLE`: if the two likelihood ratios are different at some point, then the moment of each
order `α > 1` is strictly smaller. -/
theorem mixMoment_lt_of_convexLE (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hw' : ∀ j, 0 ≤ w' j) (hw1' : ∑ j, w' j = 1)
    (h : ConvexLE w v w' v') {z₀ : ℝ} (hz₀ : mixRatio w v z₀ ≠ mixRatio w' v' z₀) {α : ℝ} (hα : 1 < α) :
    mixMoment w v α < mixMoment w' v' α := by
  have := tlh_isOpenPos
  have hβ : 0 ≤ α - 1 := by linarith
  have hα0 : 0 ≤ α := by linarith
  have hL := mixRatio_growth w v
  have hL' := mixRatio_growth w' v'
  have h0 := tlh_ratio_pos hw hw1 v
  have h0' := tlh_ratio_pos hw' hw1' v'
  have hF : ExpGrowth (fun z => α * mixRatio w v z ^ (α - 1)) :=
    ExpGrowth.mul (ExpGrowth.const α) (ExpGrowth.rpow hL (fun z => (h0 z).le) hβ)
  have key := integral_mul_mixRatio_le h hF ((convexOn_mixRatio_rpow hw v hβ).smul hα0)
  have g1 := ExpGrowth.rpow hL (fun z => (h0 z).le) hα0
  have g1' := ExpGrowth.rpow hL' (fun z => (h0' z).le) hα0
  have g2 := ExpGrowth.mul hF hL'
  have g3 := ExpGrowth.mul hF hL
  have i1 := ExpGrowth.integrable g1
  have i1' := ExpGrowth.integrable g1'
  have i2 := ExpGrowth.integrable g2
  have i3 := ExpGrowth.integrable g3
  have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := gaussianReal 0 1) (x := z₀)
    (g1'.1.sub (g1.1.add (g2.1.sub g3.1))) (i1'.sub (i1.add (i2.sub i3)))
    (fun z => sub_nonneg.2 (rpow_tangent (h0 z).le (h0' z).le hα.le))
    (sub_pos.2 (tlh_strict_tangent (strictConvexOn_rpow hα) (h0 z₀) (h0' z₀) hz₀ fun m hm =>
      rpow_tangent (h0 z₀).le hm.le hα.le)).ne'
  rw [integral_sub' i1' (i1.add (i2.sub i3)),
    integral_add' i1 (i2.sub i3), integral_sub' i2 i3] at hpos
  unfold mixMoment
  linarith

/-- The strict form of `mixEntropy_le_of_convexLE`. -/
theorem mixEntropy_lt_of_convexLE (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hw' : ∀ j, 0 ≤ w' j) (hw1' : ∑ j, w' j = 1)
    (h : ConvexLE w v w' v') {z₀ : ℝ} (hz₀ : mixRatio w v z₀ ≠ mixRatio w' v' z₀) : mixEntropy w v < mixEntropy w' v' := by
  have := tlh_isOpenPos
  obtain ⟨i, hi⟩ := exists_pos_of_sum_eq_one hw1
  obtain ⟨j, hj⟩ := exists_pos_of_sum_eq_one hw1'
  have hL := mixRatio_growth w v
  have hL' := mixRatio_growth w' v'
  have h0 := tlh_ratio_pos hw hw1 v
  have h0' := tlh_ratio_pos hw' hw1' v'
  have hF : ExpGrowth (fun z => 1 + Real.log (mixRatio w v z)) :=
    ExpGrowth.add (ExpGrowth.const 1) (log_mixRatio_growth hw v hi)
  have key := integral_mul_mixRatio_le h hF ((convexOn_const 1 convex_univ).add (convexOn_log_mixRatio hw v h0))
  have g1 := ExpGrowth.mul hL (log_mixRatio_growth hw v hi)
  have g1' := ExpGrowth.mul hL' (log_mixRatio_growth hw' v' hj)
  have g2 := ExpGrowth.mul hF hL'
  have g3 := ExpGrowth.mul hF hL
  have i1 := ExpGrowth.integrable g1
  have i1' := ExpGrowth.integrable g1'
  have i2 := ExpGrowth.integrable g2
  have i3 := ExpGrowth.integrable g3
  have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := gaussianReal 0 1) (x := z₀)
    (g1'.1.sub (g1.1.add (g2.1.sub g3.1))) (i1'.sub (i1.add (i2.sub i3)))
    (fun z => sub_nonneg.2 (mul_log_tangent (h0 z) (h0' z)))
    (sub_pos.2 (tlh_strict_tangent Real.strictConvexOn_mul_log (h0 z₀) (h0' z₀) hz₀ fun m hm =>
      mul_log_tangent (h0 z₀) hm)).ne'
  rw [integral_sub' i1' (i1.add (i2.sub i3)),
    integral_add' i1 (i2.sub i3), integral_sub' i2 i3] at hpos
  unfold mixEntropy
  linarith

end Strict

/-- **In Rényi and Kullback–Leibler divergence two-level sampling is strictly worse (remove direction).** The Rényi divergence of the
order `α > 1` from the noise is `log (mixMoment w v α) / (α - 1)`; the Kullback–Leibler divergence is `mixEntropy w v`. -/
theorem hospital_renyi_lt {K : ℕ} (hK : 2 ≤ K) {h u σ : ℝ} (h0 : 0 < h) (h1 : h < 1) (u0 : 0 < u) (u1 : u ≤ 1) (hσ : 0 < σ) :
    (∀ α : ℝ, 1 < α →
      Real.log (mixMoment (binomWeight K (h * u)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) α) / (α - 1) <
        Real.log (mixMoment (hospitalWeight K h u) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) α) / (α - 1)) ∧
      mixEntropy (binomWeight K (h * u)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) <
        mixEntropy (hospitalWeight K h u) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) := by
  obtain ⟨hq0, -, hq1⟩ := tlh_hu h0 h1 u0 u1
  have hw := hospitalWeight_nonneg (K := K) h0.le h1.le u0.le u1
  have hf := binomWeight_nonneg_of_mem (K := K) hq0.le hq1.le
  have hc := hospital_convexLE hK h0 h1 u0 u1 (one_div_pos.2 hσ)
  have e : ∀ j : Fin (K + 1), 1 / σ * ((j : ℕ) : ℝ) = ((j : ℕ) : ℝ) / σ := fun j => by ring
  simp only [e] at hc
  -- the two likelihood ratios are different, because the total variation distances are different
  obtain ⟨z, hz⟩ : ∃ z, mixRatio (binomWeight K (h * u)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) z
      ≠ mixRatio (hospitalWeight K h u) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) z := by
    by_contra hcon
    push Not at hcon
    have := hospital_tv_lt hK h0 h1 u0 u1 hσ
    simp only [mixTV, hcon] at this
    exact lt_irrefl _ this
  refine ⟨fun α hα => ?_, mixEntropy_lt_of_convexLE hf (sum_binomWeight K _) hw (sum_hospitalWeight K h u) hc hz⟩
  have hlt := mixMoment_lt_of_convexLE hf (sum_binomWeight K _) hw (sum_hospitalWeight K h u) hc hz hα
  have hpos := (Real.exp_pos _).trans_le
    (exp_le_mixMoment (v := fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) hf (sum_binomWeight K _) hα.le)
  exact div_lt_div_of_pos_right (Real.log_lt_log hpos hlt) (by linarith)

end DPLean
