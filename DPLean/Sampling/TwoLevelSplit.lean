import DPLean.Sampling.TwoLevelMultiStep
import DPLean.Sampling.TwoLevelReversal
import DPLean.Allocation.TotalVariation
import DPLean.Renyi.Basic

/-!
# Two-level sampling with a fixed total rate: which split is better?

## The setting

Fix a nonzero finite-dimensional real inner product space for the gradients and a noise level `σ > 0`. Training has `T` steps.
In each step a hospital takes part with the probability `h`. The participation coins are independent across the steps. The schedule of
participations is independent of the data, of the record sampling coins and of the Gaussian noises. Conditional on the schedule, each step
with participation uses fresh independent record sampling (each record with the probability `u`) and fresh Gaussian noise. It releases the
sum of the sampled gradients (norm at most `1`) plus the noise `N(0, σ² I)`. A step without participation releases pure Gaussian noise.
The observer receives the complete sequence of noisy sums. The participation and the sampling indicators are hidden. At each given history
the common records use the same measurable gradient rule on both neighbouring data sets. The total rate `q = h u` is fixed. The file compares two splits
`(h, q / h)` and `(h', q / h')` with `0 < q ≤ h < h' ≤ 1`. The split `h' = 1` is flat sampling with the rate `q`.

There are two privacy units.

* One patient (one record). The mechanism is `hospitalRun` of `DPLean.Sampling.TwoLevelMultiStep` with the schedule law `bernoulliMask`.
  The worst case is the least upper bound over all hospital sizes, all adaptive gradient rules of norm at most `1` and all targets:
  `sSup (removeValues …)`, `sSup (addValues …)`. It is a supremum. The file does not say that it is attained.
* One hospital with `K` records. The number of its sampled records has the law `hospitalWeight K h (q / h)`. All records have the same
  unit gradient, so one step gives `P_h`, the law of this number plus `N(0, σ²)` (`hospitalOutput`), against `Q = N(0, σ²)`. The `T`-step
  laws are the products `hospitalProdRun` and `noiseRun`.

## The results

Patient:

* `releasedStep_bind_splitKernel`: a Markov kernel (`splitKernel`) maps the released-indicator pair of the split `(h, q / h)` to the pair
  of the split `(h', q / h')`. `dominates_split`: the domination of the `T`-fold products, for each real `ε` and in both directions.
* `patient_split_le`: for each `T` and each `ε ≥ 0`, the worst case for `h'` is at most the worst case for `h`: for removal, for
  addition, and for both directions together.
* `patient_split_lt`: removal, and both directions together, are strict for `ε > 0` and `T ≥ 1`, and for `ε = 0` and `T ≥ 2`.
* `patient_split_one_step`: at `T = 1` and `ε = 0` the removal supremum is `q (2 Φ(1 / (2 σ)) - 1)` for every split.
  `patient_split_one_step_add`: by the symmetry of the total variation distance, the addition supremum and the two-sided supremum have
  the same value. So there is no strict inequality in this case.

Hospital, `K ≥ 2` records:

* `hospital_split_convexLE`: the number of sampled records is smaller in the convex order for the larger hospital rate.
* `hospital_split_renyi_lt`: for each real `α > 1` and each `T ≥ 1`, the Rényi divergence `D_α(P^T ‖ Q^T)` (remove direction) is strictly
  smaller for `h'`. `renyiDivergence_hospital` gives its value, `T log (mixMoment …) / (α - 1)`. `hospital_split_moment_lt` contains also
  the Kullback–Leibler form for one step.
* `hospital_split_tv_lt`: at one step the total variation distance has the opposite order, `TV(P_h, Q) < TV(P_h', Q)`.
* `hospital_split_reverse_renyi`: the direction is important. For each `α > 1` and `T ≥ 1`, and for all sufficiently small `σ > 0`, the
  divergence `D_α(Q^T ‖ P_h^T)` in the reverse order is strictly larger for `h'`. `tendsto_reverse_renyi_smallNoise` gives the limit
  `T log (1 / w₀)` for `σ → 0`, where `w₀` is the probability of the count `0`. `reverse_renyi_example`: for one step (`T = 1`), `K = 2`
  and `q = 1/2`, the limits are `log 2` at `h = 1/2` and `log 4` at `h' = 1`.

## The meaning for training on clinical text

With the same total rate `q`, a smaller hospital rate `h` is not better for the worst case of the patient at any
`ε ≥ 0`. For the hospital with constant aligned unit gradients (`K ≥ 2`), a larger `h` decreases the removal Rényi divergence and increases
the one-step total variation distance. So the preferred split for this pair depends on the privacy measure and on the number of steps.

Numbers, not proved here (from a working script that is not in the repository). One patient, `q = 0.04`, `T = 100`, `σ = 1`, `ε = 2`,
remove direction (double precision, not certified): the value is between `0.044296` and `0.044322` for `h = 0.2`, between `0.004997` and `0.005011` for `h = 0.5`, and
between `0.000308` and `0.000311` for `h = 1`. One hospital, one step, `K = 5`, `q = 0.2`, `σ = 1`: from `h = 0.2` to `h = 1` the Rényi
divergence of the order `2` decreases from `21.781` to `9.209`, and the total variation distance increases from `0.1975` to `0.3334`.

## The proof

Patient. The kernel keeps each tagged output. It replaces a null symbol, with the probability `(h' - h) / (1 - h)`, by a tagged fresh draw of
`N(0, σ²)`. Without the target the null probability becomes `1 - h'`. With the target the probability of a shifted output stays `h u = q`.
Apply the kernel in each step and use post-processing. Then use the exact worst case of `DPLean.Sampling.TwoLevelMultiStep`.

Strictness. Condition on the original participation coins; the experiment of `h'` does not show them. For `ε > 0`: in the branch without any
participation the two laws are equal, so an optimal event of this branch must have the probability zero there. Every other branch is
absolutely continuous with respect to this branch, so the event has the probability zero in every branch. But the branch with a
participation in all steps has a positive probability and a positive removal divergence. So no event is optimal in every branch. For `ε = 0` and `T ≥ 2`: take the branch with a participation only in step `1` and the branch with a participation only in
step `2`. On the event "output `1` is real and above `1/2`, output `2` is real and below `1/2`" the two branches have opposite signs
(`hockeyStick_bind_lt_of_conflict`). This argument is different from the one in the referee report, which uses a strict Jensen
inequality for the likelihood ratios.

Hospital. The split `(h, u)` is the split `(h / h', u)` behind a common coin with the probability `h'`. So the comparison of two-level
sampling with flat sampling (`hospital_convexLE`, `hospital_tv_lt`) at the hospital rate `h / h'` gives both orders. For the Rényi
divergence use the strict comparison of the moments from the convex order (`mixMoment_lt_of_convexLE`). For the reverse order with small
noise, the likelihood ratio tends to the weight of the count `0`, and dominated convergence gives the limit.

## Limits

* The patient theorem compares least upper bounds over all hospital sizes. It does not order two given collections of gradients.
* The participation coins are fresh and independent. For another schedule with the same participation rate the comparison can be different.
* The addition inequality is not strict in general. At `T = 1` and `ε = 0` there is equality (`patient_split_one_step_add`). Also, for
  `q < h < h'` both addition divergences are zero for `ε ≥ -T log(1 - q / h)`. This second fact is a short argument on paper (the audit
  report has it); it is not in this file.
* The hospital theorems are for the pair with constant aligned unit gradients. The referee report has a proof on paper that this pair
  dominates all adaptive gradients of the hospital. That proof is not in this file.
* The reverse Rényi comparison is only for small noise. The threshold `σ₀` depends on `K`, `q`, `h`, `h'`, `α` and `T`, and the file gives
  no value for it. At a larger noise the reverse divergence is not always monotone in `h`. The audit report has a numerical example:
  `K = 5`, `q = 0.1`, `σ = 2`, `T = 1`, order `2`, with the values `0.06219` (`h = 0.1`), `0.05460` (`h = 0.37`) and `0.05539` (`h = 1`).
* The total variation comparison is for one step. `hospital_tv_reversal` in `DPLean.Sampling.TwoLevelReversal` shows that the order can
  change after more steps.

## Earlier work

The sources are the referee report `reviews/codex_scan8_multi_check.md`, Section 5 and Section 8.3, and the audit report
`reviews/codex_scan9_lean_audit_c1.md`, Section 3.8.

* Patient, weak ordering: FOLLOWS EASILY. The audit report names the disclosed-client experiment of arXiv 2205.01556 (Section 5.1.2 and
  Theorem 5.2). Apply the kernel independently in each step and use the exact supremum for a hidden schedule. Section 5.4 of that paper
  also studies the two rates at a fixed product, and it reports the direction of the trade-off numerically.
* Patient, strict inequalities: they need a separate argument, because data processing gives only a weak inequality. The argument is in
  this file.
* Hospital: PARTLY KNOWN. arXiv 2407.07737 (Lemma 1) has the Rényi comparison in the remove direction for integer orders at the boundary of
  user sampling, after a change of the scale. arXiv 2401.10294 (Theorem 3.1 and Section 3.3) has the binomial mixture of Gaussian laws for
  flat sampling, its composition, and attainment with aligned gradients. arXiv 2403.04867 (Theorem 3.8) has a related analysis of group
  mixtures. arXiv 2408.09943 (Theorem 4.1) has a binomial average of Gaussian moment bounds. arXiv 2502.02410 discusses the trade-off
  between two sampling levels for time series. We did not find the comparison for two arbitrary splits in another source.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

open private gaussianReal_density from DPLean.Allocation.TotalVariation
open private hockeyStick_taggedPi hockeyStick_bind_lt from DPLean.Sampling.TwoLevelMultiStep
open private ExpGrowth ExpGrowth.integrable ExpGrowth.rpow mixRatio_growth from DPLean.Sampling.ConvexOrder
open private mixGauss_eq_withDensity from DPLean.Sampling.ConvexOrderLimits
open private tlh_scale tlh_output_eq_map tlh_mixRatio_nonneg tlh_ratio_pos tlh_mixTV_eq_call tlh_call_nonneg tlh_ofReal_lt
  from DPLean.Sampling.TwoLevelHospital

/-! ### The kernel -/

section Kernel

/-- The replacement probability `r = (h' - h) / (1 - h)`. -/
noncomputable def splitRate (h h' : ℝ≥0∞) : ℝ≥0∞ := (h' - h) / (1 - h)

/-- **The Markov kernel between two splits.** A tagged output `(true, x)` is not changed. A null symbol is replaced, with the
probability `r`, by a tagged fresh draw of the noise `N(0, σ²)`; with the probability `1 - r` it stays a null symbol. The kernel does
not use the data. -/
noncomputable def splitKernel (r : ℝ≥0∞) (σ : ℝ≥0) : Kernel (Bool × ℝ) (Bool × ℝ) :=
  ⟨fun x => if x.1 = true then Measure.dirac x else releasedStep r (gaussianReal 0 (σ ^ 2)),
    Measurable.ite (measurable_fst (measurableSet_singleton true)) Measure.measurable_dirac measurable_const⟩

private lemma splitKernel_apply (r : ℝ≥0∞) (σ : ℝ≥0) (x : Bool × ℝ) :
    splitKernel r σ x = if x.1 = true then Measure.dirac x else releasedStep r (gaussianReal 0 (σ ^ 2)) := rfl

variable {h h' q : ℝ≥0∞}

private lemma isProb_tag (M : Measure ℝ) [IsProbabilityMeasure M] : IsProbabilityMeasure (M.map (Prod.mk true)) :=
  ⟨by rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]; simp⟩

private lemma isProb_releasedStep (hh : h ≤ 1) (M : Measure ℝ) [IsProbabilityMeasure M] : IsProbabilityMeasure (releasedStep h M) := by
  have := isProb_tag M
  exact mix_isProbabilityMeasure h hh _ _

theorem splitRate_le_one (h1 : h' ≤ 1) : splitRate h h' ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact tsub_le_tsub_right h1 h)

theorem splitRate_ne_zero (hh : h < h') : splitRate h h' ≠ 0 :=
  ENNReal.div_ne_zero.2 ⟨(tsub_pos_of_lt hh).ne', ENNReal.sub_ne_top ENNReal.one_ne_top⟩

theorem isMarkovKernel_splitKernel {r : ℝ≥0∞} (hr : r ≤ 1) (σ : ℝ≥0) : IsMarkovKernel (splitKernel r σ) := by
  have := isProb_releasedStep hr (gaussianReal 0 (σ ^ 2))
  exact ⟨fun x => by rw [splitKernel_apply]; split_ifs <;> infer_instance⟩

/-- The three weights of the output: null symbol, unshifted noise, shifted noise. -/
private lemma split_weights (hh : h < h') (h1 : h' ≤ 1) :
    (1 - h) * splitRate h h' = h' - h ∧ (1 - h) * (1 - splitRate h h') = 1 - h' := by
  have hlt : h < 1 := hh.trans_le h1
  have e : (1 - h) * splitRate h h' = h' - h :=
    ENNReal.mul_div_cancel (tsub_pos_of_lt hlt).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)
  refine ⟨e, ?_⟩
  rw [ENNReal.mul_sub fun _ _ => ENNReal.sub_ne_top ENNReal.one_ne_top, mul_one, e, tsub_tsub_tsub_cancel_right hh.le]

private lemma split_shift (hq0 : q ≠ 0) (hqh : q ≤ h) (hh : h < h') (h1 : h' ≤ 1) :
    h * (q / h) = q ∧ h' * (q / h') = q ∧ (h' - h) + h * (1 - q / h) = h' * (1 - q / h') := by
  have hlt : h < 1 := hh.trans_le h1
  have a0 : h ≠ 0 := ((pos_iff_ne_zero.2 hq0).trans_le hqh).ne'
  have a0' : h' ≠ 0 := (hh.trans_le' zero_le).ne'
  have ht : h ≠ ∞ := hlt.ne_top
  have ht' : h' ≠ ∞ := (h1.trans_lt ENNReal.one_lt_top).ne
  have e : h * (q / h) = q := ENNReal.mul_div_cancel a0 ht
  have e' : h' * (q / h') = q := ENNReal.mul_div_cancel a0' ht'
  refine ⟨e, e', ?_⟩
  rw [ENNReal.mul_sub fun _ _ => ht, ENNReal.mul_sub fun _ _ => ht', e, e', mul_one, mul_one, tsub_add_tsub_cancel hh.le hqh]

/-- One step of the released-indicator experiment is a mixture of two laws: `ν = releasedStep r N` and the tagged law. -/
private lemma releasedStep_split_noise (hh : h < h') (h1 : h' ≤ 1) (N : Measure ℝ) :
    mix h (releasedStep (splitRate h h') N) (N.map (Prod.mk true)) = releasedStep h' N := by
  obtain ⟨e1, e2⟩ := split_weights hh h1
  ext S -
  rw [mix_apply, releasedStep, releasedStep, mix_apply, mix_apply, mul_add, ← mul_assoc, ← mul_assoc, e1, e2, add_assoc, ← add_mul,
    tsub_add_cancel_of_le hh.le]

private lemma releasedStep_split_target (hq0 : q ≠ 0) (hqh : q ≤ h) (hh : h < h') (h1 : h' ≤ 1) (σ : ℝ≥0) :
    mix h (releasedStep (splitRate h h') (gaussianReal 0 (σ ^ 2))) ((pairP (q / h) 1 σ).map (Prod.mk true))
      = releasedStep h' (pairP (q / h') 1 σ) := by
  obtain ⟨e1, e2⟩ := split_weights hh h1
  obtain ⟨c1, c2, c3⟩ := split_shift hq0 hqh hh h1
  ext S hS
  have hp : ∀ u : ℝ≥0∞, (pairP u 1 σ).map (Prod.mk true) S = (1 - u) * (gaussianReal 0 (σ ^ 2)).map (Prod.mk true) S
      + u * (gaussianReal 1 (σ ^ 2)).map (Prod.mk true) S := fun u => by
    rw [Measure.map_apply measurable_prodMk_left hS, Measure.map_apply measurable_prodMk_left hS,
      Measure.map_apply measurable_prodMk_left hS, pairP, mix_apply]
  rw [mix_apply, releasedStep, releasedStep, mix_apply, mix_apply, hp, hp]
  generalize (gaussianReal 0 (σ ^ 2)).map (Prod.mk true) S = b
  generalize (gaussianReal 1 (σ ^ 2)).map (Prod.mk true) S = c
  generalize Measure.dirac ((false, 0) : Bool × ℝ) S = a
  calc _ = ((1 - h) * (1 - splitRate h h')) * a + ((1 - h) * splitRate h h' + h * (1 - q / h)) * b + (h * (q / h)) * c := by ring
    _ = (1 - h') * a + (h' * (1 - q / h')) * b + (h' * (q / h')) * c := by rw [e2, e1, c3, c1, c2]
    _ = _ := by ring

private lemma releasedStep_bind (h r : ℝ≥0∞) (σ : ℝ≥0) (M : Measure ℝ) :
    (releasedStep h M).bind (splitKernel r σ) = mix h (releasedStep r (gaussianReal 0 (σ ^ 2))) (M.map (Prod.mk true)) := by
  ext S hS
  have hm : Measurable fun x => splitKernel r σ x S := (splitKernel r σ).measurable_coe hS
  rw [Measure.bind_apply hS (splitKernel r σ).aemeasurable, mix_apply, releasedStep, mix, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hm, lintegral_map hm measurable_prodMk_left,
    Measure.map_apply measurable_prodMk_left hS]
  have e : ∀ x : ℝ, splitKernel r σ (true, x) S = (Prod.mk true ⁻¹' S).indicator 1 x := fun x => by
    rw [splitKernel_apply, ite_eq_left rfl, Measure.dirac_apply' _ hS]; rfl
  simp only [e]
  rw [lintegral_indicator_one (measurable_prodMk_left hS)]
  simp [splitKernel_apply]

/-- **One step: the kernel maps the pair of the split `(h, q / h)` to the pair of the split `(h', q / h')`**, for both laws. -/
theorem releasedStep_bind_splitKernel (hq0 : q ≠ 0) (hqh : q ≤ h) (hh : h < h') (h1 : h' ≤ 1) (σ : ℝ≥0) :
    (releasedStep h (pairP (q / h) 1 σ)).bind (splitKernel (splitRate h h') σ) = releasedStep h' (pairP (q / h') 1 σ) ∧
      (releasedStep h (gaussianReal 0 (σ ^ 2))).bind (splitKernel (splitRate h h') σ) = releasedStep h' (gaussianReal 0 (σ ^ 2)) := by
  rw [releasedStep_bind, releasedStep_bind]
  exact ⟨releasedStep_split_target hq0 hqh hh h1 σ, releasedStep_split_noise hh h1 _⟩

private lemma rate_le_one (hqh : q ≤ h) : q / h ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])

/-- **`T` steps: post-processing.** For each real `ε` and in both directions, the `T`-fold product pair of the split `(h', q / h')` is
dominated by the `T`-fold product pair of the split `(h, q / h)`. -/
theorem dominates_split (hq0 : q ≠ 0) (hqh : q ≤ h) (hh : h ≤ h') (h1 : h' ≤ 1) (σ : ℝ≥0) (T : ℕ) :
    Dominates (Measure.pi fun _ : Fin T => releasedStep h (pairP (q / h) 1 σ))
        (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2)))
        (Measure.pi fun _ : Fin T => releasedStep h' (pairP (q / h') 1 σ))
        (Measure.pi fun _ : Fin T => releasedStep h' (gaussianReal 0 (σ ^ 2))) ∧
      Dominates (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2)))
        (Measure.pi fun _ : Fin T => releasedStep h (pairP (q / h) 1 σ))
        (Measure.pi fun _ : Fin T => releasedStep h' (gaussianReal 0 (σ ^ 2)))
        (Measure.pi fun _ : Fin T => releasedStep h' (pairP (q / h') 1 σ)) := by
  rcases hh.eq_or_lt with rfl | hh
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have := isMarkovKernel_splitKernel (splitRate_le_one (h := h) h1) σ
  have := SGD.isProbabilityMeasure_pairP (rate_le_one hqh) 1 σ
  have := isProb_releasedStep (hh.le.trans h1) (pairP (q / h) 1 σ)
  have := isProb_releasedStep (hh.le.trans h1) (gaussianReal 0 (σ ^ 2))
  -- the kernel acts in each coordinate
  let κ : Kernel (Fin T → Bool × ℝ) (Fin T → Bool × ℝ) :=
    ⟨fun v => Measure.pi fun t => splitKernel (splitRate h h') σ (v t), measurable_measure_pi fun _ => splitKernel (splitRate h h') σ⟩
  have : IsMarkovKernel κ := ⟨fun v => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩
  obtain ⟨e1, e2⟩ := releasedStep_bind_splitKernel hq0 hqh hh h1 σ
  have k1 := pi_bind_eq_bind_pi (fun _ : Fin T => releasedStep h (pairP (q / h) 1 σ)) fun _ => splitKernel (splitRate h h') σ
  have k2 := pi_bind_eq_bind_pi (fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2))) fun _ => splitKernel (splitRate h h') σ
  simp only [e1] at k1
  simp only [e2] at k2
  rw [k1, k2]
  exact ⟨fun ε => hockeyStick_le_iff.2 ((hockeyStick_le_iff.1 le_rfl).approx_bind κ),
    fun ε => hockeyStick_le_iff.2 ((hockeyStick_le_iff.1 le_rfl).approx_bind κ)⟩

end Kernel

/-! ### Strictness -/

section Strict

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A product of laws with densities with respect to one probability measure. -/
private lemma pi_withDensity {T : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν] {f : Fin T → Ω → ℝ≥0∞} (hf : ∀ t, Measurable (f t))
    [∀ t, IsProbabilityMeasure (ν.withDensity (f t))] :
    (Measure.pi fun t => ν.withDensity (f t)) = (Measure.pi fun _ => ν).withDensity fun x => ∏ t, f t (x t) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : ∀ x : Fin T → Ω, (univ.pi s).indicator (fun x => ∏ t, f t (x t)) x = ∏ t, (s t).indicator (f t) (x t) := fun x => by
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun t _ => (indicator_of_mem (hx t (mem_univ t)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨t, ht⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (indicator_of_notMem ht _)).symm
  simp only [e]
  rw [lintegral_pi_prod (fun _ => ν) fun t => (hf t).indicator (hs t)]
  exact Finset.prod_congr rfl fun t _ => by rw [lintegral_indicator (hs t), withDensity_apply _ (hs t)]

/-- **Two branches with opposite signs.** A public coin is hidden. On a set `B` that is not a null set for `μ`, one branch gives more
mass to the first law on each part of `B`, and a second branch gives less. Then the divergence of the two mixtures is strictly
smaller than the average of the divergences of the branches. -/
theorem hockeyStick_bind_lt_of_conflict {C : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    (π : Measure C) [IsProbabilityMeasure π] (K L : C → Measure Ω) [∀ c, IsProbabilityMeasure (K c)] [∀ c, IsProbabilityMeasure (L c)]
    {ε : ℝ} {c₁ c₂ : C} (hc₁ : π {c₁} ≠ 0) (hc₂ : π {c₂} ≠ 0) {μ : Measure Ω} {B : Set Ω} (hB : MeasurableSet B) (hB0 : μ B ≠ 0)
    (h₁ : ∀ D ⊆ B, MeasurableSet D → μ D ≠ 0 → ENNReal.ofReal (Real.exp ε) * L c₁ D < K c₁ D)
    (h₂ : ∀ D ⊆ B, MeasurableSet D → μ D ≠ 0 → K c₂ D < ENNReal.ofReal (Real.exp ε) * L c₂ D) :
    hockeyStick ε (π.bind K) (π.bind L) < ∫⁻ c, hockeyStick ε (K c) (L c) ∂π := by
  have hbp : ∀ (M : C → Measure Ω) [∀ s, IsProbabilityMeasure (M s)], IsProbabilityMeasure (π.bind M) := fun M _ => by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp
  have := hbp K
  have := hbp L
  obtain ⟨S, hS, hle, heq⟩ := exists_hockeyStick_eq ε (π.bind K) (π.bind L)
  rw [heq]
  set e := ENNReal.ofReal (Real.exp ε) with he
  have hpt : ∀ c, ∀ A, MeasurableSet A → K c A ≤ e * L c A + hockeyStick ε (K c) (L c) := fun c A hA =>
    apply_le_hockeyStick ε (K c) (L c) hA
  -- one of the two branches is strict at the optimal event
  obtain ⟨c, hc, hlt⟩ : ∃ c, π {c} ≠ 0 ∧ K c S < e * L c S + hockeyStick ε (K c) (L c) := by
    by_cases hz : μ (B \ S) = 0
    · have hD : μ (B ∩ S) ≠ 0 := fun h0 => hB0 (by
        rw [← inter_union_sdiff B S]; exact measure_union_null h0 hz)
      have h3 := h₂ (B ∩ S) inter_subset_left (hB.inter hS) hD
      refine ⟨c₂, hc₂, ?_⟩
      have e1 : ∀ M : Measure Ω, M S = M (B ∩ S) + M (S \ B) := fun M => by
        rw [inter_comm, measure_inter_add_sdiff S hB]
      rw [e1 (K c₂), e1 (L c₂), mul_add, add_assoc]
      exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) h3 (hpt c₂ _ (hS.diff hB))
    · have h3 := h₁ (B \ S) sdiff_subset (hB.diff hS) hz
      refine ⟨c₁, hc₁, ?_⟩
      have h4 := hpt c₁ (S ∪ B \ S) (hS.union (hB.diff hS))
      have hd : Disjoint S (B \ S) := disjoint_sdiff_right
      rw [measure_union hd (hB.diff hS), measure_union hd (hB.diff hS), mul_add] at h4
      by_contra hcon
      rw [not_lt] at hcon
      refine absurd h4 (not_le.2 ?_)
      calc _ = (e * L c₁ S + hockeyStick ε (K c₁) (L c₁)) + e * L c₁ (B \ S) := by ring
        _ < _ := ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (measure_ne_top _ _) hcon) hcon h3
  refine ENNReal.sub_lt_of_lt_add hle ?_
  rw [Measure.bind_apply hS Measurable.of_discrete.aemeasurable, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
    ← lintegral_const_mul _ .of_discrete, ← lintegral_add_left .of_discrete]
  refine lintegral_strict_mono_of_ae_le_of_frequently_ae_lt Measurable.of_discrete.aemeasurable ?_
    (ae_of_all _ fun c => (hpt c S hS).trans_eq (add_comm _ _)) ?_
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono fun c => prob_le_one
      _ = 1 := by simp
  · rw [frequently_ae_iff]
    refine fun h => hc (measure_mono_null (fun c' hc' => ?_) h)
    rw [mem_singleton_iff.1 hc', mem_ofPred_eq, add_comm]
    exact hlt.ne


/-! #### The branches: a schedule for the original coins -/

/-- Independent coordinates: the law `A` at the participations of `s`, and the law `ν` at the other steps. -/
private noncomputable def branchPi {T : ℕ} (A ν : Measure Ω) (s : Fin T → Bool) : Measure (Fin T → Ω) :=
  Measure.pi fun t => if s t = true then A else ν

private lemma isProb_ite (A ν : Measure Ω) [IsProbabilityMeasure A] [IsProbabilityMeasure ν] (b : Bool) :
    IsProbabilityMeasure (if b = true then A else ν) := by split_ifs <;> infer_instance

private lemma isProb_branchPi {T : ℕ} (A ν : Measure Ω) [IsProbabilityMeasure A] [IsProbabilityMeasure ν] (s : Fin T → Bool) :
    IsProbabilityMeasure (branchPi A ν s) := by
  have := fun t => isProb_ite A ν (s t)
  unfold branchPi; infer_instance

/-- The product of `T` equal mixtures is the mixture of the branches. -/
private lemma pi_mix_eq_bind {h : ℝ≥0∞} (hh : h ≤ 1) (T : ℕ) (A ν : Measure Ω) [IsProbabilityMeasure A] [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin T => mix h ν A) = (bernoulliMask (Fin T) h).bind (branchPi A ν) := by
  let κ : Kernel Bool Ω := ⟨fun b => if b = true then A else ν, .of_discrete⟩
  have : IsMarkovKernel κ := ⟨fun b => isProb_ite A ν b⟩
  have : IsProbabilityMeasure (mix h (Measure.dirac false) (Measure.dirac true)) := mix_isProbabilityMeasure h hh _ _
  have e : mix h ν A = (mix h (Measure.dirac false) (Measure.dirac true)).bind κ := by
    ext S hS
    rw [Measure.bind_apply hS κ.aemeasurable, mix, mix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp [κ]
  rw [e, pi_bind_eq_bind_pi (fun _ : Fin T => mix h (Measure.dirac false) (Measure.dirac true)) fun _ => κ]
  rfl

/-- The density of a branch with respect to `ν^T`. -/
private lemma branchPi_eq_withDensity {T : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν] {a : Ω → ℝ≥0∞} (ha : Measurable a)
    [IsProbabilityMeasure (ν.withDensity a)] (s : Fin T → Bool) :
    branchPi (ν.withDensity a) ν s = (Measure.pi fun _ : Fin T => ν).withDensity fun x => ∏ t, if s t = true then a (x t) else 1 := by
  have e : ∀ t, ν.withDensity (if s t = true then a else fun _ => 1) = if s t = true then ν.withDensity a else ν := fun t => by
    split_ifs
    · rfl
    · exact withDensity_one
  have hp : ∀ t, IsProbabilityMeasure (ν.withDensity (if s t = true then a else fun _ => 1)) := fun t => by
    rw [e]; exact isProb_ite _ _ _
  have h := pi_withDensity ν (f := fun t => if s t = true then a else fun _ => 1)
    fun t => by split_ifs <;> [exact ha; exact measurable_const]
  simp only [e] at h
  rw [branchPi, h]
  congr 1
  funext x
  exact Finset.prod_congr rfl fun t _ => by split_ifs <;> rfl

/-- The mass of an event in the branch with one participation, at the step `i`. -/
private lemma branchPi_single {T : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν] {a : Ω → ℝ≥0∞} (ha : Measurable a)
    [IsProbabilityMeasure (ν.withDensity a)] (i : Fin T) {D : Set (Fin T → Ω)} (hD : MeasurableSet D) :
    branchPi (ν.withDensity a) ν (fun t => decide (t = i)) D = ∫⁻ x in D, a (x i) ∂(Measure.pi fun _ : Fin T => ν) := by
  rw [branchPi_eq_withDensity ν ha, withDensity_apply _ hD]
  refine lintegral_congr fun x => ?_
  simp [Finset.prod_ite_eq']

/-! #### The scalar pair -/

/-- The likelihood ratio of the target pair against the noise. -/
private noncomputable def pairRatio (u : ℝ≥0∞) (σ : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  (1 - u) + u * ENNReal.ofReal (Real.exp (1 * x / (σ ^ 2 : ℝ≥0) - 1 ^ 2 / (2 * (σ ^ 2 : ℝ≥0))))

private lemma measurable_pairRatio (u : ℝ≥0∞) (σ : ℝ≥0) : Measurable (pairRatio u σ) := by unfold pairRatio; fun_prop

private lemma pairP_eq_withDensity (u : ℝ≥0∞) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    pairP u 1 σ = (gaussianReal 0 (σ ^ 2)).withDensity (pairRatio u σ) := by
  ext S hS
  rw [pairP, mix_apply, gaussianReal_density (pow_ne_zero 2 hσ) 1, withDensity_apply _ hS, withDensity_apply _ hS]
  unfold pairRatio
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop)]
  simp

private lemma pairRatio_lt {u : ℝ≥0∞} (hu0 : u ≠ 0) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {x : ℝ} :
    (1 / 2 < x → 1 < pairRatio u σ x) ∧ (x < 1 / 2 → pairRatio u σ x < 1) := by
  have hv : (0 : ℝ) < (σ ^ 2 : ℝ≥0) := by positivity
  have hut : u ≠ ∞ := (hu.trans_lt ENNReal.one_lt_top).ne
  have e : (1 * x / (σ ^ 2 : ℝ≥0) - 1 ^ 2 / (2 * (σ ^ 2 : ℝ≥0)) : ℝ) = (x - 1 / 2) / (σ ^ 2 : ℝ≥0) := by field_simp
  have h1 : (1 - u) + u * 1 = 1 := by rw [mul_one, tsub_add_cancel_of_le hu]
  unfold pairRatio
  rw [e]
  constructor <;> intro hx
  · conv_lhs => rw [← h1]
    refine ENNReal.add_lt_add_left (ENNReal.sub_ne_top ENNReal.one_ne_top) (ENNReal.mul_lt_mul_right hu0 hut ?_)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (Real.one_lt_exp_iff.2 (div_pos (by linarith) hv))
  · conv_rhs => rw [← h1]
    refine ENNReal.add_lt_add_left (ENNReal.sub_ne_top ENNReal.one_ne_top) (ENNReal.mul_lt_mul_right hu0 hut ?_)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by linarith) hv)).trans_eq
      Real.exp_zero)

/-- The density of a tagged law with respect to `ν = releasedStep r N`. -/
private noncomputable def tagDensity (r : ℝ≥0∞) (ρ : ℝ → ℝ≥0∞) (x : Bool × ℝ) : ℝ≥0∞ := if x.1 = true then r⁻¹ * ρ x.2 else 0

private lemma measurable_tagDensity (r : ℝ≥0∞) {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) : Measurable (tagDensity r ρ) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true)) (by fun_prop) measurable_const

private lemma tag_eq_withDensity {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≤ 1) (N : Measure ℝ) {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) :
    (N.withDensity ρ).map (Prod.mk true) = (releasedStep r N).withDensity (tagDensity r ρ) := by
  have hrt : r ≠ ∞ := (hr.trans_lt ENNReal.one_lt_top).ne
  have hm := measurable_tagDensity r hρ
  ext S hS
  have hS' : MeasurableSet (Prod.mk true ⁻¹' S : Set ℝ) := measurable_prodMk_left hS
  rw [Measure.map_apply measurable_prodMk_left hS, withDensity_apply _ hS', withDensity_apply _ hS, ← lintegral_indicator hS,
    releasedStep, mix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (hm.indicator hS), lintegral_map (hm.indicator hS) measurable_prodMk_left, ← lintegral_indicator hS']
  have e0 : S.indicator (tagDensity r ρ) (false, 0) = 0 := by simp [indicator, tagDensity]
  have e1 : ∀ x : ℝ, S.indicator (tagDensity r ρ) (true, x) = r⁻¹ * (Prod.mk true ⁻¹' S).indicator ρ x := fun x => by
    by_cases hx : (true, x) ∈ S <;> simp [indicator, tagDensity, hx]
  simp only [e0, e1]
  rw [lintegral_const_mul _ (hρ.indicator hS'), smul_zero, zero_add, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hr0 hrt, one_mul]


private lemma tag_noise_eq {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≤ 1) (N : Measure ℝ) :
    N.map (Prod.mk true) = (releasedStep r N).withDensity (tagDensity r fun _ => 1) := by
  rw [← tag_eq_withDensity hr0 hr N measurable_const]
  congr 1
  exact (withDensity_one (μ := N)).symm

variable {h h' q : ℝ≥0∞}

/-- For a fixed schedule, the common factors `ν` can be removed. -/
private lemma hockeyStick_branchPi {T : ℕ} (s : Fin T → Bool) (M N : Measure ℝ) (ν : Measure (Bool × ℝ)) [IsProbabilityMeasure M]
    [IsProbabilityMeasure N] [IsProbabilityMeasure ν] (ε : ℝ) :
    hockeyStick ε (branchPi (M.map (Prod.mk true)) ν s) (branchPi (N.map (Prod.mk true)) ν s)
      = hockeyStick ε (Measure.pi fun _ : Fin (participations s) => M) (Measure.pi fun _ : Fin (participations s) => N) := by
  have := isProb_tag M
  have := isProb_tag N
  rw [← hockeyStick_taggedPi, taggedPi, taggedPi, hockeyStick_pi_schedule, branchPi, branchPi, hockeyStick_pi_schedule]

private lemma mask_ne_zero (h0 : h ≠ 0) (hh : h < 1) {T : ℕ} (s : Fin T → Bool) : bernoulliMask (Fin T) h {s} ≠ 0 := by
  rw [bernoulliMask_singleton hh.le]
  exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (tsub_pos_of_lt hh).ne')

/-- The conflict set at `ε = 0`: step `i` has a real output above `1/2`, and step `j` has a real output below `1/2`. -/
private lemma conflictSet_ne_zero {T : ℕ} {i j : Fin T} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin T => releasedStep r (gaussianReal 0 (σ ^ 2)))
      {x | ((x i).1 = true ∧ 1 / 2 < (x i).2) ∧ ((x j).1 = true ∧ (x j).2 < 1 / 2)} ≠ 0 := by
  have := isProb_releasedStep hr (gaussianReal 0 (σ ^ 2))
  have hv : (σ ^ 2 : ℝ≥0) ≠ 0 := pow_ne_zero 2 hσ
  have key : ∀ A : Set ℝ, MeasurableSet A → volume A ≠ 0 →
      releasedStep r (gaussianReal 0 (σ ^ 2)) {x | x.1 = true ∧ x.2 ∈ A} ≠ 0 := fun A hA hA0 => by
    have hm : MeasurableSet {x : Bool × ℝ | x.1 = true ∧ x.2 ∈ A} :=
      (measurable_fst (measurableSet_singleton true)).inter (measurable_snd hA)
    rw [releasedStep, mix_apply, Measure.map_apply measurable_prodMk_left hm]
    have e : Prod.mk true ⁻¹' {x : Bool × ℝ | x.1 = true ∧ x.2 ∈ A} = A := by ext y; simp
    rw [e]
    have h0 : gaussianReal 0 (σ ^ 2) A ≠ 0 := fun h => hA0 (gaussianReal_absolutelyContinuous' 0 hv h)
    exact fun h => mul_ne_zero hr0 h0 (add_eq_zero.1 h).2
  let U : Fin T → Set (Bool × ℝ) := fun t =>
    if t = i then {x | x.1 = true ∧ x.2 ∈ Ioi (1 / 2 : ℝ)} else if t = j then {x | x.1 = true ∧ x.2 ∈ Iio (1 / 2 : ℝ)} else univ
  have hsub : univ.pi U ⊆ {x | ((x i).1 = true ∧ 1 / 2 < (x i).2) ∧ ((x j).1 = true ∧ (x j).2 < 1 / 2)} := fun x hx => by
    have h1 := hx i (mem_univ i)
    have h2 := hx j (mem_univ j)
    simp only [U, ite_true, hij.symm, ite_false] at h1 h2
    exact ⟨h1, h2⟩
  refine fun h => ?_
  have h3 := measure_mono_null hsub h
  rw [Measure.pi_pi, Finset.prod_eq_zero_iff] at h3
  obtain ⟨t, -, ht⟩ := h3
  simp only [U] at ht
  split_ifs at ht
  · exact key _ measurableSet_Ioi (by simp) ht
  · exact key _ measurableSet_Iio (by simp) ht
  · simp at ht

/-- **Strict comparison of the product pairs, remove direction.** For `T ≥ 1` and `ε > 0`, and also for `T ≥ 2` and `ε = 0`, the split
with the larger hospital rate `h'` has the strictly smaller divergence. -/
theorem hockeyStick_split_lt (hq0 : q ≠ 0) (hqh : q ≤ h) (hh : h < h') (h1 : h' ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℕ} {ε : ℝ}
    (hε : 0 < ε ∧ 1 ≤ T ∨ ε = 0 ∧ 2 ≤ T) :
    hockeyStick ε (Measure.pi fun _ : Fin T => releasedStep h' (pairP (q / h') 1 σ))
        (Measure.pi fun _ : Fin T => releasedStep h' (gaussianReal 0 (σ ^ 2)))
      < hockeyStick ε (Measure.pi fun _ : Fin T => releasedStep h (pairP (q / h) 1 σ))
        (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2))) := by
  have hlt : h < 1 := hh.trans_le h1
  have h0 : h ≠ 0 := ((pos_iff_ne_zero.2 hq0).trans_le hqh).ne'
  have hu : q / h ≤ 1 := rate_le_one hqh
  have hu0 : q / h ≠ 0 := ENNReal.div_ne_zero.2 ⟨hq0, hlt.ne_top⟩
  have hr : splitRate h h' ≤ 1 := splitRate_le_one h1
  have hr0 := splitRate_ne_zero hh
  have : Fact (h ≤ 1) := ⟨hlt.le⟩
  have hP := SGD.isProbabilityMeasure_pairP hu 1 σ
  set r := splitRate h h' with hrdef
  set N := gaussianReal 0 (σ ^ 2) with hN
  set M := pairP (q / h) 1 σ with hM
  have hν := isProb_releasedStep hr N
  set ν := releasedStep r N with hνdef
  have pM := isProb_tag M
  have pN := isProb_tag N
  have bM := fun s : Fin T → Bool => isProb_branchPi (M.map (Prod.mk true)) ν s
  have bN := fun s : Fin T → Bool => isProb_branchPi (N.map (Prod.mk true)) ν s
  have dN : N.map (Prod.mk true) = ν.withDensity (tagDensity r fun _ => 1) := tag_noise_eq hr0 hr N
  have dM : M.map (Prod.mk true) = ν.withDensity (tagDensity r (pairRatio (q / h) σ)) := by
    rw [hM, pairP_eq_withDensity _ hσ, tag_eq_withDensity hr0 hr N (measurable_pairRatio _ _)]
  -- both sides as averages over the schedules of the original coins
  rw [← releasedStep_split_target hq0 hqh hh h1 σ, ← releasedStep_split_noise hh h1 N, pi_mix_eq_bind hlt.le, pi_mix_eq_bind hlt.le,
    pi_releasedStep hlt.le, pi_releasedStep hlt.le, hockeyStick_bind_taggedPi]
  have hH := fun s : Fin T → Bool => hockeyStick_branchPi s M N ν ε
  rcases hε with ⟨hε, hT⟩ | ⟨rfl, hT⟩
  · -- the empty schedule gives equal laws, and all laws are absolutely continuous with respect to this branch
    have hnone : ∀ A : Measure (Bool × ℝ), branchPi (T := T) A ν (fun _ => false) = Measure.pi fun _ => ν := fun A => by simp [branchPi]
    refine hockeyStick_bind_lt _ _ _ (c₀ := fun _ => false) (mask_ne_zero h0 hlt _) (by rw [hnone, hnone]) (fun s => ?_) hε
      (fun s => (hH s).le) ?_
    · rw [hnone, dM]
      rw [dM] at pM
      rw [branchPi_eq_withDensity ν (measurable_tagDensity r (measurable_pairRatio _ _))]
      exact withDensity_absolutelyContinuous _ _
    · refine pos_iff_ne_zero.2 fun hz => ?_
      rw [lintegral_eq_zero_iff .of_discrete] at hz
      refine mask_ne_zero h0 hlt (fun _ : Fin T => true) (measure_mono_null (fun s hs => ?_) hz)
      rw [mem_singleton_iff.1 hs]
      exact (sgdCurve_pos hu hu0 hσ (n := participations fun _ : Fin T => true) (by simp [participations]; omega) hε.le).ne'
  · -- two schedules with one participation, at different steps, have opposite signs on the conflict set
    let i : Fin T := ⟨0, by omega⟩
    let j : Fin T := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    simp only [← hH]
    have hB : MeasurableSet {x : Fin T → Bool × ℝ | ((x i).1 = true ∧ 1 / 2 < (x i).2) ∧ ((x j).1 = true ∧ (x j).2 < 1 / 2)} := by
      have m2 : ∀ k : Fin T, Measurable fun x : Fin T → Bool × ℝ => (x k).2 := fun k => by fun_prop
      refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_)
      · exact (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton true)
      · exact measurableSet_lt measurable_const (m2 i)
      · exact (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton true)
      · exact measurableSet_lt (m2 j) measurable_const
    have mM := measurable_tagDensity r (measurable_pairRatio (q / h) σ)
    have mN : Measurable (tagDensity r fun _ => 1) := measurable_tagDensity r measurable_const
    have hri : r⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (hr.trans_lt ENNReal.one_lt_top).ne
    have hri' : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hr0
    refine hockeyStick_bind_lt_of_conflict _ _ _ (c₁ := fun t => decide (t = i)) (c₂ := fun t => decide (t = j)) (mask_ne_zero h0 hlt _)
      (mask_ne_zero h0 hlt _) hB (conflictSet_ne_zero hr0 hr hσ hij) (fun D hD hDm hD0 => ?_) (fun D hD hDm hD0 => ?_)
    all_goals
      have fM := measure_ne_top (branchPi (M.map (Prod.mk true)) ν fun t => decide (t = j)) D
      have fN := measure_ne_top (branchPi (N.map (Prod.mk true)) ν fun t => decide (t = i)) D
      rw [dM] at pM fM ⊢
      rw [dN] at pN fN ⊢
      rw [branchPi_single ν mM _ hDm] at fM ⊢
      rw [branchPi_single ν mN _ hDm] at fN ⊢
      rw [Real.exp_zero, ENNReal.ofReal_one, one_mul]
    · refine setLIntegral_strict_mono hDm hD0 (mM.comp (measurable_pi_apply i)) fN (ae_of_all _ fun x hx => ?_)
      obtain ⟨⟨a1, a2⟩, -⟩ := hD hx
      simp only [tagDensity, a1, ite_true]
      exact ENNReal.mul_lt_mul_right hri hri' ((pairRatio_lt hu0 hu hσ).1 a2)
    · refine setLIntegral_strict_mono hDm hD0 (mN.comp (measurable_pi_apply j)) fM (ae_of_all _ fun x hx => ?_)
      obtain ⟨-, a1, a2⟩ := hD hx
      simp only [tagDensity, a1, ite_true]
      exact ENNReal.mul_lt_mul_right hri hri' ((pairRatio_lt hu0 hu hσ).2 a2)

end Strict

/-! ### The exact values for one patient -/

section Patient

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {h h' q : ℝ≥0∞} {σ : ℝ≥0} {ε : ℝ}

/-- The least upper bounds for one patient with fresh participation coins are the divergences of the product pairs. -/
private lemma sSup_values {u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) (hσ : σ ≠ 0) (T : ℕ) (hε : 0 ≤ ε) :
    sSup (removeValues E (bernoulliMask (Fin T) h) u σ ε) = hockeyStick ε (Measure.pi fun _ : Fin T => releasedStep h (pairP u 1 σ))
        (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2))) ∧
      sSup (addValues E (bernoulliMask (Fin T) h) u σ ε) = hockeyStick ε
        (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2)))
        (Measure.pi fun _ : Fin T => releasedStep h (pairP u 1 σ)) ∧
      sSup (removeValues E (bernoulliMask (Fin T) h) u σ ε ∪ addValues E (bernoulliMask (Fin T) h) u σ ε)
        = sSup (removeValues E (bernoulliMask (Fin T) h) u σ ε) := by
  have : Fact (h ≤ 1) := ⟨hh⟩
  have e1 := (isLUB_removeValues (E := E) (bernoulliMask (Fin T) h) hu hσ hε).sSup_eq
  have e2 := (isLUB_addValues (E := E) (bernoulliMask (Fin T) h) hu hσ hε).sSup_eq
  have e3 := (isLUB_patientValues (E := E) (bernoulliMask (Fin T) h) hu hσ hε).sSup_eq
  refine ⟨?_, ?_, e3.trans e1.symm⟩
  · rw [e1, hockeyStick_pi_releasedStep_remove hh hu, ← lintegral_bernoulliMask_participations hh]
  · rw [e2, hockeyStick_pi_releasedStep_add hh hu, ← lintegral_bernoulliMask_participations hh]

/-- **Patient theorem.** The total rate `q` is fixed, `0 < q ≤ h ≤ h' ≤ 1`, and the participation coins are fresh. For each number of
steps `T` and each `ε ≥ 0`, the exact worst case (the least upper bound over all hospital sizes, all adaptive gradients of norm at most
`1` and all targets) of the split `(h', q / h')` is at most the one of the split `(h, q / h)`: for removal, for addition, and for both
directions together. -/
theorem patient_split_le (hq0 : q ≠ 0) (hqh : q ≤ h) (hh : h ≤ h') (h1 : h' ≤ 1) (hσ : σ ≠ 0) (T : ℕ) (hε : 0 ≤ ε) :
    sSup (removeValues E (bernoulliMask (Fin T) h') (q / h') σ ε) ≤ sSup (removeValues E (bernoulliMask (Fin T) h) (q / h) σ ε) ∧
      sSup (addValues E (bernoulliMask (Fin T) h') (q / h') σ ε) ≤ sSup (addValues E (bernoulliMask (Fin T) h) (q / h) σ ε) ∧
      sSup (removeValues E (bernoulliMask (Fin T) h') (q / h') σ ε ∪ addValues E (bernoulliMask (Fin T) h') (q / h') σ ε)
        ≤ sSup (removeValues E (bernoulliMask (Fin T) h) (q / h) σ ε ∪ addValues E (bernoulliMask (Fin T) h) (q / h) σ ε) := by
  obtain ⟨a1, a2, a3⟩ := sSup_values E (hh.trans h1) (rate_le_one hqh) hσ T hε
  obtain ⟨b1, b2, b3⟩ := sSup_values E h1 (rate_le_one (hqh.trans hh)) hσ T hε
  obtain ⟨d1, d2⟩ := dominates_split hq0 hqh hh h1 σ T
  rw [a3, b3, a1, a2, b1, b2]
  exact ⟨d1 ε, d2 ε, d1 ε⟩

/-- **Strict patient theorem, remove direction.** For `0 < q ≤ h < h' ≤ 1` the remove value and the two-sided value are strictly
smaller for `h'`, if `ε > 0` and `T ≥ 1`, and also if `ε = 0` and `T ≥ 2`. -/
theorem patient_split_lt (hq0 : q ≠ 0) (hqh : q ≤ h) (hh : h < h') (h1 : h' ≤ 1) (hσ : σ ≠ 0) {T : ℕ}
    (hε : 0 < ε ∧ 1 ≤ T ∨ ε = 0 ∧ 2 ≤ T) :
    sSup (removeValues E (bernoulliMask (Fin T) h') (q / h') σ ε) < sSup (removeValues E (bernoulliMask (Fin T) h) (q / h) σ ε) ∧
      sSup (removeValues E (bernoulliMask (Fin T) h') (q / h') σ ε ∪ addValues E (bernoulliMask (Fin T) h') (q / h') σ ε)
        < sSup (removeValues E (bernoulliMask (Fin T) h) (q / h) σ ε ∪ addValues E (bernoulliMask (Fin T) h) (q / h) σ ε) := by
  have hε0 : 0 ≤ ε := by rcases hε with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  obtain ⟨a1, a2, a3⟩ := sSup_values E (hh.le.trans h1) (rate_le_one hqh) hσ T hε0
  obtain ⟨b1, b2, b3⟩ := sSup_values E h1 (rate_le_one (hqh.trans hh.le)) hσ T hε0
  rw [a3, b3, a1, b1]
  exact ⟨hockeyStick_split_lt hq0 hqh hh h1 hσ hε, hockeyStick_split_lt hq0 hqh hh h1 hσ hε⟩

/-- **One step at `ε = 0`: no difference between the splits.** The remove value is `q (2 Φ(1 / (2 σ)) - 1)` for each `h` with
`q ≤ h ≤ 1`. -/
theorem patient_split_one_step (hq0 : q ≠ 0) (hqh : q ≤ h) (h1 : h ≤ 1) (hσ : σ ≠ 0) :
    sSup (removeValues E (bernoulliMask (Fin 1) h) (q / h) σ 0) = q * ENNReal.ofReal (2 * Phi (1 / (2 * σ)) - 1) := by
  have hu := rate_le_one hqh
  have h0 : h ≠ 0 := ((pos_iff_ne_zero.2 hq0).trans_le hqh).ne'
  rw [(sSup_values E h1 hu hσ 1 le_rfl).1, hockeyStick_pi_releasedStep_remove h1 hu, Finset.sum_range_succ, Finset.sum_range_one,
    sgdCurve_zero_steps _ _ le_rfl, sgdCurve_one_step _ hu, flatPatientDelta_zero hu hσ]
  simp only [mul_zero, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one, Nat.sub_self, pow_zero, mul_one]
  rw [← mul_assoc, ENNReal.mul_div_cancel h0 (h1.trans_lt ENNReal.one_lt_top).ne]

end Patient

/-! ### The hospital: convex order and total variation -/

section Hospital

variable {K : ℕ} {q h h' : ℝ}

/-- The common outer coin: the split `(h, u)` is the split `(h / h', u)` behind a coin with the probability `h'`. -/
private lemma hospitalWeight_outer (h0' : h' ≠ 0) (u : ℝ) (j : Fin (K + 1)) :
    hospitalWeight K h u j = (if j = 0 then 1 - h' else 0) + h' * hospitalWeight K (h / h') u j := by
  unfold hospitalWeight
  split_ifs <;> field_simp <;> ring

private lemma sum_outer (h' : ℝ) (w g : Fin (K + 1) → ℝ) :
    ∑ j, ((if j = 0 then 1 - h' else 0) + h' * w j) * g j = (1 - h') * g 0 + h' * ∑ j, w j * g j := by
  have e : ∀ j, ((if j = 0 then 1 - h' else 0) + h' * w j) * g j = (if j = 0 then (1 - h') * g 0 else 0) + h' * (w j * g j) :=
    fun j => by
      split_ifs with hj
      · subst hj; ring
      · ring
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private lemma split_real (hq0 : 0 < q) (hqh : q ≤ h) (hh : h < h') :
    0 < h ∧ 0 < h' ∧ 0 < h / h' ∧ h / h' < 1 ∧ 0 < q / h ∧ q / h ≤ 1 ∧ h / h' * (q / h) = q / h' ∧ 0 < q / h' ∧ q / h' ≤ 1 := by
  have h0 : 0 < h := hq0.trans_le hqh
  have h0' : 0 < h' := h0.trans hh
  refine ⟨h0, h0', by positivity, (div_lt_one h0').2 hh, by positivity, (div_le_one h0).2 hqh, by field_simp, by positivity,
    (div_le_one h0').2 (hqh.trans hh.le)⟩

/-- **The number of sampled records decreases in the convex order when the hospital rate grows** (fixed total rate `q`). -/
theorem hospital_split_convexLE (hK : 2 ≤ K) (hq0 : 0 < q) (hqh : q ≤ h) (hh : h < h') {d : ℝ} (hd : 0 < d) :
    ConvexLE (hospitalWeight K h' (q / h')) (fun j : Fin (K + 1) => d * (j : ℕ)) (hospitalWeight K h (q / h))
      (fun j : Fin (K + 1) => d * (j : ℕ)) := by
  obtain ⟨h0, h0', r0, r1, u0, u1, e, -⟩ := split_real hq0 hqh hh
  have hc := hospital_convexLE hK r0 r1 u0 u1 hd
  rw [e] at hc
  intro f hf
  have h2 := hc f hf
  have e2 : ∑ j, hospitalWeight K h (q / h) j * f (d * (j : ℕ)) = (1 - h') * f (d * ((0 : Fin (K + 1)) : ℕ))
      + h' * ∑ j, hospitalWeight K (h / h') (q / h) j * f (d * (j : ℕ)) := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (sum_outer h' (hospitalWeight K (h / h') (q / h)) fun j => f (d * (j : ℕ)))
    rw [← hospitalWeight_outer h0'.ne']
  have e3 : ∑ j, hospitalWeight K h' (q / h') j * f (d * (j : ℕ)) = (1 - h') * f (d * ((0 : Fin (K + 1)) : ℕ))
      + h' * ∑ j, binomWeight K (q / h') j * f (d * (j : ℕ)) :=
    sum_outer h' (binomWeight K (q / h')) fun j => f (d * (j : ℕ))
  rw [e2, e3]
  have := mul_le_mul_of_nonneg_left h2 h0'.le
  linarith

/-- **One step, total variation: the opposite order.** For `K ≥ 2` records and a fixed total rate `q`, the total variation distance of
one step (`mixTV`) is strictly larger for the larger hospital rate. -/
theorem hospital_split_mixTV_lt (hK : 2 ≤ K) (hq0 : 0 < q) (hqh : q ≤ h) (hh : h < h') {σ : ℝ} (hσ : 0 < σ) :
    mixTV (hospitalWeight K h (q / h)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) <
      mixTV (hospitalWeight K h' (q / h')) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) := by
  obtain ⟨h0, h0', r0, r1, u0, u1, e, -⟩ := split_real hq0 hqh hh
  have h2 := hospital_tv_lt hK r0 r1 u0 u1 hσ
  rw [e, mixTV_hospitalWeight r0.le _ (by simp)] at h2
  rw [mixTV_hospitalWeight h0.le _ (by simp), mixTV_hospitalWeight h0'.le _ (by simp)]
  have h3 := mul_lt_mul_of_pos_left h2 h0'
  rwa [← mul_assoc, mul_div_cancel₀ _ h0'.ne'] at h3

/-- **One step, total variation, for the output laws**: `TV(P_h, Q) < TV(P_h', Q)`. Here `P_h = hospitalOutput (hospitalWeight K h (q / h)) σ`
is the law of the noisy sum, `Q = N(0, σ²)`, and `hospitalTV w σ 1` is the hockey-stick divergence at `ε = 0` for one step
(`hospitalTV_one`). -/
theorem hospital_split_tv_lt (hK : 2 ≤ K) (hq0 : 0 < q) (hqh : q ≤ h) (hh : h < h') (h1 : h' ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    hockeyStick 0 (hospitalOutput (hospitalWeight K h (q / h)) σ) (gaussianReal 0 (σ ^ 2)) <
        hockeyStick 0 (hospitalOutput (hospitalWeight K h' (q / h')) σ) (gaussianReal 0 (σ ^ 2)) ∧
      hospitalTV (hospitalWeight K h (q / h)) σ 1 < hospitalTV (hospitalWeight K h' (q / h')) σ 1 := by
  obtain ⟨h0, h0', r0, r1, u0, u1, e, u0', u1'⟩ := split_real hq0 hqh hh
  have hw := hospitalWeight_nonneg (K := K) h0.le (hh.le.trans h1) u0.le u1
  have hw' := hospitalWeight_nonneg (K := K) h0'.le h1 u0'.le u1'
  have key : hockeyStick 0 (hospitalOutput (hospitalWeight K h (q / h)) σ) (gaussianReal 0 (σ ^ 2)) <
      hockeyStick 0 (hospitalOutput (hospitalWeight K h' (q / h')) σ) (gaussianReal 0 (σ ^ 2)) := by
    have h2 := hospital_split_mixTV_lt hK hq0 hqh hh (σ := σ) (by positivity)
    rw [tlh_mixTV_eq_call hw (sum_hospitalWeight K _ _), tlh_mixTV_eq_call hw' (sum_hospitalWeight K _ _)] at h2
    rw [(hockeyStick_hospitalOutput _ hσ 0).1, (hockeyStick_hospitalOutput _ hσ 0).1, hockeyStick_mixGauss_eq_hospitalCall hw,
      hockeyStick_mixGauss_eq_hospitalCall hw', Real.exp_zero]
    exact tlh_ofReal_lt (tlh_call_nonneg _ _) h2
  refine ⟨key, ?_⟩
  rwa [hospitalTV_one hw (sum_hospitalWeight K _ _), hospitalTV_one hw' (sum_hospitalWeight K _ _)]

/-- **One step, moments and entropy, remove direction.** For each real `α > 1` the moment of the order `α` of the likelihood ratio, and
also the Kullback–Leibler divergence `mixEntropy`, are strictly smaller for the larger hospital rate. -/
theorem hospital_split_moment_lt (hK : 2 ≤ K) (hq0 : 0 < q) (hqh : q ≤ h) (hh : h < h') (h1 : h' ≤ 1) {σ : ℝ} (hσ : 0 < σ) :
    (∀ α : ℝ, 1 < α → mixMoment (hospitalWeight K h' (q / h')) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) α <
        mixMoment (hospitalWeight K h (q / h)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) α) ∧
      mixEntropy (hospitalWeight K h' (q / h')) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) <
        mixEntropy (hospitalWeight K h (q / h)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) := by
  obtain ⟨h0, h0', r0, r1, u0, u1, e, u0', u1'⟩ := split_real hq0 hqh hh
  have hw := hospitalWeight_nonneg (K := K) h0.le (hh.le.trans h1) u0.le u1
  have hw' := hospitalWeight_nonneg (K := K) h0'.le h1 u0'.le u1'
  have hc := hospital_split_convexLE hK hq0 hqh hh (one_div_pos.2 hσ)
  have e : ∀ j : Fin (K + 1), 1 / σ * ((j : ℕ) : ℝ) = ((j : ℕ) : ℝ) / σ := fun j => by ring
  simp only [e] at hc
  -- the two likelihood ratios are different, because the total variation distances are different
  obtain ⟨z, hz⟩ : ∃ z, mixRatio (hospitalWeight K h' (q / h')) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) z
      ≠ mixRatio (hospitalWeight K h (q / h)) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) z := by
    by_contra hcon
    push Not at hcon
    have := hospital_split_mixTV_lt hK hq0 hqh hh hσ
    simp only [mixTV, hcon] at this
    exact lt_irrefl _ this
  exact ⟨fun α hα => mixMoment_lt_of_convexLE hw' (sum_hospitalWeight K _ _) hw (sum_hospitalWeight K _ _) hc hz hα,
    mixEntropy_lt_of_convexLE hw' (sum_hospitalWeight K _ _) hw (sum_hospitalWeight K _ _) hc hz⟩

end Hospital

/-! ### The Rényi divergence of the product laws -/

section Renyi

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Rényi divergence of the order `α` of `P` from `Q` as a real number: `log (∫ (dP/dQ)^α dQ) / (α - 1)`. For
probability measures `P ≪ Q`, `α > 1` and a finite positive moment, this is the usual Rényi divergence, and
`renyiLE_iff_renyiDivergence_le` gives its equivalence with `RenyiLE`. The hospital pairs in this file satisfy these conditions (`hospital_moment_eq`, `hospital_reverse_moment_eq`). -/
noncomputable def renyiDivergence (α : ℝ) (P Q : Measure Ω) : ℝ := Real.log (∫⁻ x, P.rnDeriv Q x ^ α ∂Q).toReal / (α - 1)

/-- `renyiDivergence` is the least bound in the sense of `RenyiLE`, if `P ≪ Q` and the moment is finite and not zero. -/
theorem renyiLE_iff_renyiDivergence_le {α : ℝ} (hα : 1 < α) {P Q : Measure Ω} (hPQ : P ≪ Q) (h0 : ∫⁻ x, P.rnDeriv Q x ^ α ∂Q ≠ 0)
    (ht : ∫⁻ x, P.rnDeriv Q x ^ α ∂Q ≠ ∞) (ε : ℝ) : RenyiLE α ε P Q ↔ renyiDivergence α P Q ≤ ε := by
  rw [RenyiLE, and_iff_right hPQ, renyiDivergence, div_le_iff₀ (by linarith), Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 ht),
    ← ENNReal.le_ofReal_iff_toReal_le ht (Real.exp_pos _).le, mul_comm]

/-- The likelihood ratio of one step of the hospital at the output `x`. -/
private noncomputable def stepLR {K : ℕ} (w : Fin (K + 1) → ℝ) (σ : ℝ≥0) (x : ℝ) : ℝ :=
  mixRatio w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) (x / σ)

variable {K : ℕ} {w : Fin (K + 1) → ℝ} {σ : ℝ≥0}

private lemma measurable_stepLR (w : Fin (K + 1) → ℝ) (σ : ℝ≥0) : Measurable (stepLR w σ) :=
  (continuous_mixRatio w _).measurable.comp (measurable_id.div_const _)

private lemma stepLR_pos (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (x : ℝ) : 0 < stepLR w σ x := tlh_ratio_pos hw hw1 _ _

private lemma noise_eq_map (hσ : (σ : ℝ) ≠ 0) :
    gaussianReal 0 (σ ^ 2) = (gaussianReal 0 1).map (MeasurableEquiv.mulLeft₀ (σ : ℝ) hσ) := by
  have h0 := tlh_scale hσ 0
  rw [zero_div] at h0
  exact h0.symm

private lemma hospitalOutput_eq_withDensity (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) :
    hospitalOutput w σ = (gaussianReal 0 (σ ^ 2)).withDensity fun x => ENNReal.ofReal (stepLR w σ x) := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  ext S hS
  rw [tlh_output_eq_map w hσ', mixGauss_eq_withDensity hw, noise_eq_map hσ', Measure.map_apply (MeasurableEquiv.measurable _) hS,
    withDensity_apply _ (MeasurableEquiv.measurable _ hS), withDensity_apply _ hS,
    setLIntegral_map hS (measurable_stepLR w σ).ennreal_ofReal (MeasurableEquiv.measurable _)]
  refine lintegral_congr fun z => ?_
  rw [stepLR, MeasurableEquiv.coe_mulLeft₀, mul_div_cancel_left₀ _ hσ']

private lemma prodRun_eq_withDensity (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (T : ℕ) :
    hospitalProdRun w σ T = (noiseRun σ T).withDensity fun x => ENNReal.ofReal (∏ t, stepLR w σ (x t)) := by
  have hp := isProbabilityMeasure_hospitalOutput hw hw1 σ
  have e := hospitalOutput_eq_withDensity hσ hw
  rw [hospitalProdRun, noiseRun, e]
  rw [e] at hp
  rw [pi_withDensity (T := T) (gaussianReal 0 (σ ^ 2)) (f := fun _ x => ENNReal.ofReal (stepLR w σ x))
    fun _ => (measurable_stepLR w σ).ennreal_ofReal]
  congr 1
  funext x
  exact (ENNReal.ofReal_prod_of_nonneg fun t _ => (stepLR_pos hw hw1 _).le).symm

/-- The moment of a real order `β` of the product likelihood ratio. -/
private lemma lintegral_prod_rpow (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (T : ℕ) {β : ℝ}
    (hi : Integrable (fun z => mixRatio w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) z ^ β) (gaussianReal 0 1)) :
    ∫⁻ x, ENNReal.ofReal ((∏ t, stepLR w σ (x t)) ^ β) ∂(noiseRun σ T)
      = ENNReal.ofReal (mixMoment w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) β ^ T) := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  have e0 : ∀ z, stepLR w σ (MeasurableEquiv.mulLeft₀ (σ : ℝ) hσ' z) = mixRatio w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) z :=
    fun z => by rw [stepLR, MeasurableEquiv.coe_mulLeft₀, mul_div_cancel_left₀ _ hσ']
  have hi1 : Integrable (fun x => stepLR w σ x ^ β) (gaussianReal 0 (σ ^ 2)) := by
    rw [noise_eq_map hσ', integrable_map_equiv]
    exact hi.congr (ae_of_all _ fun z => by simp only [Function.comp, e0])
  have e1 : ∫ x, stepLR w σ x ^ β ∂(gaussianReal 0 (σ ^ 2)) = mixMoment w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) β := by
    rw [noise_eq_map hσ', integral_map_equiv, mixMoment]
    simp only [e0]
  have e2 : ∀ x : Fin T → ℝ, (∏ t, stepLR w σ (x t)) ^ β = ∏ t, stepLR w σ (x t) ^ β := fun x =>
    (Real.finsetProd_rpow _ _ (fun t _ => (stepLR_pos hw hw1 _).le) β).symm
  simp only [e2]
  rw [noiseRun, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f := fun _ x => stepLR w σ x ^ β) fun _ => hi1)
    (ae_of_all _ fun x => Finset.prod_nonneg fun t _ => Real.rpow_nonneg (stepLR_pos hw hw1 _).le _),
    integral_fintype_prod_eq_pow (𝕜 := ℝ) (fun x => stepLR w σ x ^ β), e1, Fintype.card_fin]

/-- **The moment of the `T`-step pair, remove direction**: it is the `T`-th power of `mixMoment`, so it is finite. -/
theorem hospital_moment_eq (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (T : ℕ) {α : ℝ} (hα : 1 < α) :
    hospitalProdRun w σ T ≪ noiseRun σ T ∧
      ∫⁻ x, (hospitalProdRun w σ T).rnDeriv (noiseRun σ T) x ^ α ∂(noiseRun σ T)
        = ENNReal.ofReal (mixMoment w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) α ^ T) := by
  have hα0 : 0 ≤ α := by linarith
  have : IsProbabilityMeasure (noiseRun σ T) := by unfold noiseRun; infer_instance
  have hm : Measurable fun x : Fin T → ℝ => ENNReal.ofReal (∏ t, stepLR w σ (x t)) :=
    (Finset.measurable_fun_prod _ fun t _ => (measurable_stepLR w σ).comp (measurable_pi_apply t)).ennreal_ofReal
  rw [prodRun_eq_withDensity hσ hw hw1]
  refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
  rw [← lintegral_prod_rpow hσ hw hw1 T
    (ExpGrowth.integrable (ExpGrowth.rpow (mixRatio_growth w _) (tlh_mixRatio_nonneg hw _) hα0))]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity (noiseRun σ T) hm] with x hx
  rw [hx, ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun t _ => (stepLR_pos hw hw1 _).le) hα0]

private lemma weight_zero_le (hw : ∀ j, 0 ≤ w j) (s z : ℝ) : w 0 ≤ mixRatio w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / s) z := by
  have h := Finset.single_le_sum (f := fun i : Fin (K + 1) => w i * stepRatio (((i : ℕ) : ℝ) / s) z)
    (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (Finset.mem_univ 0)
  simpa [mixRatio, stepRatio] using h

private lemma rpow_bound (hw : ∀ j, 0 ≤ w j) (h0 : 0 < w 0) {β : ℝ} (hβ : β ≤ 0) (s z : ℝ) :
    ‖mixRatio w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / s) z ^ β‖ ≤ w 0 ^ β := by
  have h1 := weight_zero_le hw s z
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h0.le.trans h1) _)]
  exact Real.rpow_le_rpow_of_nonpos h0 h1 hβ

private lemma measurable_mixRatio_rpow (w v : Fin (K + 1) → ℝ) (β : ℝ) : Measurable fun z => mixRatio w v z ^ β :=
  (continuous_mixRatio w v).measurable.pow_const β

/-- **The moment of the `T`-step pair in the reverse order** `(Q, P)`: the `T`-th power of the moment of the order `1 - α` of the
likelihood ratio. The hypothesis is that the count `0` has a positive probability. -/
theorem hospital_reverse_moment_eq (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (h0 : 0 < w 0) (T : ℕ) {α : ℝ} (hα : 1 < α) :
    noiseRun σ T ≪ hospitalProdRun w σ T ∧
      ∫⁻ x, (noiseRun σ T).rnDeriv (hospitalProdRun w σ T) x ^ α ∂(hospitalProdRun w σ T)
        = ENNReal.ofReal (mixMoment w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) (1 - α) ^ T) := by
  have hα0 : 0 ≤ α := by linarith
  have : IsProbabilityMeasure (noiseRun σ T) := by unfold noiseRun; infer_instance
  have hpos : ∀ x : Fin T → ℝ, 0 < ∏ t, stepLR w σ (x t) := fun x => Finset.prod_pos fun t _ => stepLR_pos hw hw1 _
  set f : (Fin T → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (∏ t, stepLR w σ (x t)) with hf
  have hm : Measurable f :=
    (Finset.measurable_fun_prod _ fun t _ => (measurable_stepLR w σ).comp (measurable_pi_apply t)).ennreal_ofReal
  have hd : hospitalProdRun w σ T = (noiseRun σ T).withDensity f := prodRun_eq_withDensity hσ hw hw1 T
  have hP : IsProbabilityMeasure (hospitalProdRun w σ T) := by
    have := isProbabilityMeasure_hospitalOutput hw hw1 σ
    unfold hospitalProdRun; infer_instance
  have hf0 : ∀ x, f x ≠ 0 := fun x => (ENNReal.ofReal_pos.2 (hpos x)).ne'
  have hinv : noiseRun σ T = (hospitalProdRun w σ T).withDensity fun x => (f x)⁻¹ := by
    rw [hd]
    exact (withDensity_inv_same hm (ae_of_all _ hf0) (ae_of_all _ fun x => ENNReal.ofReal_ne_top)).symm
  refine ⟨by rw [hd]; exact withDensity_absolutelyContinuous' hm.aemeasurable (ae_of_all _ hf0), ?_⟩
  have e1 : ∫⁻ x, (noiseRun σ T).rnDeriv (hospitalProdRun w σ T) x ^ α ∂(hospitalProdRun w σ T)
      = ∫⁻ x, (f x)⁻¹ ^ α ∂(hospitalProdRun w σ T) := by
    refine lintegral_congr_ae ?_
    have h := Measure.rnDeriv_withDensity (hospitalProdRun w σ T) hm.inv
    rw [← show noiseRun σ T = (hospitalProdRun w σ T).withDensity f⁻¹ from hinv] at h
    filter_upwards [h] with x hx
    rw [hx]; rfl
  rw [e1, hd, lintegral_withDensity_eq_lintegral_mul _ hm (show Measurable fun x => (f x)⁻¹ ^ α from hm.inv.pow_const α),
    ← lintegral_prod_rpow hσ hw hw1 T (Integrable.of_bound (measurable_mixRatio_rpow w _ _).aestronglyMeasurable _
      (ae_of_all _ (rpow_bound hw h0 (by linarith) _)))]
  refine lintegral_congr fun x => ?_
  change f x * (f x)⁻¹ ^ α = _
  simp only [hf]
  rw [← ENNReal.ofReal_inv_of_pos (hpos x), ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (hpos x).le) hα0,
    ← ENNReal.ofReal_mul (hpos x).le, Real.inv_rpow (hpos x).le, Real.rpow_sub (hpos x), Real.rpow_one, div_eq_mul_inv]

private lemma mixMoment_nonneg (hw : ∀ j, 0 ≤ w j) (v : Fin (K + 1) → ℝ) (β : ℝ) : 0 ≤ mixMoment w v β :=
  integral_nonneg fun z => Real.rpow_nonneg (tlh_mixRatio_nonneg hw v z) β

/-- **The Rényi divergence of `T` steps, both orders of the pair**, is `T` times the value of one step. -/
theorem renyiDivergence_hospital (hσ : σ ≠ 0) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (T : ℕ) {α : ℝ} (hα : 1 < α) :
    renyiDivergence α (hospitalProdRun w σ T) (noiseRun σ T)
        = T * (Real.log (mixMoment w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) α) / (α - 1)) ∧
      (0 < w 0 → renyiDivergence α (noiseRun σ T) (hospitalProdRun w σ T)
        = T * (Real.log (mixMoment w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) (1 - α)) / (α - 1))) := by
  refine ⟨?_, fun h0 => ?_⟩
  · rw [renyiDivergence, (hospital_moment_eq hσ hw hw1 T hα).2, ENNReal.toReal_ofReal (pow_nonneg (mixMoment_nonneg hw _ _) _),
      Real.log_pow, mul_div_assoc]
  · rw [renyiDivergence, (hospital_reverse_moment_eq hσ hw hw1 h0 T hα).2,
      ENNReal.toReal_ofReal (pow_nonneg (mixMoment_nonneg hw _ _) _), Real.log_pow, mul_div_assoc]

/-- **Hospital theorem, Rényi divergence.** `K ≥ 2` records, `0 < q ≤ h < h' ≤ 1`, `σ > 0`. For each real order `α > 1` and each number
of steps `T ≥ 1`, the Rényi divergence of the `T`-step output from the noise is strictly smaller for the larger hospital rate `h'`. -/
theorem hospital_split_renyi_lt (hK : 2 ≤ K) {q h h' : ℝ} (hq0 : 0 < q) (hqh : q ≤ h) (hh : h < h') (h1 : h' ≤ 1) (hσ : σ ≠ 0) {α : ℝ}
    (hα : 1 < α) {T : ℕ} (hT : 1 ≤ T) :
    renyiDivergence α (hospitalProdRun (hospitalWeight K h' (q / h')) σ T) (noiseRun σ T) <
      renyiDivergence α (hospitalProdRun (hospitalWeight K h (q / h)) σ T) (noiseRun σ T) := by
  obtain ⟨h0, h0', r0, r1, u0, u1, e, u0', u1'⟩ := split_real hq0 hqh hh
  have hw := hospitalWeight_nonneg (K := K) h0.le (hh.le.trans h1) u0.le u1
  have hw' := hospitalWeight_nonneg (K := K) h0'.le h1 u0'.le u1'
  rw [(renyiDivergence_hospital hσ hw (sum_hospitalWeight K _ _) T hα).1,
    (renyiDivergence_hospital hσ hw' (sum_hospitalWeight K _ _) T hα).1]
  have hlt := (hospital_split_moment_lt hK hq0 hqh hh h1 (σ := σ) (by positivity)).1 α hα
  have hpos := (Real.exp_pos _).trans_le
    (exp_le_mixMoment (v := fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) hw' (sum_hospitalWeight K _ _) hα.le)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Real.log_lt_log hpos hlt) (by linarith)) hT0

/-! ### The reverse order of the pair, for small noise -/

private lemma tendsto_mixRatio_smallNoise (w : Fin (K + 1) → ℝ) (z : ℝ) :
    Tendsto (fun s : ℝ => mixRatio w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / s) z) (𝓝[>] 0) (𝓝 (w 0)) := by
  have hj : ∀ j : Fin (K + 1), Tendsto (fun s : ℝ => w j * stepRatio (((j : ℕ) : ℝ) / s) z) (𝓝[>] 0)
      (𝓝 (w j * if j = 0 then 1 else 0)) := fun j => by
    refine Tendsto.const_mul _ ?_
    split_ifs with h
    · subst h; simp [stepRatio]
    · have hj0 : (0 : ℝ) < (j : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero fun h' => h (Fin.ext h')
      have a1 : Tendsto (fun s : ℝ => ((j : ℕ) : ℝ) / s) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hj0
      have a2 : Tendsto (fun a : ℝ => a * (z - a / 2)) atTop atBot := by
        refine tendsto_id.atTop_mul_atBot₀ ?_
        have := tendsto_atBot_add_const_left atTop z (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (two_pos (α := ℝ))))
        exact this.congr fun a => by simp [sub_eq_add_neg]
      refine (Real.tendsto_exp_atBot.comp (a2.comp a1)).congr fun s => ?_
      simp only [Function.comp, stepRatio]
      congr 1; ring
  have h := tendsto_finsetSum Finset.univ fun j _ => hj j
  simpa [mixRatio] using h

/-- **The reverse Rényi divergence for small noise.** If the count `0` has the probability `w 0 > 0`, then `D_α(Q^T ‖ P^T)` tends to
`T log (1 / w 0)` for `σ → 0`, for each order `α > 1`. -/
theorem tendsto_reverse_renyi_smallNoise (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (h0 : 0 < w 0) (T : ℕ) {α : ℝ} (hα : 1 < α) :
    Tendsto (fun σ : ℝ≥0 => renyiDivergence α (noiseRun σ T) (hospitalProdRun w σ T)) (𝓝[>] 0) (𝓝 (T * -Real.log (w 0))) := by
  have h1 : Tendsto (fun s : ℝ => mixMoment w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / s) (1 - α)) (𝓝[>] 0) (𝓝 (w 0 ^ (1 - α))) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1) (l := 𝓝[>] (0 : ℝ))
      (F := fun s z => mixRatio w (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / s) z ^ (1 - α)) (f := fun _ => w 0 ^ (1 - α))
      (fun _ => w 0 ^ (1 - α)) (Eventually.of_forall fun s => (measurable_mixRatio_rpow w _ _).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ (rpow_bound hw h0 (by linarith) s)) (integrable_const _)
      (ae_of_all _ fun z => (tendsto_mixRatio_smallNoise w z).rpow_const (Or.inl h0.ne'))
    simpa [mixMoment] using h
  have hc : Tendsto (fun σ : ℝ≥0 => (σ : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact NNReal.coe_pos.2 hs
  have h2 := (((h1.comp hc).log (Real.rpow_pos_of_pos h0 _).ne').div_const (α - 1)).const_mul (T : ℝ)
  have hα1 : α - 1 ≠ 0 := by linarith
  have e : Real.log (w 0 ^ (1 - α)) / (α - 1) = -Real.log (w 0) := by
    rw [Real.log_rpow h0]; field_simp; ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((renyiDivergence_hospital (pos_iff_ne_zero.1 hs) hw hw1 T hα).2 h0).symm

/-- **The reverse order of the pair can have the opposite comparison.** `K ≥ 2` and `0 < q ≤ h < h' ≤ 1`. For each `α > 1` and
`T ≥ 1` there is a noise level `σ₀ > 0` such that for all `0 < σ < σ₀` the divergence `D_α(Q^T ‖ P^T)` is strictly LARGER for the
larger hospital rate `h'`. (In the remove order it is strictly smaller, `hospital_split_renyi_lt`.) -/
theorem hospital_split_reverse_renyi (hK : 2 ≤ K) {q h h' : ℝ} (hq0 : 0 < q) (hqh : q ≤ h) (hh : h < h') (h1 : h' ≤ 1) {α : ℝ}
    (hα : 1 < α) {T : ℕ} (hT : 1 ≤ T) :
    ∃ σ₀ : ℝ≥0, 0 < σ₀ ∧ ∀ σ : ℝ≥0, 0 < σ → σ < σ₀ →
      renyiDivergence α (noiseRun σ T) (hospitalProdRun (hospitalWeight K h (q / h)) σ T) <
        renyiDivergence α (noiseRun σ T) (hospitalProdRun (hospitalWeight K h' (q / h')) σ T) := by
  obtain ⟨h0, h0', r0, r1, u0, u1, e, u0', u1'⟩ := split_real hq0 hqh hh
  have hw := hospitalWeight_nonneg (K := K) h0.le (hh.le.trans h1) u0.le u1
  have hw' := hospitalWeight_nonneg (K := K) h0'.le h1 u0'.le u1'
  have hq' : q / h' < 1 := (div_lt_one h0').2 (hqh.trans_lt hh)
  have z' : 0 < hospitalWeight K h' (q / h') 0 := by
    have : 0 < binomWeight K (q / h') 0 := by
      have : 0 < 1 - q / h' := by linarith
      simp only [binomWeight, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      positivity
    rw [hospitalWeight, ite_eq_left rfl]
    have := mul_pos h0' this
    linarith
  -- the count `0` has the larger probability for the smaller hospital rate
  have hlt : hospitalWeight K h' (q / h') 0 < hospitalWeight K h (q / h) 0 := by
    have h2 := flat_lt_hospitalWeight_zero hK r0 r1 u0 u1
    rw [e] at h2
    rw [hospitalWeight_outer h0'.ne' (q / h), hospitalWeight, ite_eq_left rfl]
    have := mul_lt_mul_of_pos_left h2 h0'
    linarith
  have t1 := tendsto_reverse_renyi_smallNoise hw (sum_hospitalWeight K _ _) (z'.trans hlt) T hα
  have t2 := tendsto_reverse_renyi_smallNoise hw' (sum_hospitalWeight K _ _) z' T hα
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hev := t1.eventually_lt t2 (mul_lt_mul_of_pos_left (neg_lt_neg (Real.log_lt_log z' hlt)) hT0)
  obtain ⟨s, hs, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  exact ⟨s, hs, fun σ a b => hsub ⟨a, b⟩⟩

/-- **The example** `K = 2`, `q = 1/2`, `h = 1/2`, `h' = 1`, one step, for each order `α > 1`: for `σ → 0` the reverse divergence
`D_α(Q ‖ P_h)` tends to `log 2` for `h = 1/2`, and to `log 4` for `h' = 1`. -/
theorem reverse_renyi_example {α : ℝ} (hα : 1 < α) :
    Tendsto (fun σ : ℝ≥0 => renyiDivergence α (noiseRun σ 1) (hospitalProdRun (hospitalWeight 2 (1 / 2) ((1 / 2) / (1 / 2))) σ 1))
        (𝓝[>] 0) (𝓝 (Real.log 2)) ∧
      Tendsto (fun σ : ℝ≥0 => renyiDivergence α (noiseRun σ 1) (hospitalProdRun (hospitalWeight 2 1 ((1 / 2) / 1)) σ 1))
        (𝓝[>] 0) (𝓝 (Real.log 4)) := by
  have z1 : hospitalWeight 2 (1 / 2) ((1 / 2) / (1 / 2)) 0 = 2⁻¹ := by norm_num [hospitalWeight, binomWeight]
  have z2 : hospitalWeight 2 1 ((1 / 2) / 1) 0 = 4⁻¹ := by norm_num [hospitalWeight, binomWeight]
  have t1 := tendsto_reverse_renyi_smallNoise (hospitalWeight_nonneg (K := 2) (h := 1 / 2) (u := (1 / 2) / (1 / 2)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)) (sum_hospitalWeight 2 _ _) (by rw [z1]; norm_num) 1 hα
  have t2 := tendsto_reverse_renyi_smallNoise (hospitalWeight_nonneg (K := 2) (h := 1) (u := (1 / 2) / 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)) (sum_hospitalWeight 2 _ _) (by rw [z2]; norm_num) 1 hα
  rw [z1, Real.log_inv, neg_neg, Nat.cast_one, one_mul] at t1
  rw [z2, Real.log_inv, neg_neg, Nat.cast_one, one_mul] at t2
  exact ⟨t1, t2⟩

end Renyi

/-! ### One step at `ε = 0`: the addition direction -/

/-- **One step at `ε = 0`, addition and both directions together.** The addition supremum and the two-sided supremum have the same value as
the removal supremum of `patient_split_one_step`, `q (2 Φ(1 / (2 σ)) - 1)`, for each `h` with `q ≤ h ≤ 1`. The reason is the symmetry of
the total variation distance. -/
theorem patient_split_one_step_add (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {q h : ℝ≥0∞} {σ : ℝ≥0} (hq0 : q ≠ 0) (hqh : q ≤ h) (h1 : h ≤ 1) (hσ : σ ≠ 0) :
    sSup (addValues E (bernoulliMask (Fin 1) h) (q / h) σ 0) = q * ENNReal.ofReal (2 * Phi (1 / (2 * σ)) - 1) ∧
      sSup (removeValues E (bernoulliMask (Fin 1) h) (q / h) σ 0 ∪ addValues E (bernoulliMask (Fin 1) h) (q / h) σ 0)
        = q * ENNReal.ofReal (2 * Phi (1 / (2 * σ)) - 1) := by
  have : Fact (h ≤ 1) := ⟨h1⟩
  have hu : q / h ≤ 1 := rate_le_one hqh
  rw [← patient_split_one_step E hq0 hqh h1 hσ, (isLUB_removeValues (E := E) _ hu hσ le_rfl).sSup_eq,
    (isLUB_addValues (E := E) _ hu hσ le_rfl).sSup_eq, (isLUB_patientValues (E := E) _ hu hσ le_rfl).sSup_eq]
  refine ⟨lintegral_congr fun s => ?_, rfl⟩
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  unfold sgdAddCurve sgdCurve removeCurve
  refine (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one _))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one _))).1 ?_
  rw [toReal_hockeyStick_swap]
  simp

end DPLean
