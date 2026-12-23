import DPLean.Allocation.GaussianDominance
import DPLean.Allocation.TotalVariation

/-!
# Balls-in-bins against Poisson sampling: the two curves cross

One epoch has `T ≥ 2` steps with Gaussian noise `σ > 0`. Compare two samplers with the same rate `1 / T`:

* balls-in-bins (random allocation): the record is in exactly one step, chosen uniformly;
* Poisson sampling: the record is in each step independently with the probability `1 / T`.

`allocation_dichotomy` puts the results together. All curves are for the remove direction, which is the larger direction for `ε ≥ 0`
(`hockeyStick_shiftMix`).

1. Near `ε = 0` balls-in-bins has the strictly larger curve. So "balls-in-bins is at least as private as Poisson sampling" is
   false for each `T ≥ 2` and each `σ > 0`.
2. The integrated curve of balls-in-bins is never larger. So a comparison without a change of the rate is true after an
   integration.
3. At some larger `ε` balls-in-bins has the strictly smaller curve. So the curves cross, and none of the two samplers dominates.
   This order for all large `ε` is known: Theorem 3.4 of Chua et al., arXiv 2412.16802.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The curve of balls-in-bins (remove direction) for one epoch. The step type `ι` must be nonempty. -/
noncomputable def ballsInBinsCurve (ι : Type*) [Fintype ι] [DecidableEq ι] (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ)

/-- The curve of Poisson sampling with the rate `1 / T` (remove direction) for one epoch. The step type `ι` must be nonempty. -/
noncomputable def poissonEpochCurve (ι : Type*) [Fintype ι] [DecidableEq ι] (σ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => 1 / (Fintype.card ι : ℝ))) (noisePi fun _ => σ)

theorem integrated_ballsInBins_le [Nonempty ι] {σ : ℝ≥0} (hσ : σ ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫⁻ t in Set.Ioi γ, ballsInBinsCurve ι σ (Real.log t) ≤ ∫⁻ t in Set.Ioi γ, poissonEpochCurve ι σ (Real.log t) := by
  have hT : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have h := uniform_le_poisson (ι := ι) (k := 1) Fintype.card_pos
  refine integrated_curve_le (fun i j => ?_) hσ (isSampler_uniform Fintype.card_pos)
    (isSampler_poisson (fun _ => by positivity) fun _ => (div_le_one (by linarith)).2 hT) (by simpa using h) hγ
  rw [transpose_one, one_mul, one_apply]
  split_ifs <;> norm_num

/-- **The two curves cross.** Both samplers have the rate `1 / T`, and the curves are for the remove direction. Balls-in-bins has

* a strictly larger curve on an interval `[0, ε₀]` with `ε₀ > 0`;
* an integrated curve that is not larger, for each lower limit `γ ≥ 0`;
* a strictly smaller curve at some `ε > 0`. This `ε` is larger than `ε₀`.

The curves are continuous, so they are equal at a point between. The theorem does not give this point, and it does not say that
there is only one. -/
theorem allocation_dichotomy (hT : 2 ≤ Fintype.card ι) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    (∃ ε₀ > 0, ∀ ε ∈ Set.Icc 0 ε₀, poissonEpochCurve ι σ ε < ballsInBinsCurve ι σ ε) ∧
    (∀ γ : ℝ, 0 ≤ γ →
      ∫⁻ t in Set.Ioi γ, ballsInBinsCurve ι σ (Real.log t) ≤ ∫⁻ t in Set.Ioi γ, poissonEpochCurve ι σ (Real.log t)) ∧
    ∃ ε > 0, ballsInBinsCurve ι σ ε < poissonEpochCurve ι σ ε := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ε₀, h0, hlt⟩ := exists_interval_poisson_lt hT hσ
  refine ⟨⟨ε₀, h0, hlt⟩, fun γ hγ => integrated_ballsInBins_le hσ hγ, ?_⟩
  by_contra! hcon
  -- then Poisson sampling is at most balls-in-bins for all `t > 1`, and strictly smaller on `(1, e^ε₀)`
  have hanti : Antitone (ballsInBinsCurve ι σ) := by
    intro a b hab
    unfold ballsInBinsCurve hockeyStick
    gcongr
  have hmeas : Measurable fun t => ballsInBinsCurve ι σ (Real.log t) := hanti.measurable.comp Real.measurable_log
  have hsmp : IsSampler (poissonSampler fun _ : ι => 1 / (Fintype.card ι : ℝ)) :=
    isSampler_poisson (fun _ => by positivity) fun _ =>
      (div_le_one (by positivity)).2 (by exact_mod_cast Fintype.card_pos (α := ι))
  have hexp : (1 : ℝ) < Real.exp ε₀ := Real.one_lt_exp_iff.2 h0
  refine (integrated_ballsInBins_le (ι := ι) hσ zero_le_one).not_gt ?_
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on hmeas.aemeasurable (integrated_curve_ne_top _ hσ hsmp zero_le_one)
    ?_ (s := Set.Ioo 1 (Real.exp ε₀)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hcon _ (Real.log_pos ht)
  · rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 fun t ht => ht.1, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hexp)).ne'
  · refine ae_of_all _ fun t ht => hlt _ ⟨(Real.log_pos ht.1).le, ?_⟩
    exact ((Real.log_lt_iff_lt_exp (zero_lt_one.trans ht.1)).2 ht.2).le

end DPLean
