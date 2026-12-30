import DPLean.Core.GDPTest
import DPLean.OneDirection.SampledStep
import DPLean.Selection.GaussianWinnerSup

/-!
# One noisy scalar times a hidden Gaussian direction

The coefficients may depend on the direction. For a measurable sum `a(U)`,
`directionLaw` draws a scalar with conditional law `N(a(U), σ²)` and multiplies it by
`U` to give the update `Y`.

| Choice | Setting |
| --- | --- |
| Adjacency | Zero replacement of the patient's contribution, in either order |
| Coefficients | Common sum bounded in absolute value by `m`, difference bounded by `k` |
| Observer | Public sees `(U,Y)`. Hidden sees only `Y`. |
| Sampling | One step, one release, one `U ∼ N(0,I_d)`, independent scalar Gaussian noise |
| Construction | Two signed sums, a coordinate sign test and a signed length test |

**Profiles.** Take `d ≥ 1`, `σ > 0`, `k > 0`, `m ≥ 0`, `ε ≥ 0`. The two sums in
`DirectionPair` are measurable, differ by at most `k` everywhere, and one fixed sum
is bounded by `m` everywhere. The profile is the supremum of the hockey-stick
divergences in `directionValues`. Write `T = scalarCut σ k ε = k/2 - εσ²/k` and
`G = gaussProfile (k/σ) ε`, the real value of `deltaGauss ε (k/σ)`.

* `direction_upper` bounds every measurable observation of the public pair by `G`.
  `public_isGreatest` proves attainment for the public observer.
* `hidden_eq_public_iff` gives equality of the profiles exactly when `|T| ≤ m`.
  Under this condition `hidden_eq_public` proves attainment. For any coordinate `j`,
  take the sums `-T sign(Uⱼ)` and `(k-T) sign(Uⱼ)`. The pair is admissible
  (`signed_pair`), the event `Yⱼ < 0` has gain `G` (`sign_gain`), and the divergence
  is `deltaGauss ε (k/σ)` (`sign_hockeyStick`).
* If `m < |T|`, `hidden_lt_public` proves strict inequality and positivity of
  `directionSeparation d σ k m ε`. For every admissible pair and measurable event,
  `hidden_strict_event` bounds the gain by `G` minus this explicit constant. The
  constant shows strictness only. It is far too small for use as a number (numerical,
  not in Lean: about `10⁻⁵³⁶` at `d = 1`, `σ = 2`, `k = 3`, `m = 0`, `ε = 0`, where
  the numerical gap is about `0.085`).
* If `d ≥ 3`, `direction_gap_le` bounds the public profile minus the hidden profile
  by `directionCost d σ k ε = (1 + exp ε) T² / (√(2π exp(1)) σ² (d-2))` for all `m ≥ 0`.
  With common sum zero and patient sum `k sign(Uⱼ)`, `radius_gain` gives at least
  `G` minus this cost for `sign(Yⱼ) ‖Y‖ < T√d`, for any coordinate `j`.

**Proof.** Conditioning on the direction gives the scalar Gaussian bound. Multiplying
by the coordinate sign preserves the centered noise law. The public test uses
`T ‖U‖` as the threshold for signed length. The common sum can move the optimal cut
to zero when `|T| ≤ m`. For the dimension bound the loss is at most quadratic in
the threshold error (`cut_loss_le`). Radial integration gives `E ‖U‖² = d` and
`E (1/‖U‖²) = 1/(d-2)` for `d ≥ 3` (`direction_moments`). Outside the interval,
two lengths on the same line give a uniform loss. A smaller shift costs Gaussian
gain. For two large shifts, the preferred decisions disagree on an interval
(`conflict_interval`). Gaussian scaling transfers this loss to the original law
(`scaled_expectation`, `integrated_loss`).

**Interpretation and limits (not in Lean).** With clipping at one, the real budgets
include `k` patient rows and `m` common rows for integer counts. A symmetric finite
difference is odd in the direction. This permits the update to reveal the sign of
the oriented noisy scalar. With constant coefficients the sign construction would
be unavailable. The law of the direction does not depend on the data. The results
concern free measurable sums, a larger class than the clipped differences of a given
loss family. The upper bound `direction_upper` therefore holds for each such family.
The attained values and the dimension bound use sums proportional to `sign(Uⱼ)`, and
a restricted family can have smaller profiles. Realization by smooth losses, multiple directions or steps, partial layer masks, subsampling and the
final training output are outside the scope. For replacement from `-k` to `k` the
corresponding interval is `εσ²/(2k) ≤ m`. No formula for the hidden profile outside
the interval is proved.

**Practical reading (numerical, not in Lean).** For one release with `k = 1`,
`δ = 10⁻⁵` and `ε = 1`, the public noise scale is about `3.7306`. The common budget
needed is about `13.42`, so an ordinary batch of `32` with `31` common rows is already
inside the interval, and there the worst-case saving at this `ε` is zero. At `m = 0`,
numerical integration of the signed length test limits the possible noise saving to
about `0.032%` at `d = 10000` and below `0.001%` at `d = 1000000`. By
`direction_gap_le` the possible profile saving is at most of order `1/d` at fixed
parameters. The constant is not small: at this calibration and `m = 0`,
`directionCost` is about `1.16·10⁻³` at `d = 10000` and `1.16·10⁻⁵` at
`d = 1000000`, above the whole profile `δ = 10⁻⁵`. So outside the interval the
reading for small `δ` rests on the numerical test. With this support, hiding the
direction does not justify appreciably less noise for one worst-case release at
language model dimensions. Noise calibration here is numerical.

**Sources and prior art (not in Lean).** Nothing printed in arXiv 2612.28713v1 is
tested or contradicted. This extends the scalar step of Algorithm 1 with one direction
and all layers active. Theorem 1 gives a sufficient noise condition for padded addition
or removal of one record. The HTML page calls the generation of directions independent of
the private records and treats all later operations as postprocessing. It does not say
whether an observer sees the directions. Its Appendix A.4 with the accounting is not in
the HTML page and was not read. The postprocessing argument covers both observers, so
the condition is not affected by the results here. The numerical parameters
above are illustrative and do not reproduce a training experiment.

The closing questions of arXiv 2507.05610v2 ask whether zeroth-order estimators can
amplify the privacy of additive noise. arXiv 2506.00158v3 reports a positive answer
when only the last iterate of several steps is released, with upper bounds. This is no
conflict: the present file treats one release. The closest mechanism is
arXiv 2601.21719v1, Theorem 5, an upper bound for noise followed by a random projection
that is not part of the output. arXiv 2310.09639v3 and arXiv 2401.04343v3 add noise to
the scalar, and the former treats the direction as public. arXiv 2611.01373 (abstract
only) studies privacy from the randomness of the estimator. arXiv 2403.05598 studies
Gaussian sign compression. The Gaussian winner calculation
in `cutGain_best` also places the optimal Gaussian test at a chosen threshold.
The hidden sketch in `desketch_coord_law` uses a different random scaling.

Threshold verdict on 30 December 2026 is NOT FOUND in the sources searched.
The sufficient direction FOLLOWS EASILY from the best Gaussian test. This is
a small exact answer with low to medium importance.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace DPLean.HiddenDirection

noncomputable section

local notation "V" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {σ k m ε : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional output for a fixed direction. The observer acts on the direction and update. -/
def directionKernel (o : (V d) × (V d) → Ω) (σ : ℝ) (a : (V d) → ℝ) (u : V d) : Measure Ω :=
  (gaussianReal (a u) (σ.toNNReal ^ 2)).map fun x => o (u, x • u)

/-- One full Gaussian direction and independent scalar noise. Use `id` for the public
observer and `Prod.snd` for the hidden observer. -/
def directionLaw (o : (V d) × (V d) → Ω) (σ : ℝ) (a : (V d) → ℝ) : Measure Ω :=
  (stdGaussian (V d)).bind (directionKernel o σ a)

/-- Two measurable coefficient sums in either order. One is the common sum.
The difference is the contribution of the patient, up to sign. -/
def DirectionPair (k m : ℝ) (a b : (V d) → ℝ) : Prop :=
  Measurable a ∧ Measurable b ∧ (∀ u, |a u - b u| ≤ k) ∧
    ((∀ u, |a u| ≤ m) ∨ (∀ u, |b u| ≤ m))

/-- All directed divergences at this observer, allowing both orders. -/
def directionValues (d : ℕ) (o : (V d) × (V d) → Ω) (σ k m ε : ℝ) : Set ℝ≥0∞ :=
  {v | ∃ a b, DirectionPair k m a b ∧ v = hockeyStick ε (directionLaw o σ a) (directionLaw o σ b)}

variable {o : (V d) × (V d) → Ω} {a b : (V d) → ℝ}

private lemma measurable_directionKernel (ho : Measurable o) (ha : Measurable a) (σ : ℝ) :
    Measurable (directionKernel o σ a) := by
  let ν := gaussianReal 0 (σ.toNNReal ^ 2)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let f : (V d) × ℝ → Ω := fun p => o (p.1, (a p.1 + p.2) • p.1)
  have hf : Measurable f := ho.comp (measurable_fst.prodMk
    (((ha.comp measurable_fst).add measurable_snd).smul measurable_fst))
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have he (u : V d) : directionKernel o σ a u S = ν (Prod.mk u ⁻¹' f ⁻¹' S) := by
    have ht : ν.map (a u + ·) = gaussianReal (a u) (σ.toNNReal ^ 2) := by
      unfold ν
      rw [gaussianReal_map_const_add, zero_add]
    have hg : Measurable (fun x : ℝ => o (u, x • u)) := by fun_prop
    rw [directionKernel, ← ht, Measure.map_apply hg hS, Measure.map_apply (by fun_prop) (hg hS)]
    rfl
  simp_rw [he]
  exact measurable_measure_prodMk_left (hf hS)

private lemma kernel_probability (ho : Measurable o) (σ : ℝ) (a : (V d) → ℝ) (u : V d) :
    IsProbabilityMeasure (directionKernel o σ a u) := by
  unfold directionKernel
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private lemma direction_probability (ho : Measurable o) (ha : Measurable a) (σ : ℝ) :
    IsProbabilityMeasure (directionLaw o σ a) := by
  refine ⟨?_⟩
  rw [directionLaw, Measure.bind_apply MeasurableSet.univ (measurable_directionKernel ho ha σ).aemeasurable]
  have := kernel_probability ho σ a
  simp

/-- A common upper bound for every measurable observation of the public pair. -/
theorem direction_upper (ho : Measurable o) (hσ : 0 < σ) (hk : 0 < k) (hε : 0 ≤ ε)
    (hab : DirectionPair k m a b) :
    hockeyStick ε (directionLaw o σ a) (directionLaw o σ b) ≤ deltaGauss ε (k / σ) := by
  refine hockeyStick_bind_le _ (measurable_directionKernel ho hab.1 σ)
    (measurable_directionKernel ho hab.2.1 σ) fun u => ?_
  unfold directionKernel
  refine (hockeyStick_map_le _ _ _ (ho.comp (by fun_prop))).trans ?_
  have hv : σ.toNNReal ^ 2 ≠ 0 := pow_ne_zero _ (Real.toNNReal_pos.2 hσ).ne'
  refine hockeyStick_le_iff.2 (Indist.approx_of_gdp (div_pos hk hσ) hε
    ((gaussianReal_gdp_iff hv).2 ?_))
  rw [NNReal.coe_pow, Real.coe_toNNReal _ hσ.le, Real.sqrt_sq hσ.le]
  exact div_le_div_of_nonneg_right (hab.2.2.1 u) hσ.le

/-- The coefficient of magnitude `|c|` off the coordinate hyperplane. -/
def directionCoeff (j : Fin d) (c : ℝ) (u : V d) : ℝ := c * Real.sign (u j)

private lemma measurable_directionCoeff (j : Fin d) (c : ℝ) : Measurable (directionCoeff j c) := by
  unfold directionCoeff Real.sign
  exact measurable_const.mul (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const))

/-- The sign construction has common budget `m` whenever `|c| ≤ m`. -/
theorem signed_pair (j : Fin d) (hk : 0 < k) {c : ℝ} (hc : |c| ≤ m) :
    DirectionPair k m (directionCoeff j c) (directionCoeff j (c + k)) := by
  refine ⟨measurable_directionCoeff _ _, measurable_directionCoeff _ _, ?_, Or.inl ?_⟩
  · intro u
    unfold directionCoeff
    rw [← sub_mul, show c - (c + k) = -k by ring, abs_mul, abs_neg, abs_of_pos hk]
    rcases Real.sign_apply_eq (u j) with h | h | h <;> simp [h, hk.le]
  · intro u
    have hm := (abs_nonneg _).trans hc
    rcases Real.sign_apply_eq (u j) with h | h | h <;> simp [directionCoeff, h, hc, hm]

private lemma coord_ne_ae (j : Fin d) : ∀ᵐ u ∂stdGaussian (V d), u j ≠ 0 := by
  have hm : (stdGaussian (V d)).map (fun u => u j) = gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j).map_eq
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := measure_singleton (μ := gaussianReal 0 1) (0 : ℝ)
  rw [← hm, Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at h
  simpa [ae_iff, preimage] using h

/-- The length with the sign of coordinate `j`. -/
def signedRadius (j : Fin d) (y : V d) : ℝ := Real.sign (y j) * ‖y‖

private lemma measurable_signedRadius (j : Fin d) : Measurable (signedRadius j) := by
  have h : Measurable (fun u : V d => Real.sign (u j)) := by
    have hm := measurable_directionCoeff j 1
    unfold directionCoeff at hm
    simpa using hm
  exact h.mul measurable_norm

private lemma signedRadius_smul (j : Fin d) (u : V d) (x : ℝ) :
    signedRadius j (x • u) = x * Real.sign (u j) * ‖u‖ := by
  unfold signedRadius
  rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    rcases lt_trichotomy (u j) 0 with hu | hu | hu
    · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hu), Real.sign_of_neg hu]; ring
    · simp [hu]
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hu), Real.sign_of_pos hu]; ring
  · simp
  · rw [abs_of_pos hx]
    rcases lt_trichotomy (u j) 0 with hu | hu | hu
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hu), Real.sign_of_neg hu]; ring
    · simp [hu]
    · rw [Real.sign_of_pos (mul_pos hx hu), Real.sign_of_pos hu]; ring

private lemma oriented_gaussian (j : Fin d) {u : V d} (hu : u j ≠ 0) (c : ℝ) (v : ℝ≥0) :
    (gaussianReal (directionCoeff j c u) v).map (fun x => x * Real.sign (u j)) = gaussianReal c v := by
  rcases Real.sign_apply_eq_of_ne_zero _ hu with h | h
  · simp only [directionCoeff, h, mul_neg_one, gaussianReal_map_neg, neg_neg]
  · simp [directionCoeff, h]

private lemma gaussian_below (hσ : 0 < σ) (c z : ℝ) :
    (gaussianReal c (σ.toNNReal ^ 2)).real (Iio z) = Phi ((z - c) / σ) := by
  have h := gaussianReal_Ici_eq_stdNormalCDF (Real.toNNReal_pos.2 hσ).ne' c (-(z / σ))
  rw [Real.coe_toNNReal _ hσ.le, show -(σ * -(z / σ)) = z by field_simp,
    show -(z / σ) + c / σ = -((z - c) / σ) by ring] at h
  rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici,
    measureReal_def, h, ← ofReal_Phi, ENNReal.toReal_ofReal (Phi_pos _).le, Phi_neg]
  ring

private lemma direction_real (ho : Measurable o) (ha : Measurable a) (σ : ℝ)
    {S : Set Ω} (hS : MeasurableSet S) :
    (directionLaw o σ a).real S =
      ∫ u, (directionKernel o σ a u).real S ∂stdGaussian (V d) := by
  have hk := measurable_directionKernel ho ha σ
  have := kernel_probability ho σ a
  rw [measureReal_def, directionLaw, Measure.bind_apply hS hk.aemeasurable]
  exact (integral_toReal ((Measure.measurable_coe hS).comp hk).aemeasurable
    (ae_of_all _ fun u => measure_lt_top _ _)).symm

private lemma direction_cut (ho : Measurable o) (hσ : 0 < σ) (j : Fin d) (c : ℝ)
    {S : Set Ω} (hS : MeasurableSet S) {q : (V d) → ℝ}
    (ht : ∀ u : V d, u j ≠ 0 → ∀ x : ℝ, o (u, x • u) ∈ S ↔ x * Real.sign (u j) < q u) :
    (directionLaw o σ (directionCoeff j c)).real S =
      ∫ u, Phi ((q u - c) / σ) ∂stdGaussian (V d) := by
  rw [direction_real ho (measurable_directionCoeff _ _) σ hS]
  refine integral_congr_ae ?_
  filter_upwards [coord_ne_ae j] with u hu
  have he : (fun x : ℝ => o (u, x • u)) ⁻¹' S =
      (fun x => x * Real.sign (u j)) ⁻¹' Iio (q u) := Set.ext (ht u hu)
  rw [directionKernel, map_measureReal_apply (by fun_prop) hS, he, ← gaussian_below hσ,
    ← oriented_gaussian j hu c, map_measureReal_apply (by fun_prop) measurableSet_Iio]

private lemma direction_gain (ho : Measurable o) (hσ : 0 < σ) (j : Fin d) (c k ε : ℝ)
    {S : Set Ω} (hS : MeasurableSet S) {q : (V d) → ℝ} (hq : Measurable q)
    (ht : ∀ u : V d, u j ≠ 0 → ∀ x : ℝ, o (u, x • u) ∈ S ↔ x * Real.sign (u j) < q u) :
    (directionLaw o σ (directionCoeff j c)).real S -
      Real.exp ε * (directionLaw o σ (directionCoeff j (c + k))).real S =
      ∫ u, cutGain ε (k / σ) ((q u - (c + k)) / σ) ∂stdGaussian (V d) := by
  rw [direction_cut ho hσ j c hS ht, direction_cut ho hσ j (c + k) hS ht,
    ← integral_const_mul, ← integral_sub (integrable_Phi (by fun_prop))
      ((integrable_Phi (by fun_prop)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [cutGain, show (q u - (c + k)) / σ + k / σ = (q u - c) / σ by ring]

/-- The optimal cut in scalar units for means zero and `k`, in that order. -/
def scalarCut (σ k ε : ℝ) := k / 2 - ε * σ ^ 2 / k

private lemma standardized_cut (hσ : 0 < σ) (hk : 0 < k) (ε : ℝ) :
    (scalarCut σ k ε - k) / σ = bestThreshold ε (k / σ) := by
  unfold scalarCut bestThreshold
  field_simp
  ring

/-- The hidden sign event attains the Gaussian gain at these two coefficient sums. -/
theorem sign_gain (j : Fin d) (hσ : 0 < σ) (hk : 0 < k) (ε : ℝ) :
    let c := -scalarCut σ k ε
    (directionLaw Prod.snd σ (directionCoeff j c)).real {y | y j < 0} -
      Real.exp ε * (directionLaw Prod.snd σ (directionCoeff j (c + k))).real {y | y j < 0} =
      gaussProfile (k / σ) ε := by
  have hS : MeasurableSet {y : V d | y j < 0} := measurableSet_lt (by fun_prop) measurable_const
  dsimp only
  rw [direction_gain measurable_snd hσ j _ _ _ hS (q := fun _ => 0) measurable_const,
    show 0 - (-scalarCut σ k ε + k) = scalarCut σ k ε - k by ring,
    standardized_cut hσ hk, cutGain_best (div_pos hk hσ)]
  · simp
  intro u hu x
  change (x • u) j < 0 ↔ _
  rw [PiLp.smul_apply, smul_eq_mul]
  rcases hu.lt_or_gt with h | h
  · simp [Real.sign_of_neg h, mul_neg_iff, h, h.not_gt]
  · simp [Real.sign_of_pos h, mul_neg_iff, h, h.not_gt]

private lemma gain_le_direction (ho : Measurable o) (ha : Measurable a) (hb : Measurable b)
    (σ ε : ℝ) {S : Set Ω} (hS : MeasurableSet S) :
    ENNReal.ofReal ((directionLaw o σ a).real S -
      Real.exp ε * (directionLaw o σ b).real S) ≤
      hockeyStick ε (directionLaw o σ a) (directionLaw o σ b) := by
  have := direction_probability ho ha σ
  have := direction_probability ho hb σ
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (Real.exp_pos ε).le,
    ofReal_measureReal, ofReal_measureReal]
  exact tsub_le_iff_left.2 (apply_le_hockeyStick ε _ _ hS)

private lemma attained_by_cut (ho : Measurable o) (hσ : 0 < σ) (hk : 0 < k) (hε : 0 ≤ ε)
    (hab : DirectionPair k m a b) {S : Set Ω} (hS : MeasurableSet S)
    (he : (directionLaw o σ a).real S - Real.exp ε * (directionLaw o σ b).real S =
      gaussProfile (k / σ) ε) :
    hockeyStick ε (directionLaw o σ a) (directionLaw o σ b) = deltaGauss ε (k / σ) := by
  have h := gain_le_direction ho hab.1 hab.2.1 σ ε hS
  have hfin : deltaGauss ε (k / σ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans (Curve.stdNormalCDF_le_one _))
  rw [he, gaussProfile, ENNReal.ofReal_toReal hfin] at h
  exact le_antisymm (direction_upper ho hσ hk hε hab) h

private lemma direction_greatest (ho : Measurable o) (hσ : 0 < σ) (hk : 0 < k) (hε : 0 ≤ ε)
    (hab : DirectionPair k m a b) {S : Set Ω} (hS : MeasurableSet S)
    (he : (directionLaw o σ a).real S - Real.exp ε * (directionLaw o σ b).real S =
      gaussProfile (k / σ) ε) :
    IsGreatest (directionValues d o σ k m ε) (deltaGauss ε (k / σ)) := by
  refine ⟨⟨a, b, hab, (attained_by_cut ho hσ hk hε hab hS he).symm⟩, ?_⟩
  rintro _ ⟨a', b', h, rfl⟩
  exact direction_upper ho hσ hk hε h

/-- The public observer attains the bound for every common budget. -/
theorem public_isGreatest (hd : 1 ≤ d) (hσ : 0 < σ) (hk : 0 < k) (hm : 0 ≤ m) (hε : 0 ≤ ε) :
    IsGreatest (directionValues d id σ k m ε) (deltaGauss ε (k / σ)) := by
  let j : Fin d := ⟨0, hd⟩
  let S := {p : (V d) × (V d) | signedRadius j p.2 < scalarCut σ k ε * ‖p.1‖}
  have hS : MeasurableSet S := measurableSet_lt ((measurable_signedRadius j).comp measurable_snd)
    (measurable_const.mul measurable_fst.norm)
  refine direction_greatest measurable_id hσ hk hε (signed_pair j hk (c := 0) (by simpa)) hS ?_
  rw [direction_gain measurable_id hσ j 0 k ε hS (q := fun _ => scalarCut σ k ε) measurable_const,
    zero_add, standardized_cut hσ hk, cutGain_best (div_pos hk hσ)]
  · simp
  intro u hu x
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => hu (by simp [h]))
  change signedRadius j (x • u) < scalarCut σ k ε * ‖u‖ ↔ _
  rw [signedRadius_smul, mul_lt_mul_iff_left₀ hn]

/-- The divergence of the explicit pair. Its common sum has magnitude at most `|scalarCut σ k ε|`. -/
theorem sign_hockeyStick (j : Fin d) (hσ : 0 < σ) (hk : 0 < k) (hε : 0 ≤ ε) :
    let c := -scalarCut σ k ε
    hockeyStick ε (directionLaw Prod.snd σ (directionCoeff j c))
      (directionLaw Prod.snd σ (directionCoeff j (c + k))) = deltaGauss ε (k / σ) :=
  attained_by_cut measurable_snd hσ hk hε
    (signed_pair j hk (c := -scalarCut σ k ε) (abs_neg _).le)
    (measurableSet_lt (by fun_prop) measurable_const) (sign_gain j hσ hk ε)

/-- With enough common mass, the hidden observer attains the same bound. -/
theorem hidden_eq_public (hd : 1 ≤ d) (hσ : 0 < σ) (hk : 0 < k) (_hm : 0 ≤ m) (hε : 0 ≤ ε)
    (hcut : |scalarCut σ k ε| ≤ m) :
    IsGreatest (directionValues d Prod.snd σ k m ε) (deltaGauss ε (k / σ)) := by
  let j : Fin d := ⟨0, hd⟩
  have hc : |-scalarCut σ k ε| ≤ m := by rwa [abs_neg]
  exact direction_greatest measurable_snd hσ hk hε (signed_pair j hk hc)
    (measurableSet_lt (by fun_prop) measurable_const) (sign_gain j hσ hk ε)

/-! ## Curvature of the scalar test -/

private lemma normal_slope_bound (x : ℝ) :
    |-x * phi x| ≤ 1 / √(2 * Real.pi * Real.exp 1) := by
  have hx : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 / √(Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (Real.exp_pos _).le, sq (Real.exp _),
      ← Real.exp_add, mul_assoc, ← Real.exp_add, one_pow]
    calc
      _ ≤ Real.exp (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2 + -x ^ 2 / 2 + 1) := by
        gcongr
        linarith [Real.add_one_le_exp (x ^ 2 - 1)]
      _ = 1 := by
        rw [← Real.exp_add, show x ^ 2 - 1 + (-x ^ 2 / 2 + -x ^ 2 / 2 + 1) = 0 by ring, Real.exp_zero]
  rw [abs_mul, abs_neg, abs_of_pos (phi_pos x), phi_eq, mul_left_comm,
    Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity), ← div_div, div_right_comm,
    div_eq_inv_mul (a := 1 / _)]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

/-- Adding a quadratic to the gain gives a function with increasing derivative,
stationary at the optimal Gaussian cut. -/
private lemma cut_loss_le {μ : ℝ} (hμ : 0 < μ) (ε z : ℝ) :
    gaussProfile μ ε - cutGain ε μ z ≤
      (1 + Real.exp ε) / √(2 * Real.pi * Real.exp 1) / 2 * (z - bestThreshold ε μ) ^ 2 := by
  let t := bestThreshold ε μ
  let C := (1 + Real.exp ε) / √(2 * Real.pi * Real.exp 1)
  let g := fun x => phi (x + μ) - Real.exp ε * phi x
  have hg (x : ℝ) : HasDerivAt (cutGain ε μ) (g x) x :=
    ((hasDerivAt_Phi (x + μ)).comp_add_const x μ).sub ((hasDerivAt_Phi x).const_mul _)
  have ht : IsMaxOn (cutGain ε μ) univ t := by
    intro x _
    exact (cutGain_le hμ ε x).trans_eq (cutGain_best hμ ε).symm
  have hzero : g t = 0 := (ht.isLocalMax univ_mem).hasDerivAt_eq_zero (hg t)
  let f := fun x => cutGain ε μ x + C / 2 * (x - t) ^ 2
  let h := fun x => g x + C * (x - t)
  have hf (x : ℝ) : HasDerivAt f (h x) x := by
    refine ((hg x).add ((((hasDerivAt_id' x).sub_const t).pow 2).const_mul (C / 2))).congr_deriv ?_
    dsimp [h]
    ring
  have hmono : Monotone h := by
    have hder (x : ℝ) : HasDerivAt h
        ((-(x + μ) * phi (x + μ) - Real.exp ε * (-x * phi x)) + C * 1) x :=
      (((hasDerivAt_phi (x + μ)).comp_add_const x μ).sub ((hasDerivAt_phi x).const_mul _)).add
        (((hasDerivAt_id' x).sub_const t).const_mul C)
    refine monotone_of_hasDerivAt_nonneg hder fun x => ?_
    have h1 := (abs_le.mp (normal_slope_bound (x + μ))).1
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (normal_slope_bound x)).2 (Real.exp_pos ε).le
    dsimp [C]
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    linarith
  have ht0 : h t = 0 := by simp [h, hzero]
  have hd : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hmin : IsMinOn f univ t := by
    refine isMinOn_univ_of_deriv (hf t).continuousAt hd.differentiableOn hd.differentiableOn ?_ ?_
    · intro x hx
      rw [(hf x).deriv]
      exact (hmono (le_of_lt hx)).trans_eq ht0
    · intro x hx
      rw [(hf x).deriv]
      exact ht0.symm.trans_le (hmono (le_of_lt hx))
  have hle : f t ≤ f z := hmin (mem_univ z)
  simpa [f, t, C, cutGain_best hμ, sub_le_iff_le_add', add_comm] using hle

/-! ## Moments of the Gaussian radius -/

private lemma direction_product_density (d : ℕ) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      (volume : Measure (Fin d → ℝ)).withDensity fun x =>
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hi (i : Fin d) : Integrable (gaussianPDFReal 0 1) (volume.restrict (s i)) :=
    (integrable_gaussianPDFReal 0 1).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ x => gaussianPDFReal 0 1 x),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral _ one_ne_zero]

private def radialWeight (d : ℕ) (r : ℝ) :=
  (√(2 * Real.pi))⁻¹ ^ d * Real.exp (-r ^ 2 / 2)

private lemma direction_density (d : ℕ) :
    stdGaussian (V d) = volume.withDensity fun u => ENNReal.ofReal (radialWeight d ‖u‖) := by
  rw [← map_pi_eq_stdGaussian, direction_product_density]
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS, withDensity_apply _ (by measurability),
    withDensity_apply _ hS, ← (PiLp.volume_preserving_toLp (Fin d)).setLIntegral_comp_preimage
      hS (by unfold radialWeight; fun_prop)]
  refine lintegral_congr fun x => ?_
  congr 1
  simp only [gaussianPDFReal, radialWeight]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  simp only [sub_zero, NNReal.coe_one, mul_one, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

private def radialIntegral (n : ℕ) :=
  ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-r ^ 2 / 2)

private lemma radialIntegral_gamma (n : ℕ) :
    radialIntegral n = (1 / 2 : ℝ) ^ (-((n : ℝ) + 1) / 2) * (1 / 2) *
      Real.Gamma (((n : ℝ) + 1) / 2) := by
  rw [← integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
    (by linarith [(Nat.cast_nonneg (α := ℝ) n)] : (-1 : ℝ) < n) (by norm_num : (0 : ℝ) < 1 / 2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [Real.rpow_natCast, Real.rpow_two, show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]

private lemma radialIntegral_step (n : ℕ) :
    radialIntegral (n + 2) = ((n : ℝ) + 1) * radialIntegral n := by
  rw [radialIntegral_gamma, radialIntegral_gamma]
  push_cast
  rw [show ((n : ℝ) + 2 + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 by ring,
    Real.Gamma_add_one (by positivity),
    show -((n : ℝ) + 2 + 1) / 2 = -((n : ℝ) + 1) / 2 - 1 by ring,
    Real.rpow_sub_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  ring

private def shellFactor (d : ℕ) : ℝ :=
  d * volume.real (Metric.ball (0 : V d) 1) * (√(2 * Real.pi))⁻¹ ^ d

private lemma direction_radial (hd : 1 ≤ d) (f : ℝ → ℝ) (n : ℕ)
    (hf : ∀ r : ℝ, 0 < r → r ^ (d - 1) * f r = r ^ n) :
    (∫ u, f ‖u‖ ∂stdGaussian (V d)) = shellFactor d * radialIntegral n := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [direction_density, integral_withDensity_eq_integral_toReal_smul
    (by unfold radialWeight; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hw (r : ℝ) : 0 ≤ radialWeight d r := by unfold radialWeight; positivity
  simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  rw [integral_fun_norm_addHaar volume (fun r => radialWeight d r * f r),
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have he : (∫ r in Ioi (0 : ℝ), r ^ (d - 1) • (radialWeight d r * f r)) =
      (√(2 * Real.pi))⁻¹ ^ d * radialIntegral n := by
    rw [radialIntegral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [← hf r hr, smul_eq_mul, radialWeight]
    ring
  rw [he, shellFactor]
  ring

/-- Both radial moments follow by shifting the exponent in the normalizing integral. -/
private lemma direction_moments (hd : 3 ≤ d) :
    (∫ u, ‖u‖ ^ 2 ∂stdGaussian (V d)) = (d : ℝ) ∧
    (∫ u, 1 / ‖u‖ ^ 2 ∂stdGaussian (V d)) = 1 / ((d : ℝ) - 2) := by
  have h1 : 1 ≤ d := by omega
  have h0 := direction_radial h1 (fun _ => 1) (d - 1) (by simp)
  simp only [integral_const, probReal_univ, one_smul] at h0
  constructor
  · rw [direction_radial h1 (fun r => r ^ 2) (d - 1 + 2) (by intros; rw [pow_add]),
      radialIntegral_step, Nat.cast_sub h1, Nat.cast_one]
    linear_combination -(d : ℝ) * h0
  · have he (r : ℝ) (hr : 0 < r) : r ^ (d - 1) * (1 / r ^ 2) = r ^ (d - 3) := by
      rw [show d - 1 = d - 3 + 2 by omega, pow_add]
      field_simp
    rw [direction_radial h1 (fun r => 1 / r ^ 2) _ he]
    rw [show d - 1 = d - 3 + 2 by omega, radialIntegral_step, Nat.cast_sub hd] at h0
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [eq_div_iff (by linarith : (d : ℝ) - 2 ≠ 0)]
    push_cast at h0
    linear_combination -h0

private lemma radius_comparison {r n : ℝ} (hr : 0 < r) (hn : 0 < n) :
    (√n / r - 1) ^ 2 ≤ n * (1 / r ^ 2) + r ^ 2 / n - 2 := by
  have h (x : ℝ) (hx : 0 < x) : (1 / x - 1) ^ 2 ≤ 1 / x ^ 2 + x ^ 2 - 2 := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x * (x + 2) by positivity)]
  have ht := h (r / √n) (by positivity)
  rw [one_div, inv_div, div_pow, Real.sq_sqrt hn.le, one_div, inv_div] at ht
  rw [mul_one_div]
  exact ht

private lemma radial_error (hd : 3 ≤ d) :
    Integrable (fun u : V d => (√(d : ℝ) / ‖u‖ - 1) ^ 2) (stdGaussian (V d)) ∧
    (∫ u, (√(d : ℝ) / ‖u‖ - 1) ^ 2 ∂stdGaussian (V d)) ≤ 2 / ((d : ℝ) - 2) := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) := by linarith
  have h2 : 0 < (d : ℝ) - 2 := by linarith
  obtain ⟨hr, hi⟩ := direction_moments hd
  have hr' : Integrable (fun u => ‖u‖ ^ 2) (stdGaussian (V d)) :=
    Integrable.of_integral_ne_zero (by rw [hr]; exact hp.ne')
  have hi' : Integrable (fun u => 1 / ‖u‖ ^ 2) (stdGaussian (V d)) :=
    Integrable.of_integral_ne_zero (by rw [hi]; positivity)
  have hm := (hi'.const_mul (d : ℝ)).add (hr'.div_const (d : ℝ))
  have ht := hm.sub (integrable_const (2 : ℝ))
  have hle : ∀ᵐ u ∂stdGaussian (V d), (√(d : ℝ) / ‖u‖ - 1) ^ 2 ≤
      d * (1 / ‖u‖ ^ 2) + ‖u‖ ^ 2 / (d : ℝ) - 2 := by
    filter_upwards [coord_ne_ae (⟨0, by omega⟩ : Fin d)] with u hu
    exact radius_comparison (norm_pos_iff.mpr (fun hz => hu (by simp [hz]))) hp
  have he : Integrable (fun u : V d => (√(d : ℝ) / ‖u‖ - 1) ^ 2) (stdGaussian (V d)) := by
    refine ht.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hle] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hu
  refine ⟨he, (integral_mono_ae he ht hle).trans ?_⟩
  rw [integral_sub' hm (integrable_const _), integral_add' (hi'.const_mul _) (hr'.div_const _),
    integral_const_mul, integral_div, hr, hi, integral_const, probReal_univ, one_smul]
  apply le_of_eq
  field_simp
  ring

/-! ## One event with zero common sum -/

/-- Upper bound on the difference of profiles for `d ≥ 3`. -/
def directionCost (d : ℕ) (σ k ε : ℝ) : ℝ :=
  (1 + Real.exp ε) * scalarCut σ k ε ^ 2 /
    (√(2 * Real.pi * Real.exp 1) * σ ^ 2 * ((d : ℝ) - 2))

/-- The hidden test uses the signed length of the update. -/
def radiusEvent (j : Fin d) (σ k ε : ℝ) : Set (V d) :=
  {y | signedRadius j y < scalarCut σ k ε * √(d : ℝ)}

private lemma measurable_radiusEvent (j : Fin d) (σ k ε : ℝ) :
    MeasurableSet (radiusEvent j σ k ε) :=
  measurableSet_lt (measurable_signedRadius j) measurable_const

/-- The event bound with zero common sum, for any chosen coordinate. -/
theorem radius_gain (hd : 3 ≤ d) (j : Fin d) (hσ : 0 < σ) (hk : 0 < k) (ε : ℝ) :
    gaussProfile (k / σ) ε - directionCost d σ k ε ≤
      (directionLaw Prod.snd σ (directionCoeff j 0)).real (radiusEvent j σ k ε) -
      Real.exp ε * (directionLaw Prod.snd σ (directionCoeff j k)).real (radiusEvent j σ k ε) := by
  let q := fun u : V d => scalarCut σ k ε * √(d : ℝ) / ‖u‖
  have hq : Measurable q := by unfold q; fun_prop
  have ht (u : V d) (hu : u j ≠ 0) (x : ℝ) :
      (x • u) ∈ radiusEvent j σ k ε ↔ x * Real.sign (u j) < q u := by
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => hu (by simp [h]))
    change signedRadius j (x • u) < _ ↔ _
    rw [signedRadius_smul, lt_div_iff₀ hn]
  have he := direction_gain measurable_snd hσ j 0 k ε (measurable_radiusEvent j σ k ε) hq ht
  rw [zero_add] at he
  rw [he, sub_le_comm]
  let C := (1 + Real.exp ε) / √(2 * Real.pi * Real.exp 1) / 2 * (scalarCut σ k ε / σ) ^ 2
  let z := fun u => (q u - k) / σ
  have hi : Integrable (fun u => cutGain ε (k / σ) (z u)) (stdGaussian (V d)) := by
    have hz : Measurable z := by unfold z; fun_prop
    exact (integrable_Phi (hz.add_const (k / σ))).sub ((integrable_Phi hz).const_mul _)
  have hp (u : V d) : gaussProfile (k / σ) ε - cutGain ε (k / σ) (z u) ≤
      C * (√(d : ℝ) / ‖u‖ - 1) ^ 2 := by
    refine (cut_loss_le (div_pos hk hσ) ε (z u)).trans_eq ?_
    rw [← standardized_cut hσ hk]
    unfold C z q
    ring
  obtain ⟨hri, hre⟩ := radial_error hd
  have hc : 0 ≤ C := by unfold C; positivity
  have h := integral_mono ((integrable_const (gaussProfile (k / σ) ε)).sub hi)
    (hri.const_mul C) hp
  rw [integral_sub' (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hre hc).trans_eq ?_)
  unfold C directionCost
  simp only [← div_div]
  ring

/-- The public profile minus the hidden supremum for every nonnegative common budget.
The Gaussian moments are proved above. -/
theorem direction_gap_le (hd : 3 ≤ d) (hσ : 0 < σ) (hk : 0 < k) (hm : 0 ≤ m) (hε : 0 ≤ ε) :
    (sSup (directionValues d id σ k m ε)).toReal -
      (sSup (directionValues d Prod.snd σ k m ε)).toReal ≤ directionCost d σ k ε := by
  rw [(public_isGreatest (show 1 ≤ d by omega) hσ hk hm hε).csSup_eq, sub_le_comm]
  let j : Fin d := ⟨0, by omega⟩
  have hp := signed_pair j hk (c := 0) (by simpa using hm)
  rw [zero_add] at hp
  have hfin : sSup (directionValues d Prod.snd σ k m ε) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (sSup_le ?_)
    rintro _ ⟨a', b', hab, rfl⟩
    exact (direction_upper measurable_snd hσ hk hε hab).trans
      (tsub_le_self.trans (Curve.stdNormalCDF_le_one _))
  refine (radius_gain hd j hσ hk ε).trans ((ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_)
  exact (gain_le_direction measurable_snd hp.1 hp.2.1 σ ε (measurable_radiusEvent j σ k ε)).trans
    (le_sSup ⟨_, _, hp, rfl⟩)

/-! ## A comparison of two lengths on the same line -/

private lemma scaled_expectation {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {f : (V d) → ℝ} (hn : ∀ u, 0 ≤ f u) (hi : Integrable f (stdGaussian (V d))) :
    (∫ u, f (r • u) ∂stdGaussian (V d)) ≤ (r ^ d)⁻¹ * ∫ u, f u ∂stdGaussian (V d) := by
  let g := fun u : V d => radialWeight d ‖u‖ * f u
  have hw (x : ℝ) : 0 ≤ radialWeight d x := by unfold radialWeight; positivity
  have hme : Measurable (fun u : V d => ENNReal.ofReal (radialWeight d ‖u‖)) := by
    unfold radialWeight; fun_prop
  have hfin : ∀ᵐ u : V d ∂volume, ENNReal.ofReal (radialWeight d ‖u‖) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [direction_density, integrable_withDensity_iff_integrable_smul' hme hfin] at hi
  rw [direction_density, integral_withDensity_eq_integral_toReal_smul hme hfin,
    integral_withDensity_eq_integral_toReal_smul hme hfin]
  simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul] at hi ⊢
  have hg : Integrable g := hi
  have he := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at he
  refine le_trans (b := ∫ u, g (r • u)) ?_ he.le
  refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (hw _) (hn _))
    (hg.comp_smul hr.ne') (ae_of_all _ fun u => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (hn _)
  have hnorm : ‖r • u‖ ≤ ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_left (norm_nonneg _) hr1
  unfold radialWeight
  gcongr

private lemma conditional_integrable {r : ℝ} (ha : Measurable a) (σ : ℝ)
    {S : Set (V d)} (hS : MeasurableSet S) :
    Integrable (fun u => (directionKernel Prod.snd σ a (r • u)).real S) (stdGaussian (V d)) := by
  have hm : Measurable (fun u => (directionKernel Prod.snd σ a u).real S) :=
    ((Measure.measurable_coe hS).comp (measurable_directionKernel measurable_snd ha σ)).ennreal_toReal
  have hm' : Measurable (fun u : V d => (directionKernel Prod.snd σ a (r • u)).real S) :=
    hm.comp (show Measurable (fun u : V d => r • u) by fun_prop)
  refine Integrable.of_bound hm'.aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
  have := kernel_probability measurable_snd σ a (r • u)
  change ‖(directionKernel Prod.snd σ a (r • u)).real S‖ ≤ 1
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-! ## Conflicting decisions at two radii -/

variable {v w v' w' l A D r : ℝ}

private def scalarPair (k m v w : ℝ) : Prop :=
  |v - w| ≤ k ∧ (|v| ≤ m ∨ |w| ≤ m)

private lemma scalarPair.bounds (h : scalarPair k m v w) (hk : 0 < k) :
    |v| ≤ m + k ∧ |w| ≤ m + k ∧ |v + w| ≤ 2 * m + k := by
  have h1 := abs_le.mp h.1
  rcases h.2 with hv | hw
  · have h2 := abs_le.mp hv
    simp only [abs_le]
    constructor <;> [skip; constructor] <;> constructor <;> linarith
  · have h2 := abs_le.mp hw
    simp only [abs_le]
    constructor <;> [skip; constructor] <;> constructor <;> linarith

/-- The log density ratio minus the privacy level, multiplied by twice the variance.
The parameter `D` is twice the variance times the privacy level. -/
private def cutScore (D v w x : ℝ) := w ^ 2 - v ^ 2 - D + 2 * (v - w) * x

private lemma center_separation (hk : 0 < k) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hl : 2 * k * (m + l) ≤ |k ^ 2 - D|) (hp : scalarPair k m v w)
    (hs : k - min (k / 2) (l / 4) ≤ |v - w|) :
    k * l ≤ |w ^ 2 - v ^ 2 - D| := by
  have hsq : k ^ 2 - (v - w) ^ 2 ≤ k * l / 2 := by
    have ht : k - l / 4 ≤ |v - w| := by linarith [min_le_right (k / 2) (l / 4)]
    nlinarith [sq_nonneg (k - |v - w|), sq_abs (v - w), mul_le_mul_of_nonneg_left ht hk.le]
  have hq : |k ^ 2 - D| ≤ k * l / 2 + |(v - w) ^ 2 - D| := by
    have h := abs_sub_le (k ^ 2) ((v - w) ^ 2) D
    rw [abs_of_nonneg (sub_nonneg.mpr (sq_le_sq.mpr (hp.1.trans (le_abs_self k))))] at h
    exact h.trans (by gcongr)
  have hmul (x : ℝ) (hx : |x| ≤ m) : |2 * x * (v - w)| ≤ 2 * m * k := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    exact hp.1
  have hh : |(v - w) ^ 2 - D| ≤ |w ^ 2 - v ^ 2 - D| + 2 * m * k := by
    rcases hp.2 with h | h
    · rw [show (v - w) ^ 2 - D = w ^ 2 - v ^ 2 - D + 2 * v * (v - w) by ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (hmul _ h))
    · have ht : |(v - w) ^ 2 - D| ≤ |-((v - w) ^ 2) - D| := by
        rw [abs_of_nonpos (show -((v - w) ^ 2) - D ≤ 0 by nlinarith [sq_nonneg (v - w)])]
        exact abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (v - w)])
      rw [show -((v - w) ^ 2) - D = w ^ 2 - v ^ 2 - D + 2 * w * (v - w) by ring] at ht
      exact ht.trans ((abs_add_le _ _).trans (add_le_add le_rfl (hmul _ h)))
  linarith [abs_nonneg (w ^ 2 - v ^ 2 - D)]

private lemma center_bound (hk : 0 < k) (hD : 0 ≤ D)
    (hA : 2 * k * (k + m) + D ≤ 2 * k * A) (hp : scalarPair k m v w) :
    |w ^ 2 - v ^ 2 - D| ≤ 2 * k * A := by
  have h : |w ^ 2 - v ^ 2| ≤ k * (2 * m + k) := by
    rw [show w ^ 2 - v ^ 2 = -(v - w) * (v + w) by ring, abs_mul, abs_neg]
    exact mul_le_mul hp.1 (hp.bounds hk).2.2 (abs_nonneg _) hk.le
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hD]; nlinarith)

/-- For two large shifts, one of the two small intervals has opposite decisions. -/
private lemma conflict_interval (hk : 0 < k) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hl : 2 * k * (m + l) ≤ |k ^ 2 - D|) (hlp : 0 < l) (hla : l ≤ A)
    (hA : 2 * k * (k + m) + D ≤ 2 * k * A) (hr : 0 < r) (hrs : 32 * A * r = l)
    (hp : scalarPair k m v w) (hp' : scalarPair k m v' w')
    (hs : k - min (k / 2) (l / 4) ≤ |v - w|)
    (hs' : k - min (k / 2) (l / 4) ≤ |v' - w'|) :
    ∃ I : Set ℝ, MeasurableSet I ∧ volume I ≠ ⊤ ∧ volume.real I = l / 8 ∧
      (∀ x ∈ I, |x| ≤ l) ∧
      (((∀ x ∈ I, k * l / 4 ≤ cutScore D v w x) ∧
        (∀ x ∈ I, cutScore D v' w' (x / r) ≤ -(k * l / 4))) ∨
       ((∀ x ∈ I, cutScore D v w x ≤ -(k * l / 4)) ∧
        (∀ x ∈ I, k * l / 4 ≤ cutScore D v' w' (x / r)))) := by
  have hc := center_separation hk hm hD hl hp hs
  have hb := abs_le.mp (center_bound hk hD hA hp')
  have hm1 : k / 2 ≤ |v' - w'| := by linarith [min_le_left (k / 2) (l / 4)]
  have ha := hlp.trans_le hla
  have hka := mul_le_mul_of_nonneg_left hla hk.le
  have hn (x : ℝ) (hx : |x| ≤ l / 4) : |2 * (v - w) * x| ≤ k * l / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul hp.1 hx (abs_nonneg x) hk.le]
  have hfar (z : ℝ) (hz : l / 8 ≤ z) : 4 * A ≤ z / r := by
    rw [le_div_iff₀ hr]; linarith
  let P := Ioo (l / 8) (l / 4)
  let N := Ioo (-(l / 4)) (-(l / 8))
  have hP : volume.real P = l / 8 := by
    rw [Real.volume_real_Ioo_of_le (by linarith : l / 8 ≤ l / 4)]; ring
  have hN : volume.real N = l / 8 := by
    rw [Real.volume_real_Ioo_of_le (by linarith : -(l / 4) ≤ -(l / 8))]; ring
  have hpx : ∀ x ∈ P, |x| ≤ l / 4 := fun x hx => abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
  have hnx : ∀ x ∈ N, |x| ≤ l / 4 := fun x hx => abs_le.mpr ⟨hx.1.le, by linarith [hx.2]⟩
  have far (s x : ℝ) (h : k / 2 ≤ s) (hx : l / 8 ≤ x) : 4 * k * A ≤ 2 * s * (x / r) := by
    have hx' := hfar x hx
    nlinarith [mul_le_mul h hx' (by positivity) (by linarith)]
  have swap (x : ℝ) (hx : x ∈ N) : l / 8 ≤ -x := by linarith [hx.2]
  have hk0 : 0 < k * l := by positivity
  have hnear : (∀ x, |x| ≤ l / 4 → k * l / 4 ≤ cutScore D v w x) ∨
      (∀ x, |x| ≤ l / 4 → cutScore D v w x ≤ -(k * l / 4)) := by
    rcases le_total 0 (w ^ 2 - v ^ 2 - D) with h | h
    · rw [abs_of_nonneg h] at hc
      left; intro x hx; unfold cutScore; linarith [(abs_le.mp (hn x hx)).1]
    · rw [abs_of_nonpos h] at hc
      right; intro x hx; unfold cutScore; linarith [(abs_le.mp (hn x hx)).2]
  have hh : ((∀ x ∈ P, k * l / 4 ≤ cutScore D v' w' (x / r)) ∧
      (∀ x ∈ N, cutScore D v' w' (x / r) ≤ -(k * l / 4))) ∨
      ((∀ x ∈ N, k * l / 4 ≤ cutScore D v' w' (x / r)) ∧
      (∀ x ∈ P, cutScore D v' w' (x / r) ≤ -(k * l / 4))) := by
    rcases le_total 0 (v' - w') with h | h
    · rw [abs_of_nonneg h] at hm1
      left; constructor
      · intro x hx; unfold cutScore; linarith [far _ x hm1 hx.1.le]
      · intro x hx; unfold cutScore
        have ht := far _ (-x) hm1 (swap x hx)
        rw [neg_div] at ht
        linarith
    · rw [abs_of_nonpos h] at hm1
      right; constructor
      · intro x hx; unfold cutScore
        have ht := far _ (-x) hm1 (swap x hx)
        rw [neg_div] at ht
        linarith
      · intro x hx; unfold cutScore; linarith [far _ x hm1 hx.1.le]
  have hl4 : l / 4 ≤ l := by linarith
  have hf (x y : ℝ) : volume (Ioo x y) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  rcases hnear with h | h <;> rcases hh with h' | h'
  · exact ⟨N, measurableSet_Ioo, hf _ _, hN, fun x hx => (hnx x hx).trans hl4,
      Or.inl ⟨fun x hx => h x (hnx x hx), h'.2⟩⟩
  · exact ⟨P, measurableSet_Ioo, hf _ _, hP, fun x hx => (hpx x hx).trans hl4,
      Or.inl ⟨fun x hx => h x (hpx x hx), h'.2⟩⟩
  · exact ⟨P, measurableSet_Ioo, hf _ _, hP, fun x hx => (hpx x hx).trans hl4,
      Or.inr ⟨fun x hx => h x (hpx x hx), h'.1⟩⟩
  · exact ⟨N, measurableSet_Ioo, hf _ _, hN, fun x hx => (hnx x hx).trans hl4,
      Or.inr ⟨fun x hx => h x (hnx x hx), h'.1⟩⟩

private def directionTestGain (σ ε v w : ℝ) (E : Set ℝ) :=
  (gaussianReal v (σ.toNNReal ^ 2)).real E -
    Real.exp ε * (gaussianReal w (σ.toNNReal ^ 2)).real E

private lemma directionTestGain_le (hσ : 0 < σ) (hk : 0 < k) (hε : 0 ≤ ε)
    (hp : |v - w| ≤ k) {E : Set ℝ} (he : MeasurableSet E) :
    directionTestGain σ ε v w E ≤ gaussProfile (k / σ) ε := by
  have hv := pow_ne_zero 2 (Real.toNNReal_pos.2 hσ).ne'
  have hg : Indist (Curve.gdp (k / σ)) (gaussianReal w (σ.toNNReal ^ 2))
      (gaussianReal v (σ.toNNReal ^ 2)) := by
    refine (gaussianReal_gdp_iff hv).mpr ?_
    rw [NNReal.coe_pow, Real.coe_toNNReal _ hσ.le, Real.sqrt_sq hσ.le]
    exact div_le_div_of_nonneg_right hp hσ.le
  have ht : deltaGauss ε (k / σ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans (Curve.stdNormalCDF_le_one _))
  have h := (hg.approx_of_gdp (div_pos hk hσ) hε) he
  rw [Curve.approx_apply] at h
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp ε))
    (measure_ne_top (gaussianReal w (σ.toNNReal ^ 2)) E)
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, ht⟩) h
  rw [ENNReal.toReal_add hf ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hh
  exact sub_le_iff_le_add'.mpr hh

/-- A lower bound on the magnitude of the density difference on the conflict interval. -/
def densityFloor (σ R H : ℝ) :=
  (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-R ^ 2 / (2 * σ ^ 2)) * (H / (2 * σ ^ 2))

private lemma exp_increment {x y z t : ℝ} (hz : z ≤ y) (ht : 0 ≤ t) (h : t ≤ x - y) :
    Real.exp z * t ≤ Real.exp x - Real.exp y := by
  have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz) ht
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos y).le
  rw [← Real.exp_add] at h2
  linarith [Real.exp_le_exp.mpr (show y + t ≤ x by linarith)]

private def testDensity (σ ε v w x : ℝ) :=
  gaussianPDFReal v (σ.toNNReal ^ 2) x - Real.exp ε * gaussianPDFReal w (σ.toNNReal ^ 2) x

private lemma floor_estimate (hσ : 0 < σ) (hε : 0 ≤ ε) {R H x : ℝ} (hH : 0 < H)
    (hv : |x - v| ≤ R) (hw : |x - w| ≤ R) :
    (H ≤ cutScore (2 * ε * σ ^ 2) v w x → densityFloor σ R H ≤ testDensity σ ε v w x) ∧
    (cutScore (2 * ε * σ ^ 2) v w x ≤ -H → testDensity σ ε v w x ≤ -densityFloor σ R H) := by
  let p := -(x - v) ^ 2 / (2 * σ ^ 2)
  let q := ε + -(x - w) ^ 2 / (2 * σ ^ 2)
  let c := (√(2 * Real.pi * σ ^ 2))⁻¹
  have h : testDensity σ ε v w x = c * (Real.exp p - Real.exp q) := by
    unfold testDensity gaussianPDFReal p q c
    rw [NNReal.coe_pow, Real.coe_toNNReal _ hσ.le, Real.exp_add]
    ring
  have hp : -R ^ 2 / (2 * σ ^ 2) ≤ p := by
    exact div_le_div_of_nonneg_right (neg_le_neg (sq_le_sq.mpr (hv.trans (le_abs_self _)))) (by positivity)
  have hq : -R ^ 2 / (2 * σ ^ 2) ≤ q :=
    (div_le_div_of_nonneg_right (neg_le_neg (sq_le_sq.mpr (hw.trans (le_abs_self _))))
      (by positivity)).trans (le_add_of_nonneg_left hε)
  have he : p - q = cutScore (2 * ε * σ ^ 2) v w x / (2 * σ ^ 2) := by
    unfold p q cutScore
    field_simp
    ring
  have hc : 0 ≤ c := by unfold c; positivity
  have hh : 0 ≤ H / (2 * σ ^ 2) := by positivity
  rw [h, densityFloor, mul_assoc _ (Real.exp _) (H / (2 * σ ^ 2))]
  constructor
  · intro hs
    refine mul_le_mul_of_nonneg_left (exp_increment hq hh ?_) hc
    rw [he]; gcongr
  · intro hs
    rw [← neg_le_neg_iff, neg_neg, ← mul_neg, neg_sub]
    refine mul_le_mul_of_nonneg_left (exp_increment hp hh ?_) hc
    rw [← neg_sub p, he, ← neg_div]; gcongr; linarith

private lemma directionTestGain_integral (hσ : 0 < σ) (ε v w : ℝ) (E : Set ℝ) :
    directionTestGain σ ε v w E = ∫ x in E, testDensity σ ε v w x := by
  have hv := pow_ne_zero 2 (Real.toNNReal_pos.2 hσ).ne'
  unfold directionTestGain testDensity
  rw [measureReal_def, measureReal_def, gaussianReal_apply_eq_integral _ hv,
    gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)),
    integral_sub (integrable_gaussianPDFReal _ _).restrict
      ((integrable_gaussianPDFReal _ _).restrict.const_mul _), integral_const_mul]

/-- Adding the missing part of a positive interval or removing the accepted part
of a negative interval can only bring the gain up to the Gaussian bound. -/
private lemma interval_loss (hσ : 0 < σ) (hk : 0 < k) (hε : 0 ≤ ε)
    (hp : |v - w| ≤ k) {E I : Set ℝ} (he : MeasurableSet E) (hi : MeasurableSet I)
    (hf : volume I ≠ ⊤) (c : ℝ) :
    ((∀ x ∈ I, c ≤ testDensity σ ε v w x) →
      c * volume.real (I \ E) ≤ gaussProfile (k / σ) ε - directionTestGain σ ε v w E) ∧
    ((∀ x ∈ I, testDensity σ ε v w x ≤ -c) →
      c * volume.real (I ∩ E) ≤ gaussProfile (k / σ) ε - directionTestGain σ ε v w E) := by
  have ht : Integrable (testDensity σ ε v w) :=
    (integrable_gaussianPDFReal _ _).sub ((integrable_gaussianPDFReal _ _).const_mul _)
  constructor
  · intro h
    have h1 := directionTestGain_le hσ hk hε hp (he.union (hi.diff he))
    rw [directionTestGain_integral hσ, setIntegral_union Set.disjoint_sdiff_right
      (hi.diff he) ht.integrableOn ht.integrableOn, ← directionTestGain_integral hσ] at h1
    have h2 := setIntegral_mono_on
      (integrableOn_const (measure_ne_top_of_subset sdiff_subset hf)) ht.integrableOn (hi.diff he)
      (fun x hx => h x hx.1)
    rw [setIntegral_const, smul_eq_mul] at h2
    linarith
  · intro h
    have h1 := directionTestGain_le hσ hk hε hp (he.diff hi)
    have h2 := setIntegral_mono_on ht.integrableOn
      (integrableOn_const (measure_ne_top_of_subset inter_subset_left hf)) (hi.inter he)
      (fun x hx => h x hx.1)
    rw [setIntegral_const, smul_eq_mul] at h2
    have h3 : directionTestGain σ ε v w E =
        directionTestGain σ ε v w (I ∩ E) + directionTestGain σ ε v w (E \ I) := by
      unfold directionTestGain
      rw [inter_comm I E, ← measureReal_inter_add_sdiff (s := E) hi,
        ← measureReal_inter_add_sdiff (s := E) hi]
      ring
    rw [directionTestGain_integral hσ ε v w (I ∩ E)] at h3
    linarith

private lemma scaled_loss (hσ : 0 < σ) (hk : 0 < k) (hε : 0 ≤ ε)
    (hp : scalarPair k m v w) {E I : Set ℝ} (he : MeasurableSet E) (hi : MeasurableSet I)
    (hf : volume I ≠ ⊤) (hr : 0 < r) (hr1 : r ≤ 1) {B H : ℝ} (hH : 0 < H)
    (hb : ∀ x ∈ I, |x / r| ≤ B) :
    let c := densityFloor σ (B + (m + k)) H
    let L := gaussProfile (k / σ) ε - directionTestGain σ ε v w ((r * ·) ⁻¹' E)
    ((∀ x ∈ I, H ≤ cutScore (2 * ε * σ ^ 2) v w (x / r)) → c * volume.real (I \ E) ≤ L) ∧
    ((∀ x ∈ I, cutScore (2 * ε * σ ^ 2) v w (x / r) ≤ -H) → c * volume.real (I ∩ E) ≤ L) := by
  intro c L
  have hc : 0 ≤ c := by unfold c densityFloor; positivity
  have ht : Measurable (fun x : ℝ => r * x) := by fun_prop
  have hf' : volume ((r * ·) ⁻¹' I) ≠ ⊤ := by
    rw [Real.volume_preimage_mul_left hr.ne']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hvol (S : Set ℝ) : c * volume.real S ≤ c * volume.real ((r * ·) ⁻¹' S) := by
    rw [measureReal_def, measureReal_def, Real.volume_preimage_mul_left hr.ne',
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_inv₀ hr |>.mpr hr1)) hc
  have hl := interval_loss hσ hk hε hp.1 (ht he) (ht hi) hf' c
  have hx (x : ℝ) (h : r * x ∈ I) : |x| ≤ B := by simpa [hr.ne'] using hb _ h
  have h1 (x : ℝ) (h : r * x ∈ I) : |x - v| ≤ B + (m + k) :=
    (abs_sub _ _).trans (add_le_add (hx x h) (hp.bounds hk).1)
  have h2 (x : ℝ) (h : r * x ∈ I) : |x - w| ≤ B + (m + k) :=
    (abs_sub _ _).trans (add_le_add (hx x h) (hp.bounds hk).2.1)
  constructor
  · intro h
    refine (hvol _).trans (hl.1 fun x hx' => (floor_estimate hσ hε hH (h1 x hx') (h2 x hx')).1 ?_)
    simpa [hr.ne'] using h (r * x) hx'
  · intro h
    refine (hvol _).trans (hl.2 fun x hx' => (floor_estimate hσ hε hH (h1 x hx') (h2 x hx')).2 ?_)
    simpa [hr.ne'] using h (r * x) hx'

/-- The smaller of the losses from a short shift and from conflicting decisions. -/
def conflictPenalty (σ k m ε l r : ℝ) :=
  min (gaussProfile (k / σ) ε - gaussProfile ((k - min (k / 2) (l / 4)) / σ) ε)
    (densityFloor σ (l / r + (m + k)) (k * l / 4) * (l / 8))

private lemma conflictPenalty_pos (hσ : 0 < σ) (hk : 0 < k) (m ε : ℝ) (hl : 0 < l) :
    0 < conflictPenalty σ k m ε l r := by
  have hp : 0 < k - min (k / 2) (l / 4) := by linarith [min_le_left (k / 2) (l / 4)]
  have hm : 0 < min (k / 2) (l / 4) := by positivity
  exact lt_min (sub_pos.mpr (gaussProfile_lt (div_pos hp hσ)
    (div_lt_div_of_pos_right (sub_lt_self _ hm) hσ) ε)) (by unfold densityFloor; positivity)

private lemma paired_loss (hσ : 0 < σ) (hk : 0 < k) (hm : 0 ≤ m) (hε : 0 ≤ ε)
    (hl : 2 * k * (m + l) ≤ |k ^ 2 - 2 * ε * σ ^ 2|) (hlp : 0 < l) (hla : l ≤ A)
    (hA : 2 * k * (k + m) + 2 * ε * σ ^ 2 ≤ 2 * k * A)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrs : 32 * A * r = l)
    (hp : scalarPair k m v w) (hp' : scalarPair k m v' w') {E : Set ℝ} (he : MeasurableSet E) :
    conflictPenalty σ k m ε l r ≤
      (gaussProfile (k / σ) ε - directionTestGain σ ε v w E) +
      (gaussProfile (k / σ) ε - directionTestGain σ ε v' w' ((r * ·) ⁻¹' E)) := by
  have hme : MeasurableSet ((r * ·) ⁻¹' E) := (measurable_const.mul measurable_id) he
  have hk' : 0 < k - min (k / 2) (l / 4) := by linarith [min_le_left (k / 2) (l / 4)]
  rcases le_total (k - min (k / 2) (l / 4)) |v - w| with hs | hs
  · rcases le_total (k - min (k / 2) (l / 4)) |v' - w'| with hs' | hs'
    · obtain ⟨I, hi, hf, hsize, hb, hc⟩ :=
        conflict_interval hk hm (by positivity) hl hlp hla hA hr hrs hp hp' hs hs'
      have hH : 0 < k * l / 4 := by positivity
      have h1 := scaled_loss hσ hk hε hp he hi hf zero_lt_one le_rfl hH (B := l / r)
        (fun x hx => by rw [div_one]; exact (hb x hx).trans (le_div_iff₀ hr |>.mpr
          (mul_le_of_le_one_right hlp.le hr1)))
      simp only [div_one, one_mul] at h1
      have h2 := scaled_loss hσ hk hε hp' he hi hf hr hr1 hH (B := l / r)
        (fun x hx => by rw [abs_div, abs_of_pos hr]; exact div_le_div_of_nonneg_right (hb x hx) hr.le)
      refine (min_le_right _ _).trans ?_
      rw [← hsize]
      rcases hc with h | h
      · rw [← measureReal_sdiff_add_inter he hf, mul_add]
        exact add_le_add (h1.1 h.1) (h2.2 h.2)
      · rw [← measureReal_inter_add_sdiff he hf, mul_add]
        exact add_le_add (h1.2 h.1) (h2.1 h.2)
    · refine (min_le_left _ _).trans ?_
      linarith [directionTestGain_le hσ hk hε hp.1 he, directionTestGain_le hσ hk' hε hs' hme]
  · refine (min_le_left _ _).trans ?_
    linarith [directionTestGain_le hσ hk' hε hs he, directionTestGain_le hσ hk hε hp'.1 hme]

/-- Explicit lower bound on the profile difference outside the equality interval. -/
def directionSeparation (d : ℕ) (σ k m ε : ℝ) :=
  let l := |scalarCut σ k ε| - m
  let A := k + m + ε * σ ^ 2 / k
  let r := l / (32 * A)
  conflictPenalty σ k m ε l r / (1 + (r ^ d)⁻¹)

private lemma integrated_loss (hσ : 0 < σ) (hk : 0 < k) (hm : 0 ≤ m) (hε : 0 ≤ ε)
    (hl : 2 * k * (m + l) ≤ |k ^ 2 - 2 * ε * σ ^ 2|) (hlp : 0 < l) (hla : l ≤ A)
    (hA : 2 * k * (k + m) + 2 * ε * σ ^ 2 ≤ 2 * k * A)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrs : 32 * A * r = l) (hp : DirectionPair k m a b)
    {S : Set (V d)} (hS : MeasurableSet S) :
    (directionLaw Prod.snd σ a).real S - Real.exp ε * (directionLaw Prod.snd σ b).real S ≤
      gaussProfile (k / σ) ε - conflictPenalty σ k m ε l r / (1 + (r ^ d)⁻¹) := by
  let f (c : (V d) → ℝ) (u : V d) := (directionKernel Prod.snd σ c u).real S
  let G := gaussProfile (k / σ) ε
  let L := fun u => G - (f a u - Real.exp ε * f b u)
  let E := fun u : V d => (fun x : ℝ => x • u) ⁻¹' S
  have he (u : V d) : MeasurableSet (E u) := (show Measurable (fun x : ℝ => x • u) by fun_prop) hS
  have hpair (u : V d) : scalarPair k m (a u) (b u) :=
    ⟨hp.2.2.1 u, hp.2.2.2.imp (fun h => h u) (fun h => h u)⟩
  have hval (u : V d) : L u = G - directionTestGain σ ε (a u) (b u) (E u) := by
    unfold L f directionTestGain directionKernel
    rw [map_measureReal_apply (by fun_prop) hS, map_measureReal_apply (by fun_prop) hS]
  have hn (u : V d) : 0 ≤ L u := by
    rw [hval]
    exact sub_nonneg.mpr (directionTestGain_le hσ hk hε (hp.2.2.1 u) (he u))
  have hsum (u : V d) : conflictPenalty σ k m ε l r ≤ L u + L (r • u) := by
    have hscale : E (r • u) = (r * ·) ⁻¹' E u := by
      ext x
      change x • r • u ∈ S ↔ (r * x) • u ∈ S
      rw [smul_smul, mul_comm x]
    rw [hval, hval, hscale]
    exact paired_loss hσ hk hm hε hl hlp hla hA hr hr1 hrs (hpair u) (hpair _) (he u)
  have hi {c : (V d) → ℝ} (hc : Measurable c) : Integrable (f c) (stdGaussian (V d)) := by
    simpa [f] using conditional_integrable (r := 1) hc σ hS
  have hiL : Integrable L (stdGaussian (V d)) :=
    (integrable_const G).sub ((hi hp.1).sub ((hi hp.2.1).const_mul _))
  have his : Integrable (fun u => L (r • u)) (stdGaussian (V d)) :=
    (integrable_const G).sub ((conditional_integrable (r := r) hp.1 σ hS).sub
      ((conditional_integrable (r := r) hp.2.1 σ hS).const_mul _))
  have hs := integral_mono (integrable_const _) (hiL.add his) hsum
  rw [integral_const, probReal_univ, one_smul, integral_add' hiL his] at hs
  have hbound := hs.trans (add_le_add le_rfl (scaled_expectation hr hr1 hn hiL))
  have hmean : (∫ u, L u ∂stdGaussian (V d)) =
      G - ((directionLaw Prod.snd σ a).real S - Real.exp ε * (directionLaw Prod.snd σ b).real S) := by
    unfold L
    have hint : Integrable (fun u => f a u - Real.exp ε * f b u) (stdGaussian (V d)) :=
      (hi hp.1).sub ((hi hp.2.1).const_mul _)
    rw [integral_sub (integrable_const _) hint,
      integral_const, probReal_univ, one_smul, integral_sub (hi hp.1) ((hi hp.2.1).const_mul _),
      integral_const_mul, direction_real measurable_snd hp.1 σ hS,
      direction_real measurable_snd hp.2.1 σ hS]
  rw [hmean] at hbound
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  unfold G at hbound
  linarith

/-- Uniform strictness over both orders and every measurable event.
The witness for the gap depends only on the parameters. -/
theorem hidden_strict_event (hσ : 0 < σ) (hk : 0 < k) (hm : 0 ≤ m) (hε : 0 ≤ ε)
    (hcut : m < |scalarCut σ k ε|) (hp : DirectionPair k m a b)
    {S : Set (V d)} (hS : MeasurableSet S) :
    (directionLaw Prod.snd σ a).real S - Real.exp ε * (directionLaw Prod.snd σ b).real S ≤
      gaussProfile (k / σ) ε - directionSeparation d σ k m ε := by
  let l := |scalarCut σ k ε| - m
  let A := k + m + ε * σ ^ 2 / k
  have hlp : 0 < l := sub_pos.mpr hcut
  have hAp : 0 < A := by unfold A; positivity
  have hla : l ≤ A := by
    unfold l A scalarCut
    have h := abs_sub (k / 2) (ε * σ ^ 2 / k)
    rw [abs_of_pos (by positivity : 0 < k / 2),
      abs_of_nonneg (by positivity : 0 ≤ ε * σ ^ 2 / k)] at h
    linarith
  refine integrated_loss (l := l) (A := A) (r := l / (32 * A)) hσ hk hm hε ?_ hlp hla ?_
    (by positivity) ?_ ?_ hp hS
  · unfold l
    rw [add_sub_cancel, ← abs_of_pos (show 0 < 2 * k by positivity), ← abs_mul]
    apply le_of_eq
    congr 1
    unfold scalarCut
    field_simp
  · unfold A
    apply le_of_eq
    field_simp
  · rw [div_le_iff₀ (by positivity)]; linarith
  · field_simp

/-- Outside the interval even the supremum over all hidden pairs is strictly smaller. -/
theorem hidden_lt_public (hd : 1 ≤ d) (hσ : 0 < σ) (hk : 0 < k) (hm : 0 ≤ m) (hε : 0 ≤ ε)
    (hcut : m < |scalarCut σ k ε|) :
    0 < directionSeparation d σ k m ε ∧
      sSup (directionValues d Prod.snd σ k m ε) < sSup (directionValues d id σ k m ε) := by
  have hpos : 0 < directionSeparation d σ k m ε := by
    have hl := sub_pos.mpr hcut
    unfold directionSeparation
    exact div_pos (conflictPenalty_pos hσ hk m ε hl) (by positivity)
  refine ⟨hpos, ?_⟩
  rw [(public_isGreatest hd hσ hk hm hε).csSup_eq]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (gaussProfile (k / σ) ε -
    directionSeparation d σ k m ε)) (sSup_le ?_) ?_
  · rintro _ ⟨a', b', hp, rfl⟩
    have := direction_probability measurable_snd hp.1 σ
    have := direction_probability measurable_snd hp.2.1 σ
    refine hockeyStick_le_iff.mpr (indist_approx_iff.mpr fun S hS => tsub_le_iff_left.mp ?_)
    have h := ENNReal.ofReal_le_ofReal (hidden_strict_event hσ hk hm hε hcut hp hS)
    rwa [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (Real.exp_pos ε).le,
      ofReal_measureReal, ofReal_measureReal] at h
  · have hf : deltaGauss ε (k / σ) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans (Curve.stdNormalCDF_le_one _))
    have he : ENNReal.ofReal (gaussProfile (k / σ) ε) = deltaGauss ε (k / σ) :=
      ENNReal.ofReal_toReal hf
    exact (ENNReal.ofReal_lt_ofReal_iff (gaussProfile_pos (div_pos hk hσ) ε)).mpr
      (sub_lt_self _ hpos) |>.trans_eq he

/-- The equality interval for the two profiles, including both endpoints. -/
theorem hidden_eq_public_iff (hd : 1 ≤ d) (hσ : 0 < σ) (hk : 0 < k) (hm : 0 ≤ m) (hε : 0 ≤ ε) :
    sSup (directionValues d Prod.snd σ k m ε) = sSup (directionValues d id σ k m ε) ↔
      |scalarCut σ k ε| ≤ m := by
  constructor
  · intro he
    exact le_of_not_gt fun h => (hidden_lt_public hd hσ hk hm hε h).2.ne he
  · intro h
    rw [(hidden_eq_public hd hσ hk hm hε h).csSup_eq, (public_isGreatest hd hσ hk hm hε).csSup_eq]

end

end DPLean.HiddenDirection
