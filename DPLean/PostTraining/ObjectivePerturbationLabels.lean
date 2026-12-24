import DPLean.Core.GaussianTight
import DPLean.Core.GDPTest
import DPLean.Core.GaussianComposition
import DPLean.Core.Grouping
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Objective perturbation with private preference labels: the Gaussian statistic and the exact privacy
of releases that determine it

Sources: the referee report `reviews/codex_scan8_audit_check.md`, Section 10 (target L3), and
the research note of scan 8, candidate 3.

## The setting

The feature differences `x i` (vectors in a finite-dimensional inner product space `E`) are
public. The preference labels `y i` are private. A label is a `Bool`; its value is `1` or `0`
(`labelVal`), and its sign is `1` or `-1` (`labelSign`). The perturbed objective is

`F(θ) = ∑ i, (log (1 + exp ⟪x i, θ⟫) - y i ⟪x i, θ⟫) + R θ + ⟪W, θ⟫`, with `W ~ N(0, σ² I)`

(`objective`). The noise `W` is independent of the labels, and `σ > 0`. The feature differences, the
function `R` and the constraint set (if there is one) are public. An annotator owns the comparisons
in a set `I`. The annotator can change any of these labels, and all labels outside `I` stay fixed
(`LabelAdj`). The sensitivity of the annotator is `D_I = max_s ‖∑ i ∈ I, s i • x i‖` over the sign
patterns `s` (`signSens`). The set of sign patterns is finite, so the maximum is attained
(`exists_signSens`). For one comparison `D_I = ‖x i‖` (`signSens_singleton`).

With `s i = 2 y i - 1` in `{-1, 1}`, each term of the objective is the logistic loss
`log (1 + exp (-s u))` (`logistic_term_eq`). The difference of the statistic is
`S(y) - S(y') = ∑ i ∈ I, (y i - y' i) x i`, so there is no additional factor `2` or `1/2` in `D_I`. The
random linear coefficient `W - S(y)` has the mean `-S(y)` and the same sensitivity `D_I`.

## The results

* `objective_eq`: the labels enter only through `S(y) = ∑ i, y i • x i`. The objective is a
  public function plus the linear function with coefficient `W - S(y)`.
* `norm_labelSum_sub_le`, `exists_labelAdj_norm_eq`: `D_I` is the exact sensitivity of `S`.
* `release_gdp`, `release_kernel_gdp`: the upper bound. Each measurable function of
  `W - S(y)`, also with additional independent randomness, is `(D_I / σ)`-GDP. This needs no
  property of `R`. It includes constraint sets and approximate minimisers, if the output is
  computed from the perturbed objective only.
* `release_dp_iff_statLaw`: a measurable release with a measurable left inverse has exactly the
  privacy curves of the Gaussian statistic.
* `release_gdp_iff`, `release_not_gdp`, `release_approx_iff`: the exact parameter `D_I / σ` and the
  exact profile `δ_Gauss(ε; D_I / σ)` for `0 ≤ ε`. The recovery hypothesis is explicit: the map from
  the perturbed statistic to the release is measurable and injective, and the output space is
  countably separated (`exists_recover`). For an arbitrary measurable space, injectivity alone is
  not sufficient.
* `release_gdp_grouping_iff`: the same for all annotators of a `Grouping`.
* `minimiser_gdp_iff`, `minimiser_approx_iff`: the released minimiser on the full space, for a
  differentiable `R` and a strictly convex public part. Two more hypotheses: a minimiser exists for
  each label vector and each noise vector, and it is measurable in the noise. Uniqueness and
  recovery are theorems (`unique_of_strictConvexOn`, `minimiser_injective`).
* `existsUnique_ridge_min`, `ridge_gdp_iff`, `ridge_approx_iff`: for the ridge term
  `R θ = (β / 2) ‖θ‖²` with `0 < β`, existence, uniqueness and measurability are theorems. The
  exact parameter is `D_I / σ` for each `β`.
* `release_const_gdp_zero`: without recovery the equality can fail. A constant release is
  `0`-GDP.

## Theorem 5.2 of arXiv 2310.19733 (version 1): the printed noise is valid but not the least

The theorem has `0 < ε` and `0 < δ < 1`. The printed noise is `σ = L sqrt (8 log (2/δ) + 4 ε) / ε`
(`printedNoise`), for `(ε, δ)`-privacy of one label. The printed guarantee is valid. This section
does not show a failure of the paper. The modelling choices are:

* Assumption 2.1 of the paper bounds each feature by `L`, so a feature difference has norm at
  most `2 L`. This is the hypothesis `‖x i‖ ≤ 2 * L`. We take `0 < L`.
* Equation (8) of the paper has the summed loss. Algorithm 2 and equation (24) divide the loss, the
  ridge term and the linear perturbation by `n`. The objective here is `n` times that objective; the
  minimisers are the same.
* The paper restricts the estimator to a public parameter set with a zero-sum constraint and a norm
  bound. A measurable constrained estimator that is computed from the perturbed objective only has
  the Gaussian upper bound (`g` is any measurable function of the perturbed statistic). The
  equality theorems for the minimiser are for the full space. They do not give the exact parameter
  of the constrained estimator.

For `0 < L`, `0 < ε` and `0 < δ ≤ 1` (the paper has `δ < 1`; the end point `δ = 1` is an addition
here):

* `printedNoise_valid`: the printed noise gives `(ε, δ/2)`-DP, so it gives the printed
  `(ε, δ)`.
* `deltaGauss_printedNoise_lt`: the exact `δ` of the statistic at feature norm `2 L` is at most
  `δ / 2`, and so it is strictly smaller than the target.
* `printedNoise_not_tight`: the strictly smaller noise `L sqrt (8 log (1/δ) + 4 ε) / ε` is also
  sufficient for `(ε, δ)`-DP. The theorem gives a smaller noise. It does not give the least noise.

Numerical values (not theorems) for the Gaussian statistic with sensitivity `2 L` and the target
`δ = 1e-5`. The second column is its exact Gaussian profile at the printed noise. The last column is
the least sufficient noise of this statistic, found numerically, divided by the printed noise.

| `ε` | exact `δ` at the printed noise | least noise / printed noise |
|---|---|---|
| 0.1 | 1.47475e-9 | 0.621081 |
| 1 | 1.39554e-8 | 0.740051 |
| 10 | 6.45982e-8 | 0.852153 |

## The proof

A label change in `I` gives coefficients in `{-1, 0, 1}`. Such a vector is the midpoint of two
sign patterns, so its image has norm at most `D_I`. Two label vectors that are complementary on `I`
and equal outside `I` attain `D_I`. The perturbed statistic is the Gaussian mechanism, and the
release is its postprocessing. If the minimiser is on the full space, the first-order condition
`∇(public part)(θ) = S(y) - W` recovers the statistic. So the statistic is also a
postprocessing of the release, and the two have the same privacy curves. For the ridge term,
the sigmoid is monotone, so `β ‖a - b‖ ≤ ‖v - v'‖` for the minimisers `a`, `b` of the linear
coefficients `v`, `v'`. This gives uniqueness and measurability.

## Limits

* The score must be linear in `θ` with public features (a last-layer reward model, for
  example). The file does not treat a deep network.
* The rule that selects the minimiser must read the perturbed objective only. A rule that also
  reads the raw labels is not included.
* An optimiser that reads unperturbed private gradients needs a separate argument.
* The table is numerical. It is not a theorem of this file.

## Earlier work

This result is partly known.

* arXiv 2310.19733v1, Theorem 5.2 and Appendix D.2: Gaussian objective perturbation for private
  preference labels, with an `(ε, δ)` guarantee. The proof there already uses that the Hessian does
  not depend on the labels, and that a label change gives a fixed difference of the gradients.
* arXiv 2401.00583v1, Section 3: a refined analysis of objective perturbation for general
  records, with a Gaussian comparison.
* arXiv 2610.02716v1, Theorem 4.1 and Corollary 4.4: finite gradient descent on one randomly
  perturbed objective, for general neighbouring objectives.
* arXiv 2605.05905v2, Theorem 3.1 and Section 5: random quadratic perturbation, and a comparison
  with linear objective perturbation.

In these sources we did not find the exact annotator sensitivity over the sign vectors together
with the two-way postprocessing equivalence for the unconstrained estimator with private labels.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

namespace LabelObjective

/-! ### The label statistic and its sensitivity -/

section Statistic

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The numeric value of a preference label: `true` is `1`, `false` is `0`. -/
def labelVal (b : Bool) : ℝ := if b then 1 else 0

/-- The sign of a preference label: `true` is `1`, `false` is `-1`. -/
def labelSign (b : Bool) : ℝ := if b then 1 else -1

/-- The label statistic `S(y) = ∑ i, y i • x i`. It is the only quantity that depends on the
labels in the logistic objective. -/
def labelSum [Fintype ι] (x : ι → E) (y : ι → Bool) : E := ∑ i, labelVal (y i) • x i

/-- Label adjacency for an annotator who owns the comparisons in `I`: the labels outside `I`
are equal; the labels in `I` can change in any way. -/
def LabelAdj (I : Finset ι) (y y' : ι → Bool) : Prop := ∀ i, i ∉ I → y i = y' i

/-- The annotator sensitivity `D_I = max_s ‖∑ i ∈ I, s i • x i‖`. The maximum is over all sign
patterns `s`, with values `1` and `-1`. -/
noncomputable def signSens [Fintype ι] [DecidableEq ι] (x : ι → E) (I : Finset ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun s : ι → Bool => ‖∑ i ∈ I, labelSign (s i) • x i‖)

variable [Fintype ι] [DecidableEq ι]

theorem le_signSens (x : ι → E) (I : Finset ι) (s : ι → Bool) :
    ‖∑ i ∈ I, labelSign (s i) • x i‖ ≤ signSens x I :=
  Finset.le_sup' (fun s : ι → Bool => ‖∑ i ∈ I, labelSign (s i) • x i‖) (Finset.mem_univ s)

/-- The maximum in `signSens` is attained by a sign pattern. -/
theorem exists_signSens (x : ι → E) (I : Finset ι) :
    ∃ s : ι → Bool, ‖∑ i ∈ I, labelSign (s i) • x i‖ = signSens x I := by
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun s : ι → Bool => ‖∑ i ∈ I, labelSign (s i) • x i‖)
  exact ⟨s, hs.symm⟩

theorem signSens_nonneg (x : ι → E) (I : Finset ι) : 0 ≤ signSens x I :=
  (norm_nonneg _).trans (le_signSens x I fun _ => true)

/-- For one comparison the sensitivity is the norm of its feature difference. -/
theorem signSens_singleton (x : ι → E) (i : ι) : signSens x {i} = ‖x i‖ := by
  obtain ⟨s, hs⟩ := exists_signSens x {i}
  rw [← hs, Finset.sum_singleton, norm_smul]
  cases s i <;> simp [labelSign]

omit [DecidableEq ι] in
private theorem labelSum_sub (x : ι → E) {I : Finset ι} {y y' : ι → Bool}
    (h : LabelAdj I y y') :
    labelSum x y - labelSum x y' = ∑ i ∈ I, (labelVal (y i) - labelVal (y' i)) • x i := by
  rw [labelSum, labelSum, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  symm
  refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
  rw [h i hi, sub_self, zero_smul]

/-- **Upper bound for the sensitivity.** A label change in `I` gives coefficients in
`{-1, 0, 1}`. Such a coefficient vector is the midpoint of two sign patterns. -/
theorem norm_labelSum_sub_le (x : ι → E) {I : Finset ι} {y y' : ι → Bool}
    (h : LabelAdj I y y') : ‖labelSum x y - labelSum x y'‖ ≤ signSens x I := by
  -- keep the changed coefficients; replace `0` by `1` (first) and by `-1` (second)
  have e : labelSum x y - labelSum x y' =
      (2⁻¹ : ℝ) • (∑ i ∈ I, labelSign (y i || !y' i) • x i +
        ∑ i ∈ I, labelSign (y i && !y' i) • x i) := by
    rw [labelSum_sub x h, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    cases y i <;> cases y' i <;> norm_num [labelVal, labelSign]
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h1 := le_signSens x I fun i => y i || !y' i
  have h2 := le_signSens x I fun i => y i && !y' i
  have h3 := norm_add_le (∑ i ∈ I, labelSign (y i || !y' i) • x i)
    (∑ i ∈ I, labelSign (y i && !y' i) • x i)
  linarith

/-- **The sensitivity is attained** by two complementary label vectors on `I`. -/
theorem exists_labelAdj_norm_eq (x : ι → E) (I : Finset ι) :
    ∃ y y' : ι → Bool, LabelAdj I y y' ∧ ‖labelSum x y - labelSum x y'‖ = signSens x I := by
  obtain ⟨s, hs⟩ := exists_signSens x I
  have h : LabelAdj I s (fun i => if i ∈ I then !s i else s i) := by
    intro i hi; simp [hi]
  refine ⟨s, _, h, ?_⟩
  rw [labelSum_sub x h, ← hs]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  cases hsi : s i <;> simp [hi, labelVal, labelSign]

end Statistic

/-! ### Recovery: a release that determines the statistic has the same privacy -/

section Recovery

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- If a measurable map `r` recovers the input of the measurable map `g`, then `g` keeps each
privacy curve exactly (postprocessing in the two directions). -/
theorem indist_map_iff_of_recover {g : Ω → Ω'} (hg : Measurable g) {r : Ω' → Ω}
    (hr : Measurable r) (hrg : Function.LeftInverse r g) {c : Curve} {P Q : Measure Ω} :
    Indist c (P.map g) (Q.map g) ↔ Indist c P Q := by
  refine ⟨fun h => ?_, fun h => h.map hg⟩
  have := h.map hr
  rwa [Measure.map_map hr hg, Measure.map_map hr hg, hrg.comp_eq_id, Measure.map_id,
    Measure.map_id] at this

/-- An injective measurable map on a standard Borel space has a measurable recovery map. -/
theorem exists_recover [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace.CountablySeparated Ω'] {g : Ω → Ω'} (hg : Measurable g)
    (hinj : Function.Injective g) : ∃ r : Ω' → Ω, Measurable r ∧ Function.LeftInverse r g := by
  obtain ⟨r, hr, h⟩ :=
    (hg.measurableEmbedding hinj).exists_measurable_extend measurable_id fun _ => inferInstance
  exact ⟨r, hr, fun a => congrFun h a⟩

/-- Randomized postprocessing (a Markov kernel) keeps `μ`-GDP, for `0 ≤ μ`. -/
theorem indist_gdp_bind {μ : ℝ} (hμ : 0 ≤ μ) {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : Indist (Curve.gdp μ) P Q) (κ : Kernel Ω Ω')
    [IsMarkovKernel κ] : Indist (Curve.gdp μ) (P.bind κ) (Q.bind κ) := by
  intro S hS
  rw [Measure.bind_apply hS κ.aemeasurable, Measure.bind_apply hS κ.aemeasurable]
  exact (indist_gdp_iff_test hμ).mp h _ (κ.measurable_coe hS) fun _ => prob_le_one

end Recovery

/-! ### The release as a function of the perturbed statistic -/

section Release

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the perturbed statistic `W - S(y)` with `W ~ N(0, σ² I)`. This is the linear
coefficient of the perturbed objective. -/
noncomputable def statLaw (σ : ℝ) (x : ι → E) (y : ι → Bool) : Measure E :=
  (isoGaussian E σ).map fun w => w - labelSum x y

/-- The law of the release `g (W - S(y))` with `W ~ N(0, σ² I)`. -/
noncomputable def release (σ : ℝ) (x : ι → E) (g : E → Ω) (y : ι → Bool) : Measure Ω :=
  (isoGaussian E σ).map fun w => g (w - labelSum x y)

instance statLaw_isProbabilityMeasure (σ : ℝ) (x : ι → E) (y : ι → Bool) :
    IsProbabilityMeasure (statLaw σ x y) :=
  by unfold statLaw; infer_instance

omit [DecidableEq ι] in
theorem release_eq_map (σ : ℝ) (x : ι → E) {g : E → Ω} (hg : Measurable g) (y : ι → Bool) :
    release σ x g y = (statLaw σ x y).map g := by
  rw [statLaw, Measure.map_map hg (by fun_prop)]; rfl

omit [DecidableEq ι] in
/-- The perturbed statistic is the Gaussian mechanism of the library for `-S(y)`. -/
theorem statLaw_eq_mech {σ : ℝ} (hσ : 0 < σ) (x : ι → E) :
    statLaw σ x = (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
      (fun y => -labelSum x y) := by
  funext y
  simp only [statLaw, ShiftNoise.mech, ShiftNoise.ofGDP]
  congr 1
  funext w
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sens_labelSum (x : ι → E) (I : Finset ι) :
    Sens (LabelAdj I) (signSens x I) (fun y => -labelSum x y) := by
  intro y y' h
  rw [dist_neg_neg, dist_eq_norm]
  exact norm_labelSum_sub_le x h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sens_attained (x : ι → E) (I : Finset ι) :
    ∃ y y' : ι → Bool, LabelAdj I y y' ∧
      dist (-labelSum x y) (-labelSum x y') = signSens x I := by
  obtain ⟨y, y', h, e⟩ := exists_labelAdj_norm_eq x I
  exact ⟨y, y', h, by rw [dist_neg_neg, dist_eq_norm, e]⟩

/-- The statistic is `(D_I / σ)`-GDP. -/
theorem statLaw_gdp {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) :
    DP (LabelAdj I) (Curve.gdp (signSens x I / σ)) (statLaw σ x) := by
  rw [statLaw_eq_mech hσ]
  exact gaussian_mechanism_gdp_iso hσ (sens_labelSum x I)

/-- **The upper bound.** Each measurable function of the perturbed statistic is
`(D_I / σ)`-GDP for the annotator who owns the comparisons in `I`. No property of `g` other
than measurability is necessary. -/
theorem release_gdp {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {g : E → Ω}
    (hg : Measurable g) :
    DP (LabelAdj I) (Curve.gdp (signSens x I / σ)) (release σ x g) := by
  intro y y' h
  rw [release_eq_map σ x hg, release_eq_map σ x hg]
  exact (statLaw_gdp hσ x I h).map hg

/-- **The upper bound with additional independent randomness.** The release can use a Markov
kernel `κ` that reads the perturbed statistic only. -/
theorem release_kernel_gdp {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) (κ : Kernel E Ω)
    [IsMarkovKernel κ] :
    DP (LabelAdj I) (Curve.gdp (signSens x I / σ)) (fun y => (statLaw σ x y).bind κ) :=
  fun _ _ h => indist_gdp_bind (div_nonneg (signSens_nonneg x I) hσ.le) (statLaw_gdp hσ x I h) κ

/-- The exact GDP parameter of the statistic. -/
theorem statLaw_gdp_iff {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {μ : ℝ} (hμ : 0 ≤ μ) :
    DP (LabelAdj I) (Curve.gdp μ) (statLaw σ x) ↔ signSens x I / σ ≤ μ := by
  rcases (signSens_nonneg x I).eq_or_lt with h0 | hpos
  · refine iff_of_true ?_ (by rw [← h0, zero_div]; exact hμ)
    refine (statLaw_gdp hσ x I).mono (Curve.gdp_mono ?_)
    rw [← h0, zero_div]; exact hμ
  · rw [statLaw_eq_mech hσ]
    exact gaussian_mechanism_gdp_iff hσ hpos (sens_labelSum x I) (sens_attained x I)

/-- The exact `(ε, δ)` profile of the statistic. -/
theorem statLaw_approx_iff {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {ε : ℝ}
    (hε : 0 ≤ ε) {δ : ℝ≥0∞} :
    DP (LabelAdj I) (Curve.approx ε δ) (statLaw σ x) ↔
      deltaGauss ε (signSens x I / σ) ≤ δ := by
  rcases (signSens_nonneg x I).eq_or_lt with h0 | hpos
  · have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
    refine iff_of_true (fun y y' h => ?_) ?_
    · have h1 : labelSum x y = labelSum x y' := by
        have := norm_labelSum_sub_le x h
        rw [← h0] at this
        exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
      intro S _
      rw [Curve.approx_apply, statLaw, statLaw, h1]
      exact (le_mul_of_one_le_left zero_le he).trans (le_add_right le_rfl)
    · rw [← h0, zero_div, deltaGauss, div_zero, zero_div, add_zero, sub_zero,
        tsub_eq_zero_of_le (le_mul_of_one_le_left zero_le he)]
      exact zero_le
  · rw [statLaw_eq_mech hσ]
    exact gaussian_mechanism_approx_iff hσ hpos (sens_labelSum x I) (sens_attained x I) hε

omit [DecidableEq ι] in
/-- **The two-way equivalence.** If a measurable map recovers the perturbed statistic from the
release, then the release and the statistic satisfy the same privacy curves, for each
adjacency relation on the labels. -/
theorem release_dp_iff_statLaw (σ : ℝ) (x : ι → E) {g : E → Ω} (hg : Measurable g)
    {r : Ω → E} (hr : Measurable r) (hrg : Function.LeftInverse r g)
    {Adj : (ι → Bool) → (ι → Bool) → Prop} {c : Curve} :
    DP Adj c (release σ x g) ↔ DP Adj c (statLaw σ x) := by
  simp only [dp_iff, release_eq_map σ x hg]
  exact forall_congr' fun y => forall_congr' fun y' => imp_congr_right fun _ =>
    indist_map_iff_of_recover hg hr hrg

variable [MeasurableSpace.CountablySeparated Ω]

omit [DecidableEq ι] in
private theorem release_dp_iff_of_injective (σ : ℝ) (x : ι → E) {g : E → Ω} (hg : Measurable g)
    (hinj : Function.Injective g) {Adj : (ι → Bool) → (ι → Bool) → Prop} {c : Curve} :
    DP Adj c (release σ x g) ↔ DP Adj c (statLaw σ x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hrg⟩ := exists_recover hg hinj
  exact release_dp_iff_statLaw σ x hg hr hrg

/-- **The exact GDP parameter.** Recovery hypothesis: the map `g` from the perturbed statistic
to the release is injective. Then the release is `μ`-GDP for the annotator of `I` if and only
if `D_I / σ ≤ μ`. -/
theorem release_gdp_iff {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {g : E → Ω}
    (hg : Measurable g) (hinj : Function.Injective g) {μ : ℝ} (hμ : 0 ≤ μ) :
    DP (LabelAdj I) (Curve.gdp μ) (release σ x g) ↔ signSens x I / σ ≤ μ :=
  (release_dp_iff_of_injective σ x hg hinj).trans (statLaw_gdp_iff hσ x I hμ)

/-- **No smaller parameter.** Under the recovery hypothesis and `0 < D_I`, the release is not
`μ'`-GDP for any `μ' < D_I / σ` (a negative `μ'` is included). -/
theorem release_not_gdp {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {g : E → Ω}
    (hg : Measurable g) (hinj : Function.Injective g) (hD : 0 < signSens x I) {μ' : ℝ}
    (hμ' : μ' < signSens x I / σ) :
    ¬ DP (LabelAdj I) (Curve.gdp μ') (release σ x g) := by
  intro h
  have h1 := (release_gdp_iff hσ x I hg hinj (le_max_right μ' 0)).mp
    (h.mono (Curve.gdp_mono (le_max_left μ' 0)))
  exact absurd h1 (not_le.mpr (max_lt hμ' (div_pos hD hσ)))

/-- **The exact privacy profile** under the recovery hypothesis. -/
theorem release_approx_iff {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {g : E → Ω}
    (hg : Measurable g) (hinj : Function.Injective g) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} :
    DP (LabelAdj I) (Curve.approx ε δ) (release σ x g) ↔
      deltaGauss ε (signSens x I / σ) ≤ δ :=
  (release_dp_iff_of_injective σ x hg hinj).trans (statLaw_approx_iff hσ x I hε)

open Classical in
/-- **All annotators.** For a grouping `G` of the comparisons by annotators (an annotator can
own many comparisons), the release is `μ`-GDP for the change of all labels of one annotator if
and only if `μ` is at least `D_u / σ` for each annotator `u`. -/
theorem release_gdp_grouping_iff {U : Type*} (G : Grouping ι U) {σ : ℝ} (hσ : 0 < σ)
    (x : ι → E) {g : E → Ω} (hg : Measurable g) (hinj : Function.Injective g) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => Bool))) (Curve.gdp μ) (release σ x g) ↔
      ∀ u, signSens x (Finset.univ.filter fun i => G.mem i u) / σ ≤ μ := by
  constructor
  · intro h u
    refine (release_gdp_iff hσ x _ hg hinj hμ).mp fun y y' hy => ?_
    exact h ⟨u, fun _ => trivial, fun i hi => hy i (by simpa using hi)⟩
  · rintro h y y' ⟨u, -, hu⟩
    exact (release_gdp_iff hσ x _ hg hinj hμ).mpr (h u) fun i hi => hu i (by simpa using hi)

omit [MeasurableSpace.CountablySeparated Ω] [DecidableEq ι] [BorelSpace E] in
/-- **The recovery hypothesis is necessary in general.** A constant release (for example the
minimiser on a parameter set with one point) is `0`-GDP, for each value of `D_I`. -/
theorem release_const_gdp_zero (σ : ℝ) (x : ι → E) (I : Finset ι) (a : Ω) :
    DP (LabelAdj I) (Curve.gdp 0) (release σ x fun _ => a) :=
  fun _ _ _ => (Indist.refl _).mono Curve.one_le_gdp_zero

end Release

/-! ### The logistic objective -/

section Objective

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The perturbed objective of the report:
`∑ i, (log (1 + exp ⟪x i, θ⟫) - y i * ⟪x i, θ⟫) + R θ + ⟪w, θ⟫`. -/
noncomputable def objective (x : ι → E) (R : E → ℝ) (y : ι → Bool) (w θ : E) : ℝ :=
  ∑ i, (Real.log (1 + Real.exp ⟪x i, θ⟫) - labelVal (y i) * ⟪x i, θ⟫) + R θ + ⟪w, θ⟫

/-- The public part of the objective: `∑ i, log (1 + exp ⟪x i, θ⟫) + R θ`. -/
noncomputable def publicPart (x : ι → E) (R : E → ℝ) (θ : E) : ℝ :=
  ∑ i, Real.log (1 + Real.exp ⟪x i, θ⟫) + R θ

/-- One term of the objective is the logistic loss `log (1 + exp (-s u))` for the label
`s ∈ {-1, 1}` (the negative log-likelihood of the Bradley-Terry model with margin `u`). -/
theorem logistic_term_eq (b : Bool) (u : ℝ) :
    Real.log (1 + Real.exp (-(labelSign b * u))) =
      Real.log (1 + Real.exp u) - labelVal b * u := by
  cases b
  · simp [labelSign, labelVal]
  · have h : 1 + Real.exp u = Real.exp u * (1 + Real.exp (-u)) := by
      rw [mul_add, ← Real.exp_add]; simp [add_comm]
    rw [h, Real.log_mul (Real.exp_pos u).ne' (by positivity), Real.log_exp]
    simp [labelSign, labelVal]

/-- **The labels enter through one linear statistic.** The objective is the public part plus
the linear function with coefficient `w - S(y)`. -/
theorem objective_eq (x : ι → E) (R : E → ℝ) (y : ι → Bool) (w θ : E) :
    objective x R y w θ = publicPart x R θ + ⟪w - labelSum x y, θ⟫ := by
  rw [objective, publicPart, labelSum, inner_sub_left, sum_inner, Finset.sum_sub_distrib]
  simp_rw [real_inner_smul_left]
  ring

theorem differentiable_publicPart (x : ι → E) {R : E → ℝ} (hR : Differentiable ℝ R) :
    Differentiable ℝ (publicPart x R) := by
  unfold publicPart
  refine Differentiable.add (Differentiable.fun_sum fun i _ => ?_) hR
  refine Differentiable.log ?_ fun θ => by positivity
  exact ((differentiable_const _).inner ℝ differentiable_id).exp.const_add 1

/-- **The first-order condition recovers the statistic.** If `R` is differentiable and `θ`
minimises the public part plus `⟪v, ·⟫` on the full space, then the derivative of the public
part at `θ` is `-⟪v, ·⟫`. -/
theorem fderiv_publicPart_of_isMin (x : ι → E) {R : E → ℝ} (hR : Differentiable ℝ R) {v θ : E}
    (h : ∀ η, publicPart x R θ + ⟪v, θ⟫ ≤ publicPart x R η + ⟪v, η⟫) :
    fderiv ℝ (publicPart x R) θ = -innerSL ℝ v := by
  have hd := (differentiable_publicPart x hR θ).hasFDerivAt.add (innerSL ℝ v).hasFDerivAt
  have hm : IsLocalMin (publicPart x R + ⇑(innerSL ℝ v)) θ :=
    Filter.Eventually.of_forall fun η => by simpa using h η
  exact eq_neg_of_add_eq_zero_left (hm.hasFDerivAt_eq_zero hd)

/-- Each selection of a minimiser on the full space is injective in the statistic. -/
theorem minimiser_injective (x : ι → E) {R : E → ℝ} (hR : Differentiable ℝ R) {g : E → E}
    (h : ∀ v η, publicPart x R (g v) + ⟪v, g v⟫ ≤ publicPart x R η + ⟪v, η⟫) :
    Function.Injective g := by
  intro v v' e
  have h1 := fderiv_publicPart_of_isMin x hR (h v)
  have h2 := fderiv_publicPart_of_isMin x hR (h v')
  rw [e, h2] at h1
  have h3 := congrArg (fun L : E →L[ℝ] ℝ => L (v - v')) (neg_injective h1).symm
  simp only [innerSL_apply_apply] at h3
  rw [← sub_eq_zero, ← inner_sub_left, inner_self_eq_zero] at h3
  exact sub_eq_zero.mp h3

end Objective

/-! ### The exact parameter of the released minimiser -/

section Minimiser

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The law of the released parameter vector `θhat y W` with `W ~ N(0, σ² I)`. Here
`θhat y w` is the output for the labels `y` and the noise vector `w`. -/
noncomputable def minimiserLaw (σ : ℝ) (θhat : (ι → Bool) → E → E) (y : ι → Bool) : Measure E :=
  (isoGaussian E σ).map (θhat y)

omit [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the minimiser is unique, it is a function of `w - S(y)`. -/
private theorem minimiser_factor (x : ι → E) (R : E → ℝ) {θhat : (ι → Bool) → E → E}
    (hmin : ∀ y w, IsMinOn (objective x R y w) Set.univ (θhat y w))
    (huniq : ∀ y w a b, IsMinOn (objective x R y w) Set.univ a →
      IsMinOn (objective x R y w) Set.univ b → a = b) (y₀ y : ι → Bool) (w : E) :
    θhat y w = θhat y₀ (w - labelSum x y + labelSum x y₀) := by
  refine huniq y w _ _ (hmin y w) ?_
  have e : objective x R y w = objective x R y₀ (w - labelSum x y + labelSum x y₀) := by
    funext θ; rw [objective_eq, objective_eq, add_sub_cancel_right]
  rw [e]; exact hmin _ _

omit [DecidableEq ι] in
/-- **The released minimiser is an injective function of the perturbed statistic.** -/
theorem minimiserLaw_eq_release (σ : ℝ) (x : ι → E) {R : E → ℝ} (hR : Differentiable ℝ R)
    {θhat : (ι → Bool) → E → E} (hmeas : ∀ y, Measurable (θhat y))
    (hmin : ∀ y w, IsMinOn (objective x R y w) Set.univ (θhat y w))
    (huniq : ∀ y w a b, IsMinOn (objective x R y w) Set.univ a →
      IsMinOn (objective x R y w) Set.univ b → a = b) :
    ∃ g : E → E, Measurable g ∧ Function.Injective g ∧
      minimiserLaw σ θhat = release σ x g := by
  set y₀ : ι → Bool := fun _ => false
  refine ⟨fun v => θhat y₀ (v + labelSum x y₀), (hmeas y₀).comp (by fun_prop), ?_, ?_⟩
  · refine minimiser_injective x hR fun v η => ?_
    have h := isMinOn_iff.mp (hmin y₀ (v + labelSum x y₀)) η (Set.mem_univ η)
    rwa [objective_eq, objective_eq, add_sub_cancel_right] at h
  · funext y
    simp only [minimiserLaw, release]
    congr 1
    funext w
    exact minimiser_factor x R hmin huniq y₀ y w

omit [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A strictly convex public part gives a unique minimiser. -/
theorem unique_of_strictConvexOn (x : ι → E) {R : E → ℝ}
    (hconv : StrictConvexOn ℝ Set.univ (publicPart x R)) (y : ι → Bool) (w a b : E)
    (ha : IsMinOn (objective x R y w) Set.univ a)
    (hb : IsMinOn (objective x R y w) Set.univ b) : a = b := by
  have h : StrictConvexOn ℝ Set.univ (objective x R y w) := by
    have h1 := hconv.add_convexOn
      ((innerSL ℝ (w - labelSum x y)).toLinearMap.convexOn convex_univ)
    refine h1.congr fun θ _ => ?_
    simp [objective_eq, inner_sub_left]
  exact h.eq_of_isMinOn ha hb (Set.mem_univ a) (Set.mem_univ b)

/-- **Main theorem: the exact GDP parameter of objective perturbation under label privacy.**
Let `R` be differentiable, let the public part be strictly convex, and let `θhat y w` be the
minimiser of the perturbed objective on the full space (existence is the hypothesis `hmin`),
measurable in the noise `w`. Then the released minimiser is `μ`-GDP for the annotator of `I`
if and only if `D_I / σ ≤ μ`. -/
theorem minimiser_gdp_iff {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {R : E → ℝ}
    (hR : Differentiable ℝ R) (hconv : StrictConvexOn ℝ Set.univ (publicPart x R))
    {θhat : (ι → Bool) → E → E} (hmeas : ∀ y, Measurable (θhat y))
    (hmin : ∀ y w, IsMinOn (objective x R y w) Set.univ (θhat y w)) {μ : ℝ} (hμ : 0 ≤ μ) :
    DP (LabelAdj I) (Curve.gdp μ) (minimiserLaw σ θhat) ↔ signSens x I / σ ≤ μ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨g, hg, hinj, e⟩ := minimiserLaw_eq_release σ x hR hmeas hmin
    (unique_of_strictConvexOn x hconv)
  rw [e]
  exact release_gdp_iff hσ x I hg hinj hμ

/-- **The exact privacy profile of the released minimiser**, with the hypotheses of
`minimiser_gdp_iff`. -/
theorem minimiser_approx_iff {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {R : E → ℝ}
    (hR : Differentiable ℝ R) (hconv : StrictConvexOn ℝ Set.univ (publicPart x R))
    {θhat : (ι → Bool) → E → E} (hmeas : ∀ y, Measurable (θhat y))
    (hmin : ∀ y w, IsMinOn (objective x R y w) Set.univ (θhat y w)) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} :
    DP (LabelAdj I) (Curve.approx ε δ) (minimiserLaw σ θhat) ↔
      deltaGauss ε (signSens x I / σ) ≤ δ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨g, hg, hinj, e⟩ := minimiserLaw_eq_release σ x hR hmeas hmin
    (unique_of_strictConvexOn x hconv)
  rw [e]
  exact release_approx_iff hσ x I hg hinj hε

end Minimiser

/-! ### The ridge objective: the minimiser exists, is unique and is measurable -/

section Ridge

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ridge term `(β / 2) ‖θ‖²`. -/
noncomputable def ridge (β : ℝ) (θ : E) : ℝ := β / 2 * ‖θ‖ ^ 2

theorem differentiable_ridge (β : ℝ) : Differentiable ℝ (ridge β : E → ℝ) :=
  (differentiable_id.norm_sq ℝ).const_mul _

private theorem hasFDerivAt_public_ridge (x : ι → E) (β : ℝ) (θ : E) :
    HasFDerivAt (publicPart x (ridge β))
      (innerSL ℝ (∑ i, Real.sigmoid ⟪x i, θ⟫ • x i + β • θ)) θ := by
  have h1 : ∀ i ∈ Finset.univ, HasFDerivAt (fun θ : E => Real.log (1 + Real.exp ⟪x i, θ⟫))
      (Real.sigmoid ⟪x i, θ⟫ • innerSL ℝ (x i)) θ := by
    intro i _
    have h := (((innerSL ℝ (x i)).hasFDerivAt (x := θ)).exp.const_add 1).log
      (by positivity)
    refine h.congr_fderiv ?_
    ext η
    simp only [innerSL_apply_apply, smul_apply, smul_eq_mul,
      Real.sigmoid_def, Real.exp_neg]
    have := Real.exp_pos ⟪x i, θ⟫
    field_simp
    ring
  have h2 : HasFDerivAt (ridge β : E → ℝ) (β • innerSL ℝ θ) θ := by
    refine (((hasStrictFDerivAt_norm_sq θ).hasFDerivAt).const_mul (β / 2)).congr_fderiv ?_
    ext η
    simp
    ring
  refine ((HasFDerivAt.fun_sum h1).add h2).congr_fderiv ?_
  ext η
  simp

/-- **Stability of the ridge minimiser.** Two minimisers for the linear coefficients `v` and
`v'` satisfy `β ‖a - b‖ ≤ ‖v - v'‖`. -/
theorem ridge_min_lipschitz (x : ι → E) {β : ℝ} {v v' a b : E}
    (ha : ∀ η, publicPart x (ridge β) a + ⟪v, a⟫ ≤ publicPart x (ridge β) η + ⟪v, η⟫)
    (hb : ∀ η, publicPart x (ridge β) b + ⟪v', b⟫ ≤ publicPart x (ridge β) η + ⟪v', η⟫) :
    β * ‖a - b‖ ≤ ‖v - v'‖ := by
  have key : ∀ {u c : E},
      (∀ η, publicPart x (ridge β) c + ⟪u, c⟫ ≤ publicPart x (ridge β) η + ⟪u, η⟫) → ∀ η,
      ∑ i, Real.sigmoid ⟪x i, c⟫ * ⟪x i, η⟫ + β * ⟪c, η⟫ = -⟪u, η⟫ := by
    intro u c h η
    have h1 := fderiv_publicPart_of_isMin x (differentiable_ridge β) h
    rw [(hasFDerivAt_public_ridge x β c).fderiv] at h1
    have h2 := congrArg (fun L : E →L[ℝ] ℝ => L η) h1
    simpa [sum_inner, inner_add_left, real_inner_smul_left] using h2
  have h1 := key ha (a - b)
  have h2 := key hb (a - b)
  -- the sigmoid is monotone
  have h3 : 0 ≤ ∑ i, (Real.sigmoid ⟪x i, a⟫ - Real.sigmoid ⟪x i, b⟫) * ⟪x i, a - b⟫ := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [inner_sub_right]
    rcases le_total ⟪x i, a⟫ ⟪x i, b⟫ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.sigmoid_monotone h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (Real.sigmoid_monotone h)) (sub_nonneg.mpr h)
  simp_rw [sub_mul] at h3
  rw [Finset.sum_sub_distrib] at h3
  have h4 : β * ‖a - b‖ ^ 2 ≤ ‖v - v'‖ * ‖a - b‖ := by
    have e1 : β * ‖a - b‖ ^ 2 = β * ⟪a, a - b⟫ - β * ⟪b, a - b⟫ := by
      rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
    have e2 : -⟪v - v', a - b⟫ ≤ ‖v - v'‖ * ‖a - b‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    rw [inner_sub_left] at e2
    linarith
  rcases (norm_nonneg (a - b)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ hpos
    nlinarith

variable [FiniteDimensional ℝ E]

/-- The ridge objective has a minimiser for each linear coefficient. -/
theorem exists_ridge_min (x : ι → E) {β : ℝ} (hβ : 0 < β) (v : E) :
    ∃ θ, ∀ η, publicPart x (ridge β) θ + ⟪v, θ⟫ ≤ publicPart x (ridge β) η + ⟪v, η⟫ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hc : Continuous fun θ => publicPart x (ridge β) θ + ⟪v, θ⟫ :=
    (differentiable_publicPart x (differentiable_ridge β)).continuous.add (by fun_prop)
  refine hc.exists_forall_le ?_
  -- the objective is at least `‖θ‖ (β/2 ‖θ‖ - ‖v‖)`
  have hlow : ∀ θ : E, ‖θ‖ * (β / 2 * ‖θ‖ - ‖v‖) ≤ publicPart x (ridge β) θ + ⟪v, θ⟫ := by
    intro θ
    have h1 : 0 ≤ ∑ i, Real.log (1 + Real.exp ⟪x i, θ⟫) :=
      Finset.sum_nonneg fun i _ => Real.log_nonneg (by linarith [Real.exp_pos ⟪x i, θ⟫])
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm v θ)
    unfold publicPart ridge
    nlinarith
  refine Filter.tendsto_atTop_mono hlow ?_
  have hn := tendsto_norm_cocompact_atTop (E := E)
  refine hn.atTop_mul_atTop₀ ?_
  exact Filter.tendsto_atTop_add_const_right _ _ (hn.const_mul_atTop (by positivity))

omit [FiniteDimensional ℝ E] in
/-- The minimiser of the ridge objective is unique. -/
theorem ridge_min_unique (x : ι → E) {β : ℝ} (hβ : 0 < β) (y : ι → Bool) (w a b : E)
    (ha : IsMinOn (objective x (ridge β) y w) Set.univ a)
    (hb : IsMinOn (objective x (ridge β) y w) Set.univ b) : a = b := by
  have conv : ∀ {c : E}, IsMinOn (objective x (ridge β) y w) Set.univ c → ∀ η,
      publicPart x (ridge β) c + ⟪w - labelSum x y, c⟫ ≤
        publicPart x (ridge β) η + ⟪w - labelSum x y, η⟫ := by
    intro c hc η
    have := isMinOn_iff.mp hc η (Set.mem_univ η)
    rwa [objective_eq, objective_eq] at this
  have h := ridge_min_lipschitz x (conv ha) (conv hb)
  rw [sub_self, norm_zero] at h
  have h0 : ‖a - b‖ ≤ 0 := by
    by_contra hne
    exact absurd h (not_le.mpr (mul_pos hβ (not_le.mp hne)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **The ridge logistic objective has exactly one minimiser**, for all labels and noise. -/
theorem existsUnique_ridge_min (x : ι → E) {β : ℝ} (hβ : 0 < β) (y : ι → Bool) (w : E) :
    ∃! θ, IsMinOn (objective x (ridge β) y w) Set.univ θ := by
  obtain ⟨θ, h⟩ := exists_ridge_min x hβ (w - labelSum x y)
  have hθ : IsMinOn (objective x (ridge β) y w) Set.univ θ :=
    isMinOn_iff.mpr fun η _ => by rw [objective_eq, objective_eq]; exact h η
  exact ⟨θ, hθ, fun b hb => ridge_min_unique x hβ y w b θ hb hθ⟩

variable [DecidableEq ι] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
/-- The minimiser of the ridge objective is measurable in the noise (it is Lipschitz). -/
theorem measurable_ridge_min (x : ι → E) {β : ℝ} (hβ : 0 < β) {θhat : (ι → Bool) → E → E}
    (hmin : ∀ y w, IsMinOn (objective x (ridge β) y w) Set.univ (θhat y w)) (y : ι → Bool) :
    Measurable (θhat y) := by
  refine (LipschitzWith.of_dist_le_mul (K := (β⁻¹).toNNReal) fun w w' => ?_).continuous.measurable
  have conv : ∀ u η, publicPart x (ridge β) (θhat y u) + ⟪u - labelSum x y, θhat y u⟫ ≤
      publicPart x (ridge β) η + ⟪u - labelSum x y, η⟫ := by
    intro u η
    have := isMinOn_iff.mp (hmin y u) η (Set.mem_univ η)
    rwa [objective_eq, objective_eq] at this
  have h := ridge_min_lipschitz x (conv w) (conv w')
  rw [sub_sub_sub_cancel_right] at h
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, inv_mul_eq_div,
    le_div_iff₀ hβ, mul_comm]
  exact h

omit [DecidableEq ι] in
private theorem ridge_release (σ : ℝ) (x : ι → E) {β : ℝ} (hβ : 0 < β)
    {θhat : (ι → Bool) → E → E}
    (hmin : ∀ y w, IsMinOn (objective x (ridge β) y w) Set.univ (θhat y w)) :
    ∃ g : E → E, Measurable g ∧ Function.Injective g ∧ minimiserLaw σ θhat = release σ x g :=
  minimiserLaw_eq_release σ x (differentiable_ridge β) (measurable_ridge_min x hβ hmin) hmin
    (ridge_min_unique x hβ)

/-- **Ridge logistic regression with objective perturbation: the exact GDP parameter.** Let
`0 < β` and `0 < σ`, and let `θhat y w` be the minimiser of the perturbed ridge logistic
objective (it exists and is unique by `existsUnique_ridge_min`). The released minimiser is
`μ`-GDP for the annotator of `I` if and only if `D_I / σ ≤ μ`. The strength `β` has no
effect. -/
theorem ridge_gdp_iff {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {β : ℝ} (hβ : 0 < β)
    {θhat : (ι → Bool) → E → E}
    (hmin : ∀ y w, IsMinOn (objective x (ridge β) y w) Set.univ (θhat y w)) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    DP (LabelAdj I) (Curve.gdp μ) (minimiserLaw σ θhat) ↔ signSens x I / σ ≤ μ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨g, hg, hinj, e⟩ := ridge_release σ x hβ hmin
  rw [e]
  exact release_gdp_iff hσ x I hg hinj hμ

/-- **Ridge logistic regression: the exact privacy profile.** -/
theorem ridge_approx_iff {σ : ℝ} (hσ : 0 < σ) (x : ι → E) (I : Finset ι) {β : ℝ} (hβ : 0 < β)
    {θhat : (ι → Bool) → E → E}
    (hmin : ∀ y w, IsMinOn (objective x (ridge β) y w) Set.univ (θhat y w)) {ε : ℝ}
    (hε : 0 ≤ ε) {δ : ℝ≥0∞} :
    DP (LabelAdj I) (Curve.approx ε δ) (minimiserLaw σ θhat) ↔
      deltaGauss ε (signSens x I / σ) ≤ δ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨g, hg, hinj, e⟩ := ridge_release σ x hβ hmin
  rw [e]
  exact release_approx_iff hσ x I hg hinj hε

end Ridge

/-! ### The printed noise of arXiv 2310.19733, Theorem 5.2 -/

section Printed

/-- The noise level `L sqrt (8 log (1/t) + 4 ε) / ε`. The printed noise of arXiv 2310.19733,
Theorem 5.2, is the value at `t = δ / 2`. -/
noncomputable def noiseLevel (L ε t : ℝ) : ℝ := L * √(8 * Real.log (1 / t) + 4 * ε) / ε

/-- The printed noise `L sqrt (8 log (2/δ) + 4 ε) / ε`. -/
noncomputable def printedNoise (L ε δ : ℝ) : ℝ := L * √(8 * Real.log (2 / δ) + 4 * ε) / ε

theorem printedNoise_eq (L ε δ : ℝ) : printedNoise L ε δ = noiseLevel L ε (δ / 2) := by
  rw [printedNoise, noiseLevel, one_div_div]

/-- A Gaussian tail bound: `Φ(-a) ≤ exp (-a² / 2)` for `0 ≤ a`. -/
theorem stdNormalCDF_neg_le_exp {a : ℝ} (ha : 0 ≤ a) :
    Curve.stdNormalCDF (-a) ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) := by
  have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := -a) (-a)
    (by linarith) (integrable_exp_mul_gaussianReal (-a))
  rw [mgf_id_gaussianReal, ← Real.exp_add] at h
  rw [Curve.stdNormalCDF, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  congr 1
  simp only [NNReal.coe_one]
  ring

/-- For `0 < ε` and `0 < t ≤ 1`, the parameter `μ = ε / sqrt (2 log (1/t) + ε)` gives
`δ_Gauss(ε; μ) ≤ t`. -/
theorem deltaGauss_le_of_log {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (ht1 : t ≤ 1) :
    deltaGauss ε (ε / √(2 * Real.log (1 / t) + ε)) ≤ ENNReal.ofReal t := by
  have hl : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  set a := √(2 * Real.log (1 / t))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 2 * Real.log (1 / t) := Real.sq_sqrt (by linarith)
  set r := √(2 * Real.log (1 / t) + ε)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = a ^ 2 + ε := by rw [ha2]; exact Real.sq_sqrt (by linarith)
  -- `ε / μ - μ / 2 = (a² + ε / 2) / r ≥ a`
  have hk : -ε / (ε / r) + ε / r / 2 ≤ -a := by
    have e : -ε / (ε / r) + ε / r / 2 = -((a ^ 2 + ε / 2) / r) := by
      field_simp
      nlinarith
    rw [e, neg_le_neg_iff, le_div_iff₀ hr]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hr2]
    nlinarith [sq_nonneg ε]
  calc deltaGauss ε (ε / r) ≤ Curve.stdNormalCDF (-ε / (ε / r) + ε / r / 2) := tsub_le_self
    _ ≤ Curve.stdNormalCDF (-a) := Curve.stdNormalCDF_mono hk
    _ ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) := stdNormalCDF_neg_le_exp ha
    _ = ENNReal.ofReal t := by
        congr 1
        rw [neg_div, ha2, one_div, Real.log_inv]
        ring_nf
        exact Real.exp_log ht

theorem noiseLevel_pos {L ε t : ℝ} (hL : 0 < L) (hε : 0 < ε) (ht : 0 < t) (ht1 : t ≤ 1) :
    0 < noiseLevel L ε t := by
  have hl : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  exact div_pos (mul_pos hL (Real.sqrt_pos.mpr (by linarith))) hε

/-- At sensitivity `2 L` the noise level gives the parameter of `deltaGauss_le_of_log`. -/
theorem two_mul_div_noiseLevel {L ε : ℝ} (hL : 0 < L) (t : ℝ) :
    2 * L / noiseLevel L ε t = ε / √(2 * Real.log (1 / t) + ε) := by
  have e : √(8 * Real.log (1 / t) + 4 * ε) = 2 * √(2 * Real.log (1 / t) + ε) := by
    rw [show 8 * Real.log (1 / t) + 4 * ε = 2 ^ 2 * (2 * Real.log (1 / t) + ε) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [noiseLevel, e, div_div_eq_mul_div, ← mul_assoc, mul_comm L 2,
    mul_div_mul_left _ _ (by positivity)]

/-- **A smaller noise.** For `0 < L`, `0 < ε` and `0 < δ ≤ 1`, the noise
`L sqrt (8 log (1/δ) + 4 ε) / ε` is strictly smaller than the printed noise. -/
theorem noiseLevel_lt_printedNoise {L ε δ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : noiseLevel L ε δ < printedNoise L ε δ := by
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hlt : Real.log (1 / δ) < Real.log (2 / δ) :=
    Real.log_lt_log (by positivity) (by gcongr; norm_num)
  unfold noiseLevel printedNoise
  gcongr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- At most one comparison changes its label. -/
def OneLabelAdj (y y' : ι → Bool) : Prop := ∃ i, LabelAdj {i} y y'

/-- Sufficient noise for one label, with features of norm at most `2 L`: the noise level at
`t` gives `(ε, t)`-DP for each measurable function of the perturbed statistic. -/
theorem release_approx_noiseLevel {L ε t : ℝ} (hL : 0 < L) (hε : 0 < ε) (ht : 0 < t)
    (ht1 : t ≤ 1) (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ 2 * L) {g : E → Ω} (hg : Measurable g) :
    DP OneLabelAdj (Curve.approx ε (ENNReal.ofReal t)) (release (noiseLevel L ε t) x g) := by
  have hσ := noiseLevel_pos hL hε ht ht1
  rintro y y' ⟨i, h⟩
  have h1 := release_gdp hσ x {i} hg h
  rw [signSens_singleton] at h1
  have h2 := h1.mono (Curve.gdp_mono (div_le_div_of_nonneg_right (hx i) hσ.le))
  exact (h2.approx_of_gdp (by positivity) hε.le).mono
    (Curve.approx_mono le_rfl
      ((two_mul_div_noiseLevel hL t).symm ▸ deltaGauss_le_of_log hε ht ht1))

/-- **The printed guarantee is valid, with half of the target `δ`.** For `0 < ε`,
`0 < δ ≤ 1` and features of norm at most `2 L`, the printed noise of arXiv 2310.19733,
Theorem 5.2, gives `(ε, δ/2)`-DP for the change of one label. -/
theorem printedNoise_valid {L ε δ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ 2 * L) {g : E → Ω} (hg : Measurable g) :
    DP OneLabelAdj (Curve.approx ε (ENNReal.ofReal (δ / 2)))
      (release (printedNoise L ε δ) x g) := by
  rw [printedNoise_eq]
  exact release_approx_noiseLevel hL hε (by positivity) (by linarith) x hx hg

/-- **The printed noise is valid but not the least.** For `0 < L`, `0 < ε` and `0 < δ ≤ 1` there is a
strictly smaller noise `σ'` that gives `(ε, δ)`-DP for the change of one label, for all
features of norm at most `2 L` and for each measurable function of the perturbed statistic.
The witness is `σ' = L sqrt (8 log (1/δ) + 4 ε) / ε`. -/
theorem printedNoise_not_tight {L ε δ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ σ', 0 < σ' ∧ σ' < printedNoise L ε δ ∧
      ∀ x : ι → E, (∀ i, ‖x i‖ ≤ 2 * L) → ∀ g : E → Ω, Measurable g →
        DP OneLabelAdj (Curve.approx ε (ENNReal.ofReal δ)) (release σ' x g) :=
  ⟨noiseLevel L ε δ, noiseLevel_pos hL hε hδ hδ1, noiseLevel_lt_printedNoise hL hε hδ hδ1,
    fun x hx _ hg => release_approx_noiseLevel hL hε hδ hδ1 x hx hg⟩

/-- **The exact `δ` at the printed noise is strictly smaller than the target.** At the largest
allowed feature norm `2 L`, the exact value is `δ_Gauss(ε; 2 L / σ) ≤ δ / 2 < δ`. -/
theorem deltaGauss_printedNoise_lt {L ε δ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    deltaGauss ε (2 * L / printedNoise L ε δ) ≤ ENNReal.ofReal (δ / 2) ∧
      deltaGauss ε (2 * L / printedNoise L ε δ) < ENNReal.ofReal δ := by
  have h : deltaGauss ε (2 * L / printedNoise L ε δ) ≤ ENNReal.ofReal (δ / 2) := by
    rw [printedNoise_eq, two_mul_div_noiseLevel hL]
    exact deltaGauss_le_of_log hε (by positivity) (by linarith)
  exact ⟨h, h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith))⟩

end Printed

end LabelObjective

end DPLean
