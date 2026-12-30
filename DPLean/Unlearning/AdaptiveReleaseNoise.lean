import DPLean.Core.GDPTest
import DPLean.Core.Training

/-!
# Adaptive Gaussian release noise with residual bounds only

For any finite horizon `T`, write `R = ∑ t, r t ^ 2`. The positive caps `V` for the
scalar sign experiments are precisely those with `R ≤ μ ^ 2 * V`, for nonnegative
radii and `μ ≥ 0`. Independent noise attains equality when `R > 0` and `μ > 0`.
With all radii zero every positive cap works, including at `μ = 0`.

## Choices and interpretation (not in Lean)

| Choice | Interpretation |
| --- | --- |
| Adjacency | Fixed data. Compare approximate updates with retraining on the same retained records. The requests are fixed, except in `requestRelease`, where both runs use the same request policy. |
| Observer | The observer sees all `T` scalar releases in order. |
| Sampling | No record sampling. There is one independent standard normal innovation per release. |
| Residuals | Each time has its own interval. There is no restriction on increments. |
| Rules | A predictable shift and scale can use preceding releases and requests. Only the scale may use the current sign in the predictable extension. |
| Variance | The pointwise cap bounds conditional variance for predictable rules. |
| Construction | On a fixed path use zero shift and fresh Gaussian noise of variance `V` at every time. |

## Statements

All theorems below use `T : ℕ`, real scalar coordinates and `V > 0`.
`SignedReleases b r μ` has arbitrary real vectors `b,r`, a probability law `P s` for
every Boolean sign vector and one probability law `Q`. For each sign assignment
the shift `d` and positive scale `a` are measurable in the transcript. Changing just
sign `t` leaves `d t` unchanged. Subtracting the baseline, shift and signed radius
and dividing by the scale sends `P s` to the product of standard normal laws.
The certificate is `Q S ≤ Curve.gdp μ (P s S)` for every measurable event.
Not in Lean: for `μ < 0` and `T > 0` no such family exists, so the bounds for
real `μ` have content for `μ ≥ 0` only.

* `adaptiveReleaseLower` gives `R ≤ μ ^ 2 * V` for such a family, for real `μ`,
  when each scale also ignores the current sign and every squared scale is at most
  `V`. Neither rule needs to be predictable in the transcript here. Without
  predictability the cap bounds a normalizing factor, not a conditional variance.
* `independentRelease` gives both GDP directions between product laws with means
  `b + u` and `b` and common variance `V` for every fixed path with `|u t| ≤ r t`,
  `μ ≥ 0` and `R ≤ μ ^ 2 * V`.
* `adaptiveReleaseCap_iff` characterizes existence of a family meeting the conditions
  of `adaptiveReleaseLower` by that inequality for `μ ≥ 0` and every `r t ≥ 0`.
* `predictableReleaseLower` gives the same bound for `SignedReleases` with `μ ≥ 0`,
  both rules determined by earlier coordinates for fixed signs, and squared scales
  at most `V`. The scale may depend on all signs.
* `meanScaleReleaseLower` gives the bound under the sign restrictions of
  `adaptiveReleaseLower` for real `μ` when each squared scale is integrable under
  `Q` with mean at most `V`. It needs no pointwise cap. This mean is not the marginal
  variance of a release. Not in Lean: if the squared scale is also the conditional
  variance of release `t` under `Q` given the past, then the marginal variance under
  `Q` is this mean plus the variance of the conditional mean. In that case a cap on
  the marginal variance under `Q` implies the hypothesis.
* `requestRelease` gives one GDP direction, `Indist (Curve.gdp μ)`, between the
  transcripts of two measurable mean rules whose gap at every state is bounded by
  `r t` at request count `t`, with `μ ≥ 0`, `R ≤ μ ^ 2 * V` and independent Gaussian
  noise of variance `V`. The hypotheses are symmetric, so exchanging the two rules
  gives the other direction. The means can depend on earlier outputs. The noise
  variance and the radii cannot. Each run starts from zero and records its outputs
  in order.

## Proof

A unit linear form in the innovations has standard normal law. The GDP bounds
on its tails give integrability and a mean at most `μ` under `Q`. Weighting by
the negative signed radii gives a mean at most `√R * μ`. Pairing signs separately
at each time leaves the sum of squared radii divided by the respective scales.
The tangent inequality for the reciprocal square root gives the mean scale result.
For predictable rules one can add independent Gaussian variables to the test.
Conditioning on the other coordinates in reverse time order preserves the product
law. Integrating out those variables replaces each denominator by `√V`.
The independent construction uses a Euclidean Gaussian shift. The request result
uses `runStages_indist_gdp`.

## Prior work and scope (not in Lean)

This is a case of the question in Section 6 of *Minimax Gaussian Mechanisms for
Continual Machine Unlearning*, arXiv:2610.11628v1. The question asks for the optimal
variance when the covariance can adapt to deleted records and earlier releases.
This file treats only the residual class `U₀`, for scalar releases. Proposition 3.5
includes variances chosen from past outputs under the sufficient path budget. For
singleton deletions and the class `U₀`, Proposition 4.5 gives the fixed covariance
optimum for marginal variance under the paper's assumptions on the data and deletion
cap. We take the radii as given. These results leave
both propositions intact. The adaptive lower bound follows easily from the
sign averaging argument of Proposition 4.5 with a Gaussian test in place of the
quadratic form. We did not find this adaptive statement in the search of
30 December 2026. A public page of open problems lists a question on adaptive
covariance for this paper, so an answer can appear elsewhere.
The importance of this case is medium at most.

Not in Lean: the paper's general marginal variance criterion, vector releases, bounds
for residual increments, their intersection with level bounds, and verification of any
fitting algorithm. The increment cases stay open here. The paper's adaptive gain of
order `(log M)²` for `M` singleton requests, on some data sequences with set based
bounds, belongs to those cases.

Numerical, not in Lean: take `μ = 1` and `r(m) = m²` for cumulative record count
`m`, with arbitrary unit scale. These are illustrative values outside the paper's
experiments. For two hospital patients with one and two records, independent
noise on the known paths needs peak variance 82 for the smaller batch followed
by the larger and 97 for the reverse order. One joint release needs 81 and
three single record releases need 98. With increment bounds `2m − 1`, random
walk noise improves on independent noise. The independent and random walk
peak variances are 98 and 81 for 3 requests, and 25,333 and 10,000 for 10.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.AdaptiveReleaseNoise

variable {T : ℕ} {μ V : ℝ} {b r : Fin T → ℝ}

section Tests

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → ℝ}

private theorem releaseLayer (Q : Measure Ω) (hf : Measurable f) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂Q = ∫⁻ t in Set.Ioi 0, Q {y | t < f y} := by
  have e := lintegral_eq_lintegral_meas_lt (f := fun y => max (f y) 0) Q
    (Filter.Eventually.of_forall fun _ => le_max_right _ _) (hf.max measurable_const).aemeasurable
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] at e
  rw [e]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp [lt_max_iff, not_lt.mpr (Set.mem_Ioi.mp ht).le]

private theorem releaseTail (m t : ℝ) :
    gaussianReal m 1 {x | t < x} = Curve.stdNormalCDF (-t + m) := by
  have he : gaussianReal m 1 = (gaussianReal 0 1).map (· + m) := by
    rw [gaussianReal_map_add_const, zero_add]
  have hset : (· + m) ⁻¹' {x | t < x} = (Set.Iic (t - m))ᶜ := by
    ext x
    simp [sub_lt_iff_lt_add]
  rw [he, Measure.map_apply (measurable_add_const m)
    (show MeasurableSet {x | t < x} from measurableSet_Ioi), hset,
    prob_compl_eq_one_sub measurableSet_Iic, show -t + m = -(t - m) by ring,
    Curve.stdNormalCDF_neg]
  rfl

private theorem releaseParts (hf : Measurable f) (hl : P.map f = gaussianReal 0 1)
    (h : Indist (Curve.gdp μ) P Q) :
    (∫⁻ z, ENNReal.ofReal z ∂gaussianReal (-μ) 1) ≤ (∫⁻ y, ENNReal.ofReal (f y) ∂Q) ∧
    (∫⁻ y, ENNReal.ofReal (f y) ∂Q) ≤ ∫⁻ z, ENNReal.ofReal z ∂gaussianReal μ 1 := by
  rw [releaseLayer _ measurable_id', releaseLayer Q hf, releaseLayer _ measurable_id']
  have ht (t : ℝ) : P {y | t < f y} = Curve.stdNormalCDF (-t) := by
    change P (f ⁻¹' {x | t < x}) = _
    rw [← Measure.map_apply hf (show MeasurableSet {x | t < x} from measurableSet_Ioi),
      hl, releaseTail, add_zero]
  constructor
  · apply lintegral_mono
    intro t
    have e := h.gdp_neg_le (measurableSet_lt (measurable_const (a := t)) hf)
    rw [ht, Curve.gdp_stdNormalCDF] at e
    exact (releaseTail (-μ) t).le.trans e
  · apply lintegral_mono
    intro t
    have e := h (measurableSet_lt (measurable_const (a := t)) hf)
    rw [ht, Curve.gdp_stdNormalCDF] at e
    exact e.trans (releaseTail μ t).ge

private theorem releaseMean (hf : Measurable f) (hl : P.map f = gaussianReal 0 1)
    (h : Indist (Curve.gdp μ) P Q) :
    Integrable f Q ∧ (∫ y, f y ∂Q) ≤ μ := by
  have hn : P.map (fun y => -f y) = gaussianReal 0 1 := by
    rw [show (fun y => -f y) = Neg.neg ∘ f from rfl, ← Measure.map_map measurable_neg hf,
      hl, gaussianReal_map_neg, neg_zero]
  have hp := (releaseParts hf hl h).2
  obtain ⟨hlow, hneg⟩ := releaseParts hf.neg hn h
  have hi : Integrable (fun x => x) (gaussianReal μ 1) := IsGaussian.integrable_id
  have fin := hi.lintegral_lt_top
  have part {g : Ω → ℝ} (hg : Measurable g)
      (he : (∫⁻ y, ENNReal.ofReal (g y) ∂Q) ≤ ∫⁻ z, ENNReal.ofReal z ∂gaussianReal μ 1) :
      Integrable (fun y => max (g y) 0) Q := by
    apply (lintegral_ofReal_ne_top_iff_integrable (f := fun y => max (g y) 0)
      (hg.max measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => le_max_right _ _)).mp
    simpa [ENNReal.ofReal_max] using (he.trans_lt fin).ne
  have hfi : Integrable f Q := by
    have he : (fun y => max (f y) 0) - (fun y => max (-f y) 0) = f := by
      funext y
      exact max_zero_sub_max_neg_zero_eq_self _
    rw [← he]
    exact (part hf hp).sub (part hf.neg hneg)
  refine ⟨hfi, ?_⟩
  have hmean := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  have he : (∫⁻ z, ENNReal.ofReal (-z) ∂gaussianReal μ 1) =
      ∫⁻ z, ENNReal.ofReal z ∂gaussianReal (-μ) 1 := by
    rw [← gaussianReal_map_neg, lintegral_map (by fun_prop) (by fun_prop)]
  rw [integral_id_gaussianReal, he] at hmean
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi]
  exact (sub_le_sub (ENNReal.toReal_mono fin.ne hp)
    (ENNReal.toReal_mono (hneg.trans_lt fin).ne hlow)).trans hmean.ge

private theorem releaseUnit (c : Fin T → ℝ) (hc : ∑ t, c t ^ 2 = 1) :
    (Measure.pi fun _ : Fin T => gaussianReal 0 1).map (fun x => ∑ t, c t * x t) =
      gaussianReal 0 1 := by
  let ν := fun t => gaussianReal 0 (NNReal.mk (c t ^ 2) (sq_nonneg _))
  have : ∀ t, IsProbabilityMeasure (ν t) := by intro t; unfold ν; infer_instance
  have hp := measurePreserving_pi (fun _ => gaussianReal 0 1) ν (f := fun t x => c t * x)
    (fun t => ⟨by fun_prop, by simp [ν, gaussianReal_map_const_mul]⟩)
  rw [show (fun x : Fin T → ℝ => ∑ t, c t * x t) =
      (fun z => ∑ t, z t) ∘ (fun x t => c t * x t) from rfl,
    ← Measure.map_map (by fun_prop) hp.measurable, hp.map_eq]
  apply Measure.ext_of_charFun
  rw [charFun_map_sum_pi_eq_prod]
  ext u
  simp only [ν, Finset.prod_apply, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have hc' : (∑ i, (c i : ℂ) ^ 2) = 1 := by exact_mod_cast hc
  simp [← Finset.sum_div, ← Finset.sum_mul, hc']

private theorem releaseScore (c : Fin T → ℝ) (z : Ω → Fin T → ℝ)
    (hz : Measurable z) (hl : P.map z = Measure.pi (fun _ => gaussianReal 0 1))
    (h : Indist (Curve.gdp μ) P Q) {R : ℝ} (hR : 0 < R) (hc : ∑ t, c t ^ 2 = R) :
    Integrable (fun y => ∑ t, c t * z y t) Q ∧
      (∫ y, ∑ t, c t * z y t ∂Q) ≤ Real.sqrt R * μ := by
  let L := fun x : Fin T → ℝ => ∑ t, (c t / Real.sqrt R) * x t
  have hu : ∑ t, (c t / Real.sqrt R) ^ 2 = 1 := by
    simp_rw [div_pow, ← Finset.sum_div, Real.sq_sqrt hR.le, hc, div_self hR.ne']
  have hL : Measurable L := by unfold L; fun_prop
  have hm : P.map (L ∘ z) = gaussianReal 0 1 := by
    rw [← Measure.map_map hL hz, hl]
    exact releaseUnit _ hu
  have he : (fun y => ∑ t, c t * z y t) = fun y => Real.sqrt R * (L ∘ z) y := by
    funext y
    simp only [Function.comp_apply, L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hs := (Real.sqrt_pos.2 hR).ne'
    field_simp
  obtain ⟨hi, he'⟩ := releaseMean (hL.comp hz) hm h
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg _)

end Tests

/-- A Boolean selects one of the two endpoints of a residual interval. -/
def releaseSign (i : Bool) : ℝ := if i then 1 else -1

/-- Change just the sign at time `t`. -/
def toggleRelease (t : Fin T) (s : Fin T → Bool) : Fin T → Bool :=
  fun j => if j = t then !(s j) else s j

private theorem toggleTwice (t : Fin T) : Function.Involutive (toggleRelease t) := by
  intro s
  funext j
  by_cases h : j = t <;> simp [toggleRelease, h]

/-- The standardized errors of a transcript under a given sign assignment. -/
noncomputable def releaseInnovation (b r : Fin T → ℝ)
    (d a : Fin T → (Fin T → Bool) → (Fin T → ℝ) → ℝ)
    (s : Fin T → Bool) (y : Fin T → ℝ) (t : Fin T) : ℝ :=
  (y t - b t - d t s y - releaseSign (s t) * r t) / a t s y

/-- One law per sign assignment and a common reference law. The shift is unchanged by
the current sign flip. The scale restriction is specified in each theorem. -/
structure SignedReleases (b r : Fin T → ℝ) (μ : ℝ) where
  P : (Fin T → Bool) → Measure (Fin T → ℝ)
  Q : Measure (Fin T → ℝ)
  [probP : ∀ s, IsProbabilityMeasure (P s)]
  [probQ : IsProbabilityMeasure Q]
  d : Fin T → (Fin T → Bool) → (Fin T → ℝ) → ℝ
  a : Fin T → (Fin T → Bool) → (Fin T → ℝ) → ℝ
  md : ∀ t s, Measurable (d t s)
  ma : ∀ t s, Measurable (a t s)
  pos : ∀ t s y, 0 < a t s y
  blind : ∀ t s y, d t (toggleRelease t s) y = d t s y
  innov : ∀ s, (P s).map (releaseInnovation b r d a s) =
    Measure.pi (fun _ => gaussianReal 0 1)
  cert : ∀ s, Indist (Curve.gdp μ) (P s) Q

attribute [instance] SignedReleases.probP SignedReleases.probQ

private theorem releaseCancellation (F : SignedReleases b r μ)
    (w : Fin T → (Fin T → Bool) → (Fin T → ℝ) → ℝ)
    (hw : ∀ t s y, w t (toggleRelease t s) y = w t s y) (y : Fin T → ℝ) :
    (∑ s, ∑ t, -(releaseSign (s t) * r t) *
      ((y t - b t - F.d t s y - releaseSign (s t) * r t) / w t s y)) =
    ∑ s, ∑ t, r t ^ 2 / w t s y := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun s t => r t ^ 2 / w t s y)]
  refine Finset.sum_congr rfl fun t _ => ?_
  let g := fun s : Fin T → Bool =>
    -(releaseSign (s t) * r t) * ((y t - b t - F.d t s y) / w t s y)
  have hz : (∑ s, g s) = 0 := by
    have e : (∑ s, g (toggleRelease t s)) = ∑ s, g s :=
      Equiv.sum_comp (toggleTwice t).toPerm g
    have he (s : Fin T → Bool) : g (toggleRelease t s) = -g s := by
      simp only [g, F.blind, hw]
      cases hs : s t <;> simp [releaseSign, toggleRelease, hs]
    simp_rw [he, Finset.sum_neg_distrib] at e
    linarith
  rw [← zero_add (∑ s, r t ^ 2 / w t s y), ← hz, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases hs : s t <;> simp only [g, hs, releaseSign, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem releaseBudget (hV : 0 < V) {R : ℝ} (hR : 0 < R)
    (hle : R / Real.sqrt V ≤ Real.sqrt R * μ) : R ≤ μ ^ 2 * V := by
  have hs := Real.sqrt_pos.2 hV
  have hr := Real.sqrt_pos.2 hR
  have he := (div_le_iff₀ hs).mp hle
  rw [mul_assoc] at he
  have h := le_of_mul_le_mul_left ((Real.mul_self_sqrt hR.le).le.trans he) hr
  simpa [mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hV.le] using pow_le_pow_left₀ hr.le h 2

private theorem releaseComparison (Q : Measure (Fin T → ℝ)) [IsProbabilityMeasure Q]
    (G : (Fin T → Bool) → (Fin T → ℝ) → ℝ)
    (hV : 0 < V) (hR : 0 < ∑ t, r t ^ 2)
    (hG : ∀ s, Integrable (G s) Q ∧ (∫ y, G s y ∂Q) ≤ Real.sqrt (∑ t, r t ^ 2) * μ)
    (hpt : ∀ y, (∑ _s : Fin T → Bool, (∑ t, r t ^ 2) / Real.sqrt V) ≤ ∑ s, G s y) :
    ∑ t, r t ^ 2 ≤ μ ^ 2 * V := by
  have h := integral_mono (μ := Q) (integrable_const _)
    (integrable_finsetSum _ fun s _ => (hG s).1) hpt
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun s _ => (hG s).1] at h
  have he := h.trans (Finset.sum_le_sum (fun s _ => (hG s).2))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  exact releaseBudget hV hR (le_of_mul_le_mul_left he (by positivity))

private theorem releaseWeights (r : Fin T → ℝ) (s : Fin T → Bool) :
    ∑ t, (-(releaseSign (s t) * r t)) ^ 2 = ∑ t, r t ^ 2 := by
  refine Finset.sum_congr rfl fun t _ => ?_
  cases hs : s t <;> simp [releaseSign]

private theorem measurableInnovation (F : SignedReleases b r μ) (s : Fin T → Bool) :
    Measurable (releaseInnovation b r F.d F.a s) := by
  refine measurable_pi_iff.mpr fun t => ?_
  exact (((measurable_pi_apply t).sub_const (b t) |>.sub (F.md t s)).sub_const
    (releaseSign (s t) * r t)).div (F.ma t s)

/-- For scalar releases with positive scales and a positive variance cap, the
one direction `Q S ≤ gdp μ (P_s S)` suffices. The sign flip leaves the shift and
scale unchanged. The proof allows arbitrary real radii and real μ.
Not in Lean: for predictable rules the innovation hypothesis expresses the
conditional Gaussian law. The proof needs only the joint law of the innovations. -/
theorem adaptiveReleaseLower (F : SignedReleases b r μ) (hV : 0 < V)
    (ha : ∀ t s y, F.a t (toggleRelease t s) y = F.a t s y)
    (cap : ∀ t s y, F.a t s y ^ 2 ≤ V) :
    ∑ t, r t ^ 2 ≤ μ ^ 2 * V := by
  by_cases hR : 0 < ∑ t, r t ^ 2
  · let G := fun s y => ∑ t, -(releaseSign (s t) * r t) * releaseInnovation b r F.d F.a s y t
    refine releaseComparison F.Q G hV hR (fun s => releaseScore _ _
      (measurableInnovation F s) (F.innov s) (F.cert s) hR (releaseWeights r s)) ?_
    intro y
    refine le_trans ?_ (releaseCancellation F F.a ha y).ge
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun t _ => div_le_div_of_nonneg_left (sq_nonneg _) (F.pos t s y) ?_
    exact Real.le_sqrt_of_sq_le (cap t s y)
  · exact (le_of_not_gt hR).trans (by positivity)

/-- Independent real Gaussian releases with the given means and common variance.
The cap theorems use positive `V`. -/
noncomputable def independentLaw (m : Fin T → ℝ) (V : ℝ) : Measure (Fin T → ℝ) :=
  Measure.pi fun t => gaussianReal (m t) V.toNNReal

private theorem releaseCoordinates (m : Fin T → ℝ) (hV : 0 < V) :
    (isoGaussian (EuclideanSpace ℝ (Fin T)) (Real.sqrt V)).map
      (fun x t => x t + m t) = independentLaw m V := by
  rw [isoGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine (measurePreserving_pi (fun _ => gaussianReal 0 1)
    (fun t => gaussianReal (m t) V.toNNReal) (f := fun t x => Real.sqrt V * x + m t)
    (fun t => ⟨by fun_prop, ?_⟩)).map_eq
  rw [show (fun x => Real.sqrt V * x + m t) = (· + m t) ∘ (Real.sqrt V * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
  congr 1
  ext
  simp [Real.sq_sqrt hV.le, Real.toNNReal_of_nonneg hV.le]

/-- On a fixed path of any finite length, every real residual vector in the
specified intervals satisfies the two directions of GDP under independent
Gaussian noise of positive variance `V` when the squared budget holds. -/
theorem independentRelease (b r u : Fin T → ℝ) (hμ : 0 ≤ μ) (hV : 0 < V)
    (hu : ∀ t, |u t| ≤ r t) (hcost : ∑ t, r t ^ 2 ≤ μ ^ 2 * V) :
    SymIndist (Curve.gdp μ) (independentLaw (b + u) V) (independentLaw b V) := by
  let v : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 u
  have hs : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  have hnorm : ‖v‖ / Real.sqrt V ≤ μ := by
    rw [div_le_iff₀ hs, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hV.le]
    exact le_trans (Finset.sum_le_sum fun t _ => by
      simpa [Real.norm_eq_abs, v] using pow_le_pow_left₀ (abs_nonneg (u t)) (hu t) 2) hcost
  have h := (((isoGaussian_isGDPNoise hs).shift v).mono (Curve.gdp_mono hnorm)).map
    (show Measurable (fun x : EuclideanSpace ℝ (Fin T) => fun t => x t + b t) by fun_prop)
  rw [releaseCoordinates b hV, Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun x : EuclideanSpace ℝ (Fin T) => fun t => x t + b t) ∘ (· + v)) =
      (fun x t => x t + (b + u) t) by
        funext x t; change x t + u t + b t = x t + (b t + u t); ring,
    releaseCoordinates (b + u) hV] at h
  unfold independentLaw at h ⊢
  exact ⟨h.gdp_symm, h⟩

private theorem independentStandard (m : Fin T → ℝ) (hV : 0 < V) :
    (independentLaw m V).map (fun y t => (y t - m t) / Real.sqrt V) =
    Measure.pi (fun _ => gaussianReal 0 1) := by
  refine (measurePreserving_pi (fun t => gaussianReal (m t) V.toNNReal)
    (fun _ => gaussianReal 0 1) (f := fun t x => (x - m t) / Real.sqrt V)
    (fun t => ⟨by fun_prop, ?_⟩)).map_eq
  rw [show (fun x => (x - m t) / Real.sqrt V) = (· / Real.sqrt V) ∘ (· - m t) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
    gaussianReal_map_div_const]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hV.le, Real.toNNReal_of_nonneg hV.le, hV.ne']

/-- Characterization of all positive caps for a fixed path and nonnegative
radii and GDP parameter. The witness uses independent releases. This includes
zero budget and zero radii without division by the budget. -/
theorem adaptiveReleaseCap_iff (b r : Fin T → ℝ) (hr : ∀ t, 0 ≤ r t)
    (hμ : 0 ≤ μ) (hV : 0 < V) :
    (∃ F : SignedReleases b r μ, (∀ t s y, F.a t (toggleRelease t s) y = F.a t s y) ∧
      ∀ t s y, F.a t s y ^ 2 ≤ V) ↔ ∑ t, r t ^ 2 ≤ μ ^ 2 * V := by
  constructor
  · rintro ⟨F, ha, cap⟩
    exact adaptiveReleaseLower F hV ha cap
  intro hcost
  let u := fun (s : Fin T → Bool) t => releaseSign (s t) * r t
  have hu (s : Fin T → Bool) (t : Fin T) : |u s t| ≤ r t := by
    cases hs : s t <;> simp [u, hs, releaseSign, abs_of_nonneg (hr t)]
  have hi (s : Fin T → Bool) :
      (independentLaw (b + u s) V).map
        (releaseInnovation b r (fun _ _ _ => 0) (fun _ _ _ => Real.sqrt V) s) =
      Measure.pi (fun _ => gaussianReal 0 1) := by
    convert independentStandard (b + u s) hV using 2
    funext y t
    simp [releaseInnovation, u, sub_sub]
  let F : SignedReleases b r μ :=
    { P := fun s => independentLaw (b + u s) V
      Q := independentLaw b V
      probP := by intro s; unfold independentLaw; infer_instance
      probQ := by unfold independentLaw; infer_instance
      d := fun _ _ _ => 0
      a := fun _ _ _ => Real.sqrt V
      md := fun _ _ => measurable_const
      ma := fun _ _ => measurable_const
      pos := fun _ _ _ => Real.sqrt_pos.2 hV
      blind := fun _ _ _ => rfl
      innov := hi
      cert := fun s => (independentRelease b r (u s) hμ hV (hu s) hcost).1 }
  exact ⟨F, fun _ _ _ => rfl, fun _ _ _ => (Real.sq_sqrt hV.le).le⟩

/-! ## Predictable scales with access to the signs -/

/-- Both rules at time `t` depend on the transcript only through times before `t`. -/
def ReleasePredictable (F : SignedReleases b r μ) : Prop :=
  ∀ t s y y', (∀ j, j < t → y j = y' j) →
    F.d t s y = F.d t s y' ∧ F.a t s y = F.a t s y'

private theorem recoverReleases (F : SignedReleases b r μ) (hp : ReleasePredictable F)
    (s : Fin T → Bool) (n : ℕ) :
    ∃ Y : (Fin T → ℝ) → Fin T → ℝ, Measurable Y ∧
      (∀ t z z', (∀ j, j < t → z j = z' j) → ∀ j, j < t → Y z j = Y z' j) ∧
      ∀ y i, i.val < n → Y (releaseInnovation b r F.d F.a s y) i = y i := by
  induction n with
  | zero => exact ⟨fun _ => 0, measurable_const, fun _ _ _ _ _ _ => rfl,
      fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨Y, hm, he, hi⟩ := ih
    refine ⟨fun z i => b i + F.d i s (Y z) + releaseSign (s i) * r i + F.a i s (Y z) * z i,
      measurable_pi_iff.mpr (fun i => ?_), ?_, ?_⟩
    · exact ((measurable_const.add ((F.md i s).comp hm)).add_const _).add
        (((F.ma i s).comp hm).mul (measurable_pi_apply i))
    · intro t z z' h j hj
      obtain ⟨hd, ha⟩ := hp j s (Y z) (Y z') (fun i hi => he t z z' h i (hi.trans hj))
      simp only [hd, ha, h j hj]
    · intro y i h
      obtain ⟨hd, ha⟩ := hp i s (Y (releaseInnovation b r F.d F.a s y)) y
        (fun j hj => hi y j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ h)))
      dsimp only
      rw [hd, ha, releaseInnovation, mul_div_cancel₀ _ (F.pos i s y).ne']
      ring

private theorem addReleaseRandomness (hμ : 0 ≤ μ)
    {P Q : Measure (Fin T → ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : Indist (Curve.gdp μ) P Q) (ν : Measure (Fin T → ℝ)) [IsProbabilityMeasure ν] :
    Indist (Curve.gdp μ) (P.prod ν) (Q.prod ν) := by
  have h' := (gdp_composes μ 0).comp P Q (Kernel.const _ ν) (Kernel.const _ ν)
    h (fun _ => by rw [Curve.gdp_zero]; exact Indist.refl _)
  simpa [Measure.compProd_const, Real.sqrt_sq hμ] using h'

private noncomputable def blendRelease (k : ℝ) (p : ℝ × ℝ) : ℝ :=
  k * p.1 + Real.sqrt (1 - k ^ 2) * p.2

private theorem blendNormal {k : ℝ} (hk : k ^ 2 ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (blendRelease k) =
      gaussianReal 0 1 := by
  have he : blendRelease k = (fun p : ℝ × ℝ => p.1 + p.2) ∘
      Prod.map (k * ·) (Real.sqrt (1 - k ^ 2) * ·) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  change Measure.conv _ _ = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt (sub_nonneg.mpr hk)]

private noncomputable def blendPath (K : Fin T → (Fin T → ℝ) → ℝ) (S : Finset (Fin T))
    (x : Fin T → ℝ × ℝ) (i : Fin T) : ℝ :=
  if i ∈ S then blendRelease (K i (fun j => (x j).1)) (x i) else (x i).1

private theorem measurableBlendPath {K : Fin T → (Fin T → ℝ) → ℝ}
    (hm : ∀ i, Measurable (K i)) (S : Finset (Fin T)) : Measurable (blendPath K S) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i ∈ S <;> simp only [blendPath, h, ↓reduceIte, blendRelease] <;> fun_prop

private theorem blendLaw {K : Fin T → (Fin T → ℝ) → ℝ}
    (hm : ∀ i, Measurable (K i)) (hk : ∀ i z, (K i z) ^ 2 ≤ 1)
    (ha : ∀ i z z', (∀ j, j < i → z j = z' j) → K i z = K i z')
    (S : Finset (Fin T)) :
    (Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1)).map (blendPath K S) =
      Measure.pi fun _ => gaussianReal 0 1 := by
  induction S using Finset.induction_on_max with
  | empty =>
    simp only [show blendPath K ∅ = fun x i => (x i).1 by funext x i; simp [blendPath]]
    exact (measurePreserving_pi _ _ (f := fun _ => Prod.fst)
      (fun _ => ⟨measurable_fst, by simp⟩)).map_eq
  | insert t S ht ih =>
    have hn : t ∉ S := fun h => lt_irrefl _ (ht t h)
    refine Eq.trans ?_ ih
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf (measurableBlendPath hm _), lintegral_map hf (measurableBlendPath hm _)]
    apply lintegral_eq_of_lmarginal_eq {t}
      (hf.comp (measurableBlendPath hm _)) (hf.comp (measurableBlendPath hm _))
    rw [lmarginal_singleton, lmarginal_singleton]
    funext x
    let k := K t (fun i => (x i).1)
    let g := Function.update (blendPath K S x) t
    have hg : Measurable g := measurable_update _
    have hprev (i : Fin T) (hi : i ≤ t) (p : ℝ × ℝ) :
        K i (fun j => (Function.update x t p j).1) = K i (fun j => (x j).1) := by
      apply ha
      intro j hj
      rw [Function.update_of_ne (hj.trans_le hi).ne]
    have he (p : ℝ × ℝ) :
        blendPath K (insert t S) (Function.update x t p) = g (blendRelease k p) ∧
        blendPath K S (Function.update x t p) = g p.1 := by
      constructor <;> funext i <;> by_cases hi : i = t
      · subst i
        simp [blendPath, g, k, hprev t le_rfl]
      · by_cases h : i ∈ S
        · simp [blendPath, g, hi, h, hprev i (ht i h).le]
        · simp [blendPath, g, hi, h]
      · subst i
        simp [blendPath, g, hn]
      · by_cases h : i ∈ S
        · simp [blendPath, g, hi, h, hprev i (ht i h).le]
        · simp [blendPath, g, hi, h]
    have hmap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (blendRelease k) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst := by
      rw [blendNormal (hk t _), Measure.map_fst_prod, measure_univ, one_smul]
    have hme : Measurable (blendRelease k) := by unfold blendRelease; fun_prop
    have e := congrArg (fun ν => ∫⁻ z, (f ∘ g) z ∂ν) hmap
    rw [lintegral_map (hf.comp hg) hme, lintegral_map (hf.comp hg) measurable_fst] at e
    simpa only [Function.comp_apply, fun p => (he p).1, fun p => (he p).2] using e

private theorem blendTransfer {K : Fin T → (Fin T → ℝ) → ℝ}
    (hm : ∀ i, Measurable (K i)) (hk : ∀ i z, (K i z) ^ 2 ≤ 1)
    (ha : ∀ i z z', (∀ j, j < i → z j = z' j) → K i z = K i z')
    {P : Measure (Fin T → ℝ)} [IsProbabilityMeasure P]
    {z : (Fin T → ℝ) → Fin T → ℝ} (hz : Measurable z)
    (hl : P.map z = Measure.pi (fun _ => gaussianReal 0 1)) :
    (P.prod (Measure.pi fun _ : Fin T => gaussianReal 0 1)).map
      (fun p t => blendRelease (K t (z p.1)) (z p.1 t, p.2 t)) =
      Measure.pi (fun _ => gaussianReal 0 1) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin T)
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin T)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)).symm
  have hfun : (fun p : (Fin T → ℝ) × (Fin T → ℝ) => fun t =>
      blendRelease (K t (z p.1)) (z p.1 t, p.2 t)) =
      blendPath K Finset.univ ∘ e.symm ∘ Prod.map z id := by
    funext p t
    simp only [Function.comp_apply, blendPath, Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hfun, ← Measure.map_map (measurableBlendPath hm _) (e.symm.measurable.comp
    (hz.prodMap measurable_id)), ← Measure.map_map e.symm.measurable (hz.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hz measurable_id, Measure.map_id, hl]
  unfold e
  rw [he.map_eq, blendLaw hm hk ha]

private theorem blendAverage (c k x : Fin T → ℝ) :
    (∫ w, ∑ t, c t * blendRelease (k t) (x t, w t)
      ∂Measure.pi (fun _ : Fin T => gaussianReal 0 1)) = ∑ t, c t * (k t * x t) := by
  let ν := Measure.pi (fun _ : Fin T => gaussianReal 0 1)
  have hp (t : Fin T) : MeasurePreserving (fun w => w t) ν (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) t
  have hi (t : Fin T) : Integrable (fun w => w t) ν :=
    (hp t).integrable_comp_of_integrable IsGaussian.integrable_id
  have hz (t : Fin T) : (∫ w, w t ∂ν) = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← (hp t).map_eq,
      integral_map (hp t).aemeasurable (by fun_prop)]
  simp only [blendRelease]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_const_mul, integral_add (integrable_const (k t * x t)) ((hi t).const_mul _),
      integral_const, integral_const_mul, hz, probReal_univ, one_smul, mul_zero, add_zero]
  · exact fun t _ => ((integrable_const (k t * x t)).add ((hi t).const_mul _)).const_mul _

private theorem predictableScore (F : SignedReleases b r μ) (hp : ReleasePredictable F)
    (hμ : 0 ≤ μ) (hV : 0 < V) (cap : ∀ t s y, F.a t s y ^ 2 ≤ V)
    (s : Fin T → Bool) (c : Fin T → ℝ) (hc : ∑ t, c t ^ 2 = ∑ t, r t ^ 2)
    (hR : 0 < ∑ t, r t ^ 2) :
    let G := fun y : Fin T → ℝ => ∑ t, c t *
      ((y t - b t - F.d t s y - releaseSign (s t) * r t) / Real.sqrt V)
    Integrable G F.Q ∧ (∫ y, G y ∂F.Q) ≤ Real.sqrt (∑ t, r t ^ 2) * μ := by
  obtain ⟨Y, hY, he, hi⟩ := recoverReleases F hp s T
  let z := releaseInnovation b r F.d F.a s
  have hz : Measurable z := measurableInnovation F s
  have hy (y) : Y (z y) = y := funext fun i => hi y i i.isLt
  let K := fun i x => F.a i s (Y x) / Real.sqrt V
  have hm (i) : Measurable (K i) := ((F.ma i s).comp hY).div_const _
  have hk (i x) : (K i x) ^ 2 ≤ 1 := by
    unfold K
    rw [div_pow, Real.sq_sqrt hV.le, div_le_iff₀ hV, one_mul]
    exact cap _ _ _
  have ha (i : Fin T) (x x' : Fin T → ℝ) (h : ∀ j, j < i → x j = x' j) : K i x = K i x' :=
    congrArg (· / Real.sqrt V) (hp i s (Y x) (Y x') (he i x x' h)).2
  let ν := Measure.pi (fun _ : Fin T => gaussianReal 0 1)
  let W := fun p : (Fin T → ℝ) × (Fin T → ℝ) =>
    fun t => blendRelease (K t (z p.1)) (z p.1 t, p.2 t)
  have hW : Measurable W := by unfold W blendRelease; fun_prop
  have hl : ((F.P s).prod ν).map W = ν := blendTransfer hm hk ha hz (F.innov s)
  obtain ⟨hI, hE⟩ := releaseScore c W hW hl
    (addReleaseRandomness hμ (F.cert s) ν) hR hc
  rw [integral_prod _ hI] at hE
  have hA (y : Fin T → ℝ) :
      (∫ w, ∑ t, c t * W (y, w) t ∂ν) =
      ∑ t, c t * ((y t - b t - F.d t s y - releaseSign (s t) * r t) / Real.sqrt V) := by
    refine (blendAverage c (fun t => K t (z y)) (z y)).trans ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [K, hy]
    have hne := (F.pos t s y).ne'
    unfold z releaseInnovation
    field_simp
  have hJ := hI.integral_prod_left
  simp_rw [hA] at hJ hE
  exact ⟨hJ, hE⟩

/-- For predictable scalar rules and nonnegative μ the scale may use every sign.
Only the shift must be unchanged by a flip of the current sign. The positive
variance cap holds at every history and sign assignment. -/
theorem predictableReleaseLower (F : SignedReleases b r μ) (hp : ReleasePredictable F)
    (hμ : 0 ≤ μ) (hV : 0 < V) (cap : ∀ t s y, F.a t s y ^ 2 ≤ V) :
    ∑ t, r t ^ 2 ≤ μ ^ 2 * V := by
  by_cases hR : 0 < ∑ t, r t ^ 2
  · let G := fun (s : Fin T → Bool) (y : Fin T → ℝ) => ∑ t, -(releaseSign (s t) * r t) *
      ((y t - b t - F.d t s y - releaseSign (s t) * r t) / Real.sqrt V)
    refine releaseComparison F.Q G hV hR
      (fun s => predictableScore F hp hμ hV cap s _ (releaseWeights r s) hR) ?_
    intro y
    simp_rw [Finset.sum_div]
    exact (releaseCancellation F (fun _ _ _ => Real.sqrt V) (fun _ _ _ => rfl) y).ge
  · exact (le_of_not_gt hR).trans (by positivity)

/-! ## A bound on the mean squared scale -/

private theorem scaleTangent (w : ℝ) {a : ℝ} (ha : 0 < a) (hV : 0 < V) :
    w ^ 2 / Real.sqrt V ≤ w ^ 2 / a +
      (w ^ 2 / (2 * Real.sqrt V ^ 3)) * (a ^ 2 - V) := by
  have hs := Real.sqrt_pos.2 hV
  have he : V = Real.sqrt V ^ 2 := (Real.sq_sqrt hV.le).symm
  conv_rhs => rhs; rhs; rhs; rw [he]
  field_simp
  nlinarith only [show 0 ≤ w ^ 2 * (a - Real.sqrt V) ^ 2 * (a + 2 * Real.sqrt V) by positivity]

/-- For scales unchanged by the current sign flip, integrability and a bound
on the mean of each squared scale under the reference law suffice. -/
theorem meanScaleReleaseLower (F : SignedReleases b r μ) (hV : 0 < V)
    (ha : ∀ t s y, F.a t (toggleRelease t s) y = F.a t s y)
    (hi : ∀ t s, Integrable (fun y => F.a t s y ^ 2) F.Q)
    (cap : ∀ t s, (∫ y, F.a t s y ^ 2 ∂F.Q) ≤ V) :
    ∑ t, r t ^ 2 ≤ μ ^ 2 * V := by
  by_cases hR : 0 < ∑ t, r t ^ 2
  case neg => exact (le_of_not_gt hR).trans (by positivity)
  let w := fun t => r t ^ 2 / (2 * Real.sqrt V ^ 3)
  let C := fun s y => ∑ t, w t * (F.a t s y ^ 2 - V)
  let G := fun s y => ∑ t, -(releaseSign (s t) * r t) * releaseInnovation b r F.d F.a s y t
  have hC (s) : Integrable (C s) F.Q ∧ (∫ y, C s y ∂F.Q) ≤ 0 := by
    have h (t) : Integrable (fun y => w t * (F.a t s y ^ 2 - V)) F.Q :=
      ((hi t s).sub (integrable_const V)).const_mul (w t)
    refine ⟨integrable_finsetSum _ (fun t _ => h t), ?_⟩
    unfold C
    rw [integral_finsetSum _ (fun t _ => h t)]
    refine Finset.sum_nonpos fun t _ => ?_
    rw [integral_const_mul, integral_sub (hi t s) (integrable_const V),
      integral_const, probReal_univ, one_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (by unfold w; positivity) (sub_nonpos.mpr (cap t s))
  refine releaseComparison F.Q (fun s y => G s y + C s y) hV hR ?_ ?_
  · intro s
    have hG : Integrable (G s) F.Q ∧ (∫ y, G s y ∂F.Q) ≤ Real.sqrt (∑ t, r t ^ 2) * μ :=
      releaseScore _ _ (measurableInnovation F s) (F.innov s) (F.cert s) hR (releaseWeights r s)
    refine ⟨hG.1.add (hC s).1, ?_⟩
    rw [integral_add hG.1 (hC s).1]
    exact (add_le_of_nonpos_right (hC s).2).trans hG.2
  · intro y
    have he : (∑ s, G s y) = ∑ s, ∑ t, r t ^ 2 / F.a t s y :=
      releaseCancellation F F.a ha y
    rw [Finset.sum_add_distrib, he, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    unfold C
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => scaleTangent (r t) (F.pos t s y) hV

/-! ## Adaptive requests with a radius for each request count -/

/-- Starting with zeroes, write one noisy scalar in each successive coordinate.
The query sees the stored transcript, with zeroes in the unused positions. -/
noncomputable def requestLaw (V : ℝ) (m : Fin T → (Fin T → ℝ) → ℝ) :
    Measure (Fin T → ℝ) :=
  runStages (Measure.dirac 0) (List.ofFn fun t =>
    noisyStep (gaussianReal 0 V.toNNReal) (fun y f => f y)
      (fun p => Function.update p.1 t p.2) (m t))

/-- Two measurable mean rules can select requests using their own past releases.
For every common state their gap at time `t` must be at most the fixed `r t`.
Positive independent noise variance and the squared budget give transcript GDP. -/
theorem requestRelease (m n : Fin T → (Fin T → ℝ) → ℝ) (r : Fin T → ℝ)
    (hm : ∀ t, Measurable (m t)) (hn : ∀ t, Measurable (n t))
    (hgap : ∀ t y, |m t y - n t y| ≤ r t)
    (hμ : 0 ≤ μ) (hV : 0 < V) (hcost : ∑ t, r t ^ 2 ≤ μ ^ 2 * V) :
    Indist (Curve.gdp μ) (requestLaw V m) (requestLaw V n) := by
  have hs := Real.sqrt_pos.2 hV
  have hnoise : IsGDPNoise (gaussianReal 0 V.toNNReal) (Real.sqrt V) := by
    have hs' : 0 < NNReal.sqrt V.toNNReal := by positivity
    simpa [Real.toNNReal_of_nonneg hV.le] using gaussianReal_isGDPNoise _ hs'.ne'
  let N := ShiftNoise.ofGDP _ _ hs hnoise
  have : SFinite N.ν := by change SFinite (gaussianReal 0 V.toNNReal); infer_instance
  let q := fun (y : Fin T → ℝ) (f : (Fin T → ℝ) → ℝ) => f y
  let upd := fun t (p : (Fin T → ℝ) × ℝ) => Function.update p.1 t p.2
  have hu (t : Fin T) (f : (Fin T → ℝ) → ℝ) (hf : Measurable f) :
      Measurable (fun p : (Fin T → ℝ) × ℝ => upd t (p.1, q p.1 f + p.2)) :=
    measurable_update'.comp (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd))
  let st (t : Fin T) : Stage (Fin T → ℝ) gdpFam :=
    { κ := noisyStep (gaussianReal 0 V.toNNReal) q (upd t) (m t)
      η := noisyStep (gaussianReal 0 V.toNNReal) q (upd t) (n t)
      θ := ⟨r t / Real.sqrt V, div_nonneg ((abs_nonneg _).trans (hgap t 0)) hs.le⟩
      markov_κ := noisyStep_isMarkovKernel _ _ _ _ (hu t _ (hm t))
      markov_η := noisyStep_isMarkovKernel _ _ _ _ (hu t _ (hn t))
      indist := fun y => noisyStep_indist N q (upd t) (hu t _ (hm t)) (hu t _ (hn t))
        (ω := y) (Δ := r t) (by simpa [q, Real.norm_eq_abs] using hgap t y) }
  have h0 : Indist (Curve.gdp ((0 : ℝ≥0) : ℝ)) (Measure.dirac (0 : Fin T → ℝ))
      (Measure.dirac 0) := by
    rw [NNReal.coe_zero, Curve.gdp_zero]
    exact Indist.refl _
  have h := runStages_indist_gdp (List.ofFn st) h0
  simp only [List.map_ofFn, NNReal.coe_zero, zero_pow two_ne_zero, zero_add, List.sum_ofFn] at h
  refine h.mono (Curve.gdp_mono ?_)
  change Real.sqrt (∑ t, (r t / Real.sqrt V) ^ 2) ≤ μ
  simp_rw [div_pow, Real.sq_sqrt hV.le, ← Finset.sum_div]
  exact Real.sqrt_le_iff.mpr ⟨hμ, (div_le_iff₀ hV).mpr hcost⟩

end DPLean.AdaptiveReleaseNoise
