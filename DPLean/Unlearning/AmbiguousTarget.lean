import DPLean.Core.GaussianProfile
import DPLean.OneDirection.ImpliedGDP

/-!
# One release for several possible retraining laws

## Interpretation (not in Lean)

Certified removal compares the released model with the model retrained without
the deleted records. Different data sets can give the same observations to a
removal procedure. The procedure then has one output law, but each of these
feasible data sets has its own retraining law. The one output law must be close
to all of them.

| Choice | Meaning |
| :--- | :--- |
| Adjacency | Compare the common release with each feasible retraining law. |
| Observer | A test of any measurable event in the released weights. |
| Sampling | One draw from a probability law. No sampling of records is assumed. |
| Certificate | `SymIndist` requires both event inequalities with the same parameters. |
| Construction | Uniform sampling on a finite target set, or a symmetric density on ℝ. |

## Point masses

Assume measurable singletons and a probability law L. For any real ε and
δ in ℝ≥0∞ the lower bounds use only `Indist (Curve.approx ε δ) (Measure.dirac w) L`
at each target w: L(S) ≤ exp(ε) · 1[w ∈ S] + δ for every event S. The complement
of {w} then has L-mass at most δ. This is one of the two directions of `SymIndist`.

* `finiteTargetBound` gives δ ≥ 1 − 1/N for a nonempty finite set of N points.
  `finiteTargetReal` gives the real inequality for δ ≠ ⊤.
  For ε ≥ 0, `uniformTargets` and `leastPointSlack` give attainment in both
  directions and the least δ over all probability laws.
* `infiniteTargetBound` gives δ ≥ 1 for any infinite target set by taking
  arbitrarily large finite subsets. `exampleOneBound` needs only the points
  (c + 2, 1) in ℝ × ℝ for every real c in [1, 3].

## Source and scope (not in Lean)

In arXiv:2612.40003v1, equation (16) uses one law for all feasible data sets,
ε ≥ 0 and 0 ≤ δ < 1. Example 1 and Theorem 1 use least squares with a single
ReLU neuron, n ≥ 162k records and a forget set of k records. By Theorem 1 the
fitted weights, the forget set, the Hessian at these weights and the initial
n − 2k records agree. We take the retrained weights (c + 2, 1) for c in [1, 3]
from Theorem 1 as given. We do not prove the network calculation. These are
theoretical parameters, not experimental settings.

Proposition 3 takes a point mass at the retrained weights as the retraining law.
It assumes a uniform upper bound B on squared prediction gaps on forget samples.
The weights (0, 1) and (5, 1) give a gap of 10 there, so B ≥ 100. The printed
consequence δ ≥ 25/B is valid and 25/B ≤ 1/4. For the same point masses
`exampleOneBound` gives the larger bound δ ≥ 1. So for Example 1 with these
point masses no pair with ε ≥ 0 and 0 ≤ δ < 1 satisfies equation (16). This says
nothing about retraining laws with noise, which equation (16) also allows.

## Unit variance on the real line

This section is a separate model. It is not a statement about the paper, which
has no Gaussian retraining law and no interval of Gaussian means. Here a
retraining law is N(m, 1): a scalar weight m with added noise of variance one.
Below, φ and Φ are the density and the distribution function of N(0, 1).

For a > 0 and any real e, `gaussianTargetBound` uses two directed comparisons,
L(S) ≤ exp(e) · N(−a, 1)(S) + δ and N(a, 1)(S) ≤ exp(e) · L(S) + δ, and chains
them through L, which can be any measure.
Reflection and translation give the pair with means
0 and −2a. The profile bound is `deltaGauss (2 * e) (2 * a) ≤ (exp e + 1) * δ`.

Write E = exp e and D = `radiusSlack e a`. By `radiusSlack_eq`, D is the
profile at (2e, 2a) divided by 1 + E. For attainment assume a > 0, e ≥ a² and

* `lowerMass e a` = (1 + 2a φ(0) − 2D)/E ≤ 1,
* 1 ≤ `upperMass e a` = 2(E Φ(−a) + D).

These numbers are the masses of the two extreme choices below, so the conditions
say that a mixture has mass one. In a numerical search (not in Lean) both
conditions held at every tested pair with e ≥ a² > 0. This is not proved here, so
they stay as hypotheses. At e = 3 and a = 1 both conditions are proved
(`lowerMass_three_one`, `upperMass_three_one`), and `leastIntervalSlack_three_one`
states the least δ for that pair with no further hypothesis.

`commonDensity_eq` gives the formula. In the centre the density mixes
φ(max(|x| − a, 0))/E and E φ(|x| + a). Outside |x| ≤ e/a the two choices
agree. Each directed excess is bounded by one tail of mass D.
`commonLaw_probability` and `endpointCertificate` give a probability law
and both comparisons at ±a. `leastEndpointSlack` gives the least δ.
For |m| ≤ a, `intervalCertificate` gives both comparisons with N(m, 1).
Reflection pairs points whose sum is m + a for m ≥ 0. The density decreases
weakly in |x|, so each paired excess is bounded by the corresponding pair at a.
Symmetry covers m ≤ 0. `leastIntervalSlack` gives the same least δ for the interval.

## Numerical observations (not in Lean)

At e = 3 and a = 0.75 the least δ is about 7.9061e-6. The release N(0, 1), a unit
Gaussian at the midpoint, needs δ about 2.25289e-5. For δ = 1e-5 and a = 0.75
the least e is about 2.960 with the common density and 3.147 with N(0, 1).
The two mass conditions alone do not give the interval conclusion. At e = 5 and
a = 2.5 they hold, but e < a² = 6.25. There D is about 0.00412697, while two
disjoint events for the means 2.15 and 2.5, compared with the mean −2.5, show
that every release for the interval needs δ of at least about 0.00415008.
No general claim about necessity of the individual conditions is proved.

## Prior work (not in Lean)

The point mass argument is partly known. Theorem 3.1 of arXiv:2610.10519v1 has
the same packing idea: one forget set, N data sets with equal or close fitted
models, and N separated retraining targets. It bounds the parameter ε of a
two-sided Rényi guarantee from below, with a leading term log N, and assumes
utility on empty requests. It does not state a bound on δ in an (ε, δ) guarantee.
Chaining is a known group privacy technique. The Gaussian profile is from
*Improving the Gaussian Mechanism for Differential Privacy: Analytical
Calibration and Optimal Denoising* (arXiv:1805.06530).
We did not find the point mass consequence for Example 1 or the common
Gaussian interval density in the search of 30 December 2026.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace DPLean.AmbiguousTarget

section Points

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {L : Measure Ω} [IsProbabilityMeasure L] {ε : ℝ} {δ : ℝ≥0∞}

private theorem massNeeded {w : Ω} (h : Indist (Curve.approx ε δ) (Measure.dirac w) L) :
    1 - δ ≤ L {w} := by
  have hS := h (measurableSet_singleton w).compl
  rw [Curve.approx_apply, prob_compl_eq_one_sub (measurableSet_singleton w)] at hS
  rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp : w ∉ ({w} : Set Ω)ᶜ),
    mul_zero, zero_add] at hS
  exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp hS)

private theorem commonMassBound (T : Finset Ω) (hT : T.Nonempty)
    (h : ∀ w ∈ T, Indist (Curve.approx ε δ) (Measure.dirac w) L) :
    1 - δ ≤ (T.card : ℝ≥0∞)⁻¹ := by
  have hn : (T.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl (by simp)), mul_comm]
  calc
    _ = ∑ _w ∈ T, (1 - δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ T, L {w} := Finset.sum_le_sum fun w hw => massNeeded (h w hw)
    _ ≤ 1 := by rw [sum_measure_singleton]; exact prob_le_one

theorem finiteTargetBound (T : Finset Ω) (hT : T.Nonempty)
    (h : ∀ w ∈ T, Indist (Curve.approx ε δ) (Measure.dirac w) L) :
    1 - (T.card : ℝ≥0∞)⁻¹ ≤ δ :=
  tsub_le_iff_left.mpr (tsub_le_iff_right.mp (commonMassBound T hT h))

theorem finiteTargetReal (T : Finset Ω) (hT : T.Nonempty) (hδ : δ ≠ ⊤)
    (h : ∀ w ∈ T, Indist (Curve.approx ε δ) (Measure.dirac w) L) :
    1 - 1 / (T.card : ℝ) ≤ δ.toReal := by
  have hc : 1 ≤ (T.card : ℝ≥0∞) := by exact_mod_cast hT.card_pos
  have hb := ENNReal.toReal_mono hδ (finiteTargetBound T hT h)
  rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hc) ENNReal.one_ne_top] at hb
  simpa [one_div] using hb

theorem uniformTargets (T : Finset Ω) (hT : T.Nonempty) (hε : 0 ≤ ε) {w : Ω} (hw : w ∈ T) :
    SymIndist (Curve.approx ε (1 - (T.card : ℝ≥0∞)⁻¹)) (Measure.dirac w) (uniformOn ↑T) := by
  classical
  have := isProbabilityMeasure_uniformOn T.finite_toSet (Finset.coe_nonempty.mpr hT)
  have hmass : uniformOn (↑T : Set Ω) {w} = (T.card : ℝ≥0∞)⁻¹ := by
    rw [← Finset.coe_singleton, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hw)]
    simp
  apply SymIndist.mono _ (Curve.approx_mono hε le_rfl)
  rw [SymIndist, indist_approx_iff, indist_approx_iff]
  simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul, ← hmass]
  constructor
  · intro S _
    by_cases h : w ∈ S
    · rw [Measure.dirac_apply_of_mem h]
      exact prob_le_one.trans le_self_add
    · refine le_trans (measure_mono (show S ⊆ ({w} : Set Ω)ᶜ from
        Set.subset_compl_singleton_iff.mpr h)) ?_
      rw [prob_compl_eq_one_sub (measurableSet_singleton w)]
      exact le_add_self
  · intro S _
    by_cases h : w ∈ S
    · rw [Measure.dirac_apply_of_mem h]
      calc
        _ = uniformOn (↑T : Set Ω) {w} + (1 - uniformOn (↑T : Set Ω) {w}) :=
          (add_tsub_cancel_of_le prob_le_one).symm
        _ ≤ _ := add_le_add (measure_mono (Set.singleton_subset_iff.mpr h)) le_rfl
    · rw [Measure.dirac_apply, Set.indicator_of_notMem h]
      exact bot_le

theorem leastPointSlack (T : Finset Ω) (hT : T.Nonempty) (hε : 0 ≤ ε) :
    IsLeast {d | ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∀ w ∈ T, SymIndist (Curve.approx ε d) (Measure.dirac w) P}
      (1 - (T.card : ℝ≥0∞)⁻¹) := by
  refine ⟨⟨uniformOn ↑T, isProbabilityMeasure_uniformOn T.finite_toSet
    (Finset.coe_nonempty.mpr hT), fun _ hw => uniformTargets T hT hε hw⟩, ?_⟩
  rintro d ⟨P, hP, h⟩
  exact finiteTargetBound (L := P) (ε := ε) T hT fun w hw => (h w hw).1

theorem infiniteTargetBound {T : Set Ω} (hT : T.Infinite)
    (h : ∀ w ∈ T, Indist (Curve.approx ε δ) (Measure.dirac w) L) : 1 ≤ δ := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne')
  obtain ⟨F, hF, hcard⟩ := hT.exists_subset_card_eq (n + 1)
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hb := commonMassBound (L := L) (ε := ε) (δ := δ) F hne fun w hw => h w (hF hw)
  rw [hcard] at hb
  have hc := ENNReal.inv_le_inv.mpr hb
  rw [inv_inv] at hc
  exact hn.not_ge (le_trans (by exact_mod_cast Nat.le_succ n) hc)

end Points

theorem exampleOneBound {L : Measure (ℝ × ℝ)} [IsProbabilityMeasure L] {ε : ℝ} {δ : ℝ≥0∞}
    (h : ∀ c ∈ Set.Icc (1 : ℝ) 3,
      Indist (Curve.approx ε δ) (Measure.dirac (c + 2, 1)) L) : 1 ≤ δ := by
  have hinj : Function.Injective (fun c : ℝ => (c + 2, (1 : ℝ))) := by
    intro c d he
    exact add_right_cancel (congrArg Prod.fst he)
  apply infiniteTargetBound (ε := ε) (L := L)
    ((Set.Icc_infinite (by norm_num : (1 : ℝ) < 3)).image hinj.injOn)
  rintro _ ⟨c, hc, rfl⟩
  exact h c hc

theorem gaussianTargetBound {L : Measure ℝ} {a e : ℝ} {δ : ℝ≥0∞} (ha : 0 < a)
    (h₁ : Indist (Curve.approx e δ) (gaussianReal (-a) 1) L)
    (h₂ : Indist (Curve.approx e δ) L (gaussianReal a 1)) :
    deltaGauss (2 * e) (2 * a) ≤ (ENNReal.ofReal (Real.exp e) + 1) * δ := by
  have h := ((h₁.trans h₂).map (measurable_neg : Measurable fun x : ℝ => -x)).map
    (measurable_sub_const a)
  rw [gaussianReal_map_neg, gaussianReal_map_neg, neg_neg, gaussianReal_map_sub_const,
    gaussianReal_map_sub_const, sub_self, show -a - a = -(2 * a) by ring,
    Curve.approx_mul_approx, ← two_mul] at h
  rw [add_mul, one_mul]
  exact (deltaGauss_exact (by positivity : 0 < 2 * a) _ _).mp h

open Set Real

/-- The slack D as a real number: the Gaussian profile at (2e, 2a) divided by 1 + exp e. -/
def radiusSlack (e a : ℝ) : ℝ :=
  (deltaGauss (2 * e) (2 * a)).toReal / (1 + exp e)

def lowerMass (e a : ℝ) : ℝ := (1 + 2 * a * phi 0 - 2 * radiusSlack e a) / exp e

def upperMass (e a : ℝ) : ℝ := 2 * (exp e * Phi (-a) + radiusSlack e a)

def mixWeight (e a : ℝ) : ℝ := (upperMass e a - 1) / (upperMass e a - lowerMass e a)

/-- For a ≥ 0 this is the upper envelope over |m| ≤ a of the densities of N(m, 1).
The value at -a is the lower envelope of the same family. -/
def radialEnvelope (a x : ℝ) : ℝ := phi (max (|x| - a) 0)

private lemma shiftPhi (m x : ℝ) : gaussianPDFReal m 1 x = phi (x - m) := by
  simp [phi, gaussianPDFReal]

private lemma reflectedPDF (m x : ℝ) :
    gaussianPDFReal m 1 (-x) = gaussianPDFReal (-m) 1 x := by
  rw [shiftPhi, shiftPhi, show -x - m = -(x - -m) by ring, phi_neg]

private lemma tailIntegral (m t : ℝ) : ∫ x in Ioi t, gaussianPDFReal m 1 x = Phi (m - t) := by
  rw [← gaussianReal_real_Ioi, measureReal_def, gaussianReal_apply_eq_integral m one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun x _ => gaussianPDFReal_nonneg m 1 x)]

private lemma reflectIntegrable {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable fun x => f (-x) :=
  (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hf

private lemma envelopeIntegral (m : ℝ) :
    Integrable (radialEnvelope m) ∧
      (∫ x, radialEnvelope m x) = 2 * max m 0 * phi 0 + 2 * Phi (m - max m 0) := by
  let b := max m 0
  have hb : 0 ≤ b := le_max_right _ _
  let f := (Ioi b).indicator (gaussianPDFReal m 1)
  let g := (Icc (-b) b).indicator (fun _ => phi (max (-m) 0))
  have hf : Integrable f := (integrable_gaussianPDFReal _ _).indicator measurableSet_Ioi
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hsum : radialEnvelope m = fun x => g x + (f x + f (-x)) := by
    funext x
    unfold radialEnvelope g f
    rcases lt_or_ge b x with hx | hx
    · rw [indicator_of_notMem (show x ∉ Icc (-b) b from fun h => hx.not_ge h.2),
        indicator_of_mem (show x ∈ Ioi b from hx),
        indicator_of_notMem (show -x ∉ Ioi b from not_lt.mpr (show -x ≤ b by linarith)),
        zero_add, add_zero, shiftPhi, abs_of_nonneg (by linarith : 0 ≤ x),
        max_eq_left (sub_nonneg.mpr ((le_max_left m 0).trans hx.le))]
    rcases lt_or_ge b (-x) with h | h
    · rw [indicator_of_notMem (show x ∉ Icc (-b) b from fun h' => by linarith [h'.1]),
        indicator_of_notMem (show x ∉ Ioi b from not_lt.mpr hx),
        indicator_of_mem (show -x ∈ Ioi b from h), zero_add, zero_add, shiftPhi,
        abs_of_nonpos (by linarith : x ≤ 0),
        max_eq_left (sub_nonneg.mpr ((le_max_left m 0).trans h.le))]
    rw [indicator_of_mem (show x ∈ Icc (-b) b from ⟨by linarith, hx⟩),
      indicator_of_notMem (show x ∉ Ioi b from not_lt.mpr hx),
      indicator_of_notMem (show -x ∉ Ioi b from not_lt.mpr h), add_zero, add_zero]
    by_cases hm : 0 ≤ m
    · have hb' : b = m := max_eq_left hm
      rw [max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)),
        max_eq_right (neg_nonpos.mpr hm)]
    · have hb' : b = 0 := max_eq_right (le_of_not_ge hm)
      have hx' : x = 0 := by linarith
      subst x
      rw [abs_zero, zero_sub]
  rw [hsum]
  have hf₂ : Integrable (fun x => f x + f (-x)) := hf.add (reflectIntegrable hf)
  refine ⟨hg.add hf₂, ?_⟩
  rw [integral_add hg hf₂, integral_add hf (reflectIntegrable hf),
    integral_neg_eq_self f volume]
  change (∫ x, g x) + ((∫ x, f x) + ∫ x, f x) = _
  unfold g f
  rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioi,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ b - -b), tailIntegral]
  unfold b
  rcases le_total 0 m with hm | hm
  · rw [max_eq_right (neg_nonpos.mpr hm)]
    ring
  · rw [max_eq_right hm]
    ring

private def tailPart (e a : ℝ) : ℝ → ℝ :=
  (Ioi (e / a)).indicator fun x =>
    (gaussianPDFReal a 1 x - exp (2 * e) * gaussianPDFReal (-a) 1 x) / (1 + exp e)

private lemma tailTotal {a : ℝ} (ha : 0 < a) (e : ℝ) :
    Integrable (tailPart e a) ∧ (∫ x, tailPart e a x) = radiusSlack e a := by
  have hi := integrable_gaussianPDFReal a 1
  have hj := (integrable_gaussianPDFReal (-a) 1).const_mul (exp (2 * e))
  refine ⟨((hi.sub hj).div_const _).indicator measurableSet_Ioi, ?_⟩
  rw [tailPart, integral_indicator measurableSet_Ioi, integral_div,
    integral_sub hi.integrableOn hj.integrableOn, integral_const_mul, tailIntegral, tailIntegral,
    radiusSlack, ← ofReal_gaussCall (by positivity : 0 < 2 * a),
    ENNReal.toReal_ofReal (gaussCall_nonneg _ _), gaussCall_eq (by positivity : 0 < 2 * a)]
  rw [show -(2 * e) / (2 * a) + 2 * a / 2 = a - e / a by field_simp; ring,
      show -(2 * e) / (2 * a) - 2 * a / 2 = -a - e / a by field_simp; ring]

private lemma weightFacts {e a : ℝ} (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) :
    0 ≤ mixWeight e a ∧ mixWeight e a ≤ 1 ∧
      mixWeight e a * lowerMass e a + (1 - mixWeight e a) * upperMass e a = 1 := by
  unfold mixWeight
  rcases (hl.trans hu).eq_or_lt with h | h
  · have he : upperMass e a = 1 := le_antisymm (h ▸ hl) hu
    simp [h, he]
  have hd := sub_pos.mpr h
  refine ⟨div_nonneg (sub_nonneg.mpr hu) hd.le, (div_le_one hd).mpr (by linarith), ?_⟩
  field_simp
  ring

private def lowWing (e a x : ℝ) : ℝ :=
  (radialEnvelope a x - (tailPart e a x + tailPart e a (-x))) / exp e

private def highWing (e a x : ℝ) : ℝ :=
  exp e * radialEnvelope (-a) x + (tailPart e a x + tailPart e a (-x))

/-- A mixture of two choices. For 0 < a and a² ≤ e they agree where |x| > e / a. Under the
two mass conditions the coefficient gives total mass one. -/
def commonDensity (e a x : ℝ) : ℝ :=
  mixWeight e a * lowWing e a x + (1 - mixWeight e a) * highWing e a x

def commonLaw (e a : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (commonDensity e a x)

private lemma tailPair {a : ℝ} (ha : 0 < a) (e : ℝ) :
    Integrable (fun x => tailPart e a x + tailPart e a (-x)) ∧
      (∫ x, tailPart e a x + tailPart e a (-x)) = 2 * radiusSlack e a := by
  obtain ⟨hi, hm⟩ := tailTotal ha e
  refine ⟨hi.add (reflectIntegrable hi), ?_⟩
  rw [integral_add hi (reflectIntegrable hi), integral_neg_eq_self (tailPart e a) volume, hm,
    two_mul]

theorem densityMass {a e : ℝ} (ha : 0 < a)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) :
    Integrable (commonDensity e a) ∧ (∫ x, commonDensity e a x) = 1 := by
  obtain ⟨hi, hI⟩ := envelopeIntegral a
  obtain ⟨hj, hJ⟩ := envelopeIntegral (-a)
  obtain ⟨ht, hT⟩ := tailPair ha e
  have hf : Integrable (lowWing e a) := (hi.sub ht).div_const _
  have hg : Integrable (highWing e a) := (hj.const_mul _).add ht
  have hF : (∫ x, lowWing e a x) = lowerMass e a := by
    have hz : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith
    unfold lowWing
    rw [integral_div, integral_sub hi ht, hT, hI, max_eq_left ha.le, sub_self, hz, lowerMass]
    ring
  have hG : (∫ x, highWing e a x) = upperMass e a := by
    unfold highWing
    rw [integral_add (hj.const_mul _) ht, integral_const_mul, hT, hJ,
      max_eq_right (neg_nonpos.mpr ha.le), sub_zero, upperMass]
    ring
  refine ⟨(hf.const_mul _).add (hg.const_mul _), ?_⟩
  unfold commonDensity
  rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul,
    hF, hG]
  exact (weightFacts hl hu).2.2

private lemma envelopeAnti {m x y : ℝ} (h : |x| ≤ |y|) :
    radialEnvelope m y ≤ radialEnvelope m x := by
  rw [radialEnvelope, radialEnvelope, phi_eq, phi_eq]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have hs : max (|x| - m) 0 ^ 2 ≤ max (|y| - m) 0 ^ 2 := by
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right h m) le_rfl) 2
  linarith

theorem densityEven (e a x : ℝ) : commonDensity e a (-x) = commonDensity e a x := by
  simp only [commonDensity, lowWing, highWing, radialEnvelope, abs_neg, neg_neg,
    add_comm (tailPart e a (-x)) (tailPart e a x)]

private lemma rightEnvelope {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    radialEnvelope (-a) x = gaussianPDFReal (-a) 1 x ∧
    gaussianPDFReal (-a) 1 x ≤ gaussianPDFReal a 1 x ∧
    gaussianPDFReal a 1 x ≤ radialEnvelope a x := by
  rw [radialEnvelope, radialEnvelope, abs_of_nonneg hx, shiftPhi, shiftPhi,
    max_eq_left (by linarith : 0 ≤ x - -a)]
  refine ⟨rfl, ?_, ?_⟩
  · rw [phi_eq, phi_eq]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    nlinarith
  · rcases le_total a x with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
    rw [max_eq_right (sub_nonpos.mpr h), phi_eq, phi_eq]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    nlinarith [sq_nonneg (x - a)]

private lemma centreRatio {a e x : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hx : 0 ≤ x) (ht : x ≤ e / a) :
    radialEnvelope a x ≤ exp e * (exp e * radialEnvelope (-a) x) := by
  have hxa := (le_div_iff₀ ha).mp ht
  rw [radialEnvelope, radialEnvelope, abs_of_nonneg hx,
    max_eq_left (by linarith : 0 ≤ x - -a), phi_eq, phi_eq,
    ← mul_assoc, ← exp_add, mul_left_comm (exp (e + e)), ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rcases le_total a x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith
  rw [max_eq_right (sub_nonpos.mpr h)]
  nlinarith [pow_le_pow_left₀ hx h 2]

private lemma positiveTail {a e x : ℝ} (ha : 0 < a) (ht : e / a < x) :
    exp e * (exp e * gaussianPDFReal (-a) 1 x) ≤ gaussianPDFReal a 1 x := by
  have hxa := (div_lt_iff₀ ha).mp ht
  rw [shiftPhi, shiftPhi, phi_eq, phi_eq, ← mul_assoc, ← exp_add,
    mul_left_comm (exp (e + e)), ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  nlinarith

private def balance (e a x : ℝ) : ℝ :=
  (radialEnvelope a x + exp e * radialEnvelope (-a) x) / (1 + exp e)

private lemma cutoffLe {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e) : a ≤ e / a :=
  (le_div_iff₀ ha).mpr (by rwa [← sq])

private lemma tailBalance {a e x : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (ht : e / a < x) :
    radialEnvelope a x = gaussianPDFReal a 1 x ∧
    0 ≤ tailPart e a x ∧
    lowWing e a x = balance e a x ∧ highWing e a x = balance e a x := by
  have hax := (cutoffLe ha he).trans ht.le
  have hx := ha.le.trans hax
  have hv := (rightEnvelope ha hx).1
  have hp : radialEnvelope a x = gaussianPDFReal a 1 x := by
    rw [radialEnvelope, shiftPhi, abs_of_nonneg hx, max_eq_left (sub_nonneg.mpr hax)]
  have ht' : -x ∉ Ioi (e / a) := not_lt.mpr ((neg_nonpos.mpr hx).trans
    (ha.le.trans (cutoffLe ha he)))
  have hn : tailPart e a (-x) = 0 := indicator_of_notMem ht' _
  have hd : tailPart e a x =
      (gaussianPDFReal a 1 x - exp e * (exp e * gaussianPDFReal (-a) 1 x)) / (1 + exp e) := by
    rw [tailPart, indicator_of_mem (show x ∈ Ioi (e / a) from ht), two_mul, exp_add, mul_assoc]
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [hd]
    exact div_nonneg (sub_nonneg.mpr (positiveTail ha ht)) (by positivity)
  · rw [lowWing, balance, hp, hv, hn, hd]
    field_simp
    ring
  · rw [highWing, balance, hp, hv, hn, hd]
    field_simp
    ring

private lemma wingOrder {a e x : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e) (hx : 0 ≤ x) :
    lowWing e a x = min (radialEnvelope a x / exp e) (balance e a x) ∧
    highWing e a x = max (exp e * radialEnvelope (-a) x) (balance e a x) := by
  have hE := exp_pos e
  have hneg : tailPart e a (-x) = 0 :=
    indicator_of_notMem (show -x ∉ Ioi (e / a) from not_lt.mpr ((neg_nonpos.mpr hx).trans
      (ha.le.trans (cutoffLe ha he)))) _
  rcases le_or_gt x (e / a) with ht | ht
  · have hz : tailPart e a x = 0 :=
      indicator_of_notMem (show x ∉ Ioi (e / a) from not_lt.mpr ht) _
    have hr := centreRatio ha he hx ht
    have hu : radialEnvelope a x / exp e ≤ balance e a x := by
      rw [balance, div_le_div_iff₀ hE (by positivity)]
      linarith
    have hv : balance e a x ≤ exp e * radialEnvelope (-a) x := by
      rw [balance, div_le_iff₀ (by positivity)]
      linarith
    rw [lowWing, highWing, hneg, hz, add_zero, sub_zero, add_zero, min_eq_left hu,
      max_eq_left hv]
    exact ⟨rfl, rfl⟩
  obtain ⟨_, hd, hf, hg⟩ := tailBalance ha he ht
  rw [hf, hg, min_eq_right, max_eq_right]
  · exact ⟨rfl, rfl⟩
  · rw [← hg, highWing, hneg, add_zero]
    exact le_add_of_nonneg_right hd
  · rw [← hf, lowWing, hneg, add_zero]
    exact div_le_div_of_nonneg_right (sub_le_self _ hd) hE.le

private lemma betweenWings {a e x : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) (hx : 0 ≤ x) :
    lowWing e a x ≤ commonDensity e a x ∧ commonDensity e a x ≤ highWing e a x := by
  obtain ⟨h₁, h₂⟩ := wingOrder ha he hx
  have hle : lowWing e a x ≤ highWing e a x := by
    rw [h₁, h₂]
    exact (min_le_right _ _).trans (le_max_right _ _)
  obtain ⟨hw, hw', _⟩ := weightFacts hl hu
  unfold commonDensity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hw')]
  · linarith only [mul_le_mul_of_nonneg_left hle hw]

private lemma rightBounds {a e x : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) (hx : 0 ≤ x) :
    gaussianPDFReal a 1 x ≤ exp e * commonDensity e a x + tailPart e a x ∧
    commonDensity e a x ≤ exp e * gaussianPDFReal (-a) 1 x + tailPart e a x ∧
    gaussianPDFReal (-a) 1 x ≤ exp e * commonDensity e a x ∧
    commonDensity e a x ≤ exp e * gaussianPDFReal a 1 x := by
  have hE := exp_pos e
  have h1 := one_le_exp ((sq_nonneg a).trans he)
  obtain ⟨hv, hqp, hp⟩ := rightEnvelope ha hx
  obtain ⟨hf, hg⟩ := betweenWings ha he hl hu hx
  have hn : tailPart e a (-x) = 0 :=
    indicator_of_notMem (show -x ∉ Ioi (e / a) from not_lt.mpr ((neg_nonpos.mpr hx).trans
      (ha.le.trans (cutoffLe ha he)))) _
  have hlow := hf
  rw [lowWing, hn, add_zero, div_le_iff₀ hE] at hlow
  have hhigh := hg
  rw [highWing, hv, hn, add_zero] at hhigh
  refine ⟨by linarith only [hlow, hp], hhigh, ?_⟩
  rcases le_or_gt x (e / a) with ht | ht
  · have hz : tailPart e a x = 0 :=
      indicator_of_notMem (show x ∉ Ioi (e / a) from not_lt.mpr ht) _
    rw [hz, sub_zero, mul_comm] at hlow
    rw [hz, add_zero] at hhigh
    exact ⟨hqp.trans (hp.trans hlow), hhigh.trans (mul_le_mul_of_nonneg_left hqp hE.le)⟩
  obtain ⟨hEq, _, hF, hG⟩ := tailBalance ha he ht
  have hw : commonDensity e a x = balance e a x :=
    le_antisymm (hg.trans_eq hG) (hF.symm.trans_le hf)
  have hq : gaussianPDFReal (-a) 1 x ≤ commonDensity e a x := by
    rw [hw, balance, hv, hEq, le_div_iff₀ (by positivity)]
    linarith only [hqp]
  have hwp : commonDensity e a x ≤ gaussianPDFReal a 1 x := by
    rw [hw, balance, hv, hEq, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hqp hE.le]
  exact ⟨hq.trans (le_mul_of_one_le_left ((gaussianPDFReal_nonneg _ _ _).trans hq) h1),
    hwp.trans (le_mul_of_one_le_left (gaussianPDFReal_nonneg _ _ _) h1)⟩

private lemma endpointPointwise {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) (x : ℝ) :
    0 ≤ tailPart e a x ∧
    gaussianPDFReal a 1 x ≤ exp e * commonDensity e a x + tailPart e a x ∧
    commonDensity e a x ≤ exp e * gaussianPDFReal (-a) 1 x + tailPart e a x := by
  have hzero : x ≤ e / a → tailPart e a x = 0 := fun ht =>
    indicator_of_notMem (show x ∉ Ioi (e / a) from not_lt.mpr ht) _
  rcases le_total 0 x with hx | hx
  · obtain ⟨h₁, h₂, _⟩ := rightBounds ha he hl hu hx
    refine ⟨?_, h₁, h₂⟩
    rcases le_or_gt x (e / a) with ht | ht
    · exact (hzero ht).ge
    exact (tailBalance ha he ht).2.1
  obtain ⟨_, _, h₁, h₂⟩ := rightBounds ha he hl hu (neg_nonneg.mpr hx)
  rw [reflectedPDF, neg_neg, densityEven] at h₁
  rw [reflectedPDF, densityEven] at h₂
  rw [hzero (hx.trans (ha.le.trans (cutoffLe ha he))), add_zero, add_zero]
  exact ⟨le_rfl, h₁, h₂⟩

theorem commonDensity_nonneg {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) (x : ℝ) :
    0 ≤ commonDensity e a x := by
  have h : ∀ y : ℝ, 0 ≤ y → 0 ≤ commonDensity e a y := by
    intro y hy
    have hq := (rightBounds ha he hl hu hy).2.2.1
    exact nonneg_of_mul_nonneg_right ((gaussianPDFReal_nonneg _ _ _).trans hq) (exp_pos _)
  rcases le_total 0 x with hx | hx
  · exact h x hx
  · rw [← densityEven]
    exact h (-x) (neg_nonneg.mpr hx)

private lemma commonLaw_apply {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) (S : Set ℝ) :
    commonLaw e a S = ENNReal.ofReal (∫ x in S, commonDensity e a x) := by
  rw [commonLaw, withDensity_apply' _ S, ofReal_integral_eq_lintegral_ofReal
    (densityMass ha hl hu).1.restrict (ae_of_all _ (commonDensity_nonneg ha he hl hu))]

theorem commonLaw_probability {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) :
    IsProbabilityMeasure (commonLaw e a) := by
  refine ⟨?_⟩
  rw [commonLaw_apply ha he hl hu, setIntegral_univ, (densityMass ha hl hu).2, ENNReal.ofReal_one]

private def withinSlack (e a m : ℝ) : Prop :=
  (∫ x, max (gaussianPDFReal m 1 x - exp e * commonDensity e a x) 0) ≤ radiusSlack e a ∧
  (∫ x, max (commonDensity e a x - exp e * gaussianPDFReal m 1 x) 0) ≤ radiusSlack e a

private lemma withinNegative {e a m : ℝ} (h : withinSlack e a m) : withinSlack e a (-m) := by
  unfold withinSlack
  constructor
  · rw [← integral_neg_eq_self (fun x =>
      max (gaussianPDFReal (-m) 1 x - exp e * commonDensity e a x) 0) volume]
    simp only [reflectedPDF, neg_neg, densityEven]
    exact h.1
  · rw [← integral_neg_eq_self (fun x =>
      max (commonDensity e a x - exp e * gaussianPDFReal (-m) 1 x) 0) volume]
    simp only [reflectedPDF, neg_neg, densityEven]
    exact h.2

private lemma withinEndpoint {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) : withinSlack e a a := by
  obtain ⟨ht, hT⟩ := tailTotal ha e
  have hp := integrable_gaussianPDFReal a 1
  have hw := (densityMass ha hl hu).1
  constructor
  · refine le_trans (integral_mono (hp.sub (hw.const_mul (exp e))).pos_part ht ?_) hT.le
    intro x
    obtain ⟨hn, h, _⟩ := endpointPointwise ha he hl hu x
    exact max_le (sub_le_iff_le_add'.mpr h) hn
  · have hr : (∫ x, tailPart e a (-x)) = radiusSlack e a :=
      (integral_neg_eq_self _ volume).trans hT
    refine le_trans (integral_mono (hw.sub (hp.const_mul (exp e))).pos_part
      (reflectIntegrable ht) ?_) hr.le
    intro x
    obtain ⟨hn, _, h⟩ := endpointPointwise ha he hl hu (-x)
    rw [densityEven, reflectedPDF, neg_neg] at h
    exact max_le (sub_le_iff_le_add'.mpr h) hn

private lemma eventBound {f g : ℝ → ℝ} {e d : ℝ} (hf : Integrable f) (hg : Integrable g)
    (h : (∫ x, max (f x - exp e * g x) 0) ≤ d) (S : Set ℝ) :
    ENNReal.ofReal (∫ x in S, f x) ≤
      ENNReal.ofReal (exp e) * ENNReal.ofReal (∫ x in S, g x) + ENNReal.ofReal d := by
  have hi : Integrable (fun x => f x - exp e * g x) := hf.sub (hg.const_mul _)
  rw [← ENNReal.ofReal_mul (exp_pos e).le]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [← sub_le_iff_le_add', ← integral_const_mul, ← integral_sub hf.integrableOn
    (hg.const_mul (exp e)).integrableOn]
  calc
    _ ≤ ∫ x in S, max (f x - exp e * g x) 0 :=
      integral_mono hi.integrableOn hi.pos_part.integrableOn fun _ => le_max_left _ _
    _ ≤ _ := (setIntegral_le_integral hi.pos_part (ae_of_all _ fun _ => le_max_right _ _)).trans h

private lemma certifiedMean {a e m : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) (h : withinSlack e a m) :
    SymIndist (Curve.approx e (ENNReal.ofReal (radiusSlack e a)))
      (gaussianReal m 1) (commonLaw e a) := by
  have hi := integrable_gaussianPDFReal m 1
  have hw := (densityMass ha hl hu).1
  constructor
  · intro S _
    rw [Curve.approx_apply, commonLaw_apply ha he hl hu, gaussianReal_apply_eq_integral m one_ne_zero]
    exact eventBound hw hi h.2 S
  · intro S _
    rw [Curve.approx_apply, commonLaw_apply ha he hl hu, gaussianReal_apply_eq_integral m one_ne_zero]
    exact eventBound hi hw h.1 S

theorem endpointCertificate {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) :
    SymIndist (Curve.approx e (ENNReal.ofReal (radiusSlack e a)))
      (gaussianReal (-a) 1) (commonLaw e a) ∧
    SymIndist (Curve.approx e (ENNReal.ofReal (radiusSlack e a)))
      (gaussianReal a 1) (commonLaw e a) := by
  have h := withinEndpoint ha he hl hu
  exact ⟨certifiedMean ha he hl hu (withinNegative h), certifiedMean ha he hl hu h⟩

theorem radiusSlack_eq {a : ℝ} (ha : 0 < a) (e : ℝ) :
    ENNReal.ofReal (radiusSlack e a) =
      deltaGauss (2 * e) (2 * a) / (1 + ENNReal.ofReal (exp e)) := by
  have hf : deltaGauss (2 * e) (2 * a) ≠ ⊤ := by
    rw [← ofReal_gaussCall (by positivity : 0 < 2 * a)]
    exact ENNReal.ofReal_ne_top
  rw [radiusSlack, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal hf,
    ENNReal.ofReal_add zero_le_one (exp_pos e).le, ENNReal.ofReal_one]

theorem leastEndpointSlack {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) :
    IsLeast {d | ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      SymIndist (Curve.approx e d) (gaussianReal (-a) 1) P ∧
      SymIndist (Curve.approx e d) (gaussianReal a 1) P}
      (ENNReal.ofReal (radiusSlack e a)) := by
  refine ⟨⟨commonLaw e a, commonLaw_probability ha he hl hu, endpointCertificate ha he hl hu⟩, ?_⟩
  rintro d ⟨P, _, h₁, h₂⟩
  rw [radiusSlack_eq ha, add_comm]
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm d]
  exact gaussianTargetBound ha h₁.1 h₂.2

private lemma densityAnti {a e x y : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) (h : |x| ≤ |y|) :
    commonDensity e a y ≤ commonDensity e a x := by
  have hAbs : ∀ z : ℝ, commonDensity e a |z| = commonDensity e a z := by
    intro z
    rcases abs_choice z with hz | hz
    · rw [hz]
    · rw [hz, densityEven]
  rw [← hAbs x, ← hAbs y]
  obtain ⟨h₁, h₂⟩ := wingOrder ha he (abs_nonneg x)
  obtain ⟨h₃, h₄⟩ := wingOrder ha he (abs_nonneg y)
  have hxy : |(|x| : ℝ)| ≤ |(|y| : ℝ)| := by rw [abs_abs, abs_abs]; exact h
  have hp := envelopeAnti (m := a) hxy
  have hq := mul_le_mul_of_nonneg_left (envelopeAnti (m := -a) hxy) (exp_pos e).le
  have hb : balance e a |y| ≤ balance e a |x| :=
    div_le_div_of_nonneg_right (add_le_add hp hq) (by positivity)
  obtain ⟨hw, hw', _⟩ := weightFacts hl hu
  rw [commonDensity, commonDensity, h₁, h₂, h₃, h₄]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (min_le_min (div_le_div_of_nonneg_right hp (exp_pos e).le) hb) hw)
    (mul_le_mul_of_nonneg_left (max_le_max hq hb) (sub_nonneg.mpr hw'))

private lemma pairedExcess {b d c z : ℝ} (hb : d ≤ b) (hc : z ≤ c) :
    max (b - c) 0 + max (d - z) 0 ≤ max (d - c) 0 + max (b - z) 0 := by
  have h₁ := le_max_left (d - c) 0
  have h₂ := le_max_left (b - z) 0
  have h₃ := le_max_right (d - c) 0
  have h₄ := le_max_right (b - z) 0
  rcases le_total 0 (b - c) with h | h <;>
    rcases le_total 0 (d - z) with k | k
  · rw [max_eq_left h, max_eq_left k]
    linarith
  · rw [max_eq_left h, max_eq_right k]
    linarith
  · rw [max_eq_right h, max_eq_left k]
    linarith
  · rw [max_eq_right h, max_eq_right k]
    exact add_le_add h₃ h₄

private lemma reflectCompare {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (c : ℝ)
    (h : ∀ x y : ℝ, x + y = c → x ≤ y → f x + f y ≤ g x + g y) :
    (∫ x, f x) ≤ ∫ x, g x := by
  have hp : ∀ x, f x + f (c - x) ≤ g x + g (c - x) := by
    intro x
    rcases le_total x (c - x) with hx | hx
    · exact h x (c - x) (by ring) hx
    · rw [add_comm, add_comm (g x)]
      exact h (c - x) x (by ring) hx
  have hf' : Integrable (fun x => f x + f (c - x)) := hf.add (hf.comp_sub_left c)
  have hg' : Integrable (fun x => g x + g (c - x)) := hg.add (hg.comp_sub_left c)
  have hr := integral_mono hf' hg' hp
  rw [integral_add hf (hf.comp_sub_left c), integral_add hg (hg.comp_sub_left c),
    integral_sub_left_eq_self f volume c, integral_sub_left_eq_self g volume c] at hr
  linarith

private lemma reflectedOrder {a m x y : ℝ} (hm : 0 ≤ m) (hma : m ≤ a)
    (hs : x + y = m + a) (hxy : x ≤ y) :
    |x| ≤ |y| ∧ gaussianPDFReal m 1 y = gaussianPDFReal a 1 x ∧
    gaussianPDFReal a 1 y = gaussianPDFReal m 1 x ∧
    gaussianPDFReal a 1 x ≤ gaussianPDFReal m 1 x := by
  have hy : 0 ≤ y := by linarith
  refine ⟨by rw [abs_of_nonneg hy]; exact abs_le.mpr ⟨by linarith, hxy⟩, ?_, ?_, ?_⟩
  · rw [shiftPhi, shiftPhi, show y - m = -(x - a) by linarith, phi_neg]
  · rw [shiftPhi, shiftPhi, show y - a = -(x - m) by linarith, phi_neg]
  · rw [shiftPhi, shiftPhi, phi_eq, phi_eq]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have hd : 0 ≤ m + a - 2 * x := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hma) hd]

private lemma withinRight {a e m : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) (hm : 0 ≤ m) (hma : m ≤ a) :
    withinSlack e a m := by
  have hend := withinEndpoint ha he hl hu
  have hw := (densityMass ha hl hu).1
  have hp := integrable_gaussianPDFReal a 1
  have hq := integrable_gaussianPDFReal m 1
  constructor
  · refine le_trans (reflectCompare (hq.sub (hw.const_mul (exp e))).pos_part
      (hp.sub (hw.const_mul (exp e))).pos_part (m + a) ?_) hend.1
    intro x y hs hxy
    obtain ⟨hr, h₁, h₂, h₃⟩ := reflectedOrder hm hma hs hxy
    change max (gaussianPDFReal m 1 x - exp e * commonDensity e a x) 0 +
      max (gaussianPDFReal m 1 y - exp e * commonDensity e a y) 0 ≤
      max (gaussianPDFReal a 1 x - exp e * commonDensity e a x) 0 +
      max (gaussianPDFReal a 1 y - exp e * commonDensity e a y) 0
    rw [h₁, h₂]
    exact pairedExcess h₃ (mul_le_mul_of_nonneg_left (densityAnti ha he hl hu hr) (exp_pos e).le)
  · refine le_trans (reflectCompare (hw.sub (hq.const_mul (exp e))).pos_part
      (hw.sub (hp.const_mul (exp e))).pos_part (m + a) ?_) hend.2
    intro x y hs hxy
    obtain ⟨hr, h₁, h₂, h₃⟩ := reflectedOrder hm hma hs hxy
    change max (commonDensity e a x - exp e * gaussianPDFReal m 1 x) 0 +
      max (commonDensity e a y - exp e * gaussianPDFReal m 1 y) 0 ≤
      max (commonDensity e a x - exp e * gaussianPDFReal a 1 x) 0 +
      max (commonDensity e a y - exp e * gaussianPDFReal a 1 y) 0
    rw [h₁, h₂, add_comm (max (commonDensity e a x - exp e * gaussianPDFReal a 1 x) 0)]
    exact pairedExcess (densityAnti ha he hl hu hr) (mul_le_mul_of_nonneg_left h₃ (exp_pos e).le)

theorem intervalCertificate {a e m : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) (hm : |m| ≤ a) :
    SymIndist (Curve.approx e (ENNReal.ofReal (radiusSlack e a)))
      (gaussianReal m 1) (commonLaw e a) := by
  apply certifiedMean ha he hl hu
  rcases le_total 0 m with h | h
  · exact withinRight ha he hl hu h ((le_abs_self m).trans hm)
  · rw [abs_of_nonpos h] at hm
    simpa only [neg_neg] using withinNegative (withinRight ha he hl hu (neg_nonneg.mpr h) hm)

/-- The central mixture and the common tails, including the value at the cutoff. -/
theorem commonDensity_eq {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e) (x : ℝ) :
    commonDensity e a x =
      if |x| ≤ e / a then
        mixWeight e a * (radialEnvelope a x / exp e) +
          (1 - mixWeight e a) * (exp e * radialEnvelope (-a) x)
      else (radialEnvelope a x + exp e * radialEnvelope (-a) x) / (1 + exp e) := by
  split
  · next hx =>
      have h₁ : tailPart e a x = 0 := indicator_of_notMem
        (show x ∉ Ioi (e / a) from not_lt.mpr ((le_abs_self x).trans hx)) _
      have h₂ : tailPart e a (-x) = 0 := indicator_of_notMem
        (show -x ∉ Ioi (e / a) from not_lt.mpr ((neg_le_abs x).trans hx)) _
      simp only [commonDensity, lowWing, highWing, h₁, h₂, add_zero, sub_zero]
  · next hx =>
      have h₀ : commonDensity e a x = commonDensity e a |x| := by
        rcases abs_choice x with h | h
        · rw [h]
        · rw [h, densityEven]
      obtain ⟨_, _, hf, hg⟩ := tailBalance ha he (not_le.mp hx)
      rw [h₀, commonDensity, hf, hg]
      simp only [balance, radialEnvelope, abs_abs]
      ring

theorem leastIntervalSlack {a e : ℝ} (ha : 0 < a) (he : a ^ 2 ≤ e)
    (hl : lowerMass e a ≤ 1) (hu : 1 ≤ upperMass e a) :
    IsLeast {d | ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      ∀ m : ℝ, |m| ≤ a → SymIndist (Curve.approx e d) (gaussianReal m 1) P}
      (ENNReal.ofReal (radiusSlack e a)) := by
  refine ⟨⟨commonLaw e a, commonLaw_probability ha he hl hu,
    fun _ hm => intervalCertificate ha he hl hu hm⟩, ?_⟩
  rintro d ⟨P, hp, h⟩
  apply (leastEndpointSlack ha he hl hu).2
  exact ⟨P, hp, h (-a) (by rw [abs_neg, abs_of_pos ha]), h a (abs_of_pos ha).le⟩

/-! ### A concrete pair

The two mass conditions hold at `e = 3`, `a = 1`. So the hypotheses of
`leastEndpointSlack` and `leastIntervalSlack` can hold together.
These three theorems were added by the independent audit of this file. -/

private lemma sqrtTwoPi_bounds : 2 < √(2 * π) ∧ √(2 * π) < 3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_three]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [pi_lt_four]

private lemma radiusSlack_nonneg' (e a : ℝ) : 0 ≤ radiusSlack e a :=
  div_nonneg ENNReal.toReal_nonneg (by positivity)

/-- The first mass condition at `e = 3`, `a = 1`. -/
theorem lowerMass_three_one : lowerMass 3 1 ≤ 1 := by
  have h3 : (3 : ℝ) + 1 ≤ exp 3 := add_one_le_exp 3
  have hp : phi 0 ≤ 1 / 2 := by
    rw [phi_eq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, exp_zero, mul_one]
    rw [one_div]; exact inv_anti₀ (by norm_num) sqrtTwoPi_bounds.1.le
  unfold lowerMass
  rw [div_le_one (exp_pos _)]
  linarith [radiusSlack_nonneg' 3 1]

/-- The second mass condition at `e = 3`, `a = 1`. -/
theorem upperMass_three_one : 1 ≤ upperMass 3 1 := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope Phi phi (show (-2 : ℝ) < -1 by norm_num)
    (fun x _ => (hasDerivAt_Phi x).continuousAt.continuousWithinAt) (fun x _ => hasDerivAt_Phi x)
  have h0 : phi 2 ≤ phi c := by
    rw [phi_eq, phi_eq]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hc.1, hc.2]
  have h1 : phi 2 ≤ Phi (-1) := by
    have := Phi_pos (-2); rw [h] at h0; norm_num at h0; linarith
  have h2 : 1 / 2 ≤ exp 3 * phi 2 := by
    rw [phi_eq, mul_left_comm, ← exp_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have : (1 : ℝ) + 1 ≤ exp 1 := add_one_le_exp 1
    have e1 : (3 : ℝ) + -2 ^ 2 / 2 = 1 := by norm_num
    rw [e1]; linarith [sqrtTwoPi_bounds.2]
  unfold upperMass
  nlinarith [radiusSlack_nonneg' 3 1, mul_le_mul_of_nonneg_left h1 (exp_pos 3).le]

/-- The least slack for the interval of means `[-1, 1]` at `e = 3`, with no further hypothesis. -/
theorem leastIntervalSlack_three_one :
    IsLeast {d | ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      ∀ m : ℝ, |m| ≤ 1 → SymIndist (Curve.approx 3 d) (gaussianReal m 1) P}
      (ENNReal.ofReal (radiusSlack 3 1)) :=
  leastIntervalSlack one_pos (by norm_num) lowerMass_three_one upperMass_three_one

end DPLean.AmbiguousTarget
