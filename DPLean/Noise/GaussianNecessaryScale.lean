import DPLean.Noise.ClassicalGaussianRange

/-!
# The range of `δ` for the necessary noise scale `σ ≥ Δ/√(2ε)` of the Gaussian mechanism

**Source.** Balle and Wang, arXiv 1805.06530, versions 1 and 2, Theorem 4 (the printed statement is the same in the two versions). The
external reviewer compared the definitions of this file with the HTML text of the two arXiv versions (review report
`reviews/codex_scan8_lean_audit_n3.md`). The proceedings PDF and its supplement were not read. So each sentence about the printed
statement is limited to the two arXiv versions.

## The setting

The printed statement: let `f` have the global `L2` sensitivity `Δ`, let `ε > 0` and `0 < δ < 1/2 - e^{-3ε}/√(4πε)`. If the mechanism
`f(x) + N(0, σ² I)` is `(ε, δ)`-DP, then `σ ≥ Δ/√(2ε)`.

In arXiv 1805.06530, versions 1 and 2, the inequality as printed in Theorem 4 fails for these parameters: `Δ = 1`, `ε = 1`, `δ = 2/5`,
`σ = 2/3`. This file proves that, and it gives the exact range of `δ` for which the conclusion is true. This is a small correction of a
parameter range. The classical guarantee in Theorem 1, the exact criterion in Theorem 8 and the threshold in Algorithm 1 stay valid.

The definitions, and how they model the printed statement:

| Item | Printed statement | This file |
|---|---|---|
| Query | vector query into `ℝ^d` | finite-dimensional inner product space; `ℝ^d` in `PrintedNecessaryScale`; `ℝ` in `printed_fails_real` |
| Sensitivity | supremum of the distances over the neighbours | bound `Δ` and one pair that reaches it (a special case of the supremum); `necessary_scale_iff_of_isLUB` has the supremum |
| Neighbours | a symmetric neighbour relation | arbitrary relation in the general results; `PrintedNecessaryScale` requires symmetry |
| DP | the `(ε, δ)` inequality for neighbours | `DP`: one inequality for each ordered pair `Adj a b`; for a symmetric relation this is both directions |
| Scale | `σ` | each `σ > 0`; the case `σ = 0` is not in the file |

`PrintedNecessaryScale` restricts the printed claim to positive attained sensitivities and positive noise scales. A counterexample in
this class is also a counterexample to the printed claim. That the definitions agree with the paper is a reading of the paper, not a Lean
theorem.

* `gaussScaleMech hσ f`: the mechanism `f + N(0, σ² I)`.
* `calibProfile (ε * σ / Δ) ε` (from `ClassicalGaussianRange`), for `ε, σ > 0`: the exact profile of this mechanism (the least `δ` at the
  budget `ε`) if `Δ > 0` is the actual global sensitivity. `gaussScaleMech_dp_iff` proves this when a pair reaches the sensitivity. If `Δ`
  is only an upper bound of the sensitivity, the same expression is an upper bound of the profile (`gaussScaleMech_dp`).
* `necThreshold ε = 1/2 - e^ε Φ(-√(2ε))`: the exact threshold. `printedEndpoint ε`: the printed endpoint.
* `necCrossing = ε*`: the only `ε > 0` at which the two are equal.

## The results

* **The exact range.** `necessary_scale_iff`: for `Δ, ε > 0`, `δ ≥ 0` and an attained sensitivity, the conclusion `σ ≥ Δ/√(2ε)` is true
  for all `(ε, δ)`-DP scales if and only if `δ ≤ necThreshold ε`. `necessary_scale_iff_of_isLUB`: the same for a sensitivity that is a
  supremum. The threshold is in `(0, 1/2)` (`necThreshold_pos`, `necThreshold_lt_half`) and strictly increasing in `ε`
  (`necThreshold_strictMonoOn`). For `δ ≥ 1/2` the two sides of the equivalence are false. A negative `δ` is not in the statement.
* **The counterexample.** `printed_fails_instance`: the scale `2/3` gives `(1, 2/5)`-DP for each query with the sensitivity bound `1`. If
  the actual sensitivity of the query is `1`, these parameters violate the printed lower bound. `printed_fails_real`: an explicit example
  that reaches the sensitivity `1` (the identity on `ℝ`, neighbours at the distance `1`). `not_printedNecessaryScale`: the negation of the
  quantified statement. `necThreshold_one_lt`: the exact threshold at `ε = 1` is below `2/5`, as it must be.
* **A sufficient range.** Replace the factor `e^{-3ε}` in the printed endpoint by `1`. This gives the Mills endpoint `1/2 - 1/√(4πε)`.
  `necessary_scale_of_mills`: for a positive attained sensitivity the conclusion is true if `0 ≤ δ ≤ 1/2 - 1/√(4πε)`.
  `mills_lt_necThreshold`: the Mills endpoint is strictly below the exact threshold.
* **Large budgets.** `necessary_scale_of_large`: for a fixed attained sensitivity `Δ > 0` and a fixed `δ` with `0 ≤ δ < 1/2`, the
  conclusion is true for each `ε ≥ 1/(4π(1/2 - δ)²)` (`necessary_scale_eventually`: such a budget exists). So for each fixed `C > 0` the
  scale `C/ε` does not give `(ε, δ)`-DP when `ε` is sufficiently large.
* **Where the printed range is right.** `printed_range_iff`: with a positive attained sensitivity, the printed statement at the budget `ε` is
  true for its full range of `δ` if and only if `ε ≤ ε*`. `necCrossing_bounds`: `0.2162 < ε* < 0.2163`.
* **Which `δ` have a counterexample.** `printed_counterexample_delta_iff`: with a positive attained sensitivity, some `ε` gives a
  counterexample at `δ > 0` if and only if `necThreshold ε* < δ < 1/2`. `necThreshold_crossing_bounds`: `0.18295 < necThreshold ε* < 0.18298`.
  `printed_of_small_delta`: the lower bound is true for each `δ > 0` with both `δ ≤ 0.18295` and `δ < printedEndpoint ε`, for a positive attained sensitivity. The
  condition `δ ≤ 0.18295` alone is not sufficient: at `ε = 0.2` the value `δ = 0.18` is above `necThreshold 0.2 ≈ 0.1781` (numerical value
  from the review report, not a theorem).

Numerical values (from a script, not theorems): `printedEndpoint 1 ≈ 0.485955`, `necThreshold 1 ≈ 0.286208`,
`1/2 - 1/√(4π) ≈ 0.217905`, the profile of the instance `≈ 0.320392`, `1/√2 ≈ 0.707107`, `ε* ≈ 0.216282109`,
`necThreshold ε* ≈ 0.182974358`. The printed range is empty for `ε` below `≈ 0.138587`.

## The proof

Fix `Δ > 0` and `ε > 0`. The profile is continuous and strictly decreasing in `σ > 0` (`calibProfile_strictAntiOn`). At `σ = Δ/√(2ε)` the
first argument of `Φ` is `0`, so the profile is `necThreshold ε` (`calibProfile_sqrt`). If `δ` is above this value, continuity gives a
strictly smaller positive scale whose profile is still below `δ`. If `δ` is at or below this value, the strict decrease shows that each
private scale is at least `Δ/√(2ε)`. This gives the exact range. With `t = √(2ε)` the sign of
`printedEndpoint ε - necThreshold ε` is the sign of `X(t) - 1`, where `X(t) = √(2π) t e^{2t²} Φ(-t)`. The lower Mills inequality shows
that `X` is strictly increasing. So there is one crossing. The alternating series of `Φ` gives `X(0.6576) < 1 < X(0.6577)`.

**The origin of the printed factor** (a reading of the appendix proof, in the review report `reviews/codex_scan8_lean_audit_n3.md` and a
research note, not a Lean theorem). At `t = √(2ε)` the factor `e^{-t²/2} = e^{-ε}` cancels `e^ε`. So the Mills inequality gives
`e^ε Φ(-√(2ε)) < 1/√(4πε)` (this inequality is in the proof of `mills_lt_necThreshold`). The printed line keeps a factor `e^{-3ε}`; it
should be `1`.

## What stays valid in the paper

The theorem numbers of the paper, the dependencies between its proofs and the branch of its algorithm come from a reading of the paper: the
review report `reviews/codex_scan8_lean_audit_n3.md` and a research note. The Lean theorems that are named in this list prove the
mathematical bounds.

* Theorem 1 (the classical guarantee for `ε, δ` in `(0, 1)`) and Theorem 8 (the exact criterion). The derivation of Theorem 8 does not use
  Theorem 4.
* The analytic calibration. Algorithm 1 uses the exact threshold `necThreshold ε`, not the printed endpoint.
* The qualitative message for large `ε`: for a fixed positive sensitivity and a fixed `δ` with `0 ≤ δ < 1/2`, a scale proportional to
  `1/ε` is not sufficient for large `ε` (`necessary_scale_of_large`).
* For a positive attained sensitivity: the printed conclusion for each `δ ≤ 0.18295` in the printed range (`printed_of_small_delta`), and
  for the full printed range if `0 < ε ≤ 0.2162` (`printed_range_iff`, `necCrossing_bounds`).

## Limits

* Each counterexample of `printed_counterexample_delta_iff` has `δ > 0.18295`. This is larger than the small values of `δ` that Appendix D
  of arXiv 1911.12060 discusses (from the review report).
* The scale `σ = 2/3` is one example. The least scale for `(1, 2/5)` is not in this file.
* `printed_range_iff` and `printed_counterexample_delta_iff` assume that a pair reaches the sensitivity `Δ > 0`.
* The exact values of `ε*` and `necThreshold ε*` have no closed form here, only bounds.

## Earlier work

From the review report `reviews/codex_scan8_lean_audit_n3.md` and a research note. The verdict is **partly known**. The search is
incomplete.

* arXiv 1805.06530 itself: Algorithm 1 contains the exact threshold.
* Zhao et al., arXiv 1911.12060, Theorem 2(i), Remark 4 and Appendix D: the optimal scale as a function of a parameter `a`. The condition
  `a > 0` is `2δ < 1 - e^ε erfc(√ε)`, that is `δ < necThreshold ε`. Appendix D gives all three cases `a > 0`, `a = 0` and `a < 0`.
  Together they imply the exact range `δ ≤ necThreshold ε`. This is the closest independent source.
* Vinterbo, arXiv 2012.10523, Remark 3: a stronger lower bound for the scales that satisfy the two-sided sufficient condition in
  equation (7) of that paper. A private Gaussian mechanism does not have to satisfy this condition. The remark calls the bound a
  sharpening of Theorem 4, and it does not restate the printed range of `δ`.
* arXiv 2605.28078, Lemma B.3: the Mills step with the correct cancellation.
* We did not find a source that says that the printed range of Theorem 4 admits counterexamples.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### Part A: the exact threshold -/

/-- The exact threshold `1/2 - e^ε Φ(-√(2ε))`. For `ε > 0` and the actual sensitivity `Δ > 0`, it is the least `δ`
at the budget `ε` of the noise scale `Δ/√(2ε)`. If `Δ` is only an upper bound of the sensitivity, it is an upper bound of this `δ`. -/
noncomputable def necThreshold (ε : ℝ) : ℝ := 1 / 2 - Real.exp ε * Phi (-√(2 * ε))

/-- The endpoint of the printed range of `δ`: `1/2 - e^{-3ε} / √(4πε)`. -/
noncomputable def printedEndpoint (ε : ℝ) : ℝ := 1 / 2 - Real.exp (-3 * ε) / √(4 * Real.pi * ε)

private lemma Phi_zero_half : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

private lemma hasDerivAt_tail (t : ℝ) : HasDerivAt (fun t => Phi (-t)) (-phi t) t := by
  refine ((hasDerivAt_Phi (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
  rw [phi_neg]; ring

/-- **The profile is strictly decreasing in the noise scale** (here `z = ε σ / Δ`). -/
theorem calibProfile_strictAntiOn {e : ℝ} (he : 0 < e) : StrictAntiOn (fun z => calibProfile z e) (Ioi 0) := by
  have hd : ∀ z : ℝ, 0 < z → HasDerivAt (fun z => calibProfile z e) (-(e / z ^ 2 * phi (e / (2 * z) - z))) z := fun z hz => by
    have h0 : ∀ c : ℝ, HasDerivAt (fun z : ℝ => c / (2 * z)) (-(c / (2 * z ^ 2))) z := fun c => by
      refine ((hasDerivAt_const z c).div ((hasDerivAt_id z).const_mul 2) (by simp; positivity)).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    have hs : Real.exp e * phi (-e / (2 * z) - z) = phi (e / (2 * z) - z) := by
      rw [phi_eq, phi_eq, mul_left_comm, ← Real.exp_add]
      congr 2
      field_simp
      ring
    refine (((hasDerivAt_Phi _).comp z ((h0 e).sub (hasDerivAt_id z))).sub
      (((hasDerivAt_Phi _).comp z ((h0 (-e)).sub (hasDerivAt_id z))).const_mul (Real.exp e))).congr_deriv ?_
    rw [← mul_assoc]
    simp only [Pi.sub_apply, id]
    rw [hs]
    field_simp
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun z hz => (hd z hz).continuousAt.continuousWithinAt) fun z hz => ?_
  rw [interior_Ioi] at hz
  have hz : 0 < z := hz
  rw [(hd z hz).deriv]
  have := phi_pos (e / (2 * z) - z)
  simp only [neg_lt_zero]
  positivity

private lemma continuousAt_calibProfile_z {z : ℝ} (hz : 0 < z) (e : ℝ) : ContinuousAt (fun z => calibProfile z e) z := by
  have h2 : (2 * z) ≠ 0 := by positivity
  have hP : ∀ x, ContinuousAt Phi x := fun x => continuous_Phi.continuousAt
  have h : ∀ c : ℝ, ContinuousAt (fun z : ℝ => Phi (c / (2 * z) - z)) z := fun c =>
    ContinuousAt.comp' (hP _) ((continuousAt_const.div (by fun_prop) h2).sub continuousAt_id)
  exact (h e).sub ((h (-e)).const_mul _)

/-- At `z = √(ε/2)`, that is at `σ = Δ/√(2ε)`, the profile is the exact threshold: the first argument of `Φ` is `0`. -/
theorem calibProfile_sqrt {ε : ℝ} (hε : 0 < ε) : calibProfile (√(ε / 2)) ε = necThreshold ε := by
  have hz : 0 < √(ε / 2) := by positivity
  have hs : √(ε / 2) ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
  have h2 : √(2 * ε) = 2 * √(ε / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    linear_combination (-4) * hs
  have h1 : ε / (2 * √(ε / 2)) = √(ε / 2) := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-2) * hs
  rw [calibProfile, necThreshold, h2, neg_div, h1, sub_self, Phi_zero_half]
  ring_nf

/-- The exact threshold is positive for every budget `ε > 0`. -/
theorem necThreshold_pos {ε : ℝ} (hε : 0 < ε) : 0 < necThreshold ε := by
  rw [← calibProfile_sqrt hε]
  exact calibProfile_pos (by positivity) hε

/-- The exact threshold is below `1/2`. -/
theorem necThreshold_lt_half (ε : ℝ) : necThreshold ε < 1 / 2 := by
  have := mul_pos (Real.exp_pos ε) (Phi_pos (-√(2 * ε)))
  unfold necThreshold; linarith

/-! ### Part B: the exact range for the mechanism -/

section Mechanism

variable {D : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian mechanism `x ↦ f(x) + N(0, σ² I)` of the library, with a free noise scale `σ > 0`. -/
noncomputable def gaussScaleMech {σ : ℝ} (hσ : 0 < σ) (f : D → E) : D → Measure E :=
  (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f

private lemma deltaGauss_scale {Δ ε σ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 < σ) :
    deltaGauss ε (Δ / σ) = ENNReal.ofReal (calibProfile (ε * σ / Δ) ε) := by
  rw [ofReal_calibProfile (by positivity) hε]
  congr 1
  field_simp

/-- **Sufficient condition.** Only the sensitivity bound is necessary here. -/
theorem gaussScaleMech_dp {Δ ε σ δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 < σ) {Adj : D → D → Prop} {f : D → E}
    (hf : Sens Adj Δ f) (h : calibProfile (ε * σ / Δ) ε ≤ δ) :
    DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f) := by
  refine (gaussian_mechanism_approx hσ hΔ hf hε.le).mono (Curve.approx_mono le_rfl ?_)
  rw [deltaGauss_scale hΔ hε hσ]
  exact ENNReal.ofReal_le_ofReal h

/-- **The exact condition.** If an adjacent pair reaches the sensitivity `Δ`, the mechanism with the scale `σ` is `(ε, δ)`-DP if and
only if the exact profile `Φ(Δ/(2σ) - εσ/Δ) - e^ε Φ(-Δ/(2σ) - εσ/Δ)` is at most `δ`. -/
theorem gaussScaleMech_dp_iff {Δ ε σ δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 < σ) (hδ : 0 ≤ δ) {Adj : D → D → Prop} {f : D → E}
    (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) :
    DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f) ↔ calibProfile (ε * σ / Δ) ε ≤ δ := by
  rw [← ENNReal.ofReal_le_ofReal_iff hδ, ← deltaGauss_scale hΔ hε hσ]
  exact gaussian_mechanism_approx_iff _ hΔ hf hatt hε.le

/-- The value `z = ε σ / Δ` is below `√(ε/2)` if and only if `σ < Δ/√(2ε)`. -/
private lemma scale_lt_iff {Δ ε σ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) : ε * σ / Δ < √(ε / 2) ↔ σ < Δ / √(2 * ε) := by
  have hs : √(2 * ε) * √(ε / 2) = ε := by
    rw [← Real.sqrt_mul (by positivity), show 2 * ε * (ε / 2) = ε ^ 2 by ring, Real.sqrt_sq hε.le]
  have h1 : 0 < √(2 * ε) := by positivity
  have h2 : 0 < √(ε / 2) := by positivity
  rw [div_lt_iff₀ hΔ, lt_div_iff₀ h1]
  constructor <;> intro h
  · refine lt_of_mul_lt_mul_left (a := √(ε / 2)) ?_ h2.le
    calc _ = ε * σ := by linear_combination σ * hs
      _ < _ := h
  · calc ε * σ = √(ε / 2) * (σ * √(2 * ε)) := by linear_combination (-σ) * hs
      _ < _ := mul_lt_mul_of_pos_left h h2

/-- **A smaller private scale exists for each `δ` above the exact threshold.** Let `Δ > 0` be an upper bound of the sensitivity and let
`ε > 0`. For each `δ > necThreshold ε` some positive scale below `Δ/√(2ε)` gives `(ε, δ)`-DP. If `Δ` is the actual global sensitivity,
this violates the lower bound `σ ≥ Δ/√(2ε)`. -/
theorem exists_small_scale_dp {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (h : necThreshold ε < δ) {Adj : D → D → Prop} {f : D → E}
    (hf : Sens Adj Δ f) : ∃ σ, ∃ hσ : 0 < σ, σ < Δ / √(2 * ε) ∧
      DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f) := by
  have hz : 0 < √(ε / 2) := by positivity
  rw [← calibProfile_sqrt hε] at h
  have h1 : ∀ᶠ z in 𝓝[<] √(ε / 2), calibProfile z ε < δ :=
    ((continuousAt_calibProfile_z hz ε).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z, hz1, hz2⟩ := (h1.and (Ioo_mem_nhdsLT hz)).exists
  have h0 : 0 < z := hz2.1
  have he : ε * (Δ * z / ε) / Δ = z := by field_simp
  refine ⟨Δ * z / ε, by positivity, (scale_lt_iff hΔ hε).1 (by rw [he]; exact hz2.2), ?_⟩
  exact gaussScaleMech_dp hΔ hε _ hf (by rw [he]; exact hz1.le)

/-- **The exact range of `δ` (theorem N3).** Let an adjacent pair reach the sensitivity `Δ > 0`, and let `ε > 0`, `δ ≥ 0`. Each
`(ε, δ)`-DP Gaussian mechanism has `σ ≥ Δ/√(2ε)` if and only if `δ ≤ 1/2 - e^ε Φ(-√(2ε))`. There is no upper limit on `δ`: for
`δ ≥ 1/2` the two sides are false. -/
theorem necessary_scale_iff {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 ≤ δ) {Adj : D → D → Prop} {f : D → E}
    (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) :
    (∀ σ, ∀ hσ : 0 < σ, DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f) → Δ / √(2 * ε) ≤ σ) ↔
      δ ≤ necThreshold ε := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨σ, hσ, h1, h2⟩ := exists_small_scale_dp hΔ hε (not_le.1 hcon) hf
    exact absurd (h σ hσ h2) (not_le.2 h1)
  · intro h σ hσ hDP
    by_contra hcon
    have h1 := (scale_lt_iff hΔ hε).2 (not_le.1 hcon)
    have h2 := calibProfile_strictAntiOn hε (show 0 < ε * σ / Δ by positivity) (show 0 < √(ε / 2) by positivity) h1
    have h3 := (gaussScaleMech_dp_iff hΔ hε hσ hδ hf hatt).1 hDP
    simp only [calibProfile_sqrt hε] at h2
    linarith

/-- **The exact range for a sensitivity that is a supremum.** Here `Δ` is the least upper bound of the distances of the neighbouring
pairs. No pair has to reach it. The answer is the same. -/
theorem necessary_scale_iff_of_isLUB {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 ≤ δ) {Adj : D → D → Prop} {f : D → E}
    (hf : IsLUB {r | ∃ a b, Adj a b ∧ dist (f a) (f b) = r} Δ) :
    (∀ σ, ∀ hσ : 0 < σ, DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f) → Δ / √(2 * ε) ≤ σ) ↔
      δ ≤ necThreshold ε := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨σ, hσ, h1, h2⟩ := exists_small_scale_dp hΔ hε (not_le.1 hcon) (fun a b hab => hf.1 ⟨a, b, hab, rfl⟩ : Sens Adj Δ f)
    exact absurd (h σ hσ h2) (not_le.2 h1)
  · intro h σ hσ hDP
    have hs : 0 < √(2 * ε) := by positivity
    rw [div_le_iff₀ hs]
    refine hf.2 ?_
    rintro r ⟨a, b, hab, rfl⟩
    rcases (dist_nonneg (x := f a) (y := f b)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    -- apply the exact range to the relation that has only the pair `(a, b)`
    have h1 := (necessary_scale_iff (Adj := fun x y => x = a ∧ y = b) (f := f) h0 hε hδ
      (fun x y hxy => by rw [hxy.1, hxy.2]) ⟨a, b, ⟨rfl, rfl⟩, rfl⟩).2 h σ hσ
      (fun x y hxy => by rw [hxy.1, hxy.2]; exact hDP hab)
    rwa [div_le_iff₀ hs] at h1

end Mechanism

/-! ### Part C: the Mills range and the crossing -/

/-- `X(t) = √(2π) t e^{2t²} Φ(-t)`. The printed endpoint is above the exact threshold if and only if `X(√(2ε)) > 1`. -/
private noncomputable def crossFun (t : ℝ) : ℝ := √(2 * Real.pi) * t * Real.exp (2 * t ^ 2) * Phi (-t)

private lemma sqrt_split (ε : ℝ) : √(4 * Real.pi * ε) = √(2 * Real.pi) * √(2 * ε) := by
  rw [← Real.sqrt_mul (by positivity)]; congr 1; ring

private lemma printed_sub_nec {ε : ℝ} (hε : 0 < ε) : printedEndpoint ε - necThreshold ε =
    Real.exp (-3 * ε) / √(4 * Real.pi * ε) * (crossFun (√(2 * ε)) - 1) := by
  have h1 : 0 < √(2 * Real.pi) := by positivity
  have h2 : 0 < √(2 * ε) := by positivity
  have h3 : Real.exp ε = Real.exp (-3 * ε) * Real.exp (2 * √(2 * ε) ^ 2) := by
    rw [← Real.exp_add, Real.sq_sqrt (by positivity)]; congr 1; ring
  rw [printedEndpoint, necThreshold, crossFun, sqrt_split ε, h3]
  field_simp
  ring

private lemma hasDerivAt_crossFun (t : ℝ) : HasDerivAt crossFun
    (√(2 * Real.pi) * Real.exp (2 * t ^ 2) * ((1 + 4 * t ^ 2) * Phi (-t) - t * phi t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * t) t := by
    refine ((hasDerivAt_pow 2 t).const_mul 2).congr_deriv ?_
    norm_num; ring
  refine ((((hasDerivAt_id t).const_mul (√(2 * Real.pi))).mul h1.exp).mul (hasDerivAt_tail t)).congr_deriv ?_
  simp only [id, Pi.mul_apply]
  ring

/-- `X` is strictly increasing. This uses the lower Mills inequality. -/
private lemma crossFun_strictMonoOn : StrictMonoOn crossFun (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun t _ => (hasDerivAt_crossFun t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht
  have ht : 0 < t := ht
  rw [(hasDerivAt_crossFun t).deriv]
  have h1 := mills_lt_Phi_neg ht
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h1
  have h2 : 0 < 3 * t ^ 2 * Phi (-t) := by have := Phi_pos (-t); positivity
  have : 0 < (1 + 4 * t ^ 2) * Phi (-t) - t * phi t := by linarith
  positivity

/-- **The Mills range is inside the exact range.** -/
theorem mills_lt_necThreshold {ε : ℝ} (hε : 0 < ε) : 1 / 2 - 1 / √(4 * Real.pi * ε) < necThreshold ε := by
  have h2 : 0 < √(2 * ε) := by positivity
  have h := mul_lt_mul_of_pos_left (Phi_neg_lt_mills h2) (Real.exp_pos ε)
  have h3 : Real.exp ε * Real.exp (-√(2 * ε) ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, Real.sq_sqrt (by positivity), ← Real.exp_zero]; congr 1; ring
  have h4 : Real.exp ε * (phi (√(2 * ε)) / √(2 * ε)) = 1 / √(4 * Real.pi * ε) := by
    rw [phi_eq, sqrt_split ε]
    calc _ = Real.exp ε * Real.exp (-√(2 * ε) ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ / √(2 * ε)) := by ring
      _ = _ := by rw [h3]; field_simp
  rw [h4] at h
  unfold necThreshold; linarith

/-- The exact threshold is strictly increasing in the budget. -/
theorem necThreshold_strictMonoOn : StrictMonoOn necThreshold (Ioi 0) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (t ^ 2 / 2) * Phi (-t)) (Real.exp (t ^ 2 / 2) * (t * Phi (-t) - phi t)) t :=
    fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
      simp
    refine (h1.exp.mul (hasDerivAt_tail t)).congr_deriv ?_
    ring
  have hanti : StrictAntiOn (fun t => Real.exp (t ^ 2 / 2) * Phi (-t)) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioi] at ht
    have ht : 0 < t := ht
    rw [(hd t).deriv]
    have h1 := Phi_neg_lt_mills ht
    rw [lt_div_iff₀ ht] at h1
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  intro a ha b hb hab
  have ha : 0 < a := ha
  have hb : 0 < b := hb
  have h := hanti (show 0 < √(2 * a) by positivity) (show 0 < √(2 * b) by positivity)
    (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  simp only [Real.sq_sqrt (show 0 ≤ 2 * a by positivity), Real.sq_sqrt (show 0 ≤ 2 * b by positivity)] at h
  rw [mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero] at h
  unfold necThreshold; linarith

theorem continuous_necThreshold : Continuous necThreshold := by
  have := continuous_Phi
  unfold necThreshold
  fun_prop

/-! ### Part D: certified numbers -/

private lemma sqrt_two_mul {t : ℝ} (ht : 0 ≤ t) : √(2 * (t ^ 2 / 2)) = t := by
  rw [mul_div_cancel₀ _ (two_ne_zero), Real.sqrt_sq ht]

private lemma sqrt_two_pi_bounds : 2.506628274631 ≤ √(2 * Real.pi) ∧ √(2 * Real.pi) ≤ 2.506628274632 := by
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith
  · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith

/-- The scaled tail `√(2π) Φ(-t)` from the alternating series. -/
private lemma scaled_tail_bounds {t : ℝ} (ht : 0 ≤ t) :
    2.506628274631 / 2 - gaussSeries 9 t ≤ √(2 * Real.pi) * Phi (-t) ∧
      √(2 * Real.pi) * Phi (-t) ≤ 2.506628274632 / 2 - gaussSeries 8 t := by
  have hs : 0 < √(2 * Real.pi) := by positivity
  obtain ⟨p1, p2⟩ := sqrt_two_pi_bounds
  have e1 := mul_nonneg hs.le (Phi_series_alternating 8 ht)
  have e2 := mul_nonneg hs.le (Phi_series_alternating 9 ht)
  have h : ∀ S : ℝ, √(2 * Real.pi) * (Phi t - 1 / 2 - (√(2 * Real.pi))⁻¹ * S) = √(2 * Real.pi) * Phi t - √(2 * Real.pi) / 2 - S :=
    fun S => by field_simp
  rw [show ((-1 : ℝ)) ^ 8 = 1 by norm_num, one_mul, h] at e1
  rw [show ((-1 : ℝ)) ^ 9 = -1 by norm_num, mul_left_comm, h] at e2
  rw [Phi_neg, mul_sub, mul_one]
  constructor <;> linarith

private lemma exp_between {x a b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (ha : a ≤ ∑ i ∈ Finset.range 12, x ^ i / (i.factorial : ℝ))
    (hb : ∑ i ∈ Finset.range 12, x ^ i / (i.factorial : ℝ) + x ^ 12 * ((12 : ℕ) + 1) / ((12 : ℕ).factorial * (12 : ℕ)) ≤ b) :
    a ≤ Real.exp x ∧ Real.exp x ≤ b :=
  ⟨ha.trans (Real.sum_le_exp_of_nonneg h0 12), (Real.exp_bound' h0 h1 (n := 12) (by norm_num)).trans hb⟩

private lemma crossFun_low : crossFun 0.6576 < 1 := by
  obtain ⟨-, h⟩ := scaled_tail_bounds (t := 0.6576) (by norm_num)
  obtain ⟨-, h1⟩ := exp_between (x := 2 * 0.6576 ^ 2) (a := 0) (b := 2.374711) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 : 2.506628274632 / 2 - gaussSeries 8 0.6576 ≤ 0.6402 := by
    norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  calc crossFun 0.6576 = 0.6576 * (Real.exp (2 * 0.6576 ^ 2) * (√(2 * Real.pi) * Phi (-0.6576))) := by rw [crossFun]; ring
    _ ≤ 0.6576 * (2.374711 * 0.6402) := by
      have := Phi_pos (-0.6576)
      gcongr
      exact h.trans h2
    _ < 1 := by norm_num

private lemma crossFun_high : 1 < crossFun 0.6577 := by
  obtain ⟨h, -⟩ := scaled_tail_bounds (t := 0.6577) (by norm_num)
  obtain ⟨h1, -⟩ := exp_between (x := 2 * 0.6577 ^ 2) (a := 2.375335) (b := 3) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 : 0.640103 ≤ 2.506628274631 / 2 - gaussSeries 9 0.6577 := by
    norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  calc (1 : ℝ) < 0.6577 * (2.375335 * 0.640103) := by norm_num
    _ ≤ 0.6577 * (Real.exp (2 * 0.6577 ^ 2) * (√(2 * Real.pi) * Phi (-0.6577))) := by
      have := Phi_pos (-0.6577)
      gcongr
      exact h2.trans h
    _ = crossFun 0.6577 := by rw [crossFun]; ring

private lemma nec_low : 0.18295 < necThreshold (0.6576 ^ 2 / 2) := by
  obtain ⟨-, h⟩ := scaled_tail_bounds (t := 0.6576) (by norm_num)
  obtain ⟨-, h1⟩ := exp_between (x := 0.6576 ^ 2 / 2) (a := 0) (b := 1.2413741) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 : 2.506628274632 / 2 - gaussSeries 8 0.6576 ≤ 0.64018703 := by
    norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  have h3 : Phi (-0.6576) ≤ 0.2553977 := by
    have h4 := (mul_le_mul_of_nonneg_right sqrt_two_pi_bounds.1 (Phi_pos (-0.6576)).le).trans (h.trans h2)
    norm_num at h4 ⊢
    linarith
  have h5 := mul_le_mul h1 h3 (Phi_pos _).le (by norm_num)
  rw [necThreshold, sqrt_two_mul (by norm_num)]
  norm_num at h5 ⊢
  linarith

private lemma nec_high : necThreshold (0.6577 ^ 2 / 2) < 0.18298 := by
  obtain ⟨h, -⟩ := scaled_tail_bounds (t := 0.6577) (by norm_num)
  obtain ⟨h1, -⟩ := exp_between (x := 0.6577 ^ 2 / 2) (a := 1.2414557) (b := 2) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 : 0.640106 ≤ 2.506628274631 / 2 - gaussSeries 9 0.6577 := by
    norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]
  have h3 : 0.255365 ≤ Phi (-0.6577) := by
    have h4 := (h2.trans h).trans (mul_le_mul_of_nonneg_right sqrt_two_pi_bounds.2 (Phi_pos (-0.6577)).le)
    norm_num at h4 ⊢
    linarith
  have h5 := mul_le_mul h1 h3 (by norm_num) (Real.exp_pos _).le
  rw [necThreshold, sqrt_two_mul (by norm_num)]
  norm_num at h5 ⊢
  linarith

/-! ### Part E: where the printed range is inside the exact range -/

/-- **The unique crossing.** There is exactly one budget `ε > 0` at which the printed endpoint is the exact threshold. -/
theorem existsUnique_printed_eq_nec : ∃! ε, 0 < ε ∧ printedEndpoint ε = necThreshold ε := by
  have hX : ∀ ε, 0 < ε → (printedEndpoint ε = necThreshold ε ↔ crossFun (√(2 * ε)) = 1) := fun ε hε => by
    have h1 : 0 < Real.exp (-3 * ε) / √(4 * Real.pi * ε) := by positivity
    rw [← sub_eq_zero, printed_sub_nec hε, mul_eq_zero, sub_eq_zero]
    exact or_iff_right h1.ne'
  obtain ⟨t, ht, hXt⟩ := intermediate_value_Icc (show (0.6576 : ℝ) ≤ 0.6577 by norm_num)
    (fun t _ => (hasDerivAt_crossFun t).continuousAt.continuousWithinAt) (show (1 : ℝ) ∈ Icc _ _ from ⟨crossFun_low.le, crossFun_high.le⟩)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  refine ⟨t ^ 2 / 2, ⟨by positivity, (hX _ (by positivity)).2 (by rw [sqrt_two_mul ht0.le]; exact hXt)⟩, fun ε hε => ?_⟩
  have h1 := (hX ε hε.1).1 hε.2
  have hε0 := hε.1
  have h2 : √(2 * ε) = t := crossFun_strictMonoOn.injOn (show 0 < √(2 * ε) by positivity) ht0 (h1.trans hXt.symm)
  rw [← h2, Real.sq_sqrt (by positivity)]
  ring

/-- The crossing `ε*`: the only budget `ε > 0` with `printedEndpoint ε = necThreshold ε`. -/
noncomputable def necCrossing : ℝ := existsUnique_printed_eq_nec.choose

/-- The defining property of `ε*`. -/
theorem necCrossing_spec : 0 < necCrossing ∧ printedEndpoint necCrossing = necThreshold necCrossing :=
  existsUnique_printed_eq_nec.choose_spec.1

private lemma crossFun_necCrossing : crossFun (√(2 * necCrossing)) = 1 := by
  obtain ⟨h0, h⟩ := necCrossing_spec
  have h1 : 0 < Real.exp (-3 * necCrossing) / √(4 * Real.pi * necCrossing) := by positivity
  rw [← sub_eq_zero, printed_sub_nec h0, mul_eq_zero, sub_eq_zero] at h
  exact h.resolve_left h1.ne'

/-- **Above the crossing the printed range is too large.** -/
theorem nec_lt_printed_iff {ε : ℝ} (hε : 0 < ε) : necThreshold ε < printedEndpoint ε ↔ necCrossing < ε := by
  have h0 := necCrossing_spec.1
  have h1 : 0 < Real.exp (-3 * ε) / √(4 * Real.pi * ε) := by positivity
  rw [← sub_pos, printed_sub_nec hε, mul_pos_iff_of_pos_left h1, sub_pos, ← crossFun_necCrossing,
    crossFun_strictMonoOn.lt_iff_lt (show 0 < √(2 * necCrossing) by positivity) (show 0 < √(2 * ε) by positivity),
    Real.sqrt_lt_sqrt_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Up to the crossing the printed range is inside the exact range.** -/
theorem printed_le_nec_iff {ε : ℝ} (hε : 0 < ε) : printedEndpoint ε ≤ necThreshold ε ↔ ε ≤ necCrossing := by
  rw [← not_lt, nec_lt_printed_iff hε, not_lt]

private lemma necCrossing_between : 0.6576 ^ 2 / 2 < necCrossing ∧ necCrossing < 0.6577 ^ 2 / 2 := by
  have h0 := necCrossing_spec.1
  have hs : 0 < √(2 * necCrossing) := by positivity
  have hsq : √(2 * necCrossing) ^ 2 = 2 * necCrossing := Real.sq_sqrt (by positivity)
  have h1 := (crossFun_strictMonoOn.lt_iff_lt (show (0 : ℝ) < 0.6576 by norm_num) hs).1 (by rw [crossFun_necCrossing]; exact crossFun_low)
  have h2 := (crossFun_strictMonoOn.lt_iff_lt hs (show (0 : ℝ) < 0.6577 by norm_num)).1 (by rw [crossFun_necCrossing]; exact crossFun_high)
  constructor <;> nlinarith

/-- `0.2162 < ε* < 0.2163`. -/
theorem necCrossing_bounds : 0.2162 < necCrossing ∧ necCrossing < 0.2163 := by
  obtain ⟨h1, h2⟩ := necCrossing_between
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- The common value at the crossing: `0.18295 < necThreshold ε* < 0.18298`. -/
theorem necThreshold_crossing_bounds : 0.18295 < necThreshold necCrossing ∧ necThreshold necCrossing < 0.18298 := by
  obtain ⟨h1, h2⟩ := necCrossing_between
  have h0 := necCrossing_spec.1
  exact ⟨nec_low.trans (necThreshold_strictMonoOn (show (0 : ℝ) < 0.6576 ^ 2 / 2 by norm_num) h0 h1),
    (necThreshold_strictMonoOn h0 (show (0 : ℝ) < 0.6577 ^ 2 / 2 by norm_num) h2).trans nec_high⟩

/-- For `ε ≥ 0.2163` (so for each `ε ≥ 1/4`) some `δ` is above the exact threshold and in the printed range. -/
theorem exists_between_of_large {ε : ℝ} (h : 0.2163 ≤ ε) : ∃ δ, necThreshold ε < δ ∧ δ < printedEndpoint ε :=
  exists_between ((nec_lt_printed_iff (lt_of_lt_of_le (by norm_num) h)).2 (necCrossing_bounds.2.trans_le h))

/-- For `0 < ε ≤ 0.2162` (so for each `ε ≤ 1/5`) the printed range is inside the exact range. -/
theorem printed_le_nec_of_small {ε : ℝ} (h0 : 0 < ε) (h : ε ≤ 0.2162) : printedEndpoint ε ≤ necThreshold ε :=
  (printed_le_nec_iff h0).2 (h.trans necCrossing_bounds.1.le)

/-- **Small `δ`.** Each `δ` in the printed range with `δ ≤ 0.18295` is in the exact range. -/
theorem le_necThreshold_of_small {ε δ : ℝ} (hε : 0 < ε) (h : δ < printedEndpoint ε) (hδ : δ ≤ 0.18295) : δ ≤ necThreshold ε := by
  rcases le_or_gt ε necCrossing with h1 | h1
  · exact h.le.trans ((printed_le_nec_iff hε).2 h1)
  · exact (hδ.trans necThreshold_crossing_bounds.1.le).trans (necThreshold_strictMonoOn necCrossing_spec.1 hε h1).le

/-- The printed endpoint is below `1/2`. -/
theorem printedEndpoint_lt_half {ε : ℝ} (hε : 0 < ε) : printedEndpoint ε < 1 / 2 := by
  have : 0 < Real.exp (-3 * ε) / √(4 * Real.pi * ε) := by positivity
  unfold printedEndpoint; linarith

/-- For `δ < 1/2` and `ε ≥ 1/(4π(1/2 - δ)²)` the value `δ` is in the exact range. -/
theorem le_necThreshold_of_large {ε δ : ℝ} (hδ : δ < 1 / 2) (h : 1 / (4 * Real.pi * (1 / 2 - δ) ^ 2) ≤ ε) : δ ≤ necThreshold ε := by
  have hd : 0 < 1 / 2 - δ := by linarith
  have h0 : 0 < 1 / (4 * Real.pi * (1 / 2 - δ) ^ 2) := by positivity
  have hε0 : 0 < ε := h0.trans_le h
  refine le_trans ?_ (mills_lt_necThreshold hε0).le
  have h1 : 1 / (1 / 2 - δ) ≤ √(4 * Real.pi * ε) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (1 / (1 / 2 - δ)) ^ 2 = 4 * Real.pi * (1 / (4 * Real.pi * (1 / 2 - δ) ^ 2)) := by field_simp
      _ ≤ 4 * Real.pi * ε := by gcongr
  have h2 : 1 / √(4 * Real.pi * ε) ≤ 1 / 2 - δ := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hd] at h1
    linarith
  linarith

/-- **The `δ` that have a violation.** A budget `ε > 0` with `necThreshold ε < δ < printedEndpoint ε` exists if and only if
`necThreshold ε* < δ < 1/2`. -/
theorem exists_between_iff {δ : ℝ} :
    (∃ ε, 0 < ε ∧ necThreshold ε < δ ∧ δ < printedEndpoint ε) ↔ necThreshold necCrossing < δ ∧ δ < 1 / 2 := by
  have h0 := necCrossing_spec.1
  constructor
  · rintro ⟨ε, hε, h1, h2⟩
    exact ⟨(necThreshold_strictMonoOn h0 hε ((nec_lt_printed_iff hε).1 (h1.trans h2))).trans h1, h2.trans (printedEndpoint_lt_half hε)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨ε₁, hε₁, heq⟩ := intermediate_value_Icc (le_max_left necCrossing (1 / (4 * Real.pi * (1 / 2 - δ) ^ 2))) continuous_necThreshold.continuousOn
      (show δ ∈ Icc _ _ from ⟨h1.le, le_necThreshold_of_large h2 (le_max_right _ _)⟩)
    have h3 : necCrossing < ε₁ := by
      refine lt_of_le_of_ne hε₁.1 fun h => ?_
      rw [h, heq] at h1
      exact lt_irrefl _ h1
    have h10 : 0 < ε₁ := h0.trans h3
    have hc : ContinuousAt printedEndpoint ε₁ := by
      have : √(4 * Real.pi * ε₁) ≠ 0 := by positivity
      unfold printedEndpoint
      fun_prop (disch := assumption)
    have h4 : δ < printedEndpoint ε₁ := by rw [← heq]; exact (nec_lt_printed_iff h10).2 h3
    have h5 : ∀ᶠ ε in 𝓝[<] ε₁, δ < printedEndpoint ε := (hc.eventually (lt_mem_nhds h4)).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, hε, hε2⟩ := (h5.and (Ioo_mem_nhdsLT h10)).exists
    exact ⟨ε, hε2.1, by rw [← heq]; exact necThreshold_strictMonoOn hε2.1 h10 hε2.2, hε⟩

/-! ### Part F: the printed statement for the mechanism -/

section Printed

variable {D : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Mills range is sufficient.** Replace the factor `e^{-3ε}` in the printed endpoint by `1`. This gives the Mills endpoint
`1/2 - 1/√(4πε)`. For a positive attained sensitivity, the lower bound is true if `0 ≤ δ ≤ 1/2 - 1/√(4πε)`. -/
theorem necessary_scale_of_mills {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 ≤ δ) (h : δ ≤ 1 / 2 - 1 / √(4 * Real.pi * ε))
    {Adj : D → D → Prop} {f : D → E} (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) {σ : ℝ} (hσ : 0 < σ)
    (hDP : DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f)) : Δ / √(2 * ε) ≤ σ :=
  (necessary_scale_iff hΔ hε hδ hf hatt).2 (h.trans (mills_lt_necThreshold hε).le) σ hσ hDP

/-- **What stays valid for large budgets, with an explicit budget.** Let a pair reach the sensitivity `Δ > 0`. For `0 ≤ δ < 1/2` and
`ε ≥ 1/(4π(1/2 - δ)²)` the scale of each `(ε, δ)`-DP Gaussian mechanism is at least `Δ/√(2ε)`. -/
theorem necessary_scale_of_large {Δ ε δ : ℝ} (hΔ : 0 < Δ) (h0 : 0 ≤ δ) (h1 : δ < 1 / 2)
    (hε : 1 / (4 * Real.pi * (1 / 2 - δ) ^ 2) ≤ ε) {Adj : D → D → Prop} {f : D → E} (hf : Sens Adj Δ f)
    (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) {σ : ℝ} (hσ : 0 < σ)
    (hDP : DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f)) : Δ / √(2 * ε) ≤ σ := by
  have hd : 0 < 1 / 2 - δ := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  exact (necessary_scale_iff hΔ hε0 h0 hf hatt).2 (le_necThreshold_of_large h1 hε) σ hσ hDP

/-- **What stays valid for large budgets.** For each `δ` in `[0, 1/2)` there is a budget `ε₀` such that for each `ε ≥ ε₀` and
each query with an attained sensitivity `Δ > 0`, the scale of each `(ε, δ)`-DP Gaussian mechanism is at least `Δ/√(2ε)`. The
proof uses `ε₀ = 1/(4π(1/2 - δ)²)`. -/
theorem necessary_scale_eventually {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) : ∃ ε₀, 0 < ε₀ ∧ ∀ ε, ε₀ ≤ ε →
    ∀ {Δ : ℝ}, 0 < Δ → ∀ {Adj : D → D → Prop} {f : D → E}, Sens Adj Δ f → (∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) →
      ∀ σ, ∀ hσ : 0 < σ, DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f) → Δ / √(2 * ε) ≤ σ := by
  have hd : 0 < 1 / 2 - δ := by linarith
  exact ⟨_, by positivity, fun ε hε {Δ} hΔ {Adj f} hf hatt σ hσ hDP => necessary_scale_of_large hΔ h0 h1 hε hf hatt hσ hDP⟩

/-- **The printed range at one budget.** For each query with an attained sensitivity `Δ > 0`: the printed statement at the budget `ε`
is true for all `δ` in the printed range if and only if `ε ≤ ε*`. (For a small `ε` the printed range is empty.) -/
theorem printed_range_iff {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) {Adj : D → D → Prop} {f : D → E}
    (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) :
    (∀ δ, 0 < δ → δ < printedEndpoint ε → ∀ σ, ∀ hσ : 0 < σ,
      DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f) → Δ / √(2 * ε) ≤ σ) ↔ ε ≤ necCrossing := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨δ, h1, h2⟩ := exists_between ((nec_lt_printed_iff hε).2 (not_le.1 hcon))
    have h0 := (necThreshold_pos hε).trans h1
    exact absurd ((necessary_scale_iff hΔ hε h0.le hf hatt).1 (h δ h0 h2)) (not_le.2 h1)
  · intro h δ h0 h1
    exact (necessary_scale_iff hΔ hε h0.le hf hatt).2 (h1.le.trans ((printed_le_nec_iff hε).2 h))

/-- **The printed statement holds for small `δ`.** Let a pair reach the sensitivity `Δ > 0`, and let `ε > 0`. If `0 < δ ≤ 0.18295` and
`δ` is also in the printed range (`δ < printedEndpoint ε`), the conclusion is true. -/
theorem printed_of_small_delta {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (h0 : 0 < δ) (h : δ < printedEndpoint ε) (hδ : δ ≤ 0.18295)
    {Adj : D → D → Prop} {f : D → E} (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) {σ : ℝ} (hσ : 0 < σ)
    (hDP : DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f)) : Δ / √(2 * ε) ≤ σ :=
  (necessary_scale_iff hΔ hε h0.le hf hatt).2 (le_necThreshold_of_small hε h hδ) σ hσ hDP

/-- **The exact set of the `δ` with a counterexample.** For each query with an attained sensitivity `Δ > 0`: some budget `ε > 0` has `δ`
in its printed range and has an `(ε, δ)`-DP Gaussian mechanism with a scale below `Δ/√(2ε)`, if and only if
`necThreshold ε* < δ < 1/2`. -/
theorem printed_counterexample_delta_iff {Δ δ : ℝ} (hΔ : 0 < Δ) (h0 : 0 < δ) {Adj : D → D → Prop} {f : D → E}
    (hf : Sens Adj Δ f) (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) :
    (∃ ε, 0 < ε ∧ δ < printedEndpoint ε ∧ ∃ σ, ∃ hσ : 0 < σ, σ < Δ / √(2 * ε) ∧
      DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f)) ↔ necThreshold necCrossing < δ ∧ δ < 1 / 2 := by
  rw [← exists_between_iff]
  constructor
  · rintro ⟨ε, hε, h1, σ, hσ, h2, h3⟩
    refine ⟨ε, hε, ?_, h1⟩
    by_contra hcon
    exact absurd ((necessary_scale_iff hΔ hε h0.le hf hatt).2 (not_lt.1 hcon) σ hσ h3) (not_le.2 h2)
  · rintro ⟨ε, hε, h1, h2⟩
    obtain ⟨σ, hσ, h3, h4⟩ := exists_small_scale_dp hΔ hε h1 hf
    exact ⟨ε, hε, h2, σ, hσ, h3, h4⟩

end Printed

/-! ### Part G: the concrete instance -/

/-- `2/5` is in the printed range at `ε = 1`. -/
theorem two_fifths_lt_printedEndpoint : 2 / 5 < printedEndpoint 1 := by
  have h1 : (3 : ℝ) ≤ √(4 * Real.pi * 1) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have h2 : Real.exp (-3 * 1) ≤ 1 / 4 := by
    rw [show (-3 * 1 : ℝ) = -3 by norm_num, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (3 : ℝ)
    norm_num at this ⊢
    linarith
  have h3 : Real.exp (-3 * 1) / √(4 * Real.pi * 1) ≤ 1 / 4 / 3 := div_le_div₀ (by norm_num) h2 (by norm_num) h1
  unfold printedEndpoint
  linarith

private lemma inv_sqrt_two_pi_bounds : 0.39 ≤ (√(2 * Real.pi))⁻¹ ∧ (√(2 * Real.pi))⁻¹ ≤ 0.4 := by
  have h0 : 0 < √(2 * Real.pi) := by positivity
  obtain ⟨h1, h2⟩ := sqrt_two_pi_bounds
  constructor
  · rw [le_inv_comm₀ (by norm_num) h0]; norm_num at h2 ⊢; linarith
  · rw [inv_le_comm₀ h0 (by norm_num)]; norm_num at h1 ⊢; linarith

/-- The exact threshold at `ε = 1` is below `2/5`, so the instance agrees with `necessary_scale_iff`. -/
theorem necThreshold_one_lt : necThreshold 1 < 2 / 5 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h14 : 1.4 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h := mul_lt_mul_of_pos_left (mills_lt_Phi_neg (show 0 < √2 by positivity)) (Real.exp_pos 1)
  have h3 : Real.exp 1 * Real.exp (-√2 ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, hs, ← Real.exp_zero]; norm_num
  have h4 : Real.exp 1 * (√2 / (1 + √2 ^ 2) * phi (√2)) = √2 / 3 * (√(2 * Real.pi))⁻¹ := by
    rw [phi_eq]
    calc _ = Real.exp 1 * Real.exp (-√2 ^ 2 / 2) * (√2 / (1 + √2 ^ 2) * (√(2 * Real.pi))⁻¹) := by ring
      _ = _ := by rw [h3, hs]; ring
  have h5 : 1.4 / 3 * 0.39 ≤ √2 / 3 * (√(2 * Real.pi))⁻¹ := by
    have := inv_sqrt_two_pi_bounds.1
    gcongr
  rw [h4] at h
  have h6 : (0.1 : ℝ) < 1.4 / 3 * 0.39 := by norm_num
  rw [necThreshold, mul_one]
  linarith

/-- The exact profile of the instance: at `Δ = ε = 1` and `σ = 2/3` it is `Φ(1/12) - e Φ(-17/12)`, and it is below `2/5`. -/
theorem calibProfile_two_thirds : calibProfile (2 / 3) 1 = Phi (1 / 12) - Real.exp 1 * Phi (-(17 / 12)) ∧
    calibProfile (2 / 3) 1 < 2 / 5 := by
  have heq : calibProfile (2 / 3) 1 = Phi (1 / 12) - Real.exp 1 * Phi (-(17 / 12)) := by
    rw [calibProfile]; norm_num
  refine ⟨heq, ?_⟩
  obtain ⟨k1, k2⟩ := inv_sqrt_two_pi_bounds
  -- the first term: one term of the series
  have h1 : Phi (1 / 12) ≤ 1 / 2 + (√(2 * Real.pi))⁻¹ * (1 / 12) := by
    have h := Phi_series_alternating 1 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    norm_num [gaussSeries] at h ⊢
    linarith
  -- the second term: the lower Mills inequality; the exponent is `1 - 289/288 = -1/288`
  have h2 := mul_lt_mul_of_pos_left (mills_lt_Phi_neg (show (0 : ℝ) < 17 / 12 by norm_num)) (Real.exp_pos 1)
  have h3 : 287 / 288 ≤ Real.exp 1 * Real.exp (-(17 / 12 : ℝ) ^ 2 / 2) := by
    rw [← Real.exp_add]
    have := Real.add_one_le_exp (1 + -(17 / 12 : ℝ) ^ 2 / 2)
    norm_num at this ⊢
    linarith
  have h4 : 287 / 288 * (17 / 12 / (1 + (17 / 12) ^ 2) * (√(2 * Real.pi))⁻¹) ≤
      Real.exp 1 * (17 / 12 / (1 + (17 / 12) ^ 2) * phi (17 / 12)) := by
    rw [phi_eq]
    calc _ ≤ Real.exp 1 * Real.exp (-(17 / 12 : ℝ) ^ 2 / 2) * (17 / 12 / (1 + (17 / 12) ^ 2) * (√(2 * Real.pi))⁻¹) := by gcongr
      _ = _ := by ring
  rw [heq]
  norm_num at h1 h2 h4 k1 ⊢
  linarith

/-- The scale `2/3` is below `Δ/√(2ε) = 1/√2`. -/
theorem two_thirds_lt : (2 / 3 : ℝ) < 1 / √(2 * 1) := by
  have h : √(2 * 1 : ℝ) < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- **The concrete instance.** `Δ = 1`, `ε = 1`, `δ = 2/5`, `σ = 2/3`: the value `2/5` is in the printed range, the mechanism is
`(1, 2/5)`-DP for each query with the sensitivity bound `1`, and the scale is below `1/√2`. -/
theorem printed_fails_instance {D : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Adj : D → D → Prop} {f : D → E} (hf : Sens Adj 1 f) :
    (0 : ℝ) < 2 / 5 ∧ 2 / 5 < printedEndpoint 1 ∧
      DP Adj (Curve.approx 1 (ENNReal.ofReal (2 / 5))) (gaussScaleMech (show (0 : ℝ) < 2 / 3 by norm_num) f) ∧
      (2 / 3 : ℝ) < 1 / √(2 * 1) := by
  refine ⟨by norm_num, two_fifths_lt_printedEndpoint, gaussScaleMech_dp one_pos one_pos _ hf ?_, two_thirds_lt⟩
  rw [one_mul, div_one]
  exact calibProfile_two_thirds.2.le

/-- **The instance for the identity query on `ℝ`.** Two inputs are neighbours if their distance is exactly `1`. The relation is
symmetric, and the sensitivity `1` is attained. -/
theorem printed_fails_real : (∀ a b : ℝ, dist a b = 1 → dist b a = 1) ∧ Sens (fun a b : ℝ => dist a b = 1) 1 id ∧
    (∃ a b : ℝ, dist a b = 1 ∧ dist (id a) (id b) = 1) ∧ (0 : ℝ) < 2 / 5 ∧ 2 / 5 < printedEndpoint 1 ∧
    DP (fun a b : ℝ => dist a b = 1) (Curve.approx 1 (ENNReal.ofReal (2 / 5)))
      (gaussScaleMech (show (0 : ℝ) < 2 / 3 by norm_num) (id : ℝ → ℝ)) ∧ (2 / 3 : ℝ) < 1 / √(2 * 1) := by
  have hf : Sens (fun a b : ℝ => dist a b = 1) 1 id := fun a b h => le_of_eq h
  exact ⟨fun a b h => by rw [dist_comm]; exact h, hf, ⟨0, 1, by simp, by simp⟩, printed_fails_instance hf⟩

/-- **The printed statement for positive attained sensitivities and positive scales** (a proposition, not a theorem). For
each data type, each symmetric neighbour relation, each query into
`ℝ^d` whose sensitivity `Δ > 0` is attained, each `ε > 0`, each `δ` with `0 < δ < 1/2 - e^{-3ε}/√(4πε)` and each `σ > 0`: if
`f(x) + N(0, σ² I)` is `(ε, δ)`-DP, then `σ ≥ Δ/√(2ε)`. -/
def PrintedNecessaryScale : Prop :=
  ∀ (X : Type) (Adj : X → X → Prop) (d : ℕ) (f : X → EuclideanSpace ℝ (Fin d)) (Δ ε δ σ : ℝ) (hσ : 0 < σ),
    (∀ a b, Adj a b → Adj b a) → 0 < Δ → Sens Adj Δ f → (∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) →
    0 < ε → 0 < δ → δ < printedEndpoint ε →
    DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (gaussScaleMech hσ f) → Δ / √(2 * ε) ≤ σ

/-- **The printed range admits a counterexample.** The inequality as printed fails for `Δ = 1`, `ε = 1`, `δ = 2/5`, `σ = 2/3`. -/
theorem not_printedNecessaryScale : ¬ PrintedNecessaryScale := by
  intro h
  have hf : Sens (fun a b : EuclideanSpace ℝ (Fin 1) => dist a b = 1) 1 id := fun a b h => le_of_eq h
  obtain ⟨h0, h1, h2, h3⟩ := printed_fails_instance hf
  refine absurd (h _ _ 1 id 1 1 (2 / 5) (2 / 3) (by norm_num) (fun a b hab => by rw [dist_comm]; exact hab) one_pos hf
    ⟨0, EuclideanSpace.single 0 1, ?_, ?_⟩ one_pos h0 h1 h2) (not_le.2 h3)
  all_goals simp [dist_eq_norm]

end DPLean
