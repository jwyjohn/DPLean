import DPLean.Core.GaussianProfile
import DPLean.Paper.Result6

/-!
# Result 6 with the Gaussian profile

Proposition 6 of the paper gives the carrier bound with the explicit Gaussian profile:
`δ(ε) ≤ q · δ_Gauss(ε; a / s)`.

* `prop6_upper_gauss`: the upper bound of Proposition 6 for Gaussian noise. The
  unsampled branch `R` is arbitrary (it holds the carrier).
* `prop6_no_carrier_gauss`: with no carrier the full amplification holds, with the
  Gaussian profile.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DPLean.Paper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian output with the centre `y` and the standard deviation `s`. -/
noncomputable def gaussOut (s : ℝ) (hs : 0 < s) (y : E) : Measure E :=
  (ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech id y

/-- Two Gaussian outputs whose centres differ by at most `a` are
`(ε, δ_Gauss(ε; a / s))`-close. -/
theorem gaussOut_indist {s : ℝ} (hs : 0 < s) {a : ℝ} (ha : 0 < a) {y y' : E}
    (hy : dist y y' ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    Indist (Curve.approx ε (deltaGauss ε (a / s))) (gaussOut s hs y) (gaussOut s hs y') := by
  have hf : Sens (fun u v : E => dist u v ≤ a) a (id : E → E) := fun _ _ h => h
  exact gaussian_mechanism_approx hs ha hf hε hy

/-- **Proposition 6, upper bound, Gaussian form.** The coarse unit is sampled with
probability `q`. If it is not sampled, the output has the distribution `R` for both
data sets. If it is sampled, the outputs are Gaussians whose centres differ by at most
`a` (the shift of the protected fine unit). Then for each `ε ≥ 0`:
`δ(ε) ≤ q · δ_Gauss(ε; a / s)`.

The inequality holds for each weight `q` and each measure `R`. For the sampling
reading take `q ≤ 1` and a probability measure `R`. The other direction is the same
statement with `y` and `y'` swapped. -/
theorem prop6_upper_gauss {q : ℝ≥0∞} {ε : ℝ} (hε : 0 ≤ ε) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (R : Measure E) {y y' : E} (hy : dist y y' ≤ a) :
    Indist (Curve.approx ε (q * deltaGauss ε (a / s)))
      (mix q R (gaussOut s hs y)) (mix q R (gaussOut s hs y')) := by
  exact (gaussOut_indist hs ha hy hε).mix_common hε q R

/-- **Proposition 6, no carrier, Gaussian form.** If the unsampled branch is the output
without the fine unit (no carrier), the full amplification holds:
`ε' = log (1 + q (e^ε - 1))` and `δ' = q · δ_Gauss(ε; a / s)`.

This is the direction "add the fine unit". Both directions together are
`prop6_no_carrier_gauss_symm`. -/
theorem prop6_no_carrier_gauss {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) {y y' : E} (hy : dist y y' ≤ a) :
    Indist
      (Curve.approx (Real.log (1 + q * (Real.exp ε - 1)))
        (ENNReal.ofReal q * deltaGauss ε (a / s)))
      (gaussOut s hs y) (mix (ENNReal.ofReal q) (gaussOut s hs y) (gaussOut s hs y')) := by
  exact (gaussOut_indist hs ha hy hε).mix_amplify hε hq0 hq1

/-- **Proposition 6, no carrier, Gaussian form, both directions.** The bound of
`prop6_no_carrier_gauss` holds in the two directions (add the fine unit, or remove
it). The reverse direction uses the Gaussian pair with the centres swapped. -/
theorem prop6_no_carrier_gauss_symm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) {y y' : E} (hy : dist y y' ≤ a) :
    SymIndist
      (Curve.approx (Real.log (1 + q * (Real.exp ε - 1)))
        (ENNReal.ofReal q * deltaGauss ε (a / s)))
      (gaussOut s hs y) (mix (ENNReal.ofReal q) (gaussOut s hs y) (gaussOut s hs y')) := by
  refine ⟨prop6_no_carrier_gauss hq0 hq1 hε ha hs hy, ?_⟩
  have hν : IsProbabilityMeasure
      (ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).ν := by
    show IsProbabilityMeasure (isoGaussian E s)
    infer_instance
  have : IsProbabilityMeasure (gaussOut s hs y) := by unfold gaussOut; infer_instance
  have : IsProbabilityMeasure (gaussOut s hs y') := by unfold gaussOut; infer_instance
  exact (gaussOut_indist hs ha (by rwa [dist_comm]) hε).mix_amplify_symm hε hq0 hq1

end DPLean.Paper
