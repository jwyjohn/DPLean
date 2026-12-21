import DPLean.Core.GaussianComposition
import DPLean.Core.GaussianTight

/-!
# Gaussian DP as a bound on tests

The library states `μ`-GDP in event form: `Indist (Curve.gdp μ) P Q` says
`Q S ≤ gdp μ (P S)` for each measurable set `S`. Dong, Roth and Su state Gaussian DP
with tests: each randomized test has power at most `gdp μ` of its level. This module
connects the two forms and gives the exact parameter of two real normal distributions.

* `Curve.one_sub_gdp_one_sub`: `1 - gdp μ (1 - p) = gdp (-μ) p`. For `0 ≤ μ` the
  trade-off function of Dong, Roth and Su is `G_μ(p) = 1 - gdp μ p` (the smallest type
  II error at type I error `p`); the identity says `G_μ(1 - p) = gdp (-μ) p`, that is
  `G_μ(p) = gdp (-μ) (1 - p)`.
* `indist_gdp_iff_test`: for `0 ≤ μ`, the event form is equivalent to the test form.
* `indist_gdp_iff_test_level`: the same with a level bound `α`.
* `Indist.one_sub_gdp_le_lintegral`: the type II error form.
* `Indist.gdp_neg_le`, `Indist.gdp_symm`, `DP.gdp_swap`: the one-sided definition is
  symmetric.
* `gdp_neg_param`: for `μ < 0` the test form fails, so the hypothesis `0 ≤ μ` is needed.
* `gaussianReal_gdp_iff`: for a positive variance `v`, `N(m₁, v)` and `N(m₂, v)` are
  `μ`-GDP close if and only if `|m₂ - m₁| / sqrt v ≤ μ`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

/-- **The complement identity.** For `p ≤ 1`, `1 - gdp μ (1 - p) = gdp (-μ) p`.

For `0 ≤ μ`, the trade-off function of Dong, Roth and Su is `G_μ(p) = 1 - gdp μ p`: the
smallest type II error at type I error `p`. So this identity gives the value at `1 - p`:
`G_μ(1 - p) = gdp (-μ) p`, or `G_μ(p) = gdp (-μ) (1 - p)`. (At `μ = 0`: `G_0(p) = 1 - p`.) -/
theorem Curve.one_sub_gdp_one_sub (μ : ℝ) {p : ℝ≥0∞} (hp : p ≤ 1) :
    1 - Curve.gdp μ (1 - p) = Curve.gdp (-μ) p := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · simp [Curve.gdp_apply_one, Curve.gdp_apply_zero]
  rcases eq_or_ne p 0 with rfl | hne
  · simp [Curve.gdp_apply_one, Curve.gdp_apply_zero]
  obtain ⟨t, rfl⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.mpr hne) hlt
  rw [← Curve.stdNormalCDF_neg, Curve.gdp_stdNormalCDF, ← Curve.stdNormalCDF_neg,
    Curve.gdp_stdNormalCDF, neg_add, neg_neg]

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **Tests, with a level bound.** For `0 ≤ μ`, `P` and `Q` are `μ`-GDP close if and
only if each randomized test `g` (a measurable function with values in `[0, 1]`) with
level `∫ g dP ≤ α` has power `∫ g dQ ≤ gdp μ α`. -/
theorem indist_gdp_iff_test_level {μ : ℝ} (hμ : 0 ≤ μ) :
    Indist (Curve.gdp μ) P Q ↔
      ∀ α : ℝ≥0∞, α ≤ 1 → ∀ g : Ω → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
        (∫⁻ x, g x ∂P) ≤ α → (∫⁻ x, g x ∂Q) ≤ Curve.gdp μ α := by
  constructor
  · intro h α _ g hg hg1 hP
    have ht := lintegral_gdp_le h 0 hg hg1
    simp only [Curve.gdp_zero, Curve.one_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_sq hμ] at ht
    exact ht.trans ((Curve.gdp μ).mono hP)
  · intro h S hS
    have ht := h (P S) prob_le_one (S.indicator fun _ => 1)
      (measurable_const.indicator hS) (fun x => Set.indicator_le_self' (fun _ _ => zero_le) x)
    simpa [lintegral_indicator hS] using ht

/-- **Gaussian DP as a bound on tests.** For `0 ≤ μ`, `P` and `Q` are `μ`-GDP close
(event form) if and only if each randomized test `g` (a measurable function with values
in `[0, 1]`) has power `∫ g dQ` at most `gdp μ` of its level `∫ g dP`. -/
theorem indist_gdp_iff_test {μ : ℝ} (hμ : 0 ≤ μ) :
    Indist (Curve.gdp μ) P Q ↔
      ∀ g : Ω → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
        ∫⁻ x, g x ∂Q ≤ Curve.gdp μ (∫⁻ x, g x ∂P) := by
  rw [indist_gdp_iff_test_level hμ]
  constructor
  · intro h g hg hg1
    have hle : ∫⁻ x, g x ∂P ≤ 1 :=
      (lintegral_mono hg1).trans (by simp)
    exact h _ hle g hg hg1 le_rfl
  · intro h α _ g hg hg1 hP
    exact (h g hg hg1).trans ((Curve.gdp μ).mono hP)

/-- **The type II error form.** For `0 ≤ μ`, if `P` and `Q` are `μ`-GDP close, then
each randomized test `g` has type II error `∫ (1 - g) dQ` at least
`1 - gdp μ (∫ g dP)`. -/
theorem Indist.one_sub_gdp_le_lintegral {μ : ℝ} (hμ : 0 ≤ μ)
    (h : Indist (Curve.gdp μ) P Q) {g : Ω → ℝ≥0∞} (hg : Measurable g) (hg1 : ∀ x, g x ≤ 1) :
    1 - Curve.gdp μ (∫⁻ x, g x ∂P) ≤ ∫⁻ x, (1 - g x) ∂Q := by
  have hQ := (indist_gdp_iff_test hμ).mp h g hg hg1
  have hfin : ∫⁻ x, g x ∂Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hg1).trans (by simp))
  have hsub : ∫⁻ x, (1 - g x) ∂Q = 1 - ∫⁻ x, g x ∂Q := by
    have := lintegral_sub (μ := Q) (f := fun _ => (1 : ℝ≥0∞)) hg hfin
      (Filter.Eventually.of_forall hg1)
    simpa using this
  rw [hsub]
  exact tsub_le_tsub_left hQ 1

/-- **The lower form.** If `P` and `Q` are `μ`-GDP close, then
`gdp (-μ) (P S) ≤ Q S` for each measurable set `S`. -/
theorem Indist.gdp_neg_le {μ : ℝ} (h : Indist (Curve.gdp μ) P Q) {S : Set Ω}
    (hS : MeasurableSet S) : Curve.gdp (-μ) (P S) ≤ Q S := by
  have hc := h hS.compl
  rw [prob_compl_eq_one_sub hS, prob_compl_eq_one_sub hS] at hc
  rw [← Curve.one_sub_gdp_one_sub μ prob_le_one]
  exact tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp hc)

/-- **The one-sided definition is symmetric.** If `P` and `Q` are `μ`-GDP close, then
`Q` and `P` are `μ`-GDP close. This holds for each real `μ`. -/
theorem Indist.gdp_symm {μ : ℝ} (h : Indist (Curve.gdp μ) P Q) :
    Indist (Curve.gdp μ) Q P := by
  intro S hS
  have h' := (Curve.gdp μ).mono (h.gdp_neg_le hS)
  rw [← Curve.mul_apply, Curve.gdp_mul, add_neg_cancel, Curve.gdp_zero, Curve.one_apply] at h'
  exact h'

/-- **GDP mechanisms are symmetric.** If each output distribution is a probability
measure and `M` is `μ`-GDP for `Adj`, then `M` is `μ`-GDP for the reversed relation. -/
theorem DP.gdp_swap {D : Type*} {Adj : D → D → Prop} {μ : ℝ} {M : D → Measure Ω}
    [∀ a, IsProbabilityMeasure (M a)] (h : DP Adj (Curve.gdp μ) M) :
    DP (fun a b => Adj b a) (Curve.gdp μ) M :=
  fun _ _ hab => Indist.gdp_symm (h hab)

/-- **A negative parameter.** Let `μ < 0`. Two equal Dirac measures are `μ`-GDP close,
but the test form of `indist_gdp_iff_test` fails for them: the constant test with value
`stdNormalCDF 0` (that is, `1 / 2`) has level and power `stdNormalCDF 0`, and
`gdp μ (stdNormalCDF 0) < stdNormalCDF 0`. So `indist_gdp_iff_test` needs `0 ≤ μ`. -/
theorem gdp_neg_param {μ : ℝ} (hμ : μ < 0) :
    Indist (Curve.gdp μ) (Measure.dirac ()) (Measure.dirac ()) ∧
      ¬ ∀ g : Unit → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
        ∫⁻ x, g x ∂(Measure.dirac ()) ≤ Curve.gdp μ (∫⁻ x, g x ∂(Measure.dirac ())) := by
  constructor
  · intro S hS
    rw [Measure.dirac_apply' _ hS]
    by_cases hx : () ∈ S
    · simp [hx, Curve.gdp_apply_one]
    · simp [hx]
  · intro h
    have ht := h (fun _ => Curve.stdNormalCDF 0) measurable_const
      (fun _ => Curve.stdNormalCDF_le_one 0)
    simp only [lintegral_const, measure_univ, mul_one] at ht
    rw [Curve.gdp_stdNormalCDF, zero_add, Curve.stdNormalCDF_le_iff] at ht
    linarith

/-- **Two real normal distributions.** For `v ≠ 0`, `N(m₁, v)` and `N(m₂, v)` are
`μ`-GDP close if and only if `|m₂ - m₁| / sqrt v ≤ μ`. -/
theorem gaussianReal_gdp_iff {m₁ m₂ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {μ : ℝ} :
    Indist (Curve.gdp μ) (gaussianReal m₁ v) (gaussianReal m₂ v) ↔
      |m₂ - m₁| / Real.sqrt v ≤ μ := by
  refine ⟨gaussianReal_gdp_lower hv, fun hle => ?_⟩
  set s : ℝ≥0 := NNReal.sqrt v
  have hs0 : s ≠ 0 := by simpa [s] using hv
  have hvs : v = s ^ 2 := by simp [s]
  have hss : Real.sqrt v = s := by simp [s]
  -- the shift by `m₂ - m₁` of `N(0, v)`, moved by `m₁`
  have hsh := ((gaussianReal_isGDPNoise s hs0).shift (m₂ - m₁)).map
    (measurable_add_const m₁)
  rw [gaussianReal_map_add_const, zero_add, Measure.map_map (measurable_add_const m₁)
    (measurable_add_const _), ← hvs] at hsh
  have hcomp : ((fun x => x + m₁) ∘ fun z => z + (m₂ - m₁)) = fun z => z + m₂ := by
    funext z; simp only [Function.comp]; ring
  rw [hcomp, gaussianReal_map_add_const, zero_add, Real.norm_eq_abs] at hsh
  rw [hss] at hle
  exact hsh.mono (Curve.gdp_mono hle)

end DPLean
