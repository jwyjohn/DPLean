import DPLean.Literature.PrivacyUnits

/-!
# Amplification by subsampling for the replace relation

Balle, Barthe, Gaboardi, "Privacy Amplification by Subsampling: Tight Analyses via
Couplings and Divergences" (NeurIPS 2018), Theorem 2 ("advanced joint convexity"). That
theorem is an equality: it writes the divergence after sampling as a divergence against a
mixture. The inequality that follows it in the paper uses ordinary joint convexity. This
file formalizes that inequality, not the equality. The result is known. It is not new.
This file adds it to the library. (Our sources are the survey notes and an external
review; we did not compare the formula with the PDF ourselves.)

The setting. A unit is sampled with probability `q`. If it is not sampled, the output is
`R` for both data sets. If it is sampled, the output is `P` for one data set and `Q` for
the other. So the two outputs are `mix q R P` and `mix q R Q`.

`Indist.mix_common` uses only the closeness of `P` and `Q`. It keeps `ε`. The theorem
here also uses the closeness of `R` and `Q`. Then `ε` shrinks to
`log (1 + q (e^ε - 1))`, as in `Indist.mix_amplify`.

* **B1** `Indist.mix_amplify_replace`: the bound in one direction.
* **B2** `SymIndist.mix_amplify_replace` (both directions) and
  `Indist.mix_amplify_replace_same` (the case `δ₁ = δ₂ = δ` gives `q δ`).
* **B3** `Literature.user_sampling_record_amplified`: the change of one record of a
  sampled user in one step of user-level DP-SGD. For `ε > 0` and `q < 1` the new `ε` is
  strictly smaller; for `ε = 0` or `q = 1` it is the same. The statement is one `Indist`
  direction for fixed `b`, `v`, `v'`; swap `v` and `v'` for the other direction. It is a
  bound for two mixtures. It is not a theorem on a sampling mechanism over data sets.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace DPLean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The weight `β = α' / α` of the advanced joint convexity. Here `α = e^ε` and
`α' = 1 + q (e^ε - 1)`. For `0 ≤ q ≤ 1` and `0 ≤ ε`, the weight is in `[0, 1]`. -/
noncomputable def ajcWeight (q ε : ℝ) : ℝ := (1 + q * (Real.exp ε - 1)) / Real.exp ε

/-- The weight `β` is nonnegative for `0 ≤ q` and `0 ≤ ε`. -/
theorem ajcWeight_nonneg {q ε : ℝ} (hq0 : 0 ≤ q) (hε : 0 ≤ ε) : 0 ≤ ajcWeight q ε := by
  have h1 := Real.one_le_exp hε
  unfold ajcWeight
  exact div_nonneg (by nlinarith) (Real.exp_pos ε).le

/-- The weight `β` is at most `1` for `q ≤ 1` and `0 ≤ ε`. -/
theorem ajcWeight_le_one {q ε : ℝ} (hq1 : q ≤ 1) (hε : 0 ≤ ε) : ajcWeight q ε ≤ 1 := by
  have h1 := Real.one_le_exp hε
  unfold ajcWeight
  rw [div_le_one (Real.exp_pos ε)]
  nlinarith

/-- `exp (log (1 + q (e^ε - 1))) = 1 + q (e^ε - 1)`. -/
private lemma exp_log_amp {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) :
    Real.exp (Real.log (1 + q * (Real.exp ε - 1))) = 1 + q * (Real.exp ε - 1) := by
  have h1 : 0 ≤ Real.exp ε - 1 := by linarith [Real.one_le_exp hε]
  exact Real.exp_log (by nlinarith [mul_nonneg hq0 h1])

namespace Indist

/-- **Advanced joint convexity (B1).** Let `0 ≤ q ≤ 1` and `0 ≤ ε`. Put
`α' = 1 + q (e^ε - 1)` and `β = ajcWeight q ε = α' / e^ε`. Assume that `Q` is
`(ε, δ₁)`-bounded by `R` and `(ε, δ₂)`-bounded by `P`. Then `mix q R Q` is
`(log α', q ((1 - β) δ₁ + β δ₂))`-bounded by `mix q R P`. -/
theorem mix_amplify_replace {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {δ₁ δ₂ : ℝ≥0∞} {R P Q : Measure Ω}
    (h₁ : Indist (Curve.approx ε δ₁) R Q) (h₂ : Indist (Curve.approx ε δ₂) P Q) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1)))
        (ENNReal.ofReal q * (ENNReal.ofReal (1 - ajcWeight q ε) * δ₁ +
          ENNReal.ofReal (ajcWeight q ε) * δ₂)))
      (mix (ENNReal.ofReal q) R P) (mix (ENNReal.ofReal q) R Q) := by
  intro S hS
  have hR := h₁ hS
  have hP := h₂ hS
  simp only [Curve.approx_apply, mix_apply] at hR hP ⊢
  rw [exp_log_amp hε hq0]
  set β := ajcWeight q ε with hβdef
  set a := Real.exp ε with ha
  have ha0 : 0 < a := Real.exp_pos ε
  have ha1 : 1 ≤ a := Real.one_le_exp hε
  have hβ0 : 0 ≤ β := ajcWeight_nonneg hq0 hε
  have hβ1 : β ≤ 1 := ajcWeight_le_one hq1 hε
  have hβa : β * a = 1 + q * (a - 1) := by
    rw [hβdef]; unfold ajcWeight; rw [← ha]; field_simp
  have hsplit : ENNReal.ofReal (1 - β) + ENNReal.ofReal β = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hβ0]; simp
  have hq' : (1 : ℝ≥0∞) - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
    rw [ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]
  -- The two coefficient identities.
  have c1 : ENNReal.ofReal (1 - q) + ENNReal.ofReal q * (ENNReal.ofReal (1 - β) *
      ENNReal.ofReal a) = ENNReal.ofReal (1 + q * (a - 1)) * ENNReal.ofReal (1 - q) := by
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hq0,
      ← ENNReal.ofReal_add (by linarith) (mul_nonneg hq0 (mul_nonneg (by linarith) ha0.le)),
      ← ENNReal.ofReal_mul (by nlinarith)]
    congr 1; nlinarith
  have c2 : ENNReal.ofReal q * (ENNReal.ofReal β * ENNReal.ofReal a) =
      ENNReal.ofReal (1 + q * (a - 1)) * ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul hβ0, ← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul (by nlinarith)]
    congr 1; rw [hβa]; ring
  rw [hq']
  calc ENNReal.ofReal (1 - q) * R S + ENNReal.ofReal q * Q S
      = ENNReal.ofReal (1 - q) * R S + ENNReal.ofReal q *
          (ENNReal.ofReal (1 - β) * Q S + ENNReal.ofReal β * Q S) := by
        rw [← add_mul, hsplit, one_mul]
    _ ≤ ENNReal.ofReal (1 - q) * R S + ENNReal.ofReal q *
          (ENNReal.ofReal (1 - β) * (ENNReal.ofReal a * R S + δ₁) +
            ENNReal.ofReal β * (ENNReal.ofReal a * P S + δ₂)) := by gcongr
    _ = (ENNReal.ofReal (1 - q) + ENNReal.ofReal q * (ENNReal.ofReal (1 - β) *
            ENNReal.ofReal a)) * R S +
          ENNReal.ofReal q * (ENNReal.ofReal β * ENNReal.ofReal a) * P S +
          ENNReal.ofReal q * (ENNReal.ofReal (1 - β) * δ₁ + ENNReal.ofReal β * δ₂) := by ring
    _ = ENNReal.ofReal (1 + q * (a - 1)) * (ENNReal.ofReal (1 - q) * R S +
            ENNReal.ofReal q * P S) +
          ENNReal.ofReal q * (ENNReal.ofReal (1 - β) * δ₁ + ENNReal.ofReal β * δ₂) := by
        rw [c1, c2]; ring

/-- **Advanced joint convexity, equal `δ` (B2).** With `δ₁ = δ₂ = δ` the bound of
`mix_amplify_replace` is `(log (1 + q (e^ε - 1)), q δ)`. This is the amplification of
`mix_amplify`, now for the replace relation. -/
theorem mix_amplify_replace_same {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {δ : ℝ≥0∞} {R P Q : Measure Ω}
    (h₁ : Indist (Curve.approx ε δ) R Q) (h₂ : Indist (Curve.approx ε δ) P Q) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ))
      (mix (ENNReal.ofReal q) R P) (mix (ENNReal.ofReal q) R Q) := by
  have h := mix_amplify_replace hε hq0 hq1 h₁ h₂
  have hβ0 := ajcWeight_nonneg hq0 hε
  have hβ1 := ajcWeight_le_one hq1 hε
  have hsplit : ENNReal.ofReal (1 - ajcWeight q ε) * δ + ENNReal.ofReal (ajcWeight q ε) * δ
      = δ := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hβ0]; simp
  rwa [hsplit] at h

end Indist

namespace SymIndist

/-- **Advanced joint convexity, both directions (B2).** Let `0 ≤ q ≤ 1`, `0 ≤ ε` and
`β = ajcWeight q ε`. Assume that `Q` is `(ε, δ₁)`-bounded by `R`, that `P` is
`(ε, δ₁)`-bounded by `R`, and that `P` and `Q` are `(ε, δ₂)`-close in both directions.
Then `mix q R P` and `mix q R Q` are `(log (1 + q (e^ε - 1)), q ((1 - β) δ₁ + β δ₂))`-close
in both directions. -/
theorem mix_amplify_replace {ε : ℝ} (hε : 0 ≤ ε) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {δ₁ δ₂ : ℝ≥0∞} {R P Q : Measure Ω}
    (hRQ : Indist (Curve.approx ε δ₁) R Q) (hRP : Indist (Curve.approx ε δ₁) R P)
    (hPQ : SymIndist (Curve.approx ε δ₂) P Q) :
    SymIndist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1)))
        (ENNReal.ofReal q * (ENNReal.ofReal (1 - ajcWeight q ε) * δ₁ +
          ENNReal.ofReal (ajcWeight q ε) * δ₂)))
      (mix (ENNReal.ofReal q) R P) (mix (ENNReal.ofReal q) R Q) :=
  ⟨Indist.mix_amplify_replace hε hq0 hq1 hRQ hPQ.1,
    Indist.mix_amplify_replace hε hq0 hq1 hRP hPQ.2⟩

end SymIndist

namespace Literature

section UserSampling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open DPLean.Paper

/-- **Record level under user sampling, amplified (B3).** The setting of
`user_sampling_record_carrier_2C`: one step of user-level DP-SGD, the other users give
the centre `b`, the user is sampled with probability `q`, and its clipped vector is `v`
before and `v'` after the change of one record (`‖v‖ ≤ C`, `‖v'‖ ≤ C`, `0 < C`). Let
`β = ajcWeight q ε`. Then for each `ε ≥ 0` the two outputs are
`(log (1 + q (e^ε - 1)), q ((1 - β) δ_Gauss(ε; C / σ) + β δ_Gauss(ε; 2 C / σ)))`-close.

So the `ε` of this pair of mixtures is amplified (strictly, when `ε > 0` and `q < 1`).
This is one direction; swap `v` and `v'` for the other. The proof uses
`Indist.mix_amplify_replace` with `dist b (b + v') ≤ C` and
`dist (b + v) (b + v') ≤ 2 C`. -/
theorem user_sampling_record_amplified {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) {C : ℝ} (hC : 0 < C) (b : E) {v v' : E}
    (hv : ‖v‖ ≤ C) (hv' : ‖v'‖ ≤ C) :
    Indist (Curve.approx (Real.log (1 + q * (Real.exp ε - 1)))
        (ENNReal.ofReal q * (ENNReal.ofReal (1 - ajcWeight q ε) * deltaGauss ε (C / σ) +
          ENNReal.ofReal (ajcWeight q ε) * deltaGauss ε (2 * C / σ))))
      (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v)))
      (mix (ENNReal.ofReal q) (gaussOut σ hσ b) (gaussOut σ hσ (b + v'))) := by
  have dv' : dist b (b + v') ≤ C := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]; exact hv'
  have dvv : dist (b + v) (b + v') ≤ 2 * C := by
    rw [dist_add_left, dist_eq_norm]
    exact (norm_sub_le v v').trans (by linarith)
  exact Indist.mix_amplify_replace hε hq0 hq1 (gaussOut_indist hσ hC dv' hε)
    (gaussOut_indist hσ (by linarith) dvv hε)

end UserSampling

end Literature

end DPLean
