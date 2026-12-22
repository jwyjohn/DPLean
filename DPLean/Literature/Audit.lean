import DPLean.Core.GDPTest

/-!
# Privacy auditing in the curve framework

A privacy audit runs a test. The adversary sees one output and says "the data set is
the second one" on the event `S`. Under the first output distribution `P`, `P S` is the
false-positive rate (FPR). Under the second output distribution `Q`, `Q Sᶜ` is the
false-negative rate (FNR) and `Q S` is the power. An upper bound on the privacy curve
bounds the power by the FPR. So an observed pair of rates gives a lower bound on the
privacy parameter. This module puts the formulas of recent auditing papers into the
framework, and proves which audit values are the best possible.

* **A1** (Nasr, Hayes, Steinke, Balle, Tramèr, Jagielski, Carlini, Choquette-Choo,
  Terzis, "Tight Auditing of Differentially Private Machine Learning", USENIX Security
  2023, Eq. 12): under `μ`-GDP, `P S ≤ Φ a` and `Φ b ≤ Q S` give `b - a ≤ μ`
  (`Indist.gdp_audit`). With the FNR: `Indist.gdp_audit_fnr`. With the probitENN
  function `probitENN = Φ⁻¹`: `μ ≥ Φ⁻¹(1 - ᾱ) - Φ⁻¹(β̄)` (`Indist.gdp_audit_probit`). The
  probit form needs `0 < ᾱ < 1` and `0 < β̄ < 1`. By definition `probitENN 0 = 0` and
  `probitENN 1 = 0`. These two values are junk values. They have no inverse-CDF meaning, and
  the theorem excludes them.
* **A2** (the same paper, Eq. 9): under `(ε, δ)`-DP,
  `ε ≥ ln((1 - β̄ - δ) / ᾱ)` (`Indist.approx_audit`, needs `ᾱ > 0` and `β̄ + δ < 1`),
  `ε ≥ ln((1 - ᾱ - δ) / β̄)` from the other direction (`Indist.approx_audit_rev`, needs
  `β̄ > 0` and `ᾱ + δ < 1`), and the maximum of both and `0` (`SymIndist.approx_audit`).
  The maximum form needs two probability measures, the bound in both directions,
  `ε ≥ 0`, `ᾱ, β̄ > 0`, `ᾱ + δ < 1` and `β̄ + δ < 1`.
* **A3** (the GDP analogue of the per-guess bound of Steinke, Nasr, Jagielski, "Privacy
  Auditing with One (1) Training Run", NeurIPS 2023): a fair coin picks the data set.
  Under `μ`-GDP with `μ ≥ 0`, each guess is correct with probability at most `Φ(μ / 2)`
  (`Indist.guessAcc_le_gdp`). This is the standard fact `TV ≤ 2Φ(μ / 2) - 1` of Dong,
  Roth, Su, "Gaussian Differential Privacy" (JRSS-B 2022). It is a known fact. We
  formalize it here. Two Gaussian outputs reach the bound (`guessAcc_isoGaussian`). This
  needs distinct means, the same isotropic noise with `σ > 0`, and `μ = dist x y / σ`.
* **A4** (the per-guess bound of the one-run paper): under two-sided `(ε, δ)`-DP the
  accuracy is at most `(e^ε + δ) / (1 + e^ε)` (`SymIndist.guessAcc_le_approx`). The
  pure-DP value `e^ε / (1 + e^ε)` is the case `δ = 0`. Lean proves the equal-prior
  accuracy of one measurable decision. The conditional pure-DP theorem of the paper, its
  abstention model and its tail bound for many canaries are stronger and not formalized.
* **A5** (one audit bound for each unit): a mechanism with one GDP guarantee for each
  adjacency relation of a family gives a valid population audit bound for each relation
  (`DP.gdp_audit_family`, `MultiGrouping.gdp_audit`, and `MultiGrouping.gdp_audit_cover`
  for pairs that differ in several groups). For the Gaussian mechanism the best audit value
  of each relation is exactly `Δ j / σ` (`gaussian_mechanism_audit`,
  `gaussian_mechanism_auditValues_family`). That theorem proves a separate `IsGreatest`
  statement for each relation `j`. The attaining pair and the test can depend on `j`.
  There is no joint experiment, no shared canary design and no confidence statement.
  Example: for one user with `k ≥ 1` records, the count with `N(0, σ²)` noise has best
  record-level audit value `1 / σ` and best user-level audit value `k / σ`
  (`UserRecord.audit_record_vs_user`). The two values differ by the factor `k`.
* **A6** (Kandpal, Pillutla, Oprea, Kairouz, Choquette-Choo, Xu, "User Inference
  Attacks on Large Language Models", EMNLP 2024, say only that user-level DP bounds the
  AUROC of the attack): draw `X ∼ P` and `Y ∼ Q` independently. Under `μ`-GDP with
  `μ ≥ 0`, the strict-ranking event `s(X) < s(Y)` has probability at most `Φ(μ / √2)`
  (`Indist.auroc_le_gdp`). The ordinary AUROC gives half credit to ties `s(X) = s(Y)`.
  It has the same bound (`Indist.auroc_half_ties_le_gdp`). The pair `N(0, 1)`, `N(μ, 1)`
  reaches the bound (`auroc_gaussianReal`). The bound follows from the GDP trade-off curve
  and the classical binormal AUC formula. It is a known fact. We formalize it here.

## What is not formalized

* The statistical part of the audits: the Clopper–Pearson confidence bounds `ᾱ`, `β̄`
  on the two rates. The theorems here take `ᾱ` and `β̄` as bounds on the true rates.
* The full one-run theorem of Steinke, Nasr and Jagielski (a binomial tail bound on the
  number of correct guesses for many canaries). Only the bound for one guess is here.
* A joint audit of several privacy units in one training run (several canary groups that
  share one run, with one confidence statement). The theorems here give a separate
  population bound for each unit.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

open Curve (stdNormalCDF)

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### A1. The GDP audit bound -/

/-- **GDP audit bound, z-score form** (Nasr et al. 2023, Eq. 12). Let `P` and `Q` be
`μ`-GDP close. If a test `S` has FPR at most `Φ a` and power at least `Φ b`, then
`b - a ≤ μ`. No sign condition on `μ` is needed. -/
theorem Indist.gdp_audit {μ : ℝ} {P Q : Measure Ω} (h : Indist (Curve.gdp μ) P Q)
    {S : Set Ω} (hS : MeasurableSet S) {a b : ℝ} (ha : P S ≤ stdNormalCDF a)
    (hb : stdNormalCDF b ≤ Q S) : b - a ≤ μ := by
  have h1 : stdNormalCDF b ≤ stdNormalCDF (a + μ) := by
    calc stdNormalCDF b ≤ Q S := hb
      _ ≤ Curve.gdp μ (P S) := h hS
      _ ≤ Curve.gdp μ (stdNormalCDF a) := (Curve.gdp μ).mono ha
      _ = stdNormalCDF (a + μ) := Curve.gdp_stdNormalCDF μ a
  have := Curve.stdNormalCDF_le_iff.mp h1
  linarith

/-- An FNR of at most `Φ c` is a power of at least `Φ (-c)`. -/
theorem stdNormalCDF_neg_le_of_compl_le {Q : Measure Ω} [IsProbabilityMeasure Q] {S : Set Ω}
    (hS : MeasurableSet S) {c : ℝ} (hc : Q Sᶜ ≤ stdNormalCDF c) :
    stdNormalCDF (-c) ≤ Q S := by
  rw [Curve.stdNormalCDF_neg]
  rw [prob_compl_eq_one_sub hS] at hc
  exact tsub_le_iff_left.mpr (tsub_le_iff_right.mp hc)

/-- **GDP audit bound, FPR and FNR form.** Let `P` and `Q` be `μ`-GDP close and let
`Q` be a probability measure. If a test `S` has FPR at most `Φ a` and FNR at most `Φ c`,
then `-c - a ≤ μ`. With `ᾱ = Φ a` and `β̄ = Φ c` this is `μ ≥ Φ⁻¹(1 - ᾱ) - Φ⁻¹(β̄)`
(Nasr et al. 2023, Eq. 12; see `Indist.gdp_audit_probit`). -/
theorem Indist.gdp_audit_fnr {μ : ℝ} {P Q : Measure Ω} [IsProbabilityMeasure Q]
    (h : Indist (Curve.gdp μ) P Q) {S : Set Ω} (hS : MeasurableSet S) {a c : ℝ}
    (ha : P S ≤ stdNormalCDF a) (hc : Q Sᶜ ≤ stdNormalCDF c) : -c - a ≤ μ :=
  h.gdp_audit hS ha (stdNormalCDF_neg_le_of_compl_le hS hc)

/-! #### The probit function -/

open Classical in
/-- The probit function `Φ⁻¹` on the open interval `(0, 1)`. Outside the interval the
value is `0` (a junk value). So `probitENN 0 = 0` and `probitENN 1 = 0` by definition. These
values have no inverse-CDF meaning. -/
noncomputable def probitENN (p : ℝ≥0∞) : ℝ :=
  if h : 0 < p ∧ p < 1 then Classical.choose (Curve.exists_stdNormalCDF_eq h.1 h.2) else 0

/-- `Φ (Φ⁻¹ p) = p` for `0 < p < 1`. -/
theorem stdNormalCDF_probit {p : ℝ≥0∞} (h0 : 0 < p) (h1 : p < 1) :
    stdNormalCDF (probitENN p) = p := by
  rw [probitENN]
  split_ifs with h
  · exact Classical.choose_spec (Curve.exists_stdNormalCDF_eq h.1 h.2)
  · exact absurd ⟨h0, h1⟩ h

/-- `Φ⁻¹ (Φ t) = t`. -/
theorem probit_stdNormalCDF (t : ℝ) : probitENN (stdNormalCDF t) = t := by
  have h := stdNormalCDF_probit (Curve.stdNormalCDF_pos t) (Curve.stdNormalCDF_lt_one t)
  exact Curve.stdNormalCDF_strictMono.injective h

/-- `Φ⁻¹ (1 - p) = -Φ⁻¹ p` for `0 < p < 1`. -/
theorem probit_one_sub {p : ℝ≥0∞} (h0 : 0 < p) (h1 : p < 1) : probitENN (1 - p) = -probitENN p := by
  conv_lhs => rw [← stdNormalCDF_probit h0 h1, ← Curve.stdNormalCDF_neg, probit_stdNormalCDF]

/-- **Eq. 12 of Nasr et al. (2023), literally.** Let `P` and `Q` be `μ`-GDP close and
let `Q` be a probability measure. If a test has FPR at most `ᾱ` and FNR at most `β̄`, with
`ᾱ, β̄ ∈ (0, 1)`, then `Φ⁻¹(1 - ᾱ) - Φ⁻¹(β̄) ≤ μ`. The open interval is needed: at `0`
and `1` the function `probitENN` has a junk value. -/
theorem Indist.gdp_audit_probit {μ : ℝ} {P Q : Measure Ω} [IsProbabilityMeasure Q]
    (h : Indist (Curve.gdp μ) P Q) {S : Set Ω} (hS : MeasurableSet S) {α β : ℝ≥0∞}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα : P S ≤ α) (hβ : Q Sᶜ ≤ β) : probitENN (1 - α) - probitENN β ≤ μ := by
  rw [probit_one_sub hα0 hα1]
  have := h.gdp_audit_fnr hS (a := probitENN α) (c := probitENN β)
    (by rwa [stdNormalCDF_probit hα0 hα1]) (by rwa [stdNormalCDF_probit hβ0 hβ1])
  linarith

/-! ### A2. The `(ε, δ)` audit bound -/

/-- The common step: from `R T ≤ e^ε a + δ` and `R Tᶜ ≤ b` we get `1 - b - δ ≤ e^ε a`. -/
private theorem one_sub_le_of_approx {R : Measure Ω} [IsProbabilityMeasure R] {T : Set Ω}
    (hT : MeasurableSet T) {ε : ℝ} {a b δ : ℝ≥0}
    (h1 : R T ≤ ENNReal.ofReal (Real.exp ε) * a + δ) (h2 : R Tᶜ ≤ b) :
    1 - b - δ ≤ Real.exp ε * a := by
  have hsum : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε * a + δ + b) := by
    calc (1 : ℝ≥0∞) = R T + R Tᶜ := by rw [measure_add_measure_compl hT, measure_univ]
      _ ≤ ENNReal.ofReal (Real.exp ε) * a + δ + b := add_le_add h1 h2
      _ = ENNReal.ofReal (Real.exp ε * a + δ + b) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (Real.exp_pos ε).le]
        simp
  rw [ENNReal.one_le_ofReal] at hsum
  linarith

/-- `x ≤ e^ε a` gives `ln (x / a) ≤ ε` for positive `a` and `x`. -/
private theorem log_le_of_le {ε : ℝ} {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (h : x ≤ Real.exp ε * a) : Real.log (x / a) ≤ ε := by
  rw [Real.log_le_iff_le_exp (div_pos hx ha), div_le_iff₀ ha]
  exact h

/-- **`(ε, δ)` audit bound** (Nasr et al. 2023, Eq. 9, second term). Let `Q` be a
probability measure with `Q S ≤ e^ε P S + δ` for all `S`. If a test has FPR
at most `α > 0` and FNR at most `β`, with `β + δ < 1`, then `ln((1 - β - δ) / α) ≤ ε`. -/
theorem Indist.approx_audit {ε : ℝ} {δ : ℝ≥0} {P Q : Measure Ω} [IsProbabilityMeasure Q]
    (h : Indist (Curve.approx ε δ) P Q) {S : Set Ω} (hS : MeasurableSet S) {α β : ℝ≥0}
    (hα : P S ≤ α) (hβ : Q Sᶜ ≤ β) (hα0 : 0 < α) (hβδ : (β : ℝ) + δ < 1) :
    Real.log ((1 - β - δ) / α) ≤ ε := by
  refine log_le_of_le (by exact_mod_cast hα0) (by linarith) ?_
  refine one_sub_le_of_approx hS ?_ hβ
  exact (h hS).trans (by rw [Curve.approx_apply]; gcongr)

/-- **`(ε, δ)` audit bound, other direction** (Nasr et al. 2023, Eq. 9, first term).
From `P S ≤ e^ε Q S + δ` (the bound from `Q` to `P`), FPR at most `α`, FNR at most
`β > 0` and `α + δ < 1`: `ln((1 - α - δ) / β) ≤ ε`. -/
theorem Indist.approx_audit_rev {ε : ℝ} {δ : ℝ≥0} {P Q : Measure Ω} [IsProbabilityMeasure P]
    (h : Indist (Curve.approx ε δ) Q P) {S : Set Ω} (hS : MeasurableSet S) {α β : ℝ≥0}
    (hα : P S ≤ α) (hβ : Q Sᶜ ≤ β) (hβ0 : 0 < β) (hαδ : (α : ℝ) + δ < 1) :
    Real.log ((1 - α - δ) / β) ≤ ε := by
  refine log_le_of_le (by exact_mod_cast hβ0) (by linarith) ?_
  refine one_sub_le_of_approx hS.compl ?_ (by rwa [compl_compl])
  exact (h hS.compl).trans (by rw [Curve.approx_apply]; gcongr)

/-- **Eq. 9 of Nasr et al. (2023).** Let `P` and `Q` be probability measures with an
`(ε, δ)` bound in both directions and `ε ≥ 0`. Let a test have FPR at most `α > 0` and FNR
at most `β > 0`, with `α + δ < 1` and `β + δ < 1`. Then
`max{ln((1 - α - δ) / β), ln((1 - β - δ) / α), 0} ≤ ε`. The term `0` comes from the
hypothesis `0 ≤ ε`. The bound is a population bound. No confidence procedure is here. -/
theorem SymIndist.approx_audit {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : SymIndist (Curve.approx ε δ) P Q) {S : Set Ω} (hS : MeasurableSet S) {α β : ℝ≥0}
    (hα : P S ≤ α) (hβ : Q Sᶜ ≤ β) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hαδ : (α : ℝ) + δ < 1) (hβδ : (β : ℝ) + δ < 1) :
    max (max (Real.log ((1 - α - δ) / β)) (Real.log ((1 - β - δ) / α))) 0 ≤ ε :=
  max_le (max_le (h.2.approx_audit_rev hS hα hβ hβ0 hαδ) (h.1.approx_audit hS hα hβ hα0 hβδ)) hε

/-! ### A3. Guess accuracy under GDP -/

/-- The accuracy of a guess with the event `S` when a fair coin picks `P` or `Q`: the
guess "`Q`" on `S` and "`P`" on `Sᶜ`. It is `(1/2) P Sᶜ + (1/2) Q S`. -/
noncomputable def guessAcc (P Q : Measure Ω) (S : Set Ω) : ℝ≥0∞ := 2⁻¹ * P Sᶜ + 2⁻¹ * Q S

/-- The key step: `Q S + Φ(-μ/2) ≤ P S + Φ(μ/2)` for `μ`-GDP close `P` and `Q`. -/
private theorem gdp_key {μ : ℝ} (hμ : 0 ≤ μ) {P Q : Measure Ω} (h : Indist (Curve.gdp μ) P Q)
    {S : Set Ω} (hS : MeasurableSet S) :
    Q S + stdNormalCDF (-(μ / 2)) ≤ P S + stdNormalCDF (μ / 2) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · have h1 := h hS
    rw [Curve.gdp_zero, Curve.one_apply] at h1
    simpa using (by gcongr : Q S + stdNormalCDF 0 ≤ P S + stdNormalCDF 0)
  · have h1 := (h.approx_of_gdp hμ le_rfl) hS
    have hd : deltaGauss 0 μ = stdNormalCDF (μ / 2) - stdNormalCDF (-(μ / 2)) := by
      simp [deltaGauss]
    rw [Curve.approx_apply, Real.exp_zero, ENNReal.ofReal_one, one_mul, hd] at h1
    have hyx : stdNormalCDF (-(μ / 2)) ≤ stdNormalCDF (μ / 2) :=
      Curve.stdNormalCDF_mono (by linarith)
    calc Q S + stdNormalCDF (-(μ / 2))
        ≤ P S + (stdNormalCDF (μ / 2) - stdNormalCDF (-(μ / 2))) + stdNormalCDF (-(μ / 2)) :=
          by gcongr
      _ = P S + stdNormalCDF (μ / 2) := by rw [add_assoc, tsub_add_cancel_of_le hyx]

/-- **Guess accuracy under GDP.** Let `P` and `Q` be `μ`-GDP close with `μ ≥ 0` and let
`P` be a probability measure. Then each guess has accuracy at most `Φ(μ / 2)`. This is
the GDP analogue of the per-guess bound `e^ε / (1 + e^ε)` of Steinke, Nasr and
Jagielski (2023). It is the known fact `TV ≤ 2Φ(μ / 2) - 1` of Dong, Roth and Su
("Gaussian Differential Privacy"), formalized here. -/
theorem Indist.guessAcc_le_gdp {μ : ℝ} (hμ : 0 ≤ μ) {P Q : Measure Ω}
    [IsProbabilityMeasure P] (h : Indist (Curve.gdp μ) P Q) {S : Set Ω}
    (hS : MeasurableSet S) : guessAcc P Q S ≤ stdNormalCDF (μ / 2) := by
  set x := stdNormalCDF (μ / 2)
  set y := stdNormalCDF (-(μ / 2))
  have hxy : x + y = 1 := by
    simp only [x, y, Curve.stdNormalCDF_neg]
    exact add_tsub_cancel_of_le (Curve.stdNormalCDF_le_one _)
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Curve.stdNormalCDF_le_one _)
  have h2 : P Sᶜ + Q S ≤ x + x := by
    refine ENNReal.le_of_add_le_add_right hy ?_
    calc P Sᶜ + Q S + y = P Sᶜ + (Q S + y) := add_assoc _ _ _
      _ ≤ P Sᶜ + (P S + x) := add_le_add le_rfl (gdp_key hμ h hS)
      _ = (P S + P Sᶜ) + x := by ring
      _ = x + x + y := by rw [measure_add_measure_compl hS, measure_univ, ← hxy]; ring
  calc guessAcc P Q S = 2⁻¹ * (P Sᶜ + Q S) := by rw [guessAcc, mul_add]
    _ ≤ 2⁻¹ * (x + x) := by gcongr
    _ = x := by rw [mul_add, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-! ### A4. Guess accuracy under `(ε, δ)` -/

/-- An `(ε, δ)` bound in `ℝ≥0∞` as a bound in `ℝ`. -/
private theorem toReal_le_approx {A B : ℝ≥0∞} {ε : ℝ} {δ : ℝ≥0} (hB : B ≠ ⊤)
    (h : A ≤ ENNReal.ofReal (Real.exp ε) * B + δ) :
    A.toReal ≤ Real.exp ε * B.toReal + δ := by
  have hfin : ENNReal.ofReal (Real.exp ε) * B + δ ≠ ⊤ := by
    simp [ENNReal.mul_eq_top, hB]
  have := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top, hB]) (by simp), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos ε).le, ENNReal.coe_toReal] at this

private theorem toReal_compl {R : Measure Ω} [IsProbabilityMeasure R] {S : Set Ω}
    (hS : MeasurableSet S) : (R Sᶜ).toReal = 1 - (R S).toReal := by
  rw [prob_compl_eq_one_sub hS, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- **Guess accuracy under `(ε, δ)`.** For probability measures with a two-sided
`(ε, δ)` bound, each guess has accuracy at most `(e^ε + δ) / (1 + e^ε)`. The pure-DP
per-guess bound `e^ε / (1 + e^ε)` of Steinke, Nasr and Jagielski (2023) is the case
`δ = 0`. This is the equal-prior accuracy of one measurable decision. The conditional
theorem of the paper and its abstention model are not formalized. -/
theorem SymIndist.guessAcc_le_approx {ε : ℝ} {δ : ℝ≥0} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : SymIndist (Curve.approx ε δ) P Q) {S : Set Ω} (hS : MeasurableSet S) :
    guessAcc P Q S ≤ ENNReal.ofReal ((Real.exp ε + δ) / (1 + Real.exp ε)) := by
  have h1 := toReal_le_approx (measure_ne_top P S) (h.1 hS)
  have h2 := toReal_le_approx (measure_ne_top Q Sᶜ) (h.2 hS.compl)
  rw [toReal_compl hS, toReal_compl hS] at h2
  have hfin : guessAcc P Q S ≠ ⊤ := by
    simp [guessAcc, ENNReal.mul_eq_top]
  have hval : (guessAcc P Q S).toReal = 2⁻¹ * (1 - (P S).toReal) + 2⁻¹ * (Q S).toReal := by
    rw [guessAcc, ENNReal.toReal_add (by simp [ENNReal.mul_eq_top]) (by simp [ENNReal.mul_eq_top]),
      ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_compl hS]
    simp
  have he := Real.exp_pos ε
  rw [ENNReal.le_ofReal_iff_toReal_le hfin (by positivity), hval, le_div_iff₀ (by linarith)]
  nlinarith

/-! ### A5. One audit bound for each unit

Each theorem here is a population bound for one adjacency relation at a time. No theorem
here describes a joint experiment, a shared canary design or a confidence statement. -/

/-- The *audit values* of a mechanism `M` for the adjacency relation `Adj`: all values
`b - a` that some test certifies. A test certifies `b - a` when, on some adjacent pair
`d, d'`, it has FPR at most `Φ a` under `M d` and power at least `Φ b` under `M d'`. -/
def auditValues {D : Type*} (Adj : D → D → Prop) (M : D → Measure Ω) : Set ℝ :=
  {m | ∃ d d', Adj d d' ∧ ∃ S, MeasurableSet S ∧ ∃ a b : ℝ,
    M d S ≤ stdNormalCDF a ∧ stdNormalCDF b ≤ M d' S ∧ b - a = m}

/-- **One audit bound for each unit.** Let `M` be `μ j`-GDP for the adjacency
relation `Adj j`, for each `j`. Then for each `j`, each `j`-adjacent pair and each test,
the z-score bound holds with `μ j`. All bounds are about the same mechanism `M`. Each bound
is a separate population statement. The theorem says nothing about one joint experiment
for several `j`. -/
theorem DP.gdp_audit_family {D J : Type*} {Adj : J → D → D → Prop} {μ : J → ℝ}
    {M : D → Measure Ω} (h : ∀ j, DP (Adj j) (Curve.gdp (μ j)) M) (j : J) {d d' : D}
    (hdd : Adj j d d') {S : Set Ω} (hS : MeasurableSet S) {a b : ℝ}
    (ha : M d S ≤ stdNormalCDF a) (hb : stdNormalCDF b ≤ M d' S) : b - a ≤ μ j :=
  (h j hdd).gdp_audit hS ha hb

/-- A `μ`-GDP mechanism has all audit values at most `μ`. -/
theorem DP.auditValues_le {D : Type*} {Adj : D → D → Prop} {μ : ℝ} {M : D → Measure Ω}
    (h : DP Adj (Curve.gdp μ) M) : μ ∈ upperBounds (auditValues Adj M) := by
  rintro m ⟨d, d', hdd, S, hS, a, b, ha, hb, rfl⟩
  exact (h hdd).gdp_audit hS ha hb

namespace MultiGrouping

variable {ι J : Type*} {α : ι → Type*}

/-- **One audit for each grouping.** If `M` has the GDP budget vector `μ` for the
groupings of `𝒢`, then each test on a pair that is adjacent for grouping `j` satisfies
the z-score bound with `μ j`. -/
theorem gdp_audit (𝒢 : MultiGrouping ι J) {r : RecRel α} {μ : J → ℝ}
    {M : (∀ i, α i) → Measure Ω} (h : 𝒢.MultiPrivate r (fun j => Curve.gdp (μ j)) M) (j : J)
    {D D' : ∀ i, α i} (hadj : (𝒢.grouping j).Adj r D D') {S : Set Ω} (hS : MeasurableSet S)
    {a b : ℝ} (ha : M D S ≤ stdNormalCDF a) (hb : stdNormalCDF b ≤ M D' S) : b - a ≤ μ j :=
  Indist.gdp_audit (h j hadj) hS ha hb

/-- The cover parameter of GDP curves is the GDP curve of the sum of the parameters. -/
theorem coverParam_gdp (𝒢 : MultiGrouping ι J) (μ : J → ℝ) (cover : List 𝒢.Group) :
    𝒢.coverParam (fun j => Curve.gdp (μ j)) cover =
      Curve.gdp ((cover.map fun g => μ g.1).sum) := by
  induction cover with
  | nil => simp [coverParam, Curve.gdp_zero]
  | cons g gs ih =>
    rw [coverParam, ih, Curve.gdp_mul, List.map_cons, List.sum_cons, add_comm]

/-- **An audit of a pair that differs in several groups.** The record relation `r` must
be reflexive (`hr`). Every coordinate pair `D i`, `D' i` must satisfy `r` (`hrel`). If, in
addition, the records that differ are covered by the groups of `cover` (of any groupings),
then each test satisfies the z-score bound with the sum of the parameters of the cover.
A cover of the differing coordinates alone is not enough. -/
theorem gdp_audit_cover (𝒢 : MultiGrouping ι J) {r : RecRel α} (hr : r.IsRefl) {μ : J → ℝ}
    {M : (∀ i, α i) → Measure Ω} (h : 𝒢.MultiPrivate r (fun j => Curve.gdp (μ j)) M)
    (cover : List 𝒢.Group) {D D' : ∀ i, α i} (hrel : ∀ i, r i (D i) (D' i))
    (hcov : ∀ i, D i ≠ D' i → ∃ g ∈ cover, 𝒢.memGroup i g) {S : Set Ω} (hS : MeasurableSet S)
    {a b : ℝ} (ha : M D S ≤ stdNormalCDF a) (hb : stdNormalCDF b ≤ M D' S) :
    b - a ≤ (cover.map fun g => μ g.1).sum := by
  have h1 := 𝒢.transfer hr h cover hrel hcov
  rw [coverParam_gdp] at h1
  exact Indist.gdp_audit h1 hS ha hb

end MultiGrouping

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Two Gaussian outputs: a half-space reaches the GDP curve.** For `x ≠ y` and each
`t` there is a set with measure `Φ t` under `x + N(0, σ² I)` and measure
`Φ (t + dist x y / σ)` under `y + N(0, σ² I)`. -/
theorem isoGaussian_pair_halfspace {σ : ℝ} (hσ : 0 < σ) {x y : E} (hxy : x ≠ y) (t : ℝ) :
    ∃ S : Set E, MeasurableSet S ∧
      (isoGaussian E σ).map (fun z => x + z) S = stdNormalCDF t ∧
      (isoGaussian E σ).map (fun z => y + z) S = stdNormalCDF (t + dist x y / σ) := by
  have hv : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  obtain ⟨S₀, hS₀, hP, hQ⟩ := isoGaussian_halfspace hσ hv t
  have hS : MeasurableSet ((fun w => w - x) ⁻¹' S₀) := hS₀.preimage (measurable_sub_const x)
  refine ⟨_, hS, ?_, ?_⟩
  · rw [Measure.map_apply (measurable_const_add x) hS, ← hP]
    congr 1; ext z; simp
  · rw [Measure.map_apply (measurable_const_add y) hS, dist_eq_norm, norm_sub_rev, ← hQ,
      Measure.map_apply (measurable_add_const _) hS₀]
    congr 1; ext z
    simp only [Set.mem_preimage]
    rw [show y + z - x = z + (y - x) by abel]

/-- The outputs `x + N(0, σ² I)` and `y + N(0, σ² I)` are `(dist x y / σ)`-GDP close. -/
theorem isoGaussian_pair_gdp {σ : ℝ} (hσ : 0 < σ) (x y : E) :
    Indist (Curve.gdp (dist x y / σ)) ((isoGaussian E σ).map (fun z => x + z))
      ((isoGaussian E σ).map (fun z => y + z)) :=
  (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).indist_of_dist_le le_rfl

/-- **The GDP accuracy bound is reached.** For `x ≠ y` and `μ = dist x y / σ`, the
largest accuracy of a guess between `x + N(0, σ² I)` and `y + N(0, σ² I)` is exactly
`Φ(μ / 2)`. -/
theorem guessAcc_isoGaussian {σ : ℝ} (hσ : 0 < σ) {x y : E} (hxy : x ≠ y) :
    IsGreatest {p | ∃ S, MeasurableSet S ∧
        guessAcc ((isoGaussian E σ).map (fun z => x + z))
          ((isoGaussian E σ).map (fun z => y + z)) S = p}
      (stdNormalCDF (dist x y / σ / 2)) := by
  set μ := dist x y / σ
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, hP, hQ⟩ := isoGaussian_pair_halfspace hσ hxy (-(μ / 2))
    refine ⟨S, hS, ?_⟩
    rw [guessAcc, prob_compl_eq_one_sub hS, hP, hQ, ← Curve.stdNormalCDF_neg, neg_neg,
      show -(μ / 2) + μ = μ / 2 by ring, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  · rintro p ⟨S, hS, rfl⟩
    exact (isoGaussian_pair_gdp hσ x y).guessAcc_le_gdp (by positivity) hS

variable {D : Type*}

/-- **The audit of the Gaussian mechanism is exact.** Let `f` have sensitivity at most
`Δ > 0` and let an adjacent pair reach `Δ`. Then (i) each test on each adjacent pair satisfies
`b - a ≤ Δ / σ`; (ii) there is an adjacent pair such that for each real `a` some test
has FPR exactly `Φ a` and power exactly `Φ (a + Δ / σ)`. -/
theorem gaussian_mechanism_audit {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop} {Δ : ℝ}
    (hΔ : 0 < Δ) {f : D → E} (hf : Sens Adj Δ f)
    (hatt : ∃ d d', Adj d d' ∧ dist (f d) (f d') = Δ) :
    (∀ d d', Adj d d' → ∀ S, MeasurableSet S → ∀ a b : ℝ,
        (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f d S ≤
          stdNormalCDF a →
        stdNormalCDF b ≤
          (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f d' S →
        b - a ≤ Δ / σ) ∧
    (∃ d d', Adj d d' ∧ ∀ a : ℝ, ∃ S, MeasurableSet S ∧
        (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f d S =
          stdNormalCDF a ∧
        (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f d' S =
          stdNormalCDF (a + Δ / σ)) := by
  refine ⟨fun d d' hdd S hS a b ha hb =>
    (gaussian_mechanism_gdp_iso hσ hf hdd).gdp_audit hS ha hb, ?_⟩
  obtain ⟨d, d', hdd, hdist⟩ := hatt
  have hne : f d ≠ f d' := dist_pos.mp (hdist ▸ hΔ)
  refine ⟨d, d', hdd, fun a => ?_⟩
  obtain ⟨S, hS, hP, hQ⟩ := isoGaussian_pair_halfspace hσ hne a
  rw [hdist] at hQ
  exact ⟨S, hS, hP, hQ⟩

/-- **The best audit value of the Gaussian mechanism is `Δ / σ`.** -/
theorem gaussian_mechanism_auditValues {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop} {Δ : ℝ}
    (hΔ : 0 < Δ) {f : D → E} (hf : Sens Adj Δ f)
    (hatt : ∃ d d', Adj d d' ∧ dist (f d) (f d') = Δ) :
    IsGreatest (auditValues Adj
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f))
      (Δ / σ) := by
  obtain ⟨h1, d, d', hdd, h2⟩ := gaussian_mechanism_audit hσ hΔ hf hatt
  refine ⟨?_, fun m ⟨d, d', hdd, S, hS, a, b, ha, hb, hm⟩ => hm ▸ h1 d d' hdd S hS a b ha hb⟩
  obtain ⟨S, hS, hP, hQ⟩ := h2 0
  exact ⟨d, d', hdd, S, hS, 0, Δ / σ, hP.le, by rw [hQ, zero_add], by ring⟩

/-- **An exact audit value for each unit.** Let `f` have sensitivity at most `Δ j > 0` for
the adjacency relation `Adj j`, and let a `j`-adjacent pair reach `Δ j`, for each `j`. Then
for the same Gaussian mechanism the best audit value of each `j` is exactly `Δ j / σ`.

The theorem proves a separate `IsGreatest` statement for each `j`. The attaining pair and
the test can depend on `j`. There is no common data set pair, no shared observation, no
canary experiment and no joint confidence statement. -/
theorem gaussian_mechanism_auditValues_family {σ : ℝ} (hσ : 0 < σ) {J : Type*}
    {Adj : J → D → D → Prop} {Δ : J → ℝ} (hΔ : ∀ j, 0 < Δ j) {f : D → E}
    (hf : ∀ j, Sens (Adj j) (Δ j) f) (hatt : ∀ j, ∃ d d', Adj j d d' ∧ dist (f d) (f d') = Δ j)
    (j : J) :
    IsGreatest (auditValues (Adj j)
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f))
      (Δ j / σ) :=
  gaussian_mechanism_auditValues hσ (hΔ j) (hf j) (hatt j)

end Gaussian

/-! #### Example: one user with `k` records

The data set is one user with `k` records `d : Fin k → Bool`. The query counts the
`true` records. Record-level adjacency changes one record; user-level adjacency changes
any records of the user. -/

namespace UserRecord

/-- The number of `true` entries. -/
noncomputable def countTrue {k : ℕ} (d : Fin k → Bool) : ℝ := ∑ i, if d i then 1 else 0

/-- Record-level adjacency: the record grouping with replace adjacency. -/
abbrev recordAdj (k : ℕ) : (Fin k → Bool) → (Fin k → Bool) → Prop :=
  (Grouping.record (Fin k)).Adj (RecRel.replace (α := fun _ : Fin k => Bool))

/-- User-level adjacency: all `k` records form one group. -/
abbrev userAdj (k : ℕ) : (Fin k → Bool) → (Fin k → Bool) → Prop :=
  (Grouping.ofFun (fun _ : Fin k => ())).Adj (RecRel.replace (α := fun _ : Fin k => Bool))

private theorem countTrue_sub {k : ℕ} (d d' : Fin k → Bool) :
    countTrue d - countTrue d' =
      ∑ i, ((if d i then (1 : ℝ) else 0) - if d' i then 1 else 0) := by
  rw [countTrue, countTrue, ← Finset.sum_sub_distrib]

private theorem abs_ind_sub_le (b b' : Bool) :
    |(if b then (1 : ℝ) else 0) - if b' then 1 else 0| ≤ 1 := by
  cases b <;> cases b' <;> norm_num

/-- The count has record-level sensitivity at most `1`. -/
theorem sens_record (k : ℕ) : Sens (recordAdj k) 1 countTrue := by
  rintro d d' ⟨u, -, hout⟩
  rw [Real.dist_eq, countTrue_sub, Finset.sum_eq_single u]
  · exact abs_ind_sub_le _ _
  · intro i _ hi
    rw [hout i hi, sub_self]
  · simp

/-- The count has user-level sensitivity at most `k`. -/
theorem sens_user (k : ℕ) : Sens (userAdj k) k countTrue := by
  intro d d' _
  rw [Real.dist_eq, countTrue_sub]
  calc |∑ i, ((if d i then (1 : ℝ) else 0) - if d' i then 1 else 0)|
      ≤ ∑ i, |(if d i then (1 : ℝ) else 0) - if d' i then 1 else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => abs_ind_sub_le _ _
    _ = k := by simp

private theorem countTrue_false (k : ℕ) : countTrue (fun _ : Fin k => false) = 0 := by
  simp [countTrue]

/-- A record-level adjacent pair reaches the sensitivity `1` (for `k ≥ 1`). -/
theorem record_attained {k : ℕ} (hk : 0 < k) :
    ∃ d d', recordAdj k d d' ∧ dist (countTrue d) (countTrue d') = 1 := by
  set i₀ : Fin k := ⟨0, hk⟩
  refine ⟨fun _ => false, fun i => decide (i = i₀), ⟨i₀, fun _ => trivial, fun i hi => ?_⟩, ?_⟩
  · simp only [Grouping.record_mem] at hi
    simp [hi]
  · rw [countTrue_false, countTrue]
    simp [Finset.sum_ite_eq']

/-- A user-level adjacent pair reaches the sensitivity `k`. -/
theorem user_attained (k : ℕ) :
    ∃ d d', userAdj k d d' ∧ dist (countTrue d) (countTrue d') = k := by
  refine ⟨fun _ => false, fun _ => true, ⟨(), fun _ => trivial, fun i hi => ?_⟩, ?_⟩
  · exact absurd rfl hi
  · rw [countTrue_false, countTrue]
    simp

/-- **Record-level and user-level audit values differ by the factor `k`.** Take one user
with `k ≥ 1` Boolean records, replacement adjacency, the count of `true` records and
`N(0, σ²)` noise with `σ > 0`. The best record-level audit value is exactly `1 / σ`. The
best user-level audit value is exactly `k / σ`. Both hold for the same mechanism. The two
values differ by the factor `k`. They differ strictly only for `k > 1`. -/
theorem audit_record_vs_user {k : ℕ} (hk : 0 < k) {σ : ℝ} (hσ : 0 < σ) :
    IsGreatest (auditValues (recordAdj k)
      ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech countTrue))
      (1 / σ) ∧
    IsGreatest (auditValues (userAdj k)
      ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech countTrue))
      (k / σ) :=
  ⟨gaussian_mechanism_auditValues hσ one_pos (sens_record k) (record_attained hk),
    gaussian_mechanism_auditValues hσ (by exact_mod_cast hk) (sens_user k) (user_attained k)⟩

end UserRecord

/-! ### A6. The AUROC bound -/

/-- **AUROC bound under GDP.** Let `P` and `Q` be probability measures that are `μ`-GDP
close with `μ ≥ 0`, and let `s` be a measurable score. Draw `x` from `P` and `y` from `Q`
independently. Then the strict-ranking event `s x < s y` has probability at most
`Φ(μ / √2)`. This probability is the AUROC of the score when ties `s x = s y` have
probability zero (for example when the score has an atomless distribution under `P` and
`Q`). Continuity of `s` alone does not exclude ties. With ties, this probability gives no
credit to ties. The ordinary AUROC gives half credit to ties. Its bound is
`Indist.auroc_half_ties_le_gdp`.

This bound follows from the GDP trade-off curve and the classical binormal AUC formula.
It is a known fact, formalized here.

Proof: the pairs `P ⊗ Q` and `Q ⊗ P` are `sqrt (μ² + μ²)`-GDP close
(`gdp_composes`), and the swap sends the event to the reversed event. -/
theorem Indist.auroc_le_gdp {μ : ℝ} (hμ : 0 ≤ μ) {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : Indist (Curve.gdp μ) P Q) {s : Ω → ℝ} (hs : Measurable s) :
    (P.prod Q) {p | s p.1 < s p.2} ≤ stdNormalCDF (μ / Real.sqrt 2) := by
  set A : Set (Ω × Ω) := {p | s p.1 < s p.2}
  set A' : Set (Ω × Ω) := {p | s p.2 < s p.1}
  have hA : MeasurableSet A := measurableSet_lt (hs.comp measurable_fst) (hs.comp measurable_snd)
  have hA' : MeasurableSet A' :=
    measurableSet_lt (hs.comp measurable_snd) (hs.comp measurable_fst)
  -- the two orders of the pair are `sqrt (μ² + μ²)`-GDP close
  have hc : Indist (Curve.gdp (Real.sqrt (μ ^ 2 + μ ^ 2))) (Q.prod P) (P.prod Q) := by
    have := (gdp_composes μ μ).comp Q P (ProbabilityTheory.Kernel.const Ω P)
      (ProbabilityTheory.Kernel.const Ω Q) h.gdp_symm (fun _ => by simpa using h)
    rwa [Measure.compProd_const, Measure.compProd_const] at this
  -- the swapped pair gives the reversed order
  have hswap : (Q.prod P) A = (P.prod Q) A' := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hA]
    rfl
  have hdisj : Disjoint A A' := by
    rw [Set.disjoint_left]
    intro p h1 h2
    exact lt_asymm (show s p.1 < s p.2 from h1) (show s p.2 < s p.1 from h2)
  set a := (P.prod Q) A
  have hsum : a + (P.prod Q) A' ≤ 1 := by
    rw [← measure_union hdisj hA']
    exact prob_le_one
  have ha1 : (P.prod Q) A' ≤ 1 - a := by
    rw [ENNReal.le_sub_iff_add_le_left (measure_ne_top _ _) prob_le_one]
    exact hsum
  have hkey : a ≤ Curve.gdp (Real.sqrt (μ ^ 2 + μ ^ 2)) (1 - a) :=
    (hc hA).trans ((Curve.gdp _).mono (hswap ▸ ha1))
  have hν : μ / Real.sqrt 2 = Real.sqrt (μ ^ 2 + μ ^ 2) / 2 := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [show μ ^ 2 + μ ^ 2 = 2 * μ ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hμ]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [hν]
  have ha_le : a ≤ 1 := prob_le_one
  rcases eq_or_ne a 0 with h0 | h0
  · rw [h0]; exact zero_le
  rcases ha_le.eq_or_lt with h1 | h1
  · exfalso
    rw [h1, tsub_self, Curve.gdp_apply_zero] at hkey
    exact one_ne_zero (le_antisymm hkey zero_le)
  obtain ⟨t, ht⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.mpr h0) h1
  rw [← ht, ← Curve.stdNormalCDF_neg, Curve.gdp_stdNormalCDF, Curve.stdNormalCDF_le_iff] at hkey
  rw [← ht, Curve.stdNormalCDF_le_iff]
  linarith

/-- **The AUROC bound is reached.** For `μ ≥ 0` the outputs `N(0, 1)` and `N(μ, 1)` are
`μ`-GDP close, and the identity score has AUROC exactly `Φ(μ / √2)`. So the bound of
`Indist.auroc_le_gdp` is the best possible. -/
theorem auroc_gaussianReal {μ : ℝ} (hμ : 0 ≤ μ) :
    Indist (Curve.gdp μ) (gaussianReal 0 1) (gaussianReal μ 1) ∧
      ((gaussianReal 0 1).prod (gaussianReal μ 1)) {p : ℝ × ℝ | p.1 < p.2} =
        stdNormalCDF (μ / Real.sqrt 2) := by
  refine ⟨(gaussianReal_gdp_iff one_ne_zero).mpr (by simp [abs_of_nonneg hμ]), ?_⟩
  -- the event is `X - Y < 0` with `X - Y ∼ N(-μ, 2)`
  have hprod : (gaussianReal 0 1).prod ((gaussianReal μ 1).map (fun x => -x)) =
      ((gaussianReal 0 1).prod (gaussianReal μ 1)).map (Prod.map id fun x => -x) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id]
  have h1 : ((gaussianReal 0 1).prod (gaussianReal μ 1)) {p : ℝ × ℝ | p.1 < p.2} =
      ((gaussianReal 0 1) ∗ (gaussianReal (-μ) 1)) (Set.Iio 0) := by
    rw [← gaussianReal_map_neg, Measure.conv, hprod, Measure.map_map measurable_add
      (by fun_prop), Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 1
    ext p
    simp [← sub_eq_add_neg]
  -- `N(-μ, 2)` is the image of `N(0, 1)` by `z ↦ √2 z - μ`
  have h2 : gaussianReal (-μ) (1 + 1) =
      (gaussianReal 0 1).map (fun z => Real.sqrt 2 * z + -μ) := by
    have e : (fun z => Real.sqrt 2 * z + -μ) = (fun z => z + -μ) ∘ (fun z => Real.sqrt 2 * z) :=
      rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; simp; norm_num
  rw [h1, gaussianReal_conv_gaussianReal, zero_add, h2,
    Measure.map_apply (by fun_prop) measurableSet_Iio, Curve.stdNormalCDF]
  have hpre : (fun z => Real.sqrt 2 * z + -μ) ⁻¹' Set.Iio 0 = Set.Iio (μ / Real.sqrt 2) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iio]
    rw [lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [hpre]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_congr Iio_ae_eq_Iic

/-- **AUROC with half credit for ties, under GDP** (review finding 14). Let `P` and `Q` be
probability measures that are `μ`-GDP close with `μ ≥ 0`, and let `s` be a measurable
score. Draw `x` from `P` and `y` from `Q` independently. The ordinary AUROC is the
probability of `s x < s y` plus one half of the probability of the tie `s x = s y`. This
AUROC is at most `Φ(μ / √2)`. So the bound of `Indist.auroc_le_gdp` also holds for the
ordinary AUROC, with no condition on ties.

Proof: the pairs `Q ⊗ P` and `P ⊗ Q` are `sqrt (μ² + μ²)`-GDP close (`gdp_composes`).
The AUROC is the accuracy of a guess between them with the event `s x < s y`
(`Indist.guessAcc_le_gdp`). -/
theorem Indist.auroc_half_ties_le_gdp {μ : ℝ} (hμ : 0 ≤ μ) {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : Indist (Curve.gdp μ) P Q)
    {s : Ω → ℝ} (hs : Measurable s) :
    (P.prod Q) {p | s p.1 < s p.2} + 2⁻¹ * (P.prod Q) {p | s p.1 = s p.2} ≤
      stdNormalCDF (μ / Real.sqrt 2) := by
  let A : Set (Ω × Ω) := {p | s p.1 < s p.2}
  let T : Set (Ω × Ω) := {p | s p.1 = s p.2}
  have hA : MeasurableSet A := measurableSet_lt (hs.comp measurable_fst) (hs.comp measurable_snd)
  have hT : MeasurableSet T :=
    measurableSet_eq_fun (hs.comp measurable_fst) (hs.comp measurable_snd)
  have hd : Disjoint A T := Set.disjoint_left.mpr fun p hp ht =>
    (ne_of_lt (show s p.1 < s p.2 from hp)) ht
  -- the two orders of the pair are `sqrt (μ² + μ²)`-GDP close
  have hc : Indist (Curve.gdp (Real.sqrt (μ ^ 2 + μ ^ 2))) (Q.prod P) (P.prod Q) := by
    have := (gdp_composes μ μ).comp Q P (Kernel.const Ω P) (Kernel.const Ω Q)
      h.gdp_symm (fun _ => by simpa using h)
    rwa [Measure.compProd_const, Measure.compProd_const] at this
  -- under the swapped pair, the complement of `A` is `A ∪ T`
  have hswap : (Q.prod P) Aᶜ = (P.prod Q) A + (P.prod Q) T := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hA.compl, ← measure_union hd hT]
    congr 1
    ext p
    change ¬ s p.2 < s p.1 ↔ s p.1 < s p.2 ∨ s p.1 = s p.2
    rw [not_lt, le_iff_lt_or_eq]
  have hν : μ / Real.sqrt 2 = Real.sqrt (μ ^ 2 + μ ^ 2) / 2 := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [show μ ^ 2 + μ ^ 2 = 2 * μ ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hμ]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [hν]
  refine le_trans (le_of_eq ?_) (hc.guessAcc_le_gdp (Real.sqrt_nonneg _) hA)
  change (P.prod Q) A + 2⁻¹ * (P.prod Q) T = _
  rw [guessAcc, hswap, mul_add, add_right_comm, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

end DPLean
